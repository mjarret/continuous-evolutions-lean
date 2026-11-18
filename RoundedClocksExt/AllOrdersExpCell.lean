/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersExpIteration
public import RoundedClocksExt.AllOrdersSchrodinger

/-!
# Theorem `exp`: the cell estimate in the Schrödinger picture

The conclusion of Theorem `exp` (`analysis/higher-order/allorders.tex`, Section 3) is stated for the true cell
propagator `T(-i ∫_{-1/2}^{1/2} (H + E_*)(s + ετ) dτ)` at real `s`. This file relates it to the interaction-picture
defect `D_E(s)` of `AllOrdersExpCorrection`: for real `s ∈ D(ρ - ε/2)`, every propagator `P` of
`τ ↦ (H + E)(s + ετ)` on the cell (`P(-½) = 1`, `P' = -i(H + E)(s + ετ)P`, continuous) satisfies

  `‖P(½) - e^{-iH(s)}‖ ≤ ‖D_E(s)‖`  (`norm_cellProp_sub_evol_le_expDefect`),

because its interaction picture `e^{iτH(s)} P(τ) e^{-iH(s)/2}` is the propagator of `-i u_E(s, τ)`, i.e.
`cellProp (expGen H E ε s)` by uniqueness, and `P(½) - e^{-iH(s)} = e^{-iH(s)/2} (U(½) - 1) e^{-iH(s)/2}` with
`e^{-iH(s)/2}` unitary.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter Metric
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

section Properties

variable {ρ₀ ρ h ε : ℝ} {H E : ℂ → Matrix (Fin d) (Fin d) ℂ}

/-- **The cell estimate in the Schrödinger picture:** at real `s ∈ D(ρ - ε/2)`, any propagator `P` of
`τ ↦ (H + E)(s + ετ)` on the cell satisfies `‖P(½) - e^{-iH(s)}‖ ≤ ‖D_E(s)‖`. -/
theorem norm_cellProp_sub_evol_le_expDefect (hε : 0 ≤ ε) (hρ : ρ ≤ ρ₀)
    (hHan : DifferentiableOn ℂ H (stripDom ρ₀))
    (hHsym : ∀ z ∈ stripDom ρ₀, star (H (starRingEnd ℂ z)) = H z)
    (hEan : DifferentiableOn ℂ E (stripDom ρ)) {s : ℝ} (hs : (s : ℂ) ∈ stripDom (ρ - ε / 2))
    {P : ℝ → 𝕄} (hPc : ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2))) (hP0 : P (-1 / 2) = 1)
    (hP : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt P
      (-I • ((H ((s + ε * τ : ℝ) : ℂ) + E ((s + ε * τ : ℝ) : ℂ)) * P τ)) τ) :
    ‖P (1 / 2) - evol (H s) 1‖ ≤ ‖expDefect H E ε s‖ := by
  have hs₀ : (s : ℂ) ∈ stripDom ρ₀ :=
    ((stripDom_mono (by linarith : ρ - ε / 2 ≤ ρ)).trans (stripDom_mono hρ)) hs
  have hHs : (H s).IsHermitian := by
    have := hHsym _ hs₀
    rw [Complex.conj_ofReal] at this
    exact this
  have hhalf : (1 / 2 : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by norm_num
  -- the interaction picture of `P` is the propagator of `-i u_E(s, ·)`
  have hK := continuousOn_expGen hε hρ hHan hEan hs
  have hU : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      interPict (H s) P τ = cellProp (expGen H E ε s) τ := by
    refine cellProp_unique hK (continuousOn_interPict _ hPc) (interPict_start _ hP0) fun τ hτ ↦ ?_
    have h := hasDerivAt_interPict (G := H s)
      (K := fun τ ↦ H ((s + ε * τ : ℝ) : ℂ) + E ((s + ε * τ : ℝ) : ℂ)) (hP τ hτ)
    convert h using 3
    simp only [expGen]
    have e : (s : ℂ) + ((ε * τ : ℝ) : ℂ) = ((s + ε * τ : ℝ) : ℂ) := by push_cast; ring
    rw [e]
    congr 1
    abel
  rw [cellProp_sub_evol, norm_evol_mul_mul_evol hHs hHs, hU _ hhalf]
  exact le_rfl

end Properties

end RoundedClocksExt
