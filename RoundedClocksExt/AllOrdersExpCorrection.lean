/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersExpGenerator

/-!
# Theorem `exp`: the correction `δE = -κ̂(ad_{H(z)}) G^h(z)` of one quasi-Newton step

With `U_E(z) = cellProp (expGen H E ε z) (½)` the complex cell propagator (`expProp`), `D_E = U_E - 1`
(`expDefect`) and `G = i D_E`, the "Step" of Theorem `exp`'s proof (`analysis/higher-order/allorders.tex`,
Section 3) puts `δE(z) = -κ̂(ad_{H(z)}) G^h(z)` (`expCorr`). This file proves the properties of `U_E` and
`δE` stated there, on `D(ρ - ε/2)` for `E` analytic on `D(ρ)` and Hermitian on the reals:

* `differentiableOn_expProp`: `z ↦ U_E(z)` is analytic (`differentiableOn_cellProp_param`);
* `expProp_unitary`: `U_E(x)` is unitary for real `x`;
* `differentiableOn_expCorr`: `δE` is analytic;
* `expCorr_isHermitian`: `δE` is Hermitian on the reals;
* `norm_expCorr_le`: `‖δE‖ ≤ κ̂' sup ‖D_E‖`, with `κ̂' = κ̂(w') = khatScalar w'` for `‖ad_{H(z)}‖ ≤ w' < 2π`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter Metric
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The complex cell propagator `U_E(z)` of the generator `-i u_E(z, ·)`. -/
def expProp (H E : ℂ → 𝕄) (ε : ℝ) (z : ℂ) : 𝕄 := cellProp (expGen H E ε z) (1 / 2)

/-- The defect `D_E(z) = U_E(z) - 1`. -/
def expDefect (H E : ℂ → 𝕄) (ε : ℝ) (z : ℂ) : 𝕄 := expProp H E ε z - 1

/-- The correction `δE(z) = -κ̂(ad_{H(z)}) G^h(z)`, `G = i D_E`. -/
def expCorr (H E : ℂ → 𝕄) (ε : ℝ) (z : ℂ) : 𝕄 :=
  -khatOp (H z) (hermPart (fun w ↦ I • expDefect H E ε w) z)

section Properties

variable {ρ₀ ρ h ε : ℝ} {H E : ℂ → Matrix (Fin d) (Fin d) ℂ}

/-- `z ↦ U_E(z)` is analytic on `D(ρ - ε/2)`. -/
theorem differentiableOn_expProp (hε : 0 ≤ ε) (hρ : ρ ≤ ρ₀) (hh : 0 ≤ h)
    (hHan : DifferentiableOn ℂ H (stripDom ρ₀))
    (hHsym : ∀ z ∈ stripDom ρ₀, star (H (starRingEnd ℂ z)) = H z)
    (hH' : ∀ z ∈ stripDom ρ₀, ‖deriv H z‖ ≤ h) (hEan : DifferentiableOn ℂ E (stripDom ρ))
    {e₀ : ℝ} (he₀ : 0 ≤ e₀) (hE : ∀ z ∈ stripDom ρ, ‖E z‖ ≤ e₀) :
    DifferentiableOn ℂ (expProp H E ε) (stripDom (ρ - ε / 2)) := by
  have hhalf : (1 / 2 : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by norm_num
  exact differentiableOn_cellProp_param (K := expGen H E ε) (isOpen_stripDom _)
    (fun z hz ↦ continuousOn_expGen hε hρ hHan hEan hz)
    (fun σ hσ ↦ differentiableOn_expGen hε hρ hHan hEan hσ)
    (V := Real.exp (ρ₀ * h) * (ε * h / 2 + e₀)) (by positivity)
    (fun z hz σ hσ ↦ norm_expGen_le hε hρ hh hHan hHsym hH' hE hz hσ) hhalf

/-- `U_E(x)` is unitary for real `x ∈ D(ρ - ε/2)`. -/
theorem expProp_unitary (hε : 0 ≤ ε) (hρ : ρ ≤ ρ₀) (hHan : DifferentiableOn ℂ H (stripDom ρ₀))
    (hHsym : ∀ z ∈ stripDom ρ₀, star (H (starRingEnd ℂ z)) = H z)
    (hEan : DifferentiableOn ℂ E (stripDom ρ))
    (hEh : ∀ x : ℝ, (x : ℂ) ∈ stripDom ρ → (E x).IsHermitian) {x : ℝ}
    (hx : (x : ℂ) ∈ stripDom (ρ - ε / 2)) :
    star (expProp H E ε x) * expProp H E ε x = 1 := by
  have hhalf : (1 / 2 : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by norm_num
  have hK := continuousOn_expGen hε hρ hHan hEan hx
  unfold expProp
  rw [star_cellProp_eq_cellPropInv hK (fun τ hτ ↦ expGen_isHermitian hε hρ hHsym hEh hx hτ) _ hhalf]
  exact cellPropInv_mul_cellProp hK _ hhalf

/-- `δE` is analytic on `D(ρ - ε/2)`, given a bound `‖D_E‖ ≤ δ₀` there and `‖ad_{H(z)}‖ ≤ w' < 2π`. -/
theorem differentiableOn_expCorr [NeZero d] (hε : 0 ≤ ε) (hρ : ρ ≤ ρ₀) (hh : 0 ≤ h)
    (hHan : DifferentiableOn ℂ H (stripDom ρ₀))
    (hHsym : ∀ z ∈ stripDom ρ₀, star (H (starRingEnd ℂ z)) = H z)
    (hH' : ∀ z ∈ stripDom ρ₀, ‖deriv H z‖ ≤ h) {w' : ℝ} (hw'0 : 0 ≤ w') (hw' : w' < 2 * π)
    (hwidth : ∀ z ∈ stripDom ρ₀, ‖adL (H z)‖ ≤ w') (hEan : DifferentiableOn ℂ E (stripDom ρ))
    {e₀ : ℝ} (he₀ : 0 ≤ e₀) (hE : ∀ z ∈ stripDom ρ, ‖E z‖ ≤ e₀) {δ₀ : ℝ}
    (hD : ∀ z ∈ stripDom (ρ - ε / 2), ‖expDefect H E ε z‖ ≤ δ₀) :
    DifferentiableOn ℂ (expCorr H E ε) (stripDom (ρ - ε / 2)) := by
  have hsub : stripDom (ρ - ε / 2) ⊆ stripDom ρ₀ :=
    (stripDom_mono (by linarith)).trans (stripDom_mono hρ)
  have hU := differentiableOn_expProp hε hρ hh hHan hHsym hH' hEan he₀ hE
  have hG : DifferentiableOn ℂ (fun w ↦ I • expDefect H E ε w) (stripDom (ρ - ε / 2)) :=
    (hU.sub (differentiableOn_const 1)).fun_const_smul I
  have hGh := differentiableOn_hermPart hG
  have hGb : ∀ z ∈ stripDom (ρ - ε / 2), ‖I • expDefect H E ε z‖ ≤ δ₀ := fun z hz ↦ by
    rw [norm_smul, Complex.norm_I, one_mul]; exact hD z hz
  refine (differentiableOn_khatOp_param (isOpen_stripDom _) (hHan.mono hsub) hGh hw'0 hw'
    (fun z hz ↦ hwidth z (hsub hz)) (M := δ₀) (fun z hz ↦ norm_hermPart_le hGb hz)).neg

/-- `δE(x)` is Hermitian for real `x ∈ D(ρ - ε/2)`. -/
theorem expCorr_isHermitian [NeZero d] (hρ : ρ ≤ ρ₀)
    (hHsym : ∀ z ∈ stripDom ρ₀, star (H (starRingEnd ℂ z)) = H z) {w' : ℝ} (hw' : w' < 2 * π)
    (hwidth : ∀ z ∈ stripDom ρ₀, ‖adL (H z)‖ ≤ w') {x : ℝ} (hx : (x : ℂ) ∈ stripDom (ρ - ε / 2))
    (hε : 0 ≤ ε) :
    (expCorr H E ε x).IsHermitian := by
  have hx₀ : (x : ℂ) ∈ stripDom ρ₀ :=
    ((stripDom_mono (by linarith : ρ - ε / 2 ≤ ρ)).trans (stripDom_mono hρ)) hx
  have hHx : (H x).IsHermitian := by
    have := hHsym _ hx₀
    rw [Complex.conj_ofReal] at this
    exact this
  unfold expCorr
  exact (khatOp_isHermitian hHx (hermPart_isHermitian _ x) ((hwidth _ hx₀).trans_lt hw')).neg

/-- **`‖δE‖ ≤ κ̂' sup ‖D_E‖`** on `D(ρ - ε/2)`, with `κ̂' = khatScalar w'`. -/
theorem norm_expCorr_le [NeZero d] (hρ : ρ ≤ ρ₀) {w' : ℝ} (hw' : w' < 2 * π)
    (hwidth : ∀ z ∈ stripDom ρ₀, ‖adL (H z)‖ ≤ w') (hε : 0 ≤ ε) {δ₀ : ℝ}
    (hD : ∀ z ∈ stripDom (ρ - ε / 2), ‖expDefect H E ε z‖ ≤ δ₀) {z : ℂ}
    (hz : z ∈ stripDom (ρ - ε / 2)) : ‖expCorr H E ε z‖ ≤ khatScalar w' * δ₀ := by
  have hz₀ : z ∈ stripDom ρ₀ :=
    ((stripDom_mono (by linarith : ρ - ε / 2 ≤ ρ)).trans (stripDom_mono hρ)) hz
  have hGb : ∀ z ∈ stripDom (ρ - ε / 2), ‖I • expDefect H E ε z‖ ≤ δ₀ := fun z hz ↦ by
    rw [norm_smul, Complex.norm_I, one_mul]; exact hD z hz
  have hκ0 : 0 ≤ khatScalar w' := by
    unfold khatScalar scalarSeries
    refine tsum_nonneg fun n ↦ mul_nonneg (khatCoeff_nonneg n) (pow_nonneg ?_ n)
    exact (ContinuousLinearMap.opNorm_nonneg _).trans (hwidth z hz₀)
  unfold expCorr
  rw [norm_neg]
  refine (norm_khatOp_le (hwidth z hz₀) hw' _).trans ?_
  exact mul_le_mul_of_nonneg_left (norm_hermPart_le hGb hz) hκ0

end Properties

end RoundedClocksExt
