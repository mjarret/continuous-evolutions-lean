/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersNormalFormFixed

/-!
# Target G3: the true evolution in the eigenframes, with explicit phases

An ingredient of the identification of the discrete drift numbers with the continuous ones (normalform.tex,
eq:omegadnf). For the uncorrected family (`Φ = 0`) the continuous normal form gives the evolution `U` of `T H`
in the eigenframes at the two ends, with explicit diagonal phases:
`U(1) = A(1) diag(exp(−iT(∫₀¹ λ_p + Σ_{n=1}^K T^{-n} ∫₀¹ (Γ⁰_n)_pp))) A(0)† + O(T^{-K})`,
`Γ⁰_n` the order-`n` normal-form diagonal of the uncorrected family (`nfRes lam (frameL A 0) n`).

* `nf_evolution_explicit`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **The evolution in the eigenframes, explicit phases.** Hypotheses of `nf_frame_evolution_flat` without
corrections. -/
theorem nf_evolution_explicit {lam : Fin d → ℝ → ℝ} {H A : ℝ → 𝕄} {K : ℕ} (hK : 1 ≤ K)
    (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (hHc : ContinuousOn H (Icc 0 1)) (hHh : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hA : ContDiffOn ℝ ∞ A (Icc 0 1)) (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    (hA'0 : FlatAt (Icc 0 1) (derivWithin A (Icc 0 1)) 0) (hA'1 : FlatAt (Icc 0 1) (derivWithin A (Icc 0 1)) 1) :
    ∃ M : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ U : ℝ → 𝕄, IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • H s) U 0 1 →
      ‖U 1 - A 1 * diagonal (fun p ↦ Complex.exp (-I * (T : ℂ) * ((∫ s in (0 : ℝ)..1, ((lam p s : ℝ) : ℂ)) +
          ∑ n ∈ Finset.Ioc 0 K, ((T⁻¹ ^ n : ℝ) : ℂ) *
            ∫ s in (0 : ℝ)..1, nfRes lam (frameL A (fun _ _ ↦ 0)) n s p p))) * star (A 0)‖ ≤ M / T ^ K := by
  set Z : ℕ → ℝ → 𝕄 := fun _ _ ↦ 0 with hZdef
  obtain ⟨M₀, hM₀⟩ := nf_frame_evolution_flat (Φ := Z) hK hlam hsep hHc hHh hA hAu hAu' hHA
    (fun _ ↦ contDiffOn_const) (fun _ s _ ↦ Matrix.isHermitian_zero) (fun _ _ ↦ flatAt_zero _ _)
    (fun _ _ ↦ flatAt_zero _ _) hA'0 hA'1
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hA' : ContDiffOn ℝ ∞ (derivWithin A (Icc 0 1)) (Icc 0 1) := hA.derivWithin hD (by simp)
  have hL : ∀ n, ContDiffOn ℝ ∞ (frameL A Z n) (Icc 0 1) := by
    intro n
    by_cases hn : n = 1
    · have e : frameL A Z n = fun s ↦ star (A s) * Z n s * A s - I • (star (A s) * derivWithin A (Icc 0 1) s) := by
        funext s; simp [frameL, hn]
      rw [e]; exact (((contDiffOn_star' hA).mul contDiffOn_const).mul hA).sub
        (((contDiffOn_star' hA).mul hA').const_smul I)
    · have e : frameL A Z n = fun s ↦ star (A s) * Z n s * A s := by
        funext s; simp [frameL, hn]
      rw [e]; exact ((contDiffOn_star' hA).mul contDiffOn_const).mul hA
  have hentry : ∀ n p, ContinuousOn (fun s ↦ nfRes lam (frameL A Z) n s p p) (Icc 0 1) := by
    intro n p
    have hc := (contDiffOn_nfRes hlam hL hsep n).1.continuousOn
    exact (continuous_apply p).comp_continuousOn ((continuous_apply p).comp_continuousOn hc)
  have hlc : ∀ p, ContinuousOn (fun s ↦ ((lam p s : ℝ) : ℂ)) (Icc 0 1) := fun p ↦
    Complex.continuous_ofReal.comp_continuousOn (hlam p).continuousOn
  choose Λ hΛ0 hΛ using fun p ↦ exists_antideriv_Icc (hlc p)
  choose R hR0 hR using fun n p ↦ exists_antideriv_Icc (hentry n p)
  refine ⟨M₀, fun T hT U hU ↦ ?_⟩
  obtain ⟨Ψ, hΨd, hΨ0, hΨ, hUb⟩ := hM₀ T hT
  have hU' : IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • (H s + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • Z n s)) U 0 1 := by
    simpa [hZdef] using hU
  have hΨ1 : Ψ 1 = diagonal (fun p ↦ Complex.exp (-I * (T : ℂ) * ((∫ s in (0 : ℝ)..1, ((lam p s : ℝ) : ℂ)) +
      ∑ n ∈ Finset.Ioc 0 K, ((T⁻¹ ^ n : ℝ) : ℂ) * ∫ s in (0 : ℝ)..1, nfRes lam (frameL A Z) n s p p))) := by
    obtain ⟨v, hv⟩ := hΨd 1
    rw [hv]
    refine congrArg diagonal (funext fun p ↦ ?_)
    have e := diag_evolution_entry hΨd hΨ0 hΨ hΛ0 hΛ hR0 hR p
    rw [hv, diagonal_apply_eq] at e
    rw [e, antideriv_one_eq_integral (hlc p) (hΛ0 p) (hΛ p)]
    congr 3
    exact Finset.sum_congr rfl fun n _ ↦ by rw [antideriv_one_eq_integral (hentry n p) (hR0 n p) (hR n p)]
  have h := hUb U hU'
  rw [hΨ1] at h
  exact h

end RoundedClocksExt
