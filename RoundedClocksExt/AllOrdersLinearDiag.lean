/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersLinearConverse
public import RoundedClocksExt.AllOrdersCorDat

/-!
# Target G2: the explicit rule for the diagonal (commutant) part of the corrections

linear-identity.tex, `eq:Lp` and `cor:flatdiag`.

The identity of order `m` does not see the part of `Φ_m` commuting with `H(s)`. The identity of order `m + 1`
determines the commutant part of its derivative:

* `PhiOn_commutant_deriv`: for every `X` commuting with `H(s)`,
  `tr(X Φ_m'(s)) = −tr(X (σ_m(½) − σ_m(−½)))`, where
  `σ_m(τ) = τ^{m+1}/(m+1)! H^{(m+1)} + Σ_{l=1}^{m−1} τ^{m+1−l}/(m+1−l)! Φ_l^{(m+1−l)}` (`vLow2`) involves only `H`
  and the lower corrections `Φ_1, …, Φ_{m−1}`.
* `PhiOn_commutant_integral`: starting from a point where `H` is flat (all corrections vanish there), for every
  `C¹` family `X(r)` commuting with `H(r)` (for instance a spectral projection `P_p(r)` of a simple eigenvalue),
  `tr(X(s) Φ_m(s)) = ∫_{s₀}^s [tr(X' Φ_m) − tr(X (σ_m(½) − σ_m(−½)))]`.
  For `X = P_p` the first term sees only the transition part of `Φ_m` (`P_p'` has zero diagonal blocks), which is
  explicit by `PhiOn_entry_eq_div`; so the diagonal entries are explicit integrals of explicit expressions in `H`,
  `Φ_1, …, Φ_{m−1}` and the transition part of `Φ_m`. No cell integral appears.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Corrector

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The part of `κ_{m+1}(s, τ)` without `Φ_{m+1}` and `Φ_m`:
`σ_m(τ) = τ^{m+1}/(m+1)! H^{(m+1)} + Σ_{l=1}^{m−1} τ^{m+1−l}/(m+1−l)! Φ_l^{(m+1−l)}`. -/
def vLow2 (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (m : ℕ) (s τ : ℝ) : 𝕄 :=
  ((τ ^ (m + 1) / (m + 1).factorial : ℝ) : ℂ) • iteratedDeriv (m + 1) H s +
    ∑ l ∈ Finset.Icc 1 (m - 1),
      ((τ ^ (m + 1 - l) / (m + 1 - l).factorial : ℝ) : ℂ) • iteratedDeriv (m + 1 - l) (Φ l) s

theorem vCoeff_succ_eq_vLow2_add (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) {m : ℕ} (hm : 1 ≤ m) (s τ : ℝ) :
    vCoeff H Φ (m + 1) s τ = vLow2 H Φ m s τ + (τ : ℂ) • deriv (Φ m) s + Φ (m + 1) s := by
  unfold vCoeff vLow2
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
  have hIcc : Finset.Icc 1 m = Finset.Icc 1 (m - 1 + 1) := by rw [Nat.sub_add_cancel hm]
  rw [hIcc, Finset.sum_Icc_succ_top (by omega : 1 ≤ m - 1 + 1), Nat.sub_add_cancel hm,
    show m + 1 - m = 1 by omega, Nat.sub_self]
  simp only [pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one,
    Complex.ofReal_one, one_smul, iteratedDeriv_zero, iteratedDeriv_one]
  abel

/-- **The commutant part of `Φ_m'` (eq:Lp).** Under non-aliasing, for every `X` commuting with `H(s)`,
`tr(X Φ_m'(s)) = −tr(X (σ_m(½) − σ_m(−½)))`, the right side explicit in `H` and `Φ_1, …, Φ_{m−1}`. -/
theorem PhiOn_commutant_deriv [NeZero d] {H : ℝ → 𝕄} (hH : ContDiff ℝ ∞ H) (hherm : ∀ s, (H s).IsHermitian)
    (hunit : ∀ s, IsUnit (cellAvgL (H s))) {m : ℕ} (hm : 1 ≤ m) (s : ℝ) {X : 𝕄} (hX : X * H s = H s * X) :
    trace (X * deriv (PhiOn univ H m) s)
      = -trace (X * (vLow2 H (PhiOn univ H) m s (1 / 2) - vLow2 H (PhiOn univ H) m s (-1 / 2))) := by
  have h := linCoef_PhiOn hH hherm hunit (by omega : 1 ≤ m + 1) s
  unfold LinCoef at h
  rw [if_neg (by omega), vCoeff_succ_eq_vLow2_add _ _ hm, vCoeff_succ_eq_vLow2_add _ _ hm] at h
  have htr := congrArg (fun Y ↦ trace (X * Y)) h
  simp only [Matrix.mul_sub, Matrix.trace_sub, trace_mul_conjH_of_commute hX, Matrix.mul_add, Matrix.trace_add,
    Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_zero, Matrix.trace_zero] at htr
  rw [Matrix.mul_sub, Matrix.trace_sub]
  have h2 : ((1 / 2 : ℝ) : ℂ) - ((-1 / 2 : ℝ) : ℂ) = 1 := by push_cast; ring
  have e : trace (X * deriv (PhiOn univ H m) s)
      = (((1 / 2 : ℝ) : ℂ) - ((-1 / 2 : ℝ) : ℂ)) • trace (X * deriv (PhiOn univ H m) s) := by
    rw [h2, one_smul]
  rw [e, sub_smul]
  simp only [smul_eq_mul] at htr ⊢
  linear_combination htr

/-- **The diagonal by integration from a flat point (cor:flatdiag).** If all derivatives of positive order of `H`
vanish at `s₀`, then for every `C¹` family `X` with `X(r)` commuting with `H(r)` for all `r`,
`tr(X(s) Φ_m(s)) = ∫_{s₀}^s [tr(X'(r) Φ_m(r)) − tr(X(r) (σ_m(r, ½) − σ_m(r, −½)))] dr`. -/
theorem PhiOn_commutant_integral [NeZero d] {H : ℝ → 𝕄} (hH : ContDiff ℝ ∞ H) (hherm : ∀ s, (H s).IsHermitian)
    (hunit : ∀ s, IsUnit (cellAvgL (H s))) {m : ℕ} (hm : 1 ≤ m) {X : ℝ → 𝕄} (hXs : ContDiff ℝ 1 X)
    (hX : ∀ r, X r * H r = H r * X r) {s₀ : ℝ} (hflat : ∀ k, 1 ≤ k → iteratedDeriv k H s₀ = 0) (s : ℝ) :
    trace (X s * PhiOn univ H m s)
      = ∫ r in s₀..s, (trace (deriv X r * PhiOn univ H m r)
          - trace (X r * (vLow2 H (PhiOn univ H) m r (1 / 2) - vLow2 H (PhiOn univ H) m r (-1 / 2)))) := by
  have hΦs : ContDiff ℝ ∞ (PhiOn univ H m) :=
    contDiffOn_univ.1 (contDiffOn_PhiOn_of_isUnit uniqueDiffOn_univ H (fun s _ ↦ hunit s) hH.contDiffOn m)
  have hΦ0 : PhiOn univ H m s₀ = 0 := by
    have := PhiOn_flat_on_of_isUnit uniqueDiffOn_univ H (fun s _ ↦ hherm s) (fun s _ ↦ hunit s) hH.contDiffOn
      (mem_univ s₀) (fun k hk ↦ by rw [iteratedDerivWithin_univ]; exact hflat k hk) m 0
    simpa using this
  have hdΦ : Differentiable ℝ (PhiOn univ H m) := hΦs.differentiable (by simp)
  have hdX : Differentiable ℝ X := hXs.differentiable one_ne_zero
  have hderiv : ∀ r, HasDerivAt (fun r ↦ trace (X r * PhiOn univ H m r))
      (trace (deriv X r * PhiOn univ H m r) + trace (X r * deriv (PhiOn univ H m) r)) r := by
    intro r
    have h1 := (hdX r).hasDerivAt.mul (hdΦ r).hasDerivAt
    have h2 := (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin d) ℝ ℂ)).hasFDerivAt.comp_hasDerivAt r h1
    refine h2.congr_deriv ?_
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.traceLinearMap_apply, Matrix.trace_add]
  have hcont : Continuous (fun r ↦ trace (deriv X r * PhiOn univ H m r) + trace (X r * deriv (PhiOn univ H m) r)) := by
    have c1 : Continuous (deriv X) := hXs.continuous_deriv le_rfl
    have c2 : Continuous (deriv (PhiOn univ H m)) := hΦs.continuous_deriv (by simp)
    have c3 : Continuous (PhiOn univ H m) := hΦs.continuous
    have c4 : Continuous X := hXs.continuous
    have ct : Continuous (fun A : 𝕄 ↦ trace A) := (Matrix.traceLinearMap (Fin d) ℂ ℂ).continuous_of_finiteDimensional
    exact (ct.comp (c1.mul c3)).add (ct.comp (c4.mul c2))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r) (hcont.intervalIntegrable s₀ s)
  rw [hΦ0, Matrix.mul_zero, Matrix.trace_zero, sub_zero] at hFTC
  rw [← hFTC]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rw [PhiOn_commutant_deriv hH hherm hunit hm r (hX r)]
  ring

/-! ## The freedom: constants commuting with the whole family -/

theorem iteratedDeriv_add_const_succ (f : ℝ → 𝕄) (C : 𝕄) (k : ℕ) :
    iteratedDeriv (k + 1) (fun r ↦ f r + C) = iteratedDeriv (k + 1) f := by
  rw [iteratedDeriv_succ', iteratedDeriv_succ']
  congr 1
  funext r
  exact deriv_add_const C

theorem vCoeff_add_const (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (C : ℕ → 𝕄) {m : ℕ} (hm : 1 ≤ m) (s τ : ℝ) :
    vCoeff H (fun l r ↦ Φ l r + C l) m s τ = vCoeff H Φ m s τ + C m := by
  rw [vCoeff_eq_vLow_add _ _ hm, vCoeff_eq_vLow_add _ _ hm]
  have hlow : vLow H (fun l r ↦ Φ l r + C l) m s τ = vLow H Φ m s τ := by
    unfold vLow
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    obtain ⟨k, hk⟩ : ∃ k, m - l = k + 1 := ⟨m - l - 1, by omega⟩
    rw [hk, iteratedDeriv_add_const_succ]
  rw [hlow]
  abel

/-- **Existence side of the freedom.** Adding to each `Ψ_m` a constant `C_m` commuting with every `H(s)` preserves the
coefficient identity of every order. With `C_m` scalar, this is the global-phase freedom; together with
`linCoef_unique` the free data are exactly values at one point in the commutant, and every constant in the commutant
of the whole family occurs. -/
theorem linCoef_add_const (H : ℝ → 𝕄) (Ψ : ℕ → ℝ → 𝕄) (C : ℕ → 𝕄) (hC : ∀ l s, C l * H s = H s * C l)
    {m : ℕ} (hm : 1 ≤ m) (s : ℝ) (hΨ : LinCoef H Ψ m s) : LinCoef H (fun l r ↦ Ψ l r + C l) m s := by
  unfold LinCoef at hΨ ⊢
  rw [vCoeff_add_const _ _ _ hm, vCoeff_add_const _ _ _ hm, conjH_add, conjH_add,
    conjH_of_commute (hC m s) (1 / 2), conjH_of_commute (hC m s) (-1 / 2), ← hΨ]
  abel

/-- The canonical corrections shifted by constants commuting with the whole family (for instance scalars) satisfy
the linear identity of every order. -/
theorem linCoef_PhiOn_add_const [NeZero d] {H : ℝ → 𝕄} (hH : ContDiff ℝ ∞ H) (hherm : ∀ s, (H s).IsHermitian)
    (hunit : ∀ s, IsUnit (cellAvgL (H s))) (C : ℕ → 𝕄) (hC : ∀ l s, C l * H s = H s * C l)
    {m : ℕ} (hm : 1 ≤ m) (s : ℝ) : LinCoef H (fun l r ↦ PhiOn univ H l r + C l) m s :=
  linCoef_add_const H _ C hC hm s (linCoef_PhiOn hH hherm hunit hm s)

end RoundedClocksExt
