/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersFirstOrder

/-!
# All orders: the second correction in closed form (Proposition `12`, second order)

Proposition `12` of `analysis/higher-order/allorders.tex`, the `Φ₂` claim: with
`u₁(τ) = (τH' + Φ₁)_τ`,
`Φ₂ = κ̂(ad_H) [ ½ S''(ad_H) H'' + i S'(ad_H) Φ₁' + (i/2) ∬_{τ₁>τ₂} [u₁(τ₁), u₁(τ₂)] dτ₁ dτ₂ ]`.

* `cellCoeffOn_two_trunc`: `c₂|_{Φ₂=0} = -i ∫ u₂ - ∬_{τ₁>τ₂} u₁(τ₁) u₁(τ₂)` (two Dyson steps);
* `integral_smul_conjH_eq_fAd`: `∫ w(τ) e^{iτH} Y e^{-iτH} dτ = (∫ w e^{iτ·})(ad_H) Y`; in the eigenbasis
  `f(ad_H)` is `adFunC` (`adFunC_eq_fAd`);
  `cellTau2`, `cellSinc''` (`S''(x) = -∫ τ² e^{iτx} dτ`);
* `PhiOn_two_eq_ordered`: `Φ₂ = κ̂(ad_H) [½ S''(ad_H) H'' + i S'(ad_H) Φ₁' + i ∬_{τ₁>τ₂} u₁(τ₁) u₁(τ₂)]`;
* `ordered_double_integral_eq_half_commutator`: for `∫ u = 0`,
  `∬_{τ₁>τ₂} u(τ₁) u(τ₂) = ½ ∬_{τ₁>τ₂} [u(τ₁), u(τ₂)]` (a one-variable FTC: `(P²)' = P'P + PP'`);
* `PhiOn_two_eq`: **the note's formula**, with the commutator.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## Weighted cell averages in the eigenbasis -/

/-- `f(ad_H) Y` for a complex multiplier `f`, read in an eigenbasis `H = U D U⋆`. -/
def adFunC (U : 𝕄) (lam : Fin d → ℝ) (f : ℝ → ℂ) (Y : 𝕄) : 𝕄 :=
  U * Matrix.of (fun p q ↦ f (lam p - lam q) * (star U * Y * U) p q) * star U

theorem adFunC_eigen_entry {U : 𝕄} (hUU : star U * U = 1) (lam : Fin d → ℝ) (f : ℝ → ℂ) (Y : 𝕄)
    (p q : Fin d) :
    (star U * adFunC U lam f Y * U) p q = f (lam p - lam q) * (star U * Y * U) p q := by
  rw [adFunC, Killing.star_mul_conj_mul hUU, Matrix.of_apply]

/-- `adFunC` is `f(ad_H)` for the eigen-resolution `Killing.Resolution.ofUnitary`. -/
theorem adFunC_eq_fAd {U : 𝕄} (hUU : star U * U = 1) (hUU' : U * star U = 1) (lam : Fin d → ℝ) (f : ℝ → ℂ)
    (Y : 𝕄) : adFunC U lam f Y = (Killing.Resolution.ofUnitary hUU hUU' lam).fAd f Y := by
  rw [adFunC, Killing.Resolution.ofUnitary_fAd]

/-- The weighted cell average `∫ w(τ) e^{iτH} Y e^{-iτH} dτ` (`= (∫ w e^{iτ·})(ad_H) Y`,
`integral_smul_conjH_eq_fAd`). -/
def avgW (H : 𝕄) (w : ℝ → ℂ) (Y : 𝕄) : 𝕄 := ∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), w τ • conjH H Y τ

/-- `∫ τ² e^{iτx} dτ` (`= -S''(x)`). -/
def cellTau2 (x : ℝ) : ℂ :=
  ∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ((τ : ℂ) ^ 2) * Complex.exp (I * τ * x)

/-- `S''(x) = ∫ (iτ)² e^{iτx} dτ = -∫ τ² e^{iτx} dτ`. -/
def cellSinc'' (x : ℝ) : ℂ := -cellTau2 x

/-! ## The second cell coefficient -/

/-- `U₁(τ) = -i ∫_{-1/2}^{τ} u₁`. -/
theorem dysonOn_one (D : Set ℝ) (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (s τ : ℝ) :
    dysonOn D H Φ s 1 τ = (-I) • ∫ σ in (-1 / 2 : ℝ)..τ, uCoeffOn D H Φ 1 s σ := by
  rw [dysonOn_succ]
  refine congrArg (fun X : 𝕄 ↦ (-I) • X) (intervalIntegral.integral_congr fun σ _ ↦ ?_)
  rw [zero_add, Finset.sum_range_one, Nat.sub_zero, dysonOn_zero, mul_one]

/-- `v₁ = τH' + Φ₁` with `Φ₂ = 0`. -/
theorem vCoeffOn_one_trunc2 (D : Set ℝ) (H : ℝ → 𝕄) (s τ : ℝ) :
    vCoeffOn D H (truncPhiOn D H 2) 1 s τ = (τ : ℂ) • derivWithin H D s + PhiOn D H 1 s := by
  unfold vCoeffOn
  simp [truncPhiOn, iteratedDerivWithin_one]

/-- `v₂ = τ²/2 H'' + τ Φ₁'` with `Φ₂ = 0`. -/
theorem vCoeffOn_two_trunc (D : Set ℝ) (H : ℝ → 𝕄) (s τ : ℝ) :
    vCoeffOn D H (truncPhiOn D H 2) 2 s τ =
      ((τ : ℂ) ^ 2 / 2) • iteratedDerivWithin 2 H D s + (τ : ℂ) • derivWithin (PhiOn D H 1) D s := by
  unfold vCoeffOn
  rw [show Finset.Icc 1 2 = {1, 2} by rfl, Finset.sum_pair (by norm_num)]
  simp [truncPhiOn, iteratedDerivWithin_one]

/-- **`c₂|_{Φ₂=0} = -i ∫ u₂ - ∬_{τ₁>τ₂} u₁(τ₁) u₁(τ₂)`.** -/
theorem cellCoeffOn_two_trunc (D : Set ℝ) (H : ℝ → 𝕄) (s : ℝ) :
    cellCoeffOn D H (truncPhiOn D H 2) 2 s =
      (-I) • (∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), uCoeffOn D H (truncPhiOn D H 2) 2 s τ) -
        ∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), uCoeffOn D H (truncPhiOn D H 2) 1 s τ *
          ∫ σ in (-1 / 2 : ℝ)..τ, uCoeffOn D H (truncPhiOn D H 2) 1 s σ := by
  set Φ := truncPhiOn D H 2
  unfold cellCoeffOn
  rw [dysonOn_succ]
  have hsum : ∀ τ, ∑ m ∈ Finset.range (1 + 1), uCoeffOn D H Φ (m + 1) s τ * dysonOn D H Φ s (1 - m) τ
      = uCoeffOn D H Φ 1 s τ * dysonOn D H Φ s 1 τ + uCoeffOn D H Φ 2 s τ := by
    intro τ
    rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_self, dysonOn_zero, mul_one]
  simp_rw [hsum]
  have hi1 : IntervalIntegrable (fun τ ↦ uCoeffOn D H Φ 1 s τ * dysonOn D H Φ s 1 τ) volume
      (-1 / 2 : ℝ) (1 / 2 : ℝ) :=
    ((continuous_uCoeffOn D H Φ 1 s).mul (continuous_dysonOn D H Φ s 1)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun τ ↦ uCoeffOn D H Φ 2 s τ) volume (-1 / 2 : ℝ) (1 / 2 : ℝ) :=
    (continuous_uCoeffOn D H Φ 2 s).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 hi2]
  have h1 : ∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), uCoeffOn D H Φ 1 s τ * dysonOn D H Φ s 1 τ =
      (-I) • ∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), uCoeffOn D H Φ 1 s τ *
        ∫ σ in (-1 / 2 : ℝ)..τ, uCoeffOn D H Φ 1 s σ := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [dysonOn_one, mul_smul_comm]
  rw [h1, smul_add, smul_smul, neg_mul_neg, I_mul_I, neg_one_smul, sub_eq_neg_add, add_comm]

/-- `∫ u₂ = ½ (∫τ² e^{iτ·})(ad_H) H'' + (∫τ e^{iτ·})(ad_H) Φ₁'`. -/
theorem integral_uCoeffOn_two_trunc (D : Set ℝ) (H : ℝ → 𝕄) (s : ℝ) {U : 𝕄} {lam : Fin d → ℝ}
    (hUU : star U * U = 1) (hUU' : U * star U = 1)
    (hHU : H s = U * diagonal (fun i ↦ (lam i : ℂ)) * star U) :
    (∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), uCoeffOn D H (truncPhiOn D H 2) 2 s τ) =
      (1 / 2 : ℂ) • adFunC U lam cellTau2 (iteratedDerivWithin 2 H D s) +
        adFunC U lam cellTau (derivWithin (PhiOn D H 1) D s) := by
  set R := Killing.Resolution.ofUnitary hUU hUU' lam
  have hR : R.H = H s := Killing.Resolution.ofUnitary_H hUU hUU' _ hHU
  set H2 := iteratedDerivWithin 2 H D s
  set P1 := derivWithin (PhiOn D H 1) D s
  have he : ∀ τ, uCoeffOn D H (truncPhiOn D H 2) 2 s τ =
      ((τ : ℂ) ^ 2 / 2) • conjH (H s) H2 τ + (τ : ℂ) • conjH (H s) P1 τ := fun τ ↦ by
    rw [uCoeffOn, vCoeffOn_two_trunc, conjH_add, conjH_smul, conjH_smul]
  have hw2 : Continuous (fun τ : ℝ ↦ ((τ : ℂ) ^ 2 / 2)) := by fun_prop
  rw [intervalIntegral.integral_congr fun τ _ ↦ he τ, intervalIntegral.integral_add
    ((hw2.smul (continuous_conjH _ _)).intervalIntegrable _ _)
    ((Complex.continuous_ofReal.smul (continuous_conjH _ _)).intervalIntegrable _ _),
    integral_smul_conjH_eq_fAd R hR hw2, integral_smul_conjH_eq_fAd R hR Complex.continuous_ofReal,
    adFunC_eq_fAd hUU hUU', adFunC_eq_fAd hUU hUU', ← R.fAd_smul_fun]
  congr 2
  funext x
  rw [Pi.smul_apply, smul_eq_mul, cellTau2, ← intervalIntegral.integral_const_mul]
  congr 1; funext τ; ring

/-- **Proposition `12`, second order, ordered-integral form.**
`Φ₂ = κ̂(ad_H) [½ S''(ad_H) H'' + i S'(ad_H) Φ₁' + i ∬_{τ₁>τ₂} u₁(τ₁) u₁(τ₂)]`, where
`u₁ = uCoeffOn D H (truncPhiOn D H 2) 1 s`, i.e. `u₁(τ) = (τH' + Φ₁)_τ` (`vCoeffOn_one_trunc2`). -/
theorem PhiOn_two_eq_ordered (D : Set ℝ) (H : ℝ → 𝕄) (s : ℝ) {U : 𝕄} {lam : Fin d → ℝ}
    (hUU : star U * U = 1) (hUU' : U * star U = 1)
    (hHU : H s = U * diagonal (fun i ↦ (lam i : ℂ)) * star U)
    (hwidth : ∀ p q, |lam p - lam q| < 2 * π) :
    PhiOn D H 2 s = cellAvgInv (H s)
      ((1 / 2 : ℂ) • adFunC U lam cellSinc'' (iteratedDerivWithin 2 H D s) +
        I • adFunC U lam cellSinc' (derivWithin (PhiOn D H 1) D s) +
        I • ∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), uCoeffOn D H (truncPhiOn D H 2) 1 s τ *
          ∫ σ in (-1 / 2 : ℝ)..τ, uCoeffOn D H (truncPhiOn D H 2) 1 s σ) := by
  have hunit := isUnit_cellAvgL hUU hUU' hHU hwidth
  have e2 : adFunC U lam cellSinc'' (iteratedDerivWithin 2 H D s) =
      -adFunC U lam cellTau2 (iteratedDerivWithin 2 H D s) := by
    rw [adFunC_eq_fAd hUU hUU', adFunC_eq_fAd hUU hUU', ← neg_one_smul ℂ, ← Killing.Resolution.fAd_smul_fun]
    congr 1; funext x; simp [cellSinc'']
  have e1 : adFunC U lam cellSinc' (derivWithin (PhiOn D H 1) D s) =
      I • adFunC U lam cellTau (derivWithin (PhiOn D H 1) D s) := by
    rw [adFunC_eq_fAd hUU hUU', adFunC_eq_fAd hUU hUU', ← Killing.Resolution.fAd_smul_fun]; rfl
  rw [PhiOn_succ, cellCoeffOn_two_trunc, integral_uCoeffOn_two_trunc D H s hUU hUU' hHU, e2, e1,
    ← cellAvgInv_smul hunit]
  congr 1
  simp only [smul_sub, smul_smul, neg_mul_neg, I_mul_I, neg_one_smul, smul_neg]
  rw [neg_smul, sub_neg_eq_add]
  abel

/-! ## The symmetrization: `∬_{τ₁>τ₂} u u = ½ ∬_{τ₁>τ₂} [u, u]` when `∫ u = 0` -/

/-- For a continuous `u` with `∫_{-1/2}^{1/2} u = 0`,
`∫ u(τ) P(τ) dτ = ½ ∫ (u(τ) P(τ) - P(τ) u(τ)) dτ` with `P(τ) = ∫_{-1/2}^{τ} u`: from
`(P²)' = P'P + PP'` and `P(1/2) = 0`. -/
theorem ordered_double_integral_eq_half_commutator {u : ℝ → 𝕄} (hu : Continuous u)
    (h0 : (∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), u τ) = 0) :
    (∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), u τ * ∫ σ in (-1 / 2 : ℝ)..τ, u σ) =
      (1 / 2 : ℂ) • ∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        ((u τ * ∫ σ in (-1 / 2 : ℝ)..τ, u σ) - (∫ σ in (-1 / 2 : ℝ)..τ, u σ) * u τ) := by
  set P : ℝ → 𝕄 := fun τ ↦ ∫ σ in (-1 / 2 : ℝ)..τ, u σ with hP
  have hP' : ∀ τ, HasDerivAt P (u τ) τ := fun τ ↦
    intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable _ _)
      (hu.stronglyMeasurableAtFilter _ _) hu.continuousAt
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun τ ↦ (hP' τ).continuousAt
  have hsq : ∀ τ, HasDerivAt (fun τ ↦ P τ * P τ) (u τ * P τ + P τ * u τ) τ := fun τ ↦
    (hP' τ).mul (hP' τ)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -1 / 2) (b := 1 / 2)
    (fun τ _ ↦ hsq τ) (((hu.mul hPc).add (hPc.mul hu)).intervalIntegrable _ _)
  have hPa : P (-1 / 2) = 0 := by simp [hP]
  have hPb : P (1 / 2) = 0 := h0
  have hi1 : IntervalIntegrable (fun τ ↦ u τ * P τ) volume (-1 / 2 : ℝ) (1 / 2 : ℝ) :=
    (hu.mul hPc).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun τ ↦ P τ * u τ) volume (-1 / 2 : ℝ) (1 / 2 : ℝ) :=
    (hPc.mul hu).intervalIntegrable _ _
  rw [hPa, hPb, mul_zero, sub_zero, intervalIntegral.integral_add hi1 hi2] at hftc
  rw [intervalIntegral.integral_sub hi1 hi2]
  have hsum : (∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), P τ * u τ) =
      -∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), u τ * P τ := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hftc
  rw [hsum, sub_neg_eq_add, smul_add, ← two_smul ℂ, smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num,
    one_smul]

/-- `∫ u₁ = 0` at `s ∈ D` (the first cell condition). -/
theorem integral_uCoeffOn_one_trunc2_eq_zero {D : Set ℝ} (H : ℝ → 𝕄)
    (hH : ∀ s ∈ D, (H s).IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ D) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    {s : ℝ} (hs : s ∈ D) :
    (∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), uCoeffOn D H (truncPhiOn D H 2) 1 s τ) = 0 := by
  have hc : cellCoeffOn D H (truncPhiOn D H 2) 1 s = 0 := by
    rw [← cellCoeffOn_PhiOn_eq_zero H hH hw hwidth 1 le_rfl s hs]
    unfold cellCoeffOn
    exact dysonOn_congr H hs 1
      (fun l _ hl x _ ↦ congrFun (truncPhiOn_eq_PhiOn D H (show l < 2 by omega)) x) _
  rw [cellCoeffOn, dysonOn_one, smul_eq_zero] at hc
  exact hc.resolve_left (neg_ne_zero.mpr I_ne_zero)

/-- **Proposition `12`, second order (the note's formula).** For `s ∈ D` and an eigenbasis
`H(s) = U D U⋆` of width below `2π`, with `u₁(τ) = (τH' + Φ₁)_τ`:
`Φ₂ = κ̂(ad_H) [½ S''(ad_H) H'' + i S'(ad_H) Φ₁' + (i/2) ∬_{τ₁>τ₂} [u₁(τ₁), u₁(τ₂)] dτ₁ dτ₂]`. -/
theorem PhiOn_two_eq {D : Set ℝ} (H : ℝ → 𝕄) (hH : ∀ s ∈ D, (H s).IsHermitian) {w : ℝ}
    (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ D) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    {s : ℝ} (hs : s ∈ D) {U : 𝕄} {lam : Fin d → ℝ}
    (hUU : star U * U = 1) (hUU' : U * star U = 1)
    (hHU : H s = U * diagonal (fun i ↦ (lam i : ℂ)) * star U)
    (hlam : ∀ p q, |lam p - lam q| < 2 * π) :
    PhiOn D H 2 s = cellAvgInv (H s)
      ((1 / 2 : ℂ) • adFunC U lam cellSinc'' (iteratedDerivWithin 2 H D s) +
        I • adFunC U lam cellSinc' (derivWithin (PhiOn D H 1) D s) +
        (I / 2) • ∫ τ₁ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ∫ τ₂ in (-1 / 2 : ℝ)..τ₁,
          (uCoeffOn D H (truncPhiOn D H 2) 1 s τ₁ * uCoeffOn D H (truncPhiOn D H 2) 1 s τ₂ -
            uCoeffOn D H (truncPhiOn D H 2) 1 s τ₂ * uCoeffOn D H (truncPhiOn D H 2) 1 s τ₁)) := by
  rw [PhiOn_two_eq_ordered D H s hUU hUU' hHU hlam]
  congr 2
  set u := uCoeffOn D H (truncPhiOn D H 2) 1 s with hu
  have huc : Continuous u := continuous_uCoeffOn D H _ 1 s
  rw [ordered_double_integral_eq_half_commutator huc
    (integral_uCoeffOn_one_trunc2_eq_zero H hH hw hwidth hs), smul_smul,
    show I * (1 / 2 : ℂ) = I / 2 by ring]
  congr 1
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  -- pull the commutator inside the inner integral
  have hL : ∀ A : 𝕄, (∫ σ in (-1 / 2 : ℝ)..τ, A * u σ) = A * ∫ σ in (-1 / 2 : ℝ)..τ, u σ := fun A ↦ by
    have := (ContinuousLinearMap.mulLeftRight ℂ 𝕄 A (1 : 𝕄)).intervalIntegral_comp_comm
      (μ := volume) (huc.intervalIntegrable (-1 / 2 : ℝ) τ)
    simp only [ContinuousLinearMap.mulLeftRight_apply, mul_one] at this
    exact this
  have hR : ∀ A : 𝕄, (∫ σ in (-1 / 2 : ℝ)..τ, u σ * A) = (∫ σ in (-1 / 2 : ℝ)..τ, u σ) * A := fun A ↦ by
    have := (ContinuousLinearMap.mulLeftRight ℂ 𝕄 (1 : 𝕄) A).intervalIntegral_comp_comm
      (μ := volume) (huc.intervalIntegrable (-1 / 2 : ℝ) τ)
    simp only [ContinuousLinearMap.mulLeftRight_apply, one_mul] at this
    exact this
  have hi1 : IntervalIntegrable (fun σ ↦ u τ * u σ) volume (-1 / 2 : ℝ) τ :=
    (continuous_const.mul huc).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun σ ↦ u σ * u τ) volume (-1 / 2 : ℝ) τ :=
    (huc.mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi1 hi2, hL, hR]

end RoundedClocksExt
