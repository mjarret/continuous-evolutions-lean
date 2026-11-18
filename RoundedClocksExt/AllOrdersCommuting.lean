/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersSecondOrder

/-!
# All orders: the commuting case (Proposition `comm`, orders one and two)

Proposition `comm` of `analysis/higher-order/allorders.tex`: if all `H(s)` commute, then
`Φ_{2k+1} = 0` and `Φ_{2k} = (2 - 2^{2k}) B_{2k} / ((2k)! 4^k) H^{(2k)}`; in particular `Φ₂ = -H''/24`.
This file proves the first two orders from the closed forms of `AllOrdersFirstOrder` and
`AllOrdersSecondOrder`:

* `commute_derivWithin`: the derivative (within `D`) of a family commuting with `Z` commutes with `Z`;
* `conjH_of_commute`, `adFunC_of_commute`, `cellAvgInv_of_commute`: on matrices commuting with `H`,
  `e^{iτH} · e^{-iτH}`, `f(ad_H)` and `κ̂(ad_H)` act as `1`, `f(0)` and `1`;
* `PhiOn_one_eq_zero_of_commute`: `Φ₁ = 0`;
* `PhiOn_two_eq_of_commute`: `Φ₂ = -H''/24`.

The all-orders statement (Bernoulli coefficients) is not proved here.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## Commutation and the within-derivative -/

/-- If `H(t)` commutes with `Z` for all `t ∈ D`, so does `H'(s)` (derivative within `D`, `s ∈ D`,
`D` with unique differentiability). -/
theorem commute_derivWithin {D : Set ℝ} (hD : UniqueDiffOn ℝ D) {H : ℝ → 𝕄}
    (hH : DifferentiableOn ℝ H D) {Z : 𝕄} (hc : ∀ t ∈ D, Commute (H t) Z) {s : ℝ} (hs : s ∈ D) :
    Commute (derivWithin H D s) Z := by
  have h1 : HasDerivWithinAt (fun t ↦ H t * Z - Z * H t)
      (derivWithin H D s * Z - Z * derivWithin H D s) D s :=
    ((hH s hs).hasDerivWithinAt.mul_const Z).sub ((hH s hs).hasDerivWithinAt.const_mul Z)
  have hEq : EqOn (fun t ↦ H t * Z - Z * H t) (fun _ ↦ (0 : 𝕄)) D := fun t ht ↦ by
    simp [(hc t ht).eq]
  have h0 : HasDerivWithinAt (fun t ↦ H t * Z - Z * H t) 0 D s :=
    (hasDerivWithinAt_const s D (0 : 𝕄)).congr hEq (hEq hs)
  have := h1.derivWithin (hD s hs)
  rw [h0.derivWithin (hD s hs)] at this
  exact sub_eq_zero.mp this.symm

/-! ## Functions of `ad_H` on commuting matrices -/

/-- `e^{iτH} Y e^{-iτH} = Y` when `Y` commutes with `H`. -/
theorem conjH_of_commute {H Y : 𝕄} (h : Commute Y H) (τ : ℝ) : conjH H Y τ = Y := by
  have h1 : Commute Y (evol H τ) := ((h.smul_right (-I)).smul_right τ).exp_right
  unfold conjH
  rw [mul_assoc, h1.eq, ← mul_assoc, ← evol_add, neg_add_cancel, evol_zero, one_mul]

/-- On the commutant of `H`, `f(ad_H) Y = f(0) Y` (`Killing.Resolution.fAd_of_commute`). -/
theorem adFunC_of_commute {H U Y : 𝕄} {lam : Fin d → ℝ} (hUU : star U * U = 1)
    (hUU' : U * star U = 1) (hHU : H = U * diagonal (fun i ↦ (lam i : ℂ)) * star U)
    (hY : Commute Y H) (f : ℝ → ℂ) : adFunC U lam f Y = f 0 • Y := by
  rw [adFunC_eq_fAd hUU hUU',
    Killing.Resolution.fAd_of_commute _ _ (by rw [Killing.Resolution.ofUnitary_H hUU hUU' _ hHU]; exact hY.eq.symm)]

/-- `S(ad_H) Y = Y` when `Y` commutes with `H`. -/
theorem cellAvgL_of_commute {H Y : 𝕄} (hY : Commute Y H) : cellAvgL H Y = Y := by
  rw [cellAvgL_apply, cellAvg]
  simp_rw [conjH_of_commute hY]
  rw [intervalIntegral.integral_const]
  norm_num

/-- `κ̂(ad_H) Y = Y` when `Y` commutes with `H` (and `S(ad_H)` is invertible). -/
theorem cellAvgInv_of_commute {H Y : 𝕄} (hunit : IsUnit (cellAvgL H)) (hY : Commute Y H) :
    cellAvgInv H Y = Y := by
  conv_lhs => rw [← cellAvgL_of_commute hY]
  exact cellAvgInv_cellAvgL hunit Y

theorem cellTau2_zero : cellTau2 0 = 1 / 12 := by
  unfold cellTau2
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  have : (fun τ : ℝ ↦ ((τ : ℂ) ^ 2)) = fun τ : ℝ ↦ ((τ ^ 2 : ℝ) : ℂ) := by
    funext τ; push_cast; rfl
  rw [this, intervalIntegral.integral_ofReal, integral_pow]
  norm_num

/-! ## The commuting case, orders one and two -/

/-- **Proposition `comm`, order one.** If all `H(t)`, `t ∈ D`, commute, then `Φ₁ = 0` on `D`. -/
theorem PhiOn_one_eq_zero_of_commute {D : Set ℝ} (hD : UniqueDiffOn ℝ D) (H : ℝ → 𝕄)
    (hH : ∀ s ∈ D, (H s).IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ D) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hsm : ContDiffOn ℝ ∞ H D) (hcomm : ∀ s ∈ D, ∀ t ∈ D, Commute (H s) (H t)) {s : ℝ}
    (hs : s ∈ D) : PhiOn D H 1 s = 0 := by
  have hR := Killing.Resolution.ofHermitian_H (hH s hs)
  have hY : Commute (derivWithin H D s) (H s) :=
    commute_derivWithin hD (hsm.differentiableOn (by simp)) (fun t ht ↦ hcomm t ht s hs) hs
  rw [PhiOn_one_eq_fAd D H s _ hR fun p q ↦ (hwidth s hs p q).trans_lt hw,
    Killing.Resolution.fAd_of_commute _ _ (by rw [hR]; exact hY.eq.symm)]
  simp [cellSinc'_zero]

/-- **Proposition `comm`, order two.** If all `H(t)`, `t ∈ D`, commute, then `Φ₂ = -H''/24` on `D`. -/
theorem PhiOn_two_eq_of_commute {D : Set ℝ} (hD : UniqueDiffOn ℝ D) (H : ℝ → 𝕄)
    (hH : ∀ s ∈ D, (H s).IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ D) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hsm : ContDiffOn ℝ ∞ H D) (hcomm : ∀ s ∈ D, ∀ t ∈ D, Commute (H s) (H t)) {s : ℝ}
    (hs : s ∈ D) : PhiOn D H 2 s = (-(1 / 24) : ℂ) • iteratedDerivWithin 2 H D s := by
  have hHs := hH s hs
  have hUU : star (hHs.eigenvectorUnitary : 𝕄) * (hHs.eigenvectorUnitary : 𝕄) = 1 :=
    Unitary.coe_star_mul_self _
  have hUU' : (hHs.eigenvectorUnitary : 𝕄) * star (hHs.eigenvectorUnitary : 𝕄) = 1 :=
    Unitary.coe_mul_star_self _
  have hHU := eigen_decomp_of_isHermitian hHs
  have hlam : ∀ p q, |hHs.eigenvalues p - hHs.eigenvalues q| < 2 * π := fun p q ↦
    (hwidth s hs p q).trans_lt hw
  have hunit := isUnit_cellAvgL hUU hUU' hHU hlam
  -- derivatives commute with the family
  have hdiff : DifferentiableOn ℝ H D := hsm.differentiableOn (by simp)
  have hH1 : ∀ t ∈ D, Commute (derivWithin H D t) (H s) := fun t ht ↦
    commute_derivWithin hD hdiff (fun t' ht' ↦ hcomm t' ht' s hs) ht
  have hdiff' : DifferentiableOn ℝ (derivWithin H D) D :=
    ((contDiffOn_infty_iff_derivWithin hD).1 hsm).2.differentiableOn (by simp)
  have hH2 : Commute (iteratedDerivWithin 2 H D s) (H s) := by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact commute_derivWithin hD hdiff' hH1 hs
  -- `Φ₁ = 0` on `D`, hence `Φ₁' = 0`
  have hΦ1 : EqOn (PhiOn D H 1) (fun _ ↦ (0 : 𝕄)) D := fun t ht ↦
    PhiOn_one_eq_zero_of_commute hD H hH hw hwidth hsm hcomm ht
  have hΦ1' : derivWithin (PhiOn D H 1) D s = 0 := by
    rw [derivWithin_congr hΦ1 (hΦ1 hs), derivWithin_fun_const]
    rfl
  -- `u₁(τ) = τ H'`, so the commutator integrand vanishes
  have hu : ∀ τ, uCoeffOn D H (truncPhiOn D H 2) 1 s τ = (τ : ℂ) • derivWithin H D s := by
    intro τ
    rw [uCoeffOn, vCoeffOn_one_trunc2, hΦ1 hs, add_zero, conjH_smul,
      conjH_of_commute (hH1 s hs)]
  have hdbl : (∫ τ₁ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ∫ τ₂ in (-1 / 2 : ℝ)..τ₁,
      (uCoeffOn D H (truncPhiOn D H 2) 1 s τ₁ * uCoeffOn D H (truncPhiOn D H 2) 1 s τ₂ -
        uCoeffOn D H (truncPhiOn D H 2) 1 s τ₂ * uCoeffOn D H (truncPhiOn D H 2) 1 s τ₁)) = 0 := by
    have : ∀ τ₁ τ₂ : ℝ, uCoeffOn D H (truncPhiOn D H 2) 1 s τ₁ * uCoeffOn D H (truncPhiOn D H 2) 1 s τ₂ -
        uCoeffOn D H (truncPhiOn D H 2) 1 s τ₂ * uCoeffOn D H (truncPhiOn D H 2) 1 s τ₁ = 0 := by
      intro τ₁ τ₂
      rw [hu, hu, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (τ₂ : ℂ), sub_self]
    simp_rw [this]
    simp
  rw [PhiOn_two_eq H hH hw hwidth hs hUU hUU' hHU hlam, hΦ1',
    adFunC_of_commute hUU hUU' hHU (Commute.zero_left _), smul_zero, smul_zero, add_zero,
    hdbl, smul_zero, add_zero, adFunC_of_commute hUU hUU' hHU hH2, smul_smul, cellAvgInv_smul hunit,
    cellAvgInv_of_commute hunit hH2, cellSinc'', cellTau2_zero]
  congr 1
  norm_num

/-! ## All within-derivatives of a commuting family commute -/

/-- `H^{(j)}(s)` commutes with `H(t)` for all `s, t ∈ D`. -/
theorem commute_iteratedDerivWithin_left {D : Set ℝ} (hD : UniqueDiffOn ℝ D) {H : ℝ → 𝕄}
    (hsm : ContDiffOn ℝ ∞ H D) (hcomm : ∀ s ∈ D, ∀ t ∈ D, Commute (H s) (H t)) :
    ∀ j, ∀ s ∈ D, ∀ t ∈ D, Commute (iteratedDerivWithin j H D s) (H t) := by
  intro j
  induction j with
  | zero => intro s hs t ht; rw [iteratedDerivWithin_zero]; exact hcomm s hs t ht
  | succ j ih =>
    intro s hs t ht
    have e : iteratedDerivWithin (j + 1) H D = derivWithin (iteratedDerivWithin j H D) D :=
      funext fun x ↦ iteratedDerivWithin_succ
    rw [e]
    exact commute_derivWithin hD ((contDiffOn_iteratedDerivWithin hD hsm j).differentiableOn
      (by simp)) (fun t' ht' ↦ ih t' ht' t ht) hs

/-- **All within-derivatives of a commuting family commute pairwise**: `[H^{(j)}(s), H^{(k)}(t)] = 0`
for all `j, k` and `s, t ∈ D`. -/
theorem commute_iteratedDerivWithin {D : Set ℝ} (hD : UniqueDiffOn ℝ D) {H : ℝ → 𝕄}
    (hsm : ContDiffOn ℝ ∞ H D) (hcomm : ∀ s ∈ D, ∀ t ∈ D, Commute (H s) (H t)) :
    ∀ j k, ∀ s ∈ D, ∀ t ∈ D,
      Commute (iteratedDerivWithin j H D s) (iteratedDerivWithin k H D t) := by
  intro j k
  induction k with
  | zero =>
    intro s hs t ht
    rw [iteratedDerivWithin_zero]
    exact commute_iteratedDerivWithin_left hD hsm hcomm j s hs t ht
  | succ k ih =>
    intro s hs t ht
    have e : iteratedDerivWithin (k + 1) H D = derivWithin (iteratedDerivWithin k H D) D :=
      funext fun x ↦ iteratedDerivWithin_succ
    rw [e]
    exact (commute_derivWithin hD ((contDiffOn_iteratedDerivWithin hD hsm k).differentiableOn
      (by simp)) (fun t' ht' ↦ (ih s hs t' ht').symm) ht).symm

end RoundedClocksExt
