/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module

public import ContinuousEvolutions.Matching.Taylor

/-!
# The Taylor error on one unit
-/

public section
namespace ContinuousEvolutions
open Set MeasureTheory
open scoped ContDiff
local notation "I₀" => Icc (0 : ℝ) 1
local notation "𝕁" => Icc (-1 / 2 : ℝ) (1 / 2)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "Op" => E →L[ℂ] E

/-- **Lemma 3.5**. The Taylor remainders on the centered unit bound the distance
between the approximate evolution and the evolution in the rotating frame. -/
theorem approximateEvolution_sub_rotatingEvolution {K T : ℕ} (ht : 1 ≤ T) (hk : 1 ≤ K)
    {H : ℝ → Op} (herm : IsTimeDependentHamiltonian H) (sm : ContDiffOn ℝ K H I₀)
    {Y : ℕ → ℝ → Op} (hy : IsCorrections H Y K)
    {s : ℝ} (hs : s ∈ Icc (1 / (2 * (T : ℝ))) (1 - 1 / (2 * (T : ℝ)))) :
    ‖approximateEvolution Y K T s (1 / 2) - rotatingEvolution Y K T s (1 / 2)‖ ≤
      1 / (T : ℝ) ^ K * taylorError Y K T s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  let J := unitIntervalAt T s
  let U := correctedEvolution Y (k + 1) T
  let V := rotatingEvolution Y (k + 1) T s
  let Q := approximateEvolution Y (k + 1) T s
  let p (l : ℕ) := k + 1 - l
  let M (l : ℕ) := sSup ((fun t ↦ ‖derivOrder (p l) (Y l) t‖) '' J)
  let R (l : ℕ) (u : ℝ) := Y l (s + u / T) - ∑ j ∈ Finset.range (k - l + 1),
    ((u / T) ^ j / j.factorial : ℝ) • derivOrder j (Y l) s
  let z := 1 / (T : ℝ)
  have hTp : (0 : ℝ) < T := Nat.cast_pos.mpr ht
  have hz : 0 < z := one_div_pos.mpr hTp
  have hab : (-1 / 2 : ℝ) ≤ 1 / 2 := by norm_num
  have sub : J ⊆ I₀ := Icc_subset_Icc (sub_nonneg.mpr hs.1) (le_sub_iff_add_le.mp hs.2)
  have hx : MapsTo (fun u ↦ s + u / T) 𝕁 J := by
    simpa only [J, unitIntervalAt, id_eq, div_mul_eq_div_div, ← neg_div, sub_eq_add_neg] using
      ((monotone_id.div_const hTp.le).const_add s).mapsTo_Icc (a := -1 / 2) (b := 1 / 2)
  have hsJ : s ∈ J := by simpa using hx (show (0 : ℝ) ∈ 𝕁 by norm_num)
  have hU := ((correctedEvolution_path herm sm.continuousOn hy ht).centered_units ht).1 s hs
  have hQ := approximateEvolution_path herm hy (sub hsJ) T
  have hH := herm s (sub hsJ)
  have time (u : ℝ) : ((T : ℝ) * s + u) / T = s + u / T := by field_simp
  have cells : MapsTo (fun u ↦ (T : ℝ) * s + u) 𝕁
      (Icc (T * s - 1 / 2) (T * s + 1 / 2)) := by
    intro u hu
    constructor <;> linarith [hu.1, hu.2]
  let Uc := fun u ↦ evolutionBetween U (T * s + u) (T * s - 1 / 2)
  let P (t : ℝ) := correctedHamiltonian Y (k + 1) T (s + t / T)
  have path : IsUnitaryPath P Uc (-1 / 2) (1 / 2) := by
    simpa only [deriv_const_add (f := fun x : ℝ ↦ x), deriv_id'', one_smul,
      time, neg_div, ← sub_eq_add_neg, hU.2.1, star_one, mul_one] using
      IsUnitaryPath.reparam hU (f := fun t ↦ (T : ℝ) * s + t) (by fun_prop) cells hab
  let rotate (t : ℝ) := NormedSpace.exp ((t * Complex.I : ℂ) • adjointMap (H s))
  let 𝒜 (t : ℝ) := rotate t (P t - H s)
  let 𝒜K := truncatedGenerator Y (k + 1) T s
  have frame : IsUnitaryPath 𝒜 V (-1 / 2) (1 / 2) := by
    unfold V rotatingEvolution
    simp only [𝒜, rotate, exp_adjointMap_eq_conjH, hy.1]
    exact path.in_rotating_frame hH
  have reg (l : ℕ) (hl : l ≤ k) : ContDiffOn ℝ (p l) (Y l) I₀ := hy.regular sm l hl
  have cr (l : ℕ) (hl : l ≤ k) : ContinuousOn (R l) 𝕁 :=
    ((reg l hl).continuousOn.comp (by fun_prop) (hx.mono_right sub)).sub
      (continuousOn_finset_sum _ fun _ _ ↦ by fun_prop)
  have diff (t : ℝ) : 𝒜 t - 𝒜K t =
      rotate t (∑ l ∈ Finset.range (k + 1), z ^ l • R l t) := by
    let W := ∑ m ∈ Finset.Icc 1 k, z ^ m • taylorCoeff Y m s t
    have grouped : P t - (H s + W) = ∑ l ∈ Finset.range (k + 1), z ^ l • R l t := by
      have polynomial := taylor_coefficients Y k s z t
      rw [Finset.sum_range_succ', show z * t = t / T from one_div_mul_eq_div ..] at polynomial
      have hp : P t = ∑ l ∈ Finset.range (k + 1), z ^ l • Y l (s + t / T) := rfl
      simpa [hp, W, taylorCoeff_eq_sum,
        UnitaryProducts.PaperProof.sum_Icc_one_eq_sum_range, R, derivOrder, taylor_within_apply,
        div_eq_inv_mul, smul_sub, Finset.sum_sub_distrib, hy.1, add_comm]
        using congrArg (P t - ·) polynomial
    rw [← grouped, ← sub_sub]
    simp only [𝒜, 𝒜K, truncatedGenerator, Nat.add_sub_cancel, W, z, generatorCoeff, hy.1,
      rotate, map_sub, map_sum, ContinuousLinearMap.map_smul_of_tower]
  have cw l (hl : l ∈ Finset.range (k + 1)) :=
    (cr l (Finset.mem_range_succ_iff.mp hl)).const_smul (z ^ l)
  have csum := (continuousOn_finset_sum _ cw).norm
  have normDiff (t : ℝ) : ‖𝒜 t - 𝒜K t‖ = ‖∑ l ∈ Finset.range (k + 1), z ^ l • R l t‖ := by
    rw [diff]
    unfold rotate
    rw [mul_comm (t : ℂ), exp_adjointMap_apply, mul_comm Complex.I]
    apply norm_sandwich
    · simpa [evol, ← Complex.coe_smul, smul_smul] using evol_mem_unitary hH (-t)
    · simpa [evol, ← Complex.coe_smul, smul_smul, ← neg_smul] using evol_mem_unitary hH t
  have cDiff : ContinuousOn (fun t ↦ ‖𝒜 t - 𝒜K t‖) 𝕁 := csum.congr fun t _ ↦ normDiff t
  have comparison := duhamel hab (cDiff.intervalIntegrable_of_Icc hab) hQ frame
    fun t _ ↦ (norm_sub_rev (𝒜K t) (𝒜 t)).le
  calc
    ‖Q (1 / 2) - V (1 / 2)‖ ≤ ∫ t in (-1 / 2 : ℝ)..(1 / 2), ‖𝒜 t - 𝒜K t‖ := comparison
    _ = ∫ t in (-1 / 2 : ℝ)..(1 / 2), ‖∑ l ∈ Finset.range (k + 1), z ^ l • R l t‖ :=
      intervalIntegral.integral_congr fun t _ ↦ normDiff t
    _ ≤ ∑ l ∈ Finset.range (k + 1), z ^ l * cellL1 (R l) := by
      have ck l hl := (cw l hl).norm.intervalIntegrable_of_Icc (μ := volume) hab
      have triangle := intervalIntegral.integral_mono_on hab (csum.intervalIntegrable_of_Icc hab)
        ((continuousOn_finset_sum _ fun l hl ↦ (cw l hl).norm).intervalIntegrable_of_Icc
          (μ := volume) hab) (fun t _ ↦ norm_sum_le ..)
      rw [intervalIntegral.integral_finset_sum ck] at triangle
      simpa only [cellL1, norm_smul, Real.norm_of_nonneg (pow_nonneg hz.le _),
        intervalIntegral.integral_const_mul] using triangle
    _ ≤ ∑ l ∈ Finset.range (k + 1), z ^ l * (M l / (p l).factorial) *
        ∫ u in (-1 / 2 : ℝ)..(1 / 2), (|u| / T) ^ p l := by
      refine Finset.sum_le_sum fun l hl ↦ ?_
      have le := Finset.mem_range_succ_iff.mp hl
      rw [mul_assoc, ← intervalIntegral.integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hz.le l)
      refine intervalIntegral.integral_mono_on hab
        ((cr l le).norm.intervalIntegrable_of_Icc hab) (Continuous.intervalIntegrable
          (by fun_prop) _ _) fun u hu ↦ ?_
      have hp : p l = k - l + 1 := Nat.sub_add_comm le
      have smooth := reg l le
      rw [hp] at smooth
      have point := norm_sub_taylorWithinEval_le smooth (sub hsJ) (sub (hx hu))
        (M := M l) (fun t ht ↦ by
          have hc := smooth.continuousOn_iteratedDerivWithin (m := k - l + 1) le_rfl
            (uniqueDiffOn_Icc zero_lt_one)
          unfold M
          rw [hp]
          exact (hc.norm.mono sub).le_sSup_image_Icc
            (uIcc_subset_Icc (hx hu) hsJ ht))
      simp only [taylor_within_apply, add_sub_cancel_left, ← div_eq_inv_mul,
        abs_div, abs_of_pos hTp] at point
      refine point.trans_eq ?_
      rw [hp]
      ring
    _ = _ := by
      rw [taylorError, taylorSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have le := (Finset.mem_range.mp hl).le
      have degree : l + p l = k + 1 := Nat.add_sub_of_le le
      calc
        _ = z ^ (l + p l) * M l *
            (∫ u in (-1 / 2 : ℝ)..(1 / 2), |u| ^ p l / (p l).factorial) := by
          simp_rw [div_pow]
          rw [intervalIntegral.integral_div, intervalIntegral.integral_div, pow_add]
          unfold z
          ring
        _ = _ := by
          rw [degree, integral_taylor_weight, derivativeWeight, Nat.succ_sub le]
          unfold z M p J
          simp only [Nat.succ_eq_add_one]
          ring

end ContinuousEvolutions
