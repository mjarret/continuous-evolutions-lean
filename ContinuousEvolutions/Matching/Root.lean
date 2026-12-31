/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Matching.Regularity

/-!
# The positive root and its uniform bound
-/

@[expose] public noncomputable section
namespace ContinuousEvolutions
open Filter Set

local notation "I₀" => Icc (0 : ℝ) 1

/-- The inverse powers with nonnegative weights have a unique crossing of one
as soon as at least one weight of positive degree is positive. -/
theorem inverse_power_sum_crossing (K : ℕ) (a : ℕ → ℝ) (ha : 0 ≤ a)
    (hne : ¬ EqOn a 0 (Finset.Icc 1 K)) :
    let f := fun x : ℝ ↦ ∑ m ∈ Finset.Icc 1 K, a m * x⁻¹ ^ m
    StrictAntiOn f (Ioi 0) ∧ ∃ L ∈ Ioi 0, f L = 1 := by
  intro f
  obtain ⟨k, hk, hka⟩ : ∃ k ∈ Finset.Icc 1 K, a k ≠ 0 := by
    simpa only [EqOn, not_forall, exists_prop, Pi.zero_apply, Finset.mem_coe] using hne
  have hk0 : k ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hk).1
  have hpos : 0 < a k := lt_of_le_of_ne (ha k) (Ne.symm hka)
  constructor
  · intro x hx y hy hxy
    have hlt := (inv_lt_inv₀ (mem_Ioi.mp hy) (mem_Ioi.mp hx)).mpr hxy
    have hy0 := (inv_pos.mpr (mem_Ioi.mp hy)).le
    exact Finset.sum_lt_sum
      (fun m _ ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hlt.le m) (ha m))
      ⟨k, hk, mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt hy0 hk0) hpos⟩
  -- In the reciprocal variable the sum is a polynomial continuous even at zero.
  let g (r : ℝ) := ∑ m ∈ Finset.Icc 1 K, a m * r ^ m
  have hc : Continuous g := by
    unfold g
    fun_prop
  have low : g 0 = 0 := Finset.sum_eq_zero fun m hm ↦ by
    rw [zero_pow (Nat.ne_of_gt (Finset.mem_Icc.mp hm).1), mul_zero]
  have high : Tendsto g atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (Tendsto.const_mul_atTop hpos (tendsto_pow_atTop hk0))
    filter_upwards [eventually_ge_atTop 0] with r hr
    exact Finset.single_le_sum (fun m _ ↦ mul_nonneg (ha m) (pow_nonneg hr m)) hk
  obtain ⟨r, hr, eq⟩ := isPreconnected_Ioi.intermediate_value_Ioi
    (le_principal_iff.mpr self_mem_nhdsWithin) (le_principal_iff.mpr (Ioi_mem_atTop _))
    hc.continuousOn (hc.continuousWithinAt (s := Ioi 0) (x := 0)) high
    (mem_Ioi.mpr (low.trans_lt zero_lt_one))
  refine ⟨r⁻¹, ?_, ?_⟩
  · exact mem_Ioi.mpr (inv_pos.mpr (mem_Ioi.mp hr))
  · simpa only [f, inv_inv] using eq

variable {A : Type*} [CStarAlgebra A]

/-- The zero case and the unique positive root in the product bound. -/
theorem root_succ_spec (Y : ℕ → ℝ → A) (K : ℕ) (s : ℝ) :
    let α := alpha Y s
    let L := root Y (K + 1) s
    let f := fun x : ℝ ↦ ∑ m ∈ Finset.Icc 1 K, α m * x⁻¹ ^ m
    (L = 0 ↔ ∀ m ∈ Finset.Icc 1 K, α m = 0) ∧
    ((¬ ∀ m ∈ Finset.Icc 1 K, α m = 0) →
      0 < L ∧ f L = 1 ∧ ∀ x > 0, f x = 1 → x = L) ∧
    ∀ x > 0, f x ≤ 1 → L ≤ x := by
  classical
  intro α L f
  by_cases h : ∀ m ∈ Finset.Icc 1 K, α m = 0
  · have hL : L = 0 := by
      unfold L root
      rw [Nat.add_sub_cancel, dif_neg]
      rintro ⟨x, _, hx⟩
      have z : f x = 0 := Finset.sum_eq_zero fun m hm ↦ by rw [h m hm, zero_mul]
      exact zero_ne_one (z.symm.trans hx)
    refine ⟨iff_of_true hL h, ?_, ?_⟩
    · intro hn
      exact (hn h).elim
    · intro x hx _
      exact hL.le.trans hx.le
  have crossing := inverse_power_sum_crossing K α (fun _ ↦ cellL1_nonneg _) h
  obtain ⟨hr, he⟩ : L ∈ Ioi 0 ∧ f L = 1 := by
    unfold L root
    rw [Nat.add_sub_cancel, dif_pos crossing.2]
    exact crossing.2.choose_spec
  refine ⟨iff_of_false (mem_Ioi.mp hr).ne' h, ?_, ?_⟩
  · intro _
    refine ⟨hr, he, ?_⟩
    intro x hx ex
    exact crossing.1.injOn hx hr (ex.trans he.symm)
  · intro x hx hle
    exact (crossing.1.le_iff_ge hx hr).mp (hle.trans_eq he.symm)

/-- The root at each center is nonnegative. -/
theorem root_nonneg (Y : ℕ → ℝ → A) (K : ℕ) (s : ℝ) : 0 ≤ root Y (K + 1) s := by
  obtain ⟨zero, pos, _⟩ := root_succ_spec Y K s
  by_cases h : root Y (K + 1) s = 0
  · exact h.ge
  exact (pos (mt zero.mpr h)).1.le

/-- At each center L is at most the larger of one and the sum of the αₘ. -/
theorem root_le_max_sum (Y : ℕ → ℝ → A) (K : ℕ) (s : ℝ) :
    root Y (K + 1) s ≤ max 1 (∑ m ∈ Finset.Icc 1 K, alpha Y s m) := by
  let x := max 1 (∑ m ∈ Finset.Icc 1 K, alpha Y s m)
  have hx : 1 ≤ x := le_max_left ..
  have pos := zero_lt_one.trans_le hx
  apply (root_succ_spec Y K s).2.2 x pos
  calc
    ∑ m ∈ Finset.Icc 1 K, alpha Y s m * x⁻¹ ^ m
        ≤ ∑ m ∈ Finset.Icc 1 K, alpha Y s m * x⁻¹ := by
      refine Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left ?_ (cellL1_nonneg _)
      simpa only [pow_one] using pow_le_pow_of_le_one (inv_nonneg.mpr pos.le)
        (inv_le_one_of_one_le₀ hx) (Finset.mem_Icc.mp hm).1
    _ ≤ 1 := by
      rw [← Finset.sum_mul, ← div_eq_mul_inv, div_le_one pos]
      exact le_max_right ..

/-- The root bound is uniform for any corrections. -/
theorem root_bddAbove {H : ℝ → A} {Y : ℕ → ℝ → A} {K : ℕ}
    (sm : ContDiffOn ℝ (K + 1 : ℕ) H I₀) (hy : IsCorrections H Y (K + 1)) :
    BddAbove (root Y (K + 1) '' I₀) := by
  let a (m : ℕ) := (fun s ↦ alpha Y s m) '' I₀
  have bounded (m : ℕ) (hm : m ∈ Finset.Icc 1 K) : BddAbove (a m) := by
    refine ⟨∑ l ∈ Finset.range (m + 1), derivativeNorm (Y l) (m - l),
      forall_mem_image.mpr fun s hs ↦ ?_⟩
    unfold alpha
    refine cellL1_le (f := taylorCoeff Y m s) (by unfold taylorCoeff; fun_prop) fun t ht ↦ ?_
    rw [taylorCoeff_eq_sum]
    refine norm_sum_le_of_le _ fun l hl ↦ ?_
    have hmK := (Finset.mem_Icc.mp hm).2
    have reg := hy.regular sm l ((Finset.mem_range_succ_iff.mp hl).trans hmK)
    have ht1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
      (le_derivativeNorm (n := m - l) (reg.of_le (Nat.cast_le.mpr (by omega))) hs)
    exact (div_le_self (by positivity) (Nat.one_le_cast.mpr (Nat.factorial_pos _))).trans
      (pow_le_one₀ (abs_nonneg _) ht1)
  refine ⟨max 1 (∑ m ∈ Finset.Icc 1 K, sSup (a m)), forall_mem_image.mpr fun s hs ↦ ?_⟩
  exact (root_le_max_sum Y K s).trans (max_le_max le_rfl (Finset.sum_le_sum fun m hm ↦
    le_csSup (bounded m hm) (mem_image_of_mem _ hs)))

/-- **Definition 3.1**. The root is zero exactly when all the weights vanish.
Otherwise it is the unique positive root of the equation for L. -/
theorem root_spec (Y : ℕ → ℝ → A) {K : ℕ} (hK : 1 ≤ K) (s : ℝ) :
    let f := fun x : ℝ ↦ ∑ m ∈ Finset.Icc 1 (K - 1), alpha Y s m * x⁻¹ ^ m
    (root Y K s = 0 ↔ ∀ m ∈ Finset.Icc 1 (K - 1), alpha Y s m = 0) ∧
      ((¬ ∀ m ∈ Finset.Icc 1 (K - 1), alpha Y s m = 0) →
        0 < root Y K s ∧ f (root Y K s) = 1 ∧ ∀ x > 0, f x = 1 → x = root Y K s) := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  exact ⟨(root_succ_spec Y k s).1, (root_succ_spec Y k s).2.1⟩

end ContinuousEvolutions
end
