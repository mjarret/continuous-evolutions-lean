/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Matching.Root

/-!
# Subtraction of the weighted Dyson recursion
-/

noncomputable section
namespace ContinuousEvolutions
open Finset
local notation "𝕁" => Set.Icc (-1 / 2 : ℝ) (1 / 2)

-- In the positive-order Dyson sum, (q,m) corresponds to (m,p) with q = p + m.
/-- For j ≤ K, summing F(m, q − m) over 1 ≤ m ≤ q ≤ j is the same as summing F(m,p) over
1 ≤ m ≤ K and p ≥ 0 with m + p ≤ j. -/
private theorem dyson_reindex {A : Type*} [AddCommMonoid A] {j K : ℕ} (hj : j ≤ K) (F : ℕ → ℕ → A) :
    (∑ q ∈ Icc 1 j, ∑ m ∈ Icc 1 q, F m (q - m)) =
      ∑ m ∈ Icc 1 K, ∑ p ∈ range (j + 1 - m), F m p := by
  simp_rw [UnitaryProducts.PaperProof.sum_Icc_one_eq_sum_range, Nat.add_sub_add_right]
  rw [sum_range_diag_flip j (fun m p ↦ F (m + 1) p)]
  refine sum_subset (range_mono hj) fun m _ hm ↦ ?_
  simp [Nat.sub_eq_zero_of_le (le_of_not_gt (mt mem_range.mpr hm))]

/-- V solves the integral equation whose generator has the terms x𝒜₁ + ⋯ + x^(K−1)𝒜_(K−1). -/
public abbrev SolvesTruncatedEquation {A : Type*} [CStarAlgebra A] (𝒜 : ℕ → C(𝕁, A))
    (V : C(𝕁, A)) (K : ℕ) (x : ℝ) : Prop :=
  V = 1 + (-Complex.I) • primitive ((∑ m ∈ Icc 1 (K - 1), x ^ m • 𝒜 m) * V)

/-- The coefficients 𝒟 satisfy the recursion of equation (3.11) at every order q ≥ 1. -/
public abbrev SatisfiesDysonRecursion {A : Type*} [CStarAlgebra A] (𝒜 𝒟 : ℕ → C(𝕁, A)) : Prop :=
  ∀ q, 1 ≤ q → 𝒟 q = (-Complex.I) • ∑ m ∈ Icc 1 q, primitive (𝒜 m * 𝒟 (q - m))

/-- **Lemma 3.7**. Subtracting (3.11) from (3.9) gives the integral equation for
the weighted remainders `Vtail` = Ṽⱼ. Here x = 1/T, r = L/T and y = 1/L. -/
public theorem dyson_remainder {A : Type*} [CStarAlgebra A] {K : ℕ}
    (𝒜 𝒟 : ℕ → C(𝕁, A)) (Vtilde : C(𝕁, A)) (x : ℝ)
    (vol : SolvesTruncatedEquation 𝒜 Vtilde K x)
    (base : 𝒟 0 = 1)
    (step : SatisfiesDysonRecursion 𝒜 𝒟)
    {r y : ℝ} (split : x = y * r) {j : ℕ} (hj : j < K) :
    let d (q : ℕ) := x ^ q • 𝒟 q
    let R (i : ℕ) := Vtilde - ∑ q ∈ range (K - i), d q
    let Vtail (i : ℕ) := r ^ i • R i
    Vtail j = (-Complex.I) • ∑ m ∈ Icc 1 (K - 1), y ^ m • primitive (𝒜 m * Vtail (j + m)) := by
  intro d R Vtail
  letI : IsScalarTower ℝ C(𝕁, A) C(𝕁, A) := ContinuousMap.instIsScalarTower_1
  let X (m : ℕ) := x ^ m • 𝒜 m
  let integrate := (-Complex.I) • primitive (E := A)
  have start : d 0 = 1 := by simp [d, base]
  have dyson (q : ℕ) (hq : 1 ≤ q) :
      d q = integrate (∑ m ∈ Icc 1 q, X m * d (q - m)) := by
    unfold d X
    rw [step q hq, ← map_sum, smul_comm, ← map_smul, Finset.smul_sum]
    refine congrArg integrate (sum_congr rfl fun m hm ↦ ?_)
    rw [smul_mul_smul_comm, ← pow_add, Nat.add_sub_of_le (mem_Icc.mp hm).2]
  have evolution : Vtilde = 1 + integrate ((∑ m ∈ Icc 1 (K - 1), X m) * Vtilde) := vol
  have subtract : R j = integrate (∑ m ∈ Icc 1 (K - 1), X m * Vtilde) -
      ∑ q ∈ Icc 1 (K - 1 - j), integrate (∑ m ∈ Icc 1 q, X m * d (q - m)) := by
    unfold R
    rw [show K - j = K - 1 - j + 1 by omega, sum_range_succ', start, add_comm]
    conv_lhs => rw [evolution]
    rw [add_sub_add_left_eq_sub, sum_mul, ← UnitaryProducts.PaperProof.sum_Icc_one_eq_sum_range]
    congr 1
    exact sum_congr rfl fun q hq ↦ dyson q (mem_Icc.mp hq).1
  have collect : R j = integrate (∑ m ∈ Icc 1 (K - 1), X m * R (j + m)) := by
    rw [subtract, ← map_sum, ← map_sub]
    rw [dyson_reindex (Nat.sub_le (K - 1) j) (fun m p ↦ X m * d p)]
    simp only [R, mul_sub, mul_sum, sum_sub_distrib, ← Nat.sub_sub,
      show K - j = K - 1 - j + 1 by omega]
  unfold Vtail
  rw [collect]
  change r ^ j • ((-Complex.I) • primitive (∑ m ∈ Icc 1 (K - 1), X m * R (j + m))) = _
  rw [map_sum, smul_comm, Finset.smul_sum]
  refine congrArg ((-Complex.I) • ·) (sum_congr rfl fun m _ ↦ ?_)
  have powers : r ^ j * x ^ m = y ^ m * r ^ (j + m) := by
    rw [split, mul_pow, pow_add, mul_left_comm]
  simp only [X, smul_mul_assoc, mul_smul_comm, map_smul, smul_smul, powers]

/-- The integral of a product is bounded by the integral of the first norm
times the supremum of the second. -/
public theorem norm_primitive_mul_le {A : Type*} [CStarAlgebra A] (f : ℝ → A)
    (hf : Continuous f) (W : C(𝕁, A)) :
    let g : C(𝕁, A) := ⟨fun t ↦ f t, hf.continuousOn.restrict⟩
    ‖primitive (g * W)‖ ≤ cellL1 f * ‖W‖ := by
  intro g
  refine (ContinuousMap.norm_le _ (mul_nonneg (cellL1_nonneg f) (norm_nonneg W))).mpr fun t ↦ ?_
  let πJ := Set.projIcc (-1 / 2 : ℝ) (1 / 2) (by norm_num)
  change ‖∫ u in (-1 / 2 : ℝ)..t.val, f (πJ u) * W (πJ u)‖ ≤ _
  have inc : (∫ u in (-1 / 2 : ℝ)..t.val, ‖f u‖) ≤ cellL1 f :=
    intervalIntegral.integral_mono_interval le_rfl t.2.1 t.2.2
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (hf.norm.intervalIntegrable ..)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right inc (norm_nonneg W))
  rw [← intervalIntegral.integral_mul_const]
  refine intervalIntegral.norm_integral_le_of_norm_le t.2.1
    (Filter.Eventually.of_forall fun v hv ↦ ?_)
    ((hf.norm.mul continuous_const).intervalIntegrable ..)
  have hvJ : v ∈ 𝕁 := ⟨hv.1.le, hv.2.trans t.2.2⟩
  simp only [πJ, Set.projIcc_of_mem _ hvJ]
  exact norm_mul_le_of_le le_rfl (W.norm_coe_le_norm _)

/-- When the positive orders below K vanish at the endpoint, Ṽⱼ there equals
rʲ times the difference between Ṽ and the identity for j < K. -/
public theorem weighted_endpoint {A : Type*} [CStarAlgebra A] (U : C(𝕁, A))
    (d : ℕ → C(𝕁, A)) (base : d 0 = 1) {K j : ℕ} (hj : j < K)
    (t : 𝕁) (cancel : VanishesFromOneBelow (fun q ↦ d q t) K) (r x : ℝ) :
    (r ^ j • (U - ∑ q ∈ range (K - j), x ^ q • d q)) t = r ^ j • (U t - 1) := by
  simp only [ContinuousMap.smul_apply, ContinuousMap.sub_apply, ContinuousMap.sum_apply]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.sub_pos_of_lt hj))]
  · simp [base]
  intro q hq ne
  have zero : d q t = 0 :=
    cancel q (Nat.pos_of_ne_zero ne) ((mem_range.mp hq).trans_le (Nat.sub_le ..))
  rw [zero, smul_zero]

/-- After summing over j, the two overlapping ranges cancel. -/
public theorem cancel_shift (f : ℕ → ℝ) (k m : ℕ) :
    (∑ j ∈ range k, f (j + m)) - ∑ j ∈ range k, f j =
      (∑ j ∈ range m, f (k + j)) - ∑ j ∈ range m, f j := by
  simp_rw [Nat.add_comm _ m]
  rw [← sum_range_add_sub_sum_range, ← sum_range_add_sub_sum_range,
    Nat.add_comm m k, sub_right_comm]

end ContinuousEvolutions
end
