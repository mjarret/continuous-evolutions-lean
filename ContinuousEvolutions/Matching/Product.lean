/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Matching.Root

/-!
# Reduction to centered units and uniform bounds at fixed order
-/

noncomputable section
namespace ContinuousEvolutions
open Set
local notation "I₀" => Icc (0 : ℝ) 1
variable {A : Type*} [CStarAlgebra A]

/-- **Equation (3.4)**. The interior product error is at most the sum of the
unit errors, including the empty product at T = 1. -/
public theorem norm_interiorProduct_sub_evolution_le {T K : ℕ} (ht : 1 ≤ T) {H : ℝ → A}
    (herm : IsTimeDependentHamiltonian H) (hc : ContinuousOn H I₀)
    {Y : ℕ → ℝ → A} (hy : IsCorrections H Y K) :
    ‖interiorProduct (sample H) T - interiorEvolution Y K T‖ ≤
      ∑ j ∈ Finset.Icc 1 (T - 1), ‖sample H (j / T) - unitEvolution Y K T (j / T)‖ := by
  let U := correctedEvolution Y K T
  let edge (i : ℕ) := U (i + 1 / 2)
  let cell (i : ℕ) := edge (i + 1) * star (edge i)
  have unit (i : ℕ) (hi : i ≤ T - 1) : edge i ∈ unitary A := by
    have h : (i : ℝ) + 1 ≤ T := by exact_mod_cast (show i + 1 ≤ T by omega)
    exact (correctedEvolution_path herm hc hy ht).2.2.1 _ ⟨by positivity, by linarith⟩
  have comp (n : ℕ) (hn : n ≤ T - 1) :
      orderedProd n (fun i ↦ cell i.val) = edge n * star (edge 0) := by
    induction n with
    | zero => exact (Unitary.mul_star_self_of_mem (unit 0 hn)).symm
    | succ n ih =>
      have prev := Nat.le_of_succ_le hn
      simp only [orderedProd, Fin.val_last, Fin.val_castSucc, ih prev]
      rw [show cell n = edge (n + 1) * star (edge n) from rfl, ← mul_assoc,
        mul_assoc _ (star (edge n)), Unitary.star_mul_self_of_mem (unit n prev), mul_one]
  have full : orderedProd (T - 1) (fun i ↦ cell i.val) = interiorEvolution Y K T := by
    rw [comp _ le_rfl]
    unfold edge
    rw [Nat.cast_sub ht, Nat.cast_one, Nat.cast_zero, zero_add,
      show (T : ℝ) - 1 + 1 / 2 = T - 1 / 2 by ring]
    rfl
  have samples (i : Fin (T - 1)) : sample H ((i.val + 1 : ℝ) / T) ∈ unitary A := by
    apply evol_mem_unitary
    apply herm
    exact ⟨by positivity, (div_le_one (by positivity : (0 : ℝ) < T)).mpr
      (by exact_mod_cast (show i.val + 1 ≤ T by omega))⟩
  rw [← full, UnitaryProducts.PaperProof.sum_Icc_one_eq_sum_range,
    ← Fin.sum_univ_eq_sum_range]
  refine (interior_product_error _ _ samples (fun i ↦
    mul_mem (unit _ i.isLt) (Unitary.star_mem (unit _ i.isLt.le)))).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [unitEvolution, evolutionBetween, edge, U, Nat.cast_add, Nat.cast_one,
    mul_div_cancel₀ _ (by positivity : (T : ℝ) ≠ 0), add_sub_assoc]
  norm_num

namespace Comparison

/-- The Taylor error sum is nonnegative. -/
public theorem taylorSum_nonneg (Y : ℕ → ℝ → A) (K : ℕ) (S : Set ℝ) : 0 ≤ taylorSum Y K S :=
  Finset.sum_nonneg fun _ _ ↦ div_nonneg
    (Real.sSup_nonneg (forall_mem_image.mpr fun _ _ ↦ norm_nonneg _)) (by positivity)

/-- The Taylor error on a subinterval is at most the error with suprema on [0,1]. -/
public theorem taylorSum_le {H : ℝ → A} {Y : ℕ → ℝ → A} {K : ℕ}
    (sm : ContDiffOn ℝ (K + 1 : ℕ) H I₀) (hy : IsCorrections H Y (K + 1))
    {S : Set ℝ} (hne : S.Nonempty) (sub : S ⊆ I₀) :
    taylorSum Y (K + 1) S ≤ taylorSum Y (K + 1) I₀ := by
  refine Finset.sum_le_sum fun n hn ↦ div_le_div_of_nonneg_right ?_ (by positivity)
  exact csSup_le (hne.image _) (forall_mem_image.mpr fun _ ht ↦
    le_derivativeNorm (hy.regular sm n (Finset.mem_range_succ_iff.mp hn)) (sub ht))

/-- Every interior sample is the center of a full unit. -/
public theorem sample_center {j T : ℕ} (hj : 1 ≤ j) (hjt : j < T) :
    (j : ℝ) / T ∈ Icc (1 / (2 * (T : ℝ))) (1 - 1 / (2 * (T : ℝ))) := by
  have ht : (0 : ℝ) < T := Nat.cast_pos.mpr (hj.trans hjt.le)
  have left : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
  have right : (j : ℝ) + 1 ≤ T := by exact_mod_cast Nat.succ_le_of_lt hjt
  rw [mem_Icc, div_mul_eq_div_div, le_sub_iff_add_le, ← add_div,
    div_le_div_iff_of_pos_right ht, div_le_one ht]
  exact ⟨(half_le_self zero_le_one).trans left,
    (add_le_add_right (half_le_self zero_le_one) _).trans right⟩

/-- For fixed K both contributions at any center are bounded independently of T. -/
public theorem exists_uniform_bound {H : ℝ → A} {Y : ℕ → ℝ → A} {K : ℕ}
    (sm : ContDiffOn ℝ (K + 1 : ℕ) H I₀) (hy : IsCorrections H Y (K + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, ∀ s ∈ Icc (1 / (2 * (T : ℝ))) (1 - 1 / (2 * (T : ℝ))),
      root Y (K + 1) s ^ (K + 1) + taylorError Y (K + 1) T s ≤ C := by
  obtain ⟨B, bound⟩ := root_bddAbove sm hy
  have nn : 0 ≤ B := (root_nonneg Y K 0).trans
    (bound (mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one)))
  refine ⟨B ^ (K + 1) + taylorSum Y (K + 1) I₀,
    add_nonneg (pow_nonneg nn _) (taylorSum_nonneg _ _ _), ?_⟩
  intro T s hs
  have mid : s ∈ unitIntervalAt T s :=
    ⟨sub_le_self _ (by positivity), le_add_of_nonneg_right (by positivity)⟩
  have sub : unitIntervalAt T s ⊆ I₀ :=
    Icc_subset_Icc (sub_nonneg.mpr hs.1) (le_sub_iff_add_le.mp hs.2)
  have root_le := bound (mem_image_of_mem _ (sub mid))
  exact add_le_add (pow_le_pow_left₀ (root_nonneg Y K s) root_le _)
    (taylorSum_le sm hy ⟨s, mid⟩ sub)

end Comparison

/-- The two reflections make the transport error 1-Lipschitz. -/
public theorem transfer_of_comparison {W : Type*} [CStarAlgebra W] {X Y P Q : W}
    (hp : IsStarProjection P) (hq : IsStarProjection Q) :
    |‖X * P - Q * X‖ - ‖Y * P - Q * Y‖| ≤ ‖X - Y‖ := by
  let Z := X - Y
  calc
    _ ≤ ‖Z * P - Q * Z‖ := by
      refine (abs_norm_sub_norm_le ..).trans_eq ?_
      rw [sub_sub_sub_comm, ← sub_mul, ← mul_sub]
    _ = 1 / 2 * ‖Z * (2 * P - 1) - (2 * Q - 1) * Z‖ := by
      rw [one_div_mul_eq_div, eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), mul_comm,
        ← Real.norm_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num), ← norm_smul, two_smul]
      congr 1
      noncomm_ring
    _ ≤ ‖Z‖ := by
      refine (mul_le_mul_of_nonneg_left (norm_sub_le ..)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
      rw [CStarRing.norm_mul_mem_unitary _ hp.two_mul_sub_one_mem_unitary,
        CStarRing.norm_mem_unitary_mul _ hq.two_mul_sub_one_mem_unitary, ← two_mul]
      ring

end ContinuousEvolutions
end
