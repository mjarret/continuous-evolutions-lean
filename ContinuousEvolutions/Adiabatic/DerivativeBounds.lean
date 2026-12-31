/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Adiabatic.LocalEstimate
public import ContinuousEvolutions.Adiabatic.Endpoints

/-!
# Derivatives of the spectral projection

Differentiating [H,P] = 0 expresses each commutator [H⁽ʲ⁾,P] in terms of the positive
derivatives of P through order j. The terms of order K − 1 and higher contribute
only to the remainder.
-/

public section
namespace ContinuousEvolutions.Superadiabatic
open Set Filter
open scoped ContDiff Topology
local notation "I₀" => Icc (0 : ℝ) 1
variable {A : Type*} [CStarAlgebra A] {H P : ℝ → A} {s : ℝ}

/-- Differentiating [H,P] = 0 expresses [H⁽ʲ⁾,P] in terms of [P⁽ⁱ⁾,H⁽ʲ⁻ⁱ⁾] for i ≥ 1. -/
lemma commutator_derivative (sm : ContDiffOn ℝ ∞ H I₀) (sp : ContDiffOn ℝ ∞ P I₀)
    (comm : ∀ t ∈ I₀, Commute (H t) (P t)) (hs : s ∈ I₀) (j : ℕ) :
    adjointMap (derivOrder j H s) (P s) =
      ∑ i ∈ Finset.Icc 1 j, j.choose i •
        adjointMap (derivOrder i P s) (derivOrder (j - i) H s) := by
  have ud := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
  have hj := (contDiffOn_infty.mp sm j) s hs
  have pj := (contDiffOn_infty.mp sp j) s hs
  have eq : EqOn (H * P) (P * H) I₀ := fun _ ht ↦ comm _ ht
  have d := iteratedDerivWithin_congr (n := j) eq hs
  rw [iteratedDerivWithin_mul hs ud hj pj, iteratedDerivWithin_mul hs ud pj hj] at d
  let F (i : ℕ) := (j.choose i : A) * derivOrder (j - i) H s * derivOrder i P s
  have flip : ∑ i ∈ Finset.range (j + 1), F i =
      ∑ i ∈ Finset.range (j + 1), (j.choose i : A) * derivOrder i H s *
        derivOrder (j - i) P s := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have le := Finset.mem_range_succ_iff.mp hi
    dsimp only [F]
    rw [Nat.add_sub_cancel, Nat.choose_symm le, Nat.sub_sub_self le]
  unfold derivOrder at flip
  rw [← flip, Finset.sum_range_succ', Finset.sum_range_succ'] at d
  simp only [F, derivOrder, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
    iteratedDerivWithin_zero] at d
  rw [adjointMap_apply, UnitaryProducts.PaperProof.sum_Icc_one_eq_sum_range]
  apply Eq.trans (b := (∑ i ∈ Finset.range j,
    (j.choose (i + 1) : A) * derivOrder (i + 1) P s * derivOrder (j - (i + 1)) H s) -
    ∑ i ∈ Finset.range j, F (i + 1))
  · rw [sub_eq_sub_iff_add_eq_add, add_comm]
    exact d
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [F]
  rw [adjointMap_apply, mul_assoc, mul_assoc, ← mul_sub, ← smul_eq_mul, Nat.cast_smul_eq_nsmul]

/-- For each j the norm of T⁻ʲ [H⁽ʲ⁾,P] is at most a constant times the sum of T⁻ⁱ ‖P⁽ⁱ⁾‖
over 1 ≤ i ≤ m. The constant serves every m ≥ j, every T ≥ 1, and every s in [0,1]. -/
private lemma weighted_commutator (sm : ContDiffOn ℝ ∞ H I₀) (sp : ContDiffOn ℝ ∞ P I₀)
    (comm : ∀ t ∈ I₀, Commute (H t) (P t)) (j : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ m, j ≤ m → ∀ T : ℕ, 1 ≤ T → ∀ s ∈ I₀,
      (1 / (T : ℝ)) ^ j * ‖adjointMap (derivOrder j H s) (P s)‖ ≤
        D * ∑ i ∈ Finset.Icc 1 m, 1 / (T : ℝ) ^ i * ‖derivOrder i P s‖ := by
  let d (i : ℕ) := (j.choose i : ℝ) * (2 * derivativeNorm H (j - i))
  have m (i : ℕ) {s} (hs : s ∈ I₀) := le_derivativeNorm (contDiffOn_infty.mp sm (j - i)) hs
  have pos (i : ℕ) : 0 ≤ derivativeNorm H (j - i) := (norm_nonneg _).trans (m i (by simp : 0 ∈ I₀))
  refine ⟨∑ i ∈ Finset.Icc 1 j, d i, Finset.sum_nonneg fun i _ ↦ ?_, fun l jl T ht s hs ↦ ?_⟩
  · have := pos i
    unfold d
    positivity
  rw [commutator_derivative sm sp comm hs, Finset.sum_mul]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity :
    0 ≤ (1 / (T : ℝ)) ^ j)).trans
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hp := pos i
  have le : (1 : ℝ) ≤ T := by exact_mod_cast ht
  have ij := Finset.mem_Icc.mp hi
  have weight := (pow_le_pow_of_le_one (by positivity : 0 ≤ 1 / (T : ℝ))
    ((div_le_one (by positivity)).mpr le) ij.2)
  let X := derivOrder i P s
  let Y := derivOrder (j - i) H s
  have ad : ‖adjointMap X Y‖ ≤ 2 * derivativeNorm H (j - i) * ‖X‖ := by
    rw [adjointMap_apply, mul_assoc, two_mul]
    exact norm_sub_le_of_le
      ((norm_mul_le X Y).trans (by rw [mul_comm]; gcongr; exact m i hs))
      (norm_mul_le_of_le (m i hs) le_rfl)
  calc
    _ ≤ (1 / (T : ℝ)) ^ i * ((j.choose i : ℝ) * (2 * derivativeNorm H (j - i) * ‖X‖)) :=
      mul_le_mul weight (norm_nsmul_le.trans (mul_le_mul_of_nonneg_left ad (by positivity)))
        (norm_nonneg _) (by positivity)
    _ = d i * (1 / (T : ℝ) ^ i * ‖X‖) := by rw [one_div_pow]; unfold d; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun i ↦ 1 / (T : ℝ) ^ i * ‖derivOrder i P s‖) (fun _ _ ↦ by positivity)
      (Finset.mem_Icc.mpr ⟨ij.1, ij.2.trans jl⟩)) (by unfold d; positivity)

/-- For any m and k the sum of T⁻ⁱ ‖P⁽ⁱ⁾‖ over 1 ≤ i ≤ m is at most a constant times the error
bound with k derivatives, uniformly in T ≥ 1 and s in [0,1]. -/
private lemma high_derivatives (sp : ContDiffOn ℝ ∞ P I₀) (m k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ T : ℕ, 1 ≤ T → ∀ s ∈ I₀,
      ∑ i ∈ Finset.Icc 1 m, 1 / (T : ℝ) ^ i * ‖derivOrder i P s‖ ≤ D * errorBound P k T s := by
  let d (i : ℕ) := max 1 (derivativeNorm P i)
  refine ⟨1 + ∑ i ∈ Finset.Icc 1 m, d i, by unfold d; positivity, fun T ht s hs ↦ ?_⟩
  rw [add_mul, one_mul, Finset.sum_mul]
  apply le_add_of_nonneg_of_le (by unfold errorBound; positivity)
  refine Finset.sum_le_sum fun i hi ↦ ?_
  by_cases low : i ≤ k
  · exact (term_le P k T s (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, low⟩)).trans
      (le_mul_of_one_le_left (by unfold errorBound; positivity) (le_max_left ..))
  have le : (1 : ℝ) ≤ T := by exact_mod_cast ht
  rw [mul_comm (d i)]
  refine mul_le_mul ?_ ((le_derivativeNorm (contDiffOn_infty.mp sp i) hs).trans (le_max_right ..))
    (norm_nonneg _) (by unfold errorBound; positivity)
  apply le_trans _ (remainder_le ..)
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ le (by omega))

/-- The inverse run time approaches zero in the parameter interval. -/
lemma inverse_time {b : ℝ} (hb : 0 < b) :
    Tendsto (fun T : ℕ ↦ 1 / (T : ℝ)) atTop (𝓝[Icc 0 b] 0) := by
  have h := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine tendsto_nhdsWithin_iff.mpr ⟨h, ?_⟩
  filter_upwards [h.eventually_le_const hb] with T ht
  exact ⟨by positivity, ht⟩

/-- Part (ii). With k = K − 2, the first k derivatives of P, the jth weighted by T^(−j),
bound the distance to P at each s up to O(T^(1−K)). -/
theorem pointwise_estimate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [Nontrivial E] {H P : ℝ → E →L[ℂ] E} {R Q : ℝ × ℝ → E →L[ℂ] E}
    {k : ℕ} {b : ℝ} (h : IsDressing H P (k + 1) R Q b)
    (sp : ContDiffOn ℝ ∞ P I₀) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ T : ℕ in atTop, ∀ s ∈ I₀,
      ‖Q (1 / (T : ℝ), s) - P s‖ ≤ D * errorBound P k T s := by
  obtain ⟨C, hc, near⟩ := offDiagonal_estimate h
  let m := k + 1 + (k + 1)
  choose d hd est using weighted_commutator h.hamiltonian sp (fun _ ht ↦ (h.original ht).comm)
  let B := 1 + ∑ j ∈ Finset.Icc 1 m, d j
  have hb : 0 < B := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ ↦ hd j)
  obtain ⟨D, hd', tail⟩ := high_derivatives sp m k
  refine ⟨C * (B * D), by positivity, ?_⟩
  filter_upwards [(inverse_time h.regular.pos).eventually near, eventually_ge_atTop 1]
    with T bound ht s hs
  apply (bound s hs).trans
  rw [mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc.le
  apply le_trans _ (mul_le_mul_of_nonneg_left (tail T ht s hs) hb.le)
  unfold B
  rw [add_mul, one_mul, Finset.sum_mul]
  apply le_add_of_nonneg_of_le (by positivity)
  exact Finset.sum_le_sum fun j hj ↦ est j m (Finset.mem_Icc.mp hj).2 T ht s hs

end ContinuousEvolutions.Superadiabatic
