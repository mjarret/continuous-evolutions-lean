/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module

public import ContinuousEvolutions.Matching.UnitError

/-!
# The interior product and the corrected evolution
-/

public section
namespace ContinuousEvolutions
open Set
open scoped ContDiff
local notation "I₀" => Icc (0 : ℝ) 1
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "Op" => E →L[ℂ] E

/-- **Theorem 3.3**. One function of the first n derivatives and H itself gives the nth
Hermitian correction for every family and every K. The interior product and the corrected
evolution differ by at most the sum of the unit bounds, hence by O(T^(1−K)).
Their errors in carrying any two projections differ by at most this distance.
For fixed K one error is O(T^(1−K)) exactly when the other is. -/
theorem interiorProduct_sub_evolution [Nontrivial E] :
    ∃ F : ∀ n : ℕ, (Fin (n + 1) → Op) → Op,
      ∀ {K : ℕ}, 2 ≤ K → ∀ H : ℝ → Op, IsTimeDependentHamiltonian H →
      ContDiffOn ℝ K H I₀ → IsNonAliasedFamily H →
      let Y := corrections H
      IsCorrections H Y K ∧
      (∀ n, 1 ≤ n → n < K → ∀ s ∈ I₀, Y n s = F n (fun i ↦ derivOrder i H s)) ∧
      (∀ T : ℕ, 1 ≤ T →
        let W := interiorProduct (sample H) T
        let U := interiorEvolution Y K T
        ‖W - U‖ ≤ 1 / (T : ℝ) ^ K * ∑ j ∈ Finset.Icc 1 (T - 1),
          (root Y K ((j : ℝ) / T) ^ K + taylorError Y K T ((j : ℝ) / T)) ∧
        ∀ P Q : Op, IsStarProjection P → IsStarProjection Q →
          |transportError W P Q - transportError U P Q| ≤ ‖W - U‖) ∧
      IsBigOInvPow (fun T ↦ ‖interiorProduct (sample H) T - interiorEvolution Y K T‖) (K - 1) ∧
      ∀ P Q : ℕ → Op, IsProjectionSequence P → IsProjectionSequence Q →
        (IsBigOInvPow (fun T ↦ transportError (interiorProduct (sample H) T) (P T) (Q T)) (K - 1) ↔
          IsBigOInvPow (fun T ↦ transportError (interiorEvolution Y K T) (P T) (Q T)) (K - 1)) := by
  choose! F _ corr using fun n hn ↦ corrections_cancel_dyson (E := E) n hn
  refine ⟨F, ?_⟩
  intro K hK H herm sm spec Y
  have data n hn (hnK : n < K) := corr n hn hnK H herm sm spec
  have hy := isCorrections_corrections herm sm spec
  refine ⟨hy, fun n hn hnK s hs ↦ (data n hn hnK s hs).2.2.1, ?_⟩
  let B (T : ℕ) (j : ℕ) := root Y K (j / T) ^ K + taylorError Y K T (j / T)
  have center {T : ℕ} (ht : 1 ≤ T) (j : ℕ) (hj : j ∈ Finset.Icc 1 (T - 1)) :=
    Comparison.sample_center (Finset.mem_Icc.mp hj).1
      (Nat.lt_of_le_pred ht (Finset.mem_Icc.mp hj).2)
  have bound (T : ℕ) (ht : 1 ≤ T) :
      ‖interiorProduct (sample H) T - interiorEvolution Y K T‖ ≤
        1 / (T : ℝ) ^ K * ∑ j ∈ Finset.Icc 1 (T - 1), B T j := by
    calc
      _ ≤ ∑ j ∈ Finset.Icc 1 (T - 1), ‖sample H (j / T) - unitEvolution Y K T (j / T)‖ :=
        norm_interiorProduct_sub_evolution_le ht herm sm.continuousOn hy
      _ ≤ ∑ j ∈ Finset.Icc 1 (T - 1), 1 / (T : ℝ) ^ K * B T j :=
        Finset.sum_le_sum fun j hj ↦
          norm_sample_sub_unitEvolution hK herm sm spec ht (center ht j hj)
      _ = _ := (Finset.mul_sum ..).symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show K ≠ 0 by omega)
  obtain ⟨C, hC, each⟩ := Comparison.exists_uniform_bound sm hy
  have rate (T : ℕ) (ht : 1 ≤ T) :
      ‖interiorProduct (sample H) T - interiorEvolution Y (k + 1) T‖ ≤ C / (T : ℝ) ^ k := by
    have count : (Finset.Icc 1 (T - 1)).card ≤ T := by rw [Nat.card_Icc]; omega
    calc
      _ ≤ _ := bound T ht
      _ ≤ 1 / (T : ℝ) ^ (k + 1) * (T • C) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (Finset.sum_le_card_nsmul _ (B T) C fun j hj ↦ each T _ (center ht j hj)).trans
          (nsmul_le_nsmul_left hC count)
      _ = _ := by
        rw [nsmul_eq_mul, one_div_mul_eq_div, pow_succ', div_mul_eq_div_div,
          mul_div_cancel_left₀ _ (by positivity : (T : ℝ) ≠ 0)]
  have order : IsBigOInvPow
      (fun T ↦ ‖interiorProduct (sample H) T - interiorEvolution Y (k + 1) T‖) k :=
    ⟨C + 1, by positivity, fun T ht ↦ (rate T ht).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))⟩
  refine ⟨fun T ht ↦ ⟨bound T ht, fun _ _ p q ↦ transfer_of_comparison p q⟩, order, ?_⟩
  exact fun _ _ hp hq ↦ transportError_iff (k := k) (X := fun T ↦ interiorProduct (sample H) T)
    (Z := fun T ↦ interiorEvolution Y (k + 1) T) order hp hq

end ContinuousEvolutions
