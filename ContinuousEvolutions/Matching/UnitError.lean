/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module

public import ContinuousEvolutions.Matching.Generator
public import ContinuousEvolutions.Matching.Product
public import ContinuousEvolutions.Statements.TaylorError
public import ContinuousEvolutions.Statements.DysonTail

/-!
# The error on one unit of time
-/

public section
namespace ContinuousEvolutions
open Set
open scoped ContDiff
local notation "I₀" => Icc (0 : ℝ) 1
variable {A : Type*} [CStarAlgebra A]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "Op" => E →L[ℂ] E

/-- **Equation (3.7)**. On one unit the Taylor and Dyson errors add. -/
theorem norm_sample_sub_unitEvolution [Nontrivial E] {K T : ℕ} (hk : 2 ≤ K)
    {H : ℝ → Op} (herm : IsTimeDependentHamiltonian H) (sm : ContDiffOn ℝ K H I₀)
    (spec : IsNonAliasedFamily H) (ht : 1 ≤ T) {s : ℝ}
    (hs : s ∈ Icc (1 / (2 * (T : ℝ))) (1 - 1 / (2 * (T : ℝ)))) :
    ‖sample H s - unitEvolution (corrections H) K T s‖ ≤
      1 / (T : ℝ) ^ K * (root (corrections H) K s ^ K + taylorError (corrections H) K T s) := by
  let Y := corrections H
  let V := rotatingEvolution Y K T s
  let Q := approximateEvolution Y K T s
  have mem : s ∈ I₀ := ⟨le_trans (by positivity) hs.1, hs.2.trans (sub_le_self _ (by positivity))⟩
  calc
    ‖sample H s - unitEvolution Y K T s‖ = ‖1 - V (1 / 2)‖ := by
      have u := evol_mem_unitary (herm s mem) (1 / 2)
      unfold V rotatingEvolution Y
      rw [corrections_zero, norm_sub_frame u, mul_one, ← evol_add, add_halves, norm_sub_rev]
      rfl
    _ ≤ ‖1 - Q (1 / 2)‖ + ‖Q (1 / 2) - V (1 / 2)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (root Y K s / T) ^ K + 1 / (T : ℝ) ^ K * taylorError Y K T s :=
      add_le_add (norm_one_sub_approximateEvolution hk herm sm spec mem (Nat.cast_pos.mpr ht))
        (approximateEvolution_sub_rotatingEvolution ht (by omega) herm sm
          (isCorrections_corrections herm sm spec) hs)
    _ = _ := by rw [div_pow, ← one_div_mul_eq_div, ← mul_add]

/-- If X(T) and Z(T) differ by O(T^(−k)), then their errors in carrying the
projections P(T) to Q(T) are either both O(T^(−k)) or both not. -/
theorem transportError_iff {X Z P Q : ℕ → A} {k : ℕ}
    (close : IsBigOInvPow (fun T ↦ ‖X T - Z T‖) k)
    (hp : IsProjectionSequence P) (hq : IsProjectionSequence Q) :
    IsBigOInvPow (fun T ↦ transportError (X T) (P T) (Q T)) k ↔
      IsBigOInvPow (fun T ↦ transportError (Z T) (P T) (Q T)) k := by
  obtain ⟨C, hC, bound⟩ := close
  have near (T : ℕ) (ht : 1 ≤ T) := abs_sub_le_iff.mp
    ((transfer_of_comparison (X := X T)
      (Y := Z T) (hp T ht) (hq T ht)).trans (bound T ht))
  constructor
  · rintro ⟨M, hM, estimate⟩
    refine ⟨C + M, by positivity, fun T ht ↦ ?_⟩
    rw [add_div]
    exact (sub_le_iff_le_add.mp (near T ht).2).trans (add_le_add_right (estimate T ht) _)
  · rintro ⟨M, hM, estimate⟩
    refine ⟨C + M, by positivity, fun T ht ↦ ?_⟩
    rw [add_div]
    exact (sub_le_iff_le_add.mp (near T ht).1).trans (add_le_add_right (estimate T ht) _)

end ContinuousEvolutions
