/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module

public import ContinuousEvolutions.Statements.InteriorProduct

/-!
# Transfer at every order
-/

public section
namespace ContinuousEvolutions
open Set
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "Op" => E →L[ℂ] E
local notation "I₀" => Icc (0 : ℝ) 1

/-- **Theorem A**. For a smooth non-aliased Hamiltonian, one sequence of smooth Hermitian
corrections works at every order. One function of H and its first n derivatives
at the same point gives the nth correction for every H.
Keeping K terms gives the interior product up to O(T^(1−K))
by evolving the corrected Hamiltonian from 1/2 to T − 1/2. -/
theorem exists_corrections_all_orders [Nontrivial E] :
    ∃ F : ∀ n : ℕ, (Fin (n + 1) → Op) → Op,
      ∀ H : ℝ → Op, ContDiffOn ℝ ∞ H I₀ → IsTimeDependentHamiltonian H →
        IsNonAliasedFamily H →
      ∃ Y : ℕ → ℝ → Op, Y 0 = H ∧
        (∀ n : ℕ, 1 ≤ n → IsTimeDependentHamiltonian (Y n) ∧ ContDiffOn ℝ ∞ (Y n) I₀ ∧
          ∀ s ∈ I₀, Y n s = F n (fun i ↦ derivOrder i H s)) ∧
        ∀ K : ℕ, 2 ≤ K →
          IsBigOInvPow (fun T ↦ ‖interiorProduct (sample H) T - interiorEvolution Y K T‖)
            (K - 1) := by
  obtain ⟨F, comparison⟩ := interiorProduct_sub_evolution (E := E)
  refine ⟨F, fun H smooth herm spec ↦ ?_⟩
  have sm := contDiffOn_infty.mp smooth
  refine ⟨corrections H, corrections_zero H, fun n hn ↦ ?_, fun K hk ↦ ?_⟩
  · obtain ⟨hy, local_eq, _⟩ := comparison (Nat.succ_le_succ hn) H herm (sm (n + 1)) spec
    refine ⟨hy.2.1 n (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩),
      contDiffOn_infty.mpr fun k ↦ ?_,
      local_eq n hn (Nat.lt_succ_self n)⟩
    have reg := (comparison (K := n + k + 1) (by omega) H herm (sm _) spec).1.2.2
    exact (reg n (Finset.mem_Icc.mpr ⟨hn, by omega⟩)).of_le (by exact_mod_cast
      (show k ≤ n + k + 1 - n by omega))
  exact (comparison hk H herm (sm K) spec).2.2.2.1

end ContinuousEvolutions
