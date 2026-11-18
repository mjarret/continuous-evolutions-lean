/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersSchrodinger
public import RoundedClocksExt.AllOrders

/-!
# All orders: the global bound from the cell propagators

Theorem 1 of `analysis/higher-order/allorders.tex`, first inequality, given the cell propagators:
with `T ≥ 2`, `ε = 1/T`, samples `s_j = j/T` (`j = 1, …, T-1`) and `P_j` the propagator of
`τ ↦ K̃_K(s_j + ετ)` over the cell `[-1/2, 1/2]`, the ordered product of the `P_j(1/2)` is within
`C_K / T^K` of the product of the samples `e^{-iH(j/T)}` (`global_of_cells`). The identification
of the ordered product with the corrected evolution `Ũ_K(T - 1/2 ← 1/2)` (concatenation of
evolutions) is the remaining step.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- A cell propagator of a Hermitian generator is a contraction at the end of the cell. -/
theorem norm_cellProp_le_one {K P : ℝ → 𝕄} (hK : ∀ τ, (K τ).IsHermitian)
    (hPc : ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2))) (hP0 : P (-1 / 2) = 1)
    (hP : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt P (-I • (K τ * P τ)) τ) :
    ‖P (1 / 2)‖ ≤ 1 := by
  have hS : ({-1 / 2, 1 / 2} : Set ℝ).Countable := (Set.countable_singleton _).insert _
  have hIoo : ∀ t ∈ Icc (-1 / 2 : ℝ) (1 / 2), t ∉ ({-1 / 2, 1 / 2} : Set ℝ) →
      t ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by
    intro t ht hS
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hS
    exact ⟨lt_of_le_of_ne ht.1 (Ne.symm hS.1), lt_of_le_of_ne ht.2 hS.2⟩
  exact norm_le_one_of_hermitian_off_countable (K := K) (U := P) (a := -1 / 2) (b := 1 / 2) _ hS
    (fun t _ _ ↦ hK t) hPc (fun t ht hS ↦ (hP t (hIoo t ht hS)).hasDerivWithinAt)
    (by rw [hP0]; exact norm_one_le') (1 / 2) (by norm_num)

/-- **Theorem 1, global bound, given the cell propagators.** There is `C` (depending on `K` and
`H`) such that for every `T ≥ 2` and every family of cell propagators `P_j` of
`τ ↦ K̃_K((j+1)/T + τ/T)`, `j = 0, …, T-2`, with `Φ = Phi H`,
`‖∏_j P_j(1/2) - ∏_j e^{-iH((j+1)/T)}‖ ≤ C / T^K`. -/
theorem global_of_cells (H : ℝ → 𝕄) (hH : ∀ t, (H t).IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s p q, |(hH s).eigenvalues p - (hH s).eigenvalues q| ≤ w)
    (hsm : ContDiff ℝ ∞ H) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → ∀ P : Fin (T - 1) → ℝ → 𝕄,
      (∀ j, ContinuousOn (P j) (Icc (-1 / 2 : ℝ) (1 / 2))) → (∀ j, P j (-1 / 2) = 1) →
      (∀ j, ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt (P j)
        (-I • (corrGen H (Phi H) K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T + (1 / T) * τ) * P j τ))
        τ) →
      ‖orderedProd (T - 1) (fun j ↦ P j (1 / 2)) -
        orderedProd (T - 1) (fun j ↦ evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1)‖ ≤ C / T ^ K := by
  obtain ⟨C, hC⟩ := one_cell_uniform H hH hw hwidth hsm K
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro T hT P hPc hP0 hP
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by linarith
  have hε0 : (0 : ℝ) ≤ 1 / T := by positivity
  have hε1 : (1 : ℝ) / T ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hTpos (by norm_num)]; linarith
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  -- each cell
  have hcell : ∀ j : Fin (T - 1), ‖P j (1 / 2) - evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1‖ ≤
      max C 0 * (1 / T) ^ (K + 1) := by
    intro j
    have hj : ((j : ℕ) : ℝ) + 1 ≤ (T : ℝ) - 1 := by
      have h2 : ((j : ℕ) : ℝ) + 1 ≤ ((T - 1 : ℕ) : ℝ) := by exact_mod_cast j.isLt
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at h2
    have hs : ((((j : ℕ) + 1 : ℕ) : ℝ) / T) ∈ Icc (0 : ℝ) 1 := by
      push_cast
      constructor
      · positivity
      · rw [div_le_one hTpos]; linarith
    have hcellin : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
        (((j : ℕ) + 1 : ℕ) : ℝ) / T + (1 / T) * τ ∈ Icc (0 : ℝ) 1 := by
      intro τ hτ
      push_cast
      have e : (((j : ℕ) : ℝ) + 1) / T + 1 / T * τ = (((j : ℕ) : ℝ) + 1 + τ) / T := by
        field_simp
      rw [e]
      constructor
      · apply div_nonneg _ hTpos.le; linarith [hτ.1]
      · rw [div_le_one hTpos]; linarith [hτ.2]
    have := hC _ hs (1 / T) hε0 hε1 hcellin (P j) (hPc j) (hP0 j) (hP j)
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hε0 _))
  have hA : ∀ j : Fin (T - 1), ‖P j (1 / 2)‖ ≤ 1 := fun j ↦
    norm_cellProp_le_one
      (fun τ ↦ corrGen_isHermitian hH (Phi_isHermitian H hH hw hwidth) K _ _) (hPc j) (hP0 j)
      (hP j)
  have hB : ∀ j : Fin (T - 1), ‖evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1‖ ≤ 1 := fun j ↦
    norm_evol_le (hH _) 1
  have h := norm_orderedProd_sub_le_mul norm_one_le' (T - 1) _ _ hA hB hcell
  refine h.trans ?_
  rw [Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one]
  have hfac : ((T : ℝ) - 1) * (1 / T) ≤ 1 := by
    rw [← div_eq_mul_one_div, div_le_one hTpos]; linarith
  calc ((T : ℝ) - 1) * (max C 0 * (1 / T) ^ (K + 1))
      = max C 0 * (1 / T) ^ K * (((T : ℝ) - 1) * (1 / T)) := by ring
    _ ≤ max C 0 * (1 / T) ^ K * 1 :=
        mul_le_mul_of_nonneg_left hfac (mul_nonneg hC0 (pow_nonneg hε0 _))
    _ = max C 0 / T ^ K := by rw [mul_one, _root_.one_div_pow, ← div_eq_mul_one_div]

end RoundedClocksExt
