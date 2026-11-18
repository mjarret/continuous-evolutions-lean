/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# All orders: reduction of the global comparison to one cell

`analysis/higher-order/allorders.tex`, proof of Theorem 1: the product of the samples and the
corrected evolution over the full cells are both ordered products of `T - 1` cell propagators, and
for contractions the distance of two ordered products is at most the sum of the factor distances
(the ring only needs `‖1‖ ≤ 1`, which holds for matrices in every dimension).
Combined with the one-cell estimate (Lemma `cell`, `‖P_j - e^{-iH_j}‖ ≤ C ε^{K+1}`) this gives the
global bound `(T - 1) C ε^{K+1} ≤ C ε^K`.
-/

@[expose] public section

namespace RoundedClocksExt

variable {R : Type*} [NormedRing R]

/-- The ordered product `A (n-1) * ... * A 0` (later factors on the left). -/
def orderedProd : (n : ℕ) → (Fin n → R) → R
  | 0, _ => 1
  | n + 1, A => A (Fin.last n) * orderedProd n (fun j ↦ A j.castSucc)

/-- **Telescoping.** For factors of norm at most one, the distance between two ordered products is at
most the sum of the distances between corresponding factors. -/
theorem norm_orderedProd_sub_le (h1 : ‖(1 : R)‖ ≤ 1) (n : ℕ) (A B : Fin n → R)
    (hA : ∀ j, ‖A j‖ ≤ 1) (hB : ∀ j, ‖B j‖ ≤ 1) :
    ‖orderedProd n A - orderedProd n B‖ ≤ ∑ j, ‖A j - B j‖ ∧
      ‖orderedProd n A‖ ≤ 1 ∧ ‖orderedProd n B‖ ≤ 1 := by
  induction n with
  | zero => simp [orderedProd, h1]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun j ↦ A j.castSucc) (fun j ↦ B j.castSucc)
      (fun j ↦ hA _) (fun j ↦ hB _)
    set X := orderedProd n (fun j ↦ A j.castSucc)
    set Y := orderedProd n (fun j ↦ B j.castSucc)
    have ha := hA (Fin.last n)
    have hb := hB (Fin.last n)
    simp only [orderedProd]
    refine ⟨?_, mul_le_one₀ ha (norm_nonneg _) h2 |>.trans' (norm_mul_le _ _),
      mul_le_one₀ hb (norm_nonneg _) h3 |>.trans' (norm_mul_le _ _)⟩
    rw [Fin.sum_univ_castSucc]
    have hsplit : A (Fin.last n) * X - B (Fin.last n) * Y =
        A (Fin.last n) * (X - Y) + (A (Fin.last n) - B (Fin.last n)) * Y := by
      rw [mul_sub, sub_mul]; abel
    rw [hsplit]
    have e1 := norm_mul_le (A (Fin.last n)) (X - Y)
    have e2 := norm_mul_le (A (Fin.last n) - B (Fin.last n)) Y
    have e3 := norm_add_le (A (Fin.last n) * (X - Y)) ((A (Fin.last n) - B (Fin.last n)) * Y)
    nlinarith [norm_nonneg (X - Y), norm_nonneg (A (Fin.last n) - B (Fin.last n)), norm_nonneg Y,
      norm_nonneg (A (Fin.last n))]

/-- **Global from one cell.** If every factor pair differs by at most `δ`, the products differ by at most
`n δ`. With `n = T - 1` cells and `δ = C ε^{K+1}`, `ε = 1/T`, this is the `C ε^K` of Theorem 1. -/
theorem norm_orderedProd_sub_le_mul (h1 : ‖(1 : R)‖ ≤ 1) (n : ℕ) (A B : Fin n → R)
    (hA : ∀ j, ‖A j‖ ≤ 1) (hB : ∀ j, ‖B j‖ ≤ 1) {δ : ℝ} (hδ : ∀ j, ‖A j - B j‖ ≤ δ) :
    ‖orderedProd n A - orderedProd n B‖ ≤ n * δ := by
  have h := (norm_orderedProd_sub_le h1 n A B hA hB).1
  refine h.trans ((Finset.sum_le_sum fun j _ ↦ hδ j).trans ?_)
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end RoundedClocksExt
