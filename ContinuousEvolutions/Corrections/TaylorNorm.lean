/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Matching

/-!
# Taylor coefficients and products at a center
-/

@[expose] public noncomputable section
namespace ContinuousEvolutions.TaylorNorm
open Finset
local notation "I₀" => Set.Icc (0 : ℝ) 1

/-- The order and the total degree determine which indices remain. -/
theorem mem_tri {K q : ℕ} {p : Idx} : p ∈ tri K q ↔ p.1 ≤ K ∧ p.1 + p.2 ≤ q := by
  simp only [tri, mem_filter, mem_product, mem_range]; omega

variable {K N : ℕ} {s : ℝ} {A : Type*} [CStarAlgebra A]

/-- The indicated derivative of one coefficient at the given center. -/
def jet (s : ℝ) (f : ℕ → ℝ → A) (p : Idx) := iteratedDerivWithin p.2 (f p.1) I₀ s

/-- For each n ≤ K the coefficient of order n has N − n continuous derivatives on [0,1]. -/
def IsRegular (K N : ℕ) (f : ℕ → ℝ → A) :=
  ∀ n ≤ K, ContDiffOn ℝ (N - n : ℕ) (f n) I₀

/-- The coefficient of a product sums over complementary orders. -/
def cauchyProduct (f g : ℕ → ℝ → A) (n : ℕ) (t : ℝ) :=
  ∑ m ∈ range (n + 1), f m t * g (n - m) t

/-- Differentiation of the coefficients followed by multiplication by 1/T. -/
def partialD (f : ℕ → ℝ → A) : ℕ → ℝ → A
  | 0 => 0
  | n + 1 => derivWithin (f n) I₀

variable {f g : ℕ → ℝ → A}

/-- The triangular sum groups terms by their order in 1/T. -/
theorem sum_tri {M : Type*} [AddCommMonoid M] (h : K ≤ N) (u : Idx → M) :
    ∑ p ∈ tri K N, u p = ∑ n ∈ range (K + 1), ∑ j ∈ range (N - n + 1), u (n,j) := by
  rw [tri, sum_filter, sum_product]
  refine sum_congr rfl fun n hn ↦ ?_
  rw [← sum_filter]
  have := mem_range.mp hn
  rw [show (range (N + 1)).filter (fun j ↦ n + j ≤ N) = range (N - n + 1) by
    ext; simp only [mem_filter, mem_range]; omega]

/-- The product rule groups the derivatives of a Cauchy product by their two degrees. -/
theorem jet_cauchyProduct (hs : s ∈ I₀) (sf : IsRegular K N f) (sg : IsRegular K N g)
    {p : Idx} (hk : p.1 ≤ K) (hd : p.1 + p.2 ≤ N) :
    jet s (cauchyProduct f g) p =
      ∑ m ∈ range (p.1 + 1), ∑ j ∈ range (p.2 + 1),
        (p.2.choose j : A) * jet s f (m, j) * jet s g (p.1 - m, p.2 - j) := by
  have reg {v : ℕ → ℝ → A} (sv : IsRegular K N v) {n : ℕ} (hn : n ≤ p.1) :
      ContDiffWithinAt ℝ p.2 (v n) I₀ s :=
    (sv n (hn.trans hk) s hs).of_le (Nat.cast_le.mpr (by omega))
  rw [jet]
  unfold cauchyProduct
  rw [iteratedDerivWithin_fun_sum hs uniqueDiffOn_Icc_zero_one
    (f := fun m t ↦ f m t * g (p.1 - m) t) (fun m hm ↦
      (reg sf (mem_range_succ_iff.mp hm)).mul (reg sg (Nat.sub_le ..)))]
  exact sum_congr rfl fun m hm ↦ iteratedDerivWithin_mul hs uniqueDiffOn_Icc_zero_one
    (reg sf (mem_range_succ_iff.mp hm)) (reg sg (Nat.sub_le ..))

/-- Each retained coefficient has the required number of derivatives. -/
theorem IsRegular.at_index (sf : IsRegular K N f) {n j : ℕ} (hn : n ≤ K) (hj : n + j ≤ N) :
    ContDiffOn ℝ j (f n) I₀ :=
  (sf n hn).of_le (Nat.cast_le.mpr (by omega))

/-- The Cauchy product of two regular families is regular. -/
theorem IsRegular.mul (sf : IsRegular K N f) (sg : IsRegular K N g) :
    IsRegular K N (cauchyProduct f g) := by
  intro n hn
  refine ContDiffOn.sum (f := fun m t ↦ f m t * g (n - m) t) fun m hm ↦ ?_
  have h := mem_range_succ_iff.mp hm
  exact ((sf m (h.trans hn)).of_le (Nat.cast_le.mpr (by omega))).mul
    ((sg (n - m) (by omega)).of_le (Nat.cast_le.mpr (by omega)))

/-- Addition preserves regularity of the coefficient families. -/
theorem IsRegular.add (sf : IsRegular K N f) (sg : IsRegular K N g) :
    IsRegular K N (f + g) := fun n hn ↦ (sf n hn).add (sg n hn)

/-- Subtraction preserves regularity of the coefficient families. -/
theorem IsRegular.sub (sf : IsRegular K N f) (sg : IsRegular K N g) :
    IsRegular K N (f - g) := fun n hn ↦ (sf n hn).sub (sg n hn)

end ContinuousEvolutions.TaylorNorm
