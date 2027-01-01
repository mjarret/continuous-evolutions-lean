/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module

public import ContinuousEvolutions.Adiabatic.Coefficients

/-!
# The coefficients of the carried projections
-/

public section
namespace ContinuousEvolutions
open Set Superadiabatic
open scoped ContDiff
local notation "I₀" => Icc (0 : ℝ) 1
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "Op" => E →L[ℂ] E

/-- **Lemma 6.1**. Let the smooth families P₀ = P, P₁, …, P_(K−1) satisfy the two equations
(6.4), which give [W,Pₙ] and Pₙ − P Pₙ − Pₙ P in terms of P₀, …, P_(n−1). Then the norm of
Pₙ(s) is at most a constant times the sum of the norms of P⁽ⁱ⁾(s) over 1 ≤ i ≤ n. -/
theorem coefficient_bound {W : ℝ → Op} {P : ℕ → ℝ → Op} {K : ℕ}
    (smooth : ContDiffOn ℝ ∞ W I₀) (unit : IsUnitaryFamily W) {δ : ℝ} (pos : 0 < δ)
    (split : IsSplit InnerProductGeometry.angle W δ (P 0))
    (smoothP : ∀ n, 1 ≤ n → n < K → ContDiffOn ℝ ∞ (P n) I₀)
    (carry : ∀ n, 1 ≤ n → n < K → ∀ s ∈ I₀, W s * P n s - P n s * W s =
      ∑ j ∈ Finset.Icc 1 n, (1 / (2 ^ j * j.factorial) : ℝ) •
        (derivOrder j (P (n - j)) s * W s - (-1 : ℝ) ^ j • (W s * derivOrder j (P (n - j)) s)))
    (proj : ∀ n, 1 ≤ n → n < K → ∀ s ∈ I₀, P n s - P 0 s * P n s - P n s * P 0 s =
      ∑ m ∈ Finset.Icc 1 (n - 1), P m s * P (n - m) s) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, 1 ≤ n → n < K → ∀ s ∈ I₀,
      ‖P n s‖ ≤ C * ∑ i ∈ Finset.Icc 1 n, ‖derivOrder i (P 0) s‖ := by
  obtain ⟨H, reg, herm, eq, width, gap⟩ := (split_iff_logarithm pos unit).mp ⟨smooth, split⟩
  letI := nontrivial_of_split gap
  have spec : IsNonAliasedFamily H := fun s hs ↦ isNonAliased_of_width pos (width s hs)
  obtain ⟨sp, -⟩ := spectral_projection_regular pos gap reg herm
  have bound : HasCommutatorBound W (P 0) := by
    refine commutator_bound smooth.continuousOn sp.continuousOn fun s hs ↦ ?_
    obtain ⟨C, hc, h⟩ := commutator_bound_at (isSpectral_of_split pos gap reg herm hs)
      ((has_inverse herm spec).nonAliased s hs)
    exact ⟨C, hc, by rwa [eq hs]⟩
  -- Each term on the right has a factor P_m⁽ʲ⁾ with m < n and 1 ≤ m + j ≤ n.
  have control (n : ℕ) (hn : 1 ≤ n) (hK : n < K) : IsControlled (P 0) (P n) n := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    have factor {j : ℕ} (hj : j ∈ Finset.Icc 1 n) :
        IsControlled (P 0) (derivOrder j (P (n - j))) n := by
      obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hj
      rcases hi.eq_or_lt with rfl | lt
      · rw [Nat.sub_self]
        exact isControlled_derivOrder sp lo
      simpa only [Nat.sub_add_cancel hi] using
        (ih (n - j) (by omega) (by omega) (by omega)).derivative j
    refine IsControlled.of_equations bound smooth sp (smoothP n hn hK)
      (IsControlled.sum _ fun j hj ↦ (((factor hj).mul_right smooth).sub
        (((factor hj).mul_left smooth).smul _)).smul _)
      (IsControlled.sum _ fun m hm ↦ ?_) (carry n hn hK) (proj n hn hK)
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hm
    exact ((ih m (by omega) lo (by omega)).mul_right
      (smoothP (n - m) (by omega) (by omega))).mono (by omega)
  choose! C hc est using fun n (h : 1 ≤ n ∧ n < K) ↦ (control n h.1 h.2).bound 0
  have nonneg (n : ℕ) (hn : n ∈ Finset.Ico 1 K) : 0 ≤ C n := hc n (Finset.mem_Ico.mp hn)
  refine ⟨1 + ∑ n ∈ Finset.Ico 1 K, C n,
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg nonneg), fun n hn hK s hs ↦ ?_⟩
  refine (est n ⟨hn, hK⟩ s hs).trans (mul_le_mul_of_nonneg_right ?_ (derivativeSum_nonneg ..))
  exact (Finset.single_le_sum nonneg (Finset.mem_Ico.mpr ⟨hn, hK⟩)).trans
    (le_add_of_nonneg_left zero_le_one)

end ContinuousEvolutions
