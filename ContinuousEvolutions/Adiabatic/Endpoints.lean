/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Matching

/-!
# Taylor expansion at the two ends

The distance of the carried projection from P at a half step involves derivatives
at that half step. Taylor's formula for P and each derivative moves the bound to the end.
-/

@[expose] public noncomputable section
namespace ContinuousEvolutions
open Set
open scoped ContDiff

local notation "I₀" => Icc (0 : ℝ) 1
variable {A : Type*} [CStarAlgebra A] {P : ℝ → A} {k T : ℕ}

namespace Superadiabatic

/-- The remainder of order k + 1 and the first k weighted derivatives at s. -/
def errorBound (P : ℝ → A) (k T : ℕ) (s : ℝ) : ℝ :=
  1 / (T : ℝ) ^ (k + 1) +
    ∑ j ∈ Finset.Icc 1 k, 1 / (T : ℝ) ^ j * ‖derivOrder j P s‖

/-- The remainder is one of the nonnegative contributions to the bound. -/
lemma remainder_le (P : ℝ → A) (k T : ℕ) (s : ℝ) :
    1 / (T : ℝ) ^ (k + 1) ≤ errorBound P k T s :=
  le_add_of_nonneg_right (by positivity)

/-- Each weighted derivative is one of the nonnegative contributions to the bound. -/
lemma term_le (P : ℝ → A) (k T : ℕ) (s : ℝ) {j : ℕ} (hj : j ∈ Finset.Icc 1 k) :
    1 / (T : ℝ) ^ j * ‖derivOrder j P s‖ ≤ errorBound P k T s :=
  (Finset.single_le_sum (f := fun j ↦ 1 / (T : ℝ) ^ j * ‖derivOrder j P s‖)
    (fun _ _ ↦ by positivity) hj).trans (le_add_of_nonneg_left (by positivity))

/-- The derivative of order i of P⁽ʲ⁾ is P⁽ʲ⁺ⁱ⁾. -/
private lemma shifted_derivative (P : ℝ → A) (j i : ℕ) (s : ℝ) :
    derivOrder i (derivOrder j P) s = derivOrder (j + i) P s := by
  simp only [derivOrder, iteratedDerivWithin_eq_iterate, Nat.add_comm j i,
    Function.iterate_add_apply]
  exact congrArg (fun f ↦ (fun g ↦ derivWithin g I₀)^[i] f s)
    (funext fun _ ↦ iteratedDerivWithin_eq_iterate)

/-- Let M bound the derivative of P of order k + 1 on [0,1]. If x is within 1/T of e and j ≤ k,
then T⁻ʲ ‖P⁽ʲ⁾(x) − P⁽ʲ⁾(e)‖ is at most M + k times the error bound at e. -/
private lemma taylor_at_end (sm : ContDiffOn ℝ ∞ P I₀) {M : ℝ} (hM : 0 ≤ M)
    (bound : IsBoundedOn (derivOrder (k + 1) P) I₀ M)
    {e x : ℝ} (he : e ∈ I₀) (hx : x ∈ I₀) (dist : |x - e| ≤ 1 / T)
    (j : ℕ) (hj : j ≤ k) :
    1 / (T : ℝ) ^ j * ‖derivOrder j P x - derivOrder j P e‖ ≤
      (M + k) * errorBound P k T e := by
  let n := k - j
  let f := derivOrder j P
  let B := errorBound P k T e
  have nn : 0 ≤ B := (show 0 ≤ 1 / (T : ℝ) ^ (k + 1) by positivity).trans
    (remainder_le ..)
  have weight (i : ℕ) :
      1 / (T : ℝ) ^ j * (|x - e| ^ i / i.factorial) ≤ 1 / (T : ℝ) ^ (j + i) := by
    rw [pow_add, ← one_div_mul_one_div, ← one_div_pow _ i]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos i)).trans
      (pow_le_pow_left₀ (abs_nonneg _) dist _)
  have reg : ContDiffOn ℝ (n + 1 : ℕ) f I₀ :=
    smooth_jet (contDiffOn_infty.mp sm (j + (n + 1))) le_rfl
  let p := taylorWithinEval f n I₀ e x
  have rem : 1 / (T : ℝ) ^ j * ‖f x - p‖ ≤ M * B := by
    have top : j + (n + 1) = k + 1 := by omega
    have last (s) (hs : s ∈ I₀) : ‖derivOrder (n + 1) f s‖ ≤ M := by
      rw [show f = derivOrder j P from rfl, shifted_derivative, top]
      exact bound s hs
    have rem := norm_sub_taylorWithinEval_le reg he hx
      (fun s hs ↦ last s (uIcc_subset_Icc hx he hs))
    apply (mul_le_mul_of_nonneg_left rem
      (by positivity : 0 ≤ 1 / (T : ℝ) ^ j)).trans
    rw [← mul_assoc, mul_comm M]
    exact mul_le_mul_of_nonneg_right ((weight _).trans (top ▸ remainder_le P k T e)) hM
  have poly : 1 / (T : ℝ) ^ j * ‖p - f e‖ ≤ k * B := by
    unfold p
    rw [taylor_within_apply, Finset.sum_range_succ']
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, one_smul,
      iteratedDerivWithin_zero, add_sub_cancel_right]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity :
      0 ≤ 1 / (T : ℝ) ^ j)).trans
    rw [Finset.mul_sum]
    refine (Finset.sum_le_card_nsmul _ _ B ?_).trans ?_
    · intro i hi
      rw [norm_smul, Real.norm_eq_abs, ← div_eq_inv_mul, abs_div, Nat.abs_cast, abs_pow,
        ← mul_assoc]
      have := Finset.mem_range.mp hi
      change _ * ‖derivOrder (i + 1) (derivOrder j P) e‖ ≤ B
      rw [shifted_derivative]
      exact (mul_le_mul_of_nonneg_right (weight _) (norm_nonneg _)).trans
        (term_le P k T e (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    rw [Finset.card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le ..)) nn
  rw [add_mul]
  exact (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub (f x) p (f e))
    (by positivity : 0 ≤ 1 / (T : ℝ) ^ j)).trans (by rw [mul_add]; exact add_le_add rem poly)

/-- Taylor expansion moves the pointwise estimate to either end. -/
theorem endpoint_estimate (sm : ContDiffOn ℝ ∞ P I₀) (k : ℕ) {C : ℝ} (hc : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ T : ℕ, ∀ e ∈ I₀, ∀ x ∈ I₀, |x - e| ≤ 1 / T →
      ∀ Q : A, ‖Q - P x‖ ≤ C * errorBound P k T x → ‖Q - P e‖ ≤ D * errorBound P k T e := by
  obtain ⟨M, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (sm.continuousOn_iteratedDerivWithin (m := k + 1) (WithTop.coe_le_coe.mpr le_top)
      (uniqueDiffOn_Icc zero_lt_one))
  have hm := (norm_nonneg _).trans (bound 0 (by simp))
  let L := M + k
  have hl : 0 ≤ L := by unfold L; positivity
  refine ⟨C * (1 + k * (L + 1)) + L, by positivity, ?_⟩
  intro T e he x hx dist Q near
  let B := errorBound P k T e
  have tay := taylor_at_end sm hm bound he hx dist
  have move : ‖P x - P e‖ ≤ L * B := by simpa using tay 0 (Nat.zero_le _)
  have shifted : errorBound P k T x ≤ (1 + k * (L + 1)) * B := by
    rw [add_mul, one_mul, mul_assoc]
    refine add_le_add (remainder_le ..) ?_
    refine (Finset.sum_le_card_nsmul _ _ ((L + 1) * B) ?_).trans_eq ?_
    · intro j hj
      rw [add_mul, one_mul]
      apply (mul_le_mul_of_nonneg_left (norm_le_norm_sub_add _ (derivOrder j P e))
        (by positivity : 0 ≤ 1 / (T : ℝ) ^ j)).trans
      rw [mul_add]
      exact add_le_add (tay j (Finset.mem_Icc.mp hj).2) (term_le P k T e hj)
    rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [add_mul, mul_assoc]
  exact (norm_sub_le_norm_sub_add_norm_sub Q (P x) (P e)).trans
    (add_le_add (near.trans (mul_le_mul_of_nonneg_left shifted hc.le)) move)

end Superadiabatic
end ContinuousEvolutions
end
