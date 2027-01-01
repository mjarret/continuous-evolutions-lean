/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module

public import Mathlib

/-!
# Branches of the argument, integrals and finite sums
-/

@[expose] public noncomputable section
namespace ContinuousEvolutions
open Complex Set
open scoped Real

/-- This branch of the negative argument is centered at −α. -/
def argBranch (α : ℝ) (z : ℂ) : ℂ :=
  -((α : ℂ) + (z * exp (-(α : ℂ) * I)).arg)

/-- The domain of the branch omits the ray from zero in the direction opposite to exp(iα). -/
def argDomain (α : ℝ) : Set ℂ := {z | z * exp (-(α : ℂ) * I) ∈ slitPlane}

/-- The branch is continuous on the slit plane. -/
theorem continuousOn_argBranch (α : ℝ) : ContinuousOn (argBranch α) (argDomain α) :=
  (continuousOn_const.add (continuous_ofReal.comp_continuousOn
    (continuousOn_arg.comp (continuous_id.mul continuous_const).continuousOn
      (fun _ hz ↦ hz)))).neg

/-- The branch takes only real values. -/
theorem conj_argBranch (α : ℝ) (z : ℂ) : starRingEnd ℂ (argBranch α z) = argBranch α z := by
  simp [argBranch]

/-- Rotating by −α gives principal argument θ − α when the difference lies in (−π,π). -/
private theorem arg_rotated_exp {α θ : ℝ} (h : |θ - α| < π) :
    (exp (θ * I) * exp (-(α : ℂ) * I)).arg = θ - α := by
  rw [← exp_add, ← add_mul, ← sub_eq_add_neg, ← ofReal_sub, arg_exp_mul_I]
  exact (toIocMod_eq_self _).2 ⟨(abs_lt.mp h).1, by linarith [(abs_lt.mp h).2]⟩

/-- A phase within π of α gives a point off the cut. -/
theorem exp_mul_I_mem_argDomain {α θ : ℝ} (h : |θ - α| < π) :
    exp (θ * I) ∈ argDomain α :=
  mem_slitPlane_iff_arg.mpr ⟨(arg_rotated_exp h).trans_ne (abs_lt.mp h).2.ne,
    mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)⟩

/-- The branch sends exp(iθ) to −θ whenever θ lies within π of α. -/
theorem argBranch_exp_mul_I {α θ : ℝ} (h : |θ - α| < π) :
    argBranch α (exp (θ * I)) = -(θ : ℂ) := by
  rw [argBranch, arg_rotated_exp h, ofReal_sub, add_sub_cancel]

/-- On the unit circle, exponentiating the branch value times −i recovers the point. -/
theorem exp_neg_I_mul_argBranch {α : ℝ} {z : ℂ} (hz : ‖z‖ = 1) :
    exp (-I * argBranch α z) = z := by
  rw [argBranch, neg_mul_neg, mul_comm, add_mul, exp_add,
    ← eq_inv_mul_iff_mul_eq₀ (exp_ne_zero _), ← exp_neg, mul_comm _ z]
  simpa [hz, norm_exp, neg_mul] using norm_mul_exp_arg_mul_I (z * exp (-(α : ℂ) * I))

/-- A number of magnitude less than 2π cannot be a nonzero integer multiple of 2π. -/
theorem ne_two_pi_mul_of_abs_lt {x : ℝ} (hx : |x| < 2 * π) (n : ℤ) (hn : n ≠ 0) :
    x ≠ 2 * π * n := by
  rintro rfl
  rw [abs_mul, abs_of_pos Real.two_pi_pos] at hx
  exact hx.not_ge (le_mul_of_one_le_right Real.two_pi_pos.le (by exact_mod_cast Int.one_le_abs hn))

/-- Away from nonzero multiples of 2π, only zero has vanishing half-angle sine. -/
theorem eq_zero_or_sin_half_ne_zero {x : ℝ} (h : ∀ n : ℤ, n ≠ 0 → x ≠ 2 * π * n) :
    x = 0 ∨ Real.sin (x / 2) ≠ 0 := by
  refine or_iff_not_imp_left.mpr fun hx hs ↦ ?_
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hs
  have eq : x = 2 * π * n := by linarith
  exact h n (fun e ↦ hx (by simpa [e] using eq)) eq

/-- The change along a path between two points is the integral of its continuous derivative. -/
theorem path_sub_eq_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {H Hd : ℝ → E} {lo hi : ℝ}
    (hd : ∀ s ∈ Icc lo hi, HasDerivWithinAt H (Hd s) (Icc lo hi) s)
    (hc : ContinuousOn Hd (Icc lo hi)) {a b : ℝ}
    (ha : a ∈ Icc lo hi) (hb : b ∈ Icc lo hi) :
    H b - H a = ∫ s in a..b, Hd s := by
  have sub := uIcc_subset_Icc ha hb
  symm
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (fun s hs ↦ ((hd s (sub hs)).mono sub).continuousWithinAt) (fun s hs ↦ ?_)
    (hc.mono sub).intervalIntegrable
  exact (((hd s (sub (Ioo_subset_Icc_self hs))).mono sub).hasDerivAt
    (Icc_mem_nhds hs.1 hs.2)).hasDerivWithinAt

/-- An even function integrates over [−½,½] to twice its integral over [0,½]. -/
theorem integral_even_unit_interval {f : ℝ → ℝ} (hc : Continuous f) (he : ∀ t, f (-t) = f t) :
    (∫ t in (-(1 / 2) : ℝ)..(1 / 2), f t) = 2 * ∫ t in (0 : ℝ)..(1 / 2), f t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ 0) (hc.intervalIntegrable 0 _),
    ← neg_zero, ← intervalIntegral.integral_comp_neg, two_mul]
  simp only [he, neg_zero]

/-- For natural numbers j ≤ N the ratio j/N lies in the closed unit interval. -/
theorem div_mem_unitInterval_of_le {N j : ℕ} (h : j ≤ N) : (j : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
  ⟨by positivity, div_le_one_of_le₀ (Nat.cast_le.mpr h) (Nat.cast_nonneg N)⟩

/-- Shifting the index by one turns a sum from 1 to N into a sum over the first N naturals. -/
theorem sum_Icc_one_eq_sum_range {E : Type*} [AddCommMonoid E] (f : ℕ → E) (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, f j = ∑ k ∈ Finset.range N, f (k + 1) := by
  simpa [Finset.Ico_add_one_right_eq_Icc, Nat.add_comm] using
    Finset.sum_Ico_eq_sum_range f 1 (N + 1)

end ContinuousEvolutions
end
