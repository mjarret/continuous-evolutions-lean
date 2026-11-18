/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersRegularity

/-!
# All orders: a crude Taylor remainder for matrix-valued functions

Towards Lemma `cell` of `analysis/higher-order/allorders.tex`: the corrected generator
`K̃_K(s + ετ)` differs from `H(s) + Σ_{m ≤ K} ε^m v_m(τ)` by `O(ε^{K+1})`. The ingredient is a
two-sided Taylor bound with the global iterated derivative and without the factorial (which the
constants of Theorem 1 do not need): if `‖f^{(n+1)}‖ ≤ C` on `[0,1]` then
`‖f x - Σ_{k ≤ n} (x-a)^k/k! f^{(k)}(a)‖ ≤ C |x - a|^{n+1}` for `a, x ∈ [0,1]`
(`norm_taylor_remainder_le`). The proof is by induction on `n` with the mean value inequality on the
segment `[[a, x]]`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The derivative of the Taylor monomial `(x - a)^{k+1}/(k+1)! • v`. -/
theorem hasDerivAt_taylor_term (a : ℝ) (v : 𝕄) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ((x - a) ^ (k + 1) / (k + 1).factorial : ℝ) • v)
      (((t - a) ^ k / k.factorial : ℝ) • v) t := by
  have h := (((hasDerivAt_id t).sub_const a).fun_pow (k + 1)).div_const
    ((k + 1).factorial : ℝ) |>.smul_const v
  convert h using 2
  simp only [id, Nat.add_sub_cancel, mul_one]
  rw [Nat.factorial_succ]
  push_cast
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- **Crude Taylor remainder.** -/
theorem norm_taylor_remainder_le {f : ℝ → 𝕄} (hf : ContDiff ℝ ∞ f) :
    ∀ (n : ℕ) {C : ℝ}, (∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv (n + 1) f y‖ ≤ C) →
      ∀ a ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1,
        ‖f x - ∑ k ∈ Finset.range (n + 1), ((x - a) ^ k / k.factorial : ℝ) • iteratedDeriv k f a‖
          ≤ C * |x - a| ^ (n + 1) := by
  intro n
  induction n generalizing f with
  | zero =>
    intro C hC a ha x hx
    simp only [zero_add, Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, one_smul, iteratedDeriv_zero, pow_one]
    have hsub := Set.uIcc_subset_Icc ha hx
    have h := (convex_uIcc a x).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := deriv f) (C := C)
      (fun t _ ↦ ((hf.differentiable (by simp)) t).hasDerivAt.hasDerivWithinAt)
      (fun t ht ↦ by
        have := hC t (hsub ht)
        rwa [iteratedDeriv_one] at this)
      Set.left_mem_uIcc Set.right_mem_uIcc
    simpa only [Real.norm_eq_abs] using h
  | succ n ih =>
    intro C hC a ha x hx
    have hf' : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
    have hC' : ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv (n + 1) (deriv f) y‖ ≤ C := fun y hy ↦ by
      rw [← iteratedDeriv_succ']; exact hC y hy
    -- the remainder and its derivative
    set R : ℝ → 𝕄 := fun x ↦ f x - (∑ j ∈ Finset.range (n + 1),
      ((x - a) ^ (j + 1) / (j + 1).factorial : ℝ) • iteratedDeriv (j + 1) f a + f a) with hRdef
    have hRx : ∀ x, f x - ∑ k ∈ Finset.range (n + 1 + 1),
        ((x - a) ^ k / k.factorial : ℝ) • iteratedDeriv k f a = R x := by
      intro x
      simp only [hRdef, Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one,
        div_one, one_smul, iteratedDeriv_zero]
    have hsum : ∀ t, HasDerivAt (fun x ↦ ∑ j ∈ Finset.range (n + 1),
        ((x - a) ^ (j + 1) / (j + 1).factorial : ℝ) • iteratedDeriv (j + 1) f a)
        (∑ j ∈ Finset.range (n + 1), ((t - a) ^ j / j.factorial : ℝ) • iteratedDeriv (j + 1) f a)
        t := fun t ↦ by
      have h := HasDerivAt.sum (u := Finset.range (n + 1))
        (A := fun j x ↦ ((x - a) ^ (j + 1) / (j + 1).factorial : ℝ) • iteratedDeriv (j + 1) f a)
        (A' := fun j ↦ ((t - a) ^ j / j.factorial : ℝ) • iteratedDeriv (j + 1) f a)
        (fun j _ ↦ hasDerivAt_taylor_term a _ j t)
      convert h using 1
      funext x
      simp only [Finset.sum_apply]
    have hR' : ∀ t, HasDerivAt R (deriv f t - ∑ j ∈ Finset.range (n + 1),
        ((t - a) ^ j / j.factorial : ℝ) • iteratedDeriv (j + 1) f a) t := fun t ↦
      ((hf.differentiable (by simp)) t).hasDerivAt.sub ((hsum t).add_const (f a))
    have hRa : R a = 0 := by
      simp only [hRdef, sub_self, zero_pow (Nat.succ_ne_zero _), zero_div, zero_smul,
        Finset.sum_const_zero, zero_add]
    have hsub := Set.uIcc_subset_Icc ha hx
    -- the derivative bound on the segment, from the induction hypothesis for `deriv f`
    have hbound : ∀ t ∈ uIcc a x, ‖deriv f t - ∑ j ∈ Finset.range (n + 1),
        ((t - a) ^ j / j.factorial : ℝ) • iteratedDeriv (j + 1) f a‖ ≤ C * |x - a| ^ (n + 1) := by
      intro t ht
      have h := ih hf' hC' a ha t (hsub ht)
      simp_rw [← iteratedDeriv_succ'] at h
      refine h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
        (Set.abs_sub_left_of_mem_uIcc ht) _) ?_)
      exact (norm_nonneg _).trans (hC 0 (by norm_num))
    have h := (convex_uIcc a x).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := R) (C := C * |x - a| ^ (n + 1)) (fun t _ ↦ (hR' t).hasDerivWithinAt) hbound
      Set.left_mem_uIcc Set.right_mem_uIcc
    rw [hRa, sub_zero, Real.norm_eq_abs] at h
    rw [hRx]
    refine h.trans_eq ?_
    ring

end RoundedClocksExt
