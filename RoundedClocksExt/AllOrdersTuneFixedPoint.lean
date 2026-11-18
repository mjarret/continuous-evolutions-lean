/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersUniform

/-!
# Target B2, step (L3): the fixed point in the tuning coefficients

The all-order tuning construction (normalform.tex, thm:tuneconstr) chooses the tuning coefficients `a = b/T` by solving
`F_T(b) = M b + E_T(b) = 0`, where `M` is the invertible moment matrix `(∫ χ_j (λ_p − λ_d))` and the perturbation
`E_T` is `O(1/T)` with Lipschitz constant `O(1/T)` on a fixed ball. For large `T` the map `b ↦ −M⁻¹ E_T(b)` is a
contraction of the ball, and its fixed point solves the equation.

* `exists_zero_of_contraction`: `M b + E b = 0` has a solution in `closedBall 0 R` if `M⁻¹ E` maps the ball into itself
  with Lipschitz constant `1/2`;
* `exists_tuning_fixedPoint`: for a family `E_T` with `‖E_T b‖ ≤ c₀/T` and Lipschitz constant `c₁/T` on the unit ball,
  there is `T₀` such that `M b + E_T b = 0` has a solution `b` with `‖b‖ ≤ 1` for every `T ≥ T₀`.
-/

@[expose] public section

open scoped NNReal
open Set Metric

noncomputable section

namespace RoundedClocksExt

/-- A perturbation of an invertible linear map has a zero in the ball if the perturbation, pulled back by the inverse,
maps the ball into itself with Lipschitz constant `1/2` (Banach fixed point). -/
theorem exists_zero_of_contraction {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (M : V ≃L[ℝ] V) (E : V → V) {R : ℝ}
    (hmaps : ∀ b ∈ closedBall (0 : V) R, ‖M.symm (E b)‖ ≤ R)
    (hlip : ∀ b ∈ closedBall (0 : V) R, ∀ b' ∈ closedBall (0 : V) R,
      ‖M.symm (E b) - M.symm (E b')‖ ≤ 2⁻¹ * ‖b - b'‖)
    (hR : 0 ≤ R) :
    ∃ b ∈ closedBall (0 : V) R, M b + E b = 0 := by
  set f : V → V := fun b ↦ -M.symm (E b) with hf
  have hsf : MapsTo f (closedBall (0 : V) R) (closedBall (0 : V) R) := fun b hb ↦ by
    rw [mem_closedBall, dist_zero_right, hf, norm_neg]
    exact hmaps b hb
  have hcon : ContractingWith (2⁻¹ : ℝ≥0) (hsf.restrict f _ _) := by
    refine ⟨by rw [inv_lt_one₀ (by norm_num)]; norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    simp only [MapsTo.val_restrict_apply, hf, NNReal.coe_inv, NNReal.coe_ofNat]
    rw [neg_sub_neg, norm_sub_rev]
    exact hlip x x.2 y y.2
  obtain ⟨y, hy, hfix, -⟩ := hcon.exists_fixedPoint' isClosed_closedBall.isComplete hsf
    (mem_closedBall_self hR) (edist_ne_top _ _)
  refine ⟨y, hy, ?_⟩
  have h : -M.symm (E y) = y := hfix
  have h2 : M y = -E y := by
    conv_lhs => rw [← h]
    rw [map_neg, ContinuousLinearEquiv.apply_symm_apply]
  rw [h2, neg_add_cancel]

/-- **The tuning fixed point (L3).** Let `M` be an invertible linear map and `E_T` a family of maps with
`‖E_T b‖ ≤ c₀/T` and `‖E_T b − E_T b'‖ ≤ (c₁/T)‖b − b'‖` on the closed unit ball, for `T ≥ 1`. Then there is `T₀`
such that for every integer `T ≥ T₀` the equation `M b + E_T b = 0` has a solution `b` with `‖b‖ ≤ 1`. -/
theorem exists_tuning_fixedPoint {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (M : V ≃L[ℝ] V) (E : ℕ → V → V) {c₀ c₁ : ℝ}
    (hE0 : ∀ T : ℕ, 1 ≤ T → ∀ b ∈ closedBall (0 : V) 1, ‖E T b‖ ≤ c₀ / T)
    (hE1 : ∀ T : ℕ, 1 ≤ T → ∀ b ∈ closedBall (0 : V) 1, ∀ b' ∈ closedBall (0 : V) 1,
      ‖E T b - E T b'‖ ≤ c₁ / T * ‖b - b'‖) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∃ b ∈ closedBall (0 : V) 1, M b + E T b = 0 := by
  set m : ℝ := ‖(M.symm : V →L[ℝ] V)‖ with hm
  have hm0 : 0 ≤ m := norm_nonneg _
  refine ⟨⌈2 * m * (|c₀| + |c₁|)⌉₊ + 1, fun T hT ↦ ?_⟩
  have hT1 : 1 ≤ T := by omega
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT1
  have hTbig : 2 * m * (|c₀| + |c₁|) ≤ T := by
    have h1 := Nat.le_ceil (2 * m * (|c₀| + |c₁|))
    have h2 : ((⌈2 * m * (|c₀| + |c₁|)⌉₊ + 1 : ℕ) : ℝ) ≤ T := by exact_mod_cast hT
    push_cast at h2
    linarith
  have hc0 : m * |c₀| / T ≤ 1 := by
    rw [div_le_one hTpos]
    nlinarith [abs_nonneg c₀, abs_nonneg c₁, mul_nonneg hm0 (abs_nonneg c₁)]
  have hc1 : m * |c₁| / T ≤ 2⁻¹ := by
    rw [div_le_iff₀ hTpos]
    nlinarith [abs_nonneg c₀, abs_nonneg c₁, mul_nonneg hm0 (abs_nonneg c₀)]
  refine exists_zero_of_contraction M (E T) (fun b hb ↦ ?_) (fun b hb b' hb' ↦ ?_) zero_le_one
  · calc ‖M.symm (E T b)‖ ≤ m * ‖E T b‖ := (M.symm : V →L[ℝ] V).le_opNorm _
      _ ≤ m * (|c₀| / T) :=
          mul_le_mul_of_nonneg_left ((hE0 T hT1 b hb).trans
            (div_le_div_of_nonneg_right (le_abs_self _) hTpos.le)) hm0
      _ = m * |c₀| / T := by ring
      _ ≤ 1 := hc0
  · have h := hE1 T hT1 b hb b' hb'
    calc ‖M.symm (E T b) - M.symm (E T b')‖ = ‖M.symm (E T b - E T b')‖ := by rw [map_sub]
      _ ≤ m * ‖E T b - E T b'‖ := (M.symm : V →L[ℝ] V).le_opNorm _
      _ ≤ m * (|c₁| / T * ‖b - b'‖) :=
          mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (le_abs_self _) hTpos.le) (norm_nonneg _))) hm0
      _ = m * |c₁| / T * ‖b - b'‖ := by ring
      _ ≤ 2⁻¹ * ‖b - b'‖ := mul_le_mul_of_nonneg_right hc1 (norm_nonneg _)

end RoundedClocksExt
