/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Definitions
import Mathlib.Analysis.Convex.Deriv

/-!
# Choice of the order for a Gevrey Hamiltonian

The factorial bound gives a geometric majorant for the time scale. The second
derivative of the logarithm of the power controls the loss at either nearest integer.
-/

noncomputable section
namespace ContinuousEvolutions.Exponential
open Real Filter
open scoped Topology

variable {a κ c : ℝ}

/-- X is at most the Gevrey bound C Dʲ (j!)ᵃ for the derivative of order j. -/
public abbrev HasGevreyBound (X a C D : ℝ) (j : ℕ) : Prop :=
  X ≤ C * D ^ j * (j.factorial : ℝ) ^ a

/-- For j ≤ K, a Gevrey derivative of order j contributes at most a geometric term. -/
public theorem scale_term_le {C D b p X : ℝ} {j : ℕ}
    (ha : 1 ≤ a) (hC : 0 < C) (hD : 0 < D) (hb : 0 < b) (hp : 0 < p) (hj : (j : ℝ) ≤ b)
    (hX : HasGevreyBound X a C D j) :
    (p * b) ^ j / j.factorial * X ≤ C * (p * D * b ^ a) ^ j := by
  have hf : (j.factorial : ℝ) ≤ b ^ j :=
    (show (j.factorial : ℝ) ≤ (j : ℝ) ^ j by exact_mod_cast Nat.factorial_le_pow j).trans
      (pow_le_pow_left₀ (by positivity) hj _)
  have h : (j.factorial : ℝ) ^ (a - 1) ≤ (b ^ (a - 1)) ^ j := by
    rw [rpow_pow_comm hb.le]
    exact rpow_le_rpow (by positivity) hf (sub_nonneg.mpr ha)
  calc
    _ ≤ (p * b) ^ j / j.factorial * (C * D ^ j * (j.factorial : ℝ) ^ a) :=
      mul_le_mul_of_nonneg_left hX (by positivity)
    _ = C * (p * D * b) ^ j * (j.factorial : ℝ) ^ (a - 1) := by
      rw [rpow_sub_one (by positivity : (j.factorial : ℝ) ≠ 0), mul_pow, mul_pow, mul_pow]
      ring
    _ ≤ C * (p * D * b) ^ j * (b ^ (a - 1)) ^ j := by gcongr
    _ = _ := by
      rw [mul_assoc, ← mul_pow, rpow_sub_one hb.ne']
      field_simp

/-- The function g is nonnegative on S. -/
private abbrev IsNonnegOn (g : ℝ → ℝ) (S : Set ℝ) : Prop := ∀ t ∈ S, 0 ≤ g t

/-- A stationary point minimizes a function with nonnegative second derivative. -/
private theorem stationary_min {S : Set ℝ} {x : ℝ} {f g g' : ℝ → ℝ}
    (hS : Convex ℝ S) (hx : x ∈ interior S)
    (df : ∀ t ∈ S, HasDerivAt f (g t) t) (dg : ∀ t ∈ S, HasDerivAt g (g' t) t)
    (pos : IsNonnegOn g' S) (zero : g x = 0) : IsMinOn f S x := by
  have cv := convexOn_of_hasDerivWithinAt2_nonneg hS (f' := g) (f'' := g')
    (show ContinuousOn f S from fun t ht ↦ (df t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (df t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ (dg t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ pos t (interior_subset ht))
  apply cv.isMinOn_of_leftDeriv_eq_zero hx
  rw [(df x (interior_subset hx)).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio x), zero]

/-- The exponent K log(cK^a/T) has derivative log(cK^a/T) + a and second derivative a/K.
Subtracting it from its upper quadratic approximation bounds the loss from rounding. -/
public theorem power_min_and_rounding {T : ℝ} (ha : 0 < a) (hc : 0 < c) (ht : 0 < T) :
    let x := exp (-1) * (T / c) ^ (1 / a)
    IsMinOn (fun K : ℝ ↦ (c * K ^ a / T) ^ K) (Set.Ioi 0) x ∧
    (c * x ^ a / T) ^ x = exp (-a * x) ∧
    (1 / 2 < x → ∀ K : ℝ, |K - x| ≤ 1 / 2 →
      (c * K ^ a / T) ^ K ≤ exp (-a * x + a / (8 * (x - 1 / 2)))) := by
  intro x
  have hx : 0 < x := by unfold x; positivity
  let f (K : ℝ) := K * log (c * K ^ a / T)
  let g (K : ℝ) := log (c * K ^ a / T) + a
  have dl (K : ℝ) (hK : 0 < K) :
      HasDerivAt (fun y : ℝ ↦ log (c * y ^ a / T)) (a / K) K := by
    have d := ((((hasDerivAt_id' K).rpow_const (p := a) (Or.inl hK.ne')).const_mul c).div_const T)
      |>.log (by dsimp; positivity)
    convert d using 1
    dsimp
    rw [rpow_sub_one hK.ne']
    field_simp
  have df (K : ℝ) (hK : 0 < K) : HasDerivAt f (g K) K := by
    convert (hasDerivAt_id' K).mul (dl K hK) using 1
    unfold g
    field_simp
  have dg (K : ℝ) (hK : 0 < K) : HasDerivAt g (a / K) K := (dl K hK).add_const a
  have zero : g x = 0 := by
    unfold g x
    rw [mul_rpow (exp_pos _).le (by positivity), one_div,
      rpow_inv_rpow (by positivity) ha.ne', ← exp_mul, neg_one_mul,
      show c * (exp (-a) * (T / c)) / T = exp (-a) by field_simp, log_exp, neg_add_cancel]
  have val : f x = -a * x := by
    unfold f
    unfold g at zero
    rw [eq_neg_of_add_eq_zero_left zero, mul_comm]
  have power (K : ℝ) (hK : 0 < K) : (c * K ^ a / T) ^ K = exp (f K) := by
    rw [rpow_def_of_pos (by positivity : 0 < c * K ^ a / T), mul_comm]
  refine ⟨?_, by rw [power x hx, val], ?_⟩
  · have min := stationary_min (convex_Ioi (0 : ℝ)) (x := x) (by simpa using hx)
      df dg (fun K hK ↦ div_nonneg ha.le (le_of_lt hK)) zero
    intro K hK
    change (c * x ^ a / T) ^ x ≤ (c * K ^ a / T) ^ K
    rw [power x hx, power K hK]
    exact exp_le_exp.mpr (min hK)
  intro large K near
  let b := x - 1 / 2
  let M := a / b
  have hb : 0 < b := sub_pos.mpr large
  have hK : b ≤ K := by unfold b; linarith only [(abs_le.mp near).1]
  have min : IsMinOn (fun t ↦ M / 2 * (t - x) ^ 2 - f t) (Set.Ici b) x := by
    refine stationary_min (g := fun t ↦ M * (t - x) - g t) (g' := fun t ↦ M - a / t)
      (convex_Ici b) (by simp [b]) ?_ ?_ ?_ (by simp [zero])
    · intro t ht
      convert ((((hasDerivAt_id' t).sub_const x).pow 2).const_mul (M / 2)).sub
        (df t (hb.trans_le ht)) using 1
      dsimp
      ring
    · intro t ht
      simpa using (((hasDerivAt_id' t).sub_const x).const_mul M).sub (dg t (hb.trans_le ht))
    · exact fun t ht ↦ sub_nonneg.mpr (div_le_div_of_nonneg_left ha.le hb ht)
  have h := min (show K ∈ Set.Ici b from hK)
  simp only [Set.mem_setOf_eq, sub_self, zero_pow two_ne_zero, mul_zero, val] at h
  rw [power K (hb.trans_le hK), exp_le_exp]
  calc
    _ ≤ -a * x + M / 2 * (K - x) ^ 2 := by linarith only [h]
    _ ≤ -a * x + M / 2 * (1 / 2) ^ 2 := by
      have hm : 0 ≤ M := div_nonneg ha.le hb.le
      gcongr _ + _ * ?_
      exact sq_le_sq.mpr (near.trans (le_abs_self _))
    _ = _ := by unfold M; change _ = -a * x + a / (8 * b); field_simp; ring

/-- For every large T with K = K(T) ≥ 2 the error is at most 3T/(40κK) · (cKᵃ/T)ᴷ. -/
public abbrev HasBoundAtOrder {E : Type*} [Norm E] (err : ℕ → E) (K : ℕ → ℕ) (κ c a : ℝ) : Prop :=
  ∀ᶠ T : ℕ in atTop, 2 ≤ K T →
    ‖err T‖ ≤ 3 * T / (40 * κ * K T) * (c * (K T : ℝ) ^ a / T) ^ K T

/-- At either nearest integer the power differs from its minimum by a bounded factor,
and T/K is of order T^(1-1/a). -/
public theorem isBigO_nearest {E : Type*} [Norm E] {err : ℕ → E} {K : ℕ → ℕ}
    (ha : 0 < a) (hc : 0 < c) (hm : 0 < κ)
    (near : IsNearestInteger K fun T ↦ exp (-1) * ((T : ℝ) / c) ^ (1 / a))
    (bound : HasBoundAtOrder err K κ c a) :
    err =O[atTop] fun T : ℕ ↦
      (T : ℝ) ^ (1 - 1 / a) * exp (-(a / exp 1) * ((T : ℝ) / c) ^ (1 / a)) := by
  let x := fun T : ℕ ↦ exp (-1) * ((T : ℝ) / c) ^ (1 / a)
  have tend : Tendsto x atTop atTop := ((tendsto_rpow_atTop (by positivity : 0 < 1 / a)).comp
    (tendsto_natCast_atTop_atTop.atTop_div_const hc)).const_mul_atTop (exp_pos _)
  have loss : Tendsto (fun T ↦ a / (8 * (x T - 1 / 2))) atTop (𝓝 0) := by
    simp only [sub_eq_add_neg]
    exact ((tendsto_atTop_add_const_right _ _ tend).const_mul_atTop
      (by norm_num : (0 : ℝ) < 8)).const_div_atTop a
  let M := 3 * exp 1 * exp 1 * c ^ (1 / a) / (20 * κ)
  refine Asymptotics.IsBigO.of_bound M ?_
  filter_upwards [tend.eventually_ge_atTop 3, eventually_ge_atTop 1, near, bound,
    loss.eventually_le_const zero_lt_one] with T big one close le penalty
  have ht : (0 : ℝ) < T := Nat.cast_pos.mpr one
  have large : 1 / 2 < x T := by linarith only [big]
  have hx : 0 < x T := by linarith only [large]
  change |(K T : ℝ) - x T| ≤ 1 / 2 at close
  have half : x T / 2 ≤ K T := by linarith only [(abs_le.mp close).1, big]
  have hK : (2 : ℝ) ≤ K T := by linarith only [(abs_le.mp close).1, big]
  have rounding := (power_min_and_rounding ha hc ht).2.2 large _ close
  rw [rpow_natCast] at rounding
  have split : (T : ℝ) / x T = exp 1 * c ^ (1 / a) * (T : ℝ) ^ (1 - 1 / a) := by
    unfold x
    rw [div_rpow ht.le hc.le, rpow_sub ht, rpow_one, exp_neg]
    field_simp
  have expo : -(a / exp 1) * ((T : ℝ) / c) ^ (1 / a) = -a * x T := by
    unfold x
    rw [exp_neg]
    field_simp
  rw [Real.norm_of_nonneg (by positivity), expo]
  calc
    _ ≤ 3 * T / (40 * κ * K T) * (c * (K T : ℝ) ^ a / T) ^ K T := le (by exact_mod_cast hK)
    _ ≤ 3 * T / (40 * κ * (x T / 2)) * exp (-a * x T + 1) := by
      refine mul_le_mul (by gcongr) (rounding.trans ?_) (by positivity) (by positivity)
      exact exp_le_exp.mpr (by gcongr)
    _ = T / x T * exp 1 * exp (-a * x T) * 3 / (20 * κ) := by
      rw [exp_add]
      field_simp
      ring
    _ = _ := by rw [split]; unfold M; ring

end ContinuousEvolutions.Exponential
end
