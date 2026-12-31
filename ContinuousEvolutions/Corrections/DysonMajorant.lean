/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Corrections.JetDyson
import Mathlib.Analysis.ODE.Gronwall

/-!
# Bounds for the two evolutions from the center
-/

@[expose] public noncomputable section
namespace ContinuousEvolutions.JetSeries
open Real intervalIntegral Jet

variable {S : JetScale} {A : Type*} [CStarAlgebra A] {B : ℝ → Jet S A}

local notation "πₜ" => Jet.trunc (S := S) (A := A)

/-- For |s| ≤ |t| the norm of f(s) is at most (a + d) exp(a|s|)(exp(d|s|) − 1) + d exp(a|s|). -/
abbrev HasGrowthBound (f : ℝ → Jet S A) (a d t : ℝ) : Prop :=
  ∀ s, |s| ≤ |t| → ‖f s‖ ≤ (a + d) * (exp (a * |s|) * (exp (d * |s|) - 1)) + d * exp (a * |s|)

/-- Integrating the derivative of the comparison function bounds one Picard iterate. -/
private theorem integral_step {f : ℝ → Jet S A} {a d t : ℝ}
    (hf : HasGrowthBound f a d t) :
    ‖∫ s in 0..t, f s‖ ≤ exp (a * |t|) * (exp (d * |t|) - 1) := by
  let E s := exp (a * s) * (exp (d * s) - 1)
  let g s := (a + d) * E s + d * exp (a * s)
  have dg (s : ℝ) : HasDerivAt E (g s) s := by
    have der (b : ℝ) := ((hasDerivAt_id' s).const_mul b).exp
    exact ((der a).mul ((der d).sub_const 1)).congr_deriv (by unfold g E; ring)
  have cg : Continuous g := by unfold g E; fun_prop
  have forward (F : ℝ → Jet S A) (h : ∀ s, 0 ≤ s → s ≤ |t| → ‖F s‖ ≤ g s) :
      ‖∫ s in 0..|t|, F s‖ ≤ E |t| := by
    refine (norm_integral_le_of_norm_le (abs_nonneg t)
      (Filter.Eventually.of_forall fun s hs ↦ h s hs.1.le hs.2)
      (cg.intervalIntegrable ..)).trans_eq ?_
    rw [integral_eq_sub_of_hasDerivAt (fun s _ ↦ dg s) (cg.intervalIntegrable ..)]
    simp [E]
  have le (s : ℝ) (h : |s| ≤ |t|) : ‖f s‖ ≤ g |s| := hf s h
  rcases le_total 0 t with ht | ht
  · have h := forward f fun s hs l ↦ by
      simpa [abs_of_nonneg hs] using le s (by rwa [abs_of_nonneg hs])
    rwa [abs_of_nonneg ht] at h ⊢
  have h := forward (fun s ↦ f (-s)) fun s hs l ↦ by
    simpa [abs_of_nonneg hs] using le (-s) (by rwa [abs_neg, abs_of_nonneg hs])
  rw [integral_comp_neg, neg_zero, integral_symm, norm_neg] at h
  rw [abs_of_nonpos ht, neg_neg] at h
  rwa [abs_of_nonpos ht]

/-- The map t ↦ L(t, U(t)) is continuous for every continuous path U. -/
abbrev PreservesContinuity (L : ℝ → Jet S A → Jet S A) : Prop :=
  ∀ U : ℝ → Jet S A, Continuous U → Continuous fun t ↦ L t (U t)

/-- If x − y has order at least n, then L(t, x) − L(t, y) has order at least n + 1. -/
abbrev RaisesOrder (L : ℝ → Jet S A → Jet S A) : Prop :=
  ∀ t x y n, HasOrderAtLeast n (x - y) → HasOrderAtLeast (n + 1) (L t x - L t y)

/-- V is the integral of R from time 0. -/
abbrev IsIntegralFromZero (V R : ℝ → Jet S A) : Prop := ∀ t, V t = ∫ s in 0..t, R s

/-- Picard iteration from V terminates and bounds the difference from V by comparison. -/
private theorem evolution_bound (L : ℝ → Jet S A → Jet S A)
    (cl : PreservesContinuity L)
    (order : RaisesOrder L)
    {V R : ℝ → Jet S A} (cv : Continuous V) (cr : Continuous R)
    (hv : IsIntegralFromZero V R) :
    ∃ U : ℝ → Jet S A, (Continuous U ∧ ∀ t, U t = ∫ s in 0..t, L s (U s)) ∧
      ∀ (m : ℕ) (t a d : ℝ), 0 ≤ a → 0 ≤ d → (∀ s, |s| ≤ |t| → ∀ Z,
        normUpTo m (L s Z - R s) ≤ (a + d) * normUpTo m (Z - V s) + d * exp (a * |s|)) →
        normUpTo m (U t - V t) ≤ exp (a * |t|) * (exp (d * |t|) - 1) := by
  let F (U : ℝ → Jet S A) t := ∫ s in 0..t, L s (U s)
  have approx (n : ℕ) : ∃ U, Continuous U ∧ (∀ t, HasOrderAtLeast n (U t - F U t)) ∧
      ∀ (m : ℕ) (t a d : ℝ), 0 ≤ a → 0 ≤ d → (∀ s, |s| ≤ |t| → ∀ Z,
        normUpTo m (L s Z - R s) ≤ (a + d) * normUpTo m (Z - V s) + d * exp (a * |s|)) →
        normUpTo m (U t - V t) ≤ exp (a * |t|) * (exp (d * |t|) - 1) := by
    induction n with
    | zero =>
      refine ⟨V, cv, fun _ _ _ h ↦ by omega, fun m t a d _ hd _ ↦ ?_⟩
      rw [sub_self, normUpTo, map_zero, norm_zero]
      exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr (one_le_exp (by positivity)))
    | succ n ih =>
      obtain ⟨U, cu, hu, bound⟩ := ih
      have cf : Continuous (F U) := continuous_primitive (cl U cu).intervalIntegrable _
      refine ⟨F U, cf, fun t ↦ ?_, fun m t a d ha hd h ↦ ?_⟩
      · exact integral_congr_below (cl U cu) (cl _ cf) (fun s ↦ order s _ _ n (hu s)) _ _
      unfold F
      rw [hv, ← integral_sub ((cl U cu).intervalIntegrable ..) (cr.intervalIntegrable ..)]
      rw [normUpTo, ← (πₜ m).intervalIntegral_comp_comm
        (((cl U cu).sub cr).intervalIntegrable ..)]
      exact integral_step fun s hs ↦ (h s hs _).trans (add_le_add_left
        (mul_le_mul_of_nonneg_left (bound m s a d ha hd fun u l ↦ h u (l.trans hs))
          (by positivity)) _)
  obtain ⟨U, c, h, b⟩ := approx ((S.k + 2) * S.k + 2)
  exact ⟨U, ⟨c, fun t ↦ sub_eq_zero.mp (h t).eq_zero⟩, b⟩

/-- Right multiplication by a centered evolution costs at most its exponential bound. -/
theorem norm_mul_one_add {V : Jet S A} {b : ℝ} (hv : ‖V‖ ≤ exp b - 1) (n : ℕ) (Z : Jet S A) :
    normUpTo n (Z * (1 + V)) ≤ normUpTo n Z * exp b := by
  rw [mul_add, mul_one]
  linarith only [normUpTo_add_le n Z (Z * V), normUpTo_mul_le n Z V,
    mul_le_mul_of_nonneg_left ((normUpTo_le n V).trans hv) (norm_nonneg (πₜ n Z))]

/-- Left multiplication obeys the same exponential bound. -/
theorem norm_one_add_mul {W : Jet S A} {b : ℝ} (hw : ‖W‖ ≤ exp b - 1) (n : ℕ) (Z : Jet S A) :
    normUpTo n ((1 + W) * Z) ≤ exp b * normUpTo n Z := by
  rw [add_mul, one_mul]
  linarith only [normUpTo_add_le n Z (W * Z), normUpTo_mul_le n W Z,
    mul_le_mul_of_nonneg_right ((normUpTo_le n W).trans hw) (norm_nonneg (πₜ n Z))]

/-- At every time the norm of R is at most a(‖V‖ + 1). -/
abbrev HasLinearGrowth (R V : ℝ → Jet S A) (a : ℝ) : Prop := ∀ t, ‖R t‖ ≤ a * ‖V t‖ + a

/-- Gronwall's inequality from the center bounds the change in either time direction. -/
theorem norm_change_le {V R : ℝ → Jet S A} {a : ℝ} (cv : Continuous V)
    (init : V 0 = 0) (deriv : ∀ t, HasDerivAt V (R t) t)
    (le : HasLinearGrowth R V a) (t : ℝ) : ‖V t‖ ≤ exp (a * |t|) - 1 := by
  have forward {f g : ℝ → Jet S A} (cf : Continuous f) (hf : f 0 = 0)
      (df : ∀ s, HasDerivAt f (g s) s) (h : ∀ s, ‖g s‖ ≤ a * ‖f s‖ + a) :
      ‖f |t|‖ ≤ exp (a * |t|) - 1 := by
    refine (norm_le_gronwallBound_of_norm_deriv_right_le cf.continuousOn
      (fun s _ ↦ (df s).hasDerivWithinAt) (by rw [hf, norm_zero] : ‖f 0‖ ≤ 0)
      (fun s _ ↦ h s) |t| ⟨abs_nonneg t, le_rfl⟩).trans_eq ?_
    by_cases ha : a = 0 <;> simp [gronwallBound, ha]
  rcases le_total 0 t with ht | ht
  · simpa only [abs_of_nonneg ht] using forward cv init deriv le
  have h := forward (g := fun s ↦ -R (-s)) (cv.comp continuous_neg)
    (by simpa using init) (fun s ↦ by
      simpa using (deriv (-s)).scomp s (hasDerivAt_neg s))
    (fun s ↦ by rw [norm_neg]; exact le _)
  simpa only [Function.comp_apply, abs_of_nonpos ht, neg_neg] using h

/-- The difference from the identity costs at most the exponential minus one. -/
theorem FromCenter.bound {V : ℝ → Jet S A} {a : ℝ} (hv : FromCenter B V)
    (cb : Continuous B) (hb : IsBoundedBy B a) (t : ℝ) : ‖V t‖ ≤ exp (a * |t|) - 1 := by
  have c : Continuous fun s ↦ B s * (1 + V s) := cb.mul (continuous_const.add hv.1)
  refine norm_change_le hv.1 (by rw [hv.2, integral_same]) (fun s ↦
    (c.integral_hasStrictDerivAt 0 s).hasDerivAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall hv.2)) (fun s ↦ ?_) t
  rw [mul_add, mul_one, add_comm (_ * _)]
  exact (norm_add_le ..).trans (add_le_add (hb s)
    ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (hb s) (norm_nonneg _))))

/-- A change of generator of size d changes the evolution by at most exp(a|t|)(exp(d|t|) − 1). -/
theorem fromCenter_compare {C V : ℝ → Jet S A} {a : ℝ} (ha : 0 ≤ a)
    (cC : Continuous C) (hv : FromCenter C V) (hc : IsBoundedBy C a)
    (hB : IsPositiveOrderGenerator B) :
    ∃ U, FromCenter B U ∧ ∀ (m : ℕ) (t d : ℝ), 0 ≤ d →
      (∀ s, |s| ≤ |t| → normUpTo m (B s - C s) ≤ d) →
      normUpTo m (U t - V t) ≤ exp (a * |t|) * (exp (d * |t|) - 1) := by
  have bv := hv.bound cC hc
  obtain ⟨U, hu, b⟩ := evolution_bound (fun t Z ↦ B t * (1 + Z))
    (fun _ c ↦ hB.continuous.mul (continuous_const.add c)) (by
      intro t x y n h
      rw [← mul_sub, add_sub_add_left_eq_sub, add_comm n]
      exact (hB.order t).mul h) hv.1 (cC.mul (continuous_const.add hv.1)) hv.2
  refine ⟨U, hu, fun m t d hd h ↦ b m t a d ha hd fun s hs Z ↦ ?_⟩
  have hb : normUpTo m (B s) ≤ a + d := by
    have le := normUpTo_add_le m (B s - C s) (C s)
    rw [sub_add_cancel] at le
    exact le.trans ((add_le_add (h s hs) ((normUpTo_le ..).trans (hc s))).trans_eq (add_comm ..))
  simp only [Pi.mul_apply, Pi.add_apply]
  rw [show B s * (1 + Z) - C s * (1 + V s) =
    B s * (Z - V s) + (B s - C s) * (1 + V s) by noncomm_ring]
  exact (normUpTo_add_le ..).trans (add_le_add
    ((normUpTo_mul_le ..).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))
    ((norm_mul_one_add (bv s) m _).trans (mul_le_mul_of_nonneg_right (h s hs) (exp_pos _).le)))

/-- A quadratic upper bound for the exponential on [0, 3/10]. -/
theorem exp_sub_one_le {v : ℝ} (hv : 0 ≤ v) (le : v ≤ 3 / 10) :
    exp v - 1 ≤ v + 3 / 5 * v ^ 2 := by
  have h := exp_bound' hv (le.trans (by norm_num)) (by decide : 0 < 3)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have cube := mul_le_mul_of_nonneg_right le (sq_nonneg v)
  linarith only [h, cube, sq_nonneg v]

end ContinuousEvolutions.JetSeries
end
