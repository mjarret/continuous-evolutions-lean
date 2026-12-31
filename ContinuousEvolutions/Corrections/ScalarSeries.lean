/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Corrections.Radius
public import ContinuousEvolutions.Matching
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# The scalar corrections

For a scalar Hamiltonian the Dyson series equals the exponential of the integrated
generator. Its formal logarithm gives the centered Taylor average. Inverting this
average recovers each correction from the corresponding derivative.
-/

@[expose] public noncomputable section
namespace ContinuousEvolutions
open Complex Set
local notation "Op" => ℂ →L[ℂ] ℂ
local notation "I₀" => Icc (0 : ℝ) 1

/-- Operators on ℂ multiply as the scalars that are their values at one. -/
private lemma scalar_mul (a b : Op) : (a * b) 1 = a 1 * b 1 := by
  simpa [mul_comm] using a.map_smul (b 1) (1 : ℂ)

/-- The adjoint map of an operator on ℂ is zero, so the exponential of any multiple of it is
the identity. -/
private theorem exp_adjointMap_scalar (a : Op) (z : ℂ) :
    NormedSpace.exp (z • adjointMap a) = 1 := by
  have ad : adjointMap a = 0 := by
    refine ContinuousLinearMap.ext fun b ↦ sub_eq_zero.mpr (ContinuousLinearMap.ext_ring ?_)
    change (a * b) 1 = (b * a) 1
    rw [scalar_mul, scalar_mul, mul_comm]
  rw [ad, smul_zero, NormedSpace.exp_zero]

/-- For an operator on ℂ the operator sinc(ad/2) is the identity. -/
private theorem sincAd_scalar (a : Op) : sincAd a = 1 := by
  norm_num [← integral_exp_adjointMap, exp_adjointMap_scalar]

/-- The series D satisfies D′ = Q′D. For D with an inverse, Q′ is its logarithmic derivative. -/
abbrev HasLogDerivative (D Q : PowerSeries ℂ) : Prop :=
  PowerSeries.derivative ℂ D = PowerSeries.derivative ℂ Q * D

open PowerSeries in
/-- A scalar series with constant term one and logarithmic derivative Q' is exp Q. -/
private theorem eq_exp_of_log_derivative {D Q : PowerSeries ℂ}
    (d : constantCoeff D = 1) (q : constantCoeff Q = 0)
    (h : HasLogDerivative D Q) : D = (PowerSeries.exp ℂ).subst Q := by
  let F := (PowerSeries.exp ℂ).subst Q
  have sub := HasSubst.of_constantCoeff_zero' q
  have init : constantCoeff F = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst' sub, finsum_eq_single _ 0]
    · simp
    intro n hn
    simp [q, zero_pow hn]
  have inv := PowerSeries.inv_mul_cancel F (by simp [init])
  have df : derivative ℂ F = F * derivative ℂ Q := by
    rw [derivative_subst ℂ sub, derivative_exp]
  have ratio : D * F⁻¹ = 1 := by
    apply derivative.ext
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_inv', h, df,
        Derivation.map_one_eq_zero]
      linear_combination -D * F⁻¹ * derivative ℂ Q * inv
    · simp [constantCoeff_inv, init, d]
  exact left_inv_eq_right_inv ratio inv

/-- In a Cauchy product of three complex sequences the first two factors may be exchanged. -/
private theorem conv_left_comm (a b d : ℕ → ℂ) (n : ℕ) :
    conv a (conv b d) n = conv b (conv a d) n := by
  simpa only [conv, PowerSeries.coeff_mul, PowerSeries.coeff_mk] using
    congrArg (PowerSeries.coeff n) (mul_left_comm (PowerSeries.mk a)
      (PowerSeries.mk b) (PowerSeries.mk d))

/-- The coefficients D of a scalar solution of D′ = BD whose starting value has order zero only,
and the integrals P of the coefficients m Bₘ. The starting value of D need not be 1. -/
structure IsScalarDysonSystem (B D P : ℝ → ℕ → ℂ) : Prop where
  /-- The generator has no term of order zero. -/
  generator_zero : ∀ t, B t 0 = 0
  /-- D solves the differential equation D′ = BD, order by order. -/
  hasDerivAt_dyson : ∀ t m, HasDerivAt (fun u ↦ D u m) (conv (B t) (D t) m) t
  /-- The derivative of Pₘ is m Bₘ. -/
  hasDerivAt_integral : ∀ t m, HasDerivAt (fun u ↦ P u m) ((m : ℂ) • B t m) t
  /-- The coefficients of D of positive order start at zero. -/
  dyson_start : ∀ q : ℕ, (q : ℂ) • D (-1 / 2) q = 0
  /-- P starts at zero. -/
  integral_start : ∀ q, P (-1 / 2) q = 0

/-- The coefficient of degree q in the logarithmic derivative identity
x ∂D/∂x = P D, where P is the integral of x ∂B/∂x. -/
private theorem dyson_weight {B D P : ℝ → ℕ → ℂ} (h : IsScalarDysonSystem B D P)
    (q : ℕ) (x : ℝ) : (q : ℂ) • D x q = conv (P x) (D x) q := by
  obtain ⟨hb, dD, dP, start, init⟩ := h
  induction q using Nat.strong_induction_on generalizing x with
  | h q ih =>
    let F (u : ℝ) := (q : ℂ) • D u q - conv (P u) (D u) q
    have diff (t : ℝ) : HasDerivAt F 0 t := by
      have prod : HasDerivAt (fun u ↦ conv (P u) (D u) q)
          (∑ a ∈ Finset.antidiagonal q, (((a.1 : ℂ) • B t a.1) * D t a.2 +
            P t a.1 * conv (B t) (D t) a.2)) t :=
        HasDerivAt.fun_sum fun a _ ↦ (dP t a.1).mul (dD t a.2)
      apply (((dD t q).const_smul (q : ℂ)).sub prod).congr_deriv
      apply sub_eq_zero.mpr
      rw [Finset.sum_add_distrib]
      change _ = _ + conv (P t) (conv (B t) (D t)) q
      rw [conv_left_comm, conv, conv, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have e := Finset.mem_antidiagonal.mp ha
      by_cases h : a.1 = 0
      · simp [h, hb]
      rw [← ih a.2 (by omega), smul_mul_assoc, mul_smul_comm, ← add_smul, ← Nat.cast_add, e]
    have zero : F (-1 / 2) = 0 := by
      simp only [F, start, conv, init, zero_mul, Finset.sum_const_zero, sub_self]
    exact sub_eq_zero.mp ((is_const_of_deriv_eq_zero (fun t ↦ (diff t).differentiableAt)
      (fun t ↦ (diff t).deriv) x (-1 / 2)).trans zero)

/-- The integral of the scalar rotating generator times −i, with zero constant term. -/
private def integratedGenerator (G : ℕ → ℝ → Op) : PowerSeries ℂ :=
  PowerSeries.mk fun m ↦
    ((-I) • ∫ u in (-1 / 2 : ℝ)..(1 / 2), if m = 0 then (0 : Op) else G m u) 1

open PowerSeries in
/-- In one dimension the evolution is the exponential of −i times the integral
of the Hamiltonian, coefficient by coefficient in 1/T. -/
private theorem dyson_eq_exp_integral {G : ℕ → ℝ → Op} (hc : ∀ m, Continuous (G m)) :
    PowerSeries.mk (fun m ↦ dysonCoeff G m (1 / 2) 1) =
      (PowerSeries.exp ℂ).subst (integratedGenerator G) := by
  let B (t : ℝ) (m : ℕ) := (-I) • (if m = 0 then (0 : Op) else G m t)
  let D (t : ℝ) (m : ℕ) := dysonCoeff G m t 1
  let P (t : ℝ) (m : ℕ) := (m : ℂ) • (∫ u in (-1 / 2 : ℝ)..t, B u m) 1
  let ev := (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).restrictScalars ℝ
  have dD (t : ℝ) (m : ℕ) :
      HasDerivAt (fun u ↦ D u m) (conv (fun j ↦ B t j 1) (D t) m) t := by
    have d := hasDerivAt_of_dyson_recursion hc (dyson_continuous hc) m t
      ⟨fun _ ↦ by rw [dysonCoeff], dysonCoeff_eq_sum_integral hc⟩
    apply (ev.hasFDerivAt.comp_hasDerivAt t d).congr_deriv
    simp only [ev, B, D, conv, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sum_apply, scalar_mul, Finset.smul_sum, smul_mul_assoc]
  have dP (t : ℝ) (m : ℕ) : HasDerivAt (fun u ↦ P u m) ((m : ℂ) • B t m 1) t := by
    have cont : Continuous (fun u ↦ B u m) := by
      unfold B
      split_ifs <;> fun_prop
    exact (ev.hasFDerivAt.comp_hasDerivAt t
      (cont.integral_hasStrictDerivAt (-1 / 2 : ℝ) t).hasDerivAt).const_smul (m : ℂ)
  have weight := dyson_weight (B := fun t m ↦ B t m 1) (D := D) (P := P)
    ⟨by simp [B], dD, dP, fun q ↦ by cases q <;> simp [D, dysonCoeff], fun q ↦ by simp [P]⟩
  have coeff (f : ℕ → ℂ) (n : ℕ) :
      PowerSeries.coeff n (X * derivative ℂ (mk f)) = (n : ℂ) • f n := by
    cases n with
    | zero => simp
    | succ n => rw [coeff_succ_X_mul, coeff_derivative, coeff_mk, smul_eq_mul,
        Nat.cast_succ, mul_comm]
  apply eq_exp_of_log_derivative (by simp [dysonCoeff]) (by simp [integratedGenerator])
  unfold HasLogDerivative
  rw [← X_mul_inj, ← mul_assoc]
  refine PowerSeries.ext fun n ↦ ?_
  simp only [integratedGenerator, coeff, coeff_mul, coeff_mk]
  simpa only [D, P, B, conv, intervalIntegral.integral_smul] using weight n (1 / 2)

/-- Taking logarithms order by order, the endpoint series one gives zero integral
at every positive degree. -/
private theorem integral_eq_zero_of_dyson {G : ℕ → ℝ → Op} (hc : ∀ m, Continuous (G m))
    (he : VanishesFromOne fun m ↦ dysonCoeff G m (1 / 2)) (n : ℕ) (hn : 1 ≤ n) :
    (∫ t in (-1 / 2 : ℝ)..(1 / 2), G n t) = 0 := by
  let Q := integratedGenerator G
  have q : PowerSeries.constantCoeff Q = 0 := by simp [Q, integratedGenerator]
  have endpoint : (PowerSeries.exp ℂ).subst Q = 1 := by
    refine (dyson_eq_exp_integral hc).symm.trans (PowerSeries.ext fun m ↦ ?_)
    cases m with
    | zero => simp [dysonCoeff]
    | succ m =>
      rw [PowerSeries.coeff_mk, show dysonCoeff G (m + 1) (1 / 2) = 0 from he _ (Nat.succ_pos m)]
      simp [PowerSeries.coeff_one]
  have zero : Q = 0 := by
    apply PowerSeries.derivative.ext
    · have h := congrArg (PowerSeries.derivative ℂ) endpoint
      rw [PowerSeries.derivative_subst ℂ (PowerSeries.HasSubst.of_constantCoeff_zero' q),
        PowerSeries.derivative_exp, endpoint, one_mul, Derivation.map_one_eq_zero] at h
      rw [h, map_zero]
    · rw [q, map_zero]
  have h := congrArg (PowerSeries.coeff n) zero
  simp only [Q, integratedGenerator, PowerSeries.coeff_mk, if_neg (Nat.ne_of_gt hn), map_zero,
    ContinuousLinearMap.smul_apply] at h
  exact ContinuousLinearMap.ext_ring ((smul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr I_ne_zero))

/-- For a scalar Hamiltonian whose Dyson coefficients of positive order all vanish at the right
endpoint, the Taylor coefficient of each order n ≥ 1 has integral zero over the centered unit. -/
private theorem taylor_average_eq_zero {H : ℝ → Op} {s : ℝ}
    (cancel : VanishesFromOne fun m ↦ dysonEndpoint (corrections H) m s) (n : ℕ) (hn : 1 ≤ n) :
    (∑ l ∈ Finset.range (n + 1), moment (n - l) •
      iteratedDerivWithin (n - l) (corrections H l) I₀ s) = 0 := by
  have mean := integral_eq_zero_of_dyson (fun m ↦ entry_continuous (corrections H) m s) cancel n hn
  simp only [generatorCoeff, exp_adjointMap_scalar,
    ContinuousLinearMap.one_apply, taylorCoeff_eq_sum] at mean
  rw [intervalIntegral.integral_finset_sum (fun i _ ↦
    Continuous.intervalIntegrable (by fun_prop) _ _)] at mean
  simpa only [intervalIntegral.integral_smul_const, moment_integral] using mean

/-- At every order n ≥ 1 in 1/T the integral of H_T over the unit centered at s vanishes. -/
abbrev HasZeroAverages {A : Type*} [CStarAlgebra A] (H : ℝ → A) : Prop :=
  ∀ s ∈ I₀, VanishesFromOne fun n ↦ ∑ l ∈ Finset.range (n + 1),
    moment (n - l) • derivOrder (n - l) (corrections H l) s

/-- If the integral of H_T over each unit equals H at its center at every order
in 1/T, then Yₙ = cₙ H⁽ⁿ⁾, where the series with coefficients cₙ inverts sinh(x/2)/(x/2). -/
private theorem corrections_eq_smul_derivOrder {c : ℕ → ℝ}
    (hc : InvertsMoments c)
    {A : Type*} [CStarAlgebra A] {H : ℝ → A}
    (average : HasZeroAverages H) (n : ℕ) :
    EqOn (corrections H n) (c n • iteratedDerivWithin n H I₀) I₀ := by
  induction n using Nat.caseStrongRecOn with
  | zero =>
    have h0 : c 0 = 1 := by
      simpa [moment_zero] using congrArg PowerSeries.constantCoeff hc
    rw [corrections_zero, h0, iteratedDerivWithin_zero, one_smul]
    exact fun _ _ ↦ rfl
  | ind k ih =>
    intro s hs
    let n := k + 1
    have h := congrArg (PowerSeries.coeff n) hc
    simp only [PowerSeries.coeff_mul, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, if_neg (show n ≠ 0 by omega)] at h
    have target := congrArg (fun a : ℝ ↦ a • iteratedDerivWithin n H I₀ s) h
    have mean := average s hs n (Nat.succ_pos k)
    simp only [derivOrder, Finset.sum_range_succ (n := n),
      Nat.sub_self, moment_zero, iteratedDerivWithin_zero, one_smul, mul_one] at target mean
    rw [add_smul, Finset.sum_smul, zero_smul] at target
    apply add_left_cancel (a := ∑ l ∈ Finset.range n, moment (n - l) •
      iteratedDerivWithin (n - l) (corrections H l) I₀ s)
    refine mean.trans (Eq.trans target.symm (congrArg (· + _) ?_))
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have le : l ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
    rw [iteratedDerivWithin_congr (ih l le) hs, iteratedDerivWithin_const_smul_field,
      smul_smul, mul_comm (moment _)]
    have jet : iteratedDerivWithin l H I₀ = (fun g ↦ derivWithin g I₀)^[l] H :=
      funext fun _ ↦ iteratedDerivWithin_eq_iterate
    rw [jet, iteratedDerivWithin_eq_iterate, iteratedDerivWithin_eq_iterate,
      ← Function.iterate_add_apply,
      Nat.sub_add_cancel (Nat.le_succ_of_le le)]

/-- The scalar Hamiltonian with its pole at 3/2. -/
def scalarPole (s : ℝ) : Op := (1 / (3 / 2 - s)) • (1 : Op)

/-- For s < 3/2 the nth derivative of the scalar Hamiltonian 1/(3/2 − s) is n!/(3/2 − s)ⁿ⁺¹. -/
private theorem iteratedDeriv_scalarPole (n : ℕ) {s : ℝ} (hs : s < 3 / 2) :
    iteratedDeriv n scalarPole s = (n.factorial / (3 / 2 - s) ^ (n + 1)) • (1 : Op) := by
  have smooth : ContDiffAt ℝ n (fun t : ℝ ↦ 1 / (3 / 2 - t)) s := by
    fun_prop (disch := exact sub_ne_zero.mpr hs.ne')
  unfold scalarPole
  rw [iteratedDeriv_smul_const smooth, iteratedDeriv_eq_iterate,
    show (fun t : ℝ ↦ 1 / (3 / 2 - t)) = fun t ↦ (-1 * t + 3 / 2)⁻¹ by
      simp [sub_eq_add_neg, add_comm],
    iter_deriv_inv_linear,
    mul_right_comm, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul,
    show (-1 - n : ℤ) = -↑(n + 1 : ℕ) by omega]
  simp only [zpow_neg, zpow_natCast, ← div_eq_mul_inv]
  simp [sub_eq_add_neg, add_comm]

/-- Bounded rescaled corrections would give an infinite radius by the factorial bound. -/
private theorem not_bddAbove_factorial {c : ℕ → ℝ}
    (radius : (FormalMultilinearSeries.ofScalars ℝ c).radius = ENNReal.ofReal (2 * Real.pi))
    (d T : ℝ) (hd : 0 < d) (hT : 1 ≤ T) :
    ¬ BddAbove (range fun n : ℕ ↦ (T ^ n)⁻¹ *
      ‖(c n * n.factorial / d ^ (n + 1)) • (1 : Op)‖) := by
  rintro ⟨C, bound⟩
  have ht : 0 < T := lt_of_lt_of_le zero_lt_one hT
  apply ENNReal.ofReal_ne_top (r := 2 * Real.pi)
  rw [← radius]
  apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
  intro r
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    ((Real.summable_pow_div_factorial (T * d * r)).mul_left (C * d))
  have h := bound (mem_range_self n)
  simp only [norm_smul, norm_one, mul_one, Real.norm_eq_abs, abs_div, abs_mul,
    Nat.abs_cast, abs_pow, abs_of_pos hd] at h
  rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
  calc
    _ = ((T ^ n)⁻¹ * (|c n| * n.factorial / d ^ (n + 1))) *
        (d * ((T * d * r) ^ n / n.factorial)) := by
      rw [mul_pow, mul_pow, pow_succ]
      field_simp
    _ ≤ _ := by rw [mul_assoc C]; exact mul_le_mul_of_nonneg_right h (by positivity)

end ContinuousEvolutions
end
