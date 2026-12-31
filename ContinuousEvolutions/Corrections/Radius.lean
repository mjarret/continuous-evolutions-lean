/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Matching.Spectrum
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Radius of the inverse series of the centered average

The zeros of sinh(z/2)/(z/2) are the nonzero integer multiples of 2πi.
Cauchy's formula on smaller disks gives the lower bound on the radius.
At the first zero the product of the two series cannot sum to one.
-/

noncomputable section
namespace ContinuousEvolutions
open Complex Set Filter FormalMultilinearSeries
open scoped Topology NNReal

/-- The series of the moments sums to sinh(z/2)/(z/2), with value one at zero. -/
private def sinhc (z : ℂ) := expIntegral (-I * z)

/-- The power series whose coefficients are the moments converges to sinh(z/2)/(z/2)
at every complex z. -/
private theorem hasSum_moments (z : ℂ) :
    HasSum (fun n ↦ z ^ n * (moment n : ℂ)) (sinhc z) := by
  have h := hasSum_expIntegral (-I * z)
  refine h.congr_fun fun n ↦ ?_
  rw [avgCoeff_eq, smul_eq_mul, mul_assoc, ← mul_pow, ← mul_assoc, mul_neg, I_mul_I,
    neg_neg, one_mul, mul_comm]

/-- The function sinh(z/2)/(z/2) has value one at zero. -/
private theorem sinhc_zero : sinhc 0 = 1 := by
  norm_num [sinhc, expIntegral]

/-- Away from zero the function is (exp(z/2) − exp(−z/2))/z. -/
private theorem sinhc_eq {z : ℂ} (hz : z ≠ 0) :
    sinhc z = (cexp (z * ↑(1 / 2 : ℝ)) - cexp (z * ↑(-1 / 2 : ℝ))) / z := by
  rw [← integral_exp_mul_complex hz]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [Complex.exp_eq_exp_ℂ, smul_eq_mul, mul_assoc, ← mul_assoc I, mul_neg, I_mul_I,
    neg_neg, one_mul, mul_comm]

/-- The zeros of sinh(z/2)/(z/2) are exactly the nonzero integer multiples of 2πi. -/
private theorem sinhc_eq_zero_iff {z : ℂ} :
    sinhc z = 0 ↔ ∃ k : ℤ, k ≠ 0 ∧ z = k * (2 * Real.pi * I) := by
  by_cases zero : z = 0
  · simp [zero, sinhc_zero, Real.pi_ne_zero, I_ne_zero]
  rw [sinhc_eq zero, div_eq_zero_iff, or_iff_left zero, sub_eq_zero,
    Complex.exp_eq_exp_iff_exists_int]
  push_cast
  constructor
  · rintro ⟨k, hk⟩
    have eq : z = k * (2 * Real.pi * I) := by linear_combination hk
    refine ⟨k, ?_, eq⟩
    rintro rfl
    simp [zero] at eq
  · rintro ⟨k, _, eq⟩
    exact ⟨k, by linear_combination eq⟩

/-- The function sinh(z/2)/(z/2) has no zero in the open disk of radius 2π about zero. -/
private theorem sinhc_ne_zero {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) : sinhc z ≠ 0 := by
  intro h
  obtain ⟨k, ne, eq⟩ := sinhc_eq_zero_iff.mp h
  have one : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs ne
  rw [eq, norm_mul, norm_mul, norm_I, mul_one, norm_mul, norm_ofNat, norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_intCast] at hz
  exact (le_mul_of_one_le_left (by positivity) one).not_gt hz

/-- The function sinh(z/2)/(z/2) is complex differentiable at every point, including zero. -/
private theorem sinhc_differentiable (z : ℂ) : DifferentiableAt ℂ sinhc z := by
  by_cases zero : z = 0
  · subst z
    have expansion : HasFPowerSeriesAt sinhc (ofScalars ℂ fun n ↦ (moment n : ℂ)) 0 := by
      rw [hasFPowerSeriesAt_iff]
      filter_upwards with w
      simpa only [coeff_ofScalars, smul_eq_mul, zero_add] using hasSum_moments w
    exact expansion.differentiableAt
  exact DifferentiableAt.congr_of_eventuallyEq
    (f := fun z : ℂ ↦ (cexp (z * ↑(1 / 2 : ℝ)) - cexp (z * ↑(-1 / 2 : ℝ))) / z)
    (by fun_prop (disch := assumption))
    (eventually_ne_nhds zero |>.mono fun _ h ↦ sinhc_eq h)

/-- The series of the centered Taylor moments with complex coefficients. -/
private def moments := PowerSeries.map Complex.ofRealHom (PowerSeries.mk moment)

/-- The Cauchy product of two convergent complex series converges to the product of their sums. -/
private lemma hasSum_product {f g : ℕ → ℂ} {x y : ℂ} (hf : HasSum f x) (hg : HasSum g y) :
    HasSum (fun n ↦ ∑ p ∈ Finset.antidiagonal n, f p.1 * g p.2) (x * y) := by
  have h := hasSum_sum_range_mul_of_summable_norm (f := f) (g := g)
    (summable_norm_iff.mpr hf.summable)
    (summable_norm_iff.mpr hg.summable)
  simpa only [hf.tsum_eq, hg.tsum_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] using h

/-- Multiplying by the series of the moments gives the centered average. -/
private theorem hasSum_mul_moments {z x : ℂ} {p : PowerSeries ℂ}
    (hp : HasSum (fun n ↦ z ^ n * PowerSeries.coeff n p) x) :
    HasSum (fun n ↦ z ^ n * PowerSeries.coeff n (p * moments)) (x * sinhc z) := by
  refine (hasSum_product hp (hasSum_moments z)).congr_fun fun n ↦ ?_
  rw [PowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [moments, PowerSeries.coeff_map, PowerSeries.coeff_mk, Complex.ofRealHom_eq_coe,
    ← Finset.mem_antidiagonal.mp hu, pow_add]
  exact mul_mul_mul_comm ..

/-- The constant power series one sums to one at every complex z. -/
private theorem hasSum_one (z : ℂ) :
    HasSum (fun n ↦ z ^ n * PowerSeries.coeff n (1 : PowerSeries ℂ)) 1 := by
  refine (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun j ↦ ?_
  by_cases hj : j = 0 <;> simp [PowerSeries.coeff_one, hj]

/-- The power series with coefficients cₙ is the inverse of the series of the moments, which is
the series of sinh(z/2)/(z/2). -/
public abbrev InvertsMoments (c : ℕ → ℝ) : Prop :=
  PowerSeries.mk c * PowerSeries.mk moment = 1

/-- If the series with coefficients cₙ inverts the series of the moments, then cₙ is the nth
Taylor coefficient at zero of the reciprocal of sinh(z/2)/(z/2). -/
private theorem inverse_coefficients {c : ℕ → ℝ}
    (hc : InvertsMoments c)
    {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesAt (fun z ↦ (sinhc z)⁻¹) p 0) (n : ℕ) : p.coeff n = (c n : ℂ) := by
  let Q := PowerSeries.mk p.coeff * moments
  have product : HasFPowerSeriesAt (fun _ : ℂ ↦ (1 : ℂ))
      (ofScalars ℂ fun j ↦ PowerSeries.coeff j Q) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [hasFPowerSeriesAt_iff.mp hp,
      Metric.ball_mem_nhds (0 : ℂ) (show 0 < 2 * Real.pi by positivity)] with z hz hz'
    rw [Metric.mem_ball, dist_zero_right] at hz'
    simp only [zero_add, smul_eq_mul] at hz
    simp only [coeff_ofScalars, smul_eq_mul, Q]
    rw [← inv_mul_cancel₀ (sinhc_ne_zero hz')]
    apply hasSum_mul_moments
    simpa only [PowerSeries.coeff_mk] using hz
  have one : HasFPowerSeriesAt (fun _ : ℂ ↦ (1 : ℂ))
      (ofScalars ℂ fun j ↦ PowerSeries.coeff j (1 : PowerSeries ℂ)) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards with z
    simpa only [coeff_ofScalars, smul_eq_mul] using hasSum_one z
  have eq : Q = 1 := by
    refine PowerSeries.ext fun j ↦ ?_
    simpa only [coeff_ofScalars] using congrArg (fun q ↦ q.coeff j)
      (product.eq_formalMultilinearSeries one)
  have inv : moments * PowerSeries.map Complex.ofRealHom (PowerSeries.mk c) = 1 := by
    rw [moments, mul_comm, ← map_mul, hc, map_one]
  simpa only [PowerSeries.coeff_mk, PowerSeries.coeff_map, Complex.ofRealHom_eq_coe] using
    congrArg (PowerSeries.coeff n) (left_inv_eq_right_inv eq inv)

/-- The inverse of sinh(z/2)/(z/2) is analytic up to the first zeros at ±2πi. -/
public theorem le_radius_inverse_moments {c : ℕ → ℝ}
    (hc : InvertsMoments c) :
    ENNReal.ofReal (2 * Real.pi) ≤ (ofScalars ℝ c).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  rcases eq_or_ne r 0 with rfl | ne
  · simp
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hr
  have diff : DifferentiableOn ℂ (fun z ↦ (sinhc z)⁻¹) (Metric.closedBall 0 (r : ℝ)) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact ((sinhc_differentiable z).inv (sinhc_ne_zero (hz.trans_lt hr))).differentiableWithinAt
  have series := diff.hasFPowerSeriesOnBall (pos_of_ne_zero ne)
  have coeff := inverse_coefficients hc series.hasFPowerSeriesAt
  refine series.r_le.trans (radius_le_of_le fun n ↦ ?_)
  rw [ofScalars_norm, norm_apply_eq_norm_coef, coeff, norm_real]

/-- At 2πi the average vanishes, so the inverse series has radius exactly 2π. -/
public theorem radius_inverse_moments {c : ℕ → ℝ}
    (hc : InvertsMoments c) :
    (ofScalars ℝ c).radius = ENNReal.ofReal (2 * Real.pi) := by
  refine le_antisymm (le_of_not_gt fun h ↦ ?_) (le_radius_inverse_moments hc)
  let z : ℂ := 2 * Real.pi * I
  have zero : sinhc z = 0 := sinhc_eq_zero_iff.mpr ⟨1, one_ne_zero, by simp [z]⟩
  have normZ : ‖z‖ = 2 * Real.pi := by
    simp [z, Real.norm_eq_abs, Real.pi_pos.le]
  rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)] at h
  let p := PowerSeries.map Complex.ofRealHom (PowerSeries.mk c)
  have sum : Summable (fun n ↦ z ^ n * PowerSeries.coeff n p) := by
    apply Summable.of_norm
    simpa only [norm_mul, norm_pow, normZ, p, PowerSeries.coeff_map, PowerSeries.coeff_mk,
      Complex.ofRealHom_eq_coe, norm_real, ofScalars_norm, mul_comm] using
      (ofScalars ℝ c).summable_norm_mul_pow h
  have product := hasSum_mul_moments sum.hasSum
  unfold p moments at product
  rw [zero, mul_zero, ← map_mul, hc, map_one] at product
  exact zero_ne_one (product.unique (hasSum_one z))

end ContinuousEvolutions
end
