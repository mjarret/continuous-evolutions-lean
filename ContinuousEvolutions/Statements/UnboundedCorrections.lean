/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module

public import ContinuousEvolutions.Corrections.ScalarSeries
import all ContinuousEvolutions.Corrections.ScalarSeries

/-!
# A Hamiltonian with unbounded corrections
-/

public section
namespace ContinuousEvolutions
open Set Complex
open scoped ContDiff
local notation "I₀" => Set.Icc (0 : ℝ) 1
local notation "Op" => ℂ →L[ℂ] ℂ

/-- **Remark 4.6**. For the analytic scalar Hamiltonian with a pole at 3/2,
the inverse series of sinh(x/2)/(x/2) has radius 2π and gives the corrections.
For every real T ≥ 1 and every s in [0,1], T⁻ⁿ‖Yₙ(s)‖ is unbounded in n. -/
theorem unbounded_scalar_corrections :
    let H : ℝ → (ℂ →L[ℂ] ℂ) := fun s ↦ (1 / (3 / 2 - s)) • 1
    let sinhc : ℕ → ℝ := fun j ↦
      if Even j then 1 / (2 ^ j * (j + 1).factorial : ℝ) else 0
    AnalyticOnNhd ℝ H (Icc 0 1) ∧
    ∃ c : ℕ → ℝ, PowerSeries.mk c * PowerSeries.mk sinhc = 1 ∧
      (FormalMultilinearSeries.ofScalars ℝ c).radius = ENNReal.ofReal (2 * Real.pi) ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        (∀ n : ℕ, corrections H n s = c n • iteratedDeriv n H s ∧
          corrections H n s = (c n * n.factorial / (3 / 2 - s) ^ (n + 1)) • 1) ∧
        ∀ T : ℝ, 1 ≤ T →
          ¬ BddAbove (range fun n : ℕ ↦ (T ^ n)⁻¹ * ‖corrections H n s‖) := by
  have lt (s : ℝ) (hs : s ∈ I₀) : s < 3 / 2 := lt_of_le_of_lt hs.2 (by norm_num)
  have analytic : AnalyticOnNhd ℝ scalarPole I₀ := by
    intro s hs
    have d : AnalyticAt ℝ (fun x : ℝ ↦ 3 / 2 - x) s :=
      analyticAt_const.sub analyticAt_id
    exact (analyticAt_const.div d (sub_ne_zero.mpr (lt s hs).ne')).smul analyticAt_const
  have herm : IsTimeDependentHamiltonian scalarPole := by
    intro t _
    have real_scalar {A : Type} [CStarAlgebra A] (r : ℝ) : IsHamiltonian (r • (1 : A)) := by
      rw [← Complex.coe_smul]
      exact (show IsSelfAdjoint (r : ℂ) from Complex.conj_ofReal r).smul (IsSelfAdjoint.one _)
    exact real_scalar (A := Op) _
  have spec : IsNonAliasedFamily scalarPole := by
    apply (isNonAliasedFamily_iff herm).mpr
    intro s _
    rw [sincAd_scalar]
    exact isUnit_one
  have cancel (s : ℝ) (hs : s ∈ I₀) (m : ℕ) (hm : 1 ≤ m) :
      dysonEndpoint (corrections scalarPole) m s = 0 := by
    obtain ⟨_, _, coeff⟩ := corrections_cancel_dyson (E := ℂ) m hm
    have smooth : ContDiffOn ℝ (m + 1 : ℕ) scalarPole I₀ :=
      fun t ht ↦ (analytic t ht).contDiffAt.contDiffWithinAt
    exact (coeff (Nat.lt_succ_self m) scalarPole herm smooth spec s hs).1
  have average (s : ℝ) (hs : s ∈ I₀) := taylor_average_eq_zero (cancel s hs)
  let f := PowerSeries.mk moment
  let c (n : ℕ) := PowerSeries.coeff n (f⁻¹)
  have hc : PowerSeries.mk c * f = 1 := by
    have h : PowerSeries.mk c = f⁻¹ := PowerSeries.ext fun n ↦ PowerSeries.coeff_mk _ _
    rw [h, PowerSeries.inv_mul_cancel]
    simp [f, moment_zero]
  have formula := corrections_eq_smul_derivOrder hc average
  have radius := radius_inverse_moments hc
  refine ⟨analytic, c, hc, radius, ?_⟩
  intro s hs
  have derivative (n : ℕ) : corrections scalarPole n s = c n • iteratedDeriv n scalarPole s := by
    rw [← iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one
      (analytic s hs).contDiffAt hs]
    exact formula n hs
  have closed (n : ℕ) : corrections scalarPole n s =
      (c n * n.factorial / (3 / 2 - s) ^ (n + 1)) • (1 : Op) := by
    rw [derivative, iteratedDeriv_scalarPole n (lt s hs), smul_smul, mul_div_assoc]
  refine ⟨fun n ↦ ⟨derivative n, closed n⟩, fun T hT ↦ ?_⟩
  change ¬ BddAbove (range fun n : ℕ ↦ (T ^ n)⁻¹ * ‖corrections scalarPole n s‖)
  simp only [closed]
  exact not_bddAbove_factorial radius _ _ (sub_pos.mpr (lt s hs)) hT

end ContinuousEvolutions
