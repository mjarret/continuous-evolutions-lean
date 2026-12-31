/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Matching.Regularity

/-!
# Taylor remainders in the rotating frame
-/

noncomputable section
namespace ContinuousEvolutions
open Set MeasureTheory
open scoped ContDiff

local notation "I₀" => Icc (0 : ℝ) 1
local notation "𝕁" => Icc (-1 / 2 : ℝ) (1 / 2)

/-- Undo the two half steps in a rotating-frame difference. -/
public theorem norm_sub_frame {A : Type*} [CStarAlgebra A] {u : A} (hu : u ∈ unitary A)
    (X Y : A) : ‖X - star u * Y * star u‖ = ‖Y - u * X * u‖ := by
  rw [← norm_sandwich hu hu, mul_sub, sub_mul, ← mul_assoc, ← mul_assoc,
    Unitary.mul_star_self_of_mem hu, one_mul, mul_assoc _ (star _),
    Unitary.star_mul_self_of_mem hu, mul_one, norm_sub_rev]

variable {A : Type*} [CStarAlgebra A]

/-- Taylor's formula uses only the derivative bound between the center and the
evaluation point. Derivatives at the ends of the unit interval are one-sided. -/
public theorem norm_sub_taylorWithinEval_le {H : ℝ → A} {n : ℕ}
    (sm : ContDiffOn ℝ (n + 1 : ℕ) H I₀)
    {e x : ℝ} (he : e ∈ I₀) (hx : x ∈ I₀)
    {M : ℝ} (jet : IsBoundedOn (derivOrder (n + 1) H) (uIcc x e) M) :
    ‖H x - taylorWithinEval H n I₀ e x‖ ≤ |x - e| ^ (n + 1) / (n + 1).factorial * M := by
  have ud := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
  have hd t (ht : t ∈ I₀) := hasDerivWithinAt_taylorWithinEval_at_Icc (n := n) x zero_lt_one ht
    (sm.of_le (mod_cast Nat.le_succ n))
    (sm.differentiableOn_iteratedDerivWithin (mod_cast n.lt_succ_self) ud)
  have h := UnitaryProducts.Paper.UnitStepsProse.path_sub_eq_integral hd
    ((by fun_prop : ContinuousOn (fun t ↦ (n.factorial : ℝ)⁻¹ * (x - t) ^ n) I₀).smul
      (sm.continuousOn_iteratedDerivWithin (m := n + 1) le_rfl ud)) hx he
  rw [taylorWithinEval_self] at h
  rw [norm_sub_rev, h, intervalIntegral.norm_integral_eq_norm_integral_uIoc]
  let B (t : ℝ) := |t - x| ^ n / n.factorial * M
  refine (norm_integral_le_of_norm_le (g := B) (μ := volume.restrict (uIoc x e))
    (show Continuous B by unfold B; fun_prop).integrableOn_Ioc
    ((ae_restrict_mem measurableSet_uIoc).mono fun t ht ↦ ?_)).trans_eq ?_
  · rw [norm_smul, Real.norm_eq_abs, ← div_eq_inv_mul, abs_div, Nat.abs_cast, abs_pow,
      abs_sub_comm x t]
    exact mul_le_mul_of_nonneg_left (jet t (uIoc_subset_uIcc ht))
      (by positivity)
  · unfold B
    rw [integral_mul_const, integral_div, integral_pow_abs_sub_uIoc, abs_sub_comm,
      Nat.factorial_succ]
    push_cast
    field_simp
end ContinuousEvolutions
end
