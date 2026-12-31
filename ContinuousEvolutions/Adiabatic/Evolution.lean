/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Adiabatic.Nenciu

/-!
# Transport over the interior time interval

In the frame of the evolution, the derivative of the projection has the norm
of its defect. Integrating from 1/2 to T − 1/2 costs one power of T.
-/

public section
namespace ContinuousEvolutions.Superadiabatic
open Set
open Complex (I)
open scoped ContDiff
local notation "I₀" => Icc (0 : ℝ) 1
variable {A : Type*} [CStarAlgebra A]

/-- On [0,1] the family Q solves i Q′/T = [G, Q] up to an error of norm at most M. -/
abbrev HasDefectAtMost (G Q : ℝ → A) (T : ℕ) (M : ℝ) : Prop :=
  ∀ s ∈ I₀, ‖I • ((1 / (T : ℝ)) • derivWithin Q I₀ s) - adjointMap (G s) (Q s)‖ ≤ M

/-- Integrating the derivative of U† Q U over time T − 1 bounds the transport error. -/
theorem transportError_of_defect {T k : ℕ} (ht : 1 ≤ T) {G U : ℝ → A}
    (cg : ContinuousOn G I₀) (herm : IsTimeDependentHamiltonian G) (u : IsScaledPath G T U)
    {Q : ℝ → A} (sm : ContDiffOn ℝ ∞ Q I₀) {C : ℝ} (hc : 0 < C)
    (bound : HasDefectAtMost G Q T (C * (1 / (T : ℝ)) ^ (k + 1))) :
    transportError (evolutionBetween U (T - 1 / 2) (1 / 2))
      (Q (1 / (2 * T))) (Q (1 - 1 / (2 * T))) ≤ C / (T : ℝ) ^ k := by
  have ho : (1 : ℝ) ≤ T := by exact_mod_cast ht
  have tp : (0 : ℝ) < T := zero_lt_one.trans_le ho
  let L := Icc (0 : ℝ) T
  have maps : MapsTo (fun t : ℝ ↦ t / T) L I₀ :=
    fun _ h ↦ ⟨div_nonneg h.1 tp.le, (div_le_one tp).mpr h.2⟩
  have ev := IsUnitaryPath.isEvolution u
  have du := ev.2
  let D (s : ℝ) := I • ((1 / (T : ℝ)) • derivWithin Q I₀ s) - adjointMap (G s) (Q s)
  let X (t : ℝ) := star (U t) * Q (t / T) * U t
  let V (t : ℝ) := -I • (star (U t) * D (t / T) * U t)
  have deriv (t) (h : t ∈ L) : HasDerivWithinAt X (V t) L t := by
    have ds : HasDerivWithinAt (fun x : ℝ ↦ x / T) (1 / (T : ℝ)) L t :=
      (hasDerivWithinAt_id t L).div_const (T : ℝ)
    have dq := ((sm.differentiableOn (by simp) _ (maps h)).hasDerivWithinAt.scomp t ds maps)
    have dx := ((du t h).star.fun_mul dq).fun_mul (du t h)
    convert dx using 1
    dsimp [V, D]
    simp only [adjointMap_apply, star_smul, star_neg, star_mul, (herm _ (maps h)).star_eq,
      Complex.star_def, Complex.conj_I, neg_neg, mul_neg, neg_mul, add_mul, mul_sub, sub_mul,
      smul_mul_assoc, mul_smul_comm, mul_assoc, neg_smul, smul_sub, smul_smul,
      Complex.I_mul_I, one_smul]
    abel
  have cd : ContinuousOn D I₀ := by
    have cq := sm.continuousOn
    have dc := ((contDiffOn_infty_iff_derivWithin
      (uniqueDiffOn_Icc zero_lt_one)).mp sm).2.continuousOn
    simp only [D, adjointMap_apply]
    fun_prop
  have cv : ContinuousOn V L :=
    (((u.1.star).mul (cd.comp (continuousOn_id.div_const _) maps)).mul u.1).const_smul _
  have l : (1 / 2 : ℝ) ∈ L := ⟨by norm_num, by linarith⟩
  have r : (T : ℝ) - 1 / 2 ∈ L := ⟨by linarith, by linarith⟩
  have ul := u.2.2.1 _ l
  have ur := u.2.2.1 _ r
  calc
    _ = ‖X (1 / 2) - X (T - 1 / 2)‖ := by
      rw [transportError, ← norm_sandwich (Unitary.star_mem ur) ul]
      have left : IsUnit (U (1 / 2)) := (Unitary.toUnits ⟨_, ul⟩).isUnit
      rw [ev.between_eq_mul_inverse (fun _ h ↦ herm _ (maps h)) l]
      dsimp [X]
      rw [show (1 / 2 : ℝ) / T = 1 / (2 * T) by ring,
        show ((T : ℝ) - 1 / 2) / T = 1 - 1 / (2 * T) by field_simp,
        mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, Unitary.star_mul_self_of_mem ur, one_mul]
      simp only [mul_assoc, Ring.inverse_mul_cancel _ left, mul_one]
      rw [show Ring.inverse (U (1 / 2)) = star (U (1 / 2)) from
        Ring.inverse_unit (Unitary.toUnits ⟨_, ul⟩)]
    _ = ‖∫ t in (1 / 2 : ℝ)..(T - 1 / 2), V t‖ := by
      rw [norm_sub_rev, UnitaryProducts.Paper.UnitStepsProse.path_sub_eq_integral deriv cv l r]
    _ ≤ C * (1 / (T : ℝ)) ^ (k + 1) * (T - 1) := by
      rw [show (T : ℝ) - 1 = |(T : ℝ) - 1 / 2 - 1 / 2| by rw [abs_of_nonneg (by linarith)]; ring]
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t h
      have mem := uIcc_subset_Icc l r (uIoc_subset_uIcc h)
      have unit := u.2.2.1 t mem
      unfold V
      rw [norm_smul, norm_neg, Complex.norm_I, one_mul,
        norm_sandwich (Unitary.star_mem unit) unit]
      exact bound _ (maps mem)
    _ ≤ C * (1 / (T : ℝ)) ^ (k + 1) * T :=
      mul_le_mul_of_nonneg_left (sub_le_self _ one_pos.le) (by positivity)
    _ = C / (T : ℝ) ^ k := by rw [pow_succ, one_div_pow]; field_simp

end ContinuousEvolutions.Superadiabatic
