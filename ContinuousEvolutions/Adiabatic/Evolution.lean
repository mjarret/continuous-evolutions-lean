/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Adiabatic.Nenciu

/-!
# Transport of a projection by an evolution

In the frame of the evolution, the derivative of the projection has the norm
of its defect. Integrating from t₀ to t₁ gives the error of transport.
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

/-- Integrating the derivative of U† Q U from t₀ to t₁ bounds the transport error. -/
theorem transportError_of_defect {T : ℕ} (ht : 1 ≤ T) {G U : ℝ → A}
    (cg : ContinuousOn G I₀) (herm : IsTimeDependentHamiltonian G) (u : IsScaledPath G T U)
    {Q : ℝ → A} (sm : ContDiffOn ℝ ∞ Q I₀) {M : ℝ} (bound : HasDefectAtMost G Q T M)
    {t₀ t₁ : ℝ} (h₀ : t₀ ∈ Icc (0 : ℝ) T) (h₁ : t₁ ∈ Icc (0 : ℝ) T) (le : t₀ ≤ t₁) :
    transportError (evolutionBetween U t₁ t₀) (Q (t₀ / T)) (Q (t₁ / T)) ≤ (t₁ - t₀) * M := by
  have tp : (0 : ℝ) < T := Nat.cast_pos.mpr ht
  let L := Icc (0 : ℝ) T
  have maps : MapsTo (fun t : ℝ ↦ t / T) L I₀ :=
    fun _ h ↦ ⟨div_nonneg h.1 tp.le, (div_le_one tp).mpr h.2⟩
  have du := (IsUnitaryPath.isEvolution u).2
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
  have un₀ := u.2.2.1 _ h₀
  have un₁ := u.2.2.1 _ h₁
  calc
    _ = ‖X t₀ - X t₁‖ := by
      rw [transportError, ← norm_sandwich (Unitary.star_mem un₁) un₀, mul_sub, sub_mul]
      congr 2
      · rw [← mul_assoc, ← mul_assoc, Unitary.star_mul_self_of_mem un₁, one_mul]
      simp only [X, mul_assoc, Unitary.star_mul_self_of_mem un₀, mul_one]
    _ = ‖∫ t in t₀..t₁, V t‖ := by
      rw [norm_sub_rev, UnitaryProducts.Paper.UnitStepsProse.path_sub_eq_integral deriv cv h₀ h₁]
    _ ≤ M * |t₁ - t₀| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t h
      have mem := uIcc_subset_Icc h₀ h₁ (uIoc_subset_uIcc h)
      have unit := u.2.2.1 t mem
      unfold V
      rw [norm_smul, norm_neg, Complex.norm_I, one_mul,
        norm_sandwich (Unitary.star_mem unit) unit]
      exact bound _ (maps mem)
    _ = _ := by rw [abs_of_nonneg (sub_nonneg.mpr le), mul_comm]

end ContinuousEvolutions.Superadiabatic
