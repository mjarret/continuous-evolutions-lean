/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Definitions
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral

/-!
# Resolvent integrals on fixed contours

The logarithm and the spectral projections use the same integral. A fixed contour
makes the dependence on the operator analytic, and the continuous functional calculus
reduces the value of the integral to the scalar Cauchy formula. Nenciu’s recursion
inserts a commutator between two resolvents on the same contour.
-/

@[expose] public noncomputable section
namespace ContinuousEvolutions
open Complex MeasureTheory Set
open scoped Real Topology ContDiff

/-- A contour and its scalar weight, including the derivative of the parametrization. -/
structure WeightedContour where
  /-- The contour parametrized on [0,2π]. -/
  path : ℝ → ℂ
  /-- The scalar factor multiplying the resolvent. -/
  weight : ℝ → ℂ
  /-- The contour is continuous. -/
  path_cont : Continuous path
  /-- The weight is continuous. -/
  weight_cont : Continuous weight

namespace WeightedContour
variable {A : Type*} [CStarAlgebra A] {V : A}
variable (Γ : WeightedContour)
local notation "D" => Icc (0 : ℝ) (2 * π)

/-- Integration is a bounded linear map on the space of continuous integrands. -/
def integrate : C(D, A) →L[ℂ] A := by
  let clip := projIcc 0 (2 * π) Real.two_pi_pos.le
  have hi (f : C(D, A)) : IntervalIntegrable (fun t ↦ f (clip t)) volume 0 (2 * π) :=
    (f.continuous.comp continuous_projIcc).intervalIntegrable _ _
  let L : C(D, A) →ₗ[ℂ] A :=
    { toFun := fun f ↦ ∫ t in (0 : ℝ)..2 * π, f (clip t)
      map_add' := fun f g ↦ intervalIntegral.integral_add (hi f) (hi g)
      map_smul' := fun c f ↦ intervalIntegral.integral_smul c _ }
  refine L.mkContinuous (2 * π) fun f ↦ ?_
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * π)
    (fun t _ ↦ f.norm_coe_le_norm (clip t))
  exact h.trans_eq (by rw [sub_zero, abs_of_pos Real.two_pi_pos, mul_comm])

/-- The denominator z1 − V along the contour. -/
def denom (V : A) : C(D, A) :=
  (⟨fun t ↦ algebraMap ℂ A (Γ.path t), (continuous_algebraMap ℂ A).comp
    (Γ.path_cont.comp continuous_subtype_val)⟩ : C(D, A)) - ContinuousMap.const _ V

/-- The contour, taken as a path on the whole real line, does not meet the spectrum of V. -/
abbrev Avoids (V : A) : Prop := ∀ t, Γ.path t ∉ spectrum ℂ V

/-- When the contour avoids the spectrum of V, the denominator z1 − V is invertible in the algebra
of continuous functions on [0,2π]. -/
private lemma invertible (off : Γ.Avoids V) : IsUnit (Γ.denom V) :=
  (ContinuousMap.isUnit_iff_forall_isUnit _).mpr fun t ↦
    spectrum.mem_resolventSet_iff.mp (spectrum.notMem_iff.mp (off t))

/-- The numerator of the functional calculus integral. -/
def factor : C(D, A) :=
  ⟨fun t ↦ algebraMap ℂ A (Γ.weight t), (continuous_algebraMap ℂ A).comp
    (Γ.weight_cont.comp continuous_subtype_val)⟩

/-- The normalized integral of the weighted resolvent along the contour. -/
def integral (V : A) : A :=
  (2 * π * I : ℂ)⁻¹ • ∫ t in D, Γ.weight t • resolvent V (Γ.path t)

/-- When the denominator z1 − X is invertible along the contour, the normalized integral of the
weight times its inverse in C(D, A) is the normalized integral of the weighted resolvent. -/
private lemma integral_eq {X : A} (hX : IsUnit (Γ.denom X)) :
    (2 * π * I : ℂ)⁻¹ • integrate (Γ.factor * Ring.inverse (Γ.denom X)) = Γ.integral X := by
  unfold integral
  congr 1
  change (∫ t in (0 : ℝ)..2 * π, (Γ.factor * Ring.inverse (Γ.denom X) : C(D, A))
    (projIcc _ _ Real.two_pi_pos.le t)) = _
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, ← integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  refine ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ ?_
  have ev (u : D) : Ring.inverse (Γ.denom X) u = Ring.inverse (Γ.denom X u) := by
    apply left_inv_eq_right_inv _
      (Ring.mul_inverse_cancel _ ((ContinuousMap.isUnit_iff_forall_isUnit _).mp hX u))
    exact congrArg (fun f : C(D, A) ↦ f u) (Ring.inverse_mul_cancel _ hX)
  dsimp only
  rw [projIcc_of_mem _ ht, ContinuousMap.mul_apply, ev]
  exact Algebra.smul_def (Γ.weight t) (resolvent X (Γ.path t)) |>.symm

/-- The denominator z1 − V, as a continuous function along the contour, is analytic in V. -/
private lemma analyticAt_denom : AnalyticAt ℂ Γ.denom V :=
  analyticAt_const.sub ((ContinuousLinearMap.const ℂ D).analyticAt V)

/-- On a fixed contour only the resolvent depends on V. Inversion in C(D, A)
makes all the resolvents analytic in V at once. -/
lemma analyticAt_integral (off : Γ.Avoids V) : AnalyticAt ℝ Γ.integral V := by
  have unit := Γ.invertible off
  have hd := Γ.analyticAt_denom (V := V)
  have hi : AnalyticAt ℂ Ring.inverse (Γ.denom V) := analyticAt_inverse unit.unit
  have hr : AnalyticAt ℂ (fun X ↦ Γ.factor * Ring.inverse (Γ.denom X)) V :=
    analyticAt_const.mul (hi.comp hd)
  apply AnalyticAt.restrictScalars (𝕜' := ℂ)
  refine (((integrate.analyticAt _).comp hr).const_smul (c := (2 * π * I : ℂ)⁻¹)).congr ?_
  filter_upwards [hd.continuousAt.eventually (Units.isOpen.eventually_mem unit)] with X hX
  exact Γ.integral_eq hX

/-- The normalized integral of R(z) B R(z) on the same contour, linear in B. -/
def doubleIntegral (V : A) : A →L[ℂ] A :=
  let R := Ring.inverse (Γ.denom V)
  (2 * π * I : ℂ)⁻¹ • integrate.comp
    ((ContinuousLinearMap.mulLeftRight ℂ _ (Γ.factor * R) R).comp (ContinuousLinearMap.const ℂ D))

/-- On a fixed contour the integral with two resolvents depends smoothly on V. -/
lemma smooth_doubleIntegral (off : Γ.Avoids V) :
    ContDiffAt ℝ ∞ Γ.doubleIntegral V := by
  have hr : ContDiffAt ℂ ∞ (fun X ↦ Ring.inverse (Γ.denom X)) V :=
    ((show AnalyticAt ℂ Ring.inverse (Γ.denom V) from
      analyticAt_inverse (Γ.invertible off).unit).comp Γ.analyticAt_denom).contDiffAt
  apply ContDiffAt.restrict_scalars ℝ (𝕜' := ℂ)
  unfold doubleIntegral
  fun_prop

/-- The adjoint map of X applied to the integral over [0,2π] equals the integral of the
adjoint map of X applied to the integrand. -/
private lemma adjoint_integrate (X : A) (f : C(D, A)) :
    adjointMap X (integrate f) = integrate (adjointMap (ContinuousMap.const D X) f) := by
  let g := fun t ↦ f (projIcc _ _ Real.two_pi_pos.le t)
  exact ((adjointMap X).intervalIntegral_comp_comm
    (show IntervalIntegrable g volume 0 (2 * π) from
      (f.continuous.comp continuous_projIcc).intervalIntegrable _ _)).symm

/-- When P commutes with V, the commutator with P passes through both resolvents. -/
lemma doubleIntegral_adjoint (off : Γ.Avoids V) {P : A}
    (comm : Commute V P) (B : A) :
    Γ.doubleIntegral V (adjointMap P B) = adjointMap P (Γ.doubleIntegral V B) := by
  let R := Ring.inverse (Γ.denom V)
  let p := ContinuousMap.const D P
  let b := ContinuousMap.const D B
  have c : Commute (Γ.denom V) p := by
    apply Commute.sub_left _ (ContinuousMap.ext fun _ ↦ comm.eq)
    exact ContinuousMap.ext fun t ↦ Algebra.commutes (Γ.path t) P
  have r : Commute R p := by
    obtain ⟨u, hu⟩ := Γ.invertible off
    unfold R
    rw [← hu, Ring.inverse_unit]
    exact Commute.units_inv_left (hu.symm ▸ c)
  have f : Commute Γ.factor p := ContinuousMap.ext fun t ↦ Algebra.commutes (Γ.weight t) P
  change (2 * π * I : ℂ)⁻¹ • integrate (Γ.factor * R * (p * b - b * p) * R) =
    adjointMap P ((2 * π * I : ℂ)⁻¹ • integrate (Γ.factor * R * b * R))
  rw [map_smul, adjoint_integrate]
  congr 2
  change _ = p * (Γ.factor * R * b * R) - Γ.factor * R * b * R * p
  rw [mul_sub, sub_mul, ← mul_assoc, (f.mul_left r).eq]
  simp only [mul_assoc, r.eq]

/-- In the commutator with V one resolvent cancels on each side. -/
lemma adjoint_doubleIntegral (off : Γ.Avoids V) (B : A) :
    adjointMap V (Γ.doubleIntegral V B) = adjointMap (Γ.integral V) B := by
  let R := Ring.inverse (Γ.denom V)
  let b := ContinuousMap.const D B
  let X := Γ.factor * R * b * R
  have u := Γ.invertible off
  have central (f : C(D, A)) : Γ.factor * f = f * Γ.factor :=
    ContinuousMap.ext fun t ↦ Algebra.commutes (Γ.weight t) (f t)
  have id : adjointMap (ContinuousMap.const D V) X = X * Γ.denom V - Γ.denom V * X := by
    apply ContinuousMap.ext
    intro t
    change V * X t - X t * V =
      X t * (algebraMap ℂ A (Γ.path t) - V) - (algebraMap ℂ A (Γ.path t) - V) * X t
    rw [mul_sub, sub_mul, Algebra.commutes, sub_sub_sub_cancel_left]
  change adjointMap V ((2 * π * I : ℂ)⁻¹ • integrate X) = Γ.integral V * B - B * Γ.integral V
  rw [← Γ.integral_eq u, map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub,
    adjoint_integrate, ← neg_sub (B * _), ← show adjointMap B (integrate (Γ.factor * R)) =
      B * integrate (Γ.factor * R) - integrate (Γ.factor * R) * B from rfl,
    adjoint_integrate, id, ← map_neg]
  congr 2
  change X * Γ.denom V - Γ.denom V * X = -(b * (Γ.factor * R) - Γ.factor * R * b)
  unfold X R
  rw [mul_assoc, Ring.inverse_mul_cancel _ u, mul_one, ← mul_assoc, ← mul_assoc,
    ← mul_assoc, ← central, mul_assoc Γ.factor (Γ.denom V), Ring.mul_inverse_cancel _ u,
    mul_one, central b, mul_assoc b, neg_sub]

/-- For every z in K the scalar Cauchy integral along the contour is g(z). -/
abbrev HasCauchyFormula (g : ℂ → ℂ) (K : Set ℂ) : Prop :=
  ∀ z ∈ K, (2 * π * I : ℂ)⁻¹ • (∫ t in D, Γ.weight t * (Γ.path t - z)⁻¹) = g z

/-- The scalar contour formula on the spectrum determines the integral for a normal operator. -/
lemma integral_eq_cfc (normal : IsStarNormal V) (off : Γ.Avoids V)
    {g : ℂ → ℂ} (cg : ContinuousOn g (spectrum ℂ V))
    (formula : Γ.HasCauchyFormula g (spectrum ℂ V)) :
    Γ.integral V = cfc g V := by
  let f (t : ℝ) (z : ℂ) := Γ.weight t * (Γ.path t - z)⁻¹
  have nz (t : ℝ) (z : ℂ) (hz : z ∈ spectrum ℂ V) : Γ.path t - z ≠ 0 :=
    sub_ne_zero.mpr fun e ↦ off t (e.symm ▸ hz)
  have cf : ContinuousOn (Function.uncurry f) (D ×ˢ spectrum ℂ V) :=
    (Γ.weight_cont.comp continuous_fst).continuousOn.mul
      (((Γ.path_cont.comp continuous_fst).sub continuous_snd).continuousOn.inv₀
        (fun _ h ↦ nz _ _ h.2))
  obtain ⟨B, bound⟩ := (isCompact_Icc.prod (spectrum.isCompact V)).exists_bound_of_continuousOn cf
  have swap := cfc_setIntegral (μ := volume) measurableSet_Icc f (fun _ ↦ B) V cf
    (ae_restrict_of_forall_mem measurableSet_Icc (fun t ht z hz ↦ bound (t, z) ⟨ht, hz⟩))
    (integrableOn_const (C := B) isCompact_Icc.measure_lt_top.ne (by finiteness)).hasFiniteIntegral
    normal
  have point (t : ℝ) : cfc (f t) V = Γ.weight t • resolvent V (Γ.path t) := by
    have c : ContinuousOn (fun z ↦ Γ.path t - z) (spectrum ℂ V) :=
      continuousOn_const.sub continuousOn_id
    unfold f
    rw [cfc_const_mul _ _ V (c.inv₀ (nz t)), cfc_inv _ _ (nz t) c normal,
      cfc_sub (fun _ ↦ Γ.path t) (fun z ↦ z), cfc_const _ _ normal, cfc_id' ℂ V normal]
    rfl
  unfold integral
  simp_rw [← point]
  have ne : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [← swap, inv_smul_eq_iff₀ ne, ← cfc_smul _ _ V cg]
  exact cfc_congr fun z hz ↦ (inv_smul_eq_iff₀ ne).mp (formula z hz)

end WeightedContour
end ContinuousEvolutions
end
