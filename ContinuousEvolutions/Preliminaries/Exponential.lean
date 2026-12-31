/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Preliminaries.Products

/-!
# Constant Hamiltonians and the adjoint exponential
-/

@[expose] public noncomputable section

open Complex

namespace ContinuousEvolutions

namespace Exponential

/-- Restricting scalars supplies ℚ for map_exp, exp_add_of_commute and exp_continuous
without changing NormedSpace.exp, which takes no scalar argument. -/
scoped instance {E : Type*} [NormedRing E] [NormedAlgebra ℂ E] : NormedAlgebra ℚ E :=
  .restrictScalars ℚ ℂ E

end Exponential

open scoped Exponential

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- The adjoint map acts by the commutator. -/
theorem adjointMap_apply (F X : A) : adjointMap F X = F * X - X * F := rfl

/-- Left multiplication represents the algebra on itself. -/
def leftMulHom : A →ₐ[ℂ] (A →L[ℂ] A) :=
  AlgHom.ofLinearMap (ContinuousLinearMap.mul ℂ A).toLinearMap (ContinuousLinearMap.ext one_mul)
    fun a b ↦ ContinuousLinearMap.ext (mul_assoc a b)

/-- Right multiplication represents the opposite algebra. -/
def rightMulHom : Aᵐᵒᵖ →ₐ[ℂ] (A →L[ℂ] A) :=
  AlgHom.ofLinearMap ((ContinuousLinearMap.mul ℂ A).flip.toLinearMap.comp
    (MulOpposite.opLinearEquiv ℂ).symm.toLinearMap) (ContinuousLinearMap.ext mul_one)
    fun a b ↦ ContinuousLinearMap.ext fun x ↦ (mul_assoc x b.unop a.unop).symm

variable [CompleteSpace A]

open NormedSpace MulOpposite in
/-- The exponential of z times the adjoint map conjugates by exp(zF). -/
theorem exp_smul_adjointMap_apply (F X : A) (z : ℂ) :
    NormedSpace.exp (z • adjointMap F) X =
      NormedSpace.exp (z • F) * X * NormedSpace.exp (-(z • F)) := by
  have split : z • adjointMap F = leftMulHom (z • F) + rightMulHom (op (-(z • F))) := by
    change z • (leftMulHom F - rightMulHom (op F)) = _
    rw [op_neg, op_smul, map_neg, map_smul, map_smul, smul_sub, sub_eq_add_neg]
  have comm : Commute (leftMulHom (z • F)) (rightMulHom (op (-(z • F)))) :=
    ContinuousLinearMap.ext fun x ↦ (mul_assoc _ x _).symm
  rw [split, exp_add_of_commute comm,
    ← NormedSpace.map_exp leftMulHom (ContinuousLinearMap.mul ℂ A).continuous,
    ← NormedSpace.map_exp rightMulHom
      ((ContinuousLinearMap.mul ℂ A).flip.continuous.comp continuous_unop),
    NormedSpace.exp_op]
  exact (mul_assoc _ X _).symm

/-- **Equation (2.2)**. The exponential of the adjoint map conjugates by the exponential. -/
theorem exp_adjointMap_apply {A : Type*} [CStarAlgebra A] (H X : A) (τ : ℝ) :
    NormedSpace.exp ((I * τ) • adjointMap H) X =
      NormedSpace.exp ((I * τ) • H) * X * NormedSpace.exp (-((I * τ) • H)) :=
  exp_smul_adjointMap_apply H X (I * τ)

section Evolutions
open NormedSpace

omit [CompleteSpace A] in
/-- A constant Hamiltonian generates the identity at time zero. -/
theorem evol_zero (G : A) : evol G 0 = 1 := by rw [evol, zero_smul, NormedSpace.exp_zero]

/-- Successive times add for a constant Hamiltonian. -/
theorem evol_add (G : A) (u v : ℝ) : evol G (u + v) = evol G u * evol G v := by
  rw [evol, add_smul]
  exact exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _)

/-- The exponential solves the constant Hamiltonian equation. -/
theorem hasDerivAt_evol (G : A) (t : ℝ) :
    HasDerivAt (evol G) ((-I • G) * evol G t) t :=
  ((hasDerivAt_exp_smul_const' (𝕂 := ℂ) (-I • G) (t : ℂ)).scomp t
    Complex.ofRealCLM.hasDerivAt).congr_deriv (one_smul ℂ _)

/-- The constant Hamiltonian evolution is continuous in norm. -/
theorem continuous_evol (G : A) : Continuous (evol G) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_evol G t).continuousAt

variable {A : Type*} [CStarAlgebra A]

/-- A constant Hamiltonian generates a unitary at each real time. -/
theorem evol_mem_unitary {G : A} (hG : IsSelfAdjoint G) (t : ℝ) : evol G t ∈ unitary A := by
  exact exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.smul_mem t
    (hG.smul_mem_skewAdjoint (by simp [skewAdjoint.mem_iff] : -I ∈ skewAdjoint ℂ)))

/-- Taking the adjoint reverses time. -/
theorem star_evol {G : A} (hG : IsSelfAdjoint G) (t : ℝ) : star (evol G t) = evol G (-t) :=
  left_inv_eq_right_inv (Unitary.star_mul_self_of_mem (evol_mem_unitary hG t))
    (by rw [← evol_add, add_neg_cancel, evol_zero])

end Evolutions

end ContinuousEvolutions
end
