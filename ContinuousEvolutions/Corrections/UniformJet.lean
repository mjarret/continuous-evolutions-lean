/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Corrections.JetFrame
public import ContinuousEvolutions.Corrections.JetDyson
public import ContinuousEvolutions.Corrections.TimeScale

/-!
# Evaluation and norms of Taylor polynomials with continuous coefficients
-/

@[expose] public noncomputable section
namespace ContinuousEvolutions.JetSeries
open TaylorNorm Jet Finset

local notation "I₀" => Set.Icc (0 : ℝ) 1
variable {S : JetScale} {A : Type*} [CStarAlgebra A]

/-- Regard a polynomial at every base point as one polynomial with continuous coefficients. -/
def liftBase (f : I₀ → Jet S A) (hf : ∀ p ∈ S.indices, Continuous (fun s ↦ (f s).coeff p)) :
    Jet S C(I₀, A) :=
  fun p ↦ ⟨fun s ↦ (f s).coeff p, hf p p.property⟩

/-- Evaluate all coefficients at the same base point. -/
def atBase (S : JetScale) (s : I₀) : Jet S C(I₀, A) →ₗ[ℝ] Jet S A where
  toFun x p := x p s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation at the center acts on each coefficient. -/
@[simp] theorem coeff_atBase (s : I₀) (x : Jet S C(I₀, A)) (p : Idx) :
    (atBase (A := A) S s x).coeff p = x.coeff p s := by
  unfold coeff
  split <;> rfl

/-- At every base point the values of x and y are the same Taylor polynomial. -/
abbrev AgreeAtEveryBase (x y : Jet S C(I₀, A)) : Prop :=
  ∀ s, atBase (A := A) S s x = atBase (A := A) S s y

/-- Equality at every center gives equality of Taylor polynomials. -/
theorem ext_atBase {x y : Jet S C(I₀, A)}
    (h : AgreeAtEveryBase x y) : x = y := by
  apply Jet.ext
  intro p _
  exact ContinuousMap.ext fun s ↦ by rw [← coeff_atBase, ← coeff_atBase, h s]

/-- Evaluating the family of Taylor polynomials at a center recovers the given one. -/
@[simp] theorem atBase_lift (s : I₀) (f : I₀ → Jet S A)
    (hf : ∀ p ∈ S.indices, Continuous (fun s ↦ (f s).coeff p)) :
    atBase (A := A) S s (liftBase f hf) = f s := by
  apply Jet.ext
  intro p hp
  rw [coeff_atBase, coeff, dif_pos hp]
  rfl

/-- Evaluation at a center commutes with multiplication of Taylor polynomials. -/
private theorem atBase_mul (s : I₀) (x y : Jet S C(I₀, A)) :
    atBase (A := A) S s (x * y) = atBase (A := A) S s x * atBase (A := A) S s y := by
  apply Jet.ext
  intro p hp
  rw [coeff_atBase, coeff_mul _ _ hp, coeff_mul _ _ hp]
  simp only [ContinuousMap.sum_apply, ContinuousMap.mul_apply, coeff_atBase]

/-- Evaluation at a center commutes with differentiation in the displacement followed by
multiplication by 1/T. -/
private theorem atBase_d (s : I₀) (x : Jet S C(I₀, A)) :
    atBase (A := A) S s (dLinear (A := C(I₀, A)) S x) =
      dLinear (A := A) S (atBase (A := A) S s x) := by
  apply Jet.ext
  rintro ⟨_ | n, j⟩ hp
  · rw [coeff_atBase, coeff_d_zero, coeff_d_zero]
    rfl
  rw [coeff_atBase, coeff_d _ hp, coeff_d _ hp, coeff_atBase]
  rfl

/-- Evaluation at a center commutes with translation. -/
theorem atBase_shift (s : I₀) (k : ℕ) (t : ℝ) (x : Jet S C(I₀, A)) :
    atBase (A := A) S s (shift (dLinear S) k t x) =
      shift (dLinear S) k t (atBase (A := A) S s x) := by
  have hd : Function.Semiconj (atBase (A := A) S s)
      (dLinear (A := C(I₀, A)) S) (dLinear (A := A) S) := atBase_d s
  simp only [shift_apply, map_sum, map_smul, Module.End.pow_apply, hd.iterate_right _ x]

/-- Evaluation at a center commutes with rotation. -/
theorem atBase_rot (s : I₀) (F : C(I₀, A)) (t : ℝ) (x : Jet S C(I₀, A)) :
    atBase (A := A) S s (rot S F t x) = rot S (F s) t (atBase (A := A) S s x) := by
  apply Jet.ext
  intro p hp
  rw [coeff_atBase, coeff_rot _ _ _ hp, coeff_rot _ _ _ hp, coeff_atBase]
  simp only [conjH, evol, ContinuousMap.smul_apply, ContinuousMap.mul_apply, exp_apply]

/-- Evaluation at a center commutes with integration. -/
theorem atBase_integral (s : I₀) {B : ℝ → Jet S C(I₀, A)} (cB : Continuous B) (a b : ℝ) :
    atBase (A := A) S s (∫ t in a..b, B t) = ∫ t in a..b, atBase (A := A) S s (B t) := by
  let e := (atBase (A := A) S s).mkContinuous 1 (by
    intro x
    rw [one_mul, norm_eq, norm_eq x]
    exact sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
      (by rw [coeff_atBase]; exact (x.coeff p).norm_coe_le_norm s) (w_pos S p).le)
  exact (e.intervalIntegral_comp_comm (cB.intervalIntegrable a b)).symm

/-- Evaluation commutes with each iterated integral in the finite Dyson series. -/
theorem atBase_dyson (s : I₀) {B : ℝ → Jet S C(I₀, A)} (cB : Continuous B) (t : ℝ) :
    atBase (A := A) S s (dyson B t) = dyson (fun u ↦ atBase (A := A) S s (B u)) t := by
  rw [dyson, dyson, map_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  clear hm
  induction m generalizing t with
  | zero => exact atBase_integral s cB _ _
  | succ m ih =>
    rw [dysonTerm, dysonTerm, atBase_integral s
      (B := fun t ↦ B t * dysonTerm B m t) (cB.mul (continuous_dysonTerm cB m))]
    simp only [atBase_mul, ih]

/-! ## The norms of the two Taylor polynomials -/

variable {κ : ℝ} {H : ℝ → A} {x : TaylorPolynomial S A}

/-- If the values of f are the jth derivatives of H divided by j!, the supremum norm of that
derivative is j! times the norm of f. -/
theorem norm_derivative {j : ℕ} {f : C(I₀, A)}
    (h : IsRestriction f fun s ↦ (j.factorial : ℝ)⁻¹ • iteratedDerivWithin j H I₀ s) :
    derivativeNorm H j = j.factorial * ‖f‖ := by
  have e : derivativeNorm H j = ‖(j.factorial : ℝ) • f‖ := by
    rw [derivativeNorm, supNorm, derivOrder, Set.image_eq_range, ContinuousMap.norm_eq_iSup_norm]
    simp only [ContinuousMap.smul_apply, h, smul_inv_smul₀
      (show (j.factorial : ℝ) ≠ 0 by positivity)]
    rfl
  rw [e, norm_smul, Real.norm_natCast]

/-- At every base point s the value of x is the Taylor polynomial of H − H(s). -/
abbrev IsTaylorOfDifference (x : TaylorPolynomial S A) (H : ℝ → A) : Prop :=
  ∀ s : I₀, atBase (A := A) S s x = taylor S s (fun n t ↦ if n = 0 then -(H s) + H t else 0)

/-- The norm of the Taylor polynomial of H minus its constant term is the sum
of the derivative suprema on the chosen scale. -/
theorem input_norm
    (h : IsTaylorOfDifference x H)
    (hr : HasMatchedWeight S κ) :
    ‖x‖ = scaleSum H (S.k + 1) κ S.T₀ := by
  rw [norm_eq_sum, sum_eq_single_of_mem 0 (mem_range.mpr S.k.succ_pos)]
  · have z : x.coeff (0, 0) = 0 := by
      apply ContinuousMap.ext
      intro s
      rw [← coeff_atBase, h, coeff_taylor _ _
        (show (0, 0) ∈ S.indices from mem_tri.mpr (by simp))]
      simp [jet]
    rw [Nat.sub_zero, z, norm_zero, mul_zero, zero_add, pow_zero, inv_one, one_mul, scaleSum, hr]
    refine sum_congr rfl fun j hj ↦ ?_
    obtain ⟨lo, hi⟩ := mem_Icc.mp hj
    have hp : (0, j) ∈ S.indices := mem_tri.mpr ⟨Nat.zero_le _, by simpa using hi⟩
    have he : derivativeNorm H j = j.factorial * ‖x.coeff (0, j)‖ := by
      apply norm_derivative
      intro s
      rw [← coeff_atBase, h, coeff_taylor _ _ hp]
      simp only [jet, ↓reduceIte, iteratedDerivWithin_const_add lo]
    rw [he, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  intro n _ ne
  have z (j : ℕ) : x.coeff (n, j) = 0 := by
    by_cases hp : (n, j) ∈ S.indices
    · apply ContinuousMap.ext
      intro s
      rw [← coeff_atBase, h, coeff_taylor _ _ hp]
      simp [jet, ne]
    exact dif_neg hp
  simp [z]

end ContinuousEvolutions.JetSeries
end
