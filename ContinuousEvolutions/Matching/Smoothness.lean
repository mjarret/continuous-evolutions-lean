/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Matching.Remainder

/-!
# Smoothness of the inverse sinc and the generator coefficients

The parameter is the value of H and its derivatives at the center. Continuous paths
on the centered unit carry the supremum norm. Integration up to the variable endpoint
is the continuous linear map `primitive` on this space.
-/

@[expose] public noncomputable section
open Complex Set
open scoped BigOperators ContDiff Topology
local notation "I₀" => Icc (0 : ℝ) 1
local notation "𝕁" => Icc (-1 / 2 : ℝ) (1 / 2)

namespace ContinuousEvolutions
variable {A : Type*} [CStarAlgebra A]
local notation "𝒞" => C(𝕁, A)

section Paths
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The Taylor monomial on the centered unit. -/
def weight (m : ℕ) : C(𝕁, ℂ) := ⟨fun t ↦ ((t.val ^ m / m.factorial : ℝ) : ℂ), by fun_prop⟩

/-- Multiplication by the Taylor monomial of degree m gives a continuous path. -/
def liftTerm (m : ℕ) : E →L[ℝ] C(𝕁, E) :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ weight m • ContinuousMap.const 𝕁 X
      map_add' := fun _ _ ↦ ContinuousMap.ext fun _ ↦ smul_add ..
      map_smul' := fun _ _ ↦ ContinuousMap.ext fun _ ↦ smul_comm .. }
    ‖weight m‖ fun X ↦ (ContinuousMap.norm_smul_const (weight m) X).le

end Paths

section
variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]

open scoped Exponential in
/-- Evaluation at a point commutes with the exponential of a continuous family. -/
theorem exp_apply {X : Type*} [TopologicalSpace X] [CompactSpace X] (Y : C(X, R)) (t : X) :
    NormedSpace.exp Y t = NormedSpace.exp (Y t) := by
  exact NormedSpace.map_exp ((Pi.evalRingHom _ t).comp ContinuousMap.coeFnRingHom)
    (ContinuousMap.evalCLM ℝ t).continuous Y

/-- The path τ ↦ exp(cτH) depends smoothly on H. -/
theorem exp_lift (c : ℂ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun H : R ↦ NormedSpace.exp (c • liftTerm 1 H)) :=
  (contDiff_iff_contDiffAt.mpr fun x ↦ (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt).comp
    ((liftTerm (E := R) 1).contDiff.const_smul c)

end

/-- Conjugation by the constant evolution acts on continuous paths. -/
def rotation (H : A) : 𝒞 →L[ℝ] 𝒞 := ContinuousLinearMap.mulLeftRight ℝ 𝒞
  (NormedSpace.exp (I • liftTerm 1 H)) (NormedSpace.exp ((-I) • liftTerm 1 H))

/-- The inverse of sinc(ad H/2) is smooth wherever it exists. -/
theorem inverse_average_at {n : WithTop ℕ∞} {F : A} (ha : IsUnit (sincAd F)) :
    ContDiffAt ℝ n (fun H : A ↦ Ring.inverse (sincAd H)) F := by
  have smooth_average : ContDiff ℝ n (sincAd (A := A)) := by
    let b : 𝕁 := ⟨1 / 2, by norm_num⟩
    let ev := (ContinuousMap.evalCLM ℝ b (M := A →L[ℂ] A)).comp primitive
    let ad := (ContinuousLinearMap.mul ℂ A) - (ContinuousLinearMap.mul ℂ A).flip
    let path (F : A) := NormedSpace.exp (I • liftTerm 1 (ad F))
    have eq (F : A) : sincAd F = ev (path F) := by
      rw [sincAd_eq_integral]
      change expIntegral (adjointMap F) = primitive (path F) b
      refine (primitive_eval _ (fun t ↦ ?_) b).symm
      rw [exp_apply]
      congr 1
      change I • (weight 1 t • adjointMap F) = _
      simp [weight, smul_smul, mul_comm]
    rw [funext eq]
    have he := exp_lift (R := A →L[ℂ] A) (n := n) I
    exact ev.contDiff.comp (he.comp (ad.restrictScalars ℝ).contDiff)
  exact (contDiffAt_ringInverse ℝ ha.unit).comp F smooth_average.contDiffAt

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Taking m derivatives preserves the remaining k orders of regularity. -/
theorem smooth_jet {f : ℝ → E} {N m k : ℕ} (h : ContDiffOn ℝ N f I₀) (hk : m + k ≤ N) :
    ContDiffOn ℝ k (iteratedDerivWithin m f I₀) I₀ := by
  induction m generalizing k with
  | zero => simpa using h.of_le (Nat.cast_le.mpr (show k ≤ N by omega))
  | succ m ih =>
    rw [show iteratedDerivWithin (m + 1) f I₀ = derivWithin (iteratedDerivWithin m f I₀) I₀
      from funext fun _ ↦ iteratedDerivWithin_succ]
    exact (ih (k := k + 1) (by omega)).derivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp)

end

/-- The generator coefficient as a path on the centered unit. -/
def cellPath (H : ℝ → A) (Y : ℕ → ℝ → A) (m : ℕ) (s : ℝ) : 𝒞 :=
  rotation (H s) (∑ l ∈ Finset.range (m + 1),
    liftTerm (m - l) (iteratedDerivWithin (m - l) (Y l) I₀ s))

/-- Evaluation at τ recovers the generator coefficient of Definition 3.4. -/
theorem cellPath_eval (H : ℝ → A) (Y : ℕ → ℝ → A) (h0 : Y 0 = H)
    (m : ℕ) (s : ℝ) (t : 𝕁) :
    cellPath H Y m s t = generatorCoeff Y m s t := by
  unfold cellPath rotation
  simp only [ContinuousLinearMap.mulLeftRight_apply, ContinuousMap.mul_apply, exp_apply,
    ContinuousMap.sum_apply, generatorCoeff, exp_adjointMap_eq_conjH,
    taylorCoeff_eq_sum, h0, conjH, evol]
  congr 2 <;> first | rfl | (congr 1; simp [liftTerm, weight, ← Complex.coe_smul,
    smul_smul, mul_comm])

/-- A uniform bound also bounds the integral of the norm over a unit. -/
theorem cellL1_le {f : ℝ → A} {C : ℝ} (hf : Continuous f)
    (h : IsBoundedOn f 𝕁 C) : cellL1 f ≤ C := by
  unfold cellL1
  apply (intervalIntegral.integral_mono_on (by norm_num : (-1/2 : ℝ) ≤ 1/2)
    (hf.norm.intervalIntegrable ..) (g := fun _ ↦ C) intervalIntegrable_const h).trans_eq
  norm_num

end ContinuousEvolutions

end
