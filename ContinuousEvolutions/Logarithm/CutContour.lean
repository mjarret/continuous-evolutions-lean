/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Logarithm.Resolvent
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The resolvent integral for the logarithm

For α = −(θ + π), multiplication by exp(−iα) takes the cut to the negative real axis.
A disk in the right half-plane contains the principal square roots of the rotated spectrum.
Squaring its positively oriented boundary and rotating back gives Γ. Cauchy's integral
formula in the disk identifies the resolvent integral with the continuous functional calculus.
-/

@[expose] public noncomputable section
namespace ContinuousEvolutions.CutContour
open Set Complex Metric MeasureTheory
open UnitaryProducts (argDomain argBranch)
open scoped Topology Real

/-- Off the cut (−∞,0] the principal square root has positive real part. -/
private lemma re_sqrt_pos {z : ℂ} (h : z ∈ slitPlane) : 0 < z.sqrt.re := by
  have lt : -z.re < ‖z‖ := ((neg_le_abs _).trans (abs_re_le_norm z)).lt_of_ne
    (mt neg_re_eq_norm.mp (mem_slitPlane_iff_not_le_zero.mp h))
  rw [Complex.sqrt, cpow_inv_two_re, Real.sqrt_pos]
  linarith

/-- The square of a number with positive real part lies off the cut (−∞,0]. -/
private lemma square_slit {w : ℂ} (hw : 0 < w.re) : w ^ 2 ∈ slitPlane := by
  change 0 < (w ^ 2).re ∨ (w ^ 2).im ≠ 0
  rw [sq, mul_re, mul_im]
  by_cases h : w.im = 0
  · left
    simpa [h] using mul_pos hw hw
  · right
    rw [mul_comm w.im, ← two_mul]
    exact mul_ne_zero two_ne_zero (mul_ne_zero hw.ne' h)

/-- Every point of T has positive real part. -/
abbrev HasPositiveRealPart (T : Set ℂ) : Prop := ∀ z ∈ T, 0 < z.re

/-- A single disk in the half-plane contains all the principal square roots. -/
private lemma disk {T : Set ℂ} (ht : IsCompact T) (pos : HasPositiveRealPart T) :
    ∃ c : ℂ, ∃ r > 0, T ⊆ ball c r ∧ ∀ w ∈ closedBall c r, 0 < w.re := by
  have cont : ContinuousOn (fun z : ℂ ↦ ‖z‖ ^ 2 / z.re) T :=
    ((continuous_norm.pow 2).continuousOn).div continuous_re.continuousOn
      fun z hz ↦ (pos z hz).ne'
  obtain ⟨B, hB⟩ := ht.exists_bound_of_continuousOn cont
  let c := max B 1
  have hc : 0 < c := zero_lt_one.trans_le (le_max_right _ _)
  have sub : T ⊆ ball (c : ℂ) c := by
    intro z hz
    have bound : ‖z‖ ^ 2 / z.re ≤ c :=
      (le_trans (le_abs_self _) (hB z hz)).trans (le_max_left _ _)
    have lt := (div_lt_iff₀ (pos z hz)).mp (bound.trans_lt (show c < 2 * c by linarith))
    rw [mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hc.le, Complex.sq_norm,
      normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im]
    rw [Complex.sq_norm, normSq_apply] at lt
    linarith
  obtain ⟨r, ⟨hr, lt⟩, inside⟩ := exists_pos_lt_subset_ball hc ht.isClosed sub
  refine ⟨_, r, hr, inside, fun w hw ↦ ?_⟩
  have h := (neg_le_abs _).trans (abs_re_le_norm (w - (c : ℂ)))
  rw [sub_re, ofReal_re] at h
  rw [mem_closedBall, dist_eq_norm] at hw
  linarith

variable {α : ℝ} {K : Set ℂ}

/-- Multiplication by this factor rotates the cut to the negative real axis. -/
def turn (α : ℝ) := exp (-(α : ℂ) * I)

/-- The image of the contour under squaring and rotation. -/
def curve (α : ℝ) (w : ℂ) := w ^ 2 / turn α

/-- The logarithm branch in the contour coordinate. -/
def phi (α : ℝ) (w : ℂ) := I * log (w ^ 2) - α

/-- A circle in the square-root coordinate enclosing the transformed spectrum. -/
structure Contour (α : ℝ) (K : Set ℂ) where
  /-- The center of the circle. -/
  c : ℂ
  /-- The radius of the circle. -/
  r : ℝ
  /-- The radius is positive. -/
  pos : 0 < r
  /-- The circle encloses the square roots of the rotated points of K. -/
  inside : ∀ z ∈ K, (z * turn α).sqrt ∈ ball c r
  /-- The closed disk lies in the right half-plane. -/
  right : ∀ w ∈ closedBall c r, 0 < w.re
  /-- K does not meet the cut of the logarithm. -/
  slit : K ⊆ argDomain α

/-- Every compact subset of the branch domain lies inside such a contour. -/
lemma enclose (hk : IsCompact K) (slit : K ⊆ argDomain α) :
    Nonempty (Contour α K) := by
  have cont : ContinuousOn (fun z ↦ (z * turn α).sqrt) K :=
    (continuousOn_id.mul continuousOn_const).cpow_const fun _ hz ↦ slit hz
  obtain ⟨c, r, hr, h, hright⟩ := disk (hk.image_of_continuousOn cont)
    (by rintro _ ⟨z, hz, rfl⟩; exact re_sqrt_pos (slit hz))
  exact ⟨c, r, hr, fun z hz ↦ h (mem_image_of_mem _ hz), hright, slit⟩

namespace Contour
variable (Γ : Contour α K)

/-- The image of the circle under squaring and rotation does not meet K. -/
private lemma outside {w : ℂ} (hw : w ∈ sphere Γ.c Γ.r) : curve α w ∉ K := by
  intro h
  have inside := Γ.inside _ h
  rw [curve, div_mul_cancel₀ _ (show turn α ≠ 0 from exp_ne_zero _), Complex.sqrt,
    sq_cpow_two_inv (Γ.right _ (sphere_subset_closedBall hw))] at inside
  exact (mem_sphere.mp hw).not_lt (mem_ball.mp inside)

/-- The substitution z = w² / turn α pulls φ(z) dz back to this density times dw. -/
def density (α : ℝ) (w : ℂ) := 2 * w / turn α * phi α w

/-- In the contour coordinate the logarithm branch is holomorphic on the right half-plane. -/
private lemma holomorphic {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ (phi α) w :=
  (differentiableAt_const _).mul
    ((differentiableAt_id.pow 2).clog (square_slit hw)) |>.sub (differentiableAt_const _)

/-- There is just one pole inside, at the principal square root. -/
private lemma cauchy {z : ℂ} (hz : z ∈ K) (unit : ‖z‖ = 1) :
    (2 * π * I : ℂ)⁻¹ • (∮ w in C(Γ.c, Γ.r),
      density α w * (curve α w - z)⁻¹) = argBranch α z := by
  let u := (z * turn α).sqrt
  have hu : u ∈ ball Γ.c Γ.r := Γ.inside z hz
  have pos : 0 < u.re := Γ.right _ (ball_subset_closedBall hu)
  have eq : u ^ 2 = z * turn α := cpow_ofNat_inv_pow _ 2
  have nz (w : ℂ) (hw : w ∈ closedBall Γ.c Γ.r) : w + u ≠ 0 := by
    intro h
    have e := congrArg Complex.re h
    rw [add_re, zero_re] at e
    linarith [Γ.right w hw]
  let f (w : ℂ) := 2 * w / (w + u) * phi α w
  have diff : DifferentiableOn ℂ f (closedBall Γ.c Γ.r) := by
    intro w hw
    have den : DifferentiableAt ℂ (fun w ↦ w + u) w := by fun_prop
    have num : DifferentiableAt ℂ (fun w ↦ 2 * w) w := by fun_prop
    exact ((num.div den (nz w hw)).mul (holomorphic (Γ.right w hw))).differentiableWithinAt
  have val : f u = argBranch α z := by
    have norm : ‖z * turn α‖ = 1 := by
      rw [norm_mul, unit, one_mul]
      simpa only [turn, ofReal_neg] using norm_exp_ofReal_mul_I (-α)
    unfold f phi
    rw [two_mul, div_self (nz _ (ball_subset_closedBall hu)), one_mul, eq, log, norm,
      Real.log_one, ofReal_zero, zero_add]
    change I * (↑(z * turn α).arg * I) - ↑α = -(↑α + ↑(z * turn α).arg)
    rw [← mul_assoc, mul_comm I, mul_assoc, I_mul_I]
    ring
  have dc := (diff.mono closure_ball_subset_closedBall).diffContOnCl
  refine Eq.trans (congrArg (fun a : ℂ ↦ (2 * π * I : ℂ)⁻¹ • a)
    (circleIntegral.integral_congr Γ.pos.le ?_))
    ((dc.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hu).trans val)
  intro w hw
  have factor : curve α w - z = (w - u) * (w + u) / turn α := by
    rw [mul_comm (w - u), ← sq_sub_sq, eq, sub_div,
      mul_div_cancel_right₀ _ (show turn α ≠ 0 from exp_ne_zero _)]
    rfl
  change density α w * (curve α w - z)⁻¹ = (w - u)⁻¹ • f w
  rw [factor, smul_eq_mul, density, inv_div, div_eq_mul_inv (turn α), mul_inv_rev]
  unfold f
  have tn : turn α ≠ 0 := exp_ne_zero _
  field_simp

/-- The contour for (5.1) carries the weight φ(Γ(t)) Γ′(t). -/
def weighted : WeightedContour where
  path t := curve α (circleMap Γ.c Γ.r t)
  weight t := deriv (circleMap Γ.c Γ.r) t * density α (circleMap Γ.c Γ.r t)
  path_cont := by unfold curve; fun_prop
  weight_cont := by
    have cont : Continuous (fun t ↦ phi α (circleMap Γ.c Γ.r t)) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      exact (holomorphic (α := α) (Γ.right _ (sphere_subset_closedBall
        (circleMap_mem_sphere Γ.c Γ.pos.le t)))).continuousAt.comp
        (continuous_circleMap _ _).continuousAt
    unfold density
    simp only [deriv_circleMap]
    exact ((continuous_circleMap _ _).mul continuous_const).mul
      (((continuous_const.mul (continuous_circleMap _ _)).div_const _).mul cont)

/-- The weighted contour does not meet K at any parameter. -/
private lemma off (t : ℝ) : Γ.weighted.path t ∉ K :=
  Γ.outside (circleMap_mem_sphere Γ.c Γ.pos.le t)

variable {A : Type*} [CStarAlgebra A] {V : A}

/-- The logarithm is the normalized integral of φ(z)(z1 − V)⁻¹ along Γ. -/
def integral (V : A) : A := Γ.weighted.integral V

/-- On a fixed contour only the resolvent depends on V. -/
lemma analyticAt_integral (sub : spectrum ℂ V ⊆ K) : AnalyticAt ℝ Γ.integral V :=
  Γ.weighted.analyticAt_integral fun t hz ↦ Γ.off t (sub hz)

/-- The normalized resolvent integral and the continuous calculus agree on unitaries. -/
lemma integral_eq_cfc (unit : V ∈ unitary A) (sub : spectrum ℂ V ⊆ K) :
    Γ.integral V = cfc (argBranch α) V := by
  apply Γ.weighted.integral_eq_cfc (isStarNormal_of_mem_unitary unit)
    (fun t hz ↦ Γ.off t (sub hz)) ((UnitaryProducts.continuousOn_argBranch α).mono
      (sub.trans Γ.slit))
  intro z hz
  have h := Γ.cauchy (sub hz) (spectrum.norm_eq_one_of_unitary unit hz)
  rw [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    ← integral_Icc_eq_integral_Ioc] at h
  simpa only [weighted, smul_eq_mul, mul_assoc] using h

end Contour

end ContinuousEvolutions.CutContour
end
