/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Corrections.UniformJet
public import ContinuousEvolutions.Corrections.JetExp

/-!
# Inverse sinc for Taylor polynomials
-/

@[expose] public noncomputable section
namespace ContinuousEvolutions.JetSeries
open Jet Real intervalIntegral Finset TaylorNorm

local notation "τ₀" => (-(1 / 2) : ℝ)
local notation "τ₁" => (1 / 2 : ℝ)
variable {κ : ℝ}

/-- On [0, 1/2] the function f is at most av + bv². -/
abbrev IsBelowQuadratic (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ v : ℝ, 0 ≤ v → v ≤ 1 / 2 → f v ≤ a * v + b * v ^ 2

/-- The first two absolute moments on the unit are 1/4 and 1/12. -/
theorem integral_quadratic_le (hk : 1 ≤ κ) {f : ℝ → ℝ} (cf : Continuous f)
    (a b : ℝ) (hb : 0 ≤ b) (h : IsBelowQuadratic f a b) :
    (∫ t in τ₀..τ₁, f (|t| / κ)) ≤ (a / 4 + b / 12) / κ := by
  have one := integral_taylor_weight 1
  norm_num [derivativeWeight, Nat.factorial, neg_div] at one
  calc
    _ ≤ ∫ t in τ₀..τ₁, (a * |t| + b * |t| ^ 2) / κ := by
      refine integral_mono_on (by norm_num) (Continuous.intervalIntegrable (by fun_prop) ..)
        (Continuous.intervalIntegrable (by fun_prop) ..) fun t ht ↦ ?_
      have le := div_le_self (abs_nonneg t) hk
      refine (h _ (by positivity) (le.trans (abs_le.mpr ht))).trans ?_
      rw [add_div, mul_div_assoc, mul_div_assoc, sq, sq, mul_div_assoc]
      gcongr
    _ = _ := by
      rw [integral_div, integral_add (Continuous.intervalIntegrable (by fun_prop) ..)
        (Continuous.intervalIntegrable (by fun_prop) ..), integral_const_mul,
        integral_const_mul, one]
      norm_num
      ring

variable {S : JetScale} {A : Type*} [CStarAlgebra A]

/-- At every time the norm of Y through order n is at most f. -/
abbrev HasNormBelow (n : ℕ) (Y : ℝ → Jet S A) (f : ℝ → ℝ) : Prop := ∀ t, normUpTo n (Y t) ≤ f t

/-- A pointwise bound in a truncated norm integrates in that same norm. -/
theorem norm_integral_le {Y : ℝ → Jet S A} {f : ℝ → ℝ} (n : ℕ)
    (cy : Continuous Y) (cf : Continuous f) (h : HasNormBelow n Y f) :
    normUpTo n (∫ t in τ₀..τ₁, Y t) ≤ ∫ t in τ₀..τ₁, f t := by
  rw [normUpTo, ← (Jet.trunc (A := A) (S := S) n).intervalIntegral_comp_comm
    (cy.intervalIntegrable ..)]
  exact norm_integral_le_of_norm_le (by norm_num)
    (Filter.Eventually.of_forall fun t _ ↦ h t) (cf.intervalIntegrable ..)

local notation "I₀" => Set.Icc (0 : ℝ) 1
variable {G : C(I₀, A)} {Δ : TaylorPolynomial S A}

/-- For a constant polynomial the average acts separately on each coefficient. -/
private theorem coeff_sinc_mon (G : C(I₀, A)) (X : TaylorPolynomial S A) (p : Idx) (s : I₀) :
    (sincAd (mon S 0 G) X).coeff p s = sincAd (G s) (X.coeff p s) := by
  let e := (ContinuousMap.evalCLM ℝ s (M := A)).comp (evalCLM (A := C(I₀, A)) S p)
  rw [sincAd_eq_cellAvg, sincAd_eq_cellAvg, cellAvg, cellAvg]
  change e _ = _
  rw [← e.intervalIntegral_comp_comm ((continuous_conjH _ _).intervalIntegrable ..)]
  refine integral_congr fun t _ ↦ ?_
  change (conjH (mon S 0 G) X t).coeff p s = _
  rw [conjH, evol_mon_zero, evol_mon_zero, coeff_mul_mon_zero, coeff_mon_zero_mul]
  simp only [conjH, ContinuousMap.mul_apply, evol, ContinuousMap.smul_apply, exp_apply]

/-- At every s the operator sinc(ad G(s)/2) is invertible and its inverse has norm at most κ. -/
structure HasSincInverse (G : C(I₀, A)) (κ : ℝ) : Prop where
  /-- The operator is invertible at every s. -/
  isUnit : ∀ s, IsUnit (sincAd (G s))
  /-- The inverse has norm at most κ at every s. -/
  norm_le : ∀ s, ‖Ring.inverse (sincAd (G s))‖ ≤ κ

/-- The pointwise inverses give an inverse on polynomials with continuous coefficients. -/
private theorem isUnit_sinc_mon (inv : HasSincInverse G κ) :
    IsUnit (sincAd (mon S 0 G)) := by
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  constructor
  · intro X Y eq
    apply Jet.ext
    intro p _
    apply ContinuousMap.ext
    intro s
    apply (ContinuousLinearMap.isUnit_iff_bijective.mp (inv.isUnit s)).1
    rw [← coeff_sinc_mon, ← coeff_sinc_mon, eq]
  intro X
  have c : Continuous (fun s ↦ Ring.inverse (sincAd (G s))) :=
    continuous_iff_continuousAt.mpr fun s ↦
      (inverse_average_at (n := 0) (inv.isUnit s)).continuousAt.comp G.continuous.continuousAt
  refine ⟨fun p ↦ ⟨fun s ↦ Ring.inverse (sincAd (G s)) (X p s),
    c.clm_apply (X p).continuous⟩, ?_⟩
  apply Jet.ext
  intro p hp
  apply ContinuousMap.ext
  intro s
  rw [coeff_sinc_mon, (solve_average (inv.isUnit s) _ _), coeff, coeff, dif_pos hp, dif_pos hp]
  rfl

/-- The bound on the pointwise inverse holds in every truncated norm. -/
private theorem norm_le_sinc_mon (inv : HasSincInverse G κ) (n : ℕ) (X : TaylorPolynomial S A) :
    normUpTo n X ≤ κ * normUpTo n (sincAd (mon S 0 G) X) := by
  unfold normUpTo
  simp only [norm_eq, mul_sum]
  refine sum_le_sum fun p _ ↦ ?_
  rw [mul_left_comm κ]
  refine mul_le_mul_of_nonneg_left ?_ (w_pos S p).le
  rw [coeff_trunc, coeff_trunc]
  split
  · have hk := (norm_nonneg _).trans (inv.norm_le ⟨0, le_rfl, zero_le_one⟩)
    refine (ContinuousMap.norm_le _ (mul_nonneg hk (norm_nonneg _))).mpr fun s ↦ ?_
    have le := (Ring.inverse (sincAd (G s))).le_of_opNorm_le_of_le (inv.norm_le s)
      (((sincAd (mon S 0 G) X).coeff p).norm_coe_le_norm s)
    rwa [coeff_sinc_mon, ← (solve_average (inv.isUnit s) _ _).mp rfl] at le
  · simp

/-- The norm of X is at most κ times the norm of MX. -/
abbrev IsBoundedBelow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M : E →L[ℂ] E) (κ : ℝ) : Prop := ∀ X, ‖X‖ ≤ κ * ‖M X‖

/-- The norm of NX − MX, multiplied by κ, is at most 1/9 of the norm of X. -/
abbrev IsSmallChange {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (N M : E →L[ℂ] E) (κ : ℝ) : Prop := ∀ X, κ * ‖N X - M X‖ ≤ 1 / 9 * ‖X‖

/-- A perturbation of relative size at most 1/9 preserves invertibility. -/
private theorem isUnit_of_small_change {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {M N : E →L[ℂ] E} (u : IsUnit M)
    (bound : IsBoundedBelow M κ) (diff : IsSmallChange N M κ) :
    IsUnit N := by
  have small : ‖Ring.inverse M * (M - N)‖ ≤ 1 / 9 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun X ↦ ?_
    refine (bound _).trans ?_
    rw [← ContinuousLinearMap.mul_apply, ← mul_assoc, Ring.mul_inverse_cancel _ u, one_mul,
      ContinuousLinearMap.sub_apply, norm_sub_rev]
    exact diff X
  have h := u.mul (isUnit_one_sub_of_norm_lt_one (small.trans_lt (by norm_num)))
  rwa [mul_sub, mul_one, ← mul_assoc, Ring.mul_inverse_cancel _ u, one_mul,
    sub_sub_cancel] at h

local notation "H₀" => mon S 0 G
local notation "a" => (1 / (5 * κ))

/-- Integrating the change in conjugation bounds the change in sinc by 1/(9κ). -/
private theorem sinc_change_le (hg : IsHamiltonian G) (hk : 1 ≤ κ)
    (hΔ : ‖Δ‖ ≤ a)
    (n : ℕ) (X : TaylorPolynomial S A) :
    κ * normUpTo n (sincAd (H₀ + Δ) X - sincAd H₀ X) ≤ 1 / 9 * normUpTo n X := by
  let f (v : ℝ) := exp (2 / 5 * v) - 1
  have cf : Continuous f := by unfold f; fun_prop
  have cost : (∫ t in τ₀..τ₁, f (|t| / κ)) ≤ 1 / 9 / κ := by
    refine (integral_quadratic_le hk cf (2 / 5) (12 / 125) (by norm_num) ?_).trans
      (div_le_div_of_nonneg_right (by norm_num) (by positivity))
    intro v hv ht
    unfold f
    linarith only [exp_sub_one_le (v := 2 / 5 * v) (by positivity) (by linarith only [ht])]
  rw [← mul_div_cancel₀ (1 / 9) (by positivity : κ ≠ 0), mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_
    (mul_le_mul_of_nonneg_right cost (norm_nonneg _))) (by positivity)
  rw [sincAd_eq_cellAvg, sincAd_eq_cellAvg,
    cellAvg, cellAvg, neg_div, ← integral_sub ((continuous_conjH _ _).intervalIntegrable ..)
      ((continuous_conjH _ _).intervalIntegrable ..), ← integral_mul_const]
  refine norm_integral_le n ((continuous_conjH _ _).sub (continuous_conjH _ _))
    (by fun_prop) fun t ↦ ?_
  simpa only [show a * |t| + a * |t| = 2 / 5 * (|t| / κ) by ring, f] using
    norm_conj_sub_le hg hΔ n t X

/-- Inverse sinc on the Taylor polynomial costs at most 9κ/8 in every truncated norm. -/
theorem sinc_jet_bound (inv : HasSincInverse G κ) (hg : IsHamiltonian G) (hk : 1 ≤ κ)
    (hΔ : ‖Δ‖ ≤ a) :
    IsUnit (sincAd (H₀ + Δ)) ∧ ∀ (n : ℕ) (X : TaylorPolynomial S A),
      normUpTo n (Ring.inverse (sincAd (H₀ + Δ)) X) ≤ 9 / 8 * κ * normUpTo n X := by
  have bound := norm_le_sinc_mon (S := S) inv
  have diff := sinc_change_le hg hk hΔ
  have u : IsUnit (sincAd (H₀ + Δ)) := by
    refine isUnit_of_small_change (κ := κ) (isUnit_sinc_mon inv) ?_ ?_
    · simpa only [normUpTo, trunc_top] using bound S.k
    · simpa only [normUpTo, trunc_top] using diff S.k
  refine ⟨u, fun n X ↦ ?_⟩
  let Y := Ring.inverse (sincAd (H₀ + Δ)) X
  have total := mul_le_mul_of_nonneg_left
    (normUpTo_le_sub_add n (sincAd H₀ Y) (sincAd (H₀ + Δ) Y)) (by positivity : 0 ≤ κ)
  have eq : sincAd (H₀ + Δ) Y = X := (solve_average u _ _).mpr rfl
  change normUpTo n Y ≤ 9 / 8 * κ * normUpTo n X
  rw [← eq]
  linarith only [bound n Y, total, diff n Y]

end ContinuousEvolutions.JetSeries
end
