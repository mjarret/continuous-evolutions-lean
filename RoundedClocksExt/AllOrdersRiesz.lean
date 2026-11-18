/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersCell
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import UnitaryProducts.Corrector.FrameMultiplier
public import UnitaryProducts.Spectral.Weyl

/-!
# Riesz projections of Hermitian matrices (groundwork for Assumption (R) of resonance.tex)

resonance.tex asserts that under (R) (`H ∈ C²`, simple spectrum) the spectral projections are `C²`. The route is the
Riesz formula `P = (2πi)⁻¹ ∮ (z − H)⁻¹ dz` over a circle that encloses one eigenvalue. This file proves the formula for a
fixed Hermitian matrix (FORKS F35, step (A)).

* `eigProj hA p = U E_pp U*`: the projection onto the `p`-th eigenvector.
* `resolvent_eq_sum`: `(z − A)⁻¹ = Σ_p (z − λ_p)⁻¹ P_p` off the spectrum.
* `circleIntegral_finset_sum`: circle integrals commute with finite sums.
* **`circleIntegral_resolvent`**: `∮_{|z−c|=r} (z − A)⁻¹ dz = Σ_p [|λ_p − c| < r] 2πi P_p` when no eigenvalue lies on the
  circle.
* `contDiff_parametric_integral_of_contDiff`: a `C^n` integrand on `E × ℝ` gives a `C^n` parametric interval integral.
* **`contDiffAt_riesz`** (step (B)): for `H ∈ C^n(ℝ)` and a circle off the spectrum of `H(s₀)`, the Riesz integral
  `s ↦ ∮ (z − H(s))⁻¹ dz` is `C^n` at `s₀` (tube lemma, and a bump reparametrization `ρ` that is the identity near `s₀`
  and keeps `H(ρ(s))` near `H(s₀)`, which makes the integrand globally `C^n`).
* `isUnit_smul_one_sub_iff`: `z − A` is invertible iff `z` is not an eigenvalue.
* **`contDiffAt_spectralProj`**: for Hermitian `H ∈ C^n(ℝ)`, the spectral projection
  `Σ_{|λ_p(s) − c| < r} P_p(s)` onto the eigenvalues inside a circle that avoids the spectrum of `H(s₀)` is `C^n` at
  `s₀`.
* **`contDiffAt_eigProj`** (step (C)): with simple spectrum at `s₀`, every eigenprojection `P_i(s)` (Mathlib's index `i`,
  which Weyl's inequality tracks continuously, `abs_eigenvalues_sub_le`) is `C^n` at `s₀`.
* `eigenvalue_eq_trace`, **`contDiffAt_eigenvalue`**: `λ_i = tr(H P_i)` is `C^n` at `s₀`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real Matrix Metric MeasureTheory Filter
open UnitaryProducts

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The spectral projection onto the `p`-th eigenvector of a Hermitian matrix: `U E_pp U*`. -/
def eigProj {A : 𝕄} (hA : A.IsHermitian) (p : Fin d) : 𝕄 :=
  (hA.eigenvectorUnitary : 𝕄) * single p p 1 * star (hA.eigenvectorUnitary : 𝕄)

theorem diagonal_eq_sum_single (c : Fin d → ℂ) : diagonal c = ∑ p, c p • (single p p 1 : 𝕄) := by
  rw [← sum_single_eq_diagonal]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [smul_single, smul_eq_mul, mul_one]

/-- **The resolvent of a Hermitian matrix**: `(z − A)⁻¹ = U diag((z − λ_p)⁻¹) U*` off the spectrum. -/
theorem resolvent_eq_diagonal {A : 𝕄} (hA : A.IsHermitian) {z : ℂ}
    (hz : ∀ p, z ≠ (hA.eigenvalues p : ℂ)) :
    Ring.inverse (z • (1 : 𝕄) - A) = (hA.eigenvectorUnitary : 𝕄) *
      diagonal (fun p ↦ (z - (hA.eigenvalues p : ℂ))⁻¹) * star (hA.eigenvectorUnitary : 𝕄) := by
  set U : 𝕄 := (hA.eigenvectorUnitary : 𝕄) with hU
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hA' := eigen_decomp_of_isHermitian hA
  rw [← hU] at hA'
  have hM : z • (1 : 𝕄) - A = U * diagonal (fun p ↦ z - (hA.eigenvalues p : ℂ)) * star U := by
    have e : diagonal (fun p ↦ z - (hA.eigenvalues p : ℂ)) =
        z • (1 : 𝕄) - diagonal (fun p ↦ (hA.eigenvalues p : ℂ)) := by
      rw [smul_one_eq_diagonal, diagonal_sub]
    rw [e, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU', ← hA']
  rw [← nonsing_inv_eq_ringInverse]
  apply inv_eq_right_inv
  rw [hM]
  calc U * diagonal (fun p ↦ z - (hA.eigenvalues p : ℂ)) * star U *
        (U * diagonal (fun p ↦ (z - (hA.eigenvalues p : ℂ))⁻¹) * star U)
      = U * (diagonal (fun p ↦ z - (hA.eigenvalues p : ℂ)) * (star U * U) *
          diagonal (fun p ↦ (z - (hA.eigenvalues p : ℂ))⁻¹)) * star U := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [hUU, Matrix.mul_one, diagonal_mul_diagonal]
        have : (fun p ↦ (z - (hA.eigenvalues p : ℂ)) * (z - (hA.eigenvalues p : ℂ))⁻¹) = fun _ ↦ 1 :=
          funext fun p ↦ mul_inv_cancel₀ (sub_ne_zero.mpr (hz p))
        rw [this, diagonal_one, Matrix.mul_one, hUU']

/-- **The resolvent as a sum over the eigenprojections**: `(z − A)⁻¹ = Σ_p (z − λ_p)⁻¹ P_p`. -/
theorem resolvent_eq_sum {A : 𝕄} (hA : A.IsHermitian) {z : ℂ} (hz : ∀ p, z ≠ (hA.eigenvalues p : ℂ)) :
    Ring.inverse (z • (1 : 𝕄) - A) = ∑ p, (z - (hA.eigenvalues p : ℂ))⁻¹ • eigProj hA p := by
  rw [resolvent_eq_diagonal hA hz, diagonal_eq_sum_single, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [eigProj, Matrix.mul_smul, Matrix.smul_mul]

/-- Circle integrals commute with finite sums. -/
theorem circleIntegral_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} (s : Finset ι) {f : ι → ℂ → E} {c : ℂ} {R : ℝ}
    (hf : ∀ i ∈ s, CircleIntegrable (f i) c R) :
    (∮ z in C(c, R), ∑ i ∈ s, f i z) = ∑ i ∈ s, ∮ z in C(c, R), f i z := by
  simp only [circleIntegral, Finset.smul_sum]
  exact intervalIntegral.integral_finset_sum fun i hi ↦ (hf i hi).out

/-- `∮_{|z−c|=r} (z − w)⁻¹ dz` is `2πi` inside the circle and `0` outside. -/
theorem circleIntegral_sub_inv_ite {c w : ℂ} {r : ℝ} (hr : 0 < r) (hw : dist w c ≠ r) :
    (∮ z in C(c, r), (z - w)⁻¹) = if dist w c < r then 2 * π * I else 0 := by
  split_ifs with h
  · exact circleIntegral.integral_sub_inv_of_mem_ball (mem_ball.mpr h)
  · have hout : r < dist w c := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hw)
    have hne : ∀ z ∈ closedBall c r, z - w ≠ 0 := fun z hz ↦ by
      intro h0
      rw [sub_eq_zero] at h0
      rw [h0, mem_closedBall] at hz
      linarith
    refine circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le countable_empty
      ((continuousOn_id.sub continuousOn_const).inv₀ hne) fun z hz ↦ ?_
    exact ((differentiableAt_id.sub (differentiableAt_const w)).inv
      (hne z (ball_subset_closedBall hz.1)))

/-- **The Riesz formula for a Hermitian matrix.** If no eigenvalue of `A` lies on the circle `|z − c| = r`, then
`∮_{|z−c|=r} (z − A)⁻¹ dz = Σ_p [|λ_p − c| < r] 2πi P_p`: `(2πi)⁻¹` times the integral is the spectral projection onto
the eigenvalues inside the circle. -/
theorem circleIntegral_resolvent {A : 𝕄} (hA : A.IsHermitian) (c : ℂ) {r : ℝ} (hr : 0 < r)
    (hoff : ∀ p, dist (hA.eigenvalues p : ℂ) c ≠ r) :
    (∮ z in C(c, r), Ring.inverse (z • (1 : 𝕄) - A)) =
      ∑ p, (if dist (hA.eigenvalues p : ℂ) c < r then 2 * π * I else 0) • eigProj hA p := by
  have hsph : ∀ z ∈ sphere c r, ∀ p, z ≠ (hA.eigenvalues p : ℂ) := fun z hz p h ↦ by
    rw [mem_sphere, h] at hz
    exact hoff p hz
  rw [circleIntegral.integral_congr hr.le fun z hz ↦ resolvent_eq_sum hA (hsph z hz)]
  rw [circleIntegral_finset_sum]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [circleIntegral.integral_smul_const, circleIntegral_sub_inv_ite hr (hoff p)]
  · intro p _
    refine ContinuousOn.circleIntegrable hr.le ?_
    refine ContinuousOn.smul ?_ continuousOn_const
    exact (continuousOn_id.sub continuousOn_const).inv₀ fun z hz h0 ↦
      hsph z hz p (sub_eq_zero.mp h0)

/-! ## Step (B): smoothness of the Riesz integral -/

section Parametric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Differentiation under the integral sign for a `C¹` integrand. -/
theorem hasFDerivAt_parametric_integral_one {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : E × ℝ → F} (hG : ContDiff ℝ 1 G) (a b : ℝ) (x₀ : E) :
    HasFDerivAt (fun x ↦ ∫ t in a..b, G (x, t))
      (∫ t in a..b, (fderiv ℝ G (x₀, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x₀ := by
  have hd : ∀ x t, HasFDerivAt (fun x ↦ G (x, t))
      ((fderiv ℝ G (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x := fun x t ↦
    ((hG.differentiable (by simp)) (x, t)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t)
  have hF' : Continuous (fun p : E × ℝ ↦ (fderiv ℝ G p).comp (ContinuousLinearMap.inl ℝ E ℝ)) :=
    (hG.continuous_fderiv (by simp)).clm_comp continuous_const
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x₀ 1).prod isCompact_uIcc).exists_bound_of_continuousOn
    hF'.continuousOn
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (F := fun x t ↦ G (x, t))
    (F' := fun x t ↦ (fderiv ℝ G (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ))
    (bound := fun _ ↦ C) (s := Metric.ball x₀ 1) (Metric.ball_mem_nhds x₀ one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun x ↦
      (hG.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (hG.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  · exact (hF'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t ht x hx ↦
      hC (x, t) (Set.mk_mem_prod (Metric.ball_subset_closedBall hx) (Set.uIoc_subset_uIcc ht))
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall fun t _ x _ ↦ hd x t

/-- **Smoothness of parametric integrals, finite order.** A `C^n` integrand on `E × ℝ` integrated over a fixed
interval gives a `C^n` function of the parameter. -/
theorem contDiff_parametric_integral_of_contDiff :
    ∀ (n : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {G : E × ℝ → F}, ContDiff ℝ n G → ∀ a b : ℝ, ContDiff ℝ n (fun x ↦ ∫ t in a..b, G (x, t)) := by
  intro n
  induction n with
  | zero =>
    intro F _ _ _ G hG a b
    exact contDiff_zero.2 (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x t ↦ G (x, t)) hG.continuous a b)
  | succ n ih =>
    intro F _ _ _ G hG a b
    have hG1 : ContDiff ℝ 1 G := hG.of_le (by exact_mod_cast (by omega : 1 ≤ n + 1))
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv] at hG ⊢
    refine ⟨fun x ↦ (hasFDerivAt_parametric_integral_one hG1 a b x).differentiableAt, ?_, ?_⟩
    · intro h; exact absurd h (by simp)
    · have hfd : fderiv ℝ (fun x ↦ ∫ t in a..b, G (x, t)) =
          fun x ↦ ∫ t in a..b, (fderiv ℝ G (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ) :=
        funext fun x ↦ (hasFDerivAt_parametric_integral_one hG1 a b x).fderiv
      rw [hfd]
      exact ih (G := fun p ↦ (fderiv ℝ G p).comp (ContinuousLinearMap.inl ℝ E ℝ))
        (hG.2.2.clm_comp contDiff_const) a b

end Parametric

/-- **The Riesz integral is smooth (step (B)).** If `H ∈ C^n(ℝ)` and `z − H(s₀)` is invertible on the circle
`|z − c| = r`, then `s ↦ ∮_{|z−c|=r} (z − H(s))⁻¹ dz` is `C^n` at `s₀`. -/
theorem contDiffAt_riesz {H : ℝ → 𝕄} {n : ℕ} (hH : ContDiff ℝ n H) {s0 : ℝ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hunit : ∀ z ∈ sphere c r, IsUnit (z • (1 : 𝕄) - H s0)) :
    ContDiffAt ℝ n (fun s ↦ ∮ z in C(c, r), Ring.inverse (z • (1 : 𝕄) - H s)) s0 := by
  -- the circle stays off the spectrum near `s₀` (tube lemma)
  have hev : ∀ᶠ s in 𝓝 s0, ∀ z ∈ sphere c r, IsUnit (z • (1 : 𝕄) - H s) := by
    refine (isCompact_sphere c r).eventually_forall_of_forall_eventually fun z hz ↦ ?_
    have hcont : Continuous fun p : ℝ × ℂ ↦ p.2 • (1 : 𝕄) - H p.1 :=
      (continuous_snd.smul continuous_const).sub (hH.continuous.comp continuous_fst)
    exact (hcont.continuousAt (x := (s0, z))).eventually_mem (Units.isOpen.mem_nhds
      (show (s0, z).2 • (1 : 𝕄) - H (s0, z).1 ∈ {x : 𝕄 | IsUnit x} from hunit z hz))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  -- a reparametrization that is the identity near `s₀` and stays within `δ` of `s₀`
  obtain ⟨χ, hχi, hχo⟩ : ∃ χ : ContDiffBump (0 : ℝ), χ.rIn = δ / 2 ∧ χ.rOut = δ :=
    ⟨⟨δ / 2, δ, by positivity, by linarith⟩, rfl, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ → ℝ, ρ = fun s ↦ s0 + χ (s - s0) * (s - s0) := ⟨_, rfl⟩
  have hρsm : ContDiff ℝ n ρ := by
    rw [hρ]
    exact contDiff_const.add ((χ.contDiff.comp (contDiff_id.sub contDiff_const)).mul
      (contDiff_id.sub contDiff_const))
  have hρin : ∀ s, dist (ρ s) s0 < δ := by
    intro s
    rw [hρ, Real.dist_eq, add_sub_cancel_left]
    by_cases hs : |s - s0| < δ
    · rw [abs_mul, abs_of_nonneg χ.nonneg]
      calc χ (s - s0) * |s - s0| ≤ 1 * |s - s0| := mul_le_mul_of_nonneg_right χ.le_one (abs_nonneg _)
        _ < δ := by linarith
    · rw [χ.zero_of_le_dist (by rw [hχo, Real.dist_eq, sub_zero]; exact not_lt.mp hs), zero_mul,
        abs_zero]
      exact hδ
  have hρeq : ∀ᶠ s in 𝓝 s0, ρ s = s := by
    filter_upwards [Metric.ball_mem_nhds s0 (by positivity : (0 : ℝ) < δ / 2)] with s hs
    have hmem : s - s0 ∈ closedBall (0 : ℝ) χ.rIn := by
      rw [hχi, mem_closedBall, Real.dist_eq, sub_zero]
      rw [mem_ball, Real.dist_eq] at hs
      exact hs.le
    rw [hρ]
    simp only
    rw [χ.one_of_mem_closedBall hmem, one_mul]
    ring
  -- the reparametrized integrand is globally `C^n`
  have hunitρ : ∀ p : ℝ × ℝ, IsUnit (circleMap c r p.2 • (1 : 𝕄) - H (ρ p.1)) := fun p ↦
    hball (hρin p.1) _ (circleMap_mem_sphere c hr.le p.2)
  have hM : ContDiff ℝ n (fun p : ℝ × ℝ ↦ circleMap c r p.2 • (1 : 𝕄) - H (ρ p.1)) :=
    (((contDiff_circleMap c r).comp contDiff_snd).smul contDiff_const).sub
      (hH.comp (hρsm.comp contDiff_fst))
  have hinv : ContDiff ℝ n (fun p : ℝ × ℝ ↦ Ring.inverse (circleMap c r p.2 • (1 : 𝕄) - H (ρ p.1))) :=
    contDiff_iff_contDiffAt.mpr fun p ↦
      ContDiffAt.comp (g := (Ring.inverse : 𝕄 → 𝕄)) p
        (contDiffAt_ringInverse (𝕜 := ℝ) (R := 𝕄) (n := n) (hunitρ p).unit) hM.contDiffAt
  have hd : ContDiff ℝ n (fun p : ℝ × ℝ ↦ deriv (circleMap c r) p.2) := by
    simp only [deriv_circleMap]
    exact ((contDiff_circleMap 0 r).comp contDiff_snd).mul contDiff_const
  have hint := contDiff_parametric_integral_of_contDiff n (hd.smul hinv) 0 (2 * π)
  refine hint.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hρeq] with s hs
  show (∮ z in C(c, r), Ring.inverse (z • (1 : 𝕄) - H s)) = ∫ θ in (0:ℝ)..2 * π,
    deriv (circleMap c r) θ • Ring.inverse (circleMap c r θ • (1 : 𝕄) - H (ρ s))
  rw [hs]
  rfl

/-- `z − A` is invertible iff `z` is not an eigenvalue of the Hermitian matrix `A`. -/
theorem isUnit_smul_one_sub_iff {A : 𝕄} (hA : A.IsHermitian) (z : ℂ) :
    IsUnit (z • (1 : 𝕄) - A) ↔ ∀ p, z ≠ (hA.eigenvalues p : ℂ) := by
  set U : 𝕄 := (hA.eigenvectorUnitary : 𝕄) with hU
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hA' := eigen_decomp_of_isHermitian hA
  rw [← hU] at hA'
  have hM : z • (1 : 𝕄) - A = U * diagonal (fun p ↦ z - (hA.eigenvalues p : ℂ)) * star U := by
    have e : diagonal (fun p ↦ z - (hA.eigenvalues p : ℂ)) =
        z • (1 : 𝕄) - diagonal (fun p ↦ (hA.eigenvalues p : ℂ)) := by
      rw [smul_one_eq_diagonal, diagonal_sub]
    rw [e, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU', ← hA']
  have hdetU : det (star U) * det U = 1 := by rw [← det_mul, hUU, det_one]
  rw [hM, isUnit_iff_isUnit_det, det_mul, det_mul, det_diagonal, isUnit_iff_ne_zero]
  constructor
  · intro h p hp
    apply h
    rw [Finset.prod_eq_zero (Finset.mem_univ p) (by rw [hp, sub_self])]
    simp
  · intro h h0
    have hprod : ∏ p, (z - (hA.eigenvalues p : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p _ ↦ sub_ne_zero.mpr (h p)
    have : det U * (∏ p, (z - (hA.eigenvalues p : ℂ))) * det (star U) =
        (det (star U) * det U) * ∏ p, (z - (hA.eigenvalues p : ℂ)) := by ring
    rw [this, hdetU, one_mul] at h0
    exact hprod h0

/-- **The spectral projections of a smooth Hermitian family are smooth (Riesz).** For Hermitian `H ∈ C^n(ℝ)` and a
circle `|z − c| = r` containing no eigenvalue of `H(s₀)`, the spectral projection `Σ_{|λ_p(s) − c| < r} P_p(s)` of
`H(s)` onto its eigenvalues inside the circle is `C^n` at `s₀`. -/
theorem contDiffAt_spectralProj {H : ℝ → 𝕄} {n : ℕ} (hH : ContDiff ℝ n H) (hHh : ∀ s, (H s).IsHermitian)
    {s0 : ℝ} {c : ℂ} {r : ℝ} (hr : 0 < r) (hoff : ∀ p, dist ((hHh s0).eigenvalues p : ℂ) c ≠ r) :
    ContDiffAt ℝ n (fun s ↦ ∑ p, (if dist ((hHh s).eigenvalues p : ℂ) c < r then (1 : ℂ) else 0) •
      eigProj (hHh s) p) s0 := by
  have hunit : ∀ z ∈ sphere c r, IsUnit (z • (1 : 𝕄) - H s0) := fun z hz ↦
    (isUnit_smul_one_sub_iff (hHh s0) z).mpr fun p hp ↦ by
      rw [mem_sphere, hp] at hz
      exact hoff p hz
  have hR := (contDiffAt_riesz hH hr hunit).const_smul ((2 * π * I : ℂ)⁻¹)
  refine hR.congr_of_eventuallyEq ?_
  -- near `s₀` the circle still avoids the spectrum
  have hev : ∀ᶠ s in 𝓝 s0, ∀ z ∈ sphere c r, IsUnit (z • (1 : 𝕄) - H s) := by
    refine (isCompact_sphere c r).eventually_forall_of_forall_eventually fun z hz ↦ ?_
    have hcont : Continuous fun p : ℝ × ℂ ↦ p.2 • (1 : 𝕄) - H p.1 :=
      (continuous_snd.smul continuous_const).sub (hH.continuous.comp continuous_fst)
    exact (hcont.continuousAt (x := (s0, z))).eventually_mem (Units.isOpen.mem_nhds
      (show (s0, z).2 • (1 : 𝕄) - H (s0, z).1 ∈ {x : 𝕄 | IsUnit x} from hunit z hz))
  filter_upwards [hev] with s hs
  have hoffs : ∀ p, dist ((hHh s).eigenvalues p : ℂ) c ≠ r := fun p h ↦ by
    have hz : ((hHh s).eigenvalues p : ℂ) ∈ sphere c r := mem_sphere.mpr h
    exact ((isUnit_smul_one_sub_iff (hHh s) _).mp (hs _ hz)) p rfl
  show ∑ p, _ = (2 * π * I : ℂ)⁻¹ • ∮ z in C(c, r), Ring.inverse (z • (1 : 𝕄) - H s)
  rw [circleIntegral_resolvent (hHh s) c hr hoffs, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [smul_smul]
  congr 1
  have h2π : (2 * π * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  split_ifs
  · exact (inv_mul_cancel₀ h2π).symm
  · simp

/-- `λ_i = tr(A P_i)`. -/
theorem eigenvalue_eq_trace {A : 𝕄} (hA : A.IsHermitian) (i : Fin d) :
    ((hA.eigenvalues i : ℝ) : ℂ) = trace (A * eigProj hA i) := by
  have h := (Killing.Resolution.ofHermitian hA).H_mul_P i
  rw [Killing.Resolution.ofHermitian_H] at h
  rw [show eigProj hA i = (Killing.Resolution.ofHermitian hA).P i from rfl, h, trace_smul,
    Killing.Resolution.ofHermitian_P, trace_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul,
    trace_single_eq_same, smul_eq_mul, mul_one]
  rfl

/-- **The eigenprojections of a smooth Hermitian family with simple spectrum are smooth (step (C)).** If `H ∈ C^n(ℝ)`
is Hermitian and `H(s₀)` has simple spectrum, then `s ↦ P_i(s)` is `C^n` at `s₀` for every Mathlib index `i`. -/
theorem contDiffAt_eigProj {H : ℝ → 𝕄} {n : ℕ} (hH : ContDiff ℝ n H) (hHh : ∀ s, (H s).IsHermitian)
    {s0 : ℝ} (hsimple : ∀ p q, p ≠ q → (hHh s0).eigenvalues p ≠ (hHh s0).eigenvalues q) (i : Fin d) :
    ContDiffAt ℝ n (fun s ↦ eigProj (hHh s) i) s0 := by
  set lam := (hHh s0).eigenvalues with hlam
  -- half the smallest gap at `λ_i(s₀)`
  obtain ⟨r, hr, hgap⟩ : ∃ r : ℝ, 0 < r ∧ ∀ q, q ≠ i → 2 * r ≤ |lam q - lam i| := by
    by_cases hne : (Finset.univ.filter (· ≠ i)).Nonempty
    · obtain ⟨q0, hq0, hmin⟩ := Finset.exists_min_image _ (fun q ↦ |lam q - lam i|) hne
      have hq0i : q0 ≠ i := (Finset.mem_filter.mp hq0).2
      refine ⟨|lam q0 - lam i| / 2, by
        have := abs_pos.mpr (sub_ne_zero.mpr (hsimple q0 i hq0i)); positivity, fun q hq ↦ ?_⟩
      have := hmin q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩)
      linarith
    · refine ⟨1, one_pos, fun q hq ↦ absurd ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩⟩ hne⟩
  have hdist : ∀ (x y : ℝ), dist (x : ℂ) (y : ℂ) = |x - y| := fun x y ↦ by
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hoff : ∀ q, dist (((hHh s0).eigenvalues q : ℝ) : ℂ) ((lam i : ℝ) : ℂ) ≠ r := by
    intro q h
    rw [hdist] at h
    by_cases hq : q = i
    · rw [hq, sub_self, abs_zero] at h
      exact hr.ne h
    · have := hgap q hq
      rw [← hlam] at h
      linarith
  have hP := contDiffAt_spectralProj hH hHh (c := ((lam i : ℝ) : ℂ)) hr hoff
  refine hP.congr_of_eventuallyEq ?_
  have hcont : ∀ᶠ s in 𝓝 s0, ‖H s - H s0‖ < r / 2 := by
    have h := (hH.continuous.tendsto s0).eventually (Metric.ball_mem_nhds (H s0) (by positivity : 0 < r / 2))
    filter_upwards [h] with s hs
    rwa [dist_eq_norm] at hs
  filter_upwards [hcont] with s hs
  show eigProj (hHh s) i = ∑ p, _
  have hW : ∀ q, |(hHh s).eigenvalues q - lam q| < r / 2 := fun q ↦
    (abs_eigenvalues_sub_le (hHh s) (hHh s0) q).trans_lt hs
  rw [Finset.sum_eq_single i]
  · rw [if_pos, one_smul]
    rw [hdist]
    have := hW i
    linarith
  · intro q _ hq
    rw [if_neg, zero_smul]
    rw [hdist, not_lt]
    have h1 := hW q
    have h2 := hgap q hq
    have h3 : |lam q - lam i| ≤ |(hHh s).eigenvalues q - lam i| + |(hHh s).eigenvalues q - lam q| := by
      calc |lam q - lam i| = |((hHh s).eigenvalues q - lam i) - ((hHh s).eigenvalues q - lam q)| := by
            ring_nf
        _ ≤ _ := abs_sub _ _
    linarith
  · intro h; exact absurd (Finset.mem_univ i) h

/-- **The eigenvalues of a smooth Hermitian family with simple spectrum are smooth.** -/
theorem contDiffAt_eigenvalue {H : ℝ → 𝕄} {n : ℕ} (hH : ContDiff ℝ n H) (hHh : ∀ s, (H s).IsHermitian)
    {s0 : ℝ} (hsimple : ∀ p q, p ≠ q → (hHh s0).eigenvalues p ≠ (hHh s0).eigenvalues q) (i : Fin d) :
    ContDiffAt ℝ n (fun s ↦ (hHh s).eigenvalues i) s0 := by
  have hP := contDiffAt_eigProj hH hHh hsimple i
  have hM : ContDiffAt ℝ n (fun s ↦ H s * eigProj (hHh s) i) s0 := hH.contDiffAt.mul hP
  have htr : ContDiffAt ℝ n (fun s ↦ ∑ k, (H s * eigProj (hHh s) i) k k) s0 :=
    ContDiffAt.sum fun k _ ↦ ((entryCLM k k).restrictScalars ℝ).contDiff.contDiffAt.comp s0 hM
  have hre := Complex.reCLM.contDiff.contDiffAt.comp s0 htr
  refine hre.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  show (hHh s).eigenvalues i = Complex.re (∑ k, (H s * eigProj (hHh s) i) k k)
  have h : (((hHh s).eigenvalues i : ℝ) : ℂ) = ∑ k, (H s * eigProj (hHh s) i) k k := by
    rw [eigenvalue_eq_trace (hHh s) i]; rfl
  rw [← h, Complex.ofReal_re]

end RoundedClocksExt
