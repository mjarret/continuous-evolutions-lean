/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersCorDatReduce
public import RoundedClocksExt.AllOrdersClosedForms
public import UnitaryProducts.Corrector.FrameOperator
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Order.Interval.Set.Infinite

/-!
# Tuned durations (item (11)): the setting of samples.tex, Sections 3–5, and the drift numbers

The setting of Theorem `thm:drift` of samples.tex: a Hamiltonian with simple spectrum on `[0, 1]`, carried by explicit
eigenvalue functions and rank-one eigenprojectors (`SimpleSpectrum`); an endpoint-flat reparametrization `φ`
(`EndpointFlat`); the reparametrized Hamiltonian `H_φ = φ' · H ∘ φ` (`Hphi`); the tuned clock `V_{φ,χ}(T)` (`tunedClock`);
the drift numbers `ω_p` of (eq:b) (`drift`); and the standing hypotheses (`DriftHyp`).

Proved here:
* `frameMult_neg` (the multiplier `𝒩` is even) and `continuousOn_frameMult` (continuous on `(-2π, 2π)`, from the
  library's `hasDerivAt_frameBound`);
* `EndpointFlat.deriv_nonneg`, `EndpointFlat.mapsTo` (`φ` maps `[0, 1]` into itself);
* `drift_integrand_continuousOn` (the integrand of `ω_p` is continuous on `[0, 1]`);
* `drift_sum` (`Σ_p ω_p = ∫ χ φ' tr H ∘ φ`: the second-order terms cancel in pairs) and `drift_eq` (`ω_p` is affine in
  `χ`: `ω_p(χ) = ∫ φ' χ λ_p ∘ φ + ω_p(0)`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}

/-- Simple spectrum on `[0, 1]`: eigenvalue functions, strictly increasing in the level index, and rank-one
orthogonal eigenprojectors that resolve the identity. -/
structure SimpleSpectrum (H : ℝ → Matrix (Fin d) (Fin d) ℂ) where
  lam : Fin d → ℝ → ℝ
  P : Fin d → ℝ → Matrix (Fin d) (Fin d) ℂ
  lam_strictMono : ∀ s ∈ Icc (0 : ℝ) 1, StrictMono fun p ↦ lam p s
  decomp : ∀ s ∈ Icc (0 : ℝ) 1, H s = ∑ p, ((lam p s : ℝ) : ℂ) • P p s
  mul_proj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, P p s * P q s = if p = q then P p s else 0
  proj_herm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, (P p s).IsHermitian
  trace_proj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, (P p s).trace = 1
  sum_proj : ∀ s ∈ Icc (0 : ℝ) 1, ∑ p, P p s = 1
  lam_contDiff : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1)
  P_contDiff : ∀ p, ContDiffOn ℝ ∞ (P p) (Icc 0 1)

section

variable {H : ℝ → Matrix (Fin d) (Fin d) ℂ}

/-- `S` at a time `u ∈ [0, 1]`, as a resolution of `H u`. -/
def SimpleSpectrum.res (S : SimpleSpectrum H) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : Killing.Resolution (Fin d) (Fin d) :=
  ⟨fun p ↦ S.lam p u, fun p ↦ S.P p u, S.mul_proj u hu, S.sum_proj u hu⟩

@[simp] theorem SimpleSpectrum.res_P (S : SimpleSpectrum H) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (p : Fin d) :
    (S.res hu).P p = S.P p u := rfl

@[simp] theorem SimpleSpectrum.res_μ (S : SimpleSpectrum H) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (p : Fin d) :
    (S.res hu).μ p = S.lam p u := rfl

theorem SimpleSpectrum.res_H (S : SimpleSpectrum H) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : (S.res hu).H = H u :=
  (S.decomp u hu).symm

end

/-- Endpoint-flat reparametrization (samples.tex, Section 3.1): smooth, increasing bijection of `[0, 1]`,
`φ' > 0` inside, `φ' = φ'' = 0` at both ends, and `w · max φ' < 2π`. -/
structure EndpointFlat (φ : ℝ → ℝ) (w : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  map_zero : φ 0 = 0
  map_one : φ 1 = 1
  deriv_pos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < deriv φ s
  deriv_zero : deriv φ 0 = 0
  deriv_one : deriv φ 1 = 0
  deriv2_zero : deriv (deriv φ) 0 = 0
  deriv2_one : deriv (deriv φ) 1 = 0
  width : ∀ s ∈ Icc (0 : ℝ) 1, w * deriv φ s < 2 * π

/-- The reparametrized Hamiltonian `H_φ = φ' · H ∘ φ`. -/
def Hphi (H : ℝ → Matrix (Fin d) (Fin d) ℂ) (φ : ℝ → ℝ) (s : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  ((deriv φ s : ℝ) : ℂ) • H (φ s)

/-- The clock `V_{φ,χ}(T)` with ticks at `φ(j/T)` and durations `(1 + χ(j/T)/T²) φ'(j/T)`, `1 ≤ j ≤ T-1`; its end
factors are `1` because `φ'(0) = φ'(1) = 0`. -/
def tunedClock (H : ℝ → Matrix (Fin d) (Fin d) ℂ) (φ χ : ℝ → ℝ) (T : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  orderedProd (T - 1) fun j ↦
    evol ((((1 + χ ((((j : ℕ) + 1 : ℕ) : ℝ) / T) / (T : ℝ) ^ 2) : ℝ) : ℂ) •
      Hphi H φ ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1

/-- The integrand of the drift number `ω_p`. -/
def driftIntegrand (H : ℝ → Matrix (Fin d) (Fin d) ℂ) (S : SimpleSpectrum H) (φ χ : ℝ → ℝ) (p : Fin d) (s : ℝ) : ℝ :=
  deriv φ s * (χ s * S.lam p (φ s) - deriv φ s ^ 2 *
    ∑ q ∈ Finset.univ.erase p,
      frameMult (deriv φ s * (S.lam p (φ s) - S.lam q (φ s))) *
        (S.P p (φ s) * deriv H (φ s) * S.P q (φ s) * deriv H (φ s)).trace.re /
          (S.lam p (φ s) - S.lam q (φ s)))

/-- The drift numbers `ω_p` of (eq:b). -/
def drift (H : ℝ → Matrix (Fin d) (Fin d) ℂ) (S : SimpleSpectrum H) (φ χ : ℝ → ℝ) (p : Fin d) : ℝ :=
  ∫ s in (0 : ℝ)..1, driftIntegrand H S φ χ p s

/-- Standing hypotheses of Theorem `thm:drift`, bundled. -/
structure DriftHyp (H : ℝ → Matrix (Fin d) (Fin d) ℂ) (S : SimpleSpectrum H) (φ χ : ℝ → ℝ) (w : ℝ) : Prop where
  herm : ∀ s, (H s).IsHermitian
  smooth : ContDiff ℝ ∞ H
  w_lt : w < 2 * π
  width : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, |S.lam p s - S.lam q s| ≤ w
  flat : EndpointFlat φ w
  chi_smooth : ContDiff ℝ ∞ χ

/-! ## The multiplier `𝒩` -/

/-- `𝒩` is even. -/
theorem frameMult_neg (x : ℝ) : frameMult (-x) = frameMult x := by
  unfold frameMult
  by_cases hx : x = 0
  · simp [hx]
  · rw [if_neg (neg_ne_zero.mpr hx), if_neg hx, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, neg_div,
      Real.cos_neg, Real.sin_neg, div_neg, neg_mul_neg, neg_sq]

/-- `𝒩` is continuous on `(-2π, 2π)`. -/
theorem continuousOn_frameMult : ContinuousOn frameMult (Ioo (-(2 * π)) (2 * π)) := by
  intro x hx
  have hx' : |x| < 2 * π := abs_lt.mpr hx
  refine ContinuousAt.continuousWithinAt ?_
  have hev : frameBound =ᶠ[𝓝 x] frameMult := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact frameBound_abs_eq_frameMult (abs_lt.mpr hy) |>.symm.trans (frameBound_abs y) |>.symm
  exact (hasDerivAt_frameBound hx').continuousAt.congr hev

/-! ## The reparametrization -/

theorem EndpointFlat.deriv_nonneg {φ : ℝ → ℝ} {w : ℝ} (h : EndpointFlat φ w) :
    ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ deriv φ s := by
  intro s hs
  rcases eq_or_lt_of_le hs.1 with h0 | h0
  · rw [← h0, h.deriv_zero]
  rcases eq_or_lt_of_le hs.2 with h1 | h1
  · rw [h1, h.deriv_one]
  exact (h.deriv_pos s ⟨h0, h1⟩).le

theorem EndpointFlat.monotoneOn {φ : ℝ → ℝ} {w : ℝ} (h : EndpointFlat φ w) : MonotoneOn φ (Icc 0 1) := by
  have hd : Differentiable ℝ φ := h.smooth.differentiable (by simp)
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hd.continuous.continuousOn hd.differentiableOn ?_
  intro s hs
  rw [interior_Icc] at hs
  exact (h.deriv_pos s hs).le

/-- `φ` maps `[0, 1]` into itself. -/
theorem EndpointFlat.mapsTo {φ : ℝ → ℝ} {w : ℝ} (h : EndpointFlat φ w) : MapsTo φ (Icc 0 1) (Icc 0 1) := by
  intro s hs
  have h0 := h.monotoneOn (left_mem_Icc.mpr zero_le_one) hs hs.1
  have h1 := h.monotoneOn hs (right_mem_Icc.mpr zero_le_one) hs.2
  rw [h.map_zero] at h0
  rw [h.map_one] at h1
  exact ⟨h0, h1⟩

theorem EndpointFlat.continuous_deriv {φ : ℝ → ℝ} {w : ℝ} (h : EndpointFlat φ w) : Continuous (deriv φ) :=
  h.smooth.continuous_deriv (by simp)

/-! ## The drift numbers -/

section Drift

variable {H : ℝ → Matrix (Fin d) (Fin d) ℂ} {S : SimpleSpectrum H} {φ χ : ℝ → ℝ} {w : ℝ}

theorem SimpleSpectrum.continuousOn_lam_comp (S : SimpleSpectrum H) {φ : ℝ → ℝ} {w : ℝ} (hφ : EndpointFlat φ w)
    (p : Fin d) : ContinuousOn (fun s ↦ S.lam p (φ s)) (Icc 0 1) :=
  (S.lam_contDiff p).continuousOn.comp hφ.smooth.continuous.continuousOn hφ.mapsTo

theorem SimpleSpectrum.continuousOn_P_comp (S : SimpleSpectrum H) {φ : ℝ → ℝ} {w : ℝ} (hφ : EndpointFlat φ w)
    (p : Fin d) : ContinuousOn (fun s ↦ S.P p (φ s)) (Icc 0 1) :=
  (S.P_contDiff p).continuousOn.comp hφ.smooth.continuous.continuousOn hφ.mapsTo

/-- The level spacings stay in the window of `𝒩`: `|φ'(s) (λ_p − λ_q)(φ(s))| < 2π`. -/
theorem abs_deriv_mul_gap_lt (h : DriftHyp H S φ χ w) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (p q : Fin d) :
    |deriv φ s * (S.lam p (φ s) - S.lam q (φ s))| < 2 * π := by
  have h0 := h.flat.deriv_nonneg s hs
  rw [abs_mul, abs_of_nonneg h0]
  calc deriv φ s * |S.lam p (φ s) - S.lam q (φ s)| ≤ deriv φ s * w :=
        mul_le_mul_of_nonneg_left (h.width (φ s) (h.flat.mapsTo hs) p q) h0
    _ = w * deriv φ s := mul_comm _ _
    _ < 2 * π := h.flat.width s hs

theorem drift_integrand_continuousOn (h : DriftHyp H S φ χ w) (p : Fin d) :
    ContinuousOn (driftIntegrand H S φ χ p) (Icc 0 1) := by
  have hφ' := h.flat.continuous_deriv.continuousOn (s := Icc (0 : ℝ) 1)
  have hχ := h.chi_smooth.continuous.continuousOn (s := Icc (0 : ℝ) 1)
  have hH' : Continuous (deriv H) := h.smooth.continuous_deriv (by simp)
  have hH'φ : ContinuousOn (fun s ↦ deriv H (φ s)) (Icc 0 1) :=
    (hH'.comp h.flat.smooth.continuous).continuousOn
  have hl := S.continuousOn_lam_comp h.flat
  have hP := S.continuousOn_P_comp h.flat
  unfold driftIntegrand
  refine hφ'.mul ((hχ.mul (hl p)).sub (( hφ'.pow 2).mul ?_))
  refine continuousOn_finset_sum _ fun q hq ↦ ?_
  have hpq : p ≠ q := (Finset.ne_of_mem_erase hq).symm
  refine ContinuousOn.div ?_ ((hl p).sub (hl q)) fun s hs ↦ ?_
  · refine ContinuousOn.mul ?_ ?_
    · refine continuousOn_frameMult.comp (hφ'.mul ((hl p).sub (hl q))) fun s hs ↦ ?_
      exact abs_lt.mp (abs_deriv_mul_gap_lt h hs p q)
    · refine Complex.continuous_re.comp_continuousOn ?_
      exact continuous_id.matrix_trace.comp_continuousOn ((((hP p).mul hH'φ).mul (hP q)).mul hH'φ)
  · rcases lt_or_gt_of_ne hpq with hlt | hlt
    · exact (sub_neg.mpr (S.lam_strictMono (φ s) (h.flat.mapsTo hs) hlt)).ne
    · exact (sub_pos.mpr (S.lam_strictMono (φ s) (h.flat.mapsTo hs) hlt)).ne'

theorem drift_integrand_intervalIntegrable (h : DriftHyp H S φ χ w) (p : Fin d) :
    IntervalIntegrable (driftIntegrand H S φ χ p) volume 0 1 :=
  (drift_integrand_continuousOn h p).intervalIntegrable_of_Icc zero_le_one

/-- The second-order terms cancel in pairs: `𝒩` is even, `tr (P_p H' P_q H')` is symmetric and the denominator is
antisymmetric in `(p, q)`. -/
theorem sum_second_order_eq_zero (S : SimpleSpectrum H) (a : ℝ) (s : ℝ) :
    ∑ p, ∑ q ∈ Finset.univ.erase p,
      frameMult (a * (S.lam p s - S.lam q s)) *
        (S.P p s * deriv H s * S.P q s * deriv H s).trace.re / (S.lam p s - S.lam q s) = 0 := by
  set f : Fin d → Fin d → ℝ := fun p q ↦ frameMult (a * (S.lam p s - S.lam q s)) *
    (S.P p s * deriv H s * S.P q s * deriv H s).trace.re / (S.lam p s - S.lam q s) with hf
  have hdiag : ∀ p, f p p = 0 := fun p ↦ by simp [hf]
  have hanti : ∀ p q, f q p = -f p q := fun p q ↦ by
    have htr : (S.P q s * deriv H s * S.P p s * deriv H s).trace =
        (S.P p s * deriv H s * S.P q s * deriv H s).trace := by
      rw [show S.P q s * deriv H s * S.P p s * deriv H s = (S.P q s * deriv H s) * (S.P p s * deriv H s) by
          simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    simp only [hf, htr]
    rw [show S.lam q s - S.lam p s = -(S.lam p s - S.lam q s) by ring, mul_neg, frameMult_neg, div_neg]
  have herase : ∀ p, ∑ q ∈ Finset.univ.erase p, f p q = ∑ q, f p q := fun p ↦
    Finset.sum_erase _ (hdiag p)
  change ∑ p, ∑ q ∈ Finset.univ.erase p, f p q = 0
  simp only [herase]
  have hcomm : ∑ p, ∑ q, f p q = -∑ p, ∑ q, f p q := by
    calc ∑ p, ∑ q, f p q = ∑ q, ∑ p, f p q := Finset.sum_comm
      _ = ∑ q, ∑ p, -f q p :=
        Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ hanti q p
      _ = -∑ p, ∑ q, f p q := by simp only [Finset.sum_neg_distrib]
  linarith

/-- `Σ_p ω_p = ∫ χ φ' tr H ∘ φ`. -/
theorem drift_sum (h : DriftHyp H S φ χ w) :
    ∑ p, drift H S φ χ p = ∫ s in (0 : ℝ)..1, deriv φ s * χ s * (H (φ s)).trace.re := by
  unfold drift
  rw [← intervalIntegral.integral_finset_sum fun p _ ↦ drift_integrand_intervalIntegrable h p]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le zero_le_one] at hs
  have hφs := h.flat.mapsTo hs
  have htr : (H (φ s)).trace.re = ∑ p, S.lam p (φ s) := by
    rw [S.decomp _ hφs, Matrix.trace_sum]
    simp [Matrix.trace_smul, S.trace_proj _ hφs]
  have h2 := sum_second_order_eq_zero S (deriv φ s) (φ s)
  have e : ∀ p, driftIntegrand H S φ χ p s = deriv φ s * χ s * S.lam p (φ s) - deriv φ s ^ 3 *
      ∑ q ∈ Finset.univ.erase p,
        frameMult (deriv φ s * (S.lam p (φ s) - S.lam q (φ s))) *
          (S.P p (φ s) * deriv H (φ s) * S.P q (φ s) * deriv H (φ s)).trace.re /
            (S.lam p (φ s) - S.lam q (φ s)) := fun p ↦ by
    simp only [driftIntegrand]; ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, h2, htr, mul_zero, sub_zero]

/-- `ω_p` is affine in the duration profile `χ`. -/
theorem drift_eq (h : DriftHyp H S φ χ w) (h0 : DriftHyp H S φ (fun _ ↦ 0) w) (p : Fin d) :
    drift H S φ χ p = (∫ s in (0 : ℝ)..1, deriv φ s * χ s * S.lam p (φ s)) + drift H S φ (fun _ ↦ 0) p := by
  have hc : ContinuousOn (fun s ↦ deriv φ s * χ s * S.lam p (φ s)) (Icc 0 1) :=
    (h.flat.continuous_deriv.continuousOn.mul h.chi_smooth.continuous.continuousOn).mul
      (S.continuousOn_lam_comp h.flat p)
  unfold drift
  rw [← intervalIntegral.integral_add (hc.intervalIntegrable_of_Icc zero_le_one)
    (drift_integrand_intervalIntegrable h0 p)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [driftIntegrand]
  ring

end Drift

/-! ## The scalar heart of Lemma `lem:diag` -/

/-- With `F(τ) = e^{iτx}(τ − i x 𝒩(x))`, `∫_{-1/2}^{1/2} F = 0` (the cell condition for `Φ₁`). The antiderivative
is `G(τ) = e^{iτx}(1/x² − 𝒩(x) − iτ/x)`, and `G(1/2) = G(-1/2)` because `1/x² − 𝒩(x) = cot(x/2)/(2x)`. -/
theorem cellF_integral_eq_zero (x : ℝ) (hx : |x| < 2 * π) :
    ∫ τ in (-1 / 2 : ℝ)..(1 / 2),
      Complex.exp (((τ * x : ℝ) : ℂ) * I) * ((τ : ℂ) - ((x * frameMult x : ℝ) : ℂ) * I) = 0 := by
  by_cases hx0 : x = 0
  · subst hx0
    have e : (fun τ : ℝ ↦ Complex.exp (((τ * 0 : ℝ) : ℂ) * I) * ((τ : ℂ) - ((0 * frameMult 0 : ℝ) : ℂ) * I)) =
        fun τ : ℝ ↦ ((τ : ℝ) : ℂ) := by
      funext τ; simp
    rw [e, intervalIntegral.integral_ofReal, integral_id]
    norm_num
  set N : ℝ := frameMult x with hNdef
  set y : ℝ := x / 2 with hy
  have hy0 : y ≠ 0 := by rw [hy]; exact div_ne_zero hx0 two_ne_zero
  have hsin : Real.sin y ≠ 0 := by
    have h1 : -π < y := by rw [hy]; linarith [neg_abs_le x]
    have h2 : y < π := by rw [hy]; linarith [le_abs_self x]
    exact fun h ↦ hy0 ((Real.sin_eq_zero_iff_of_lt_of_lt h1 h2).mp h)
  have hN : N = 1 / x ^ 2 - Real.cos y / (2 * x * Real.sin y) := by
    rw [hNdef, frameMult, if_neg hx0, Real.cot_eq_cos_div_sin, ← hy]
    field_simp
    ring
  set G : ℝ → ℂ := fun τ ↦ Complex.exp ((τ : ℂ) * ((x : ℂ) * I)) *
    (((1 / x ^ 2 - N : ℝ) : ℂ) - I * (τ : ℂ) / (x : ℂ)) with hG
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
  have hderiv : ∀ τ : ℝ, HasDerivAt G
      (Complex.exp (((τ * x : ℝ) : ℂ) * I) * ((τ : ℂ) - ((x * N : ℝ) : ℂ) * I)) τ := by
    intro τ
    have h1 : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ)) 1 τ := (hasDerivAt_id τ).ofReal_comp
    have h2 := ((h1.mul_const ((x : ℂ) * I)).cexp).mul
      (((hasDerivAt_const τ ((1 / x ^ 2 - N : ℝ) : ℂ)).sub ((h1.const_mul I).div_const (x : ℂ))))
    convert h2 using 1
    simp only [Pi.sub_apply]
    push_cast
    field_simp
    ring_nf
    try simp only [Complex.I_sq]
    ring
  have hcont : Continuous fun τ : ℝ ↦
      Complex.exp (((τ * x : ℝ) : ℂ) * I) * ((τ : ℂ) - ((x * N : ℝ) : ℂ) * I) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hderiv τ) (hcont.intervalIntegrable _ _)]
  have ep : Complex.exp (((1 / 2 : ℝ) : ℂ) * ((x : ℂ) * I)) = (Real.cos y : ℂ) + (Real.sin y : ℂ) * I := by
    rw [show ((1 / 2 : ℝ) : ℂ) * ((x : ℂ) * I) = (y : ℂ) * I by rw [hy]; push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have em : Complex.exp (((-1 / 2 : ℝ) : ℂ) * ((x : ℂ) * I)) = (Real.cos y : ℂ) - (Real.sin y : ℂ) * I := by
    rw [show ((-1 / 2 : ℝ) : ℂ) * ((x : ℂ) * I) = ((-y : ℝ) : ℂ) * I by rw [hy]; push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  simp only [hG, ep, em]
  rw [hN]
  have hsC : (Real.sin y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hxy : (x : ℂ) = 2 * (y : ℂ) := by rw [hy]; push_cast; ring
  push_cast
  rw [hxy]
  have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0
  have hsC' : Complex.sin (y : ℂ) ≠ 0 := by rw [← Complex.ofReal_sin]; exact hsC
  field_simp
  ring

/-! ## Corollary `cor:tune` (iii): polynomial duration profiles -/

/-- A function continuous on `[0, 1]` and orthogonal to all polynomials vanishes on `[0, 1]` (Weierstrass). -/
theorem eqOn_zero_of_integral_polynomial_mul {k : ℝ → ℝ} (hk : ContinuousOn k (Icc 0 1))
    (h : ∀ χ : Polynomial ℝ, ∫ s in (0 : ℝ)..1, χ.eval s * k s = 0) : EqOn k 0 (Icc 0 1) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hk
  set M1 : ℝ := max M 1 with hM1
  have hM1pos : 0 < M1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hki : IntervalIntegrable (fun s ↦ k s * k s) volume 0 1 :=
    (hk.mul hk).intervalIntegrable_of_Icc zero_le_one
  have hle : ∀ ε > 0, ∫ s in (0 : ℝ)..1, k s * k s ≤ ε * M1 := by
    intro ε hε
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 k hk ε hε
    have hpi : IntervalIntegrable (fun s ↦ p.eval s * k s) volume 0 1 :=
      (p.continuous.continuousOn.mul hk).intervalIntegrable_of_Icc zero_le_one
    have e : ∫ s in (0 : ℝ)..1, k s * k s = ∫ s in (0 : ℝ)..1, (k s - p.eval s) * k s := by
      rw [show (fun s ↦ (k s - p.eval s) * k s) = fun s ↦ k s * k s - p.eval s * k s by funext s; ring,
        intervalIntegral.integral_sub hki hpi, h p, sub_zero]
    rw [e]
    refine le_trans (le_abs_self _) ?_
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun s ↦ (k s - p.eval s) * k s) (C := ε * M1) (fun s hs ↦ by
        rw [uIoc_of_le zero_le_one] at hs
        have hs' : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul (by rw [abs_sub_comm]; exact (hp s hs').le) ?_ (abs_nonneg _) hε.le
        exact le_trans (by simpa using hM s hs') (le_max_left _ _))
    simpa using hb
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..1, k s * k s :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ mul_self_nonneg _
  have hzero : ∫ s in (0 : ℝ)..1, k s * k s = 0 := by
    refine le_antisymm ?_ hnn
    set J := ∫ s in (0 : ℝ)..1, k s * k s
    by_contra hJ
    push_neg at hJ
    have h1 := hle (J / (2 * M1)) (by positivity)
    have h2 : J / (2 * M1) * M1 = J / 2 := by field_simp
    linarith
  have hae := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun s ↦ mul_self_nonneg (k s)) hki).mp hzero
  rw [Ioc_eq_empty (by norm_num : ¬ (1 : ℝ) < 0), union_empty,
    Measure.restrict_congr_set Ioc_ae_eq_Icc] at hae
  have hsq := Measure.eqOn_Icc_of_ae_eq (μ := volume) (zero_ne_one (α := ℝ)) hae (hk.mul hk) continuousOn_const
  intro s hs
  exact mul_self_eq_zero.mp (hsq hs)

/-- The moment map of the duration profile is onto: for linearly independent continuous `g_i` on `[0, 1]` and any
targets `c_i`, some polynomial `χ` has `∫₀¹ φ' χ g_i ∘ φ = c_i` for all `i`. -/
theorem exists_polynomial_moments {ι : Type*} [Finite ι] {φ : ℝ → ℝ} {w : ℝ} (hφ : EndpointFlat φ w)
    (g : ι → ℝ → ℝ) (hg : ∀ i, ContinuousOn (g i) (Icc 0 1))
    (hind : LinearIndependent ℝ fun i ↦ fun s : Icc (0 : ℝ) 1 ↦ g i s) (c : ι → ℝ) :
    ∃ χ : Polynomial ℝ, ∀ i, ∫ s in (0 : ℝ)..1, deriv φ s * χ.eval s * g i (φ s) = c i := by
  classical
  have := Fintype.ofFinite ι
  have hgφ : ∀ i, ContinuousOn (fun s ↦ g i (φ s)) (Icc 0 1) := fun i ↦
    (hg i).comp hφ.smooth.continuous.continuousOn hφ.mapsTo
  have hint : ∀ (χ : Polynomial ℝ) i,
      IntervalIntegrable (fun s ↦ deriv φ s * χ.eval s * g i (φ s)) volume 0 1 := fun χ i ↦
    ((hφ.continuous_deriv.continuousOn.mul χ.continuous.continuousOn).mul (hgφ i)).intervalIntegrable_of_Icc
      zero_le_one
  let L : Polynomial ℝ →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun χ i ↦ ∫ s in (0 : ℝ)..1, deriv φ s * χ.eval s * g i (φ s)
      map_add' := fun χ₁ χ₂ ↦ by
        funext i
        simp only [Polynomial.eval_add, mul_add, add_mul, Pi.add_apply]
        exact intervalIntegral.integral_add (hint χ₁ i) (hint χ₂ i)
      map_smul' := fun r χ ↦ by
        funext i
        simp only [Polynomial.eval_smul, smul_eq_mul, Pi.smul_apply, RingHom.id_apply]
        rw [← intervalIntegral.integral_const_mul]
        congr 1; funext s; ring }
  suffices hL : LinearMap.range L = ⊤ by
    obtain ⟨χ, hχ⟩ := LinearMap.range_eq_top.mp hL c
    exact ⟨χ, fun i ↦ congrFun hχ i⟩
  by_contra hne
  obtain ⟨f, hf0, hfker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  set a : ι → ℝ := fun i ↦ f fun j ↦ if i = j then 1 else 0 with ha
  have horth : ∀ χ : Polynomial ℝ, ∫ s in (0 : ℝ)..1,
      χ.eval s * (deriv φ s * ∑ i, a i * g i (φ s)) = 0 := by
    intro χ
    have h0 : f (L χ) = 0 := hfker (LinearMap.mem_range_self L χ)
    rw [LinearMap.pi_apply_eq_sum_univ] at h0
    refine Eq.trans ?_ h0
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
    change _ = ∑ i, (∫ s in (0 : ℝ)..1, deriv φ s * χ.eval s * g i (φ s)) * a i
    simp only [← intervalIntegral.integral_mul_const]
    rw [← intervalIntegral.integral_finset_sum fun i _ ↦ (hint χ i).mul_const (a i)]
    · refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp only [Finset.mul_sum, ha]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
  · have hkc : ContinuousOn (fun s ↦ deriv φ s * ∑ i, a i * g i (φ s)) (Icc 0 1) :=
      hφ.continuous_deriv.continuousOn.mul
        (continuousOn_finset_sum _ fun i _ ↦ continuousOn_const.mul (hgφ i))
    have hk := eqOn_zero_of_integral_polynomial_mul hkc horth
    have hGc : ContinuousOn (fun s ↦ ∑ i, a i * g i (φ s)) (Icc 0 1) :=
      continuousOn_finset_sum _ fun i _ ↦ continuousOn_const.mul (hgφ i)
    have hGIoo : EqOn (fun s ↦ ∑ i, a i * g i (φ s)) 0 (Ioo 0 1) := fun s hs ↦ by
      have := hk (Ioo_subset_Icc_self hs)
      simp only [Pi.zero_apply, mul_eq_zero] at this ⊢
      exact this.resolve_left (hφ.deriv_pos s hs).ne'
    have hGIcc : EqOn (fun s ↦ ∑ i, a i * g i (φ s)) 0 (Icc 0 1) :=
      hGIoo.of_subset_closure hGc continuousOn_const Ioo_subset_Icc_self
        (by rw [closure_Ioo zero_ne_one])
    have hG : ∀ u ∈ Icc (0 : ℝ) 1, ∑ i, a i * g i u = 0 := by
      intro u hu
      have hu' : u ∈ Icc (φ 0) (φ 1) := by rw [hφ.map_zero, hφ.map_one]; exact hu
      obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc zero_le_one hφ.smooth.continuous.continuousOn hu'
      exact hGIcc hs
    have ha0 : ∀ i, a i = 0 := by
      refine Fintype.linearIndependent_iff.mp hind a ?_
      funext u
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact hG u u.2
    apply hf0
    refine LinearMap.ext fun x ↦ ?_
    rw [LinearMap.pi_apply_eq_sum_univ]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    change x i • a i = 0
    rw [ha0 i, smul_zero]

/-- **Corollary `cor:tune` (iii), exact form.** Linearly independent eigenvalue functions give a polynomial duration
profile with all drift numbers zero. -/
theorem moment_conditions_solvable_exact {H : ℝ → Matrix (Fin d) (Fin d) ℂ} {S : SimpleSpectrum H} {φ : ℝ → ℝ}
    {w : ℝ} (h : DriftHyp H S φ (fun _ ↦ 0) w)
    (hind : LinearIndependent ℝ fun p : Fin d ↦ fun s : Icc (0 : ℝ) 1 ↦ S.lam p s) :
    ∃ χ : Polynomial ℝ, ∀ p, drift H S φ (fun s ↦ χ.eval s) p = 0 := by
  obtain ⟨χ, hχ⟩ := exists_polynomial_moments h.flat S.lam (fun p ↦ (S.lam_contDiff p).continuousOn) hind
    fun p ↦ -drift H S φ (fun _ ↦ 0) p
  have hχh : DriftHyp H S φ (fun s ↦ χ.eval s) w := { h with chi_smooth := by simpa using χ.contDiff_aeval (𝕜 := ℝ) ∞ }
  refine ⟨χ, fun p ↦ ?_⟩
  rw [drift_eq hχh h p, hχ p]
  ring

/-- **Corollary `cor:tune` (iii).** Linearly independent gap functions `λ_p - λ_{p₀}`, `p ≠ p₀`, give a polynomial
duration profile `χ` with all drift numbers equal. -/
theorem moment_conditions_solvable {H : ℝ → Matrix (Fin d) (Fin d) ℂ} {S : SimpleSpectrum H} {φ : ℝ → ℝ} {w : ℝ}
    (h : DriftHyp H S φ (fun _ ↦ 0) w) (p₀ : Fin d)
    (hind : LinearIndependent ℝ fun p : {p : Fin d // p ≠ p₀} ↦
      fun s : Icc (0 : ℝ) 1 ↦ S.lam p s - S.lam p₀ s) :
    ∃ χ : Polynomial ℝ, ∀ p q, drift H S φ (fun s ↦ χ.eval s) p = drift H S φ (fun s ↦ χ.eval s) q := by
  obtain ⟨χ, hχ⟩ := exists_polynomial_moments (ι := {p : Fin d // p ≠ p₀}) h.flat
    (fun p s ↦ S.lam p.1 s - S.lam p₀ s)
    (fun p ↦ (S.lam_contDiff p.1).continuousOn.sub (S.lam_contDiff p₀).continuousOn) hind
    fun p ↦ drift H S φ (fun _ ↦ 0) p₀ - drift H S φ (fun _ ↦ 0) p.1
  have hχh : DriftHyp H S φ (fun s ↦ χ.eval s) w := { h with chi_smooth := by simpa using χ.contDiff_aeval (𝕜 := ℝ) ∞ }
  have hint : ∀ p, IntervalIntegrable (fun s ↦ deriv φ s * χ.eval s * S.lam p (φ s)) volume 0 1 := fun p ↦
    ((h.flat.continuous_deriv.continuousOn.mul χ.continuous.continuousOn).mul
      (S.continuousOn_lam_comp h.flat p)).intervalIntegrable_of_Icc zero_le_one
  have heq : ∀ p, drift H S φ (fun s ↦ χ.eval s) p = drift H S φ (fun s ↦ χ.eval s) p₀ := by
    intro p
    by_cases hp : p = p₀
    · rw [hp]
    have h1 := hχ ⟨p, hp⟩
    simp only [mul_sub] at h1
    rw [intervalIntegral.integral_sub (hint p) (hint p₀)] at h1
    rw [drift_eq hχh h p, drift_eq hχh h p₀]
    linarith
  exact ⟨χ, fun p q ↦ (heq p).trans (heq q).symm⟩

/-- **Corollary `cor:tune` (iv).** Qubits: the local rule `χ = 2 φ'² 𝒩(φ'(λ₂-λ₁)) |H'₁₂|²/(λ₂-λ₁)²` equalizes the
two drift numbers. The two drift integrands agree pointwise (`𝒩` is even and `tr (P₁ H' P₂ H')` is symmetric), so
`DriftHyp` is not used. -/
theorem qubit_local_rule {H : ℝ → Matrix (Fin d) (Fin d) ℂ} {S : SimpleSpectrum H} {φ : ℝ → ℝ} {w : ℝ} (hd : d = 2)
    (p₁ p₂ : Fin d) (h12 : p₁ ≠ p₂) :
    let gap : ℝ → ℝ := fun s ↦ S.lam p₂ (φ s) - S.lam p₁ (φ s)
    let χ : ℝ → ℝ := fun s ↦ 2 * deriv φ s ^ 2 * frameMult (deriv φ s * gap s) *
      (S.P p₁ (φ s) * deriv H (φ s) * S.P p₂ (φ s) * deriv H (φ s)).trace.re / gap s ^ 2
    DriftHyp H S φ χ w → drift H S φ χ p₁ = drift H S φ χ p₂ := by
  intro gap χ _
  subst hd
  have herase : ∀ p q : Fin 2, p ≠ q → Finset.univ.erase p = {q} := by decide
  unfold drift
  congr 1
  funext s
  simp only [driftIntegrand, herase p₁ p₂ h12, herase p₂ p₁ h12.symm, Finset.sum_singleton, χ, gap]
  have htr : (S.P p₂ (φ s) * deriv H (φ s) * S.P p₁ (φ s) * deriv H (φ s)).trace =
      (S.P p₁ (φ s) * deriv H (φ s) * S.P p₂ (φ s) * deriv H (φ s)).trace := by
    rw [show S.P p₂ (φ s) * deriv H (φ s) * S.P p₁ (φ s) * deriv H (φ s) =
        (S.P p₂ (φ s) * deriv H (φ s)) * (S.P p₁ (φ s) * deriv H (φ s)) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hN : frameMult (deriv φ s * (S.lam p₂ (φ s) - S.lam p₁ (φ s))) =
      frameMult (deriv φ s * (S.lam p₁ (φ s) - S.lam p₂ (φ s))) := by
    rw [show deriv φ s * (S.lam p₂ (φ s) - S.lam p₁ (φ s)) =
      -(deriv φ s * (S.lam p₁ (φ s) - S.lam p₂ (φ s))) by ring, frameMult_neg]
  rw [htr, hN]
  generalize frameMult (deriv φ s * (S.lam p₁ (φ s) - S.lam p₂ (φ s))) = N
  generalize (S.P p₁ (φ s) * deriv H (φ s) * S.P p₂ (φ s) * deriv H (φ s)).trace.re = t
  generalize S.lam p₁ (φ s) = a
  generalize S.lam p₂ (φ s) = b
  generalize deriv φ s = v
  by_cases hab : a = b
  · subst hab; simp
  · have h1 : a - b ≠ 0 := sub_ne_zero.mpr hab
    have h2 : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    field_simp
    ring

/-! ## The frame removes `Φ₁` -/

/-- Every eigenvalue of a Hermitian matrix with an orthogonal resolution `A = Σ_p c_p P_p` is one of the `c_p`: if
not, its eigenprojection is orthogonal to every `P_p`, hence zero. -/
theorem exists_eigenvalue_eq_of_decomp {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (c : Fin d → ℝ)
    (P : Fin d → Matrix (Fin d) (Fin d) ℂ) (hdec : A = ∑ p, ((c p : ℝ) : ℂ) • P p)
    (hmul : ∀ p q, P p * P q = if p = q then P p else 0) (hsum : ∑ p, P p = 1) (i : Fin d) :
    ∃ p, hA.eigenvalues i = c p := by
  by_contra hne
  push_neg at hne
  set R := Killing.Resolution.ofHermitian hA
  set U : Matrix (Fin d) (Fin d) ℂ := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have h0 : R.P i = 0 := by
    rw [← Matrix.mul_one (R.P i), ← hsum, Finset.mul_sum]
    exact Finset.sum_eq_zero fun p _ ↦ R.P_mul_P_eq_zero ⟨c, P, hmul, hsum⟩
      ((Killing.Resolution.ofHermitian_H hA).trans hdec) (hne p)
  have h1 : star U * R.P i * U = single i i 1 := by
    simp only [R, Killing.Resolution.ofHermitian_P, U, Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.mul_one]
    rw [← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]
  simpa [h0] using congrFun₂ h1 i i

/-- A Hermitian matrix with an orthogonal resolution whose weights differ by less than `2π` has eigenvalue width
`≤ w' < 2π`. -/
theorem exists_width_of_decomp {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (c : Fin d → ℝ)
    (P : Fin d → Matrix (Fin d) (Fin d) ℂ) (hdec : A = ∑ p, ((c p : ℝ) : ℂ) • P p)
    (hmul : ∀ p q, P p * P q = if p = q then P p else 0) (hsum : ∑ p, P p = 1) (hw : ∀ p q, |c p - c q| < 2 * π) :
    ∃ w' < 2 * π, ∀ i j, |hA.eigenvalues i - hA.eigenvalues j| ≤ w' := by
  have hwe : ∀ i j, |hA.eigenvalues i - hA.eigenvalues j| < 2 * π := fun i j ↦ by
    obtain ⟨p, hp⟩ := exists_eigenvalue_eq_of_decomp hA c P hdec hmul hsum i
    obtain ⟨q, hq⟩ := exists_eigenvalue_eq_of_decomp hA c P hdec hmul hsum j
    rw [hp, hq]; exact hw p q
  by_cases hne : (Finset.univ : Finset (Fin d × Fin d)).Nonempty
  · obtain ⟨ij, -, hmax⟩ := Finset.exists_max_image Finset.univ
      (fun ij : Fin d × Fin d ↦ |hA.eigenvalues ij.1 - hA.eigenvalues ij.2|) hne
    exact ⟨_, hwe ij.1 ij.2, fun i j ↦ hmax (i, j) (Finset.mem_univ _)⟩
  · exact ⟨0, by positivity, fun i j ↦ absurd ⟨(i, j), Finset.mem_univ _⟩ hne⟩

theorem Nfun_eq_frameMult : Nfun = frameMult := by
  funext x
  simp only [Nfun, frameMult, Real.cot_eq_cos_div_sin]

theorem isHermitian_Hphi {H : ℝ → Matrix (Fin d) (Fin d) ℂ} (hH : ∀ s, (H s).IsHermitian) (φ : ℝ → ℝ) (s : ℝ) :
    (Hphi H φ s).IsHermitian := by
  unfold Hphi
  rw [IsHermitian, conjTranspose_smul, (hH (φ s)).eq]
  simp

/-- **The frame removes `Φ₁`:** `Φ₁[H_φ] = i[A, H_φ]` with `A = 𝒩([H_φ, ·]) H_φ'` ([AO] Prop 12 via
`PhiOn_one_eq_commutator`). -/
def frameA (H : ℝ → Matrix (Fin d) (Fin d) ℂ) (φ : ℝ → ℝ) (s : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  frameOp (Hphi H φ s) (deriv (Hphi H φ) s)

theorem PhiOn_one_eq_frame {H : ℝ → Matrix (Fin d) (Fin d) ℂ} {S : SimpleSpectrum H} {φ χ : ℝ → ℝ} {w : ℝ}
    (h : DriftHyp H S φ χ w) :
    ∀ s ∈ Icc (0 : ℝ) 1, PhiOn (Icc 0 1) (Hphi H φ) 1 s =
      I • (frameA H φ s * Hphi H φ s - Hphi H φ s * frameA H φ s) := by
  intro s hs
  have hh := isHermitian_Hphi h.herm φ s
  have hφs := h.flat.mapsTo hs
  have hdec : Hphi H φ s = ∑ p, ((deriv φ s * S.lam p (φ s) : ℝ) : ℂ) • S.P p (φ s) := by
    rw [Hphi, S.decomp _ hφs, Finset.smul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [smul_smul]; push_cast; rfl
  obtain ⟨w', hw'lt, hw'le⟩ := exists_width_of_decomp hh _ _ hdec (S.mul_proj _ hφs) (S.sum_proj _ hφs) fun p q ↦ by
    rw [← mul_sub]; exact abs_deriv_mul_gap_lt h hs p q
  have hw : ∀ i j, |hh.eigenvalues i - hh.eigenvalues j| < 2 * π := fun i j ↦ (hw'le i j).trans_lt hw'lt
  rw [PhiOn_one_eq_commutator (Icc 0 1) (Hphi H φ) s (Unitary.coe_star_mul_self _) (Unitary.coe_mul_star_self _)
    (eigen_decomp_of_isHermitian hh) hw]
  have hφd := (contDiff_infty_iff_deriv.mp h.flat.smooth)
  have hdiff : DifferentiableAt ℝ (Hphi H φ) s := by
    have h1 : DifferentiableAt ℝ (fun s ↦ ((deriv φ s : ℝ) : ℂ)) s :=
      Complex.ofRealCLM.differentiableAt.comp s ((hφd.2.differentiable (by simp)) s)
    have h2 : DifferentiableAt ℝ (fun s ↦ H (φ s)) s :=
      ((h.smooth.differentiable (by simp)) (φ s)).comp s (hφd.1 s)
    exact h1.smul h2
  have hderiv : derivWithin (Hphi H φ) (Icc 0 1) s = deriv (Hphi H φ) s :=
    hdiff.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)
  have hframe : adFun (hh.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) hh.eigenvalues Nfun
      (deriv (Hphi H φ) s) = frameA H φ s := by
    rw [frameA, frameOp_eq_eigenbasis hh hw'lt (eigen_interval hh hw'le), Nfun_eq_frameMult]
    rfl
  rw [hderiv, hframe, show frameA H φ s * Hphi H φ s - Hphi H φ s * frameA H φ s =
    -(Hphi H φ s * frameA H φ s - frameA H φ s * Hphi H φ s) by abel, smul_neg, neg_smul]

/-! ## Proposition `prop:generic`: openness -/

/-- Openness: linear independence of the eigenvalue functions survives sup-norm perturbations. Finitely many sample
points already witness the independence (their evaluation functionals span the same space as all of them), and
linear independence is open in the finite-dimensional space of values at those points. The paper's continuity
hypothesis on `λ` is not needed and is dropped. -/
theorem linIndep_eigenvalues_open (lam : Fin d → ℝ → ℝ)
    (hind : LinearIndependent ℝ fun p ↦ fun s : Icc (0 : ℝ) 1 ↦ lam p s) :
    ∃ δ > 0, ∀ lam' : Fin d → ℝ → ℝ, (∀ p, ContinuousOn (lam' p) (Icc 0 1)) →
      (∀ p, ∀ s ∈ Icc (0 : ℝ) 1, |lam' p s - lam p s| < δ) →
      LinearIndependent ℝ fun p ↦ fun s : Icc (0 : ℝ) 1 ↦ lam' p s := by
  classical
  let ev : Icc (0 : ℝ) 1 → Module.Dual ℝ (Fin d → ℝ) := fun t ↦ ∑ i, lam i t • LinearMap.proj i
  have hev : ∀ t a, ev t a = ∑ i, lam i t * a i := fun t a ↦ by
    simp [ev, LinearMap.sum_apply]
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent ℝ (Set.range ev)
  have hfin : b.Finite := hli.set_finite_of_isNoetherian
  haveI : Fintype b := hfin.fintype
  have hpts : ∀ f : b, ∃ t, ev t = f := fun f ↦ hbs f.2
  choose pts hpts using hpts
  have key : ∀ a : Fin d → ℝ, (∀ f : b, ev (pts f) a = 0) → a = 0 := by
    intro a ha
    have hb : Submodule.span ℝ b ≤ LinearMap.ker (Module.Dual.eval ℝ (Fin d → ℝ) a) := by
      rw [Submodule.span_le]
      intro f hf
      have := ha ⟨f, hf⟩
      rw [hpts] at this
      simpa using this
    have hall : ∀ t, ev t a = 0 := fun t ↦ by
      have hmem : ev t ∈ Submodule.span ℝ b := hspan ▸ Submodule.subset_span ⟨t, rfl⟩
      simpa using hb hmem
    refine Fintype.linearIndependent_iff.mp hind a ?_ |> funext
    funext t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _).trans ((hev t a).symm.trans (hall t))
  let F : Fin d → b → ℝ := fun i f ↦ lam i (pts f)
  have hF : LinearIndependent ℝ F := by
    refine Fintype.linearIndependent_iff.mpr fun a ha ↦ ?_
    have h0 := key a fun f ↦ by
      have := congrFun ha f
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, F] at this
      rw [hev]
      exact (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _).trans this
    exact fun i ↦ congrFun h0 i
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_setOf_linearIndependent F hF
  refine ⟨ε, hε, fun lam' _ hclose ↦ ?_⟩
  let F' : Fin d → b → ℝ := fun i f ↦ lam' i (pts f)
  have hF' : LinearIndependent ℝ F' := by
    refine hball ?_
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    rw [dist_pi_lt_iff hε]
    intro f
    rw [Real.dist_eq]
    exact hclose i (pts f) (pts f).2
  refine Fintype.linearIndependent_iff.mpr fun a ha ↦ ?_
  refine Fintype.linearIndependent_iff.mp hF' a ?_
  funext f
  have := congrFun ha (pts f)
  simpa [F'] using this

/-- Density: the perturbations `H + Σ_p ε_p s^{p+1} P_p` (same projectors, eigenvalues `λ_p + ε_p s^{p+1}`) have
linearly independent eigenvalue functions for a dense set of `ε`. Along `ε₀ + t (1, …, 1)` the determinant of the
values at the points `s_j = (j+1)/(d+1)` is a polynomial in `t` whose top coefficient is `det [s_j^{p+1}] ≠ 0`
(Vandermonde), so it vanishes at finitely many `t` only. The paper's continuity hypothesis on `λ` is not needed and
is dropped. -/
theorem linIndep_eigenvalues_dense (lam : Fin d → ℝ → ℝ) :
    Dense {ε : Fin d → ℝ |
      LinearIndependent ℝ fun p ↦ fun s : Icc (0 : ℝ) 1 ↦ lam p s + ε p * (s : ℝ) ^ (p.val + 1)} := by
  classical
  set sj : Fin d → ℝ := fun j ↦ ((j : ℕ) + 1 : ℝ) / (d + 1) with hsj
  have hsj_pos : ∀ j, 0 < sj j := fun j ↦ by rw [hsj]; positivity
  have hsj_mem : ∀ j, sj j ∈ Icc (0 : ℝ) 1 := fun j ↦ by
    refine ⟨(hsj_pos j).le, ?_⟩
    rw [hsj, div_le_one (by positivity)]
    have : ((j : ℕ) : ℝ) < d := by exact_mod_cast j.isLt
    linarith
  have hsj_inj : Function.Injective sj := by
    intro i j h
    simp only [hsj] at h
    rw [div_left_inj' (by positivity)] at h
    exact Fin.ext (by exact_mod_cast add_right_cancel h)
  let A : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun j p ↦ sj j ^ ((p : ℕ) + 1)
  have hA : A.det ≠ 0 := by
    have e : A = Matrix.diagonal sj * Matrix.vandermonde sj := by
      ext j p
      simp [A, Matrix.vandermonde, Matrix.diagonal_mul, pow_succ]
      ring
    rw [e, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hsj_pos j).ne')
      (Matrix.det_vandermonde_ne_zero_iff.mpr hsj_inj)
  have hgood : ∀ ε : Fin d → ℝ,
      (Matrix.of fun j p ↦ lam p (sj j) + ε p * sj j ^ ((p : ℕ) + 1)).det ≠ 0 →
      LinearIndependent ℝ fun p ↦ fun s : Icc (0 : ℝ) 1 ↦ lam p s + ε p * (s : ℝ) ^ (p.val + 1) := by
    intro ε hdet
    refine Fintype.linearIndependent_iff.mpr fun a ha ↦ ?_
    have hv : (Matrix.of fun j p ↦ lam p (sj j) + ε p * sj j ^ ((p : ℕ) + 1)) *ᵥ a = 0 := by
      funext j
      have := congrFun ha ⟨sj j, hsj_mem j⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← this]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    exact fun i ↦ congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hv) i
  rw [Metric.dense_iff]
  intro ε₀ r hr
  let B : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun j p ↦ lam p (sj j) + ε₀ p * sj j ^ ((p : ℕ) + 1)
  let P : Polynomial ℝ := ((Polynomial.X : Polynomial ℝ) • A.map Polynomial.C + B.map Polynomial.C).det
  have hP : P ≠ 0 := by
    intro h0
    have := Polynomial.coeff_det_X_add_C_card A B
    rw [show (((Polynomial.X : Polynomial ℝ) • A.map Polynomial.C + B.map Polynomial.C).det) = P from rfl, h0,
      Polynomial.coeff_zero] at this
    exact hA this.symm
  have hevalP : ∀ t, P.eval t =
      (Matrix.of fun j p ↦ lam p (sj j) + (ε₀ p + t) * sj j ^ ((p : ℕ) + 1)).det := by
    intro t
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext j p
    simp [A, B]
    ring
  obtain ⟨t, ht, hroot⟩ := ((Set.Ioo_infinite hr).diff (Polynomial.finite_setOf_isRoot hP)).nonempty
  refine ⟨ε₀ + fun _ ↦ t, ?_, hgood _ ?_⟩
  · rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro p
    simp [abs_of_pos ht.1, ht.2]
  · have h1 : P.eval t ≠ 0 := hroot
    rw [hevalP] at h1
    simpa using h1

/-- The antiderivative `G(τ) = e^{iτx}(1/x² − N − iτ/x)` of `e^{iτx}(τ − i x N)`, for any `N`. -/
theorem hasDerivAt_cellG {x : ℝ} (hx0 : x ≠ 0) (N τ : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Complex.exp ((τ : ℂ) * ((x : ℂ) * I)) *
        (((1 / x ^ 2 - N : ℝ) : ℂ) - I * (τ : ℂ) / (x : ℂ)))
      (Complex.exp (((τ * x : ℝ) : ℂ) * I) * ((τ : ℂ) - ((x * N : ℝ) : ℂ) * I)) τ := by
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
  have h1 : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ)) 1 τ := (hasDerivAt_id τ).ofReal_comp
  have h2 := ((h1.mul_const ((x : ℂ) * I)).cexp).mul
    (((hasDerivAt_const τ ((1 / x ^ 2 - N : ℝ) : ℂ)).sub ((h1.const_mul I).div_const (x : ℂ))))
  convert h2 using 1
  simp only [Pi.sub_apply]
  push_cast
  field_simp
  ring_nf
  try simp only [Complex.I_sq]
  ring

/-- `∬_{τ₁>τ₂} F(τ₁) conj F(τ₂) = i (1/(12x) − 𝒩(x)/x + x 𝒩(x)²)` for `0 < |x| < 2π`, `F(τ) = e^{iτx}(τ − i x 𝒩(x))`.
With the antiderivative `G` of `F`, the inner integral is `G(τ₁) − G(−1/2)`; `F conj G` is a quadratic polynomial in
`τ₁` (the phases cancel), and `∫ F = 0` (`cellF_integral_eq_zero`). -/
theorem cellF_double_integral (x : ℝ) (hx0 : x ≠ 0) (hx : |x| < 2 * π) :
    ∫ τ₁ in (-1 / 2 : ℝ)..(1 / 2),
        Complex.exp (((τ₁ * x : ℝ) : ℂ) * I) * ((τ₁ : ℂ) - ((x * frameMult x : ℝ) : ℂ) * I) *
          (starRingEnd ℂ) (∫ τ₂ in (-1 / 2 : ℝ)..τ₁,
            Complex.exp (((τ₂ * x : ℝ) : ℂ) * I) * ((τ₂ : ℂ) - ((x * frameMult x : ℝ) : ℂ) * I)) =
      I * (((1 / (12 * x) - frameMult x / x + x * frameMult x ^ 2 : ℝ)) : ℂ) := by
  have hzero := cellF_integral_eq_zero x hx
  set N : ℝ := frameMult x with hNdef
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
  set G : ℝ → ℂ := fun τ ↦ Complex.exp ((τ : ℂ) * ((x : ℂ) * I)) *
    (((1 / x ^ 2 - N : ℝ) : ℂ) - I * (τ : ℂ) / (x : ℂ)) with hG
  have hcont : Continuous fun τ : ℝ ↦
      Complex.exp (((τ * x : ℝ) : ℂ) * I) * ((τ : ℂ) - ((x * N : ℝ) : ℂ) * I) := by fun_prop
  have hinner : ∀ τ₁ : ℝ, ∫ τ₂ in (-1 / 2 : ℝ)..τ₁,
      Complex.exp (((τ₂ * x : ℝ) : ℂ) * I) * ((τ₂ : ℂ) - ((x * N : ℝ) : ℂ) * I) = G τ₁ - G (-1 / 2) :=
    fun τ₁ ↦ intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hasDerivAt_cellG hx0 N τ)
      (hcont.intervalIntegrable _ _)
  simp only [hinner]
  set A : ℂ := ((1 / x ^ 2 - N : ℝ) : ℂ) with hA
  have hpt : ∀ τ : ℝ, Complex.exp (((τ * x : ℝ) : ℂ) * I) * ((τ : ℂ) - ((x * N : ℝ) : ℂ) * I) *
      (starRingEnd ℂ) (G τ - G (-1 / 2)) =
      ((τ : ℂ) - ((x * N : ℝ) : ℂ) * I) * (A + I * (τ : ℂ) / (x : ℂ)) -
        Complex.exp (((τ * x : ℝ) : ℂ) * I) * ((τ : ℂ) - ((x * N : ℝ) : ℂ) * I) *
          (starRingEnd ℂ) (G (-1 / 2)) := by
    intro τ
    have hexp : Complex.exp (((τ * x : ℝ) : ℂ) * I) *
        Complex.exp ((starRingEnd ℂ) ((τ : ℂ) * ((x : ℂ) * I))) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    have hGc : (starRingEnd ℂ) (G τ) = Complex.exp ((starRingEnd ℂ) ((τ : ℂ) * ((x : ℂ) * I))) *
        (A + I * (τ : ℂ) / (x : ℂ)) := by
      simp only [hG, map_mul, map_sub, map_div₀, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_conj, hA]
      ring
    rw [map_sub, mul_sub, hGc]
    congr 1
    calc Complex.exp (((τ * x : ℝ) : ℂ) * I) * ((τ : ℂ) - ((x * N : ℝ) : ℂ) * I) *
          (Complex.exp ((starRingEnd ℂ) ((τ : ℂ) * ((x : ℂ) * I))) * (A + I * (τ : ℂ) / (x : ℂ)))
        = (Complex.exp (((τ * x : ℝ) : ℂ) * I) *
            Complex.exp ((starRingEnd ℂ) ((τ : ℂ) * ((x : ℂ) * I)))) *
            (((τ : ℂ) - ((x * N : ℝ) : ℂ) * I) * (A + I * (τ : ℂ) / (x : ℂ))) := by ring
      _ = _ := by rw [hexp, one_mul]
  rw [intervalIntegral.integral_congr fun τ _ ↦ hpt τ]
  have hq : Continuous fun τ : ℝ ↦ ((τ : ℂ) - ((x * N : ℝ) : ℂ) * I) * (A + I * (τ : ℂ) / (x : ℂ)) := by
    fun_prop
  have hc2 : Continuous fun τ : ℝ ↦ Complex.exp (((τ * x : ℝ) : ℂ) * I) * ((τ : ℂ) - ((x * N : ℝ) : ℂ) * I) *
      (starRingEnd ℂ) (G (-1 / 2)) := hcont.mul continuous_const
  rw [intervalIntegral.integral_sub (hq.intervalIntegrable _ _)
    (hc2.intervalIntegrable _ _), intervalIntegral.integral_mul_const, hzero, zero_mul,
    sub_zero]
  have hQ : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ ↦ A * (τ : ℂ) ^ 2 / 2 + I * (τ : ℂ) ^ 3 / (3 * x) -
      ((x * N : ℝ) : ℂ) * I * A * (τ : ℂ) + (N : ℂ) * (τ : ℂ) ^ 2 / 2)
      (((τ : ℂ) - ((x * N : ℝ) : ℂ) * I) * (A + I * (τ : ℂ) / (x : ℂ))) τ := by
    intro τ
    have h1 : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ)) 1 τ := (hasDerivAt_id τ).ofReal_comp
    have h2 := ((((h1.pow 2).const_mul A).div_const 2).add (((h1.pow 3).const_mul I).div_const (3 * (x : ℂ)))).sub
      (h1.const_mul (((x * N : ℝ) : ℂ) * I * A)) |>.add (((h1.pow 2).const_mul (N : ℂ)).div_const 2)
    convert h2 using 1
    push_cast
    field_simp
    ring_nf
    try simp only [Complex.I_sq]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hQ τ) (hq.intervalIntegrable _ _), hA]
  push_cast
  field_simp
  ring

end RoundedClocksExt
