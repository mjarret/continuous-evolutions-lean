/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import RoundedClocksExt.LZStat

/-!
# Regularity for stationary phase (lz.tex, Lemma `sp`, second half)

`norm_integral_stationary_phase_le` (`LZStat.lean`) takes the Morse variable `x` with
`Φ = Φ(s*) + (v/2) x²` and the remainder `r` of the amplitude splitting `a = a₀ x' e^{-x²} + r Φ'` as given.
This file supplies them. Everything rests on Hadamard's lemma: the divided difference
`dslope f c s = (f s - f c)/(s - c)` (`= f'(c)` at `s = c`) of a `C^{n+1}` function is `C^n`, because
`dslope f c s = ∫₀¹ f'(c + (s - c) t) dt` (`dslope_eq_hadAvg`, `contDiff_dslope`).

* `morse_factor`: at a critical point `c` of `Φ ∈ C^{n+2}`, `Φ s = Φ c + (s - c)² q s` with
  `q = dslope (dslope Φ c) c ∈ C^n` and `q c = Φ''(c)/2`.
* `morse_variable`: where `q/v > 0`, the Morse variable `x s = (s - c) √(2 q s / v)` is `C^n` and
  `Φ = Φ c + (v/2) x²`.
* `removable_quotient`: if `g c = 0` and `h c = 0`, then `g = h • ((dslope h c)⁻¹ • dslope g c)` wherever
  `dslope h c ≠ 0`, and the quotient is `C^n` there when `g, h ∈ C^{n+1}` (applied with `h = Φ'` it gives `r`).
-/

@[expose] public section

open MeasureTheory intervalIntegral Set Filter
open scoped Interval

noncomputable section

namespace RoundedClocksExt.LZ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Hadamard's weighted average `s ↦ ∫₀¹ t^k f(c + (s - c) t) dt`. -/
def hadAvg (f : ℝ → E) (c : ℝ) (k : ℕ) (s : ℝ) : E :=
  ∫ t in (0 : ℝ)..1, (t ^ k) • f (c + (s - c) * t)

theorem continuous_hadAvg {f : ℝ → E} (hf : Continuous f) (c : ℝ) (k : ℕ) :
    Continuous (hadAvg f c k) := by
  have h : Continuous (fun p : ℝ × ℝ => (p.2 ^ k) • f (c + (p.1 - c) * p.2)) := by fun_prop
  exact continuous_parametric_intervalIntegral_of_continuous' (μ := volume) h 0 1

/-- Differentiation under the integral sign: `(hadAvg f c k)' = hadAvg f' c (k + 1)`. -/
theorem hasDerivAt_hadAvg {f : ℝ → E} (hf : ContDiff ℝ 1 f) (c : ℝ) (k : ℕ) (s : ℝ) :
    HasDerivAt (hadAvg f c k) (hadAvg (deriv f) c (k + 1) s) s := by
  have hf' : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hfc : Continuous f := hf.continuous
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall c (|s - c| + 1)).exists_bound_of_continuousOn hf'.continuousOn
  have hbound : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ι (0 : ℝ) 1 → ∀ x ∈ Metric.ball s 1,
      ‖(t ^ (k + 1)) • deriv f (c + (x - c) * t)‖ ≤ C := by
    refine ae_of_all _ fun t ht x hx => ?_
    rw [uIoc_of_le zero_le_one] at ht
    have hx' : |x - s| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
    have hxc : |x - c| ≤ |s - c| + 1 := by
      calc |x - c| = |(x - s) + (s - c)| := by ring_nf
        _ ≤ |x - s| + |s - c| := abs_add_le _ _
        _ ≤ |s - c| + 1 := by linarith
    have h1 : c + (x - c) * t ∈ Metric.closedBall c (|s - c| + 1) := by
      rw [Metric.mem_closedBall, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos ht.1]
      calc |x - c| * t ≤ |x - c| * 1 := by gcongr; exact ht.2
        _ ≤ _ := by linarith
    calc ‖(t ^ (k + 1)) • deriv f (c + (x - c) * t)‖
        = |t| ^ (k + 1) * ‖deriv f (c + (x - c) * t)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_pow]
      _ ≤ 1 * C := by
          gcongr
          · exact pow_le_one₀ (abs_nonneg t) (by rw [abs_of_pos ht.1]; exact ht.2)
          · exact hC _ h1
      _ = C := one_mul C
  have hdiff : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ι (0 : ℝ) 1 → ∀ x ∈ Metric.ball s 1,
      HasDerivAt (fun x => (t ^ k) • f (c + (x - c) * t))
        ((t ^ (k + 1)) • deriv f (c + (x - c) * t)) x := by
    refine ae_of_all _ fun t _ x _ => ?_
    have h1 : HasDerivAt (fun x => c + (x - c) * t) t x := by
      simpa using (((hasDerivAt_id x).sub_const c).mul_const t).const_add c
    have h2 : HasDerivAt (fun x => (t ^ k) • f (c + (x - c) * t))
        ((t ^ k) • (t • deriv f (c + (x - c) * t))) x :=
      ((hfd _).hasDerivAt.scomp x h1).const_smul (t ^ k)
    simpa only [smul_smul, ← pow_succ] using h2
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := 0) (b := 1)
    (F := fun x t => (t ^ k) • f (c + (x - c) * t))
    (F' := fun x t => (t ^ (k + 1)) • deriv f (c + (x - c) * t))
    (x₀ := s) (s := Metric.ball s 1) (bound := fun _ => C)
    (Metric.ball_mem_nhds s one_pos)
    (Eventually.of_forall fun x =>
      (by fun_prop : Continuous fun t : ℝ => (t ^ k) • f (c + (x - c) * t)).aestronglyMeasurable)
    ((by fun_prop : Continuous fun t : ℝ => (t ^ k) • f (c + (s - c) * t)).intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun t : ℝ =>
      (t ^ (k + 1)) • deriv f (c + (s - c) * t)).aestronglyMeasurable)
    hbound intervalIntegral.intervalIntegrable_const hdiff
  exact key.2

/-- The weighted averages of a `C^n` function are `C^n`. -/
theorem contDiff_hadAvg : ∀ (n : ℕ) {f : ℝ → E}, ContDiff ℝ n f → ∀ (c : ℝ) (k : ℕ),
    ContDiff ℝ n (hadAvg f c k)
  | 0, _, hf, c, k => contDiff_zero.2 (continuous_hadAvg (contDiff_zero.1 hf) c k)
  | n + 1, f, hf, c, k => by
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.le_add_left 1 n)
    have hd : deriv (hadAvg f c k) = hadAvg (deriv f) c (k + 1) :=
      funext fun s => (hasDerivAt_hadAvg hf1 c k s).deriv
    refine (contDiff_succ_iff_deriv (n := (n : WithTop ℕ∞))).mpr
      ⟨fun s => (hasDerivAt_hadAvg hf1 c k s).differentiableAt, fun h => by simp at h, ?_⟩
    rw [hd]
    exact contDiff_hadAvg n (contDiff_succ_iff_deriv.mp hf).2.2 c (k + 1)

/-- Hadamard's lemma: the divided difference is the average of the derivative. -/
theorem dslope_eq_hadAvg [CompleteSpace E] {f : ℝ → E} (hf : ContDiff ℝ 1 f) (c s : ℝ) :
    dslope f c s = hadAvg (deriv f) c 0 s := by
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  simp only [hadAvg, pow_zero, one_smul]
  rcases eq_or_ne s c with rfl | hs
  · simp [dslope_same, intervalIntegral.integral_const]
  · rw [dslope_of_ne _ hs, slope_def_module,
      intervalIntegral.integral_comp_add_mul (fun x => deriv f x) (sub_ne_zero.2 hs),
      intervalIntegral.integral_deriv_eq_sub (fun x _ => hfd x)
        ((hf.continuous_deriv le_rfl).intervalIntegrable _ _)]
    simp

/-- The divided difference of a `C^{n+1}` function is `C^n`. -/
theorem contDiff_dslope [CompleteSpace E] {n : ℕ} {f : ℝ → E} (hf : ContDiff ℝ (n + 1 : ℕ) f) (c : ℝ) :
    ContDiff ℝ n (dslope f c) := by
  have h1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.le_add_left 1 n)
  rw [show dslope f c = hadAvg (deriv f) c 0 from funext (dslope_eq_hadAvg h1 c)]
  exact contDiff_hadAvg n (contDiff_succ_iff_deriv.mp hf).2.2 c 0

/-- Hadamard factorization at a critical point: `Φ s = Φ c + (s - c)² q s`, `q ∈ C^n`, `q c = Φ''(c)/2`. -/
theorem morse_factor {Φ : ℝ → ℝ} {n : ℕ} (hΦ : ContDiff ℝ (n + 2 : ℕ) Φ) {c : ℝ}
    (hc : deriv Φ c = 0) :
    ContDiff ℝ n (dslope (dslope Φ c) c) ∧
      (∀ s, Φ s = Φ c + (s - c) ^ 2 * dslope (dslope Φ c) c s) ∧
      dslope (dslope Φ c) c c = deriv (deriv Φ) c / 2 := by
  have h2 : ContDiff ℝ 2 Φ := hΦ.of_le (by exact_mod_cast (show 2 ≤ n + 2 by omega))
  have hd1 : ContDiff ℝ 1 (deriv Φ) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) Φ from h2)).2.2
  refine ⟨contDiff_dslope (contDiff_dslope (n := n + 1) hΦ c) c, fun s => ?_, ?_⟩
  · have e1 := sub_smul_dslope Φ c s
    have e2 := sub_smul_dslope (dslope Φ c) c s
    rw [dslope_same, hc] at e2
    simp only [smul_eq_mul] at e1 e2
    linear_combination -e1 - (s - c) * e2
  · rw [dslope_same, show dslope Φ c = hadAvg (deriv Φ) c 0 from
      funext (dslope_eq_hadAvg (h2.of_le (by norm_num)) c), (hasDerivAt_hadAvg hd1 c 0 c).deriv]
    simp only [hadAvg, sub_self, zero_mul, add_zero, zero_add, pow_one, smul_eq_mul,
      intervalIntegral.integral_mul_const, integral_id]
    ring

/-- The Morse variable `x s = (s - c) √(2 q s / v)`, `q = dslope (dslope Φ c) c`. -/
def morseVar (Φ : ℝ → ℝ) (c v : ℝ) (s : ℝ) : ℝ :=
  (s - c) * √(2 * (dslope (dslope Φ c) c s / v))

/-- On a set where `q / v > 0`, the Morse variable is `C^n` and `Φ = Φ c + (v/2) x²`. -/
theorem morse_variable {Φ : ℝ → ℝ} {n : ℕ} (hΦ : ContDiff ℝ (n + 2 : ℕ) Φ) {c v : ℝ}
    (hv : v ≠ 0) (hc : deriv Φ c = 0) {S : Set ℝ}
    (hS : ∀ s ∈ S, 0 < dslope (dslope Φ c) c s / v) :
    ContDiffOn ℝ n (morseVar Φ c v) S ∧ ∀ s ∈ S, Φ s = Φ c + v / 2 * morseVar Φ c v s ^ 2 := by
  obtain ⟨hq, hfac, -⟩ := morse_factor hΦ hc
  refine ⟨(contDiffOn_id.sub contDiffOn_const).mul
    (ContDiffOn.sqrt (contDiffOn_const.mul (hq.contDiffOn.div_const v))
      fun s hs => (mul_pos two_pos (hS s hs)).ne'), fun s hs => ?_⟩
  rw [morseVar, mul_pow, Real.sq_sqrt (mul_pos two_pos (hS s hs)).le, hfac s]
  field_simp

/-- Removable singularity: for `g c = 0 = h c`, `g = h • ((dslope h c)⁻¹ • dslope g c)` where
`dslope h c ≠ 0`, and the quotient is `C^n` there when `g, h ∈ C^{n+1}`. -/
theorem removable_quotient [CompleteSpace E] {n : ℕ} {g : ℝ → E} {h : ℝ → ℝ} (hg : ContDiff ℝ (n + 1 : ℕ) g)
    (hh : ContDiff ℝ (n + 1 : ℕ) h) {c : ℝ} (hg0 : g c = 0) (hh0 : h c = 0) {S : Set ℝ}
    (hS : ∀ s ∈ S, dslope h c s ≠ 0) :
    ContDiffOn ℝ n (fun s => (dslope h c s)⁻¹ • dslope g c s) S ∧
      ∀ s ∈ S, g s = h s • ((dslope h c s)⁻¹ • dslope g c s) := by
  refine ⟨((contDiff_dslope hh c).contDiffOn.inv hS).smul (contDiff_dslope hg c).contDiffOn,
    fun s hs => ?_⟩
  have e1 := sub_smul_dslope g c s
  have e2 := sub_smul_dslope h c s
  rw [hg0, sub_zero] at e1
  rw [hh0, sub_zero, smul_eq_mul] at e2
  have : h s • ((dslope h c s)⁻¹ • dslope g c s) = (s - c) • dslope g c s := by
    rw [smul_smul, ← e2, mul_assoc, mul_inv_cancel₀ (hS s hs), mul_one]
  rw [this, e1]

open Complex Real in
/-- **Lemma `sp` of lz.tex with the regularity discharged.** Let `Φ ∈ C⁵`, `a ∈ C²` (on `ℝ`), `c ∈ (0,1)` the only
critical point (`Φ'(c) = 0`, `dslope Φ' c ≠ 0` everywhere), `v = Φ''(c) ≠ 0`, and `Φ - Φ(c)` of the sign of `v`
(`q / v > 0`, `q = dslope (dslope Φ c) c`). With the Morse variable `x = morseVar Φ c v` and the remainder
`r = (dslope Φ' c)⁻¹ • dslope (a - a(c) x' e^{-x²}) c` (both `C¹` by Hadamard's lemma),
`‖∫₀¹ a e^{iTΦ} − a(c) e^{iTΦ(c)} e^{iπ sgn(μ)/4} √(π/|μ|)‖ ≤ (the explicit O(1/T) bound)`, `μ = Tv/2`. -/
theorem norm_integral_stationary_phase_of_contDiff {T : ℝ} (hT : T ≠ 0) {Φ : ℝ → ℝ}
    (hΦ : ContDiff ℝ 5 Φ) {a : ℝ → ℂ} (ha : ContDiff ℝ 2 a) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hc : deriv Φ c = 0) (hv : deriv (deriv Φ) c ≠ 0)
    (hq : ∀ s, 0 < dslope (dslope Φ c) c s / deriv (deriv Φ) c)
    (hd : ∀ s, dslope (deriv Φ) c s ≠ 0) :
    let v := deriv (deriv Φ) c
    let x := morseVar Φ c v
    let r : ℝ → ℂ := fun s => (dslope (deriv Φ) c s)⁻¹ •
      dslope (fun s => a s - a c * ((deriv x s : ℝ) : ℂ) * cexp (-(x s : ℂ) ^ 2)) c s
    ‖(∫ s in (0 : ℝ)..1, a s * cexp (I * T * Φ s)) -
        a c * cexp (I * T * Φ c) * fresnelValue (T * v / 2)‖ ≤
      ‖a c‖ * (1 / (|T * v / 2| * x 1) + 1 / (|T * v / 2| * (-x 0)) +
          √2 * π / ((T * v / 2) ^ 2 * √(π / |T * v / 2|))) +
        (‖r 0‖ + ‖r 1‖ + ∫ s in (0 : ℝ)..1, ‖deriv r s‖) / |T| := by
  intro v x r
  obtain ⟨hxC, hΦx⟩ := morse_variable (n := 3) (S := univ) (hΦ.of_le (by norm_num)) hv hc
    (fun s _ => hq s)
  obtain ⟨hqC, -, hqc⟩ := morse_factor (n := 3) (hΦ.of_le (by norm_num)) hc
  have hx3 : ContDiff ℝ (2 + 1) x := (contDiffOn_univ.1 hxC).of_le (by norm_num)
  have hx' : ContDiff ℝ 2 (deriv x) := hx3.deriv'
  have hφ2 : ContDiff ℝ 2 (deriv Φ) := (hΦ.of_le (by norm_num) : ContDiff ℝ (2 + 1) Φ).deriv'
  -- `x(c) = 0` and `x'(c) = 1`
  set w : ℝ → ℝ := fun s => √(2 * (dslope (dslope Φ c) c s / v)) with hw
  have hwc : w c = 1 := by
    simp only [hw, hqc]
    rw [show 2 * (deriv (deriv Φ) c / 2 / v) = 1 by simp only [v]; field_simp, Real.sqrt_one]
  have hwd : DifferentiableAt ℝ w c :=
    ((contDiff_const.mul (hqC.div_const v)).contDiffAt.sqrt
      (mul_pos two_pos (hq c)).ne').differentiableAt (by norm_num)
  have hxd : HasDerivAt x 1 c := by
    have := ((hasDerivAt_id c).sub_const c).mul hwd.hasDerivAt
    simpa [hwc] using this
  have hxc : x c = 0 := by simp [x, morseVar]
  -- the amplitude remainder
  set g : ℝ → ℂ := fun s => a s - a c * ((deriv x s : ℝ) : ℂ) * cexp (-(x s : ℂ) ^ 2) with hgdef
  have hxC2 : ContDiff ℝ 2 (fun s => (x s : ℂ)) := ofRealCLM.contDiff.comp (hx3.of_le (by norm_num))
  have hx'C : ContDiff ℝ 2 (fun s => ((deriv x s : ℝ) : ℂ)) := ofRealCLM.contDiff.comp hx'
  have hg2 : ContDiff ℝ 2 g :=
    ha.sub ((contDiff_const.mul hx'C).mul
      ((Complex.contDiff_exp.restrict_scalars (𝕜 := ℝ) (𝕜' := ℂ)).comp (hxC2.pow 2).neg))
  have hg0 : g c = 0 := by simp [hgdef, hxd.deriv, hxc]
  obtain ⟨hrC, hrep⟩ := removable_quotient (n := 1) (E := ℂ) (S := univ)
    (hg2.of_le (by norm_num)) (hφ2.of_le (by norm_num)) hg0 hc (fun s _ => hd s)
  have hr1 : ContDiff ℝ 1 r := (contDiffOn_univ.1 hrC).of_le (by norm_num)
  have hpos : ∀ s, 0 < √(2 * (dslope (dslope Φ c) c s / v)) :=
    fun s => Real.sqrt_pos.2 (mul_pos two_pos (hq s))
  have hx0 : x 0 < 0 := by
    change (0 - c) * √(2 * (dslope (dslope Φ c) c 0 / v)) < 0
    exact mul_neg_of_neg_of_pos (by linarith) (hpos 0)
  have hx1 : 0 < x 1 := by
    change 0 < (1 - c) * √(2 * (dslope (dslope Φ c) c 1 / v))
    exact mul_pos (by linarith) (hpos 1)
  refine norm_integral_stationary_phase_le hT hv (a c) (x' := deriv x) (φ := deriv Φ)
    (r' := deriv r)
    (fun s _ => ((hx3.differentiable (by norm_num)) s).hasDerivAt) hx'.continuous.continuousOn
    hx0 hx1
    (fun s _ => ((hΦ.differentiable (by norm_num)) s).hasDerivAt) hφ2.continuous.continuousOn
    (fun s _ => hΦx s (mem_univ s))
    (fun s _ => ((hr1.differentiable (by norm_num)) s).hasDerivAt)
    (hr1.continuous_deriv le_rfl).continuousOn (fun s _ => ?_)
  have h := hrep s (mem_univ s)
  rw [Complex.real_smul] at h
  simp only [hgdef] at h
  linear_combination h

end RoundedClocksExt.LZ
