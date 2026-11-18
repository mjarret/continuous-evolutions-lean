/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Topology.Order.Compact
public import RoundedClocksExt.LZMorse

/-!
# Stationary phase with the sign conditions on `[0,1]` only (lz.tex, Lemma `sp`)

`norm_integral_stationary_phase_of_contDiff` (`LZMorse.lean`) asks that `c` be the only critical point
of `Φ` and that `Φ - Φ(c)` have the sign of `v = Φ''(c)` on all of `ℝ`. Only `[0,1]` matters. Both
conditions are open, so by compactness they hold with a margin `3δ` on `[0,1]`, hence on an open set
`W ⊇ [0,1]`. Outside `W` the Morse variable may stop being smooth; we replace it by a globally smooth
`x̃ = (s - c) √(2 ρ(q/v))`, where `ρ` is a smooth floor equal to the identity on `[2δ, ∞)` and `≥ δ`
everywhere (`Real.smoothTransition`). `x̃` agrees with the Morse variable on `W`, so the remainder built
from it agrees there with the remainder of the statement, and nothing in the conclusion changes.
-/

@[expose] public section

open MeasureTheory intervalIntegral Set Filter Topology
open scoped Interval

noncomputable section

namespace RoundedClocksExt.LZ

/-- A smooth floor at `δ`: `δ + (y - δ) σ((y - δ)/δ)` with `σ` the smooth transition. -/
def smoothFloor (δ y : ℝ) : ℝ := δ + (y - δ) * Real.smoothTransition ((y - δ) / δ)

theorem smoothFloor_ge {δ : ℝ} (hδ : 0 < δ) (y : ℝ) : δ ≤ smoothFloor δ y := by
  unfold smoothFloor
  rcases le_or_gt δ y with h | h
  · have := Real.smoothTransition.nonneg ((y - δ) / δ)
    nlinarith
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)]
    simp

theorem smoothFloor_eq {δ : ℝ} (hδ : 0 < δ) {y : ℝ} (hy : 2 * δ ≤ y) : smoothFloor δ y = y := by
  unfold smoothFloor
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith))]
  ring

theorem contDiff_smoothFloor (δ : ℝ) {n : ℕ} : ContDiff ℝ n (smoothFloor δ) := by
  unfold smoothFloor
  have hs : ContDiff ℝ n Real.smoothTransition := Real.smoothTransition.contDiff
  exact contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (hs.comp ((contDiff_id.sub contDiff_const).div_const δ)))

open Complex Real in
/-- **Lemma `sp` of lz.tex, hypotheses on `[0,1]` only.** Let `Φ ∈ C⁵(ℝ)` real, `a ∈ C²(ℝ)` complex,
`c ∈ (0,1)`, `Φ'(c) = 0`, `v = Φ''(c) ≠ 0`. Assume, for `s ∈ [0,1]` only, that `c` is the only critical
point (`dslope Φ' c s ≠ 0`) and that `Φ - Φ(c)` has the sign of `v` (`q(s)/v > 0`,
`q = dslope (dslope Φ c) c`). With the Morse variable `x = morseVar Φ c v` and the remainder
`r = (dslope Φ' c)⁻¹ • dslope (a - a(c) x' e^{-x²}) c`, the conclusion of
`norm_integral_stationary_phase_of_contDiff` holds. -/
theorem norm_integral_stationary_phase_of_contDiff_Icc {T : ℝ} (hT : T ≠ 0) {Φ : ℝ → ℝ}
    (hΦ : ContDiff ℝ 5 Φ) {a : ℝ → ℂ} (ha : ContDiff ℝ 2 a) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hc : deriv Φ c = 0) (hv : deriv (deriv Φ) c ≠ 0)
    (hq : ∀ s ∈ Icc (0 : ℝ) 1, 0 < dslope (dslope Φ c) c s / deriv (deriv Φ) c)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, dslope (deriv Φ) c s ≠ 0) :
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
  have hcI : c ∈ Icc (0 : ℝ) 1 := ⟨hc0.le, hc1.le⟩
  obtain ⟨hqC, -, hqc⟩ := morse_factor (n := 3) (hΦ.of_le (by norm_num)) hc
  set q := dslope (dslope Φ c) c with hqdef
  set qv : ℝ → ℝ := fun s => q s / v with hqvdef
  have hqvC : ContDiff ℝ 3 qv := hqC.div_const v
  have hqvc : qv c = 1 / 2 := by
    simp only [hqvdef, hqc, v]; field_simp
  -- the margin `3δ` on `[0,1]`
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    hqvC.continuous.continuousOn
  set δ := qv s₀ / 3 with hδdef
  have hδ : 0 < δ := div_pos (hq s₀ hs₀) three_pos
  have h3δ : ∀ s ∈ Icc (0 : ℝ) 1, 3 * δ ≤ qv s := fun s hs => by
    have := hmin hs; simp only [mem_setOf_eq] at this; rw [hδdef]; linarith
  -- the open set `W ⊇ [0,1]`
  set W : Set ℝ := {s | 2 * δ < qv s} ∩ {s | dslope (deriv Φ) c s ≠ 0} with hWdef
  have hφ4 : ContDiff ℝ (3 + 1 : ℕ) (deriv Φ) :=
    (hΦ.of_le (by norm_num) : ContDiff ℝ (4 + 1) Φ).deriv'
  have hdC : Continuous (dslope (deriv Φ) c) := (contDiff_dslope (n := 3) hφ4 c).continuous
  have hWo : IsOpen W :=
    (isOpen_lt continuous_const hqvC.continuous).inter (isOpen_ne_fun hdC continuous_const)
  have hIW : Icc (0 : ℝ) 1 ⊆ W := fun s hs => ⟨by
    have := h3δ s hs; show 2 * δ < qv s; linarith, hd s hs⟩
  have hcW : c ∈ W := hIW hcI
  -- the globally smooth Morse variable
  set w : ℝ → ℝ := fun s => √(2 * smoothFloor δ (qv s)) with hwdef
  have hwpos : ∀ s, 0 < 2 * smoothFloor δ (qv s) :=
    fun s => mul_pos two_pos (hδ.trans_le (smoothFloor_ge hδ _))
  have hwC : ContDiff ℝ 3 w :=
    (contDiff_const.mul ((contDiff_smoothFloor δ).comp hqvC)).sqrt fun s => (hwpos s).ne'
  set y : ℝ → ℝ := fun s => (s - c) * w s with hydef
  have hyC : ContDiff ℝ 3 y := (contDiff_id.sub contDiff_const).mul hwC
  have hyx : ∀ s ∈ W, y s = x s := fun s hs => by
    simp only [hydef, hwdef, x, morseVar, smoothFloor_eq hδ hs.1.le]
    rfl
  have hyxe : ∀ s ∈ W, y =ᶠ[𝓝 s] x := fun s hs =>
    eventually_of_mem (hWo.mem_nhds hs) hyx
  have hy' : ∀ s ∈ W, deriv y s = deriv x s := fun s hs => (hyxe s hs).deriv_eq
  have hwc : w c = 1 := by
    show √(2 * smoothFloor δ (qv c)) = 1
    rw [smoothFloor_eq hδ (by have := h3δ c hcI; linarith), hqvc]
    norm_num
  have hyd : HasDerivAt y 1 c := by
    have := ((hasDerivAt_id c).sub_const c).mul ((hwC.differentiable (by norm_num)) c).hasDerivAt
    simpa [hwc] using this
  have hyc : y c = 0 := by simp [hydef]
  -- the global amplitude remainder
  have hy'C : ContDiff ℝ 2 (deriv y) := (hyC : ContDiff ℝ (2 + 1) y).deriv'
  set g : ℝ → ℂ := fun s => a s - a c * ((deriv y s : ℝ) : ℂ) * cexp (-(y s : ℂ) ^ 2) with hgdef
  have hg2 : ContDiff ℝ 2 g :=
    ha.sub ((contDiff_const.mul (ofRealCLM.contDiff.comp hy'C)).mul
      ((Complex.contDiff_exp.restrict_scalars (𝕜 := ℝ) (𝕜' := ℂ)).comp
        ((ofRealCLM.contDiff.comp (hyC.of_le (by norm_num))).pow 2).neg))
  have hg0 : g c = 0 := by simp [hgdef, hyd.deriv, hyc]
  have hφ2 : ContDiff ℝ 2 (deriv Φ) :=
    (hΦ.of_le (by norm_num) : ContDiff ℝ (2 + 1) Φ).deriv'
  obtain ⟨hrC, hrep⟩ := removable_quotient (n := 1) (E := ℂ) (S := W)
    (hg2.of_le (by norm_num)) (hφ2.of_le (by norm_num)) hg0 hc (fun s hs => hs.2)
  set r' : ℝ → ℂ := fun s => (dslope (deriv Φ) c s)⁻¹ • dslope g c s with hr'def
  -- the statement's remainder agrees with `r'` on `W`
  set gx : ℝ → ℂ := fun s => a s - a c * ((deriv x s : ℝ) : ℂ) * cexp (-(x s : ℂ) ^ 2) with hgxdef
  have hggx : ∀ s ∈ W, g s = gx s := fun s hs => by
    simp only [hgdef, hgxdef, hy' s hs, hyx s hs]
  have hggxe : g =ᶠ[𝓝 c] gx := eventually_of_mem (hWo.mem_nhds hcW) hggx
  have hrr : ∀ s ∈ W, r s = r' s := fun s hs => by
    simp only [r, hr'def]
    congr 1
    rcases eq_or_ne s c with rfl | hsc
    · rw [dslope_same, dslope_same, hggxe.deriv_eq]
    · rw [dslope_of_ne _ hsc, dslope_of_ne _ hsc, slope_def_module, slope_def_module,
        hggx s hs, hggx c hcW]
  have hrre : ∀ s ∈ W, r =ᶠ[𝓝 s] r' := fun s hs =>
    eventually_of_mem (hWo.mem_nhds hs) hrr
  have hr'd : ∀ s ∈ W, HasDerivAt r' (deriv r' s) s := fun s hs =>
    ((hrC.contDiffAt (hWo.mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt
  have hr'c : ContinuousOn (deriv r') W := hrC.continuousOn_deriv_of_isOpen hWo le_rfl
  -- the Morse variable on `[0,1]`
  obtain ⟨-, hΦx⟩ := morse_variable (n := 3) (hΦ.of_le (by norm_num)) hv hc hq
  have hx0 : x 0 < 0 := by
    change (0 - c) * √(2 * (dslope (dslope Φ c) c 0 / v)) < 0
    exact mul_neg_of_neg_of_pos (by linarith)
      (Real.sqrt_pos.2 (mul_pos two_pos (hq 0 ⟨le_rfl, zero_le_one⟩)))
  have hx1 : 0 < x 1 := by
    change 0 < (1 - c) * √(2 * (dslope (dslope Φ c) c 1 / v))
    exact mul_pos (by linarith)
      (Real.sqrt_pos.2 (mul_pos two_pos (hq 1 ⟨zero_le_one, le_rfl⟩)))
  have hu : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  refine norm_integral_stationary_phase_le hT hv (a c) (x' := deriv x) (φ := deriv Φ)
    (r' := deriv r) (fun s hs => ?_) ?_ hx0 hx1
    (fun s _ => ((hΦ.differentiable (by norm_num)) s).hasDerivAt) hφ2.continuous.continuousOn
    (fun s hs => hΦx s (hu ▸ hs)) (fun s hs => ?_) ?_ (fun s hs => ?_)
  · rw [hu] at hs
    have hW := hIW hs
    rw [← hy' s hW]
    exact ((hyC.differentiable (by norm_num)) s).hasDerivAt.congr_of_eventuallyEq
      (hyxe s hW).symm
  · rw [hu]
    exact (hy'C.continuous.continuousOn.mono (fun s _ => trivial)).congr
      fun s hs => (hy' s (hIW hs)).symm
  · rw [hu] at hs
    have hW := hIW hs
    rw [(hrre s hW).deriv_eq]
    exact (hr'd s hW).congr_of_eventuallyEq (hrre s hW)
  · rw [hu]
    exact (hr'c.mono hIW).congr fun s hs => (hrre s (hIW hs)).deriv_eq
  · rw [hu] at hs
    have hW := hIW hs
    have h : g s = deriv Φ s • r' s := hrep s hW
    rw [Complex.real_smul, ← hrr s hW, hggx s hW] at h
    simp only [hgxdef] at h
    linear_combination h

end RoundedClocksExt.LZ
