/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# A flat reparametrization (F3, flat-ended route)

`bumpφ s = ∫₀ˢ bumpG`, `bumpG s = e(s) e(1 − s)` with `e = expNegInvGlue`: smooth, constant on `(−∞, 0]` and on
`[1, ∞)`, so every family `c ∘ bumpφ` has all positive-order derivatives zero at `0` and `1`; `∫₀¹ bumpφ'³ > 0`.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace RoundedClocksExt

def bumpG (s : ℝ) : ℝ := expNegInvGlue s * expNegInvGlue (1 - s)

def bumpφ (s : ℝ) : ℝ := ∫ t in (0 : ℝ)..s, bumpG t

theorem contDiff_bumpG : ContDiff ℝ ∞ bumpG :=
  expNegInvGlue.contDiff.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id) :
    ContDiff ℝ ∞ fun s : ℝ ↦ expNegInvGlue (1 - s))

theorem continuous_bumpG : Continuous bumpG := contDiff_bumpG.continuous

theorem hasDerivAt_bumpφ (s : ℝ) : HasDerivAt bumpφ (bumpG s) s :=
  intervalIntegral.integral_hasDerivAt_right (continuous_bumpG.intervalIntegrable _ _)
    (continuous_bumpG.stronglyMeasurableAtFilter _ _) continuous_bumpG.continuousAt

theorem deriv_bumpφ : deriv bumpφ = bumpG := funext fun s ↦ (hasDerivAt_bumpφ s).deriv

theorem contDiff_bumpφ : ContDiff ℝ ∞ bumpφ := by
  rw [contDiff_infty_iff_deriv]
  exact ⟨fun s ↦ (hasDerivAt_bumpφ s).differentiableAt, by rw [deriv_bumpφ]; exact contDiff_bumpG⟩

theorem bumpG_eq_zero_of_le {s : ℝ} (hs : s ≤ 0) : bumpG s = 0 := by
  simp [bumpG, expNegInvGlue.zero_of_nonpos hs]

theorem bumpG_eq_zero_of_ge {s : ℝ} (hs : 1 ≤ s) : bumpG s = 0 := by
  simp [bumpG, expNegInvGlue.zero_of_nonpos (by linarith : 1 - s ≤ 0)]

theorem bumpG_nonneg (s : ℝ) : 0 ≤ bumpG s :=
  mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

theorem bumpφ_of_le {s : ℝ} (hs : s ≤ 0) : bumpφ s = 0 := by
  rw [bumpφ, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun x hx ↦ by
    rw [uIcc_of_ge hs] at hx; exact bumpG_eq_zero_of_le hx.2)]
  simp

theorem bumpφ_of_ge {s : ℝ} (hs : 1 ≤ s) : bumpφ s = bumpφ 1 := by
  rw [bumpφ, bumpφ, ← intervalIntegral.integral_add_adjacent_intervals (b := 1)
    (continuous_bumpG.intervalIntegrable _ _) (continuous_bumpG.intervalIntegrable _ _),
    intervalIntegral.integral_congr (a := 1) (g := fun _ ↦ (0 : ℝ)) (fun x hx ↦ by
    rw [uIcc_of_le hs] at hx; exact bumpG_eq_zero_of_ge hx.1)]
  simp

section flat

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]

/-- A smooth function vanishing on an open set has all iterated derivatives zero on its closure. -/
theorem iteratedDeriv_eq_zero_of_eqOn {f : ℝ → M} (hf : ContDiff ℝ ∞ f) {U : Set ℝ} (hU : IsOpen U)
    (h0 : EqOn f 0 U) (k : ℕ) {x : ℝ} (hx : x ∈ closure U) : iteratedDeriv k f x = 0 := by
  have hc : Continuous (iteratedDeriv k f) :=
    hf.continuous_iteratedDeriv k (by exact_mod_cast le_top)
  have hU0 : EqOn (iteratedDeriv k f) 0 U := fun y hy ↦ by
    have he : f =ᶠ[𝓝 y] (fun _ ↦ (0 : M)) :=
      Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz ↦ h0 hz
    rw [he.iteratedDeriv_eq, iteratedDeriv_const]
    rcases k with _ | k
    · simp
    · simp
  exact (EqOn.closure hU0 hc continuous_const) hx

theorem iteratedDeriv_zero_of_const_Iic {H : ℝ → M} (hH : ContDiff ℝ ∞ H) (hc : ∀ s ≤ 0, H s = H 0)
    {k : ℕ} (hk : 1 ≤ k) : iteratedDeriv k H 0 = 0 := by
  have hf : ContDiff ℝ ∞ (fun s ↦ H 0 - H s) := contDiff_const.sub hH
  have h : iteratedDeriv k (fun s ↦ H 0 - H s) 0 = 0 :=
    iteratedDeriv_eq_zero_of_eqOn hf isOpen_Iio (fun s (hs : s ∈ _) ↦ by
      simp [hc s (le_of_lt hs)]) k (by rw [closure_Iio]; exact self_mem_Iic)
  rw [iteratedDeriv_const_sub (by omega), iteratedDeriv_neg] at h
  simpa using h

theorem iteratedDeriv_one_of_const_Ici {H : ℝ → M} (hH : ContDiff ℝ ∞ H) (hc : ∀ s, 1 ≤ s → H s = H 1)
    {k : ℕ} (hk : 1 ≤ k) : iteratedDeriv k H 1 = 0 := by
  have hf : ContDiff ℝ ∞ (fun s ↦ H 1 - H s) := contDiff_const.sub hH
  have h : iteratedDeriv k (fun s ↦ H 1 - H s) 1 = 0 :=
    iteratedDeriv_eq_zero_of_eqOn hf isOpen_Ioi (fun s (hs : s ∈ _) ↦ by
      simp [hc s (le_of_lt hs)]) k (by rw [closure_Ioi]; exact self_mem_Ici)
  rw [iteratedDeriv_const_sub (by omega), iteratedDeriv_neg] at h
  simpa using h

theorem iteratedDeriv_comp_bumpφ_zero {c : ℝ → M} (hc : ContDiff ℝ ∞ c) {k : ℕ} (hk : 1 ≤ k) :
    iteratedDeriv k (fun s ↦ c (bumpφ s)) 0 = 0 :=
  iteratedDeriv_zero_of_const_Iic (hc.comp contDiff_bumpφ)
    (fun s hs ↦ by show c (bumpφ s) = c (bumpφ 0); rw [bumpφ_of_le hs, bumpφ_of_le le_rfl]) hk

theorem iteratedDeriv_comp_bumpφ_one {c : ℝ → M} (hc : ContDiff ℝ ∞ c) {k : ℕ} (hk : 1 ≤ k) :
    iteratedDeriv k (fun s ↦ c (bumpφ s)) 1 = 0 :=
  iteratedDeriv_one_of_const_Ici (hc.comp contDiff_bumpφ) (fun s hs ↦ by show c (bumpφ s) = c (bumpφ 1); rw [bumpφ_of_ge hs]) hk

end flat

theorem iteratedDeriv_bumpG_zero (k : ℕ) : iteratedDeriv k bumpG 0 = 0 :=
  iteratedDeriv_eq_zero_of_eqOn contDiff_bumpG isOpen_Iio (fun s hs ↦ bumpG_eq_zero_of_le (le_of_lt hs)) k
    (by rw [closure_Iio]; exact self_mem_Iic)

theorem iteratedDeriv_bumpG_one (k : ℕ) : iteratedDeriv k bumpG 1 = 0 :=
  iteratedDeriv_eq_zero_of_eqOn contDiff_bumpG isOpen_Ioi (fun s hs ↦ bumpG_eq_zero_of_ge (le_of_lt hs)) k
    (by rw [closure_Ioi]; exact self_mem_Ici)

theorem integral_bumpG_cube_pos : 0 < ∫ s in (0 : ℝ)..1, bumpG s ^ 3 := by
  have hpos : 0 < bumpG (1 / 2) ^ 3 := by
    apply pow_pos
    exact mul_pos (expNegInvGlue.pos_of_pos (by norm_num)) (expNegInvGlue.pos_of_pos (by norm_num))
  exact intervalIntegral.integral_pos (by norm_num) (continuous_bumpG.pow 3).continuousOn
    (fun x _ ↦ pow_nonneg (bumpG_nonneg x) 3) ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hpos⟩

end RoundedClocksExt
