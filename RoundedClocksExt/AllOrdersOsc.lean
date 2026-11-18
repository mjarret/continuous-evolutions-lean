/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersFoldReg

/-!
# Oscillatory Duhamel (resonance.tex, Lemma `osc`): one component

On a component `[l, r]` of `{|f| ≥ δ}` the oscillating factor `e^{iTΦ}`, `Φ' = f`, is
`(iTf)⁻¹ ∂ₛ e^{iTΦ}`, and integration by parts gives
`‖∫_l^r e^{iTΦ} α G‖ ≤ (2‖α‖_∞ + ∫|α'| + ‖α‖_∞ ∫‖G'‖)/(Tδ) + (‖α‖_∞/T) ∫ |f'|/f²`
for `‖G‖ ≤ 1` (`osc_interval_bound`). With `G = E_{pq} Z` (`‖G'‖ ≤ ‖Y‖`) this is the component term of
Lemma `osc`, with `Var_{[l,r]}(1/f) = ∫_l^r |f'|/f²` for `f ∈ C¹` of constant sign.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **Lemma `osc`, the component estimate.** -/
theorem osc_interval_bound {l r T δ A : ℝ} (hlr : l ≤ r) (hT : 0 < T) (hδ : 0 < δ)
    {Φ f f' : ℝ → ℝ} {α α' : ℝ → ℂ} {G G' : ℝ → 𝕄}
    (hΦ : ∀ s ∈ Icc l r, HasDerivAt Φ (f s) s)
    (hf : ∀ s ∈ Icc l r, HasDerivAt f (f' s) s) (hf'c : ContinuousOn f' (Icc l r))
    (hα : ∀ s ∈ Icc l r, HasDerivAt α (α' s) s) (hα'c : ContinuousOn α' (Icc l r))
    (hG : ∀ s ∈ Icc l r, HasDerivAt G (G' s) s) (hG'c : ContinuousOn G' (Icc l r))
    (hfδ : ∀ s ∈ Icc l r, δ ≤ |f s|) (hαA : ∀ s ∈ Icc l r, ‖α s‖ ≤ A)
    (hG1 : ∀ s ∈ Icc l r, ‖G s‖ ≤ 1) :
    ‖∫ s in l..r, (Complex.exp (I * T * Φ s) * α s) • G s‖ ≤
      (2 * A + (∫ s in l..r, ‖α' s‖) + A * ∫ s in l..r, ‖G' s‖) / (T * δ) +
        A / T * ∫ s in l..r, |f' s| / f s ^ 2 := by
  have huIcc : uIcc l r = Icc l r := uIcc_of_le hlr
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hαA l ⟨le_rfl, hlr⟩)
  have hf0 : ∀ s ∈ Icc l r, f s ≠ 0 := fun s hs h ↦ by
    have := hfδ s hs; rw [h, abs_zero] at this; linarith
  have hfc : ContinuousOn f (Icc l r) := fun s hs ↦ (hf s hs).continuousAt.continuousWithinAt
  have hΦc : ContinuousOn Φ (Icc l r) := fun s hs ↦ (hΦ s hs).continuousAt.continuousWithinAt
  have hαc : ContinuousOn α (Icc l r) := fun s hs ↦ (hα s hs).continuousAt.continuousWithinAt
  have hGc : ContinuousOn G (Icc l r) := fun s hs ↦ (hG s hs).continuousAt.continuousWithinAt
  -- the oscillating factor `u = e^{iTΦ}` and `u' = u · iTf`
  set u : ℝ → ℂ := fun s ↦ Complex.exp (I * T * Φ s) with hudef
  set k : ℝ → ℂ := fun s ↦ I * T * (f s : ℂ) with hkdef
  have hk0 : ∀ s ∈ Icc l r, k s ≠ 0 := fun s hs ↦ by
    simp only [hkdef]
    exact mul_ne_zero (mul_ne_zero I_ne_zero (by exact_mod_cast hT.ne')) (by exact_mod_cast hf0 s hs)
  have hu : ∀ s ∈ Icc l r, HasDerivAt u (u s * k s) s := by
    intro s hs
    have h1 := ((hΦ s hs).ofReal_comp).const_mul (I * T)
    exact h1.cexp
  have hk : ∀ s ∈ Icc l r, HasDerivAt k (I * T * (f' s : ℂ)) s := fun s hs ↦
    ((hf s hs).ofReal_comp).const_mul (I * T)
  -- `v = (iTf)⁻¹ α G`
  set c : ℝ → ℂ := fun s ↦ (k s)⁻¹ * α s with hcdef
  set c' : ℝ → ℂ := fun s ↦ -(I * T * (f' s : ℂ)) / k s ^ 2 * α s + (k s)⁻¹ * α' s with hc'def
  have hc : ∀ s ∈ Icc l r, HasDerivAt c (c' s) s := fun s hs ↦ by
    have h1 : HasDerivAt (fun s ↦ (k s)⁻¹) (-(I * T * (f' s : ℂ)) / k s ^ 2) s := by
      have := (hasDerivAt_inv (hk0 s hs)).comp s (hk s hs)
      convert this using 1; ring
    exact h1.mul (hα s hs)
  set v : ℝ → 𝕄 := fun s ↦ c s • G s with hvdef
  set v' : ℝ → 𝕄 := fun s ↦ c' s • G s + c s • G' s with hv'def
  have hv : ∀ s ∈ Icc l r, HasDerivAt v (v' s) s := fun s hs ↦ by
    convert (hc s hs).smul (hG s hs) using 1; exact add_comm _ _
  -- continuity
  have hkc : ContinuousOn k (Icc l r) :=
    continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hfc)
  have huc : ContinuousOn u (Icc l r) :=
    Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hΦc))
  have hkinv : ContinuousOn (fun s ↦ (k s)⁻¹) (Icc l r) := hkc.inv₀ hk0
  have hcc : ContinuousOn c (Icc l r) := hkinv.mul hαc
  have hc'c : ContinuousOn c' (Icc l r) :=
    (((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hf'c)).neg.div
      (hkc.pow 2) (fun s hs ↦ pow_ne_zero 2 (hk0 s hs))).mul hαc).add (hkinv.mul hα'c)
  have hv'c : ContinuousOn v' (Icc l r) := (hc'c.smul hGc).add (hcc.smul hG'c)
  have hu'c : ContinuousOn (fun s ↦ u s * k s) (Icc l r) := huc.mul hkc
  -- integration by parts
  have hibp := intervalIntegral.integral_smul_deriv_eq_deriv_smul (a := l) (b := r)
    (u := u) (v := v) (u' := fun s ↦ u s * k s) (v' := v')
    (fun s hs ↦ hu s (by rwa [huIcc] at hs)) (fun s hs ↦ hv s (by rwa [huIcc] at hs))
    (hu'c.intervalIntegrable_of_Icc hlr) (hv'c.intervalIntegrable_of_Icc hlr)
  have hint : ∫ s in l..r, (Complex.exp (I * T * Φ s) * α s) • G s =
      ∫ s in l..r, (u s * k s) • v s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [huIcc] at hs
    simp only [hvdef, hcdef, hudef, smul_smul]
    congr 1
    field_simp [hk0 s hs]
  rw [hint, show ∫ s in l..r, (u s * k s) • v s =
      u r • v r - u l • v l - ∫ s in l..r, u s • v' s by rw [hibp]; abel]
  -- bounds
  have hnu : ∀ s, ‖u s‖ = 1 := fun s ↦ by
    simp only [hudef]
    rw [show I * (T : ℂ) * (Φ s : ℂ) = ((T * Φ s : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hnk : ∀ s ∈ Icc l r, T * δ ≤ ‖k s‖ := fun s hs ↦ by
    simp only [hkdef, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul,
      abs_of_pos hT]
    exact mul_le_mul_of_nonneg_left (hfδ s hs) hT.le
  have hTδ : 0 < T * δ := mul_pos hT hδ
  have hnc : ∀ s ∈ Icc l r, ‖c s‖ ≤ A / (T * δ) := fun s hs ↦ by
    simp only [hcdef, norm_mul, norm_inv]
    rw [div_eq_inv_mul]
    exact mul_le_mul (inv_anti₀ hTδ (hnk s hs)) (hαA s hs) (norm_nonneg _)
      (inv_nonneg.mpr hTδ.le)
  have hnv : ∀ s ∈ Icc l r, ‖v s‖ ≤ A / (T * δ) := fun s hs ↦ by
    simp only [hvdef]
    rw [norm_smul]
    calc ‖c s‖ * ‖G s‖ ≤ A / (T * δ) * 1 :=
          mul_le_mul (hnc s hs) (hG1 s hs) (norm_nonneg _) (by positivity)
      _ = A / (T * δ) := mul_one _
  -- the bound on `‖v'‖`
  set g : ℝ → ℝ := fun s ↦ ‖α' s‖ / (T * δ) + A / T * (|f' s| / f s ^ 2) + A / (T * δ) * ‖G' s‖
    with hgdef
  have hnv' : ∀ s ∈ Icc l r, ‖u s • v' s‖ ≤ g s := by
    intro s hs
    rw [norm_smul, hnu, one_mul]
    simp only [hv'def, hgdef]
    have hks : ‖k s‖ = T * |f s| := by
      simp only [hkdef, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul,
        abs_of_pos hT]
    have hfs : 0 < |f s| := abs_pos.mpr (hf0 s hs)
    have hc' : ‖c' s‖ ≤ ‖α' s‖ / (T * δ) + A / T * (|f' s| / f s ^ 2) := by
      simp only [hc'def]
      refine (norm_add_le _ _).trans ?_
      rw [add_comm]
      gcongr
      · rw [norm_mul, norm_inv, hks, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hTδ (by nlinarith [hfδ s hs]))
          (norm_nonneg _)
      · rw [norm_mul, norm_div, norm_neg, norm_pow, hks]
        simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul,
          abs_of_pos hT]
        have hf2 : f s ^ 2 = |f s| ^ 2 := (sq_abs _).symm
        rw [hf2]
        calc T * |f' s| / (T * |f s|) ^ 2 * ‖α s‖ = ‖α s‖ / T * (|f' s| / |f s| ^ 2) := by
              field_simp
          _ ≤ A / T * (|f' s| / |f s| ^ 2) := by
              gcongr
              exact hαA s hs
    calc ‖c' s • G s + c s • G' s‖ ≤ ‖c' s‖ * ‖G s‖ + ‖c s‖ * ‖G' s‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul]
      _ ≤ (‖α' s‖ / (T * δ) + A / T * (|f' s| / f s ^ 2)) * 1 + A / (T * δ) * ‖G' s‖ := by
          gcongr
          · exact hG1 s hs
          · exact hnc s hs
      _ = _ := by ring
  have hgc : ContinuousOn g (Icc l r) := by
    simp only [hgdef]
    refine ((hα'c.norm.div_const _).add (continuousOn_const.mul ?_)).add
      (continuousOn_const.mul hG'c.norm)
    exact hf'c.abs.div (hfc.pow 2) (fun s hs ↦ pow_ne_zero 2 (hf0 s hs))
  have hgi : IntervalIntegrable g volume l r := hgc.intervalIntegrable_of_Icc hlr
  have hI : ‖∫ s in l..r, u s • v' s‖ ≤ ∫ s in l..r, g s :=
    intervalIntegral.norm_integral_le_of_norm_le hlr
      (Eventually.of_forall fun s hs ↦ hnv' s ⟨hs.1.le, hs.2⟩) hgi
  have hgint : ∫ s in l..r, g s = (∫ s in l..r, ‖α' s‖) / (T * δ) +
      A / T * (∫ s in l..r, |f' s| / f s ^ 2) + A / (T * δ) * ∫ s in l..r, ‖G' s‖ := by
    simp only [hgdef]
    have i1 : IntervalIntegrable (fun s ↦ ‖α' s‖ / (T * δ)) volume l r :=
      (hα'c.norm.div_const _).intervalIntegrable_of_Icc hlr
    have i2 : IntervalIntegrable (fun s ↦ A / T * (|f' s| / f s ^ 2)) volume l r :=
      (continuousOn_const.mul (hf'c.abs.div (hfc.pow 2)
        (fun s hs ↦ pow_ne_zero 2 (hf0 s hs)))).intervalIntegrable_of_Icc hlr
    have i3 : IntervalIntegrable (fun s ↦ A / (T * δ) * ‖G' s‖) volume l r :=
      (continuousOn_const.mul hG'c.norm).intervalIntegrable_of_Icc hlr
    rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hb1 : ‖u r • v r‖ ≤ A / (T * δ) := by
    rw [norm_smul, hnu, one_mul]; exact hnv r ⟨hlr, le_rfl⟩
  have hb2 : ‖u l • v l‖ ≤ A / (T * δ) := by
    rw [norm_smul, hnu, one_mul]; exact hnv l ⟨le_rfl, hlr⟩
  calc ‖u r • v r - u l • v l - ∫ s in l..r, u s • v' s‖
      ≤ ‖u r • v r‖ + ‖u l • v l‖ + ‖∫ s in l..r, u s • v' s‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_sub_le _ _
    _ ≤ A / (T * δ) + A / (T * δ) + ∫ s in l..r, g s := by gcongr
    _ = (2 * A + (∫ s in l..r, ‖α' s‖) + A * ∫ s in l..r, ‖G' s‖) / (T * δ) +
        A / T * ∫ s in l..r, |f' s| / f s ^ 2 := by
        rw [hgint]
        field_simp
        ring

/-- **Lemma `osc`, one pair: the sum over a partition.** `0 = x₀ ≤ x₁ ≤ ⋯ ≤ x_M = 1`; on the pieces
`[xᵢ, xᵢ₊₁]` with `i ∈ good` one has `|f| ≥ δ` (the components of `{|f| ≥ δ}`), and the other pieces carry
the sublevel set. `N` is the number of good pieces, `∫ y` bounds `∫ ‖G'‖`, and the last sum is
`Var(1/f)` over the good pieces. -/
theorem osc_pieces_bound {T δ A : ℝ} (hT : 0 < T) (hδ : 0 < δ) {M : ℕ} {x : ℕ → ℝ}
    (hx0 : x 0 = 0) (hxM : x M = 1) (hxm : ∀ i < M, x i ≤ x (i + 1)) (good : Finset ℕ)
    {Φ f f' y : ℝ → ℝ} {α α' : ℝ → ℂ} {G G' : ℝ → 𝕄}
    (hΦ : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt Φ (f s) s)
    (hf : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt f (f' s) s) (hf'c : ContinuousOn f' (Icc 0 1))
    (hα : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt α (α' s) s) (hα'c : ContinuousOn α' (Icc 0 1))
    (hG : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt G (G' s) s) (hG'c : ContinuousOn G' (Icc 0 1))
    (hyc : ContinuousOn y (Icc 0 1)) (hG'y : ∀ s ∈ Icc (0:ℝ) 1, ‖G' s‖ ≤ y s)
    (hfδ : ∀ i ∈ good, ∀ s ∈ Icc (x i) (x (i + 1)), δ ≤ |f s|)
    (hαA : ∀ s ∈ Icc (0:ℝ) 1, ‖α s‖ ≤ A) (hG1 : ∀ s ∈ Icc (0:ℝ) 1, ‖G s‖ ≤ 1) :
    ‖∫ s in (0:ℝ)..1, (Complex.exp (I * T * Φ s) * α s) • G s‖ ≤
      (∑ i ∈ (Finset.range M).filter (· ∉ good), ∫ s in x i..x (i + 1), ‖α s‖) +
      (2 * ((Finset.range M).filter (· ∈ good)).card * A + (∫ s in (0:ℝ)..1, ‖α' s‖) +
          A * ∫ s in (0:ℝ)..1, y s) / (T * δ) +
      A / T * ∑ i ∈ (Finset.range M).filter (· ∈ good),
        ∫ s in x i..x (i + 1), |f' s| / f s ^ 2 := by
  have hmono : ∀ i j, i ≤ j → j ≤ M → x i ≤ x j := by
    intro i j hij hjM
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih => exact (ih (by omega)).trans (hxm j (by omega))
  have hsub : ∀ i < M, Icc (x i) (x (i + 1)) ⊆ Icc (0:ℝ) 1 := by
    intro i hi s hs
    have h0 := hmono 0 i (Nat.zero_le _) hi.le
    have h1 := hmono (i + 1) M hi le_rfl
    rw [hx0] at h0; rw [hxM] at h1
    exact ⟨h0.trans hs.1, hs.2.trans h1⟩
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hαA 0 ⟨le_rfl, zero_le_one⟩)
  have hTδ : 0 < T * δ := mul_pos hT hδ
  have hΦc : ContinuousOn Φ (Icc (0:ℝ) 1) := fun s hs ↦ (hΦ s hs).continuousAt.continuousWithinAt
  have hαc : ContinuousOn α (Icc (0:ℝ) 1) := fun s hs ↦ (hα s hs).continuousAt.continuousWithinAt
  have hGc : ContinuousOn G (Icc (0:ℝ) 1) := fun s hs ↦ (hG s hs).continuousAt.continuousWithinAt
  have hnu : ∀ s, ‖Complex.exp (I * T * Φ s)‖ = 1 := fun s ↦ by
    rw [show I * (T : ℂ) * (Φ s : ℂ) = ((T * Φ s : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  set F : ℝ → 𝕄 := fun s ↦ (Complex.exp (I * T * Φ s) * α s) • G s with hFdef
  have hFc : ContinuousOn F (Icc 0 1) :=
    ((Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn hΦc))).mul hαc).smul hGc
  have hFi : ∀ i < M, IntervalIntegrable F volume (x i) (x (i + 1)) := fun i hi ↦
    (hFc.mono (hsub i hi)).intervalIntegrable_of_Icc (hxm i hi)
  have hsplit : ∫ s in (0:ℝ)..1, F s = ∑ i ∈ Finset.range M, ∫ s in x i..x (i + 1), F s := by
    rw [intervalIntegral.sum_integral_adjacent_intervals hFi, hx0, hxM]
  rw [hsplit]
  refine (norm_sum_le _ _).trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M) (· ∈ good)]
  have hbad : ∑ i ∈ (Finset.range M).filter (· ∉ good), ‖∫ s in x i..x (i + 1), F s‖ ≤
      ∑ i ∈ (Finset.range M).filter (· ∉ good), ∫ s in x i..x (i + 1), ‖α s‖ := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hiM : i < M := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    refine intervalIntegral.norm_integral_le_of_norm_le (hxm i hiM)
      (Eventually.of_forall fun s hs ↦ ?_)
      ((hαc.norm.mono (hsub i hiM)).intervalIntegrable_of_Icc (hxm i hiM))
    have hs' : s ∈ Icc (0:ℝ) 1 := hsub i hiM ⟨hs.1.le, hs.2⟩
    simp only [hFdef]
    rw [norm_smul, norm_mul, hnu, one_mul]
    calc ‖α s‖ * ‖G s‖ ≤ ‖α s‖ * 1 := mul_le_mul_of_nonneg_left (hG1 s hs') (norm_nonneg _)
      _ = ‖α s‖ := mul_one _
  have hgood : ∑ i ∈ (Finset.range M).filter (· ∈ good), ‖∫ s in x i..x (i + 1), F s‖ ≤
      ∑ i ∈ (Finset.range M).filter (· ∈ good),
        ((2 * A + (∫ s in x i..x (i + 1), ‖α' s‖) + A * ∫ s in x i..x (i + 1), y s) / (T * δ) +
          A / T * ∫ s in x i..x (i + 1), |f' s| / f s ^ 2) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
    have hiM := Finset.mem_range.mp hi1
    have hs := hsub i hiM
    have hlr := hxm i hiM
    refine (osc_interval_bound hlr hT hδ (fun s h ↦ hΦ s (hs h)) (fun s h ↦ hf s (hs h))
      (hf'c.mono hs) (fun s h ↦ hα s (hs h)) (hα'c.mono hs) (fun s h ↦ hG s (hs h))
      (hG'c.mono hs) (hfδ i hi2) (fun s h ↦ hαA s (hs h)) (fun s h ↦ hG1 s (hs h))).trans ?_
    have hGy : ∫ s in x i..x (i + 1), ‖G' s‖ ≤ ∫ s in x i..x (i + 1), y s :=
      intervalIntegral.integral_mono_on hlr
        ((hG'c.mono hs).norm.intervalIntegrable_of_Icc hlr)
        ((hyc.mono hs).intervalIntegrable_of_Icc hlr) (fun s h ↦ hG'y s (hs h))
    have := mul_le_mul_of_nonneg_left hGy hA0
    exact add_le_add_left (div_le_div_of_nonneg_right (by linarith) hTδ.le) _
  have hnn : ∀ g : ℝ → ℝ, (∀ s ∈ Icc (0:ℝ) 1, 0 ≤ g s) → ContinuousOn g (Icc 0 1) →
      ∑ i ∈ (Finset.range M).filter (· ∈ good), ∫ s in x i..x (i + 1), g s ≤
        ∫ s in (0:ℝ)..1, g s := by
    intro g hg0 hgc
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := g)
      (a := x) (n := M) fun i hi ↦ (hgc.mono (hsub i hi)).intervalIntegrable_of_Icc (hxm i hi)
    rw [hx0, hxM] at h
    rw [← h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i hi _ ↦
      intervalIntegral.integral_nonneg (hxm i (Finset.mem_range.mp hi)) fun s hs ↦
        hg0 s (hsub i (Finset.mem_range.mp hi) hs)
  have hga := hnn (fun s ↦ ‖α' s‖) (fun _ _ ↦ norm_nonneg _) hα'c.norm
  have hgy := hnn y (fun s hs ↦ (norm_nonneg _).trans (hG'y s hs)) hyc
  have key : ∑ i ∈ (Finset.range M).filter (· ∈ good),
        ((2 * A + (∫ s in x i..x (i + 1), ‖α' s‖) + A * ∫ s in x i..x (i + 1), y s) / (T * δ) +
          A / T * ∫ s in x i..x (i + 1), |f' s| / f s ^ 2) =
      (2 * ((Finset.range M).filter (· ∈ good)).card * A +
        (∑ i ∈ (Finset.range M).filter (· ∈ good), ∫ s in x i..x (i + 1), ‖α' s‖) +
        A * ∑ i ∈ (Finset.range M).filter (· ∈ good), ∫ s in x i..x (i + 1), y s) / (T * δ) +
      A / T * ∑ i ∈ (Finset.range M).filter (· ∈ good),
        ∫ s in x i..x (i + 1), |f' s| / f s ^ 2 := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    simp only [← Finset.mul_sum]
    ring
  have hfin : (2 * ((Finset.range M).filter (· ∈ good)).card * A +
        (∑ i ∈ (Finset.range M).filter (· ∈ good), ∫ s in x i..x (i + 1), ‖α' s‖) +
        A * ∑ i ∈ (Finset.range M).filter (· ∈ good), ∫ s in x i..x (i + 1), y s) / (T * δ) ≤
      (2 * ((Finset.range M).filter (· ∈ good)).card * A + (∫ s in (0:ℝ)..1, ‖α' s‖) +
          A * ∫ s in (0:ℝ)..1, y s) / (T * δ) :=
    div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hgy hA0]) hTδ.le
  linarith [hgood, hbad, key, hfin]

/-- The matrix unit `E_{pq}` has operator norm `1`. -/
theorem norm_single_one (p q : Fin d) : ‖(Matrix.single p q (1:ℂ) : 𝕄)‖ = 1 := by
  have h : ‖(Matrix.single p q (1:ℂ) : 𝕄)‖ * ‖(Matrix.single p q (1:ℂ) : 𝕄)‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.conjTranspose_single, star_one,
      Matrix.single_mul_single_same, one_mul, ← Matrix.diagonal_single, Matrix.l2_opNorm_diagonal,
      Pi.norm_single, norm_one]
  rcases mul_self_eq_one_iff.mp h with h1 | h1
  · exact h1
  · linarith [norm_nonneg (Matrix.single p q (1:ℂ) : 𝕄)]

/-- **Lemma `osc` (Oscillatory Duhamel).** `Y_{pq} = e^{iTΦ_{pq}} α_{pq}` off the diagonal (`Φ_{pq}' = f_{pq}`),
`Z' = -YZ`, `Z(0) = 1`, `‖Z‖ ≤ 1` (e.g. `Z` unitary). For each pair a partition
`0 = x₀ ≤ ⋯ ≤ x_M = 1` whose `good` pieces carry `|f_{pq}| ≥ δ_{pq}` (the components of the complement of
the sublevel set, `N_{pq}` of them); the bad pieces carry the sublevel integral, and the last sum is
`Var(1/f_{pq})` over the good pieces. -/
theorem lem_osc {T : ℝ} (hT : 0 < T)
    {Φ f f' : Fin d → Fin d → ℝ → ℝ} {α α' : Fin d → Fin d → ℝ → ℂ}
    {δ A : Fin d → Fin d → ℝ} {M : Fin d → Fin d → ℕ} {x : Fin d → Fin d → ℕ → ℝ}
    (good : Fin d → Fin d → Finset ℕ) {Y Z : ℝ → 𝕄}
    (hY : ∀ s ∈ Icc (0:ℝ) 1, Y s = ∑ p, ∑ q,
      if p = q then 0 else (Complex.exp (I * T * Φ p q s) * α p q s) • Matrix.single p q (1:ℂ))
    (hZ : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt Z (-(Y s * Z s)) s) (hZ0 : Z 0 = 1)
    (hZ1 : ∀ s ∈ Icc (0:ℝ) 1, ‖Z s‖ ≤ 1)
    (hδ : ∀ p q, p ≠ q → 0 < δ p q)
    (hx0 : ∀ p q, p ≠ q → x p q 0 = 0) (hxM : ∀ p q, p ≠ q → x p q (M p q) = 1)
    (hxm : ∀ p q, p ≠ q → ∀ i < M p q, x p q i ≤ x p q (i + 1))
    (hΦ : ∀ p q, p ≠ q → ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (Φ p q) (f p q s) s)
    (hf : ∀ p q, p ≠ q → ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (f p q) (f' p q s) s)
    (hf'c : ∀ p q, p ≠ q → ContinuousOn (f' p q) (Icc 0 1))
    (hα : ∀ p q, p ≠ q → ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (α p q) (α' p q s) s)
    (hα'c : ∀ p q, p ≠ q → ContinuousOn (α' p q) (Icc 0 1))
    (hfδ : ∀ p q, p ≠ q → ∀ i ∈ good p q, ∀ s ∈ Icc (x p q i) (x p q (i + 1)),
      δ p q ≤ |f p q s|)
    (hαA : ∀ p q, p ≠ q → ∀ s ∈ Icc (0:ℝ) 1, ‖α p q s‖ ≤ A p q) :
    ‖Z 1 - 1‖ ≤ ∑ p, ∑ q, if p = q then 0 else
      ((∑ i ∈ (Finset.range (M p q)).filter (· ∉ good p q),
          ∫ s in x p q i..x p q (i + 1), ‖α p q s‖) +
        (2 * ((Finset.range (M p q)).filter (· ∈ good p q)).card * A p q +
            (∫ s in (0:ℝ)..1, ‖α' p q s‖) + A p q * ∫ s in (0:ℝ)..1, ‖Y s‖) / (T * δ p q) +
        A p q / T * ∑ i ∈ (Finset.range (M p q)).filter (· ∈ good p q),
          ∫ s in x p q i..x p q (i + 1), |f' p q s| / f p q s ^ 2) := by
  classical
  have hE : ∀ p q : Fin d, ‖(Matrix.single p q (1:ℂ) : 𝕄)‖ = 1 := norm_single_one
  set E : Fin d → Fin d → ℝ → 𝕄 := fun p q s ↦ if p = q then 0 else
    (Complex.exp (I * T * Φ p q s) * α p q s) • (Matrix.single p q (1:ℂ) * Z s) with hEdef
  have hZc : ContinuousOn Z (Icc (0:ℝ) 1) := fun s hs ↦
    (hZ s hs).continuousAt.continuousWithinAt
  have hphase : ∀ p q, p ≠ q →
      ContinuousOn (fun s ↦ Complex.exp (I * T * Φ p q s) * α p q s) (Icc (0:ℝ) 1) :=
    fun p q h ↦ (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn
        (fun s hs ↦ (hΦ p q h s hs).continuousAt.continuousWithinAt)))).mul
      (fun s hs ↦ (hα p q h s hs).continuousAt.continuousWithinAt)
  have hYc : ContinuousOn Y (Icc (0:ℝ) 1) := by
    refine ContinuousOn.congr ?_ hY
    refine continuousOn_finset_sum _ fun p _ ↦ continuousOn_finset_sum _ fun q _ ↦ ?_
    by_cases h : p = q
    · simp only [h, if_true]; exact continuousOn_const
    · simp only [h, if_false]; exact (hphase p q h).smul continuousOn_const
  have hEc : ∀ p q, ContinuousOn (E p q) (Icc (0:ℝ) 1) := by
    intro p q
    by_cases h : p = q
    · simp only [hEdef, h, if_true]; exact continuousOn_const
    · simp only [hEdef, h, if_false]; exact (hphase p q h).smul (continuousOn_const.mul hZc)
  have hYZ : ∀ s ∈ Icc (0:ℝ) 1, Y s * Z s = ∑ p, ∑ q, E p q s := by
    intro s hs
    rw [hY s hs, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [hEdef]
    split_ifs
    · exact zero_mul _
    · exact smul_mul_assoc _ _ _
  have hftc : ∫ s in (0:ℝ)..1, -(Y s * Z s) = Z 1 - Z 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hZ s (by rwa [uIcc_of_le zero_le_one] at hs))
      ((hYc.mul hZc).neg.intervalIntegrable_of_Icc zero_le_one)
  have hint : ∫ s in (0:ℝ)..1, Y s * Z s = ∑ p, ∑ q, ∫ s in (0:ℝ)..1, E p q s := by
    rw [intervalIntegral.integral_congr (g := fun s ↦ ∑ p, ∑ q, E p q s)
      (fun s hs ↦ hYZ s (by rwa [uIcc_of_le zero_le_one] at hs))]
    have hi : ∀ p ∈ (Finset.univ : Finset (Fin d)),
        IntervalIntegrable (fun s ↦ ∑ q, E p q s) volume 0 1 := fun p _ ↦
      (continuousOn_finset_sum _ fun q _ ↦ hEc p q).intervalIntegrable_of_Icc zero_le_one
    rw [intervalIntegral.integral_finset_sum hi]
    exact Finset.sum_congr rfl fun p _ ↦ intervalIntegral.integral_finset_sum fun q _ ↦
      (hEc p q).intervalIntegrable_of_Icc zero_le_one
  have hZ1eq : Z 1 - 1 = -∑ p, ∑ q, ∫ s in (0:ℝ)..1, E p q s := by
    rw [← hZ0, ← hftc, intervalIntegral.integral_neg, hint]
  rw [hZ1eq, norm_neg]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_))
  by_cases h : p = q
  · rw [if_pos h]
    simp only [hEdef, if_pos h, intervalIntegral.integral_zero, norm_zero, le_refl]
  rw [if_neg h]
  rw [show (∫ s in (0:ℝ)..1, E p q s) = ∫ s in (0:ℝ)..1,
      (Complex.exp (I * T * Φ p q s) * α p q s) • (Matrix.single p q (1:ℂ) * Z s) by
    simp only [hEdef, if_neg h]]
  refine osc_pieces_bound hT (hδ p q h) (hx0 p q h) (hxM p q h) (hxm p q h) (good p q)
    (G := fun s ↦ Matrix.single p q (1:ℂ) * Z s)
    (G' := fun s ↦ Matrix.single p q (1:ℂ) * -(Y s * Z s)) (y := fun s ↦ ‖Y s‖)
    (hΦ p q h) (hf p q h) (hf'c p q h) (hα p q h) (hα'c p q h)
    (fun s hs ↦ (hZ s hs).const_mul _) (continuousOn_const.mul (hYc.mul hZc).neg) hYc.norm
    (fun s hs ↦ ?_) (hfδ p q h) (hαA p q h) (fun s hs ↦ ?_)
  · calc ‖Matrix.single p q (1:ℂ) * -(Y s * Z s)‖
        ≤ ‖(Matrix.single p q (1:ℂ) : 𝕄)‖ * ‖-(Y s * Z s)‖ := norm_mul_le _ _
      _ = ‖Y s * Z s‖ := by rw [hE, one_mul, norm_neg]
      _ ≤ ‖Y s‖ * ‖Z s‖ := norm_mul_le _ _
      _ ≤ ‖Y s‖ * 1 := mul_le_mul_of_nonneg_left (hZ1 s hs) (norm_nonneg _)
      _ = ‖Y s‖ := mul_one _
  · calc ‖Matrix.single p q (1:ℂ) * Z s‖
        ≤ ‖(Matrix.single p q (1:ℂ) : 𝕄)‖ * ‖Z s‖ := norm_mul_le _ _
      _ = ‖Z s‖ := by rw [hE, one_mul]
      _ ≤ 1 := hZ1 s hs

/-- **Lemma `osc`** for the unitary solution `Z` (the form in resonance.tex). -/
theorem lem_osc_unitary {T : ℝ} (hT : 0 < T)
    {Φ f f' : Fin d → Fin d → ℝ → ℝ} {α α' : Fin d → Fin d → ℝ → ℂ}
    {δ A : Fin d → Fin d → ℝ} {M : Fin d → Fin d → ℕ} {x : Fin d → Fin d → ℕ → ℝ}
    (good : Fin d → Fin d → Finset ℕ) {Y Z : ℝ → 𝕄}
    (hY : ∀ s ∈ Icc (0:ℝ) 1, Y s = ∑ p, ∑ q,
      if p = q then 0 else (Complex.exp (I * T * Φ p q s) * α p q s) • Matrix.single p q (1:ℂ))
    (hZ : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt Z (-(Y s * Z s)) s) (hZ0 : Z 0 = 1)
    (hZu : ∀ s ∈ Icc (0:ℝ) 1, star (Z s) * Z s = 1)
    (hδ : ∀ p q, p ≠ q → 0 < δ p q)
    (hx0 : ∀ p q, p ≠ q → x p q 0 = 0) (hxM : ∀ p q, p ≠ q → x p q (M p q) = 1)
    (hxm : ∀ p q, p ≠ q → ∀ i < M p q, x p q i ≤ x p q (i + 1))
    (hΦ : ∀ p q, p ≠ q → ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (Φ p q) (f p q s) s)
    (hf : ∀ p q, p ≠ q → ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (f p q) (f' p q s) s)
    (hf'c : ∀ p q, p ≠ q → ContinuousOn (f' p q) (Icc 0 1))
    (hα : ∀ p q, p ≠ q → ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (α p q) (α' p q s) s)
    (hα'c : ∀ p q, p ≠ q → ContinuousOn (α' p q) (Icc 0 1))
    (hfδ : ∀ p q, p ≠ q → ∀ i ∈ good p q, ∀ s ∈ Icc (x p q i) (x p q (i + 1)),
      δ p q ≤ |f p q s|)
    (hαA : ∀ p q, p ≠ q → ∀ s ∈ Icc (0:ℝ) 1, ‖α p q s‖ ≤ A p q) :
    ‖Z 1 - 1‖ ≤ ∑ p, ∑ q, if p = q then 0 else
      ((∑ i ∈ (Finset.range (M p q)).filter (· ∉ good p q),
          ∫ s in x p q i..x p q (i + 1), ‖α p q s‖) +
        (2 * ((Finset.range (M p q)).filter (· ∈ good p q)).card * A p q +
            (∫ s in (0:ℝ)..1, ‖α' p q s‖) + A p q * ∫ s in (0:ℝ)..1, ‖Y s‖) / (T * δ p q) +
        A p q / T * ∑ i ∈ (Finset.range (M p q)).filter (· ∈ good p q),
          ∫ s in x p q i..x p q (i + 1), |f' p q s| / f p q s ^ 2) :=
  lem_osc hT good hY hZ hZ0 (fun s hs ↦ norm_le_one_of_star_mul_self (hZu s hs)) hδ hx0 hxM hxm
    hΦ hf hf'c hα hα'c hfδ hαA

end RoundedClocksExt
