/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The logarithmic integral of Lemma `bil` (lz.tex)

In Lemma `bil` the primitive `ẽ` of an oscillatory integral with a simple stationary point `s₀` obeys
`|ẽ(u)| ≤ C min(T^{-1/2}, 1/(T|u − s₀|))` (Lemma `prim`). Integrating this bound over `[0,1]` gives
`C (2 + log T)/T`: the window `|u − s₀| ≤ T^{-1/2}` contributes `2/T`, the two tails `log T / T`.
With `ε = T^{-1/2}` both bounds are the single function `1/(T max(|u − s₀|, ε))`, which is continuous.
-/

@[expose] public section

open Real MeasureTheory intervalIntegral Set

noncomputable section

namespace RoundedClocksExt.LZ

theorem continuous_inv_max_abs (s₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Continuous fun u : ℝ ↦ (max |u - s₀| ε)⁻¹ :=
  ((continuous_id.sub continuous_const).abs.max continuous_const).inv₀
    fun _ ↦ (hε.trans_le (le_max_right _ _)).ne'

/-- One tail: `∫₀ᴸ 1/max(r, ε) dr ≤ 1 + log(1/ε)` for `0 ≤ L ≤ 1` and `0 < ε ≤ 1`. -/
theorem integral_inv_max_le {L ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 0 ≤ L) (hL1 : L ≤ 1) :
    ∫ r in (0 : ℝ)..L, (max |r| ε)⁻¹ ≤ 1 + Real.log ε⁻¹ := by
  have hlog : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (one_le_inv₀ hε |>.mpr hε1)
  have hc := continuous_inv_max_abs 0 hε
  simp only [sub_zero] at hc
  have hwin : ∀ b, 0 ≤ b → b ≤ ε → ∫ r in (0 : ℝ)..b, (max |r| ε)⁻¹ = b * ε⁻¹ := by
    intro b hb hbε
    rw [integral_congr (g := fun _ ↦ ε⁻¹), intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    intro r hr
    rw [uIcc_of_le hb] at hr
    simp only
    rw [abs_of_nonneg hr.1, max_eq_right (hr.2.trans hbε)]
  by_cases hLε : L ≤ ε
  · rw [hwin L hL hLε]
    have : L * ε⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hε]; exact hLε
    linarith
  · push_neg at hLε
    rw [← integral_add_adjacent_intervals (b := ε) (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), hwin ε hε.le le_rfl, mul_inv_cancel₀ hε.ne']
    have htail : ∫ r in ε..L, (max |r| ε)⁻¹ = ∫ r in ε..L, r⁻¹ := by
      apply integral_congr
      intro r hr
      rw [uIcc_of_le hLε.le] at hr
      simp only
      rw [abs_of_nonneg (hε.le.trans hr.1), max_eq_left hr.1]
    rw [htail, integral_inv_of_pos hε (hε.trans hLε)]
    have : Real.log (L / ε) ≤ Real.log ε⁻¹ := by
      apply Real.log_le_log (div_pos (hε.trans hLε) hε)
      rw [div_eq_mul_inv]
      calc L * ε⁻¹ ≤ 1 * ε⁻¹ := by gcongr
        _ = ε⁻¹ := one_mul _
    linarith

/-- Both tails: `∫₀¹ 1/max(|u − s₀|, ε) du ≤ 2 (1 + log(1/ε))` for `s₀ ∈ [0,1]` and `0 < ε ≤ 1`. -/
theorem integral_inv_max_abs_le {s₀ ε : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∫ u in (0 : ℝ)..1, (max |u - s₀| ε)⁻¹ ≤ 2 * (1 + Real.log ε⁻¹) := by
  have hc := continuous_inv_max_abs s₀ hε
  rw [← integral_add_adjacent_intervals (b := s₀) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have h1 : ∫ u in (0 : ℝ)..s₀, (max |u - s₀| ε)⁻¹ = ∫ r in (0 : ℝ)..s₀, (max |r| ε)⁻¹ := by
    have := intervalIntegral.integral_comp_sub_left (fun r ↦ (max |r| ε)⁻¹) (a := 0) (b := s₀) s₀
    simp only [sub_self, sub_zero] at this
    rw [← this]
    apply integral_congr
    intro u _
    simp only [abs_sub_comm]
  have h2 : ∫ u in s₀..1, (max |u - s₀| ε)⁻¹ = ∫ r in (0 : ℝ)..(1 - s₀), (max |r| ε)⁻¹ := by
    have := intervalIntegral.integral_comp_sub_right (fun r ↦ (max |r| ε)⁻¹) (a := s₀) (b := 1) s₀
    simp only [sub_self] at this
    exact this
  rw [h1, h2]
  have a1 := integral_inv_max_le hε hε1 hs₀.1 hs₀.2
  have a2 := integral_inv_max_le hε hε1 (sub_nonneg.mpr hs₀.2) (by linarith [hs₀.1])
  linarith

/-- **The integral in Lemma `bil` (lz.tex).** Let `T ≥ 1`, `s₀ ∈ [0,1]`, `[x, y] ⊆ [0,1]`, `A ≥ 0`, and let `f`
be integrable on `[x, y]` with `‖f(u)‖ ≤ A/√T` and `‖f(u)‖ ≤ A/(T|u − s₀|)` there. Then
`‖∫ₓʸ f‖ ≤ A (2 + log T)/T`. -/
theorem norm_integral_le_log {f : ℝ → ℂ} {A T s₀ x y : ℝ} (hT : 1 ≤ T) (hA : 0 ≤ A)
    (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1)
    (hf : IntervalIntegrable f volume x y)
    (hwin : ∀ u ∈ Icc x y, ‖f u‖ ≤ A / √T)
    (htail : ∀ u ∈ Icc x y, u ≠ s₀ → ‖f u‖ ≤ A / (T * |u - s₀|)) :
    ‖∫ u in x..y, f u‖ ≤ A * (2 + Real.log T) / T := by
  have hT0 : 0 < T := one_pos.trans_le hT
  have hsq : 0 < √T := Real.sqrt_pos.mpr hT0
  set ε := (√T)⁻¹ with hεdef
  have hε : 0 < ε := inv_pos.mpr hsq
  have hε1 : ε ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hT)
  have hTε : T * ε = √T := by
    have h := Real.mul_self_sqrt hT0.le
    calc T * ε = √T * √T * (√T)⁻¹ := by rw [h]
      _ = √T := by rw [mul_assoc, mul_inv_cancel₀ hsq.ne', mul_one]
  have hc := continuous_inv_max_abs s₀ hε
  have hbd : ∀ u ∈ Icc x y, ‖f u‖ ≤ A / T * (max |u - s₀| ε)⁻¹ := by
    intro u hu
    rcases le_total |u - s₀| ε with h | h
    · rw [max_eq_right h, ← div_eq_mul_inv, div_div, hTε]; exact hwin u hu
    · have hne : u ≠ s₀ := fun hu' ↦ by
        rw [hu', sub_self, abs_zero] at h; exact absurd h (not_le.mpr hε)
      rw [max_eq_left h, ← div_eq_mul_inv, div_div]; exact htail u hu hne
  have hgi : IntervalIntegrable (fun u ↦ A / T * (max |u - s₀| ε)⁻¹) volume 0 1 :=
    (continuous_const.mul hc).intervalIntegrable _ _
  calc ‖∫ u in x..y, f u‖ ≤ ∫ u in x..y, ‖f u‖ := norm_integral_le_integral_norm hxy
    _ ≤ ∫ u in x..y, A / T * (max |u - s₀| ε)⁻¹ :=
        integral_mono_on hxy hf.norm ((continuous_const.mul hc).intervalIntegrable _ _) hbd
    _ ≤ ∫ u in (0 : ℝ)..1, A / T * (max |u - s₀| ε)⁻¹ := by
        apply integral_mono_interval hx hxy hy _ hgi
        exact Filter.Eventually.of_forall fun u ↦
          mul_nonneg (div_nonneg hA hT0.le) (inv_nonneg.mpr (hε.le.trans (le_max_right _ _)))
    _ = A / T * ∫ u in (0 : ℝ)..1, (max |u - s₀| ε)⁻¹ := integral_const_mul _ _
    _ ≤ A / T * (2 * (1 + Real.log ε⁻¹)) := by
        gcongr; exact integral_inv_max_abs_le hs₀ hε hε1
    _ = A * (2 + Real.log T) / T := by
        rw [hεdef, inv_inv, Real.log_sqrt hT0.le]; ring

/-- **Lemma `bil` of lz.tex, abstract form.** Let `e` be a primitive with a simple stationary point at `s₀`
(the conclusions of Lemma `prim`: `|e| ≤ A/√T`, `|e(u)| ≤ A/(T|u − s₀|)` left of `s₀`,
`|e(1) − e(u)| ≤ A/(T|u − s₀|)` right of `s₀`), and let `g` (in lz.tex `g = y m = b m e^{iTΦ₂}`) be bounded by
`G` with all partial integrals `≤ B/√T` (Lemma `prim` for `Φ₂` of either kind). Then
`|∫₀ˢ e g| ≤ (4AG(2 + log T) + AB)/T`. The proof splits `e = e(1) 1_{u > s₀} + ẽ` as in lz.tex. -/
theorem norm_integral_bilinear_le {e g : ℝ → ℂ} {A G B T s₀ s : ℝ} (hT : 1 ≤ T) (hA : 0 ≤ A)
    (hG : 0 ≤ G) (hB : 0 ≤ B) (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (he : ContinuousOn e (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hwin : ∀ u ∈ Icc (0 : ℝ) 1, ‖e u‖ ≤ A / √T)
    (hleft : ∀ u ∈ Icc (0 : ℝ) 1, u < s₀ → ‖e u‖ ≤ A / (T * |u - s₀|))
    (hright : ∀ u ∈ Icc (0 : ℝ) 1, s₀ < u → ‖e 1 - e u‖ ≤ A / (T * |u - s₀|))
    (hgG : ∀ u ∈ Icc (0 : ℝ) 1, ‖g u‖ ≤ G)
    (hgB : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → ‖∫ u in x..y, g u‖ ≤ B / √T) :
    ‖∫ u in (0 : ℝ)..s, e u * g u‖ ≤ (4 * A * G * (2 + Real.log T) + A * B) / T := by
  have hT0 : 0 < T := one_pos.trans_le hT
  have hsq : 0 < √T := Real.sqrt_pos.mpr hT0
  have hlog : 0 ≤ 2 + Real.log T := by have := Real.log_nonneg hT; linarith
  have hAG : 0 ≤ 2 * A * G := by positivity
  have hcont : ContinuousOn (fun u ↦ e u * g u) (Icc 0 1) := he.mul hg
  have hscale : ∀ D : ℝ, 0 ≤ D → ∀ u ∈ Icc (0 : ℝ) 1, ‖e u‖ ≤ A / D → ‖e u * g u‖ ≤ 2 * A * G / D := by
    intro D hD u hu h
    rw [norm_mul]
    calc ‖e u‖ * ‖g u‖ ≤ A / D * G := mul_le_mul h (hgG u hu) (norm_nonneg _) (by positivity)
      _ ≤ 2 * A * G / D := by
          rw [div_mul_eq_mul_div]; gcongr; nlinarith
  have hleft' : ∀ y, 0 ≤ y → y ≤ s₀ →
      ‖∫ u in (0 : ℝ)..y, e u * g u‖ ≤ 2 * A * G * (2 + Real.log T) / T := by
    intro y hy0 hys
    have hy1 : y ≤ 1 := hys.trans hs₀.2
    refine norm_integral_le_log hT hAG hs₀ le_rfl hy0 hy1
      (ContinuousOn.intervalIntegrable_of_Icc hy0 (hcont.mono (Icc_subset_Icc le_rfl hy1))) ?_ ?_
    · intro u hu
      exact hscale _ hsq.le u ⟨hu.1, hu.2.trans hy1⟩ (hwin u ⟨hu.1, hu.2.trans hy1⟩)
    · intro u hu hne
      exact hscale _ (by positivity) u ⟨hu.1, hu.2.trans hy1⟩
        (hleft u ⟨hu.1, hu.2.trans hy1⟩ (lt_of_le_of_ne (hu.2.trans hys) hne))
  have hfin : 2 * A * G * (2 + Real.log T) / T ≤ (4 * A * G * (2 + Real.log T) + A * B) / T := by
    rw [div_le_div_iff_of_pos_right hT0]; nlinarith [mul_nonneg hA hB, mul_nonneg hAG hlog]
  rcases le_or_gt s s₀ with hss | hss
  · exact (hleft' s hs.1 hss).trans hfin
  have hsub : Icc s₀ s ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs₀.1 hs.2
  have hI1 : IntervalIntegrable (fun u ↦ e u * g u) volume 0 s₀ :=
    ContinuousOn.intervalIntegrable_of_Icc hs₀.1 (hcont.mono (Icc_subset_Icc le_rfl hs₀.2))
  have hI2 : IntervalIntegrable (fun u ↦ e u * g u) volume s₀ s :=
    ContinuousOn.intervalIntegrable_of_Icc hss.le (hcont.mono hsub)
  have hI3 : IntervalIntegrable (fun u ↦ (e u - e 1) * g u) volume s₀ s :=
    ContinuousOn.intervalIntegrable_of_Icc hss.le (((he.sub continuousOn_const).mul hg).mono hsub)
  have hI4 : IntervalIntegrable (fun u ↦ e 1 * g u) volume s₀ s :=
    ContinuousOn.intervalIntegrable_of_Icc hss.le ((continuousOn_const.mul hg).mono hsub)
  have hsplit : ∫ u in (0 : ℝ)..s, e u * g u = (∫ u in (0 : ℝ)..s₀, e u * g u) +
      ((∫ u in s₀..s, (e u - e 1) * g u) + e 1 * ∫ u in s₀..s, g u) := by
    rw [← integral_add_adjacent_intervals hI1 hI2, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hI3 hI4]
    congr 1
    exact intervalIntegral.integral_congr fun u _ ↦ by ring
  have hmid : ‖∫ u in s₀..s, (e u - e 1) * g u‖ ≤ 2 * A * G * (2 + Real.log T) / T := by
    refine norm_integral_le_log hT hAG hs₀ hs₀.1 hss.le hs.2 hI3 ?_ ?_
    · intro u hu
      have hu' := hsub hu
      rw [norm_mul]
      calc ‖e u - e 1‖ * ‖g u‖ ≤ (A / √T + A / √T) * G :=
            mul_le_mul ((norm_sub_le _ _).trans (add_le_add (hwin u hu') (hwin 1 ⟨zero_le_one, le_rfl⟩)))
              (hgG u hu') (norm_nonneg _) (by positivity)
        _ = 2 * A * G / √T := by ring
    · intro u hu hne
      have hu' := hsub hu
      rw [norm_mul, norm_sub_rev]
      have hD : 0 ≤ T * |u - s₀| := by positivity
      calc ‖e 1 - e u‖ * ‖g u‖ ≤ A / (T * |u - s₀|) * G :=
            mul_le_mul (hright u hu' (lt_of_le_of_ne hu.1 (Ne.symm hne))) (hgG u hu') (norm_nonneg _)
              (by positivity)
        _ ≤ 2 * A * G / (T * |u - s₀|) := by
          rw [div_mul_eq_mul_div]; gcongr; nlinarith
  have hlast : ‖e 1 * ∫ u in s₀..s, g u‖ ≤ A * B / T := by
    rw [norm_mul]
    calc ‖e 1‖ * ‖∫ u in s₀..s, g u‖ ≤ A / √T * (B / √T) :=
          mul_le_mul (hwin 1 ⟨zero_le_one, le_rfl⟩) (hgB s₀ s hs₀.1 hss.le hs.2) (norm_nonneg _)
            (by positivity)
      _ = A * B / T := by
          rw [div_mul_div_comm, Real.mul_self_sqrt hT0.le]
  rw [hsplit]
  calc _ ≤ ‖∫ u in (0 : ℝ)..s₀, e u * g u‖ +
        (‖∫ u in s₀..s, (e u - e 1) * g u‖ + ‖e 1 * ∫ u in s₀..s, g u‖) :=
        (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ 2 * A * G * (2 + Real.log T) / T + (2 * A * G * (2 + Real.log T) / T + A * B / T) := by
        gcongr
        exact hleft' s₀ hs₀.1 le_rfl
    _ = (4 * A * G * (2 + Real.log T) + A * B) / T := by ring

end RoundedClocksExt.LZ
