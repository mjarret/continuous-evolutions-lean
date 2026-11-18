/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.LZPrim
public import RoundedClocksExt.LZBil

/-!
# Lemma `bil` of lz.tex with the primitive of Lemma `prim`

`e(u) = ∫₀ᵘ a e^{iTΦ}` with `Φ` having a simple stationary point `s₀` (`|Φ'(s)| ≥ c|s − s₀|`). Lemma `prim`
(`norm_integral_stationary_le`, `norm_integral_far_le`) supplies the three bounds that the abstract
`norm_integral_bilinear_le` asks of `e`, with the constant `A = 2K₀ + 2Mₐ`,
`K₀ = 2Mₐ/c + 2(Mₐ'/c + Mₐ M/c²)`. The constant depends on `a` and `Φ` only through `c` and the sup bounds,
so it is uniform over a family of amplitudes, as Lemma `first` needs.
-/

@[expose] public section

open Real MeasureTheory intervalIntegral Set Complex

noncomputable section

namespace RoundedClocksExt.LZ

/-- **Lemma `bil` of lz.tex, stationary first phase, explicit constant.** Let `a ∈ C¹[0,1]` and `Φ ∈ C²[0,1]` with
`|Φ'(s)| ≥ c|s − s₀|` (`c > 0`), `‖a‖ ≤ Mₐ`, `‖a'‖ ≤ Mₐ'`, `|Φ''| ≤ M` on `[0,1]`, and let
`e(u) = ∫₀ᵘ a e^{iTΦ}`. Let `g` be continuous with `‖g‖ ≤ G` and all partial integrals `‖∫ₓʸ g‖ ≤ B/√T` (for
`g = b m e^{iTΦ₂}` this is Lemma `prim` for `Φ₂` of either kind). Then for `T ≥ 1` and `s ∈ [0,1]`,
`‖∫₀ˢ e g‖ ≤ (4AG(2 + log T) + AB)/T` with `A = 2K₀ + 2Mₐ`, `K₀ = 2Mₐ/c + 2(Mₐ'/c + Mₐ M/c²)`. -/
theorem norm_integral_bilinear_stationary_le {a a' g : ℝ → ℂ} {Φ φ φ' : ℝ → ℝ}
    {c s₀ Ma Ma' M G B T s : ℝ} (hT : 1 ≤ T) (hc : 0 < c) (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1)
    (ha : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt a (a' s) s)
    (hΦ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt Φ (φ s) s)
    (hφ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' s) s)
    (ha' : ContinuousOn a' (Icc 0 1)) (hφ' : ContinuousOn φ' (Icc 0 1))
    (hcrit : ∀ s ∈ Icc (0 : ℝ) 1, c * |s - s₀| ≤ |φ s|)
    (hMa : ∀ s ∈ Icc (0 : ℝ) 1, ‖a s‖ ≤ Ma) (hMa' : ∀ s ∈ Icc (0 : ℝ) 1, ‖a' s‖ ≤ Ma')
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, |φ' s| ≤ M)
    (hg : ContinuousOn g (Icc 0 1)) (hG : 0 ≤ G) (hB : 0 ≤ B)
    (hgG : ∀ u ∈ Icc (0 : ℝ) 1, ‖g u‖ ≤ G)
    (hgB : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → ‖∫ u in x..y, g u‖ ≤ B / √T) :
    ‖∫ u in (0 : ℝ)..s, (∫ r in (0 : ℝ)..u, a r * cexp (I * T * Φ r)) * g u‖ ≤
      (4 * (2 * (2 * Ma / c + 2 * (Ma' / c + Ma * M / c ^ 2)) + 2 * Ma) * G * (2 + Real.log T) +
        (2 * (2 * Ma / c + 2 * (Ma' / c + Ma * M / c ^ 2)) + 2 * Ma) * B) / T := by
  have hT0 : 0 < T := one_pos.trans_le hT
  have hMa0 : 0 ≤ Ma := (norm_nonneg _).trans (hMa 0 ⟨le_rfl, zero_le_one⟩)
  have hMa'0 : 0 ≤ Ma' := (norm_nonneg _).trans (hMa' 0 ⟨le_rfl, zero_le_one⟩)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  set K0 := 2 * Ma / c + 2 * (Ma' / c + Ma * M / c ^ 2) with hK0
  have hK00 : 0 ≤ K0 := by rw [hK0]; positivity
  have hKA : K0 ≤ 2 * K0 + 2 * Ma := by linarith
  have hac : ContinuousOn a (Icc 0 1) := fun s hs ↦ (ha s hs).continuousAt.continuousWithinAt
  have hΦc : ContinuousOn Φ (Icc 0 1) := fun s hs ↦ (hΦ s hs).continuousAt.continuousWithinAt
  have hint : ContinuousOn (fun r ↦ a r * cexp (I * T * Φ r)) (Icc 0 1) :=
    hac.mul (continuousOn_const.mul (continuous_ofReal.comp_continuousOn hΦc)).cexp
  have he : ContinuousOn (fun u ↦ ∫ r in (0 : ℝ)..u, a r * cexp (I * T * Φ r)) (Icc 0 1) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (a := 0) (b := 1) (by rw [uIcc_of_le zero_le_one]; exact hint.integrableOn_Icc)
    simpa [uIcc_of_le zero_le_one] using this
  refine norm_integral_bilinear_le hT (by positivity) hG hB hs₀ hs he hg ?_ ?_ ?_ hgG hgB
  · intro u hu
    exact norm_integral_stationary_le hT0 hc hs₀ le_rfl hu.1 hu.2 ha hΦ hφ ha' hφ' hcrit hMa hMa' hM
  · intro u hu hlt
    have hδ : 0 < |u - s₀| := abs_pos.mpr (sub_ne_zero.mpr hlt.ne)
    refine (norm_integral_far_le hT0 hc hs₀ hδ le_rfl hu.1 hu.2 (fun r hr ↦ ?_) ha hΦ hφ ha' hφ' hcrit
      hMa hMa' hM).trans ?_
    · rw [abs_of_neg (sub_neg.mpr hlt), abs_of_nonpos (by linarith [hr.2])]; linarith [hr.2]
    · gcongr
  · intro u hu hlt
    have hδ : 0 < |u - s₀| := abs_pos.mpr (sub_ne_zero.mpr hlt.ne')
    have hsub : (∫ r in (0 : ℝ)..1, a r * cexp (I * T * Φ r)) -
        (∫ r in (0 : ℝ)..u, a r * cexp (I * T * Φ r)) = ∫ r in u..1, a r * cexp (I * T * Φ r) :=
      intervalIntegral.integral_interval_sub_left
        (hint.intervalIntegrable_of_Icc zero_le_one)
        ((hint.mono (Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu.1)
    rw [hsub]
    refine (norm_integral_far_le hT0 hc hs₀ hδ hu.1 hu.2 le_rfl (fun r hr ↦ ?_) ha hΦ hφ ha' hφ' hcrit
      hMa hMa' hM).trans ?_
    · rw [abs_of_pos (sub_pos.mpr hlt), abs_of_nonneg (by linarith [hr.1])]; linarith [hr.1]
    · gcongr

end RoundedClocksExt.LZ
