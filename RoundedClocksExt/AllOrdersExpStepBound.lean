/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersExpCorrection

/-!
# Theorem `exp`: the new defect after one quasi-Newton step

The "Step" of Theorem `exp`'s proof (`analysis/higher-order/allorders.tex`, Section 3) concludes: with
`d = sup ‖D_E‖` on the current domain, the defect of `E + δE` satisfies

  `d' ≤ d (½ d + 3γκ̂' V_max + γκ̂' ε/(2δ))`

on the domain shrunk by `ε/2 + δ`. This file proves that inequality pointwise (`norm_expDefect_step_le`),
from Duhamel's remainder bound (`norm_duhamel_remainder_le`), the main part `-i S(ad_H) δE = i G^h`
(`cellAvg_khatOp`), `‖G - G^h‖ ≤ ½ d²` (`norm_sub_hermPart_le`), Cauchy's estimate with margin `δ`
(`norm_deriv_le_of_stripDom`) and the mean value inequality on the convex domain.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter Metric
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `cellAvg` is additive and odd. -/
theorem cellAvg_neg (X Y : 𝕄) : cellAvg X (-Y) = -cellAvg X Y := by
  rw [← cellAvgL_apply, ← cellAvgL_apply, map_neg]

section Properties

variable {ρ₀ ρ h ε : ℝ} {H E : ℂ → Matrix (Fin d) (Fin d) ℂ}

/-- The conjugation by `e^{±iτH(z)}` costs at most `γ = e^{ρ₀h}`. -/
theorem norm_conjH_le_gamma (hh : 0 ≤ h) (hHan : DifferentiableOn ℂ H (stripDom ρ₀))
    (hHsym : ∀ z ∈ stripDom ρ₀, star (H (starRingEnd ℂ z)) = H z)
    (hH' : ∀ z ∈ stripDom ρ₀, ‖deriv H z‖ ≤ h) {z : ℂ} (hz : z ∈ stripDom ρ₀) (Y : 𝕄) {τ : ℝ}
    (hτ : |τ| ≤ 1 / 2) : ‖conjH (H z) Y τ‖ ≤ Real.exp (ρ₀ * h) * ‖Y‖ := by
  have hγ := norm_evol_mul_norm_evol_le hh hHan hHsym hH' hz (τ := -τ) (by rwa [abs_neg])
  rw [neg_neg] at hγ
  calc ‖evol (H z) (-τ) * Y * evol (H z) τ‖
      ≤ ‖evol (H z) (-τ)‖ * ‖Y‖ * ‖evol (H z) τ‖ := by
        refine (norm_mul_le _ _).trans ?_
        gcongr
        exact norm_mul_le _ _
    _ = (‖evol (H z) (-τ)‖ * ‖evol (H z) τ‖) * ‖Y‖ := by ring
    _ ≤ Real.exp (ρ₀ * h) * ‖Y‖ := by gcongr

/-- **The new defect after one step:** with `ρ₁ = ρ - ε/2` (where `δE` lives), `d = sup_{D(ρ₁)} ‖D_E‖`,
`κ̂' = κ̂(w')`, `γ = e^{ρ₀h}`, and `V ≥ γ(εh/2 + sup ‖E + δE‖)`, `V ≤ ¼`: for `z ∈ D(ρ₁ - δ - ε/2)`,

  `‖D_{E+δE}(z)‖ ≤ d (½ d + 3γκ̂'V + γκ̂'ε/(2δ))`. -/
theorem norm_expDefect_step_le [NeZero d] (hε : 0 ≤ ε) (hρ : ρ ≤ ρ₀) (hh : 0 ≤ h)
    (hHan : DifferentiableOn ℂ H (stripDom ρ₀))
    (hHsym : ∀ z ∈ stripDom ρ₀, star (H (starRingEnd ℂ z)) = H z)
    (hH' : ∀ z ∈ stripDom ρ₀, ‖deriv H z‖ ≤ h) {w' : ℝ} (hw'0 : 0 ≤ w') (hw' : w' < 2 * π)
    (hwidth : ∀ z ∈ stripDom ρ₀, ‖adL (H z)‖ ≤ w') (hEan : DifferentiableOn ℂ E (stripDom ρ))
    (hEh : ∀ x : ℝ, (x : ℂ) ∈ stripDom ρ → (E x).IsHermitian)
    {e₀ : ℝ} (he₀ : 0 ≤ e₀) (hE : ∀ z ∈ stripDom ρ, ‖E z‖ ≤ e₀) {δ₀ : ℝ}
    (hD : ∀ z ∈ stripDom (ρ - ε / 2), ‖expDefect H E ε z‖ ≤ δ₀) {δ : ℝ} (hδ : 0 < δ)
    (hρ₁ : 0 < ρ - ε / 2) {V : ℝ}
    (hV : Real.exp (ρ₀ * h) * (ε * h / 2 + (e₀ + khatScalar w' * δ₀)) ≤ V) (hV4 : V ≤ 1 / 4)
    {z : ℂ} (hz : z ∈ stripDom (ρ - ε / 2 - δ - ε / 2)) :
    ‖expDefect H (E + expCorr H E ε) ε z‖ ≤
      δ₀ * (δ₀ / 2 + 3 * Real.exp (ρ₀ * h) * khatScalar w' * V +
        Real.exp (ρ₀ * h) * khatScalar w' * ε / (2 * δ)) := by
  set γ := Real.exp (ρ₀ * h) with hγdef
  set κ := khatScalar w' with hκdef
  set ρ₁ := ρ - ε / 2 with hρ₁def
  set δE := expCorr H E ε with hδEdef
  have hhalf : (1 / 2 : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by norm_num
  have hγ0 : 0 < γ := Real.exp_pos _
  -- domains
  have hρ₁₀ : ρ₁ ≤ ρ₀ := by rw [hρ₁def]; linarith
  have hsub₁ : stripDom ρ₁ ⊆ stripDom ρ₀ := stripDom_mono hρ₁₀
  have hz₁ : z ∈ stripDom (ρ₁ - ε / 2) :=
    stripDom_mono (by rw [hρ₁def]; linarith) hz
  have hz₁' : z ∈ stripDom (ρ₁ - δ) := stripDom_mono (by linarith) hz
  have hz₁'' : z ∈ stripDom ρ₁ := stripDom_mono (by linarith) hz
  have hz₀ : z ∈ stripDom ρ₀ := hsub₁ hz₁''
  have hzδ : z ∈ stripDom ((ρ₁ - δ) - ε / 2) := hz
  -- the correction: analytic, bounded, Hermitian on the reals, with the Cauchy bound
  have hδEan : DifferentiableOn ℂ δE (stripDom ρ₁) :=
    differentiableOn_expCorr hε hρ hh hHan hHsym hH' hw'0 hw' hwidth hEan he₀ hE hD
  have hδEb : ∀ w ∈ stripDom ρ₁, ‖δE w‖ ≤ κ * δ₀ := fun w hw ↦
    norm_expCorr_le hρ hw' hwidth hε hD hw
  have hδEh : ∀ x : ℝ, (x : ℂ) ∈ stripDom ρ₁ → (δE x).IsHermitian := fun x hx ↦
    expCorr_isHermitian hρ hHsym hw' hwidth hx hε
  have hδE' : ∀ w ∈ stripDom (ρ₁ - δ), ‖deriv δE w‖ ≤ κ * δ₀ / δ := fun w hw ↦
    norm_deriv_le_of_stripDom hδ hδEan hδEb hw
  have hκδ0 : 0 ≤ κ * δ₀ := (norm_nonneg _).trans (hδEb z hz₁'')
  -- the corrected `E' = E + δE` on `D(ρ₁)`
  have hE'an : DifferentiableOn ℂ (E + δE) (stripDom ρ₁) :=
    (hEan.mono (stripDom_mono (by rw [hρ₁def]; linarith))).add hδEan
  have hE'b : ∀ w ∈ stripDom ρ₁, ‖(E + δE) w‖ ≤ e₀ + κ * δ₀ := fun w hw ↦ by
    rw [Pi.add_apply]
    exact (norm_add_le _ _).trans
      (add_le_add (hE w (stripDom_mono (by rw [hρ₁def]; linarith) hw)) (hδEb w hw))
  have hE'h : ∀ x : ℝ, (x : ℂ) ∈ stripDom ρ₁ → ((E + δE) x).IsHermitian := fun x hx ↦ by
    rw [Pi.add_apply]
    exact (hEh x (stripDom_mono (by rw [hρ₁def]; linarith) hx)).add (hδEh x hx)
  -- the two generators
  set K₁ := expGen H E ε z with hK₁def
  set K₂ := expGen H (E + δE) ε z with hK₂def
  have hK₁c : ContinuousOn K₁ (Icc (-1 / 2 : ℝ) (1 / 2)) :=
    continuousOn_expGen hε hρ hHan hEan (stripDom_mono (by linarith) hz₁)
  have hK₂c : ContinuousOn K₂ (Icc (-1 / 2 : ℝ) (1 / 2)) :=
    continuousOn_expGen hε hρ₁₀ hHan hE'an hz₁
  have hK₁b : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖K₁ τ‖ ≤ V := fun τ hτ ↦ by
    refine (norm_expGen_le hε hρ hh hHan hHsym hH' hE (stripDom_mono (by linarith) hz₁) hτ).trans
      (le_trans ?_ hV)
    gcongr
    linarith [hκδ0]
  have hK₂b : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖K₂ τ‖ ≤ V := fun τ hτ ↦
    (norm_expGen_le hε hρ₁₀ hh hHan hHsym hH' hE'b hz₁ hτ).trans hV
  -- the difference of the generators and its main part
  have hdiff : ∀ τ : ℝ, K₂ τ - K₁ τ = conjH (H z) (δE (z + ((ε * τ : ℝ) : ℂ))) τ := by
    intro τ
    simp only [hK₂def, hK₁def, expGen, Pi.add_apply]
    rw [← conjH_sub]
    congr 1
    abel
  set M₀ : ℝ → 𝕄 := fun τ ↦ conjH (H z) (δE z) τ with hM₀def
  have hM₀c : ContinuousOn M₀ (Icc (-1 / 2 : ℝ) (1 / 2)) := (continuous_conjH _ _).continuousOn
  have hV0 : 0 ≤ V := (norm_nonneg _).trans (hK₁b _ hhalf)
  have hm : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖K₂ τ - K₁ τ‖ ≤ γ * (κ * δ₀) := fun τ hτ ↦ by
    rw [hdiff]
    have hτ' : |τ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hτ.1], hτ.2⟩
    refine (norm_conjH_le_gamma hh hHan hHsym hH' hz₀ _ hτ').trans ?_
    gcongr
    exact hδEb _ (add_mul_mem_stripDom hε hz₁ hτ)
  have hη : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖K₂ τ - K₁ τ - M₀ τ‖ ≤ γ * (κ * δ₀ / δ * (ε / 2)) :=
    fun τ hτ ↦ by
    rw [hdiff, hM₀def, ← conjH_sub]
    have hτ' : |τ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hτ.1], hτ.2⟩
    refine (norm_conjH_le_gamma hh hHan hHsym hH' hz₀ _ hτ').trans ?_
    gcongr
    -- the mean value inequality on the convex `D(ρ₁ - δ)`
    have hdiffAt : ∀ w ∈ stripDom (ρ₁ - δ), DifferentiableAt ℂ δE w := fun w hw ↦
      (hδEan.mono (stripDom_mono (by linarith))).differentiableAt
        ((isOpen_stripDom _).mem_nhds hw)
    refine ((convex_stripDom (ρ₁ - δ)).norm_image_sub_le_of_norm_deriv_le hdiffAt hδE'
      hz₁' (add_mul_mem_stripDom hε hzδ hτ)).trans ?_
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hε]
    gcongr
    nlinarith [mul_le_mul_of_nonneg_left hτ' hε]
  -- Duhamel with the main part `-i ∫ M₀ = -i S(ad_H) δE(z) = i G^h(z)`
  have hR := norm_duhamel_remainder_le hK₁c hK₂c hM₀c hV0 hV4 hK₁b hK₂b hm hη
  have hmain : (∫ σ in (-1 / 2 : ℝ)..(1 / 2), M₀ σ) =
      -hermPart (fun w ↦ I • expDefect H E ε w) z := by
    show cellAvg (H z) (δE z) = _
    rw [hδEdef, expCorr, cellAvg_neg, cellAvg_khatOp ((hwidth z hz₀).trans_lt hw')]
  rw [hmain] at hR
  -- `‖G - G^h‖ ≤ ½ δ₀²` from unitarity on `[0,1]`
  have hUan : DifferentiableOn ℂ (expProp H E ε) (stripDom ρ₁) :=
    differentiableOn_expProp hε hρ hh hHan hHsym hH' hEan he₀ hE
  have hUunit : ∀ x ∈ Icc (0 : ℝ) 1, star (expProp H E ε x) * expProp H E ε x = 1 := fun x hx ↦
    expProp_unitary hε hρ hHan hHsym hEan hEh (ofReal_mem_stripDom hρ₁ hx)
  have hGh := norm_sub_hermPart_le hρ₁ hUan hUunit (δ := δ₀) (fun w hw ↦ hD w hw) hz₁''
  -- assemble: `D' = -i (G - G^h) + R`
  have hδ₀0 : 0 ≤ δ₀ := (norm_nonneg _).trans (hD z hz₁'')
  have hassemble : expDefect H (E + δE) ε z =
      (-I) • (I • expDefect H E ε z - hermPart (fun w ↦ I • expDefect H E ε w) z) +
        (cellProp K₂ (1 / 2) - cellProp K₁ (1 / 2) +
          I • (-hermPart (fun w ↦ I • expDefect H E ε w) z)) := by
    simp only [expDefect, expProp, hK₂def, hK₁def, smul_sub, smul_neg, smul_smul, neg_mul, I_mul_I,
      neg_neg, one_smul, neg_smul]
    abel
  rw [hassemble]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
  have hfinal : δ₀ ^ 2 / 2 + (3 * V * (γ * (κ * δ₀)) + γ * (κ * δ₀ / δ * (ε / 2))) =
      δ₀ * (δ₀ / 2 + 3 * γ * κ * V + γ * κ * ε / (2 * δ)) := by
    field_simp
    ring
  calc ‖I • expDefect H E ε z - hermPart (fun w ↦ I • expDefect H E ε w) z‖ +
        ‖cellProp K₂ (1 / 2) - cellProp K₁ (1 / 2) +
          I • (-hermPart (fun w ↦ I • expDefect H E ε w) z)‖
      ≤ δ₀ ^ 2 / 2 + (3 * V * (γ * (κ * δ₀)) + γ * (κ * δ₀ / δ * (ε / 2))) := by
        refine add_le_add ?_ hR
        simpa only [expDefect] using hGh
    _ = _ := hfinal

end Properties

end RoundedClocksExt
