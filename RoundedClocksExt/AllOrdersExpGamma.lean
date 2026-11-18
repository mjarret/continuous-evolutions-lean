/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersComplexCell
public import RoundedClocksExt.AllOrdersExpTools
public import RoundedClocksExt.AllOrdersSchrodinger
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# Theorem `exp`: the constant `γ = e^{ρ₀ h}`

Section 3 of `analysis/higher-order/allorders.tex` puts `γ = e^{ρ₀ h}`, "so that
`‖e^{iτH(z)}‖ ‖e^{-iτH(z)}‖ ≤ γ` for `|τ| ≤ ½`", for `H` analytic on `D(ρ₀)` with `H(z̄)† = H(z)` and
`‖H'‖ ≤ h` there. This file proves that claim:

* `norm_evol_le_exp`: the **logarithmic-norm bound** `‖e^{-itG}‖ ≤ exp(‖G - G†‖/2 · |t|)` for an arbitrary
  (non-Hermitian) matrix `G` — in the interaction picture of the Hermitian part `A = (G + G†)/2`, the
  propagator `W(s) = e^{isA} e^{-isG}` solves `W' = -i K W` with `‖K(s)‖ = ‖G - G†‖/2`, and Grönwall
  (`norm_le_exp_of_hasDerivAt`) applies;
* `convex_stripDom`: `D(ρ)` is convex (a thickening of the segment `[0,1]`), so the mean value inequality
  gives `‖H(z) - H(z̄)‖ ≤ h ‖z - z̄‖ = 2h |Im z|` (`norm_sub_star_le`), with `|Im z| < ρ₀` on `D(ρ₀)`
  (`abs_im_lt_of_mem_stripDom`);
* `norm_evol_mul_norm_evol_le`: the note's bound `‖e^{iτH(z)}‖ ‖e^{-iτH(z)}‖ ≤ e^{ρ₀ h}` for `|τ| ≤ ½`,
  `z ∈ D(ρ₀)`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter Metric
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## The logarithmic-norm bound -/

/-- The Hermitian part `(G + G†)/2` is Hermitian. -/
theorem isHermitian_hermitianPart (G : 𝕄) : ((2⁻¹ : ℝ) • (G + star G)).IsHermitian := by
  apply isHermitian_real_smul'
  show (G + star G)ᴴ = G + star G
  rw [Matrix.conjTranspose_add, star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, add_comm]

theorem evol_neg_neg (G : 𝕄) (t : ℝ) : evol G t = evol (-G) (-t) := by
  simp only [evol, smul_neg, neg_smul, neg_neg]

/-- **The logarithmic-norm bound** for `t ≥ 0`: `‖e^{-itG}‖ ≤ exp(‖G - G†‖/2 · t)`. -/
theorem norm_evol_le_exp_of_nonneg (G : 𝕄) {t : ℝ} (ht : 0 ≤ t) :
    ‖evol G t‖ ≤ Real.exp (‖G - star G‖ / 2 * t) := by
  set A : 𝕄 := (2⁻¹ : ℝ) • (G + star G) with hAdef
  have hA : A.IsHermitian := isHermitian_hermitianPart G
  -- `N = i(A - G) = -i (G - G†)/2`
  set N : 𝕄 := I • (A - G) with hNdef
  have hN : ‖N‖ = ‖G - star G‖ / 2 := by
    have e1 : A - G = (-(2⁻¹ : ℝ)) • (G - star G) := by
      rw [hAdef]; module
    rw [hNdef, e1, norm_smul, norm_smul, Complex.norm_I, one_mul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹), inv_mul_eq_div]
  -- the interaction-picture propagator `W(s) = e^{isA} e^{-isG}`
  set W : ℝ → 𝕄 := fun s ↦ evol A (-s) * evol G s with hWdef
  have hW0 : W 0 = 1 := by simp [hWdef, evol_zero]
  have hWc : ContinuousOn W (Icc 0 t) := by
    refine Continuous.continuousOn ?_
    exact ((continuous_evol' A).comp continuous_neg).mul (continuous_evol' G)
  -- `W' = -i K W` with `K(s) = i e^{isA} N e^{-isA}`
  have hW : ∀ s ∈ Ioo 0 t, HasDerivAt W (-I • ((I • conjH A N s) * W s)) s := by
    intro s _
    have h := (hasDerivAt_evol_neg A s).mul (hasDerivAt_evol G s)
    convert h using 1
    have hcancel : evol A s * evol A (-s) = 1 := by rw [← evol_add, add_neg_cancel, evol_zero]
    have hI : (-I : ℂ) ≠ 0 := neg_ne_zero.mpr I_ne_zero
    have hcomm : evol A (-s) * A = A * evol A (-s) := by
      have := (commute_evol A (-s)).eq
      rw [smul_mul_assoc, mul_smul_comm] at this
      exact (smul_right_injective 𝕄 hI this).symm
    calc -I • ((I • conjH A N s) * W s)
        = conjH A N s * W s := by
          rw [smul_mul_assoc, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul]
      _ = evol A (-s) * N * evol G s := by
          simp only [conjH, hWdef]
          rw [mul_assoc (evol A (-s) * N), ← mul_assoc (evol A s), hcancel, one_mul]
      _ = I • (A * evol A (-s) * evol G s) - I • (evol A (-s) * G * evol G s) := by
          rw [hNdef, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, smul_sub, hcomm]
      _ = (I • A) * evol A (-s) * evol G s + evol A (-s) * ((-I • G) * evol G s) := by
          simp only [smul_mul_assoc, mul_smul_comm, neg_smul, neg_mul, mul_neg, mul_assoc,
            sub_eq_add_neg]
  have hK : ∀ s ∈ Icc 0 t, ‖I • conjH A N s‖ ≤ ‖G - star G‖ / 2 := by
    intro s _
    rw [norm_smul, Complex.norm_I, one_mul, norm_conjH hA, hN]
  have hKc : ContinuousOn (fun s ↦ I • conjH A N s) (Icc 0 t) := by
    refine Continuous.continuousOn (Continuous.const_smul ?_ _)
    exact (((continuous_evol' A).comp continuous_neg).mul continuous_const).mul (continuous_evol' A)
  have hbound := norm_le_exp_of_hasDerivAt ht hKc hK hWc hW t ⟨ht, le_rfl⟩
  rw [hW0, sub_zero] at hbound
  have hW1 : ‖W t‖ ≤ Real.exp (‖G - star G‖ / 2 * t) :=
    hbound.trans (mul_le_mul_of_nonneg_right norm_one_le' (Real.exp_pos _).le |>.trans (by rw [one_mul]))
  -- `e^{-itG} = e^{-itA} W(t)`
  have hsplit : evol G t = evol A t * W t := by
    simp only [hWdef]
    rw [← mul_assoc, ← evol_add, add_neg_cancel, evol_zero, one_mul]
  rw [hsplit]
  calc ‖evol A t * W t‖ ≤ ‖evol A t‖ * ‖W t‖ := norm_mul_le _ _
    _ ≤ 1 * Real.exp (‖G - star G‖ / 2 * t) :=
        mul_le_mul (norm_evol_le hA t) hW1 (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- **The logarithmic-norm bound:** `‖e^{-itG}‖ ≤ exp(‖G - G†‖/2 · |t|)` for every matrix `G`. -/
theorem norm_evol_le_exp (G : 𝕄) (t : ℝ) : ‖evol G t‖ ≤ Real.exp (‖G - star G‖ / 2 * |t|) := by
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact norm_evol_le_exp_of_nonneg G ht
  · rw [abs_of_neg ht, evol_neg_neg]
    have h := norm_evol_le_exp_of_nonneg (-G) (neg_nonneg.mpr ht.le)
    rwa [star_neg, neg_sub_neg, norm_sub_rev] at h

/-! ## Convexity of `D(ρ)` and the imaginary-part bound -/

theorem unitSegment_eq_thickening_aux : unitSegment = segment ℝ (0 : ℂ) 1 := by
  rw [segment_eq_image']
  ext z
  simp only [unitSegment, mem_image, mem_Icc, sub_zero, zero_add]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, by simp⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, by simp⟩

theorem convex_unitSegment : Convex ℝ unitSegment := by
  rw [unitSegment_eq_thickening_aux]
  exact convex_segment _ _

theorem unitSegment_nonempty : unitSegment.Nonempty :=
  ⟨0, mem_image_of_mem _ (by norm_num : (0 : ℝ) ∈ Icc (0 : ℝ) 1)⟩

theorem stripDom_eq_thickening (ρ : ℝ) : stripDom ρ = thickening ρ unitSegment := by
  ext z
  rw [mem_stripDom, mem_thickening_iff_infDist_lt unitSegment_nonempty]

/-- `D(ρ)` is convex. -/
theorem convex_stripDom (ρ : ℝ) : Convex ℝ (stripDom ρ) := by
  rw [stripDom_eq_thickening]
  exact convex_unitSegment.thickening ρ

/-- `|Im z| < ρ` on `D(ρ)`. -/
theorem abs_im_lt_of_mem_stripDom {ρ : ℝ} {z : ℂ} (hz : z ∈ stripDom ρ) : |z.im| < ρ := by
  rw [mem_stripDom] at hz
  refine lt_of_le_of_lt ?_ hz
  rw [le_infDist unitSegment_nonempty]
  rintro w ⟨x, _, rfl⟩
  rw [dist_eq_norm]
  have := Complex.abs_im_le_norm (z - x)
  simpa using this

/-- The mean value inequality on `D(ρ)`: `‖H(z) - H(z̄)‖ ≤ 2h |Im z|` for `‖H'‖ ≤ h`. -/
theorem norm_sub_conj_le {ρ h : ℝ} {H : ℂ → 𝕄} (hHan : DifferentiableOn ℂ H (stripDom ρ))
    (hH' : ∀ z ∈ stripDom ρ, ‖deriv H z‖ ≤ h) {z : ℂ} (hz : z ∈ stripDom ρ) :
    ‖H z - H (starRingEnd ℂ z)‖ ≤ h * (2 * |z.im|) := by
  have hdiff : ∀ w ∈ stripDom ρ, DifferentiableAt ℂ H w := fun w hw ↦
    hHan.differentiableAt ((isOpen_stripDom ρ).mem_nhds hw)
  have := (convex_stripDom ρ).norm_image_sub_le_of_norm_deriv_le hdiff hH' (conj_mem_stripDom hz) hz
  refine this.trans (le_of_eq ?_)
  congr 1
  rw [sub_conj]
  simp [Complex.norm_real]

/-- **The note's bound `γ = e^{ρ₀h}`:** for `H` analytic on `D(ρ₀)` with `H(z̄)† = H(z)` and `‖H'‖ ≤ h`,
`‖e^{iτH(z)}‖ ‖e^{-iτH(z)}‖ ≤ e^{ρ₀ h}` for `|τ| ≤ ½` and `z ∈ D(ρ₀)`. -/
theorem norm_evol_mul_norm_evol_le {ρ₀ h : ℝ} (hh : 0 ≤ h) {H : ℂ → 𝕄}
    (hHan : DifferentiableOn ℂ H (stripDom ρ₀))
    (hHsym : ∀ z ∈ stripDom ρ₀, star (H (starRingEnd ℂ z)) = H z)
    (hH' : ∀ z ∈ stripDom ρ₀, ‖deriv H z‖ ≤ h) {z : ℂ} (hz : z ∈ stripDom ρ₀) {τ : ℝ}
    (hτ : |τ| ≤ 1 / 2) :
    ‖evol (H z) τ‖ * ‖evol (H z) (-τ)‖ ≤ Real.exp (ρ₀ * h) := by
  -- `‖H(z) - H(z)†‖ = ‖H(z) - H(z̄)‖ ≤ 2h |Im z| ≤ 2 h ρ₀`
  have hstar : star (H z) = H (starRingEnd ℂ z) := by
    have := hHsym _ (conj_mem_stripDom hz)
    rw [Complex.conj_conj] at this
    exact this
  have hanti : ‖H z - star (H z)‖ / 2 ≤ h * ρ₀ := by
    rw [hstar]
    have h1 := norm_sub_conj_le hHan hH' hz
    have h2 := abs_im_lt_of_mem_stripDom hz
    nlinarith [abs_nonneg z.im]
  have hρ : 0 ≤ ρ₀ := (abs_nonneg _).trans (abs_im_lt_of_mem_stripDom hz).le
  have hb : ∀ t : ℝ, |t| ≤ 1 / 2 → ‖evol (H z) t‖ ≤ Real.exp (ρ₀ * h / 2) := by
    intro t ht
    refine (norm_evol_le_exp (H z) t).trans (Real.exp_le_exp.mpr ?_)
    have : ‖H z - star (H z)‖ / 2 * |t| ≤ h * ρ₀ * (1 / 2) :=
      mul_le_mul hanti ht (abs_nonneg _) (by positivity)
    linarith
  calc ‖evol (H z) τ‖ * ‖evol (H z) (-τ)‖
      ≤ Real.exp (ρ₀ * h / 2) * Real.exp (ρ₀ * h / 2) :=
        mul_le_mul (hb τ hτ) (hb (-τ) (by rwa [abs_neg])) (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (ρ₀ * h) := by rw [← Real.exp_add]; ring_nf

end RoundedClocksExt
