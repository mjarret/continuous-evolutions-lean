/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Data.Real.Sign

/-!
# The Gaussian-weighted Fresnel integral (lz.tex, Lemma `sp`, the model integral)

Stationary phase at a simple stationary point reduces to the model integral
`∫_ℝ ρ(x) e^{iμx²} dx`. With the Gaussian weight `ρ(x) = e^{-x²}` this integral has the closed form
`(π/(1 − iμ))^{1/2}` (`integral_gauss_chirp`), so no improper Fresnel integral is needed. As `|μ| → ∞`
it equals `e^{iπ sgn(μ)/4} √(π/|μ|)` up to `√2 π / (μ² √(π/|μ|)) = √(2π) |μ|^{-3/2}`
(`norm_gauss_chirp_sub_le`).
-/

@[expose] public section

open Complex Real MeasureTheory

noncomputable section

namespace RoundedClocksExt.LZ

/-- The principal square root of a number in the open right half plane has positive real part. -/
theorem re_cpow_half_pos {x : ℂ} (hx : 0 < x.re) : 0 < (x ^ (1 / 2 : ℂ)).re := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  rw [cpow_def_of_ne_zero hx0, exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
  all_goals
    have h := abs_arg_lt_pi_div_two_iff.2 (Or.inl hx)
    rw [abs_lt] at h
    simp only [mul_im, log_im, log_re, one_div, inv_re, inv_im, re_ofNat, im_ofNat]
    norm_num
    linarith [h.1, h.2, Real.pi_pos]

/-- **The Gaussian-weighted Fresnel integral.** `∫_ℝ e^{-x²} e^{iμx²} dx = (π/(1 − iμ))^{1/2}`. -/
theorem integral_gauss_chirp (μ : ℝ) :
    ∫ x : ℝ, cexp (-(x : ℂ) ^ 2) * cexp (I * μ * (x : ℂ) ^ 2) = (π / (1 - I * μ)) ^ (1 / 2 : ℂ) := by
  have h : ∀ x : ℝ, cexp (-(x : ℂ) ^ 2) * cexp (I * μ * (x : ℂ) ^ 2) =
      cexp (-(1 - I * μ) * (x : ℂ) ^ 2) := fun x ↦ by rw [← Complex.exp_add]; ring_nf
  simp_rw [h]
  exact integral_gaussian_complex (by simp)

/-- The Fresnel value `e^{iπ sgn(μ)/4} √(π/|μ|)`; its square is `iπ/μ`. -/
def fresnelValue (μ : ℝ) : ℂ := cexp (((π * Real.sign μ / 4 : ℝ) : ℂ) * I) * (√(π / |μ|) : ℝ)

theorem fresnelValue_sq {μ : ℝ} (hμ : μ ≠ 0) : fresnelValue μ ^ 2 = I * π / μ := by
  have hsq : ((√(π / |μ|) : ℝ) : ℂ) ^ 2 = ((π / |μ| : ℝ) : ℂ) := by
    rw [← ofReal_pow, Real.sq_sqrt (by positivity)]
  rw [fresnelValue, mul_pow, hsq, ← Complex.exp_nat_mul]
  rcases lt_or_gt_of_ne hμ with h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]
    have : ((2 : ℕ) : ℂ) * (((π * (-1) / 4 : ℝ) : ℂ) * I) = -(π / 2 * I) := by push_cast; ring
    rw [this, Complex.exp_neg, exp_pi_div_two_mul_I]
    have : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ
    push_cast
    field_simp
    rw [I_sq]
  · rw [Real.sign_of_pos h, abs_of_pos h]
    have : ((2 : ℕ) : ℂ) * (((π * 1 / 4 : ℝ) : ℂ) * I) = π / 2 * I := by push_cast; ring
    rw [this, exp_pi_div_two_mul_I]
    push_cast
    ring

theorem fresnelValue_re {μ : ℝ} (hμ : μ ≠ 0) : (fresnelValue μ).re = √2 / 2 * √(π / |μ|) := by
  rw [fresnelValue, re_mul_ofReal, exp_ofReal_mul_I_re]
  rcases lt_or_gt_of_ne hμ with h | h
  · rw [Real.sign_of_neg h, show π * (-1) / 4 = -(π / 4) by ring, Real.cos_neg, cos_pi_div_four]
  · rw [Real.sign_of_pos h, show π * 1 / 4 = π / 4 by ring, cos_pi_div_four]

/-- **The model integral at large frequency.** For `μ ≠ 0`,
`‖(π/(1 − iμ))^{1/2} − e^{iπ sgn(μ)/4} √(π/|μ|)‖ ≤ √2 π / (μ² √(π/|μ|))`, i.e. `≤ √(2π) |μ|^{-3/2}`.
Proof: both numbers lie in the right half plane, their squares differ by `−iπ/(μ(1 − iμ))`, of norm
`≤ π/μ²`, and `|z + w| ≥ Re w`. -/
theorem norm_gauss_chirp_sub_le {μ : ℝ} (hμ : μ ≠ 0) :
    ‖(π / (1 - I * μ)) ^ (1 / 2 : ℂ) - fresnelValue μ‖ ≤ √2 * π / (μ ^ 2 * √(π / |μ|)) := by
  set x : ℂ := π / (1 - I * μ) with hx
  set z : ℂ := x ^ (1 / 2 : ℂ) with hz
  set w := fresnelValue μ with hw
  have hb : (1 - I * μ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hμc : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ
  have hxre : 0 < x.re := by
    rw [hx, div_re]; simp [normSq_apply]
    ring_nf; positivity
  have hz2 : z ^ 2 = x := by rw [hz, one_div]; exact cpow_ofNat_inv_pow x 2
  have hzre : 0 < z.re := re_cpow_half_pos hxre
  have hr : 0 < √(π / |μ|) := Real.sqrt_pos.2 (by positivity)
  have hc : 0 < √2 / 2 * √(π / |μ|) := by positivity
  have hwre := fresnelValue_re hμ
  -- the difference of squares
  have hdiff : (z - w) * (z + w) = -(I * π) / (μ * (1 - I * μ)) := by
    have : (z - w) * (z + w) = z ^ 2 - w ^ 2 := by ring
    rw [this, hz2, hw, fresnelValue_sq hμ, hx]
    field_simp
    ring_nf
    rw [I_sq]; ring
  have hnb : |μ| ≤ ‖1 - I * μ‖ := by
    have := abs_im_le_norm (1 - I * μ); simpa using this
  have hnum : ‖(z - w) * (z + w)‖ ≤ π / μ ^ 2 := by
    rw [hdiff, norm_div, norm_neg, norm_mul, norm_mul, norm_I, one_mul, norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_real, Real.norm_eq_abs, ← sq_abs μ, sq]
    gcongr
  have hsum : √2 / 2 * √(π / |μ|) ≤ ‖z + w‖ := by
    calc √2 / 2 * √(π / |μ|) ≤ (z + w).re := by rw [add_re, hwre]; linarith
      _ ≤ ‖z + w‖ := re_le_norm _
  have hmain : ‖z - w‖ ≤ π / μ ^ 2 / (√2 / 2 * √(π / |μ|)) := by
    rw [le_div_iff₀ hc]
    calc ‖z - w‖ * (√2 / 2 * √(π / |μ|)) ≤ ‖z - w‖ * ‖z + w‖ := by gcongr
      _ = ‖(z - w) * (z + w)‖ := (norm_mul _ _).symm
      _ ≤ π / μ ^ 2 := hnum
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2 : 0 < √2 := by positivity
  have hμ2 : 0 < μ ^ 2 := by positivity
  calc ‖z - w‖ ≤ π / μ ^ 2 / (√2 / 2 * √(π / |μ|)) := hmain
    _ = √2 * π / (μ ^ 2 * √(π / |μ|)) := by
      field_simp
      nlinarith [h2]

/-- `‖e^{iμx²}‖ = 1`. -/
theorem norm_chirp (μ x : ℝ) : ‖cexp (I * μ * (x : ℂ) ^ 2)‖ = 1 := by
  rw [show I * μ * (x : ℂ) ^ 2 = ((μ * x ^ 2 : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]

/-- **The odd part of the stationary-phase integrand (lz.tex, Lemma `sp`).** For `μ ≠ 0` and
`R ∈ C¹(ℝ)` with `R`, `R'` and `xR` integrable,
`∫_ℝ x R(x) e^{iμx²} dx = −(2iμ)⁻¹ ∫_ℝ R'(x) e^{iμx²} dx` (integration by parts against
`∂ₓ e^{iμx²} = 2iμx e^{iμx²}`; the boundary terms vanish because `R` is integrable). -/
theorem integral_mul_chirp_eq {μ : ℝ} (hμ : μ ≠ 0) {R R' : ℝ → ℂ}
    (hR : ∀ x, HasDerivAt R (R' x) x) (hRi : Integrable R) (hR'i : Integrable R')
    (hxR : Integrable fun x : ℝ ↦ (x : ℂ) * R x) :
    ∫ x : ℝ, (x : ℂ) * R x * cexp (I * μ * (x : ℂ) ^ 2) =
      -(2 * I * μ)⁻¹ * ∫ x : ℝ, R' x * cexp (I * μ * (x : ℂ) ^ 2) := by
  have hμc : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ
  have hc : (2 * I * μ : ℂ) ≠ 0 := by simp [hμc, I_ne_zero]
  set v : ℝ → ℂ := fun x ↦ (2 * I * μ)⁻¹ * cexp (I * μ * (x : ℂ) ^ 2) with hv
  have hv' : ∀ x : ℝ, HasDerivAt v ((x : ℂ) * cexp (I * μ * (x : ℂ) ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ ↦ I * μ * (y : ℂ) ^ 2) (I * μ * (2 * (x : ℂ))) x := by
      have := ((hasDerivAt_id (x : ℂ)).pow 2).const_mul (I * μ) |>.comp_ofReal
      simpa using this
    have h2 := (h1.cexp).const_mul (2 * I * μ)⁻¹
    convert h2 using 1
    field_simp
  have hvb : ∀ x : ℝ, ‖v x‖ ≤ ‖(2 * I * μ)⁻¹‖ := fun x ↦ by
    simp only [hv, norm_mul, norm_chirp, mul_one, le_refl]
  have hvc : Continuous v := by rw [hv]; fun_prop
  have hchc : Continuous fun x : ℝ ↦ cexp (I * μ * (x : ℂ) ^ 2) := by fun_prop
  have e := integral_mul_deriv_eq_deriv_mul_of_integrable hR hv'
    (by
      refine (hxR.mul_bdd hchc.aestronglyMeasurable (c := 1)
        (Filter.Eventually.of_forall fun x ↦ (norm_chirp μ x).le)).congr ?_
      exact Filter.Eventually.of_forall fun x ↦ by simp only [Pi.mul_apply]; ring)
    (hR'i.mul_bdd hvc.aestronglyMeasurable (Filter.Eventually.of_forall hvb))
    (hRi.mul_bdd hvc.aestronglyMeasurable (Filter.Eventually.of_forall hvb))
  have lhs : ∫ x : ℝ, (x : ℂ) * R x * cexp (I * μ * (x : ℂ) ^ 2) =
      ∫ x : ℝ, R x * ((x : ℂ) * cexp (I * μ * (x : ℂ) ^ 2)) := by
    congr 1; funext x; ring
  rw [lhs, e, hv]
  simp only
  rw [← integral_const_mul, ← integral_neg]
  congr 1; funext x; ring

/-- The bound form: `‖∫_ℝ x R(x) e^{iμx²} dx‖ ≤ (2|μ|)⁻¹ ∫_ℝ ‖R'‖`. -/
theorem norm_integral_mul_chirp_le {μ : ℝ} (hμ : μ ≠ 0) {R R' : ℝ → ℂ}
    (hR : ∀ x, HasDerivAt R (R' x) x) (hRi : Integrable R) (hR'i : Integrable R')
    (hxR : Integrable fun x : ℝ ↦ (x : ℂ) * R x) :
    ‖∫ x : ℝ, (x : ℂ) * R x * cexp (I * μ * (x : ℂ) ^ 2)‖ ≤ (2 * |μ|)⁻¹ * ∫ x : ℝ, ‖R' x‖ := by
  rw [integral_mul_chirp_eq hμ hR hRi hR'i hxR, norm_mul, norm_neg, norm_inv]
  have hn : ‖(2 * I * μ : ℂ)‖ = 2 * |μ| := by
    rw [norm_mul, norm_mul, norm_I, norm_real, Real.norm_eq_abs]; norm_num
  rw [hn]
  gcongr
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1; funext x; rw [norm_mul, norm_chirp, mul_one]

/-- **Stationary phase in the Morse variable, Gaussian form (lz.tex, Lemma `sp`).** Let `μ ≠ 0` and
let `G(x) = G₀ e^{-x²} + x R(x)` with `R ∈ C¹(ℝ)` and `R`, `R'`, `xR` integrable. Then
`‖∫_ℝ G(x) e^{iμx²} dx − G₀ e^{iπ sgn(μ)/4} √(π/|μ|)‖ ≤ |G₀| √2 π/(μ² √(π/|μ|)) + (2|μ|)⁻¹ ∫‖R'‖`.
With `μ = Tv/2` the main term is `G₀ e^{iπ sgn(v)/4} √(2π/(T|v|))` and the error is `O(1/T)`. -/
theorem norm_integral_chirp_sub_fresnel_le {μ : ℝ} (hμ : μ ≠ 0) (G₀ : ℂ) {R R' : ℝ → ℂ}
    (hR : ∀ x, HasDerivAt R (R' x) x) (hRi : Integrable R) (hR'i : Integrable R')
    (hxR : Integrable fun x : ℝ ↦ (x : ℂ) * R x) :
    ‖(∫ x : ℝ, (G₀ * cexp (-(x : ℂ) ^ 2) + (x : ℂ) * R x) * cexp (I * μ * (x : ℂ) ^ 2)) -
        G₀ * fresnelValue μ‖ ≤
      ‖G₀‖ * (√2 * π / (μ ^ 2 * √(π / |μ|))) + (2 * |μ|)⁻¹ * ∫ x : ℝ, ‖R' x‖ := by
  have hchc : Continuous fun x : ℝ ↦ cexp (I * μ * (x : ℂ) ^ 2) := by fun_prop
  have hg : Integrable fun x : ℝ ↦ cexp (-(x : ℂ) ^ 2) * cexp (I * μ * (x : ℂ) ^ 2) := by
    have h := integrable_cexp_neg_mul_sq (b := 1 - I * μ) (by simp)
    refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only; rw [← Complex.exp_add]; ring_nf
  have hodd : Integrable fun x : ℝ ↦ (x : ℂ) * R x * cexp (I * μ * (x : ℂ) ^ 2) :=
    hxR.mul_bdd hchc.aestronglyMeasurable (c := 1)
      (Filter.Eventually.of_forall fun x ↦ (norm_chirp μ x).le)
  have hsplit : ∫ x : ℝ, (G₀ * cexp (-(x : ℂ) ^ 2) + (x : ℂ) * R x) * cexp (I * μ * (x : ℂ) ^ 2) =
      G₀ * (π / (1 - I * μ)) ^ (1 / 2 : ℂ) +
        ∫ x : ℝ, (x : ℂ) * R x * cexp (I * μ * (x : ℂ) ^ 2) := by
    have : (fun x : ℝ ↦ (G₀ * cexp (-(x : ℂ) ^ 2) + (x : ℂ) * R x) * cexp (I * μ * (x : ℂ) ^ 2)) =
        fun x : ℝ ↦ G₀ * (cexp (-(x : ℂ) ^ 2) * cexp (I * μ * (x : ℂ) ^ 2)) +
          (x : ℂ) * R x * cexp (I * μ * (x : ℂ) ^ 2) := by funext x; ring
    rw [this, integral_add (hg.const_mul G₀) hodd, integral_const_mul, integral_gauss_chirp]
  have key : ‖G₀ * (π / (1 - I * μ)) ^ (1 / 2 : ℂ) +
        (∫ x : ℝ, (x : ℂ) * R x * cexp (I * μ * (x : ℂ) ^ 2)) - G₀ * fresnelValue μ‖ ≤
      ‖G₀‖ * (√2 * π / (μ ^ 2 * √(π / |μ|))) + (2 * |μ|)⁻¹ * ∫ x : ℝ, ‖R' x‖ := by
    rw [show ∀ a b c : ℂ, a * b + c - a * fresnelValue μ = a * (b - fresnelValue μ) + c by
      intros; ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_integral_mul_chirp_le hμ hR hRi hR'i hxR))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_gauss_chirp_sub_le hμ) (norm_nonneg _)
  rw [← hsplit] at key
  exact key

end RoundedClocksExt.LZ
