/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.LZGauss
public import RoundedClocksExt.LZPrim

/-!
# Stationary phase on `[0,1]` without a cutoff (lz.tex, Lemma `sp`, first half)

Near a simple stationary point `s*` write `Φ = Φ(s*) + (v/2) x²` with `x` the Morse variable, and split the
amplitude as `a = a(s*) x' e^{-x²} + r Φ'`. The first piece becomes, after the substitution `y = x(s)`, the
Gaussian-weighted Fresnel integral over `[x(0), x(1)]`; its tails outside that interval are `O(1/|μ|)`
(`norm_integral_gauss_tail_le`, `norm_integral_gauss_trunc_sub_le`). The second piece is `O(1/T)` by one
integration by parts (`norm_integral_mul_deriv_chirp_le`). `norm_integral_stationary_phase_le` assembles them.
No cutoff function and no inverse of `x` are needed.
-/

@[expose] public section

open Complex Real MeasureTheory intervalIntegral Set Filter

noncomputable section

namespace RoundedClocksExt.LZ

theorem norm_cexp_neg_mul_sq_le {b : ℂ} (hb : 0 ≤ b.re) (x : ℝ) : ‖cexp (-b * (x : ℂ) ^ 2)‖ ≤ 1 := by
  rw [Complex.norm_exp, show (x : ℂ) ^ 2 = ((x ^ 2 : ℝ) : ℂ) by push_cast; ring, mul_comm, re_ofReal_mul,
    neg_re]
  exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])

/-- **The Gaussian tail.** For `Re b ≥ 0`, `b ≠ 0` and `0 < X ≤ R`,
`‖∫_X^R e^{-bx²} dx‖ ≤ 1/(|b| X)` (integrate by parts against `∂ₓ e^{-bx²} = −2bx e^{-bx²}`). -/
theorem norm_integral_gauss_tail_le {b : ℂ} (hb : 0 ≤ b.re) (hb0 : b ≠ 0) {X R : ℝ} (hX : 0 < X)
    (hXR : X ≤ R) : ‖∫ x in X..R, cexp (-b * (x : ℂ) ^ 2)‖ ≤ 1 / (‖b‖ * X) := by
  have hpos : ∀ x ∈ uIcc X R, 0 < x := fun x hx ↦ by
    rw [uIcc_of_le hXR] at hx; exact hX.trans_le hx.1
  have hB : 0 < ‖b‖ := norm_pos_iff.2 hb0
  set u : ℝ → ℂ := fun x ↦ ((x⁻¹ : ℝ) : ℂ) with hu
  set u' : ℝ → ℂ := fun x ↦ ((-(x ^ 2)⁻¹ : ℝ) : ℂ) with hu'
  set v : ℝ → ℂ := fun x ↦ -(2 * b)⁻¹ * cexp (-b * (x : ℂ) ^ 2) with hv
  set v' : ℝ → ℂ := fun x ↦ (x : ℂ) * cexp (-b * (x : ℂ) ^ 2) with hv'
  have hud : ∀ x ∈ uIcc X R, HasDerivAt u (u' x) x := fun x hx ↦
    (hasDerivAt_inv (hpos x hx).ne').ofReal_comp
  have hvd : ∀ x ∈ uIcc X R, HasDerivAt v (v' x) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ ↦ -b * (y : ℂ) ^ 2) (-b * (2 * (x : ℂ))) x := by
      have := ((hasDerivAt_id (x : ℂ)).pow 2).const_mul (-b) |>.comp_ofReal
      simpa using this
    have h2 := (h1.cexp).const_mul (-(2 * b)⁻¹)
    convert h2 using 1
    simp only [hv']
    field_simp
  have hu'c : ContinuousOn u' (uIcc X R) := by
    apply continuous_ofReal.comp_continuousOn
    exact ((continuous_pow 2).continuousOn.inv₀ fun x hx ↦ pow_ne_zero 2 (hpos x hx).ne').neg
  have hv'c : Continuous v' := by rw [hv']; fun_prop
  have heq : ∫ x in X..R, cexp (-b * (x : ℂ) ^ 2) = ∫ x in X..R, u x * v' x := by
    refine integral_congr fun x hx ↦ ?_
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (hpos x hx).ne'
    simp only [hu, hv']
    push_cast
    field_simp
  rw [heq, integral_mul_deriv_eq_deriv_mul hud hvd hu'c.intervalIntegrable
    (hv'c.intervalIntegrable _ _)]
  have hvn : ∀ x, ‖v x‖ ≤ (2 * ‖b‖)⁻¹ := fun x ↦ by
    simp only [hv, norm_mul, norm_neg, norm_inv]
    rw [RCLike.norm_ofNat]
    exact mul_le_of_le_one_right (by positivity) (norm_cexp_neg_mul_sq_le hb x)
  have hun : ∀ x, 0 < x → ‖u x‖ = x⁻¹ := fun x hx ↦ by
    simp only [hu, norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hx)]
  -- the integral of `x⁻²`
  have hsq : ∫ x in X..R, (x ^ 2)⁻¹ * (2 * ‖b‖)⁻¹ = (X⁻¹ - R⁻¹) * (2 * ‖b‖)⁻¹ := by
    rw [intervalIntegral.integral_mul_const]
    congr 1
    have : ∫ x in X..R, (x ^ 2)⁻¹ = (-R⁻¹) - (-X⁻¹) := by
      apply integral_eq_sub_of_hasDerivAt
      · intro x hx
        have := (hasDerivAt_inv (hpos x hx).ne').neg
        simpa using this
      · exact ((continuous_pow 2).continuousOn.inv₀ fun x hx ↦ pow_ne_zero 2 (hpos x hx).ne').intervalIntegrable
    rw [this]; ring
  have hint : ‖∫ x in X..R, u' x * v x‖ ≤ (X⁻¹ - R⁻¹) * (2 * ‖b‖)⁻¹ := by
    rw [← hsq]
    refine intervalIntegral.norm_integral_le_of_norm_le hXR
      (Eventually.of_forall fun x hx ↦ ?_) ?_
    · have hx0 : 0 < x := hX.trans hx.1
      rw [norm_mul]
      have : ‖u' x‖ = (x ^ 2)⁻¹ := by
        simp only [hu', norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.2 (pow_pos hx0 2))]
      rw [this]
      exact mul_le_mul_of_nonneg_left (hvn x) (by positivity)
    · exact (((continuous_pow 2).continuousOn.inv₀ fun x hx ↦ pow_ne_zero 2 (hpos x hx).ne').mul
        continuousOn_const).intervalIntegrable
  have hR : 0 < R := hX.trans_le hXR
  calc ‖u R * v R - u X * v X - ∫ x in X..R, u' x * v x‖
      ≤ ‖u R‖ * ‖v R‖ + ‖u X‖ * ‖v X‖ + ‖∫ x in X..R, u' x * v x‖ := by
        rw [← norm_mul, ← norm_mul]
        have h1 := norm_sub_le (u R * v R - u X * v X) (∫ x in X..R, u' x * v x)
        have h2 := norm_sub_le (u R * v R) (u X * v X)
        linarith
    _ ≤ R⁻¹ * (2 * ‖b‖)⁻¹ + X⁻¹ * (2 * ‖b‖)⁻¹ + (X⁻¹ - R⁻¹) * (2 * ‖b‖)⁻¹ := by
        rw [hun R hR, hun X hX]
        gcongr
        · exact hvn R
        · exact hvn X
    _ = 1 / (‖b‖ * X) := by field_simp; ring

/-- **The truncated Gaussian-weighted integral.** For `Re b > 0` and `X₀ < 0 < X₁`,
`‖∫_{X₀}^{X₁} e^{-bx²} dx − (π/b)^{1/2}‖ ≤ 1/(|b| X₁) + 1/(|b| (−X₀))`. -/
theorem norm_integral_gauss_trunc_sub_le {b : ℂ} (hb : 0 < b.re) {X₀ X₁ : ℝ} (h0 : X₀ < 0)
    (h1 : 0 < X₁) :
    ‖(∫ x in X₀..X₁, cexp (-b * (x : ℂ) ^ 2)) - (π / b) ^ (1 / 2 : ℂ)‖ ≤
      1 / (‖b‖ * X₁) + 1 / (‖b‖ * (-X₀)) := by
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  set f : ℝ → ℂ := fun x ↦ cexp (-b * (x : ℂ) ^ 2) with hf
  have hfc : Continuous f := by rw [hf]; fun_prop
  have hfi : ∀ a c : ℝ, IntervalIntegrable f volume a c := fun a c ↦ hfc.intervalIntegrable a c
  have hlim : Tendsto (fun R : ℝ ↦ ∫ x in -R..R, f x) atTop (nhds ((π / b) ^ (1 / 2 : ℂ))) := by
    rw [← integral_gaussian_complex hb]
    exact intervalIntegral_tendsto_integral (integrable_cexp_neg_mul_sq hb) tendsto_neg_atTop_atBot
      tendsto_id
  have hlim' : Tendsto (fun R : ℝ ↦ ‖(∫ x in X₀..X₁, f x) - ∫ x in -R..R, f x‖) atTop
      (nhds ‖(∫ x in X₀..X₁, f x) - (π / b) ^ (1 / 2 : ℂ)‖) :=
    (tendsto_const_nhds.sub hlim).norm
  refine le_of_tendsto hlim' ?_
  filter_upwards [eventually_ge_atTop (max X₁ (-X₀))] with R hR
  have hR1 : X₁ ≤ R := (le_max_left _ _).trans hR
  have hR0 : -X₀ ≤ R := (le_max_right _ _).trans hR
  have hsplit : ∫ x in -R..R, f x =
      (∫ x in -R..X₀, f x) + (∫ x in X₀..X₁, f x) + ∫ x in X₁..R, f x := by
    rw [integral_add_adjacent_intervals (hfi _ _) (hfi _ _),
      integral_add_adjacent_intervals (hfi _ _) (hfi _ _)]
  have hleft : ∫ x in -R..X₀, f x = ∫ x in -X₀..R, f x := by
    have h := intervalIntegral.integral_comp_neg (a := -X₀) (b := R) f
    simp only [neg_neg] at h
    rw [← h]
    congr 1; funext x; simp [hf]
  rw [hsplit, hleft]
  have e : (∫ x in X₀..X₁, f x) -
      ((∫ x in -X₀..R, f x) + (∫ x in X₀..X₁, f x) + ∫ x in X₁..R, f x) =
      -((∫ x in X₁..R, f x) + ∫ x in -X₀..R, f x) := by ring
  rw [e, norm_neg]
  exact (norm_add_le _ _).trans (add_le_add (norm_integral_gauss_tail_le hb.le hb0 h1 hR1)
    (norm_integral_gauss_tail_le hb.le hb0 (by linarith) hR0))

/-- **Stationary phase on `[0,1]` (lz.tex, Lemma `sp`).** Let `T ≠ 0`, `v ≠ 0`, `μ = Tv/2`. Suppose, on `[0,1]`:
`x ∈ C¹` with `x(0) < 0 < x(1)` (the Morse variable), `Φ ∈ C¹` with `Φ = Φ₀ + (v/2) x²`, `r ∈ C¹`, and the
amplitude splits as `a = a₀ x' e^{-x²} + r Φ'`. Then
`‖∫₀¹ a e^{iTΦ} − a₀ e^{iTΦ₀} e^{iπ sgn(μ)/4} √(π/|μ|)‖ ≤
  |a₀| (1/(|μ| x(1)) + 1/(|μ| (−x(0))) + √2 π/(μ² √(π/|μ|))) + (|r(0)| + |r(1)| + ∫₀¹|r'|)/|T|`.
With `μ = Tv/2` the main term is `a₀ e^{iTΦ₀} e^{iπ sgn(v)/4} √(2π/(T|v|))` (for `T > 0`) and the error is `O(1/T)`. -/
theorem norm_integral_stationary_phase_le {T v Φ₀ : ℝ} (hT : T ≠ 0) (hv : v ≠ 0) (a₀ : ℂ)
    {a r r' : ℝ → ℂ} {x x' Φ φ : ℝ → ℝ}
    (hx : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt x (x' s) s) (hx' : ContinuousOn x' (uIcc 0 1))
    (hx0 : x 0 < 0) (hx1 : 0 < x 1)
    (hΦ : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt Φ (φ s) s) (hφ : ContinuousOn φ (uIcc 0 1))
    (hΦx : ∀ s ∈ uIcc (0 : ℝ) 1, Φ s = Φ₀ + v / 2 * x s ^ 2)
    (hr : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt r (r' s) s) (hr' : ContinuousOn r' (uIcc 0 1))
    (ha : ∀ s ∈ uIcc (0 : ℝ) 1, a s = a₀ * x' s * cexp (-(x s : ℂ) ^ 2) + r s * φ s) :
    ‖(∫ s in (0 : ℝ)..1, a s * cexp (I * T * Φ s)) -
        a₀ * cexp (I * T * Φ₀) * fresnelValue (T * v / 2)‖ ≤
      ‖a₀‖ * (1 / (|T * v / 2| * x 1) + 1 / (|T * v / 2| * (-x 0)) +
          √2 * π / ((T * v / 2) ^ 2 * √(π / |T * v / 2|))) +
        (‖r 0‖ + ‖r 1‖ + ∫ s in (0 : ℝ)..1, ‖r' s‖) / |T| := by
  set μ : ℝ := T * v / 2 with hμ
  have hμ0 : μ ≠ 0 := by rw [hμ]; exact div_ne_zero (mul_ne_zero hT hv) two_ne_zero
  set b : ℂ := 1 - I * μ with hbdef
  have hbre : 0 < b.re := by simp [hbdef]
  have hbn : |μ| ≤ ‖b‖ := by have := abs_im_le_norm b; simpa [hbdef] using this
  have hμpos : 0 < |μ| := abs_pos.2 hμ0
  have hxc : ContinuousOn x (uIcc 0 1) := fun s hs ↦ (hx s hs).continuousAt.continuousWithinAt
  have hΦc : ContinuousOn Φ (uIcc 0 1) := fun s hs ↦ (hΦ s hs).continuousAt.continuousWithinAt
  have hrc : ContinuousOn r (uIcc 0 1) := fun s hs ↦ (hr s hs).continuousAt.continuousWithinAt
  set g : ℝ → ℂ := fun y ↦ cexp (-b * (y : ℂ) ^ 2) with hg
  have hgc : Continuous g := by rw [hg]; fun_prop
  -- the integrand splits
  have hsplit : ∀ s ∈ uIcc (0 : ℝ) 1, a s * cexp (I * T * Φ s) =
      a₀ * cexp (I * T * Φ₀) * ((x' s : ℂ) * g (x s)) + r s * ((φ s : ℂ) * cexp (I * T * Φ s)) := by
    intro s hs
    rw [ha s hs, hΦx s hs]
    have : cexp (I * T * ((Φ₀ + v / 2 * x s ^ 2 : ℝ) : ℂ)) * cexp (-(x s : ℂ) ^ 2) =
        cexp (I * T * Φ₀) * g (x s) := by
      rw [← Complex.exp_add, hg, ← Complex.exp_add]
      congr 1
      simp only [hbdef, hμ]
      push_cast
      ring
    linear_combination (a₀ * x' s) * this
  have hc1 : ContinuousOn (fun s ↦ (x' s : ℂ) * g (x s)) (uIcc 0 1) :=
    (continuous_ofReal.comp_continuousOn hx').mul (hgc.comp_continuousOn hxc)
  have hc2 : ContinuousOn (fun s ↦ r s * ((φ s : ℂ) * cexp (I * T * Φ s))) (uIcc 0 1) :=
    hrc.mul ((continuous_ofReal.comp_continuousOn hφ).mul (continuous_exp.comp_continuousOn
      (continuousOn_const.mul (continuous_ofReal.comp_continuousOn hΦc))))
  rw [integral_congr hsplit, integral_add (hc1.intervalIntegrable.const_mul _) hc2.intervalIntegrable,
    intervalIntegral.integral_const_mul]
  -- the substitution `y = x(s)`
  have hsub : ∫ s in (0 : ℝ)..1, (x' s : ℂ) * g (x s) = ∫ y in x 0..x 1, g y := by
    have h := intervalIntegral.integral_comp_smul_deriv hx hx' hgc
    simpa [Function.comp, Complex.real_smul] using h
  rw [hsub]
  have hgauss := norm_integral_gauss_trunc_sub_le hbre hx0 hx1
  have hfres := norm_gauss_chirp_sub_le hμ0
  have hparts := norm_integral_mul_deriv_chirp_le hT zero_le_one hr hΦ hr' hφ
  have hunit : ‖cexp (I * T * Φ₀)‖ = 1 := norm_cexp_I_mul T Φ₀
  have e : a₀ * cexp (I * T * Φ₀) * (∫ y in x 0..x 1, g y) + (∫ s in (0 : ℝ)..1,
        r s * ((φ s : ℂ) * cexp (I * T * Φ s))) - a₀ * cexp (I * T * Φ₀) * fresnelValue μ =
      a₀ * cexp (I * T * Φ₀) * (((∫ y in x 0..x 1, g y) - (π / b) ^ (1 / 2 : ℂ)) +
        ((π / b) ^ (1 / 2 : ℂ) - fresnelValue μ)) +
      ∫ s in (0 : ℝ)..1, r s * ((φ s : ℂ) * cexp (I * T * Φ s)) := by ring
  rw [e]
  have htail : 1 / (‖b‖ * x 1) + 1 / (‖b‖ * (-x 0)) ≤ 1 / (|μ| * x 1) + 1 / (|μ| * (-x 0)) := by
    have hnx : 0 < -x 0 := by linarith
    exact add_le_add (one_div_le_one_div_of_le (mul_pos hμpos hx1) (mul_le_mul_of_nonneg_right hbn hx1.le))
      (one_div_le_one_div_of_le (mul_pos hμpos hnx) (mul_le_mul_of_nonneg_right hbn hnx.le))
  refine (norm_add_le _ _).trans (add_le_add ?_ hparts)
  rw [norm_mul, norm_mul, hunit, mul_one]
  gcongr
  refine (norm_add_le _ _).trans (add_le_add (hgauss.trans htail) ?_)
  simpa [hbdef] using hfres

end RoundedClocksExt.LZ
