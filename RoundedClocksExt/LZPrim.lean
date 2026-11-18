/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Topology.Order.Compact

/-!
# Primitives of oscillatory integrals (lz.tex, Lemma `prim`)

For a real phase `Φ` and an amplitude `a`, `∫ a e^{iTΦ}` is small when `Φ' ≠ 0`: write `a = b Φ'` and integrate
by parts against `∂ₛ e^{iTΦ} = iTΦ' e^{iTΦ}`. `norm_integral_mul_deriv_chirp_le` is the by-parts bound on one
interval; `exists_bound_nonstationary` is the non-stationary case of Lemma `prim` (`|e(u)| ≤ C/|T|`).
-/

@[expose] public section

open Complex Real MeasureTheory intervalIntegral Set

noncomputable section

namespace RoundedClocksExt.LZ

theorem norm_cexp_I_mul (T y : ℝ) : ‖cexp (I * T * y)‖ = 1 := by
  rw [show I * (T : ℂ) * (y : ℂ) = ((T * y : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]

/-- **One integration by parts (lz.tex, proof of Lemma `prim`).** If `b ∈ C¹` and `Φ ∈ C¹` on `[x, y]`
(`x ≤ y`) and `T ≠ 0`, then
`‖∫ₓʸ b Φ' e^{iTΦ}‖ ≤ (‖b(x)‖ + ‖b(y)‖ + ∫ₓʸ ‖b'‖) / |T|`. -/
theorem norm_integral_mul_deriv_chirp_le {T x y : ℝ} (hT : T ≠ 0) (hxy : x ≤ y)
    {b b' : ℝ → ℂ} {Φ φ : ℝ → ℝ}
    (hb : ∀ s ∈ uIcc x y, HasDerivAt b (b' s) s) (hΦ : ∀ s ∈ uIcc x y, HasDerivAt Φ (φ s) s)
    (hb' : ContinuousOn b' (uIcc x y)) (hφ : ContinuousOn φ (uIcc x y)) :
    ‖∫ s in x..y, b s * ((φ s : ℂ) * cexp (I * T * Φ s))‖ ≤
      (‖b x‖ + ‖b y‖ + ∫ s in x..y, ‖b' s‖) / |T| := by
  have hTc : (I * T : ℂ) ≠ 0 := by simp [hT, I_ne_zero]
  have hTr : (T : ℂ) ≠ 0 := by exact_mod_cast hT
  set v : ℝ → ℂ := fun s ↦ (I * T)⁻¹ * cexp (I * T * Φ s) with hv
  have hv' : ∀ s ∈ uIcc x y, HasDerivAt v ((φ s : ℂ) * cexp (I * T * Φ s)) s := by
    intro s hs
    have h1 : HasDerivAt (fun r : ℝ ↦ I * T * (Φ r : ℂ)) (I * T * (φ s : ℂ)) s :=
      ((hΦ s hs).ofReal_comp).const_mul (I * T)
    have h2 := (h1.cexp).const_mul (I * T)⁻¹
    convert h2 using 1
    field_simp
  have hΦc : ContinuousOn Φ (uIcc x y) := fun s hs ↦ (hΦ s hs).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun s ↦ (φ s : ℂ) * cexp (I * T * Φ s)) (uIcc x y) := by
    apply ContinuousOn.mul (continuous_ofReal.comp_continuousOn hφ)
    exact continuous_exp.comp_continuousOn
      (continuousOn_const.mul (continuous_ofReal.comp_continuousOn hΦc))
  rw [integral_mul_deriv_eq_deriv_mul hb hv' (hb'.intervalIntegrable) (hcont.intervalIntegrable)]
  have hvn : ∀ s, ‖v s‖ = |T|⁻¹ := fun s ↦ by
    simp only [hv, norm_mul, norm_inv, norm_cexp_I_mul, mul_one, norm_I, norm_real, Real.norm_eq_abs,
      one_mul]
  have hint : ‖∫ s in x..y, b' s * v s‖ ≤ (∫ s in x..y, ‖b' s‖) * |T|⁻¹ := by
    refine (intervalIntegral.norm_integral_le_integral_norm hxy).trans (le_of_eq ?_)
    rw [← intervalIntegral.integral_mul_const]
    congr 1; funext s; rw [norm_mul, hvn]
  calc ‖b y * v y - b x * v x - ∫ s in x..y, b' s * v s‖
      ≤ ‖b y * v y‖ + ‖b x * v x‖ + ‖∫ s in x..y, b' s * v s‖ := by
        have h1 := norm_sub_le (b y * v y - b x * v x) (∫ s in x..y, b' s * v s)
        have h2 := norm_sub_le (b y * v y) (b x * v x)
        linarith
    _ ≤ ‖b y‖ * |T|⁻¹ + ‖b x‖ * |T|⁻¹ + (∫ s in x..y, ‖b' s‖) * |T|⁻¹ := by
        rw [norm_mul (b y) (v y), norm_mul (b x) (v x), hvn, hvn]; linarith
    _ = (‖b x‖ + ‖b y‖ + ∫ s in x..y, ‖b' s‖) / |T| := by ring

/-- **Lemma `prim`, non-stationary case (lz.tex).** Let `a ∈ C¹[0,1]` (complex), `Φ ∈ C²[0,1]` (real) with
`|Φ'| ≥ Γ > 0` on `[0,1]`. Then there is `C` such that for every `T ≠ 0` and every `u ∈ [0,1]`,
`‖∫₀ᵘ a e^{iTΦ}‖ ≤ C/|T|`. (Derivatives are taken on `ℝ` at the points of `[0,1]`.) -/
theorem exists_bound_nonstationary {a a' : ℝ → ℂ} {Φ φ φ' : ℝ → ℝ} {Γ : ℝ} (hΓ : 0 < Γ)
    (ha : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt a (a' s) s)
    (hΦ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt Φ (φ s) s)
    (hφ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' s) s)
    (ha' : ContinuousOn a' (Icc 0 1)) (hφ' : ContinuousOn φ' (Icc 0 1))
    (hgap : ∀ s ∈ Icc (0 : ℝ) 1, Γ ≤ |φ s|) :
    ∃ C, ∀ T : ℝ, T ≠ 0 → ∀ u ∈ Icc (0 : ℝ) 1,
      ‖∫ s in (0 : ℝ)..u, a s * cexp (I * T * Φ s)‖ ≤ C / |T| := by
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, (φ s : ℂ) ≠ 0 := fun s hs h ↦ by
    have := hgap s hs; rw [ofReal_eq_zero.mp h, abs_zero] at this; linarith
  set b : ℝ → ℂ := fun s ↦ a s / φ s with hbdef
  set b' : ℝ → ℂ := fun s ↦ (a' s * φ s - a s * φ' s) / (φ s) ^ 2 with hb'def
  have hb : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt b (b' s) s := fun s hs ↦
    (ha s hs).div (hφ s hs).ofReal_comp (hne s hs)
  have hac : ContinuousOn a (Icc 0 1) := fun s hs ↦ (ha s hs).continuousAt.continuousWithinAt
  have hφc : ContinuousOn φ (Icc 0 1) := fun s hs ↦ (hφ s hs).continuousAt.continuousWithinAt
  have hb'c : ContinuousOn b' (Icc 0 1) := by
    refine ContinuousOn.div (ContinuousOn.sub (ha'.mul (continuous_ofReal.comp_continuousOn hφc))
      (hac.mul (continuous_ofReal.comp_continuousOn hφ'))) ?_ (fun s hs ↦ pow_ne_zero 2 (hne s hs))
    exact (continuous_ofReal.comp_continuousOn hφc).pow 2
  have hbc : ContinuousOn b (Icc 0 1) := fun s hs ↦ (hb s hs).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hbc
  obtain ⟨M', hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn hb'c
  refine ⟨2 * M + M', fun T hT u hu ↦ ?_⟩
  have hsub : uIcc 0 u ⊆ Icc (0 : ℝ) 1 := by
    rw [uIcc_of_le hu.1]; exact Icc_subset_Icc le_rfl hu.2
  have heq : ∫ s in (0 : ℝ)..u, a s * cexp (I * T * Φ s) =
      ∫ s in (0 : ℝ)..u, b s * ((φ s : ℂ) * cexp (I * T * Φ s)) := by
    refine integral_congr fun s hs ↦ ?_
    simp only [hbdef]
    field_simp [hne s (hsub hs)]
  rw [heq]
  refine (norm_integral_mul_deriv_chirp_le hT hu.1 (fun s hs ↦ hb s (hsub hs))
    (fun s hs ↦ hΦ s (hsub hs)) (hb'c.mono hsub) (hφc.mono hsub)).trans ?_
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg T)
  have h1 : ∫ s in (0 : ℝ)..u, ‖b' s‖ ≤ M' := by
    have := norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := u) (C := M') (f := fun s ↦ ‖b' s‖)
      (fun s hs ↦ by
        rw [norm_norm]; exact hM' s (hsub (uIoc_subset_uIcc hs)))
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hu.1] at this
    have hu1 : u ≤ 1 := hu.2
    have hM'0 : 0 ≤ M' := (norm_nonneg _).trans (hM' 0 ⟨le_rfl, zero_le_one⟩)
    calc ∫ s in (0 : ℝ)..u, ‖b' s‖ ≤ |∫ s in (0 : ℝ)..u, ‖b' s‖| := le_abs_self _
      _ ≤ M' * u := this
      _ ≤ M' * 1 := by gcongr
      _ = M' := mul_one _
  linarith [hM 0 ⟨le_rfl, zero_le_one⟩, hM u hu]

/-- `∫ₓʸ (s − s₀)⁻² ≤ 2/δ` when `|s − s₀| ≥ δ > 0` on `[x, y]`. -/
theorem integral_inv_sq_le {x y s₀ δ : ℝ} (hxy : x ≤ y) (hδ : 0 < δ)
    (hfar : ∀ s ∈ Icc x y, δ ≤ |s - s₀|) :
    ∫ s in x..y, ((s - s₀) ^ 2)⁻¹ ≤ 2 / δ := by
  have hne : ∀ s ∈ uIcc x y, s - s₀ ≠ 0 := fun s hs h ↦ by
    rw [uIcc_of_le hxy] at hs; have := hfar s hs; rw [h, abs_zero] at this; linarith
  have hd : ∀ s ∈ uIcc x y, HasDerivAt (fun r ↦ -(r - s₀)⁻¹) (((s - s₀) ^ 2)⁻¹) s := by
    intro s hs
    have h := (((hasDerivAt_id s).sub_const s₀).inv (hne s hs)).neg
    convert h using 1 <;> first | (simp only [neg_div, neg_neg, one_div, id]) | (funext r; simp) | simp
  have hc : ContinuousOn (fun s ↦ ((s - s₀) ^ 2)⁻¹) (uIcc x y) :=
    ((continuous_id.sub continuous_const).pow 2).continuousOn.inv₀ fun s hs ↦ pow_ne_zero 2 (hne s hs)
  rw [integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  have hx := hfar x ⟨le_rfl, hxy⟩
  have hy := hfar y ⟨hxy, le_rfl⟩
  have b1 : -(x - s₀)⁻¹ ≥ -(1 / δ) := by
    have : (x - s₀)⁻¹ ≤ |x - s₀|⁻¹ := (le_abs_self _).trans (by rw [abs_inv])
    have h2 : |x - s₀|⁻¹ ≤ 1 / δ := by rw [one_div]; exact inv_anti₀ hδ hx
    linarith
  have b2 : -(y - s₀)⁻¹ ≤ 1 / δ := by
    have : -(y - s₀)⁻¹ ≤ |y - s₀|⁻¹ := (neg_le_abs _).trans (by rw [abs_inv])
    have h2 : |y - s₀|⁻¹ ≤ 1 / δ := by rw [one_div]; exact inv_anti₀ hδ hy
    linarith
  have : 2 / δ = 1 / δ + 1 / δ := by ring
  linarith

/-- **Lemma `prim` away from a stationary point (lz.tex).** Let `a ∈ C¹[0,1]`, `Φ ∈ C²[0,1]` with
`|Φ'(s)| ≥ c |s − s₀|` on `[0,1]` (`c > 0`, `s₀ ∈ [0,1]`), and bounds `‖a‖ ≤ Mₐ`, `‖a'‖ ≤ Mₐ'`, `|Φ''| ≤ M`
on `[0,1]`. If `[x, y] ⊆ [0,1]` keeps distance `δ > 0` from `s₀`, then for `T > 0`
`‖∫ₓʸ a e^{iTΦ}‖ ≤ (2Mₐ/c + 2(Mₐ'/c + Mₐ M/c²)) / (Tδ)`. -/
theorem norm_integral_far_le {a a' : ℝ → ℂ} {Φ φ φ' : ℝ → ℝ} {c s₀ δ Ma Ma' M T x y : ℝ}
    (hT : 0 < T) (hc : 0 < c) (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (hδ : 0 < δ)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) (hfar : ∀ s ∈ Icc x y, δ ≤ |s - s₀|)
    (ha : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt a (a' s) s)
    (hΦ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt Φ (φ s) s)
    (hφ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' s) s)
    (ha' : ContinuousOn a' (Icc 0 1)) (hφ' : ContinuousOn φ' (Icc 0 1))
    (hcrit : ∀ s ∈ Icc (0 : ℝ) 1, c * |s - s₀| ≤ |φ s|)
    (hMa : ∀ s ∈ Icc (0 : ℝ) 1, ‖a s‖ ≤ Ma) (hMa' : ∀ s ∈ Icc (0 : ℝ) 1, ‖a' s‖ ≤ Ma')
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, |φ' s| ≤ M) :
    ‖∫ s in x..y, a s * cexp (I * T * Φ s)‖ ≤
      (2 * Ma / c + 2 * (Ma' / c + Ma * M / c ^ 2)) / (T * δ) := by
  have hsub : Icc x y ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hx hy
  have hu : uIcc x y = Icc x y := uIcc_of_le hxy
  have hMa0 : 0 ≤ Ma := (norm_nonneg _).trans (hMa 0 ⟨le_rfl, zero_le_one⟩)
  have hMa'0 : 0 ≤ Ma' := (norm_nonneg _).trans (hMa' 0 ⟨le_rfl, zero_le_one⟩)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  -- on `[x, y]`: `δ ≤ r := |s − s₀| ≤ 1` and `c r ≤ |φ|`
  have hr1 : ∀ s ∈ Icc (0 : ℝ) 1, |s - s₀| ≤ 1 := fun s hs ↦ by
    rw [abs_le]; constructor <;> linarith [hs.1, hs.2, hs₀.1, hs₀.2]
  have hφpos : ∀ s ∈ Icc x y, 0 < |φ s| := fun s hs ↦
    lt_of_lt_of_le (mul_pos hc (hδ.trans_le (hfar s hs))) (hcrit s (hsub hs))
  have hne : ∀ s ∈ Icc x y, (φ s : ℂ) ≠ 0 := fun s hs h ↦ by
    have := hφpos s hs; rw [ofReal_eq_zero.mp h, abs_zero] at this; exact lt_irrefl _ this
  set b : ℝ → ℂ := fun s ↦ a s / φ s with hbdef
  set b' : ℝ → ℂ := fun s ↦ (a' s * φ s - a s * φ' s) / (φ s) ^ 2 with hb'def
  have hb : ∀ s ∈ uIcc x y, HasDerivAt b (b' s) s := fun s hs ↦ by
    rw [hu] at hs; exact (ha s (hsub hs)).div (hφ s (hsub hs)).ofReal_comp (hne s hs)
  have hac : ContinuousOn a (Icc x y) := fun s hs ↦ (ha s (hsub hs)).continuousAt.continuousWithinAt
  have hφc : ContinuousOn φ (Icc x y) := fun s hs ↦ (hφ s (hsub hs)).continuousAt.continuousWithinAt
  have hb'c : ContinuousOn b' (Icc x y) := by
    refine ContinuousOn.div (ContinuousOn.sub ((ha'.mono hsub).mul
      (continuous_ofReal.comp_continuousOn hφc))
      (hac.mul (continuous_ofReal.comp_continuousOn (hφ'.mono hsub)))) ?_
      (fun s hs ↦ pow_ne_zero 2 (hne s hs))
    exact (continuous_ofReal.comp_continuousOn hφc).pow 2
  have heq : ∫ s in x..y, a s * cexp (I * T * Φ s) =
      ∫ s in x..y, b s * ((φ s : ℂ) * cexp (I * T * Φ s)) := by
    refine integral_congr fun s hs ↦ ?_
    rw [hu] at hs
    simp only [hbdef]
    field_simp [hne s hs]
  rw [heq]
  have hcore := norm_integral_mul_deriv_chirp_le hT.ne' hxy hb
    (fun s hs ↦ hΦ s (hsub (hu ▸ hs))) (hu ▸ hb'c) (hu ▸ hφc)
  rw [abs_of_pos hT] at hcore
  refine hcore.trans ?_
  -- pointwise bounds
  have hbn : ∀ s ∈ Icc x y, ‖b s‖ ≤ Ma / c / δ := fun s hs ↦ by
    have hφs := hφpos s hs
    have h1 : ‖b s‖ = ‖a s‖ / |φ s| := by
      simp only [hbdef, norm_div, norm_real, Real.norm_eq_abs]
    rw [h1, div_div, div_le_div_iff₀ hφs (mul_pos hc hδ)]
    have := hcrit s (hsub hs)
    have := hfar s hs
    calc ‖a s‖ * (c * δ) ≤ Ma * (c * |s - s₀|) := by
          gcongr; exact hMa s (hsub hs)
      _ ≤ Ma * |φ s| := by gcongr
  set K2 := Ma' / c + Ma * M / c ^ 2 with hK2
  have hb'n : ∀ s ∈ Icc x y, ‖b' s‖ ≤ K2 * ((s - s₀) ^ 2)⁻¹ := fun s hs ↦ by
    have hφs := hφpos s hs
    have hr := hfar s hs
    have hrpos : 0 < |s - s₀| := hδ.trans_le hr
    have hcr := hcrit s (hsub hs)
    have hr1' := hr1 s (hsub hs)
    have hnum : ‖a' s * φ s - a s * φ' s‖ ≤ Ma' * |φ s| + Ma * M := by
      refine (norm_sub_le _ _).trans ?_
      simp only [norm_mul, norm_real, Real.norm_eq_abs]
      gcongr
      · exact hMa' s (hsub hs)
      · exact hMa s (hsub hs)
      · exact hM s (hsub hs)
    have h1 : ‖b' s‖ = ‖a' s * φ s - a s * φ' s‖ / |φ s| ^ 2 := by
      simp only [hb'def, norm_div, norm_pow, norm_real, Real.norm_eq_abs]
    rw [h1, ← sq_abs (s - s₀)]
    set r := |s - s₀|
    set P := |φ s|
    rw [div_le_iff₀ (by positivity)]
    -- `K2 r⁻² P² ≥ Ma' P + Ma M`, from `c r ≤ P` and `r ≤ 1`
    have hPr : c * r ≤ P := hcr
    have e1 : Ma' * P ≤ Ma' / c * (r ^ 2)⁻¹ * P ^ 2 := by
      have : P ≤ P ^ 2 / (c * r ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have : c * r ^ 2 ≤ c * r := by
          have : r ^ 2 ≤ r := by nlinarith
          exact mul_le_mul_of_nonneg_left this hc.le
        nlinarith
      calc Ma' * P ≤ Ma' * (P ^ 2 / (c * r ^ 2)) := mul_le_mul_of_nonneg_left this hMa'0
        _ = Ma' / c * (r ^ 2)⁻¹ * P ^ 2 := by field_simp
    have e2 : Ma * M ≤ Ma * M / c ^ 2 * (r ^ 2)⁻¹ * P ^ 2 := by
      have : 1 ≤ P ^ 2 / (c ^ 2 * r ^ 2) := by
        rw [le_div_iff₀ (by positivity), one_mul, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hPr 2
      calc Ma * M = Ma * M * 1 := (mul_one _).symm
        _ ≤ Ma * M * (P ^ 2 / (c ^ 2 * r ^ 2)) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = Ma * M / c ^ 2 * (r ^ 2)⁻¹ * P ^ 2 := by field_simp
    calc ‖a' s * φ s - a s * φ' s‖ ≤ Ma' * P + Ma * M := hnum
      _ ≤ _ := by rw [hK2]; linarith
  have hint : ∫ s in x..y, ‖b' s‖ ≤ K2 * (2 / δ) := by
    have hcI : ContinuousOn (fun s ↦ ((s - s₀) ^ 2)⁻¹) (Icc x y) :=
      ((continuous_id.sub continuous_const).pow 2).continuousOn.inv₀ fun s hs ↦ by
        have := hδ.trans_le (hfar s hs)
        exact pow_ne_zero 2 (fun h ↦ by simp only [id] at h; rw [h, abs_zero] at this; exact lt_irrefl _ this)
    calc ∫ s in x..y, ‖b' s‖ ≤ ∫ s in x..y, K2 * ((s - s₀) ^ 2)⁻¹ := by
          refine integral_mono_on hxy ?_ ?_ hb'n
          · exact (hb'c.norm).intervalIntegrable_of_Icc hxy
          · exact (hcI.const_smul K2).intervalIntegrable_of_Icc hxy
      _ = K2 * ∫ s in x..y, ((s - s₀) ^ 2)⁻¹ := intervalIntegral.integral_const_mul _ _
      _ ≤ K2 * (2 / δ) := by
          have hK0 : 0 ≤ K2 := by rw [hK2]; positivity
          exact mul_le_mul_of_nonneg_left (integral_inv_sq_le hxy hδ hfar) hK0
  have hbx := hbn x ⟨le_rfl, hxy⟩
  have hby := hbn y ⟨hxy, le_rfl⟩
  rw [div_le_div_iff₀ hT (mul_pos hT hδ)]
  have : (‖b x‖ + ‖b y‖ + ∫ s in x..y, ‖b' s‖) ≤ (2 * Ma / c + 2 * K2) / δ := by
    have : (2 * Ma / c + 2 * K2) / δ = Ma / c / δ + Ma / c / δ + K2 * (2 / δ) := by ring
    linarith
  calc (‖b x‖ + ‖b y‖ + ∫ s in x..y, ‖b' s‖) * (T * δ)
      ≤ (2 * Ma / c + 2 * K2) / δ * (T * δ) := by gcongr
    _ = (2 * Ma / c + 2 * K2) * T := by have := hδ.ne'; field_simp

/-- **Lemma `prim`, stationary case, explicit constant.** Under the hypotheses of `norm_integral_far_le`, for
every `T > 0` and `0 ≤ x ≤ y ≤ 1`, `‖∫ₓʸ a e^{iTΦ}‖ ≤ (2K₀ + 2Mₐ)/√T` with
`K₀ = 2Mₐ/c + 2(Mₐ'/c + Mₐ M/c²)`. The constant depends on `a` only through `Mₐ, Mₐ'`. -/
theorem norm_integral_stationary_le {a a' : ℝ → ℂ} {Φ φ φ' : ℝ → ℝ} {c s₀ Ma Ma' M T x y : ℝ}
    (hT : 0 < T) (hc : 0 < c) (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1)
    (ha : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt a (a' s) s)
    (hΦ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt Φ (φ s) s)
    (hφ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' s) s)
    (ha' : ContinuousOn a' (Icc 0 1)) (hφ' : ContinuousOn φ' (Icc 0 1))
    (hcrit : ∀ s ∈ Icc (0 : ℝ) 1, c * |s - s₀| ≤ |φ s|)
    (hMa : ∀ s ∈ Icc (0 : ℝ) 1, ‖a s‖ ≤ Ma) (hMa' : ∀ s ∈ Icc (0 : ℝ) 1, ‖a' s‖ ≤ Ma')
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, |φ' s| ≤ M) :
    ‖∫ s in x..y, a s * cexp (I * T * Φ s)‖ ≤
      (2 * (2 * Ma / c + 2 * (Ma' / c + Ma * M / c ^ 2)) + 2 * Ma) / √T := by
  have hac : ContinuousOn a (Icc 0 1) := fun s hs ↦ (ha s hs).continuousAt.continuousWithinAt
  have hΦc : ContinuousOn Φ (Icc 0 1) := fun s hs ↦ (hΦ s hs).continuousAt.continuousWithinAt
  have hMa0 : 0 ≤ Ma := (norm_nonneg _).trans (hMa 0 ⟨le_rfl, zero_le_one⟩)
  have hMa'0 : 0 ≤ Ma' := (norm_nonneg _).trans (hMa' 0 ⟨le_rfl, zero_le_one⟩)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  set K0 := 2 * Ma / c + 2 * (Ma' / c + Ma * M / c ^ 2) with hK0
  have hK00 : 0 ≤ K0 := by rw [hK0]; positivity
  have far : ∀ T : ℝ, 0 < T → ∀ x y δ : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → 0 < δ →
      (∀ s ∈ Icc x y, δ ≤ |s - s₀|) →
        ‖∫ s in x..y, a s * cexp (I * T * Φ s)‖ ≤ K0 / (T * δ) :=
    fun T hT x y δ hx hxy hy hδ hfar ↦
      norm_integral_far_le hT hc hs₀ hδ hx hxy hy hfar ha hΦ hφ ha' hφ' hcrit hMa hMa' hM
  -- the uniform bound: cut `[x, y]` at the window `[s₀ − δ, s₀ + δ]`, `δ = 1/√T`
  have hsT : 0 < √T := Real.sqrt_pos.mpr hT
  set δ := 1 / √T with hδdef
  have hδ : 0 < δ := by positivity
  have hTδ : T * δ = √T := by
    rw [hδdef, mul_one_div, Real.div_sqrt]
  set L := s₀ - δ
  set R := s₀ + δ
  set p1 := min y (max x L) with hp1
  set p2 := min y (max x R) with hp2
  have hxp1 : x ≤ p1 := le_min hxy (le_max_left _ _)
  have hp12 : p1 ≤ p2 := min_le_min_left y (max_le_max le_rfl (by linarith))
  have hp2y : p2 ≤ y := min_le_left _ _
  have hwin : p2 - p1 ≤ 2 * δ := by
    have hmax : max x R ≤ max x L + 2 * δ :=
      max_le (by linarith [le_max_left x L]) (by linarith [le_max_right x L])
    rcases min_choice y (max x L) with h | h
    · rw [hp1, h]; linarith [hp2y]
    · rw [hp1, h]; linarith [min_le_right y (max x R)]
  -- integrability on `[0,1]`
  have hfc : ContinuousOn (fun s ↦ a s * cexp (I * T * Φ s)) (Icc 0 1) :=
    hac.mul (continuous_exp.comp_continuousOn
      (continuousOn_const.mul (continuous_ofReal.comp_continuousOn hΦc)))
  have hII : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 1 →
      IntervalIntegrable (fun s ↦ a s * cexp (I * T * Φ s)) volume u v := fun u v hu huv hv ↦
    (hfc.mono (Icc_subset_Icc hu hv)).intervalIntegrable_of_Icc huv
  rw [← integral_add_adjacent_intervals (hII x p1 hx hxp1 (by linarith))
      (hII p1 y (by linarith) (by linarith) hy),
    ← integral_add_adjacent_intervals (hII p1 p2 (by linarith) hp12 (by linarith))
      (hII p2 y (by linarith) hp2y hy)]
  have b1 : ‖∫ s in x..p1, a s * cexp (I * T * Φ s)‖ ≤ K0 / √T := by
    rcases eq_or_lt_of_le hxp1 with h | h
    · rw [← h, integral_same, norm_zero]; positivity
    have hp1L : p1 ≤ L := by
      rcases min_choice y (max x L) with h' | h'
      · have hyM : y ≤ max x L := h' ▸ min_le_right y (max x L)
        rw [hp1, h'] at h ⊢
        rcases max_choice x L with h'' | h'' <;> rw [h''] at hyM <;> linarith
      · rw [hp1, h'] at h ⊢
        rcases max_choice x L with h'' | h'' <;> rw [h''] at h ⊢ <;> linarith
    rw [← hTδ]
    refine far T hT x p1 δ hx hxp1 (by linarith) hδ fun s hs ↦ ?_
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hs.2])]; linarith [hs.2]
  have b3 : ‖∫ s in p2..y, a s * cexp (I * T * Φ s)‖ ≤ K0 / √T := by
    rcases eq_or_lt_of_le hp2y with h | h
    · rw [h, integral_same, norm_zero]; positivity
    have hp2R : R ≤ p2 := by
      rcases min_choice y (max x R) with h' | h'
      · rw [hp2, h'] at h; exact absurd h (lt_irrefl _)
      · rw [hp2, h']; exact le_max_right _ _
    rw [← hTδ]
    refine far T hT p2 y δ (by linarith) hp2y hy hδ fun s hs ↦ ?_
    rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.1]
  have b2 : ‖∫ s in p1..p2, a s * cexp (I * T * Φ s)‖ ≤ 2 * Ma / √T := by
    have h := norm_integral_le_of_norm_le_const (a := p1) (b := p2) (C := Ma)
      (f := fun s ↦ a s * cexp (I * T * Φ s)) fun s hs ↦ by
        have hs' : s ∈ Icc (0 : ℝ) 1 := by
          have := uIoc_subset_uIcc hs; rw [uIcc_of_le hp12] at this
          exact ⟨by linarith [this.1], by linarith [this.2]⟩
        rw [norm_mul, norm_cexp_I_mul, mul_one]; exact hMa s hs'
    rw [abs_of_nonneg (by linarith)] at h
    refine h.trans ?_
    calc Ma * (p2 - p1) ≤ Ma * (2 * δ) := by gcongr
      _ = 2 * Ma / √T := by rw [hδdef]; ring
  calc ‖(∫ s in x..p1, a s * cexp (I * T * Φ s)) +
        ((∫ s in p1..p2, a s * cexp (I * T * Φ s)) + ∫ s in p2..y, a s * cexp (I * T * Φ s))‖
      ≤ ‖∫ s in x..p1, a s * cexp (I * T * Φ s)‖ +
        (‖∫ s in p1..p2, a s * cexp (I * T * Φ s)‖ + ‖∫ s in p2..y, a s * cexp (I * T * Φ s)‖) :=
        (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ K0 / √T + (2 * Ma / √T + K0 / √T) := by gcongr
    _ = (2 * K0 + 2 * Ma) / √T := by ring

/-- **Lemma `prim`, stationary case (lz.tex).** Let `a ∈ C¹[0,1]` (complex) and `Φ ∈ C²[0,1]` (real) with
`|Φ'(s)| ≥ c |s − s₀|` on `[0,1]` for some `c > 0` and `s₀ ∈ [0,1]` (a simple stationary point at `s₀`).
There is one constant `C` such that for every `T > 0` and `0 ≤ x ≤ y ≤ 1`:
* if `[x, y]` keeps distance `δ > 0` from `s₀`, then `‖∫ₓʸ a e^{iTΦ}‖ ≤ C/(Tδ)`;
* always, `‖∫ₓʸ a e^{iTΦ}‖ ≤ C/√T`.
With `x = 0, y = u < s₀` (resp. `x = u > s₀, y = 1`) the first item is `|e(u)| ≤ C/(T|u − s₀|)`
(resp. `|e(1) − e(u)| ≤ C/(T|u − s₀|)`), and with `x = 0` the second is `|e(u)| ≤ C T^{-1/2}`. -/
theorem exists_bound_stationary {a a' : ℝ → ℂ} {Φ φ φ' : ℝ → ℝ} {c s₀ : ℝ}
    (hc : 0 < c) (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (ha : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt a (a' s) s)
    (hΦ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt Φ (φ s) s)
    (hφ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' s) s)
    (ha' : ContinuousOn a' (Icc 0 1)) (hφ' : ContinuousOn φ' (Icc 0 1))
    (hcrit : ∀ s ∈ Icc (0 : ℝ) 1, c * |s - s₀| ≤ |φ s|) :
    ∃ C, (∀ T : ℝ, 0 < T → ∀ x y δ : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → 0 < δ →
        (∀ s ∈ Icc x y, δ ≤ |s - s₀|) →
          ‖∫ s in x..y, a s * cexp (I * T * Φ s)‖ ≤ C / (T * δ)) ∧
      (∀ T : ℝ, 0 < T → ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
          ‖∫ s in x..y, a s * cexp (I * T * Φ s)‖ ≤ C / √T) := by
  have hac : ContinuousOn a (Icc 0 1) := fun s hs ↦ (ha s hs).continuousAt.continuousWithinAt
  have hΦc : ContinuousOn Φ (Icc 0 1) := fun s hs ↦ (hΦ s hs).continuousAt.continuousWithinAt
  obtain ⟨Ma, hMa⟩ := isCompact_Icc.exists_bound_of_continuousOn hac
  obtain ⟨Ma', hMa'⟩ := isCompact_Icc.exists_bound_of_continuousOn ha'
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ'
  simp only [Real.norm_eq_abs] at hM
  have hMa0 : 0 ≤ Ma := (norm_nonneg _).trans (hMa 0 ⟨le_rfl, zero_le_one⟩)
  have hMa'0 : 0 ≤ Ma' := (norm_nonneg _).trans (hMa' 0 ⟨le_rfl, zero_le_one⟩)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  set K0 := 2 * Ma / c + 2 * (Ma' / c + Ma * M / c ^ 2) with hK0
  have hK00 : 0 ≤ K0 := by rw [hK0]; positivity
  have far : ∀ T : ℝ, 0 < T → ∀ x y δ : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → 0 < δ →
      (∀ s ∈ Icc x y, δ ≤ |s - s₀|) →
        ‖∫ s in x..y, a s * cexp (I * T * Φ s)‖ ≤ K0 / (T * δ) :=
    fun T hT x y δ hx hxy hy hδ hfar ↦
      norm_integral_far_le hT hc hs₀ hδ hx hxy hy hfar ha hΦ hφ ha' hφ' hcrit hMa hMa' hM
  refine ⟨2 * K0 + 2 * Ma, fun T hT x y δ hx hxy hy hδ hfar ↦ ?_, fun T hT x y hx hxy hy ↦ ?_⟩
  · refine (far T hT x y δ hx hxy hy hδ hfar).trans ?_
    gcongr; linarith
  exact norm_integral_stationary_le hT hc hs₀ hx hxy hy ha hΦ hφ ha' hφ' hcrit hMa hMa' hM

/-- **Lemma `prim`, non-stationary case, explicit constant.** Let `a ∈ C¹[0,1]`, `Φ ∈ C²[0,1]` with
`|Φ'| ≥ Γ > 0` on `[0,1]` and `‖a‖ ≤ Mₐ`, `‖a'‖ ≤ Mₐ'`, `|Φ''| ≤ M` there. For `T > 0` and
`0 ≤ x ≤ y ≤ 1`, `‖∫ₓʸ a e^{iTΦ}‖ ≤ (2Mₐ/Γ + Mₐ'/Γ + Mₐ M/Γ²)/T`. -/
theorem norm_integral_nonstationary_le {a a' : ℝ → ℂ} {Φ φ φ' : ℝ → ℝ} {Γ Ma Ma' M T x y : ℝ}
    (hT : 0 < T) (hΓ : 0 < Γ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1)
    (ha : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt a (a' s) s)
    (hΦ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt Φ (φ s) s)
    (hφ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' s) s)
    (ha' : ContinuousOn a' (Icc 0 1)) (hφ' : ContinuousOn φ' (Icc 0 1))
    (hgap : ∀ s ∈ Icc (0 : ℝ) 1, Γ ≤ |φ s|)
    (hMa : ∀ s ∈ Icc (0 : ℝ) 1, ‖a s‖ ≤ Ma) (hMa' : ∀ s ∈ Icc (0 : ℝ) 1, ‖a' s‖ ≤ Ma')
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, |φ' s| ≤ M) :
    ‖∫ s in x..y, a s * cexp (I * T * Φ s)‖ ≤ (2 * Ma / Γ + (Ma' / Γ + Ma * M / Γ ^ 2)) / T := by
  have hsub : Icc x y ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hx hy
  have hu : uIcc x y = Icc x y := uIcc_of_le hxy
  have hMa0 : 0 ≤ Ma := (norm_nonneg _).trans (hMa 0 ⟨le_rfl, zero_le_one⟩)
  have hMa'0 : 0 ≤ Ma' := (norm_nonneg _).trans (hMa' 0 ⟨le_rfl, zero_le_one⟩)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hφpos : ∀ s ∈ Icc x y, 0 < |φ s| := fun s hs ↦ hΓ.trans_le (hgap s (hsub hs))
  have hne : ∀ s ∈ Icc x y, (φ s : ℂ) ≠ 0 := fun s hs h ↦ by
    have := hφpos s hs; rw [ofReal_eq_zero.mp h, abs_zero] at this; exact lt_irrefl _ this
  set b : ℝ → ℂ := fun s ↦ a s / φ s with hbdef
  set b' : ℝ → ℂ := fun s ↦ (a' s * φ s - a s * φ' s) / (φ s) ^ 2 with hb'def
  have hb : ∀ s ∈ uIcc x y, HasDerivAt b (b' s) s := fun s hs ↦ by
    rw [hu] at hs; exact (ha s (hsub hs)).div (hφ s (hsub hs)).ofReal_comp (hne s hs)
  have hac : ContinuousOn a (Icc x y) := fun s hs ↦ (ha s (hsub hs)).continuousAt.continuousWithinAt
  have hφc : ContinuousOn φ (Icc x y) := fun s hs ↦ (hφ s (hsub hs)).continuousAt.continuousWithinAt
  have hb'c : ContinuousOn b' (Icc x y) := by
    refine ContinuousOn.div (ContinuousOn.sub ((ha'.mono hsub).mul
      (continuous_ofReal.comp_continuousOn hφc))
      (hac.mul (continuous_ofReal.comp_continuousOn (hφ'.mono hsub)))) ?_
      (fun s hs ↦ pow_ne_zero 2 (hne s hs))
    exact (continuous_ofReal.comp_continuousOn hφc).pow 2
  have heq : ∫ s in x..y, a s * cexp (I * T * Φ s) =
      ∫ s in x..y, b s * ((φ s : ℂ) * cexp (I * T * Φ s)) := by
    refine integral_congr fun s hs ↦ ?_
    rw [hu] at hs
    simp only [hbdef]
    field_simp [hne s hs]
  rw [heq]
  have hcore := norm_integral_mul_deriv_chirp_le hT.ne' hxy hb
    (fun s hs ↦ hΦ s (hsub (hu ▸ hs))) (hu ▸ hb'c) (hu ▸ hφc)
  rw [abs_of_pos hT] at hcore
  refine hcore.trans ?_
  have hbn : ∀ s ∈ Icc x y, ‖b s‖ ≤ Ma / Γ := fun s hs ↦ by
    have h1 : ‖b s‖ = ‖a s‖ / |φ s| := by
      simp only [hbdef, norm_div, norm_real, Real.norm_eq_abs]
    rw [h1, div_le_div_iff₀ (hφpos s hs) hΓ]
    exact mul_le_mul (hMa s (hsub hs)) (hgap s (hsub hs)) hΓ.le hMa0
  set K2 := Ma' / Γ + Ma * M / Γ ^ 2 with hK2
  have hb'n : ∀ s ∈ Icc x y, ‖b' s‖ ≤ K2 := fun s hs ↦ by
    have hP := hgap s (hsub hs)
    have hnum : ‖a' s * φ s - a s * φ' s‖ ≤ Ma' * |φ s| + Ma * M := by
      refine (norm_sub_le _ _).trans ?_
      simp only [norm_mul, norm_real, Real.norm_eq_abs]
      gcongr
      · exact hMa' s (hsub hs)
      · exact hMa s (hsub hs)
      · exact hM s (hsub hs)
    have h1 : ‖b' s‖ = ‖a' s * φ s - a s * φ' s‖ / |φ s| ^ 2 := by
      simp only [hb'def, norm_div, norm_pow, norm_real, Real.norm_eq_abs]
    rw [h1]
    set P := |φ s|
    have hPpos : 0 < P := hΓ.trans_le hP
    rw [div_le_iff₀ (by positivity)]
    have e1 : Ma' * P ≤ Ma' / Γ * P ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hΓ]
      have : P * Γ ≤ P ^ 2 := by nlinarith
      nlinarith
    have e2 : Ma * M ≤ Ma * M / Γ ^ 2 * P ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have : Γ ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ hΓ.le hP 2
      exact mul_le_mul_of_nonneg_left this (by positivity)
    calc ‖a' s * φ s - a s * φ' s‖ ≤ Ma' * P + Ma * M := hnum
      _ ≤ _ := by rw [hK2]; linarith
  have hint : ∫ s in x..y, ‖b' s‖ ≤ K2 := by
    have h := norm_integral_le_of_norm_le_const (a := x) (b := y) (C := K2) (f := fun s ↦ ‖b' s‖)
      (fun s hs ↦ by
        rw [norm_norm]; exact hb'n s (by rw [← hu]; exact uIoc_subset_uIcc hs))
    have h' := (Real.le_norm_self _).trans h
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at h'
    have hK0 : 0 ≤ K2 := by rw [hK2]; positivity
    calc ∫ s in x..y, ‖b' s‖ ≤ K2 * (y - x) := h'
      _ ≤ K2 * 1 := by gcongr; linarith
      _ = K2 := mul_one _
  have hbx := hbn x ⟨le_rfl, hxy⟩
  have hby := hbn y ⟨hxy, le_rfl⟩
  gcongr ?_ / _
  have : 2 * Ma / Γ = Ma / Γ + Ma / Γ := by ring
  linarith

end RoundedClocksExt.LZ
