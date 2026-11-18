/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import Killing.LightCone

/-!
# The localized adiabatic theorem

BJM's localized adiabatic theorem: the evolved state follows the ground state of the *Dirichlet restriction* of the
Hamiltonian to the well, short of the adiabatic limit (long enough to be adiabatic inside the well, short compared to
tunnelling). Here with the transition-distance bounds.

* `vec_trial`: for any differentiable trial state `ψ`,
  `‖U(b) v − ψ(b)‖ ≤ ‖v − ψ(a)‖ + ∫ₐᵇ ‖i K ψ + ψ̇‖`.
* `localized_adiabatic`: `φ(s)` an eigenvector of the compressed generator, `P A P φ = ν φ` (`φ ∈ ran P`), and `χ` the
  first-order correction, `i (P A P − ν) χ + φ̇ = 0` (`χ ∈ ran P`; for the ground state of the well,
  `χ = i (P A P − ν)^{-1} φ̇` on `φ^⊥ ∩ ran P`, so `‖χ‖ ≤ ‖φ̇‖ / g` with `g` the gap of the Dirichlet restriction).
  With generator `T A` and the dynamical phase `e(s) = exp(−iT ∫ₐˢ ν)`:

  `‖U(b) φ(a) − e(b) φ(b)‖ ≤ T ∫ ‖(1 − P) A φ‖ + ∫ ‖(1 − P) A χ‖ + (‖χ(a)‖ + ‖χ(b)‖ + ∫ ‖χ̇‖) / T`.

  The first two terms are exits from the region (one transition out of the last layer; exponentially small in the
  transition distance by `exit_layers_le`); the last is the adiabatic error *inside* the well. No gap of the second
  well and no global gap enters.
-/

@[expose] public section

open Matrix Complex

noncomputable section

namespace Killing

open scoped Matrix.Norms.L2Operator
open Set MeasureTheory UnitaryProducts.Paper

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem vecMulVec_mulVec_unit (x v : Fin d → ℂ) (hv : star v ⬝ᵥ v = 1) :
    vecMulVec x (star v) *ᵥ v = x := by
  ext i
  have : (vecMulVec x (star v) *ᵥ v) i = x i * (star v ⬝ᵥ v) := by
    simp only [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_assoc]
  rw [this, hv, mul_one]

theorem hasDerivAt_vecMulVec {ψ : ℝ → Fin d → ℂ} {ψ' : Fin d → ℂ} {t : ℝ} (h : HasDerivAt ψ ψ' t)
    (w : Fin d → ℂ) : HasDerivAt (fun s ↦ vecMulVec (ψ s) w) (vecMulVec ψ' w) t :=
  hasDerivAt_of_entry fun i j ↦ by
    simp only [vecMulVec_apply]
    exact (hasDerivAt_pi.mp h i).mul_const (w j)

theorem continuousOn_vecMulVec {ψ : ℝ → Fin d → ℂ} {s : Set ℝ} (h : ContinuousOn ψ s) (w : Fin d → ℂ) :
    ContinuousOn (fun t ↦ vecMulVec (ψ t) w) s := by
  let E := (Matrix.ofLinearEquiv ℝ : (Fin d → Fin d → ℂ) ≃ₗ[ℝ] 𝕄).toContinuousLinearEquiv
  have h1 : ContinuousOn (fun t ↦ E.symm (vecMulVec (ψ t) w)) s :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ by
      show ContinuousOn (fun t ↦ ψ t i * w j) s
      exact ((continuous_apply i).comp_continuousOn h).mul continuousOn_const
  simpa using E.continuous.comp_continuousOn h1

/-- **Trial-state comparison.** `‖U(b) v − ψ(b)‖ ≤ ‖v − ψ(a)‖ + ∫ₐᵇ ‖i K ψ + ψ̇‖` for any `C¹` trial state. -/
theorem vec_trial {a b : ℝ} (hab : a ≤ b) {K U : ℝ → 𝕄} (hKr : IsRegulated K a b) (hU : IsEvolution K U a b)
    {ψ ψd : ℝ → Fin d → ℂ} (hψc : ContinuousOn ψ (Icc a b)) (hψdc : ContinuousOn ψd (Icc a b))
    (hψd : ∀ t ∈ Ioo a b, HasDerivAt ψ (ψd t) t) {v : Fin d → ℂ} (hv : star v ⬝ᵥ v = 1) :
    en (U b *ᵥ v - ψ b) ≤ en (v - ψ a) + ∫ t in a..b, en (I • (K t *ᵥ ψ t) + ψd t) := by
  set Y : ℝ → 𝕄 := fun t ↦ vecMulVec (ψ t) (star v)
  set Yd : ℝ → 𝕄 := fun t ↦ vecMulVec (ψd t) (star v)
  have hYv : ∀ t, Y t *ᵥ v = ψ t := fun t ↦ vecMulVec_mulVec_unit _ _ hv
  have hYdv : ∀ t, Yd t *ᵥ v = ψd t := fun t ↦ vecMulVec_mulVec_unit _ _ hv
  have hYc : ContinuousOn Y (Icc a b) := continuousOn_vecMulVec hψc _
  have hYdc : ContinuousOn Yd (Icc a b) := continuousOn_vecMulVec hψdc _
  have hYdi : IntervalIntegrable Yd volume a b := hYdc.intervalIntegrable_of_Icc (μ := volume) hab
  have hid := propagator_trial hab hKr hU hYc Set.countable_empty
    (fun t ht _ ↦ hasDerivAt_vecMulVec (hψd t ht) _) hYdi v
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hUu : star (U b) * U b = 1 := hU.2.2.1 b hb
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hYv, hYv] at hid
  -- the integral bound
  have hUc : ContinuousOn (fun t ↦ star (U t)) (uIcc a b) := by rw [uIcc_of_le hab]; exact hU.1.star
  have hYc' : ContinuousOn Y (uIcc a b) := by rw [uIcc_of_le hab]; exact hYc
  have hMi : IntervalIntegrable (fun t ↦ star (U t) * (I • (K t * Y t) + Yd t)) volume a b :=
    ((((hKr.intervalIntegrable_on hab).mul_continuousOn hYc').smul I).add hYdi).continuousOn_mul hUc
  have h2 := en_integral_le hab hMi v
  have h3 : ∫ t in a..b, en ((star (U t) * (I • (K t * Y t) + Yd t)) *ᵥ v) =
      ∫ t in a..b, en (I • (K t *ᵥ ψ t) + ψd t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hab] at ht
    have hUu' : star (star (U t)) * star (U t) = 1 := by
      rw [star_star]; exact mul_eq_one_comm.mp (hU.2.2.1 t ht)
    rw [← Matrix.mulVec_mulVec, en_unitary hUu', Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      hYv, hYdv]
  have e : U b *ᵥ v - ψ b = (U b *ᵥ ψ a - ψ b) + U b *ᵥ (v - ψ a) := by
    rw [Matrix.mulVec_sub]; abel
  rw [e]
  refine (en_add_le _ _).trans ?_
  rw [en_unitary hUu, add_comm (en (v - ψ a))]
  exact add_le_add_left (hid ▸ h3 ▸ h2) _

/-- **Localized adiabatic theorem (first order).** -/
theorem localized_adiabatic {a b : ℝ} (hab : a ≤ b) {A U : ℝ → 𝕄} {T : ℝ} (hT : 0 < T)
    (hAc : ContinuousOn A (Icc a b)) (hU : IsEvolution (fun t ↦ (T : ℂ) • A t) U a b)
    {P : 𝕄} {φ φd χ χd : ℝ → Fin d → ℂ} {ν : ℝ → ℝ} (hνc : Continuous ν)
    (hφc : ContinuousOn φ (Icc a b)) (hφdc : ContinuousOn φd (Icc a b))
    (hχc : ContinuousOn χ (Icc a b)) (hχdc : ContinuousOn χd (Icc a b))
    (hφd : ∀ t ∈ Ioo a b, HasDerivAt φ (φd t) t) (hχd : ∀ t ∈ Ioo a b, HasDerivAt χ (χd t) t)
    (hφ1 : star (φ a) ⬝ᵥ φ a = 1)
    (hPφ : ∀ t, P *ᵥ φ t = φ t) (hPχ : ∀ t, P *ᵥ χ t = χ t)
    (hν : ∀ t, (P * A t * P) *ᵥ φ t = (ν t : ℂ) • φ t)
    (hχeq : ∀ t, I • ((P * A t * P) *ᵥ χ t - (ν t : ℂ) • χ t) + φd t = 0) :
    en (U b *ᵥ φ a - exp (-(I * T) * ∫ s in a..b, (ν s : ℂ)) • φ b) ≤
      T * (∫ t in a..b, en (((1 - P) * A t) *ᵥ φ t)) + (∫ t in a..b, en (((1 - P) * A t) *ᵥ χ t)) +
        (en (χ a) + en (χ b) + ∫ t in a..b, en (χd t)) / T := by
  have hen : Continuous (en : (Fin d → ℂ) → ℝ) := continuous_norm.comp (PiLp.continuous_toLp 2 fun _ ↦ ℂ)
  have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  set c : ℂ := -(I * T)
  set F : ℝ → ℂ := fun t ↦ ∫ s in a..t, (ν s : ℂ)
  have hνc' : Continuous fun s ↦ (ν s : ℂ) := continuous_ofReal.comp hνc
  have hF : ∀ t, HasDerivAt F (ν t : ℂ) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hνc'.intervalIntegrable _ _)
      (hνc'.stronglyMeasurableAtFilter _ _) hνc'.continuousAt
  set e : ℝ → ℂ := fun t ↦ exp (c * F t)
  have he : ∀ t, HasDerivAt e (e t * (c * ν t)) t := fun t ↦ ((hF t).const_mul c).cexp
  have hec : Continuous e := continuous_iff_continuousAt.2 fun t ↦ (he t).continuousAt
  have hFr : ∀ t, F t = ((∫ s in a..t, ν s : ℝ) : ℂ) := fun t ↦ intervalIntegral.integral_ofReal
  have he1 : ∀ t, ‖e t‖ = 1 := fun t ↦ by
    show ‖exp (-(I * T) * F t)‖ = 1
    rw [hFr, show -(I * T) * ((∫ s in a..t, ν s : ℝ) : ℂ) = ((-(T * ∫ s in a..t, ν s) : ℝ) : ℂ) * I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hen_e : ∀ t (x : Fin d → ℂ), en (e t • x) = en x := fun t x ↦ by
    have := norm_smul (e t) (WithLp.toLp 2 x : EuclideanSpace ℂ (Fin d))
    rw [he1, one_mul] at this; exact this
  have hen_inv : ∀ x : Fin d → ℂ, en ((T : ℂ)⁻¹ • x) = en x / T := fun x ↦ by
    have := norm_smul ((T : ℂ)⁻¹) (WithLp.toLp 2 x : EuclideanSpace ℂ (Fin d))
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hT.le] at this
    show _ = _; rw [div_eq_inv_mul]; exact this
  set ψ : ℝ → Fin d → ℂ := fun t ↦ e t • (φ t + (T : ℂ)⁻¹ • χ t)
  set ψd : ℝ → Fin d → ℂ := fun t ↦ e t • (φd t + (T : ℂ)⁻¹ • χd t) + (e t * (c * ν t)) • (φ t + (T : ℂ)⁻¹ • χ t)
  have hψd : ∀ t ∈ Ioo a b, HasDerivAt ψ (ψd t) t := fun t ht ↦
    (he t).smul ((hφd t ht).add ((hχd t ht).fun_const_smul _))
  have hψc : ContinuousOn ψ (Icc a b) :=
    hec.continuousOn.smul (hφc.add (hχc.const_smul _))
  have hψdc : ContinuousOn ψd (Icc a b) :=
    (hec.continuousOn.smul (hφdc.add (hχdc.const_smul _))).add
      ((hec.continuousOn.mul (continuousOn_const.mul hνc'.continuousOn)).smul (hφc.add (hχc.const_smul _)))
  have hKc : ContinuousOn (fun t ↦ (T : ℂ) • A t) (Icc a b) := hAc.const_smul _
  have htr := vec_trial hab (UnitaryProducts.Prose.regulated_of_continuousOn hKc) hU hψc hψdc hψd hφ1
  have hFa : F a = 0 := intervalIntegral.integral_same
  have hea : e a = 1 := by show exp (c * F a) = 1; rw [hFa, mul_zero, exp_zero]
  have hψa : en (φ a - ψ a) = en (χ a) / T := by
    rw [show φ a - ψ a = -((T : ℂ)⁻¹ • χ a) by simp only [ψ, hea, one_smul]; abel, en_neg, hen_inv]
  have hψb : en (ψ b - e b • φ b) = en (χ b) / T := by
    rw [show ψ b - e b • φ b = e b • ((T : ℂ)⁻¹ • χ b) by simp only [ψ, smul_add]; abel, hen_e, hen_inv]
  -- pointwise
  have hpt : ∀ t ∈ Icc a b, en (I • (((T : ℂ) • A t) *ᵥ ψ t) + ψd t) ≤
      T * en (((1 - P) * A t) *ᵥ φ t) + en (((1 - P) * A t) *ᵥ χ t) + en (χd t) / T := by
    intro t _
    have e1 : (P * A t * P) *ᵥ φ t = (P * A t) *ᵥ φ t := by rw [← Matrix.mulVec_mulVec, hPφ]
    have e2 : (P * A t * P) *ᵥ χ t = (P * A t) *ᵥ χ t := by rw [← Matrix.mulVec_mulVec, hPχ]
    have h1 : (P * A t) *ᵥ φ t = (ν t : ℂ) • φ t := by rw [← e1]; exact hν t
    have h2 : I • ((P * A t) *ᵥ χ t) - I • ((ν t : ℂ) • χ t) + φd t = 0 := by
      have := hχeq t
      rw [e2, smul_sub] at this
      exact this
    have hTT : (T : ℂ) * (T : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hT0
    have key : I • (((T : ℂ) • A t) *ᵥ ψ t) + ψd t = e t • ((I * T) • (((1 - P) * A t) *ᵥ φ t) +
        I • (((1 - P) * A t) *ᵥ χ t) + (T : ℂ)⁻¹ • χd t) := by
      simp only [ψ, ψd, c, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.mulVec_smul, Matrix.mulVec_add]
      linear_combination (norm := module) (e t * I * T) • h1 + (e t) • h2 +
        hTT • ((I * e t) • (A t *ᵥ χ t) - (I * e t * ν t) • χ t)
    rw [key, hen_e]
    refine (en_add_le _ _).trans ?_
    refine add_le_add ((en_add_le _ _).trans (add_le_add ?_ (le_of_eq (en_smul_I _)))) (le_of_eq (hen_inv _))
    have := norm_smul ((I * T : ℂ)) (WithLp.toLp 2 (((1 - P) * A t) *ᵥ φ t) : EuclideanSpace ℂ (Fin d))
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hT.le] at this
    exact le_of_eq this
  -- integrate
  have hmv : ∀ {M : ℝ → 𝕄} {x : ℝ → Fin d → ℂ}, ContinuousOn M (Icc a b) → ContinuousOn x (Icc a b) →
      ContinuousOn (fun t ↦ M t *ᵥ x t) (Icc a b) := fun hM hx ↦
    (continuous_fst.matrix_mulVec continuous_snd).comp_continuousOn (hM.prodMk hx)
  have hc1 : ContinuousOn (fun t ↦ en (((1 - P) * A t) *ᵥ φ t)) (Icc a b) :=
    hen.comp_continuousOn (hmv (continuousOn_const.mul hAc) hφc)
  have hc2 : ContinuousOn (fun t ↦ en (((1 - P) * A t) *ᵥ χ t)) (Icc a b) :=
    hen.comp_continuousOn (hmv (continuousOn_const.mul hAc) hχc)
  have hc3 : ContinuousOn (fun t ↦ en (χd t)) (Icc a b) := hen.comp_continuousOn hχdc
  have hcl : ContinuousOn (fun t ↦ en (I • (((T : ℂ) • A t) *ᵥ ψ t) + ψd t)) (Icc a b) :=
    hen.comp_continuousOn (((hmv hKc hψc).const_smul I).add hψdc)
  have i1 := hc1.intervalIntegrable_of_Icc (μ := volume) hab
  have i2 := hc2.intervalIntegrable_of_Icc (μ := volume) hab
  have i3 := hc3.intervalIntegrable_of_Icc (μ := volume) hab
  have hmono := intervalIntegral.integral_mono_on hab (hcl.intervalIntegrable_of_Icc (μ := volume) hab)
    (((i1.const_mul T).add i2).add (i3.div_const T)) hpt
  rw [intervalIntegral.integral_add ((i1.const_mul T).add i2) (i3.div_const T),
    intervalIntegral.integral_add (i1.const_mul T) i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_div] at hmono
  have htri : en (U b *ᵥ φ a - e b • φ b) ≤ en (U b *ᵥ φ a - ψ b) + en (ψ b - e b • φ b) := by
    rw [show U b *ᵥ φ a - e b • φ b = (U b *ᵥ φ a - ψ b) + (ψ b - e b • φ b) by abel]
    exact en_add_le _ _
  show en (U b *ᵥ φ a - e b • φ b) ≤ _
  rw [hψa] at htr
  rw [hψb] at htri
  have : (en (χ a) + en (χ b) + ∫ t in a..b, en (χd t)) / T =
      en (χ a) / T + en (χ b) / T + (∫ t in a..b, en (χd t)) / T := by ring
  rw [this]
  linarith

end Killing
