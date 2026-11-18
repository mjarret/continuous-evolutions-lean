/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersPhiTwoDiag
public import RoundedClocksExt.AllOrdersNormalFormFixed
public import RoundedClocksExt.AllOrdersNormalFormGauge
public import RoundedClocksExt.AllOrdersNormalFormBranches
public import RoundedClocksExt.AllOrdersDriftSigns

/-!
# Item (15b): `ω^{(2)}` in a smooth eigenframe (normalform.tex prop:phi2diag, second half)

For a smooth unitary frame `A` with `H A = A diag λ`, `h₁ = A⋆H'A`, `h₂ = A⋆H''A`, `x_pq = λ_p − λ_q`:

* `nfRes_two_diag`: the order-2 normal-form diagonal `(R₂)_pp = (L₂)_pp + Σ_q (L₁)_pq (X₁)_qp`.
* `nfRes_two_diag_sub`: under non-aliasing, pointwise,
  `γ₂ − γ⁰₂ = −(h₂)_pp/24 − Σ_{q≠p} (h₁)_pq (h₁)_qp (1/(12x) + 𝒩(x)/x)` for the clock corrections `Φ = PhiOn`.
* `hasDerivWithinAt_frame_diag`: `((A⋆H'A)_pp)' = (h₂)_pp + Σ_{q≠p} 2 (h₁)_pq (h₁)_qp / x` (second-order perturbation
  theory in the frame).
* `nfDrift_two_eq`: at flat ends (`H'(0) = H'(1) = 0`), `ω_p^{(2)} = −∫₀¹ Σ_{q≠p} (h₁)_pq (h₁)_qp 𝒩(x)/x`, the drift
  numbers of `thm:drift` at `φ = id`.
* `nf_clock_fixed_flat_simple_drift`: Item (15c) under simple spectrum together with this value of `ω^{(2)}` in the
  same frame.
* `nfDrift_two_eq_drift`: `ω_p^{(2)} = drift H S id 0 p`, the Lean drift number of `thm:drift` (AllOrdersTunedDurations)
  at `φ = id`, `χ = 0`, for any `SimpleSpectrum S` whose projectors are those of the frame.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem nfRes_one (lam : Fin d → ℝ → ℝ) (L : ℕ → ℝ → 𝕄) (s : ℝ) : nfRes lam L 1 s = L 1 s := by
  have h0 : nfX lam L 0 = fun _ ↦ 0 := funext (nfX_zero lam L)
  rw [nfRes_succ, h0]
  simp

/-- The entry of a derivative of a family whose entry vanishes identically. -/
theorem derivWithin_entry_eq_zero {F : ℝ → 𝕄} {p q : Fin d} (hF : ∀ t, F t p q = 0) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : derivWithin F (Icc 0 1) s p q = 0 := by
  by_cases h : DifferentiableWithinAt ℝ F (Icc 0 1) s
  · have hE := ((entryCLM p q).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt s h.hasDerivWithinAt
    have hc : (((entryCLM p q).restrictScalars ℝ) ∘ F) = fun _ ↦ (0 : ℂ) := by
      funext t; simp [entryCLM, hF]
    rw [hc] at hE
    have := (uniqueDiffOn_Icc zero_lt_one s hs).eq_deriv _ hE (hasDerivWithinAt_const s _ (0 : ℂ))
    simpa [entryCLM] using this
  · rw [derivWithin_zero_of_not_differentiableWithinAt h]; rfl

/-- **The order-2 normal-form diagonal.** `(R₂)_pp = (L₂)_pp + Σ_q (L₁)_pq (X₁)_qp`, `X₁ = homSolve λ L₁`. -/
theorem nfRes_two_diag (lam : Fin d → ℝ → ℝ) (L : ℕ → ℝ → 𝕄) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (p : Fin d) :
    nfRes lam L 2 s p p = L 2 s p p + ∑ q, L 1 s p q * homSolve (fun p ↦ lam p s) (L 1 s) q p := by
  have hX : ∀ t, nfX lam L 1 t = homSolve (fun p ↦ lam p t) (L 1 t) := fun t ↦ by rw [nfX, nfRes_one]
  have hd : derivWithin (nfX lam L 1) (Icc 0 1) s p p = 0 :=
    derivWithin_entry_eq_zero (fun t ↦ by rw [hX]; exact homSolve_diag _ _ _) hs
  rw [nfRes_succ, show Finset.Ico 1 (1 + 1) = {1} by rfl, Finset.sum_singleton]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hd, mul_zero, sub_zero, nfΓ,
    hX, Matrix.mul_apply]
  norm_num
  simp [Matrix.diagonal_apply, homSolve_diag]

/-- `x/2·cot`-free form of the identity behind `ω^{(2)}`: for `r = ct/2 − 1/x`, `𝒩 = (1 − (x/2) ct)/x²`. -/
theorem drift_two_alg {x : ℝ} (hx : x ≠ 0) (ct : ℝ) (a b : ℂ) :
    I * (a * b * (I * (((1 / 12 : ℂ) + ((ct / 2 - 1 / x : ℝ) : ℂ) ^ 2) / x + ((ct / 2 - 1 / x : ℝ) : ℂ) / (x : ℂ) ^ 2))) +
      ((I * ((ct / 2 - 1 / x : ℝ) : ℂ) * a - I * (-a / x)) *
          (-(I * (-((ct / 2 - 1 / x : ℝ) : ℂ)) * b - I * (b / x)) / (-(x : ℂ))) -
        (-(I * (-a / x))) * (-(-(I * (b / x))) / (-(x : ℂ)))) =
      -(a * b * ((1 / (12 * x) + (1 - x / 2 * ct) / x ^ 2 / x : ℝ) : ℂ)) := by
  have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx
  push_cast
  field_simp
  ring_nf
  simp only [I_sq, I_pow_four]
  ring_nf

/-- **`γ₂ − γ⁰₂` pointwise (normalform.tex prop:phi2diag), non-aliasing only.** For the clock corrections
`Φ = PhiOn [0,1] H` in a frame `H A = A diag λ`: `R₂(Φ)_pp − R₂(0)_pp = −(h₂)_pp/24 − Σ_{q≠p} (h₁)_pq (h₁)_qp (1/(12x) + 𝒩(x)/x)`. -/
theorem nfRes_two_diag_sub {H A : ℝ → 𝕄} {lam : Fin d → ℝ → ℝ}
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ H (Icc 0 1) s)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ A (Icc 0 1) s)
    (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hsep : ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (hS : ∀ p q, cellSinc (lam p s - lam q s) ≠ 0) (p : Fin d) :
    nfRes lam (frameL A (PhiOn (Icc 0 1) H)) 2 s p p - nfRes lam (frameL A (fun _ _ ↦ 0)) 2 s p p =
      -(1 / 24 : ℂ) * (star (A s) * iteratedDerivWithin 2 H (Icc 0 1) s * A s) p p -
        ∑ q, (if q = p then 0 else
          (star (A s) * derivWithin H (Icc 0 1) s * A s) p q * (star (A s) * derivWithin H (Icc 0 1) s * A s) q p *
            ((1 / (12 * (lam p s - lam q s)) + driftKernelN (lam p s - lam q s) / (lam p s - lam q s) : ℝ) : ℂ)) := by
  set Φ := PhiOn (Icc 0 1) H
  set Z : ℕ → ℝ → 𝕄 := fun _ _ ↦ 0
  set h1 := star (A s) * derivWithin H (Icc 0 1) s * A s
  set a := star (A s) * derivWithin A (Icc 0 1) s
  have hHU : H s = A s * diagonal (fun i ↦ ((lam i s : ℝ) : ℂ)) * star (A s) := by
    rw [← hHA s hs, Matrix.mul_assoc, hAu' s hs, Matrix.mul_one]
  have hR := Killing.Resolution.ofUnitary_H (hAu s hs) (hAu' s hs) (fun i ↦ lam i s) hHU
  have hdiag2 := PhiOn_two_eigen_diag (hAu s hs) (hAu' s hs) (Icc 0 1) H s hHU hS p
  have hF2 : frameL A Φ 2 s = star (A s) * Φ 2 s * A s := by simp [frameL]
  have hZ2 : frameL A Z 2 s = 0 := by simp [frameL, Z]
  have hΦ1 : ∀ i j, frameL A Φ 1 s i j =
      I * (cellSinc' (lam i s - lam j s) / cellSinc (lam i s - lam j s)) * h1 i j - I * a i j := fun i j ↦ by
    simp only [frameL, if_pos rfl, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Φ,
      PhiOn_one_eq_fAd_of_ne (Icc 0 1) H s _ hR hS, Killing.Resolution.ofUnitary_fAd_entry, h1, a, if_true]
  have hZ1 : ∀ i j, frameL A Z 1 s i j = -(I * a i j) := fun i j ↦ by
    simp [frameL, Z, a]
  rw [nfRes_two_diag _ _ hs, nfRes_two_diag _ _ hs, hF2, hZ2, hdiag2, Matrix.zero_apply, zero_add, Finset.mul_sum]
  have hterm : ∀ q, I * (h1 p q * h1 q p * phi2KernelC (lam p s - lam q s) (lam q s - lam p s)) +
      (frameL A Φ 1 s p q * homSolve (fun p ↦ lam p s) (frameL A Φ 1 s) q p -
        frameL A Z 1 s p q * homSolve (fun p ↦ lam p s) (frameL A Z 1 s) q p) =
      -(if q = p then 0 else h1 p q * h1 q p *
        ((1 / (12 * (lam p s - lam q s)) + driftKernelN (lam p s - lam q s) / (lam p s - lam q s) : ℝ) : ℂ)) := by
    intro q
    by_cases hqp : q = p
    · subst hqp
      have hK : phi2KernelC 0 0 = 0 := by simpa using phi2KernelC_zero
      simp [homSolve_diag, hK]
    have hx : lam p s - lam q s ≠ 0 := sub_ne_zero.mpr (hsep p q (Ne.symm hqp))
    have hsin := sin_half_ne_zero_of_cellSinc hx (hS p q)
    have hr1 : cellSinc' (lam p s - lam q s) / cellSinc (lam p s - lam q s) =
        ((Real.cos ((lam p s - lam q s) / 2) / Real.sin ((lam p s - lam q s) / 2) / 2 - 1 / (lam p s - lam q s) : ℝ) : ℂ) :=
      phi2Ratio_eq hx hsin
    have hr2 : cellSinc' (lam q s - lam p s) / cellSinc (lam q s - lam p s) =
        -((Real.cos ((lam p s - lam q s) / 2) / Real.sin ((lam p s - lam q s) / 2) / 2 - 1 / (lam p s - lam q s) : ℝ) : ℂ) := by
      rw [← phi2Ratio_eq hx hsin, ← phi2Ratio_neg hx hsin, show lam q s - lam p s = -(lam p s - lam q s) by ring]
      rfl
    have hxC : ((lam p s - lam q s : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx
    have hapq : a p q = -h1 p q / ((lam p s - lam q s : ℝ) : ℂ) := by
      have := frame_offdiag_eq hH hA hAu hAu' hHA hs (Ne.symm hqp)
      field_simp
      linear_combination this
    have haqp : a q p = h1 q p / ((lam p s - lam q s : ℝ) : ℂ) := by
      have := frame_offdiag_eq hH hA hAu hAu' hHA hs hqp
      field_simp
      push_cast at this ⊢
      linear_combination -this
    have hK := phi2KernelC_neg hx (hS p q)
    rw [show phi2KernelC (lam p s - lam q s) (lam q s - lam p s) =
      phi2KernelC (lam p s - lam q s) (-(lam p s - lam q s)) by rw [neg_sub], hK, phi2Ratio_eq hx hsin]
    simp only [homSolve, Matrix.of_apply, if_neg hqp, hΦ1, hZ1, hr1, hr2, hapq, haqp, if_neg (Ne.symm hqp)]
    rw [show ((lam q s - lam p s : ℝ) : ℂ) = -((lam p s - lam q s : ℝ) : ℂ) by push_cast; ring]
    rw [drift_two_alg hx, driftKernelN]
  have hsum := Finset.sum_congr rfl fun q (_ : q ∈ Finset.univ) ↦ hterm q
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at hsum
  linear_combination hsum

/-- **Second-order perturbation theory, frame form.** `((A⋆H'A)_pp)' = (h₂)_pp + Σ_{q≠p} 2 (h₁)_pq (h₁)_qp / x_pq`. -/
theorem hasDerivWithinAt_frame_diag {H A : ℝ → 𝕄} {lam : Fin d → ℝ → ℝ}
    (hHs : ContDiffOn ℝ ∞ H (Icc 0 1)) (hAs : ContDiffOn ℝ ∞ A (Icc 0 1))
    (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hsep : ∀ p q, p ≠ q → lam p s ≠ lam q s) (p : Fin d) :
    HasDerivWithinAt (fun t ↦ (star (A t) * derivWithin H (Icc 0 1) t * A t) p p)
      ((star (A s) * iteratedDerivWithin 2 H (Icc 0 1) s * A s) p p +
        ∑ q, (if q = p then 0 else 2 * ((star (A s) * derivWithin H (Icc 0 1) s * A s) p q *
          (star (A s) * derivWithin H (Icc 0 1) s * A s) q p) / ((lam p s - lam q s : ℝ) : ℂ))) (Icc 0 1) s := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hH' : ContDiffOn ℝ ∞ (derivWithin H (Icc 0 1)) (Icc 0 1) := hHs.derivWithin hD (by simp)
  have hHd : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ H (Icc 0 1) t :=
    fun t ht ↦ hHs.differentiableOn (by simp) t ht
  have hAd : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ A (Icc 0 1) t :=
    fun t ht ↦ hAs.differentiableOn (by simp) t ht
  have hW := (hAd s hs).hasDerivWithinAt
  have hV := (hH'.differentiableOn (by simp) s hs).hasDerivWithinAt
  have hF := (hW.star.mul hV).mul hW
  have hE := ((entryCLM p p).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt s hF
  have h2eq : iteratedDerivWithin 2 H (Icc 0 1) s = derivWithin (derivWithin H (Icc 0 1)) (Icc 0 1) s := by
    rw [iteratedDerivWithin_eq_iterate]; rfl
  set h1 := star (A s) * derivWithin H (Icc 0 1) s * A s
  set a := star (A s) * derivWithin A (Icc 0 1) s
  have hAa : derivWithin A (Icc 0 1) s = A s * a := by
    simp only [a]; rw [← Matrix.mul_assoc, hAu' s hs, Matrix.one_mul]
  have hsk : star a = -a := star_mul_deriv_skew hAd hAu hs
  refine hE.congr_deriv ?_
  simp only [ContinuousLinearMap.coe_restrictScalars', entryCLM, LinearMap.coe_toContinuousLinearMap',
    Matrix.entryLinearMap_apply, Pi.mul_apply]
  rw [h2eq, hAa]
  have e : (star (A s * a) * derivWithin H (Icc 0 1) s + star (A s) * derivWithin (derivWithin H (Icc 0 1)) (Icc 0 1) s) *
      A s + star (A s) * derivWithin H (Icc 0 1) s * (A s * a) =
      star (A s) * derivWithin (derivWithin H (Icc 0 1)) (Icc 0 1) s * A s + (h1 * a - a * h1) := by
    rw [Matrix.star_mul, hsk]; simp only [h1]; noncomm_ring
  rw [e, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply (M := h1) (N := a), Matrix.mul_apply (M := a) (N := h1),
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hqp : q = p
  · subst hqp; rw [if_pos rfl]; ring
  have hx : lam p s - lam q s ≠ 0 := sub_ne_zero.mpr (hsep p q (Ne.symm hqp))
  have hxC : ((lam p s - lam q s : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx
  have hapq : a p q = -h1 p q / ((lam p s - lam q s : ℝ) : ℂ) := by
    have := frame_offdiag_eq hHd hAd hAu hAu' hHA hs (Ne.symm hqp)
    field_simp
    linear_combination this
  have haqp : a q p = h1 q p / ((lam p s - lam q s : ℝ) : ℂ) := by
    have := frame_offdiag_eq hHd hAd hAu hAu' hHA hs hqp
    field_simp
    push_cast at this ⊢
    linear_combination -this
  rw [if_neg hqp, hapq, haqp]
  field_simp
  ring

/-- **`ω^{(2)}` for the rounded clock in a smooth eigenframe (normalform.tex prop:phi2diag), Lean.** Non-aliasing
(`S(ad_{H(s)})` invertible), `H` and the frame `C^∞` on `[0,1]`, distinct branches, `H'(0) = H'(1) = 0`:
`ω_p^{(2)} = −∫₀¹ Σ_{q≠p} (h₁)_pq (h₁)_qp 𝒩(x_pq)/x_pq ds`, the drift numbers of `thm:drift` at `φ = id`. -/
theorem nfDrift_two_eq {H A : ℝ → 𝕄} {lam : Fin d → ℝ → ℝ}
    (hHs : ContDiffOn ℝ ∞ H (Icc 0 1)) (hAs : ContDiffOn ℝ ∞ A (Icc 0 1))
    (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s)))
    (hflat0 : derivWithin H (Icc 0 1) 0 = 0) (hflat1 : derivWithin H (Icc 0 1) 1 = 0) (p : Fin d) :
    nfDrift lam A (PhiOn (Icc 0 1) H) p 2 = -∫ s in (0 : ℝ)..1, ∑ q, (if q = p then 0 else
      (star (A s) * derivWithin H (Icc 0 1) s * A s) p q * (star (A s) * derivWithin H (Icc 0 1) s * A s) q p *
        ((driftKernelN (lam p s - lam q s) / (lam p s - lam q s) : ℝ) : ℂ)) := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hHd : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ H (Icc 0 1) t :=
    fun t ht ↦ hHs.differentiableOn (by simp) t ht
  have hAd : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ A (Icc 0 1) t :=
    fun t ht ↦ hAs.differentiableOn (by simp) t ht
  have hHU : ∀ s ∈ Icc (0 : ℝ) 1, H s = A s * diagonal (fun i ↦ ((lam i s : ℝ) : ℂ)) * star (A s) :=
    fun s hs ↦ by rw [← hHA s hs, Matrix.mul_assoc, hAu' s hs, Matrix.mul_one]
  have hS : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, cellSinc (lam p s - lam q s) ≠ 0 := fun s hs ↦
    cellSinc_ne_of_isUnit (hAu s hs) (hAu' s hs) (hHU s hs) (hunit s hs)
  -- the pieces
  set F : ℝ → ℂ := fun t ↦ (star (A t) * derivWithin H (Icc 0 1) t * A t) p p with hFdef
  set f : ℝ → ℂ := fun s ↦ (star (A s) * iteratedDerivWithin 2 H (Icc 0 1) s * A s) p p +
    ∑ q, (if q = p then 0 else 2 * ((star (A s) * derivWithin H (Icc 0 1) s * A s) p q *
      (star (A s) * derivWithin H (Icc 0 1) s * A s) q p) / ((lam p s - lam q s : ℝ) : ℂ)) with hfdef
  set g : ℝ → ℂ := fun s ↦ ∑ q, (if q = p then 0 else
      (star (A s) * derivWithin H (Icc 0 1) s * A s) p q * (star (A s) * derivWithin H (Icc 0 1) s * A s) q p *
        ((driftKernelN (lam p s - lam q s) / (lam p s - lam q s) : ℝ) : ℂ)) with hgdef
  set γ : ℝ → ℂ := fun s ↦ nfRes lam (frameL A (PhiOn (Icc 0 1) H)) 2 s p p -
    nfRes lam (frameL A (fun _ _ ↦ 0)) 2 s p p with hγdef
  have hFd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F (f s) (Icc 0 1) s := fun s hs ↦
    hasDerivWithinAt_frame_diag hHs hAs hAu hAu' hHA hs (hsep s hs) p
  -- continuity of `f` (it is the derivative of the smooth `F`) and of `γ`
  have hFs : ContDiffOn ℝ ∞ F (Icc 0 1) := by
    have hH' : ContDiffOn ℝ ∞ (derivWithin H (Icc 0 1)) (Icc 0 1) := hHs.derivWithin hD (by simp)
    exact ((entryCLM p p).restrictScalars ℝ).contDiff.comp_contDiffOn (((contDiffOn_star' hAs).mul hH').mul hAs)
  have hfc : ContinuousOn f (Icc 0 1) := by
    have hc := (hFs.derivWithin hD (m := 0) (by simp)).continuousOn
    refine hc.congr fun s hs ↦ ?_
    exact ((hFd s hs).derivWithin (hD s hs)).symm
  have hΦs := contDiffOn_PhiOn_of_isUnit hD H hunit hHs
  have hA' : ContDiffOn ℝ ∞ (derivWithin A (Icc 0 1)) (Icc 0 1) := hAs.derivWithin hD (by simp)
  have hL : ∀ Ψ : ℕ → ℝ → 𝕄, (∀ n, ContDiffOn ℝ ∞ (Ψ n) (Icc 0 1)) → ∀ n,
      ContDiffOn ℝ ∞ (frameL A Ψ n) (Icc 0 1) := by
    intro Ψ hΨ n
    by_cases hn : n = 1
    · have e : frameL A Ψ n = fun s ↦ star (A s) * Ψ n s * A s - I • (star (A s) * derivWithin A (Icc 0 1) s) := by
        funext s; simp [frameL, hn]
      rw [e]; exact (((contDiffOn_star' hAs).mul (hΨ n)).mul hAs).sub (((contDiffOn_star' hAs).mul hA').const_smul I)
    · have e : frameL A Ψ n = fun s ↦ star (A s) * Ψ n s * A s := by
        funext s; simp [frameL, hn]
      rw [e]; exact ((contDiffOn_star' hAs).mul (hΨ n)).mul hAs
  have hentry : ∀ Ψ : ℕ → ℝ → 𝕄, (∀ n, ContDiffOn ℝ ∞ (Ψ n) (Icc 0 1)) →
      ContinuousOn (fun s ↦ nfRes lam (frameL A Ψ) 2 s p p) (Icc 0 1) := by
    intro Ψ hΨ
    have hc := (contDiffOn_nfRes hlam (hL Ψ hΨ) hsep 2).1.continuousOn
    exact (continuous_apply p).comp_continuousOn ((continuous_apply p).comp_continuousOn hc)
  have hγc : ContinuousOn γ (Icc 0 1) :=
    (hentry _ hΦs).sub (hentry _ fun _ ↦ contDiffOn_const)
  -- pointwise: `γ = −f/24 − g`
  have hpt : ∀ s ∈ Icc (0 : ℝ) 1, γ s = -(1 / 24 : ℂ) * f s - g s := by
    intro s hs
    simp only [γ, f, g]
    rw [nfRes_two_diag_sub hHd hAd hAu hAu' hHA hs (hsep s hs) (hS s hs) p, mul_add, Finset.mul_sum,
      sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hqp : q = p
    · simp [hqp]
    have hx : lam p s - lam q s ≠ 0 := sub_ne_zero.mpr (hsep s hs p q (Ne.symm hqp))
    have hxC : ((lam p s - lam q s : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx
    simp only [if_neg hqp]
    push_cast
    field_simp
    ring
  have hgc : ContinuousOn g (Icc 0 1) := by
    have : ContinuousOn (fun s ↦ -γ s - (1 / 24 : ℂ) * f s) (Icc 0 1) := hγc.neg.sub (continuousOn_const.mul hfc)
    refine this.congr fun s hs ↦ ?_
    rw [hpt s hs]; ring
  have hint : (∫ s in (0 : ℝ)..1, f s) = 0 := by
    rw [← antideriv_one_eq_integral hfc (by simp [F, hflat0]) hFd]
    simp [F, hflat1]
  have hnf : nfDrift lam A (PhiOn (Icc 0 1) H) p 2 = ∫ s in (0 : ℝ)..1, γ s := rfl
  rw [hnf, intervalIntegral.integral_congr (g := fun s ↦ -(1 / 24 : ℂ) * f s - g s)
    (fun s hs ↦ hpt s (by rwa [uIcc_of_le zero_le_one] at hs)),
    intervalIntegral.integral_sub (f := fun s ↦ -(1 / 24 : ℂ) * f s) (g := g) ((continuousOn_const.mul hfc).intervalIntegrable_of_Icc zero_le_one)
      (hgc.intervalIntegrable_of_Icc zero_le_one), intervalIntegral.integral_const_mul, hint, mul_zero, zero_sub]

/-- **Items (15b) + (15c) under simple spectrum.** The frame of `nf_clock_fixed_flat_simple` carries the clock
expansion `V(T) = U(T) B(0) diag(exp(−iΣ_{n=2}^K T^{1−n} ω_p^{(n)})) B(0)⋆ + O(T^{-K})`, and its second-order drift
numbers are those of `thm:drift`: `ω_p^{(2)} = −∫₀¹ Σ_{q≠p} (h₁)_pq (h₁)_qp 𝒩(x_pq)/x_pq`, `h₁ = B⋆H'B` (so
`(h₁)_pq (h₁)_qp = |(h₁)_pq|²`). -/
theorem nf_clock_fixed_flat_simple_drift (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s))) (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0)
    (hsimple : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), Function.Injective (hH s hs).eigenvalues) {K : ℕ} (hK : 1 ≤ K) :
    ∃ B : ℝ → 𝕄, ContDiffOn ℝ ∞ B (Icc 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1, star (B s) * B s = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, H s * B s = B s * diagonal (fun p ↦ ((sortedEig H p s : ℝ) : ℂ))) ∧
      (∃ C : ℝ, ∀ T : ℕ, 2 ≤ T → ∀ Y U : ℝ → 𝕄,
        IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • corrGen H (PhiOn (Icc 0 1) H) K (1 / T) s) Y 0 1 →
        IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • H s) U 0 1 →
        ‖roundedClock H T - U 1 * (B 0 * diagonal (fun p ↦ Complex.exp (-I * ∑ n ∈ Finset.Ioc 1 K,
            (((T : ℝ)⁻¹ ^ (n - 1) : ℝ) : ℂ) * nfDrift (sortedEig H) B (PhiOn (Icc 0 1) H) p n)) * star (B 0))‖ ≤
          C / (T : ℝ) ^ K) ∧
      ∀ p, nfDrift (sortedEig H) B (PhiOn (Icc 0 1) H) p 2 = -∫ s in (0 : ℝ)..1, ∑ q, (if q = p then 0 else
        (star (B s) * derivWithin H (Icc 0 1) s * B s) p q * (star (B s) * derivWithin H (Icc 0 1) s * B s) q p *
          ((driftKernelN (sortedEig H p s - sortedEig H q s) / (sortedEig H p s - sortedEig H q s) : ℝ) : ℂ)) := by
  obtain ⟨B, hB, hBu, hBH, hC⟩ := nf_clock_fixed_flat_simple H hH hunit hsm hflat0 hflat1 hsimple hK
  obtain ⟨hlam, hsep, -⟩ := exists_smooth_eigenvalues H hH hsm hflat0 hflat1 hsimple
  have hBu' : ∀ s ∈ Icc (0 : ℝ) 1, B s * star (B s) = 1 := fun s hs ↦ Matrix.mul_eq_one_comm.mp (hBu s hs)
  have h0 : derivWithin H (Icc 0 1) 0 = 0 := by rw [← iteratedDerivWithin_one]; exact hflat0 1 le_rfl
  have h1 : derivWithin H (Icc 0 1) 1 = 0 := by rw [← iteratedDerivWithin_one]; exact hflat1 1 le_rfl
  exact ⟨B, hB, hBu, hBH, hC, fun p ↦ nfDrift_two_eq hsm hB hlam hsep hBu hBu' hBH hunit h0 h1 p⟩

/-- `tr(P_p M P_q M) = (B⋆MB)_pq (B⋆MB)_qp` for the frame projectors `P_p = B E_pp B⋆`. -/
theorem trace_frameProj (B M : 𝕄) (hBu : star B * B = 1) (p q : Fin d) :
    (B * single p p 1 * star B * M * (B * single q q 1 * star B) * M).trace =
      (star B * M * B) p q * (star B * M * B) q p := by
  have e : B * single p p 1 * star B * M * (B * single q q 1 * star B) * M =
      B * (single p p 1 * (star B * M * B) * single q q 1 * star B * M) := by noncomm_ring
  rw [e, Matrix.trace_mul_comm]
  have e2 : single p p 1 * (star B * M * B) * single q q 1 * star B * M * B =
      single p p 1 * (star B * M * B) * single q q 1 * (star B * M * B) := by noncomm_ring
  rw [e2]
  set h := star B * M * B
  clear_value h
  simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- **`ω^{(2)}` is the drift number of `thm:drift` (Lean `drift`) at `φ = id`, `χ = 0`.** For a `SimpleSpectrum S` of a
`C^∞` Hermitian `H` whose projectors are those of a smooth unitary frame `B` (`P_p = B E_pp B⋆`), under non-aliasing and
`H'(0) = H'(1) = 0`. -/
theorem nfDrift_two_eq_drift {H B : ℝ → 𝕄} {S : SimpleSpectrum H} (hHs : ContDiff ℝ ∞ H)
    (hHh : ∀ s, (H s).IsHermitian) (hBs : ContDiffOn ℝ ∞ B (Icc 0 1))
    (hBu : ∀ s ∈ Icc (0 : ℝ) 1, star (B s) * B s = 1) (hBu' : ∀ s ∈ Icc (0 : ℝ) 1, B s * star (B s) = 1)
    (hBH : ∀ s ∈ Icc (0 : ℝ) 1, H s * B s = B s * diagonal (fun p ↦ ((S.lam p s : ℝ) : ℂ)))
    (hP : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, S.P p s = B s * single p p 1 * star (B s))
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s)))
    (hflat0 : deriv H 0 = 0) (hflat1 : deriv H 1 = 0) (p : Fin d) :
    nfDrift S.lam B (PhiOn (Icc 0 1) H) p 2 = ((drift H S id (fun _ ↦ 0) p : ℝ) : ℂ) := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hdiff : Differentiable ℝ H := hHs.differentiable (by simp)
  have hdw : ∀ s ∈ Icc (0 : ℝ) 1, derivWithin H (Icc 0 1) s = deriv H s := fun s hs ↦
    (hdiff s).derivWithin (hD s hs)
  have hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → S.lam p s ≠ S.lam q s := fun s hs p q hpq h ↦
    hpq ((S.lam_strictMono s hs).injective h)
  rw [nfDrift_two_eq hHs.contDiffOn hBs S.lam_contDiff hsep hBu hBu' hBH hunit (by rw [hdw 0 h0, hflat0])
    (by rw [hdw 1 h1m, hflat1]) p, drift, ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le zero_le_one] at hs
  set h1 := star (B s) * deriv H s * B s
  have hh : h1.IsHermitian := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.isHermitian_conjTranspose_mul_mul (B s) (isHermitian_deriv_of_herm hHh hdiff s)
  have hc : ∀ q : Fin d, h1 p q * h1 q p = ((‖(h1 p q : ℂ)‖ ^ 2 : ℝ) : ℂ) := fun q ↦ by
    rw [← hh.apply q p, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  simp only [driftIntegrand, deriv_id, id_eq, one_mul, one_pow, zero_mul, zero_sub, mul_neg, hdw s hs]
  push_cast
  congr 1
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.filter_ne']
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hqp : q ≠ p := Finset.ne_of_mem_erase hq
  have hx : S.lam p s - S.lam q s ≠ 0 := sub_ne_zero.mpr (hsep s hs p q (Ne.symm hqp))
  rw [hP s hs p, hP s hs q, trace_frameProj _ _ (hBu s hs), hc q, Complex.ofReal_re, ← Nfun_eq_frameMult,
    Nfun, if_neg hx, driftKernelN]
  push_cast
  ring

end RoundedClocksExt
