/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersQuadUnfold

/-!
# Target G2, second order in the coupling: the derivative of the exponential in the eigenbasis

`hasDerivAt_linU_zero` kept `E'(τ) = ∂_δ e^{-iτ(H₀+δh)}|₀` as a derivative. This file gives its Duhamel form
`E'(τ) = -iτ ∫₀¹ e^{-iτ(1-u)H₀} h e^{-iτuH₀} du` (`hasDerivAt_evol_line`) and, when `H₀ = diag(λ)` is diagonal,
its entries in closed form
(`deriv_evol_line_diagonal_apply`):
`E'(τ)_{pq} = -iτ h_{pq} e^{-iτ(λ_p+λ_q)/2} S(τ(λ_p-λ_q))`, with `S(x) = ∫_{-1/2}^{1/2} e^{iux} du`
the cell average multiplier (`cellSinc`). This is the eigenbasis input the second-order kernels need.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem evol_real_smul_one (τ : ℝ) (A : 𝕄) (v : ℝ) : evol (τ • A) v = evol A (v * τ) := by
  simp only [evol]
  congr 1
  rw [← smul_comm τ (-I : ℂ) A, smul_smul]

/-- **Duhamel form of the coupling derivative of the exponential.** For Hermitian `H₀`,
`∂_δ e^{-iτ(H₀+δh)}|₀ = -i ∫₀¹ e^{-iτ(1-u)H₀} (τh) e^{-iτuH₀} du`. -/
theorem hasDerivAt_evol_line [NeZero d] {H₀ : 𝕄} (hH₀ : H₀.IsHermitian) (h : 𝕄) (τ : ℝ) :
    HasDerivAt (fun δ : ℝ ↦ evol (H₀ + δ • h) τ)
      (-I • ∫ u in (0 : ℝ)..1, evol H₀ ((1 - u) * τ) * (τ • h) * evol H₀ (u * τ)) 0 := by
  have hτ : (τ • H₀).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, hH₀.eq, star_trivial]
  have hF := (hasFDerivAt_evol_one hτ).restrictScalars ℝ
  have hL : HasDerivAt (fun δ : ℝ ↦ τ • H₀ + δ • (τ • h)) (τ • h) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (τ • h)).const_add (τ • H₀)
  have hF' : HasFDerivAt (fun X : 𝕄 ↦ evol X 1) ((evolDeriv (τ • H₀)).restrictScalars ℝ)
      (τ • H₀ + (0 : ℝ) • (τ • h)) := by rw [zero_smul, add_zero]; exact hF
  have hc := hF'.comp_hasDerivAt (0 : ℝ) hL
  have hfun : (fun δ : ℝ ↦ evol (H₀ + δ • h) τ) =
      (fun X : 𝕄 ↦ evol X 1) ∘ (fun δ : ℝ ↦ τ • H₀ + δ • (τ • h)) := by
    funext δ
    simp only [Function.comp_apply]
    rw [← smul_comm, ← smul_add, evol_real_smul_one, one_mul]
  rw [hfun]
  convert hc using 1
  simp only [ContinuousLinearMap.coe_restrictScalars', evolDeriv_apply]
  rw [evol_mul_phiSeries_eq]
  congr 1
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  simp only [evol_real_smul_one]

/-- `e^{-it diag(λ)} = diag(e^{-itλ})`. -/
theorem evol_diagonal_real (lam : Fin d → ℝ) (t : ℝ) :
    evol (diagonal fun p ↦ (lam p : ℂ)) t = diagonal fun p ↦ Complex.exp (-I * ((t * lam p : ℝ) : ℂ)) := by
  have hc : t • (-I • (diagonal fun p ↦ (lam p : ℂ))) =
      diagonal fun p ↦ -I * ((t * lam p : ℝ) : ℂ) := by
    rw [← Matrix.diagonal_smul, ← Matrix.diagonal_smul]
    congr 1
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, real_smul, ofReal_mul]
    ring
  rw [evol, hc, Matrix.exp_diagonal]
  congr 1
  rw [Pi.exp_def]
  funext p
  rw [← Complex.exp_eq_exp_ℂ]

/-- The `(p, q)` entry as a continuous linear functional. -/
def duhamelEntryCLM (p q : Fin d) : 𝕄 →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M p q, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

theorem duhamelEntryCLM_apply (p q : Fin d) (M : 𝕄) : duhamelEntryCLM p q M = M p q := rfl

/-- **The coupling derivative of the exponential, entrywise, in the eigenbasis of `H₀ = diag(λ)`:**
`(∂_δ e^{-iτ(H₀+δh)}|₀)_{pq} = -iτ h_{pq} e^{-iτ(λ_p+λ_q)/2} S(τ(λ_p-λ_q))`. -/
theorem deriv_evol_line_diagonal_apply [NeZero d] (lam : Fin d → ℝ) (h : 𝕄) (τ : ℝ) (p q : Fin d) :
    deriv (fun δ : ℝ ↦ evol ((diagonal fun p ↦ (lam p : ℂ)) + δ • h) τ) 0 p q =
      -I * τ * h p q * Complex.exp (-I * ((τ * (lam p + lam q) / 2 : ℝ) : ℂ)) *
        cellSinc (τ * (lam p - lam q)) := by
  have hH : (diagonal fun p ↦ (lam p : ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1
    funext p
    simp
  rw [(hasDerivAt_evol_line hH h τ).deriv]
  have hint : IntervalIntegrable (fun u : ℝ ↦ evol (diagonal fun p ↦ (lam p : ℂ)) ((1 - u) * τ) * (τ • h) *
      evol (diagonal fun p ↦ (lam p : ℂ)) (u * τ)) MeasureTheory.volume 0 1 :=
    ((((continuous_evol _).comp ((continuous_const.sub continuous_id).mul continuous_const)).mul
      continuous_const).mul ((continuous_evol _).comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1
  have hE := (duhamelEntryCLM (d := d) p q).intervalIntegral_comp_comm hint
  simp only [duhamelEntryCLM_apply] at hE
  rw [Matrix.smul_apply, ← hE]
  simp only [evol_diagonal_real, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  set x : ℝ := τ * (lam p - lam q)
  have hpt : ∀ u : ℝ, Complex.exp (-I * (((1 - u) * τ * lam p : ℝ) : ℂ)) * ((τ : ℂ) * h p q) *
      Complex.exp (-I * ((u * τ * lam q : ℝ) : ℂ)) =
      ((τ : ℂ) * h p q * Complex.exp (-I * ((τ * (lam p + lam q) / 2 : ℝ) : ℂ))) *
        Complex.exp (I * ((u - 1 / 2 : ℝ) : ℂ) * x) := by
    intro u
    calc _ = ((τ : ℂ) * h p q) * Complex.exp (-I * (((1 - u) * τ * lam p : ℝ) : ℂ) +
          -I * ((u * τ * lam q : ℝ) : ℂ)) := by rw [Complex.exp_add]; ring
      _ = _ := by
        rw [mul_assoc ((τ : ℂ) * h p q) _ _, ← Complex.exp_add]
        congr 2
        try simp only [x]
        push_cast
        ring
  simp only [real_smul]
  rw [intervalIntegral.integral_congr (fun u _ ↦ hpt u), intervalIntegral.integral_const_mul]
  have hs := intervalIntegral.integral_comp_sub_right (a := (0 : ℝ)) (b := 1)
    (fun v : ℝ ↦ Complex.exp (I * (v : ℂ) * x)) (1 / 2)
  simp only at hs
  rw [show (0 : ℝ) - 1 / 2 = -1 / 2 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hs
  have hs' : (∫ u in (0 : ℝ)..1, Complex.exp (I * ((u - 1 / 2 : ℝ) : ℂ) * x)) = cellSinc x := by
    rw [cellSinc, ← hs]
  rw [hs']
  ring

end RoundedClocksExt
