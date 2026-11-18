/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersCommuting
public import RoundedClocksExt.AllOrdersNormalForm
public import RoundedClocksExt.AllOrdersDriftTwo

/-!
# Item (15b): the diagonal of the canonical `Φ₂` in an eigenbasis, under non-aliasing only

normalform.tex prop:phi2diag. In an eigenbasis `H(s) = U diag(λ) U⋆` none of whose eigenvalue differences is a
nonzero multiple of `2π` (`cellSinc (λ_p − λ_q) ≠ 0`; no width), with `h₁ = U⋆ H' U`, `h₂ = U⋆ H'' U`:

* `PhiOn_two_eigen_diag`: `(U⋆ Φ₂ U)_pp = −h₂_pp/24 + i Σ_q h₁_pq h₁_qp K(λ_p − λ_q, λ_q − λ_p)`, where
  `K(x, y) = ∬_{τ>σ} e^{iτx}(τ + i r(x)) e^{iσy}(σ + i r(y))`, `r = S'/S` (`phi2KernelC`). This is the Lean `Φ₂`
  (`PhiOn … 2`), not a model of it.
* `PhiOn_two_eigen_diag_re`: for Hermitian `H'`, `Re (U⋆ Φ₂ U)_pp = −Re h₂_pp/24 − Σ_q |h₁_pq|² Im K(x_pq, −x_pq)`.

The closed form `Im K(x, −x) = J(x)` (`phi2Kernel`, AllOrdersDriftTwo) is the remaining calculus step.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `r(x) = S'(x)/S(x)`, the multiplier of `Φ₁ = i r(ad_H) H'`. -/
def phi2Ratio (x : ℝ) : ℂ := cellSinc' x / cellSinc x

/-- The inner integrand `e^{iτx}(τ + i r(x)) ∫_{-1/2}^{τ} e^{iσy}(σ + i r(y)) dσ`. -/
def phi2Inner (x y τ : ℝ) : ℂ :=
  Complex.exp (I * τ * x) * ((τ : ℂ) + I * phi2Ratio x) *
    ∫ σ in (-1 / 2 : ℝ)..τ, Complex.exp (I * σ * y) * ((σ : ℂ) + I * phi2Ratio y)

/-- The kernel `K(x, y) = ∬_{τ>σ} e^{iτx}(τ + i r(x)) e^{iσy}(σ + i r(y)) dσ dτ`. -/
def phi2KernelC (x y : ℝ) : ℂ := ∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), phi2Inner x y τ

theorem continuous_phi2Inner (x y : ℝ) : Continuous (phi2Inner x y) := by
  unfold phi2Inner
  have hc : Continuous fun σ : ℝ ↦ Complex.exp (I * σ * y) * ((σ : ℂ) + I * phi2Ratio y) := by fun_prop
  exact (by fun_prop : Continuous fun τ : ℝ ↦ Complex.exp (I * τ * x) * ((τ : ℂ) + I * phi2Ratio x)).mul
    (intervalIntegral.continuous_primitive (fun a b ↦ hc.intervalIntegrable a b) _)

/-- Entries of a conjugated interval integral. -/
theorem conj_entry_intervalIntegral (U : 𝕄) {F : ℝ → 𝕄} {a b : ℝ} (hF : IntervalIntegrable F volume a b)
    (p q : Fin d) :
    (star U * (∫ t in a..b, F t) * U) p q = ∫ t in a..b, (star U * F t * U) p q := by
  have := ((entryCLM p q).comp (ContinuousLinearMap.mulLeftRight ℂ 𝕄 (star U) U)).intervalIntegral_comp_comm hF
  simpa [entryCLM] using this.symm

theorem conj_mul_entry {U : 𝕄} (hUU' : U * star U = 1) (A B : 𝕄) (p r : Fin d) :
    (star U * (A * B) * U) p r = ∑ q, (star U * A * U) p q * (star U * B * U) q r := by
  have e : star U * (A * B) * U = star U * A * U * (star U * B * U) := by
    rw [show star U * A * U * (star U * B * U) = star U * A * (U * star U) * B * U by
      simp only [Matrix.mul_assoc], hUU', Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [e, Matrix.mul_apply]

/-- `(U⋆ u₁(τ) U)_pq = e^{iτx}(τ + i r(x)) h₁_pq`, `x = λ_p − λ_q`, under non-aliasing. -/
theorem uCoeffOn_one_trunc2_eigen_entry {U : 𝕄} {lam : Fin d → ℝ} (hUU : star U * U = 1)
    (hUU' : U * star U = 1) (D : Set ℝ) (H : ℝ → 𝕄) (s : ℝ)
    (hHU : H s = U * diagonal (fun i ↦ (lam i : ℂ)) * star U)
    (hS : ∀ p q, cellSinc (lam p - lam q) ≠ 0) (τ : ℝ) (p q : Fin d) :
    (star U * uCoeffOn D H (truncPhiOn D H 2) 1 s τ * U) p q =
      Complex.exp (I * τ * ((lam p - lam q : ℝ) : ℂ)) * ((τ : ℂ) + I * phi2Ratio (lam p - lam q)) *
        (star U * derivWithin H D s * U) p q := by
  unfold uCoeffOn
  rw [conjH_eigen_entry hUU hUU' hHU, vCoeffOn_one_trunc2,
    Matrix.mul_add, Matrix.add_mul, Matrix.add_apply,
    PhiOn_one_eq_fAd_of_ne D H s _ (Killing.Resolution.ofUnitary_H hUU hUU' _ hHU) hS,
    Killing.Resolution.ofUnitary_fAd_entry, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    phi2Ratio]
  ring

/-- **The diagonal of the canonical `Φ₂` (normalform.tex prop:phi2diag), non-aliasing only.**
`(U⋆ Φ₂ U)_pp = −h₂_pp/24 + i Σ_q h₁_pq h₁_qp K(λ_p − λ_q, λ_q − λ_p)`. -/
theorem PhiOn_two_eigen_diag {U : 𝕄} {lam : Fin d → ℝ} (hUU : star U * U = 1)
    (hUU' : U * star U = 1) (D : Set ℝ) (H : ℝ → 𝕄) (s : ℝ)
    (hHU : H s = U * diagonal (fun i ↦ (lam i : ℂ)) * star U)
    (hS : ∀ p q, cellSinc (lam p - lam q) ≠ 0) (p : Fin d) :
    (star U * PhiOn D H 2 s * U) p p =
      -(1 / 24 : ℂ) * (star U * iteratedDerivWithin 2 H D s * U) p p +
        I * ∑ q, (star U * derivWithin H D s * U) p q * (star U * derivWithin H D s * U) q p *
          phi2KernelC (lam p - lam q) (lam q - lam p) := by
  set R := Killing.Resolution.ofUnitary hUU hUU' lam
  have hR : R.H = H s := Killing.Resolution.ofUnitary_H hUU hUU' _ hHU
  set h1 := star U * derivWithin H D s * U
  have huc : Continuous (uCoeffOn D H (truncPhiOn D H 2) 1 s) := continuous_uCoeffOn D H _ 1 s
  have hPc : Continuous fun τ ↦ ∫ σ in (-1 / 2 : ℝ)..τ, uCoeffOn D H (truncPhiOn D H 2) 1 s σ :=
    intervalIntegral.continuous_primitive (fun a b ↦ huc.intervalIntegrable a b) _
  -- the diagonal of `κ̂(ad_H)` is the identity
  have h0 : (star U * PhiOn D H 2 s * U) p p =
      -I * (star U * cellCoeffOn D H (truncPhiOn D H 2) 2 s * U) p p := by
    rw [PhiOn_succ, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
      cellAvgInv_eq_fAd_of_ne R hR hS, Killing.Resolution.ofUnitary_fAd_entry, sub_self, cellSinc_zero, inv_one,
      one_mul]
  have h2 : (star U * (∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), uCoeffOn D H (truncPhiOn D H 2) 2 s τ) * U) p p =
      (1 / 24 : ℂ) * (star U * iteratedDerivWithin 2 H D s * U) p p := by
    rw [integral_uCoeffOn_two_trunc D H s hUU hUU' hHU, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, adFunC_eigen_entry hUU,
      adFunC_eigen_entry hUU, sub_self, cellTau2_zero, cellTau_zero]
    ring
  have hc2 : (star U * cellCoeffOn D H (truncPhiOn D H 2) 2 s * U) p p =
      -I * ((1 / 24 : ℂ) * (star U * iteratedDerivWithin 2 H D s * U) p p) -
        ∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (star U * (uCoeffOn D H (truncPhiOn D H 2) 1 s τ * ∫ σ in (-1 / 2 : ℝ)..τ, uCoeffOn D H (truncPhiOn D H 2) 1 s σ) * U) p p := by
    rw [cellCoeffOn_two_trunc, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, h2,
      conj_entry_intervalIntegral U (F := fun τ ↦ uCoeffOn D H (truncPhiOn D H 2) 1 s τ * ∫ σ in (-1 / 2 : ℝ)..τ, uCoeffOn D H (truncPhiOn D H 2) 1 s σ)
        ((huc.mul hPc).intervalIntegrable _ _)]
  -- the ordered double integral, entrywise
  have hin : ∀ τ, (star U * (uCoeffOn D H (truncPhiOn D H 2) 1 s τ * ∫ σ in (-1 / 2 : ℝ)..τ, uCoeffOn D H (truncPhiOn D H 2) 1 s σ) * U) p p =
      ∑ q, h1 p q * h1 q p * phi2Inner (lam p - lam q) (lam q - lam p) τ := by
    intro τ
    rw [conj_mul_entry hUU']
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [conj_entry_intervalIntegral U (huc.intervalIntegrable _ _),
      uCoeffOn_one_trunc2_eigen_entry hUU hUU' D H s hHU hS]
    simp_rw [uCoeffOn_one_trunc2_eigen_entry hUU hUU' D H s hHU hS]
    rw [intervalIntegral.integral_mul_const, phi2Inner]
    ring
  rw [h0, hc2, intervalIntegral.integral_congr fun τ _ ↦ hin τ, intervalIntegral.integral_finset_sum
    (f := fun q τ ↦ h1 p q * h1 q p * phi2Inner (lam p - lam q) (lam q - lam p) τ) fun q _ ↦ (continuous_const.mul (continuous_phi2Inner _ _)).intervalIntegrable _ _]
  simp_rw [intervalIntegral.integral_const_mul]
  simp only [phi2KernelC]
  linear_combination ((1 / 24 : ℂ) * (star U * iteratedDerivWithin 2 H D s * U) p p) * I_sq

/-- `Re (U⋆ Φ₂ U)_pp = −Re h₂_pp/24 − Σ_q |h₁_pq|² Im K(x_pq, −x_pq)` for Hermitian `H'`. -/
theorem PhiOn_two_eigen_diag_re {U : 𝕄} {lam : Fin d → ℝ} (hUU : star U * U = 1) (hUU' : U * star U = 1)
    (D : Set ℝ) (H : ℝ → 𝕄) (s : ℝ)
    (hHU : H s = U * diagonal (fun i ↦ (lam i : ℂ)) * star U)
    (hS : ∀ p q, cellSinc (lam p - lam q) ≠ 0) (hH1 : (derivWithin H D s).IsHermitian) (p : Fin d) :
    ((star U * PhiOn D H 2 s * U) p p).re =
      -(1 / 24 : ℝ) * ((star U * iteratedDerivWithin 2 H D s * U) p p).re -
        ∑ q : Fin d, ‖((star U * derivWithin H D s * U) p q : ℂ)‖ ^ 2 *
          (phi2KernelC (lam p - lam q) (lam q - lam p)).im := by
  have hh : (star U * derivWithin H D s * U).IsHermitian := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.isHermitian_conjTranspose_mul_mul U hH1
  have hc : ∀ q : Fin d, (star U * derivWithin H D s * U) p q * (star U * derivWithin H D s * U) q p =
      ((‖((star U * derivWithin H D s * U) p q : ℂ)‖ ^ 2 : ℝ) : ℂ) := fun q ↦ by
    rw [← hh.apply q p, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have hsum : ∀ (c : Fin d → ℝ) (K : Fin d → ℂ),
      (I * ∑ q, ((c q : ℝ) : ℂ) * K q).re = -∑ q, c q * (K q).im := fun c K ↦ by
    rw [Finset.mul_sum, Complex.re_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp [Complex.mul_re, Complex.mul_im]
  have key := PhiOn_two_eigen_diag hUU hUU' D H s hHU hS p
  have hsc : (∑ q, (star U * derivWithin H D s * U) p q * (star U * derivWithin H D s * U) q p *
      phi2KernelC (lam p - lam q) (lam q - lam p)) = ∑ q, ((‖((star U * derivWithin H D s * U) p q : ℂ)‖ ^ 2 : ℝ) : ℂ) *
      phi2KernelC (lam p - lam q) (lam q - lam p) := Finset.sum_congr rfl fun q _ ↦ by rw [hc q]
  rw [key, hsc, Complex.add_re, hsum, sub_eq_add_neg]
  congr 1
  simp [Complex.mul_re]

/-! ## The closed form `Im K(x, −x) = J(x)` -/

/-- `r(x) = ½ cot(x/2) − 1/x` off `2πℤ`. -/
theorem phi2Ratio_eq {x : ℝ} (hx : x ≠ 0) (hs : Real.sin (x / 2) ≠ 0) :
    phi2Ratio x = ((Real.cos (x / 2) / Real.sin (x / 2) / 2 - 1 / x : ℝ) : ℂ) := by
  have hS : cellSinc x = ((2 * Real.sin (x / 2) / x : ℝ) : ℂ) := by
    rw [cellSinc_of_ne_zero hx]; push_cast; rfl
  rw [phi2Ratio, cellSinc'_of_ne_zero hx, hS, ← Complex.ofReal_div]
  congr 1
  field_simp

theorem phi2Ratio_zero : phi2Ratio 0 = 0 := by rw [phi2Ratio, cellSinc'_zero, zero_div]

theorem phi2Ratio_neg {x : ℝ} (hx : x ≠ 0) (hs : Real.sin (x / 2) ≠ 0) : phi2Ratio (-x) = -phi2Ratio x := by
  have hs' : Real.sin (-x / 2) ≠ 0 := by rw [neg_div, Real.sin_neg]; exact neg_ne_zero.mpr hs
  rw [phi2Ratio_eq (neg_ne_zero.mpr hx) hs', phi2Ratio_eq hx hs, ← Complex.ofReal_neg]
  congr 1
  rw [neg_div, Real.sin_neg, Real.cos_neg]
  field_simp
  ring

/-- `sin(x/2) ≠ 0` from `S(x) ≠ 0`, `x ≠ 0`. -/
theorem sin_half_ne_zero_of_cellSinc {x : ℝ} (hx : x ≠ 0) (hS : cellSinc x ≠ 0) : Real.sin (x / 2) ≠ 0 := by
  intro h
  apply hS
  rw [cellSinc_of_ne_zero hx, show ((x : ℂ) / 2) = ((x / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_sin, h]
  simp

/-- The first cell condition in scalar form: `∫ e^{iτx}(τ + i r(x)) dτ = 0` when `S(x) ≠ 0`. -/
theorem integral_exp_mul_add_ratio {x : ℝ} (hS : cellSinc x ≠ 0) :
    (∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Complex.exp (I * τ * x) * ((τ : ℂ) + I * phi2Ratio x)) = 0 := by
  have e : ∀ τ : ℝ, Complex.exp (I * τ * x) * ((τ : ℂ) + I * phi2Ratio x) =
      (τ : ℂ) * Complex.exp (I * τ * x) + (I * phi2Ratio x) * Complex.exp (I * τ * x) := fun τ ↦ by ring
  simp_rw [e]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul]
  change cellTau x + I * phi2Ratio x * cellSinc x = 0
  rw [phi2Ratio, mul_assoc, div_mul_cancel₀ _ hS, cellSinc', ← mul_assoc, I_mul_I]
  ring

/-- The antiderivative of `e^{iσy}(σ + c)`. -/
theorem hasDerivAt_phi2Prim {y : ℝ} (hy : y ≠ 0) (c : ℂ) (σ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (I * t * y) * (((t : ℂ) + c) / (I * y) + 1 / (y : ℂ) ^ 2))
      (Complex.exp (I * σ * y) * ((σ : ℂ) + c)) σ := by
  have hyC : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy
  have hE : HasDerivAt (fun t : ℂ ↦ Complex.exp (I * t * y)) (Complex.exp (I * σ * y) * (I * y)) (σ : ℂ) := by
    have := (Complex.hasDerivAt_exp (I * σ * y)).comp (σ : ℂ)
      (((hasDerivAt_id (σ : ℂ)).const_mul I).mul_const (y : ℂ))
    convert this using 1; simp
  have hP : HasDerivAt (fun t : ℂ ↦ (t + c) / (I * y) + 1 / (y : ℂ) ^ 2) (1 / (I * y)) (σ : ℂ) := by
    have := (((hasDerivAt_id (σ : ℂ)).add_const c).div_const (I * y)).add_const (1 / (y : ℂ) ^ 2)
    simpa using this
  have h := (hE.mul hP).comp_ofReal
  convert h using 1
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- `∫_{-1/2}^{1/2} (τ + a)(τ + c) dτ = 1/12 + ac` and `∫ (τ + a) = a`, combined. -/
theorem integral_quad_cell (a c A B : ℂ) :
    (∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ((τ : ℂ) + a) * (((τ : ℂ) + c) * A + B)) = (1 / 12 + a * c) * A + a * B := by
  have h : ∀ τ : ℝ, HasDerivAt (fun t : ℝ ↦ ((t : ℂ) ^ 3 / 3 + (a + c) * (t : ℂ) ^ 2 / 2 + a * c * t) * A +
      ((t : ℂ) ^ 2 / 2 + a * t) * B) (((τ : ℂ) + a) * (((τ : ℂ) + c) * A + B)) τ := fun τ ↦ by
    have hc : HasDerivAt (fun t : ℂ ↦ (t ^ 3 / 3 + (a + c) * t ^ 2 / 2 + a * c * t) * A + (t ^ 2 / 2 + a * t) * B)
        (((τ : ℂ) + a) * (((τ : ℂ) + c) * A + B)) (τ : ℂ) := by
      have := (((((hasDerivAt_pow 3 (τ : ℂ)).div_const 3).add (((hasDerivAt_pow 2 (τ : ℂ)).const_mul (a + c)).div_const 2)).add
        ((hasDerivAt_id (τ : ℂ)).const_mul (a * c))).mul_const A).add
        ((((hasDerivAt_pow 2 (τ : ℂ)).div_const 2).add ((hasDerivAt_id (τ : ℂ)).const_mul a)).mul_const B)
      convert this using 1
      all_goals first | (simp; ring) | simp | ring
    exact hc.comp_ofReal
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ h τ)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  push_cast
  ring

/-- **`K(x, −x) = i((1/12 + r²)/x + r/x²)`** off `2πℤ`, `x ≠ 0`. -/
theorem phi2KernelC_neg {x : ℝ} (hx : x ≠ 0) (hS : cellSinc x ≠ 0) :
    phi2KernelC x (-x) = I * (((1 / 12 : ℂ) + phi2Ratio x ^ 2) / x + phi2Ratio x / (x : ℂ) ^ 2) := by
  have hs := sin_half_ne_zero_of_cellSinc hx hS
  have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx
  have hy : -x ≠ 0 := neg_ne_zero.mpr hx
  set r := phi2Ratio x
  set c : ℂ := I * phi2Ratio (-x)
  set F : ℝ → ℂ := fun t ↦ Complex.exp (I * t * ((-x : ℝ) : ℂ)) * (((t : ℂ) + c) / (I * ((-x : ℝ) : ℂ)) +
    1 / ((-x : ℝ) : ℂ) ^ 2)
  have hin : ∀ τ : ℝ, (∫ σ in (-1 / 2 : ℝ)..τ, Complex.exp (I * σ * ((-x : ℝ) : ℂ)) * ((σ : ℂ) + c)) =
      F τ - F (-1 / 2) := fun τ ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ ↦ hasDerivAt_phi2Prim hy c σ)
      (by apply Continuous.intervalIntegrable; fun_prop)
  have hpt : ∀ τ : ℝ, phi2Inner x (-x) τ =
      ((τ : ℂ) + I * r) * ((((τ : ℂ) + c) * (1 / (I * ((-x : ℝ) : ℂ)))) + 1 / ((-x : ℝ) : ℂ) ^ 2) -
        F (-1 / 2) * (Complex.exp (I * τ * x) * ((τ : ℂ) + I * r)) := fun τ ↦ by
    rw [phi2Inner, hin]
    simp only [F]
    have he : Complex.exp (I * τ * x) * Complex.exp (I * τ * ((-x : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add]; push_cast; ring_nf; exact Complex.exp_zero
    linear_combination (((τ : ℂ) + I * r) * (((τ : ℂ) + c) / (I * ((-x : ℝ) : ℂ)) + 1 / ((-x : ℝ) : ℂ) ^ 2)) * he
  rw [phi2KernelC, intervalIntegral.integral_congr fun τ _ ↦ hpt τ, intervalIntegral.integral_sub
    (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, integral_exp_mul_add_ratio hS, mul_zero, sub_zero, integral_quad_cell]
  have hc : c = -(I * r) := by simp only [c, r]; rw [phi2Ratio_neg hx hs]; ring
  rw [hc]
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring_nf

/-- `K(0, 0) = ∬_{τ>σ} τσ = 0`. -/
theorem phi2KernelC_zero : phi2KernelC 0 (-0) = 0 := by
  have hG : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2 / 2) (t : ℂ) t := fun t ↦ by
    have := ((hasDerivAt_pow 2 (t : ℂ)).div_const 2).comp_ofReal
    convert this using 1
    first | (simp; ring) | simp | ring
  have hin : ∀ τ : ℝ, phi2Inner 0 (-0) τ = (τ : ℂ) ^ 3 / 2 - (τ : ℂ) / 8 := fun τ ↦ by
    rw [phi2Inner, neg_zero, phi2Ratio_zero]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, add_zero]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hG t)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    push_cast
    ring
  have hK : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 4 / 8 - (t : ℂ) ^ 2 / 16)
      ((t : ℂ) ^ 3 / 2 - (t : ℂ) / 8) t := fun t ↦ by
    have := (((hasDerivAt_pow 4 (t : ℂ)).div_const 8).sub ((hasDerivAt_pow 2 (t : ℂ)).div_const 16)).comp_ofReal
    convert this using 1
    first | (simp; ring) | simp | ring
  rw [phi2KernelC, intervalIntegral.integral_congr fun τ _ ↦ hin τ,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hK t)
      (by apply Continuous.intervalIntegrable; fun_prop)]
  push_cast
  ring

/-- **`Im K(x, −x) = J(x)`** at every `x` with `S(x) ≠ 0` (`J(0) = 0` in Lean's convention, `K(0,0) = 0`). -/
theorem im_phi2KernelC_neg {x : ℝ} (hS : cellSinc x ≠ 0) : (phi2KernelC x (-x)).im = phi2Kernel x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [phi2KernelC_zero]; simp [phi2Kernel]
  have hs := sin_half_ne_zero_of_cellSinc hx hS
  rw [phi2KernelC_neg hx hS, phi2Ratio_eq hx hs, phi2Kernel_eq hx hs, driftKernelN]
  set ct := Real.cos (x / 2) / Real.sin (x / 2)
  have : I * (((1 / 12 : ℂ) + ((ct / 2 - 1 / x : ℝ) : ℂ) ^ 2) / x + ((ct / 2 - 1 / x : ℝ) : ℂ) / (x : ℂ) ^ 2) =
      I * (((1 / 12 + (ct / 2 - 1 / x) ^ 2) / x + (ct / 2 - 1 / x) / x ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  field_simp
  ring

/-- **The diagonal of `Φ₂` in closed form (normalform.tex prop:phi2diag), non-aliasing only.**
`Re (U⋆ Φ₂ U)_pp = −Re h₂_pp/24 − Σ_q |h₁_pq|² J(λ_p − λ_q)`. -/
theorem PhiOn_two_eigen_diag_closed {U : 𝕄} {lam : Fin d → ℝ} (hUU : star U * U = 1) (hUU' : U * star U = 1)
    (D : Set ℝ) (H : ℝ → 𝕄) (s : ℝ)
    (hHU : H s = U * diagonal (fun i ↦ (lam i : ℂ)) * star U)
    (hS : ∀ p q, cellSinc (lam p - lam q) ≠ 0) (hH1 : (derivWithin H D s).IsHermitian) (p : Fin d) :
    ((star U * PhiOn D H 2 s * U) p p).re =
      -(1 / 24 : ℝ) * ((star U * iteratedDerivWithin 2 H D s * U) p p).re -
        ∑ q : Fin d, ‖((star U * derivWithin H D s * U) p q : ℂ)‖ ^ 2 * phi2Kernel (lam p - lam q) := by
  rw [PhiOn_two_eigen_diag_re hUU hUU' D H s hHU hS hH1 p]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [show lam q - lam p = -(lam p - lam q) by ring, im_phi2KernelC_neg (hS p q)]

end RoundedClocksExt
