/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersInterval

/-!
# All orders: the first correction in closed form (Proposition `12`, first order)

Proposition `12` of `analysis/higher-order/allorders.tex`, the `Φ₁` claims:
`Φ₁ = i (S'/S)(ad_H) H' = -i [H, N(ad_H) H']` with `N(x) = (1 - (x/2) cot(x/2)) / x²`, `N(0) = 1/12`.

Functions of `ad_H` are `Killing.Resolution.fAd`; in the eigenbasis `H(s) = U D U⋆`
(`Killing.Resolution.ofUnitary`) `f(ad_H)` multiplies the `(p, q)` entry of `U⋆ Y U` by `f(λ_p - λ_q)` (`adFun`,
`adFun_eq_fAd`). The cell average is `S(ad_H)` with `S = cellSinc` (`cellAvg_eq_fAd`), its derivative is
`S'(x) = ∫ iτ e^{iτx} dτ` (`cellSinc'`, closed form `cellSinc'_of_ne_zero`), and

* `PhiOn_one_eq_fAd`: `Φ₁ = i (S'/S)(ad_H) H'` for any resolution of `H(s)`, and
  `PhiOn_one_eigen_entry`: `(U⋆ Φ₁ U)_{pq} = i (S'/S)(λ_p - λ_q) (U⋆ H' U)_{pq}` (derivatives within
  `D`, `H'(s) = derivWithin H D s`);
* `cellSinc'_div_cellSinc`: `S'(x)/S(x) = -x N(x)` for `|x| < 2π` (`Nfun`);
* `PhiOn_one_eq_commutator`: `Φ₁ = -i [H, N(ad_H) H']`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## The first moment of the cell and `S'` -/

/-- `∫_{-1/2}^{1/2} τ e^{iτx} dτ` (`= -i S'(x)`). -/
def cellTau (x : ℝ) : ℂ := ∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (τ : ℂ) * Complex.exp (I * τ * x)

/-- `S'(x) = ∫_{-1/2}^{1/2} iτ e^{iτx} dτ`, the derivative of `S(x) = ∫ e^{iτx} dτ`. -/
def cellSinc' (x : ℝ) : ℂ := I * cellTau x

theorem cellTau_zero : cellTau 0 = 0 := by
  unfold cellTau
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  rw [intervalIntegral.integral_ofReal, integral_id]
  norm_num

theorem cellSinc'_zero : cellSinc' 0 = 0 := by rw [cellSinc', cellTau_zero, mul_zero]

/-- `∫ τ e^{cτ} dτ` by parts. -/
theorem integral_mul_exp_mul_complex {c : ℂ} (hc : c ≠ 0) (a b : ℝ) :
    (∫ τ in a..b, (τ : ℂ) * Complex.exp (c * τ)) =
      ((b : ℂ) * Complex.exp (c * b) - (a : ℂ) * Complex.exp (c * a)) / c -
        (Complex.exp (c * b) - Complex.exp (c * a)) / c ^ 2 := by
  have hv : ∀ τ : ℝ, HasDerivAt (fun y : ℝ ↦ Complex.exp (c * y) / c) (Complex.exp (c * τ)) τ := by
    intro τ
    have h1 : HasDerivAt (fun w : ℂ ↦ Complex.exp (c * w)) (Complex.exp (c * τ) * (c * 1)) (τ : ℂ) :=
      (Complex.hasDerivAt_exp (c * τ)).comp (τ : ℂ) ((hasDerivAt_id (τ : ℂ)).const_mul c)
    have h2 := (h1.comp_ofReal).div_const c
    convert h2 using 1
    field_simp
  have hu : ∀ τ : ℝ, HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 τ := fun τ ↦ by
    simpa using (hasDerivAt_id τ).ofReal_comp
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
    (u := fun y : ℝ ↦ (y : ℂ)) (v := fun y : ℝ ↦ Complex.exp (c * y) / c) (u' := fun _ ↦ 1)
    (v' := fun y : ℝ ↦ Complex.exp (c * y)) (fun τ _ ↦ hu τ) (fun τ _ ↦ hv τ)
    (continuous_const.intervalIntegrable _ _)
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable
      _ _)
  rw [h]
  simp only [one_mul]
  rw [intervalIntegral.integral_div, integral_exp_mul_complex hc]
  field_simp

/-- `∫ τ e^{iτx} dτ = -i (cos(x/2)/x - 2 sin(x/2)/x²)` for `x ≠ 0`. -/
theorem cellTau_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    cellTau x = -I * ((Real.cos (x / 2) / x - 2 * Real.sin (x / 2) / x ^ 2 : ℝ) : ℂ) := by
  have hc : (I * x : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hx)
  have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx
  have h : cellTau x = ∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (τ : ℂ) * Complex.exp ((I * x) * τ) := by
    unfold cellTau
    exact intervalIntegral.integral_congr fun τ _ ↦ by ring_nf
  rw [h, integral_mul_exp_mul_complex hc]
  push_cast
  rw [show I * (x : ℂ) * (1 / 2) = (x : ℂ) / 2 * I by ring,
    show I * (x : ℂ) * (-1 / 2) = -((x : ℂ) / 2) * I by ring]
  have hcos' : Complex.cos ((x : ℂ) / 2) =
      (Complex.exp ((x : ℂ) / 2 * I) + Complex.exp (-((x : ℂ) / 2) * I)) / 2 := by
    linear_combination (Complex.two_cos ((x : ℂ) / 2)) / 2
  have hsin' : Complex.sin ((x : ℂ) / 2) =
      (Complex.exp (-((x : ℂ) / 2) * I) - Complex.exp ((x : ℂ) / 2 * I)) * I / 2 := by
    linear_combination (Complex.two_sin ((x : ℂ) / 2)) / 2
  rw [hcos', hsin']
  set E := Complex.exp ((x : ℂ) / 2 * I)
  set F := Complex.exp (-((x : ℂ) / 2) * I)
  rw [mul_pow, I_sq, div_mul_eq_div_div_swap, Complex.div_I]
  field_simp
  ring_nf
  simp only [I_sq]
  ring

/-- `S'(x) = cos(x/2)/x - 2 sin(x/2)/x²` for `x ≠ 0`. -/
theorem cellSinc'_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    cellSinc' x = ((Real.cos (x / 2) / x - 2 * Real.sin (x / 2) / x ^ 2 : ℝ) : ℂ) := by
  rw [cellSinc', cellTau_of_ne_zero hx, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]

/-- `N(x) = (1 - (x/2) cot(x/2)) / x²`, with `N(0) = 1/12` (the value by continuity). -/
def Nfun (x : ℝ) : ℝ :=
  if x = 0 then 1 / 12 else (1 - x / 2 * (Real.cos (x / 2) / Real.sin (x / 2))) / x ^ 2

theorem Nfun_zero : Nfun 0 = 1 / 12 := by simp [Nfun]

/-- `S'(x)/S(x) = -x N(x)` for `|x| < 2π` (both sides vanish at `x = 0`). -/
theorem cellSinc'_div_cellSinc {x : ℝ} (hx : |x| < 2 * π) :
    cellSinc' x / cellSinc x = -((x * Nfun x : ℝ) : ℂ) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [cellSinc'_zero, zero_div]
    simp
  · have hlt := abs_lt.mp hx
    have hsin : Real.sin (x / 2) ≠ 0 := by
      rw [Ne, Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)]
      intro h; apply hx0; linarith
    have hS : cellSinc x = ((2 * Real.sin (x / 2) / x : ℝ) : ℂ) := by
      rw [cellSinc_of_ne_zero hx0]
      push_cast
      rfl
    rw [cellSinc'_of_ne_zero hx0, hS, ← Complex.ofReal_div, Nfun, if_neg hx0, ← Complex.ofReal_neg]
    congr 1
    field_simp
    ring

/-! ## Functions of `ad_H` in the eigenbasis -/

/-- `f(ad_H) Y` read in an eigenbasis `H = U D U⋆`: the `(p, q)` entry of `U⋆ Y U` is multiplied by
`f(λ_p - λ_q)`. -/
def adFun (U : 𝕄) (lam : Fin d → ℝ) (f : ℝ → ℝ) (Y : 𝕄) : 𝕄 :=
  U * Matrix.of (fun p q ↦ ((f (lam p - lam q) : ℝ) : ℂ) * (star U * Y * U) p q) * star U

/-- `adFun` is `f(ad_H)` for the eigen-resolution `Killing.Resolution.ofUnitary`. -/
theorem adFun_eq_fAd {U : 𝕄} (hUU : star U * U = 1) (hUU' : U * star U = 1) (lam : Fin d → ℝ) (f : ℝ → ℝ)
    (Y : 𝕄) : adFun U lam f Y = (Killing.Resolution.ofUnitary hUU hUU' lam).fAd (fun x ↦ (f x : ℂ)) Y := by
  rw [adFun, Killing.Resolution.ofUnitary_fAd]

/-- Two matrices with the same entries in a unitary basis are equal. -/
theorem eq_of_conj_eq {U A B : 𝕄} (hUU' : U * star U = 1)
    (h : star U * A * U = star U * B * U) : A = B := by
  have e : ∀ X : 𝕄, U * (star U * X * U) * star U = X := fun X ↦ by
    simp only [mul_assoc, hUU', mul_one]; rw [← mul_assoc, hUU', one_mul]
  rw [← e A, h, e]

/-- `-i κ̂(ad_H) (-i ∫ τ Y_τ dτ) = i (S'/S)(ad_H) Y` for a resolution of `H` of width below `2π`. -/
theorem cellAvgInv_firstMoment_eq_fAd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Killing.Resolution (Fin d) ι) {H : 𝕄} (hR : R.H = H) (hw : ∀ p q, |R.μ p - R.μ q| < 2 * π) (Y : 𝕄) :
    (-I) • cellAvgInv H ((-I) • ∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (τ : ℂ) • conjH H Y τ) =
      R.fAd (fun x ↦ I * (cellSinc' x / cellSinc x)) Y := by
  rw [integral_smul_conjH_eq_fAd R hR Complex.continuous_ofReal, ← R.fAd_smul_fun, cellAvgInv_eq_fAd R hR hw,
    R.fAd_fAd, ← R.fAd_smul_fun]
  congr 1; funext x
  simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, cellSinc', cellTau]
  ring

/-! ## `Φ₁` -/

/-- `v₁(τ)` with `Φ₁ = 0`: `τ H'(s)`. -/
theorem vCoeffOn_one_trunc (D : Set ℝ) (H : ℝ → 𝕄) (s τ : ℝ) :
    vCoeffOn D H (truncPhiOn D H 1) 1 s τ = (τ : ℂ) • derivWithin H D s := by
  unfold vCoeffOn
  simp [truncPhiOn, iteratedDerivWithin_one]

/-- `c₁|_{Φ₁=0}(s) = -i ∫ τ e^{iτH(s)} H'(s) e^{-iτH(s)} dτ`. -/
theorem cellCoeffOn_one_trunc (D : Set ℝ) (H : ℝ → 𝕄) (s : ℝ) :
    cellCoeffOn D H (truncPhiOn D H 1) 1 s =
      (-I) • ∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (τ : ℂ) • conjH (H s) (derivWithin H D s) τ := by
  unfold cellCoeffOn
  rw [dysonOn_succ]
  refine congrArg (fun X : 𝕄 ↦ (-I) • X) (intervalIntegral.integral_congr fun τ _ ↦ ?_)
  rw [zero_add, Finset.sum_range_one, Nat.sub_zero, dysonOn_zero, mul_one, uCoeffOn,
    vCoeffOn_one_trunc, conjH_smul]

/-- `Φ₁ = i (S'/S)(ad_H) H'` for any resolution of `H(s)` with roots below `2π`. -/
theorem PhiOn_one_eq_fAd (D : Set ℝ) (H : ℝ → 𝕄) (s : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Killing.Resolution (Fin d) ι) (hR : R.H = H s) (hw : ∀ p q, |R.μ p - R.μ q| < 2 * π) :
    PhiOn D H 1 s = R.fAd (fun x ↦ I * (cellSinc' x / cellSinc x)) (derivWithin H D s) := by
  rw [PhiOn_succ, cellCoeffOn_one_trunc]
  exact cellAvgInv_firstMoment_eq_fAd R hR hw _

/-- **Proposition `12`, first order, in the eigenbasis.** `Φ₁ = i (S'/S)(ad_H) H'`: in an eigenbasis
`H(s) = U D U⋆` with eigenvalue differences below `2π`,
`(U⋆ Φ₁(s) U)_{pq} = i S'(λ_p - λ_q)/S(λ_p - λ_q) (U⋆ H'(s) U)_{pq}`. -/
theorem PhiOn_one_eigen_entry (D : Set ℝ) (H : ℝ → 𝕄) (s : ℝ) {U : 𝕄} {lam : Fin d → ℝ}
    (hUU : star U * U = 1) (hUU' : U * star U = 1)
    (hHU : H s = U * diagonal (fun i ↦ (lam i : ℂ)) * star U)
    (hwidth : ∀ p q, |lam p - lam q| < 2 * π) (p q : Fin d) :
    (star U * PhiOn D H 1 s * U) p q =
      I * (cellSinc' (lam p - lam q) / cellSinc (lam p - lam q)) *
        (star U * derivWithin H D s * U) p q := by
  rw [PhiOn_one_eq_fAd D H s _ (Killing.Resolution.ofUnitary_H hUU hUU' _ hHU) hwidth,
    Killing.Resolution.ofUnitary_fAd_entry]

/-- **Proposition `12`, first order, commutator form.** `Φ₁ = -i [H, N(ad_H) H']` with
`N(x) = (1 - (x/2) cot(x/2))/x²`, in an eigenbasis `H(s) = U D U⋆` of width below `2π`. -/
theorem PhiOn_one_eq_commutator (D : Set ℝ) (H : ℝ → 𝕄) (s : ℝ) {U : 𝕄} {lam : Fin d → ℝ}
    (hUU : star U * U = 1) (hUU' : U * star U = 1)
    (hHU : H s = U * diagonal (fun i ↦ (lam i : ℂ)) * star U)
    (hwidth : ∀ p q, |lam p - lam q| < 2 * π) :
    PhiOn D H 1 s = (-I) • (H s * adFun U lam Nfun (derivWithin H D s) -
      adFun U lam Nfun (derivWithin H D s) * H s) := by
  set R := Killing.Resolution.ofUnitary hUU hUU' lam
  have hR : R.H = H s := Killing.Resolution.ofUnitary_H hUU hUU' _ hHU
  have hw : ∀ p q, |R.μ p - R.μ q| < 2 * π := hwidth
  rw [PhiOn_one_eq_fAd D H s R hR hw, adFun_eq_fAd hUU hUU', ← hR, ← R.fAd_id, R.fAd_fAd, ← R.fAd_smul_fun]
  refine R.fAd_congr fun p q _ ↦ ?_
  simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, cellSinc'_div_cellSinc (hw p q)]
  push_cast
  ring

end RoundedClocksExt
