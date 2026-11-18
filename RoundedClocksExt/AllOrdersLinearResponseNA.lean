/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersLinearAll
public import RoundedClocksExt.AllOrdersNormalForm
public import RoundedClocksExt.AllOrdersLinearExplicit

/-!
# Target G2: the first-order kernels near a constant Hamiltonian, under non-aliasing, in closed form

`linear-identity.tex`, Proposition `prop:twostate`, first-order part. Around a constant `H₀ = U diag(λ) U⋆`,
the derivative in `δ` at `δ = 0` of the correction `Φₙ[H₀ + δh]` is the multiplier `c_n(λ_p − λ_q)`
(`linCoeff n`) on the `(p, q)` entry of `h⁽ⁿ⁾` in the eigenbasis (`linear_response`, AllOrdersLinearAll.lean).
That file assumed the width bound `|λ_p − λ_q| < 2π`. This file

* removes the width bound: everything holds under non-aliasing only, `S(λ_p − λ_q) ≠ 0` for all `p, q`
  (`linear_response_of_ne`);
* identifies the multipliers with the generating function of the paper,
  `Σ_n c_n(x) ξⁿ = C(x, ξ) = (E(x, 0) + S(x) ξ) / E(x, ξ)`, `E(x, ξ) = e^{ix/2} e^{ξ/2} − e^{−ix/2} e^{−ξ/2}`,
  in coefficient form `Σ_{j ≤ n} E_j(x) c_{n−j}(x) = δ_{n,0} E_0(x) + δ_{n,1} S(x)` with
  `E_j(x) = (e^{ix/2} (1/2)^j − e^{−ix/2} (−1/2)^j) / j!` (`cellStep_linCoeff`);
* gives the explicit linear step: if `sin(x/2) ≠ 0`, `c_n = (δ_{n,1} S − Σ_{j=1}^{n} E_j c_{n−j}) / (2i sin(x/2))`
  (`linCoeff_eq_div`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

/-! ## The scalar layer under `S(x) ≠ 0` -/

theorem kappaHat_mul_cellSinc_eventually_of_ne {x : ℝ} (hx : cellSinc x ≠ 0) :
    (fun y ↦ kappaHat y * cellSinc y) =ᶠ[𝓝 x] fun _ ↦ (1 : ℂ) := by
  filter_upwards [contDiff_cellSinc.continuous.continuousAt.eventually_ne hx] with y hy
  exact inv_mul_cancel₀ hy

theorem contDiffAt_kappaHat_of_ne {x : ℝ} (hx : cellSinc x ≠ 0) : ContDiffAt ℝ ∞ kappaHat x :=
  contDiff_cellSinc.contDiffAt.inv hx

theorem sum_kappaHat_cellSincD_of_ne {x : ℝ} (hx : cellSinc x ≠ 0) (N : ℕ) :
    ∑ l ∈ Finset.range (N + 2), iteratedDeriv l kappaHat x / l.factorial *
      (cellSincD (N + 1 - l) x / (N + 1 - l).factorial) = 0 := by
  have h1 : iteratedDeriv (N + 1) (fun y ↦ kappaHat y * cellSinc y) x = 0 := by
    rw [(kappaHat_mul_cellSinc_eventually_of_ne hx).iteratedDeriv_eq, iteratedDeriv_const]
    simp
  rw [iteratedDeriv_fun_mul ((contDiffAt_kappaHat_of_ne hx).of_le (natCast_le_infty _))
    (contDiff_cellSinc.contDiffAt.of_le (natCast_le_infty _))] at h1
  simp_rw [iteratedDeriv_cellSinc] at h1
  have hfac : ∀ i ∈ Finset.range (N + 2),
      (((N + 1).choose i : ℕ) : ℂ) * iteratedDeriv i kappaHat x * cellSincD (N + 1 - i) x =
        ((N + 1).factorial : ℂ) * (iteratedDeriv i kappaHat x / i.factorial *
          (cellSincD (N + 1 - i) x / (N + 1 - i).factorial)) := by
    intro i hi
    have hi' : i ≤ N + 1 := by have := Finset.mem_range.mp hi; omega
    have hc : ((((N + 1).choose i : ℕ) : ℂ) * (i.factorial : ℂ)) * ((N + 1 - i).factorial : ℂ) =
        ((N + 1).factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
    rw [← hc]
    have h2 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
    have h3 : ((N + 1 - i).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    field_simp
  rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum] at h1
  exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast Nat.factorial_ne_zero _)

theorem linCoeff_zero_of_ne {x : ℝ} (hx : cellSinc x ≠ 0) : linCoeff 0 x = 1 := by
  simp [linCoeff, kappaHat, inv_mul_cancel₀ hx]

theorem linCoeff_succ_of_ne {x : ℝ} (hx : cellSinc x ≠ 0) (n : ℕ) :
    linCoeff (n + 1) x = -(cellSinc x)⁻¹ * ∑ l ∈ Finset.range (n + 1),
      (-I) ^ (n + 1 - l) * cellSincD (n + 1 - l) x / (n + 1 - l).factorial * linCoeff l x := by
  have hL := sum_kappaHat_cellSincD_of_ne hx n
  rw [Finset.sum_range_succ, Nat.sub_self, cellSincD_zero, Nat.factorial_zero] at hL
  have hterm : ∀ l ∈ Finset.range (n + 1),
      (-I) ^ (n + 1 - l) * cellSincD (n + 1 - l) x / (n + 1 - l).factorial * linCoeff l x =
        ((-I) ^ (n + 1) * cellSinc x) * (iteratedDeriv l kappaHat x / l.factorial *
          (cellSincD (n + 1 - l) x / (n + 1 - l).factorial)) := by
    intro l hl
    have hl' : l ≤ n + 1 := by have := Finset.mem_range.mp hl; omega
    have hpow : (-I) ^ (n + 1 - l) * (-I) ^ l = (-I) ^ (n + 1) := by
      rw [← pow_add, Nat.sub_add_cancel hl']
    unfold linCoeff
    rw [← hpow]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hL' : ∑ l ∈ Finset.range (n + 1), iteratedDeriv l kappaHat x / l.factorial *
      (cellSincD (n + 1 - l) x / (n + 1 - l).factorial) =
      -(iteratedDeriv (n + 1) kappaHat x / (n + 1).factorial * (cellSinc x / 1)) := by
    linear_combination hL
  rw [hL']
  unfold linCoeff
  field_simp

/-! ## The generating function `C(x, ξ) = (E(x, 0) + S(x) ξ) / E(x, ξ)` -/

/-- The cell moments `a_k(x) = ∫_{-1/2}^{1/2} σ^k/k! e^{iσx} dσ`, the Taylor coefficients of `ξ ↦ S(x − iξ)`. -/
def cellMom (k : ℕ) (x : ℝ) : ℂ :=
  ∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ((σ ^ k / k.factorial : ℝ) : ℂ) * Complex.exp (I * σ * x)

/-- The Taylor coefficients of the symbol `E(x, ξ) = e^{ix/2} e^{ξ/2} − e^{−ix/2} e^{−ξ/2}` of the leading
operator: `E_j(x) = (e^{ix/2} (1/2)^j − e^{−ix/2} (−1/2)^j) / j!`. `E_0(x) = 2i sin(x/2)`. -/
def cellStep (j : ℕ) (x : ℝ) : ℂ :=
  (Complex.exp (I * ((1 / 2 : ℝ) : ℂ) * x) * ((1 / 2 : ℝ) : ℂ) ^ j
    - Complex.exp (I * ((-1 / 2 : ℝ) : ℂ) * x) * ((-1 / 2 : ℝ) : ℂ) ^ j) / j.factorial

theorem cellStep_zero (x : ℝ) : cellStep 0 x = 2 * I * (Real.sin (x / 2) : ℂ) := by
  rw [cellStep, pow_zero, pow_zero, mul_one, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
    exp_half_sub_exp_neg_half]

theorem cellMom_zero (x : ℝ) : cellMom 0 x = cellSinc x := by
  simp [cellMom, cellSinc]

/-- `(ix + ξ) S(x − iξ) = E(x, ξ)` coefficientwise: `E_j = ix a_j + a_{j−1}` (fundamental theorem of calculus
for `σ ↦ σ^j/j! e^{iσx}`). -/
theorem cellStep_eq_mom (j : ℕ) (x : ℝ) :
    cellStep j x = I * x * cellMom j x + (if j = 0 then 0 else cellMom (j - 1) x) := by
  set F : ℝ → ℂ := fun σ ↦ ((σ ^ j / j.factorial : ℝ) : ℂ) * Complex.exp (I * σ * x) with hF
  set F' : ℝ → ℂ := fun σ ↦ I * x * (((σ ^ j / j.factorial : ℝ) : ℂ) * Complex.exp (I * σ * x)) +
    (if j = 0 then 0 else ((σ ^ (j - 1) / (j - 1).factorial : ℝ) : ℂ) * Complex.exp (I * σ * x)) with hF'
  have hderiv : ∀ σ, HasDerivAt F (F' σ) σ := by
    intro σ
    have he : HasDerivAt (fun σ : ℝ ↦ Complex.exp (I * σ * x)) (Complex.exp (I * σ * x) * (I * x)) σ := by
      have h1 : HasDerivAt (fun σ : ℝ ↦ I * (σ : ℂ) * x) (I * x) σ := by
        simpa using ((hasDerivAt_id σ).ofReal_comp.const_mul I).mul_const (x : ℂ)
      exact h1.cexp
    rcases j with _ | j
    · have : F = fun σ : ℝ ↦ Complex.exp (I * (σ : ℂ) * x) := by funext σ; simp [hF]
      rw [this]
      convert he using 1
      simp [hF']
      ring
    · have hp : HasDerivAt (fun σ : ℝ ↦ ((σ ^ (j + 1) / (j + 1).factorial : ℝ) : ℂ))
          (((σ ^ j / j.factorial : ℝ) : ℂ)) σ := by
        have h0 := ((hasDerivAt_pow (j + 1) σ).div_const ((j + 1).factorial : ℝ)).ofReal_comp
        convert h0 using 1
        rw [Nat.factorial_succ]
        push_cast
        have : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
        field_simp
      convert hp.mul he using 1
      simp only [hF', if_neg (Nat.succ_ne_zero j), Nat.add_sub_cancel]
      ring
  have hcont : Continuous F' := by
    rw [hF']
    split_ifs <;> fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (fun σ _ ↦ hderiv σ) (hcont.intervalIntegrable _ _)
  have hint : (∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), F' σ) =
      I * x * cellMom j x + (if j = 0 then 0 else cellMom (j - 1) x) := by
    rw [hF', intervalIntegral.integral_add, intervalIntegral.integral_const_mul]
    · split_ifs <;> simp [cellMom]
    · exact (by fun_prop : Continuous fun σ : ℝ ↦
        I * x * (((σ ^ j / j.factorial : ℝ) : ℂ) * Complex.exp (I * σ * x))).intervalIntegrable _ _
    · split_ifs
      · exact intervalIntegrable_const
      · exact (by fun_prop : Continuous fun σ : ℝ ↦
          ((σ ^ (j - 1) / (j - 1).factorial : ℝ) : ℂ) * Complex.exp (I * σ * x)).intervalIntegrable _ _
  rw [← hint, hFTC, hF, cellStep]
  push_cast
  ring_nf

/-- The recursion of the multipliers, `S(x − iξ) C(x, ξ) = S(x)`: `Σ_{l ≤ n} a_{n−l} c_l = δ_{n,0} S`. -/
theorem cellMom_linCoeff {x : ℝ} (hx : cellSinc x ≠ 0) (n : ℕ) :
    ∑ l ∈ Finset.range (n + 1), cellMom (n - l) x * linCoeff l x = if n = 0 then cellSinc x else 0 := by
  have hmom : ∀ k, cellMom k x = (-I) ^ k * cellSincD k x / k.factorial := fun k ↦ by
    rw [cellMom, integral_pow_div_factorial_mul_exp]; ring
  rcases n with _ | n
  · simp [cellMom_zero, linCoeff_zero_of_ne hx]
  · rw [if_neg (Nat.succ_ne_zero n), Finset.sum_range_succ, Nat.sub_self, cellMom_zero,
      linCoeff_succ_of_ne hx n]
    simp_rw [hmom]
    field_simp
    ring

/-- **The generating function of the first-order kernels (`prop:twostate`, first order).** Under `S(x) ≠ 0`,
`E(x, ξ) C(x, ξ) = E(x, 0) + S(x) ξ` coefficientwise, where `C(x, ξ) = Σ_n c_n(x) ξⁿ`, `c_n = linCoeff n` is the
multiplier of `d/dδ|₀ Φₙ[H₀ + δh]` (`linear_response_of_ne`) and `E_j = cellStep j`. -/
theorem cellStep_linCoeff {x : ℝ} (hx : cellSinc x ≠ 0) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), cellStep j x * linCoeff (n - j) x =
      (if n = 0 then cellStep 0 x else 0) + (if n = 1 then cellSinc x else 0) := by
  simp_rw [cellStep_eq_mom, add_mul, Finset.sum_add_distrib]
  have h1 : ∑ j ∈ Finset.range (n + 1), I * x * cellMom j x * linCoeff (n - j) x =
      I * x * (if n = 0 then cellSinc x else 0) := by
    rw [← cellMom_linCoeff hx n, Finset.mul_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have := Finset.mem_range.mp hj
    rw [show n - (n + 1 - 1 - j) = j by omega, show n + 1 - 1 - j = n - j by omega]
    ring
  have h2 : ∑ j ∈ Finset.range (n + 1), (if j = 0 then 0 else cellMom (j - 1) x) * linCoeff (n - j) x =
      if n = 1 then cellSinc x else 0 := by
    rw [Finset.sum_range_succ', if_pos rfl, zero_mul, add_zero]
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    rcases n with _ | n
    · simp
    · have h := cellMom_linCoeff hx n
      rw [← Finset.sum_range_reflect] at h
      rw [show (if n + 1 = 1 then cellSinc x else 0) = (if n = 0 then cellSinc x else 0) by simp, ← h]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have := Finset.mem_range.mp hj
      rw [show n + 1 - (j + 1) = n - j by omega, show n - (n + 1 - 1 - j) = j by omega,
        show n + 1 - 1 - j = n - j by omega]
  rw [h1, h2, cellMom_zero]
  split_ifs <;> simp

/-- **The explicit linear step.** If `sin(x/2) ≠ 0` (a transition, non-aliased), the multipliers are
determined one order at a time by division by the leading symbol `E_0 = 2i sin(x/2)`:
`c_n = (δ_{n,1} S(x) − Σ_{j=1}^{n} E_j(x) c_{n−j}(x)) / (2i sin(x/2))` for `n ≥ 1`. -/
theorem linCoeff_eq_div {x : ℝ} (hsin : Real.sin (x / 2) ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    linCoeff n x = ((if n = 1 then cellSinc x else 0)
      - ∑ j ∈ Finset.Icc 1 n, cellStep j x * linCoeff (n - j) x) / (2 * I * (Real.sin (x / 2) : ℂ)) := by
  have hx : cellSinc x ≠ 0 := by
    intro h0
    obtain ⟨k, hk, hxk⟩ := (cellSinc_eq_zero_iff x).mp h0
    apply hsin
    rw [hxk, show 2 * π * (k : ℝ) / 2 = (k : ℝ) * π by ring]
    exact Real.sin_int_mul_pi k
  have hne : (2 * I * (Real.sin (x / 2) : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (by exact_mod_cast hsin)
  have h := cellStep_linCoeff hx n
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), Nat.sub_zero, cellStep_zero,
    if_neg (by omega), zero_add] at h
  rw [eq_div_iff hne, show Finset.Icc 1 n = Finset.Ico 1 (n + 1) by ext; simp]
  linear_combination h

/-! ## Linear response under non-aliasing -/

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The closed form of the linearized recursion under non-aliasing: `g_n = c_n(ad_{H₀}) h⁽ⁿ⁾`, `n ≥ 1`. -/
theorem linRec_eq_adFunC_of_ne (H₀ : 𝕄) {U : 𝕄} {lam : Fin d → ℝ} (hUU : star U * U = 1)
    (hUU' : U * star U = 1) (hHU : H₀ = U * diagonal (fun i ↦ (lam i : ℂ)) * star U)
    (hS : ∀ p q, cellSinc (lam p - lam q) ≠ 0) {h : ℝ → 𝕄} (hh : ContDiff ℝ ∞ h) :
    ∀ n, 1 ≤ n → linRec H₀ h n = fun s ↦ adFunC U lam (linCoeff n) (iteratedDeriv n h s) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hIH : ∀ l, 1 ≤ l → l ≤ n →
        linRec H₀ h l = fun s ↦ adFunC U lam (linCoeff l) (iteratedDeriv l h s) :=
      fun l hl1 hl2 ↦ ih l (by omega) hl1
    funext s
    rw [linRec_succ]
    have hv : ∀ σ, conjH H₀ (vCoeff h (truncLinRec H₀ h (n + 1)) (n + 1) s σ) σ =
        ((σ ^ (n + 1) / (n + 1).factorial : ℝ) : ℂ) • conjH H₀ (iteratedDeriv (n + 1) h s) σ +
          ∑ l ∈ Finset.Icc 1 n, ((σ ^ (n + 1 - l) / (n + 1 - l).factorial : ℝ) : ℂ) •
            conjH H₀ (adFunC U lam (linCoeff l) (iteratedDeriv (n + 1) h s)) σ := by
      intro σ
      rw [vCoeff_truncLinRec H₀ U lam hh hIH s σ, conjH_add, conjH_smul, conjH_sum']
      simp_rw [conjH_smul]
    have hI : (∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        conjH H₀ (vCoeff h (truncLinRec H₀ h (n + 1)) (n + 1) s σ) σ) =
        avgW H₀ (fun σ ↦ ((σ ^ (n + 1) / (n + 1).factorial : ℝ) : ℂ)) (iteratedDeriv (n + 1) h s) +
          ∑ l ∈ Finset.Icc 1 n, avgW H₀ (fun σ ↦ ((σ ^ (n + 1 - l) / (n + 1 - l).factorial : ℝ) : ℂ))
            (adFunC U lam (linCoeff l) (iteratedDeriv (n + 1) h s)) := by
      rw [intervalIntegral.integral_congr (fun σ _ ↦ hv σ)]
      rw [intervalIntegral.integral_add
        (((continuous_powWeight _).smul (continuous_conjH H₀ _)).intervalIntegrable _ _)
        ((continuous_finset_sum _ fun l _ ↦
          (continuous_powWeight _).smul (continuous_conjH H₀ _)).intervalIntegrable _ _),
        intervalIntegral.integral_finset_sum fun l _ ↦
          ((continuous_powWeight _).smul (continuous_conjH H₀ _)).intervalIntegrable _ _]
      rfl
    rw [hI]
    set R := Killing.Resolution.ofUnitary hUU hUU' lam with hRdef
    have hR : R.H = H₀ := Killing.Resolution.ofUnitary_H hUU hUU' _ hHU
    simp_rw [avgW, integral_smul_conjH_eq_fAd R hR (continuous_powWeight _), integral_pow_div_factorial_mul_exp,
      adFunC_eq_fAd hUU hUU', ← hRdef, R.fAd_fAd]
    rw [← R.fAd_sum_fun, ← R.fAd_add_fun, ← R.fAd_smul_fun, cellAvgInv_eq_fAd_of_ne R hR hS, R.fAd_fAd,
      ← R.fAd_smul_fun]
    refine R.fAd_congr fun p q _ ↦ ?_
    have hx : cellSinc (R.μ p - R.μ q) ≠ 0 := hS p q
    simp only [Pi.smul_apply, Pi.mul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul]
    rw [linCoeff_succ_of_ne hx, Finset.sum_range_succ', sum_Icc_one, linCoeff_zero_of_ne hx, Nat.sub_zero,
      show ∀ a b : ℂ, -I * (a * (-I * b)) = -(a * b) from fun a b ↦ by linear_combination (a * b) * I_sq]
    simp only [div_mul_eq_mul_div]
    ring

/-- **Linear response at every order, non-aliasing only (no width bound).** For `H₀ = U diag(λ) U⋆` with
`S(λ_p − λ_q) ≠ 0` for all `p, q` (equivalently no `λ_p − λ_q ∈ 2πℤ ∖ {0}`) and `h` smooth: for every `n ≥ 1`
and every `s`, `d/dδ|₀ Φₙ[H₀ + δh](s) = c_n(ad_{H₀}) h⁽ⁿ⁾(s)`, the multiplier `c_n = linCoeff n` acting on the
`(p, q)` entry in the eigenbasis as multiplication by `c_n(λ_p − λ_q)`; the `c_n` are the coefficients of
`C(x, ξ) = (E(x, 0) + S(x) ξ) / E(x, ξ)` (`cellStep_linCoeff`). -/
theorem linear_response_of_ne (H₀ : 𝕄) {U : 𝕄} {lam : Fin d → ℝ} (hUU : star U * U = 1)
    (hUU' : U * star U = 1) (hHU : H₀ = U * diagonal (fun i ↦ (lam i : ℂ)) * star U)
    (hS : ∀ p q, cellSinc (lam p - lam q) ≠ 0) {h : ℝ → 𝕄} (hh : ContDiff ℝ ∞ h) {n : ℕ}
    (hn : 1 ≤ n) (s : ℝ) :
    HasDerivAt (fun δ : ℝ ↦ Phi (linFam H₀ h δ) n s)
      (adFunC U lam (linCoeff n) (iteratedDeriv n h s)) 0 := by
  have hunit : IsUnit (cellAvgL H₀) :=
    isUnit_cellAvgL_of_cellSinc_ne (Killing.Resolution.ofUnitary hUU hUU' lam)
      (Killing.Resolution.ofUnitary_H hUU hUU' _ hHU) hS
  have := linear_response_linRec H₀ hunit hh n s
  rwa [linRec_eq_adFunC_of_ne H₀ hUU hUU' hHU hS hh n hn] at this

end RoundedClocksExt
