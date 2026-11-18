/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import UnitaryProducts.PaperProof.IntegralCell
public import UnitaryProducts.PaperProof.GeneralSeries
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import UnitaryProducts.Killing.Roots

/-!
# All orders: the formal cell condition and the explicit corrections

Formalization of `analysis/higher-order/allorders.tex`, Definition 1 and the formal part of
Theorem 1 (Lemma `solv`): at every sample `s`, the corrections `Φ₁, Φ₂, …` are defined by the
recursion of the note, and with them every `ε`-coefficient of the interaction-picture cell
propagator vanishes.

## The objects

At a fixed sample `s`, with `H(s)` Hermitian, the corrected Hamiltonian
`K̃ = H + Σ εⁿ Φₙ` expands as `K̃(s + ετ) - H(s) = Σ_{m ≥ 1} εᵐ vₘ(τ)`, where
`vₘ(τ) = τᵐ/m! H⁽ᵐ⁾(s) + Σ_{l=1}^{m} τ^{m-l}/(m-l)! Φₗ^{(m-l)}(s)` (`vCoeff`), and
`uₘ(τ) = e^{iτH(s)} vₘ(τ) e^{-iτH(s)}` (`uCoeff`). The interaction-picture cell propagator of the
generator `-i Σ εᵐ uₘ` is, as a formal power series in `ε`, `Σ ε^q U_q(τ)` with the **Dyson
coefficients** `U₀ = 1`, `U_q(τ) = -i ∫_{-1/2}^{τ} Σ_{m=1}^{q} uₘ(σ) U_{q-m}(σ) dσ` (`dyson`), and the
`ε^q` coefficient of the cell mismatch is `c_q(s) = U_q(1/2)` (`cellCoeff`).

`Φₙ` enters `c_n` only through `-i S(ad_H) Φₙ`, where `S(ad_H) Y = ∫_{-1/2}^{1/2} e^{iτH} Y e^{-iτH} dτ`
(`cellAvg`), and `S(ad_H)` is invertible when the eigenvalue differences of `H` are below `2π`
(its entrywise multiplier in the eigenbasis is `sin(x/2)/(x/2)`). The inverse `κ̂(ad_H) = S(ad_H)⁻¹` is
`cellAvgInv`. The corrections are then defined by the note's recursion (eq:rec),

  `Φₙ = -κ̂(ad_H) Ωₙ|_{Φₙ = 0} = -i κ̂(ad_H) cₙ|_{Φₙ = 0}`  (`Phi`),

where the two forms agree because, once `c₁ = ⋯ = c_{n-1} = 0`, the formal identity
`1 + Σ ε^q c_q = exp(-i Σ εⁿ Ωₙ)` gives `cₙ = -iΩₙ` (the Magnus series is not formalized; the
Dyson form is taken as the definition).

## The results

* `cellCoeff_Phi_eq_zero`: with `Φₙ = Phi H n`, `c_q(s) = 0` for every `q ≥ 1` and every `s`
  (the formal cell condition at all orders).
* `Phi_unique`, `Phi_unique_all`: any other family with vanishing cell coefficients through order `K`
  agrees with `Phi H` through order `K` (injectivity of `S(ad_H)`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## The conjugation and the cell average `S(ad_H)` -/

/-- `X_τ = e^{iτH} X e^{-iτH}`. -/
def conjH (H X : 𝕄) (τ : ℝ) : 𝕄 := evol H (-τ) * X * evol H τ

theorem conjH_add (H X Y : 𝕄) (τ : ℝ) : conjH H (X + Y) τ = conjH H X τ + conjH H Y τ := by
  simp [conjH, mul_add, add_mul]

theorem conjH_smul (H : 𝕄) (c : ℂ) (X : 𝕄) (τ : ℝ) : conjH H (c • X) τ = c • conjH H X τ := by
  simp [conjH]

theorem conjH_real_smul (H : 𝕄) (c : ℝ) (X : 𝕄) (τ : ℝ) :
    conjH H (c • X) τ = c • conjH H X τ := by
  simp [conjH]

theorem conjH_zero (H : 𝕄) (τ : ℝ) : conjH H 0 τ = 0 := by simp [conjH]

theorem continuous_evol' (G : 𝕄) : Continuous (evol G) :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_evol G u).continuousAt

theorem continuous_conjH (H X : 𝕄) : Continuous (conjH H X) :=
  (((continuous_evol' H).comp continuous_neg).mul continuous_const).mul (continuous_evol' H)

/-- `S(ad_H) Y = ∫_{-1/2}^{1/2} e^{iτH} Y e^{-iτH} dτ`, the cell average in the frame of `H`. -/
def cellAvg (H Y : 𝕄) : 𝕄 := ∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), conjH H Y τ

/-- `S(ad_H)` as a continuous (real-)linear map. (Real linearity suffices for the inverse; complex
homogeneity is `cellAvgL_smul`.) -/
def cellAvgL (H : 𝕄) : 𝕄 →L[ℝ] 𝕄 :=
  LinearMap.toContinuousLinearMap
    { toFun := cellAvg H
      map_add' := fun X Y ↦ by
        simp only [cellAvg]
        rw [← intervalIntegral.integral_add ((continuous_conjH H X).intervalIntegrable _ _)
          ((continuous_conjH H Y).intervalIntegrable _ _)]
        exact intervalIntegral.integral_congr fun τ _ ↦ conjH_add H X Y τ
      map_smul' := fun c X ↦ by
        simp only [cellAvg, RingHom.id_apply]
        rw [← intervalIntegral.integral_smul]
        exact intervalIntegral.integral_congr fun τ _ ↦ conjH_real_smul H c X τ }

theorem cellAvgL_apply (H Y : 𝕄) : cellAvgL H Y = cellAvg H Y := by
  first | rfl | simp [cellAvgL]

theorem cellAvg_smul (H : 𝕄) (c : ℂ) (Y : 𝕄) : cellAvg H (c • Y) = c • cellAvg H Y := by
  simp only [cellAvg]
  rw [← intervalIntegral.integral_smul]
  exact intervalIntegral.integral_congr fun τ _ ↦ conjH_smul H c Y τ

theorem cellAvgL_smul (H : 𝕄) (c : ℂ) (Y : 𝕄) : cellAvgL H (c • Y) = c • cellAvgL H Y := by
  rw [cellAvgL_apply, cellAvgL_apply, cellAvg_smul]

/-- `κ̂(ad_H) = S(ad_H)⁻¹`, the inverse cell average (`Ring.inverse`; the inverse is genuine when
the eigenvalue differences of `H` are below `2π`, `isUnit_cellAvgL_of_hermitian`). -/
def cellAvgInv (H : 𝕄) : 𝕄 →L[ℝ] 𝕄 := Ring.inverse (cellAvgL H)

theorem cellAvgL_cellAvgInv {H : 𝕄} (h : IsUnit (cellAvgL H)) (Y : 𝕄) :
    cellAvgL H (cellAvgInv H Y) = Y := by
  have := congrArg (fun L : 𝕄 →L[ℝ] 𝕄 ↦ L Y) (Ring.mul_inverse_cancel _ h)
  simpa [cellAvgInv] using this

theorem cellAvgInv_cellAvgL {H : 𝕄} (h : IsUnit (cellAvgL H)) (Y : 𝕄) :
    cellAvgInv H (cellAvgL H Y) = Y := by
  have := congrArg (fun L : 𝕄 →L[ℝ] 𝕄 ↦ L Y) (Ring.inverse_mul_cancel _ h)
  simpa [cellAvgInv] using this

theorem cellAvgInv_smul {H : 𝕄} (h : IsUnit (cellAvgL H)) (c : ℂ) (Y : 𝕄) :
    cellAvgInv H (c • Y) = c • cellAvgInv H Y := by
  conv_lhs => rw [← cellAvgL_cellAvgInv h Y]
  rw [← cellAvgL_smul, cellAvgInv_cellAvgL h]

/-! ## The scalar multiplier `sin(x/2)/(x/2)` -/

/-- `∫_{-1/2}^{1/2} e^{iτx} dτ`, the entrywise multiplier of `S(ad_H)` in an eigenbasis. -/
def cellSinc (x : ℝ) : ℂ := ∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Complex.exp (I * τ * x)

theorem cellSinc_zero : cellSinc 0 = 1 := by
  norm_num [cellSinc, intervalIntegral.integral_const]

theorem cellSinc_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    cellSinc x = 2 * Complex.sin ((x : ℂ) / 2) / x := by
  have hc : (I * x : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hx)
  have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx
  have h : cellSinc x = ∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Complex.exp ((I * x) * τ) := by
    unfold cellSinc
    exact intervalIntegral.integral_congr fun τ _ ↦ by ring_nf
  rw [h, integral_exp_mul_complex hc]
  push_cast
  rw [show I * (x : ℂ) * (1 / 2) = (x : ℂ) / 2 * I by ring,
    show I * (x : ℂ) * (-1 / 2) = -((x : ℂ) / 2) * I by ring]
  rw [div_eq_div_iff hc hxC]
  have hs := Complex.two_sin ((x : ℂ) / 2)
  linear_combination (-(I * (x : ℂ))) * hs +
    ((Complex.exp ((x : ℂ) / 2 * I) - Complex.exp (-((x : ℂ) / 2) * I)) * (x : ℂ)) * Complex.I_sq

theorem cellSinc_ne_zero {x : ℝ} (hx : |x| < 2 * π) : cellSinc x ≠ 0 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [cellSinc_zero]; exact one_ne_zero
  · rw [cellSinc_of_ne_zero hx0]
    have hlt := abs_lt.mp hx
    have hreal : Real.sin (x / 2) ≠ 0 := by
      rw [Ne, Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)]
      intro h; apply hx0; linarith
    have hsin : Complex.sin ((x : ℂ) / 2) ≠ 0 := by
      have : Complex.sin ((x : ℂ) / 2) = ((Real.sin (x / 2) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sin]; push_cast; rfl
      rw [this]
      exact ofReal_ne_zero.mpr hreal
    exact div_ne_zero (mul_ne_zero two_ne_zero hsin) (ofReal_ne_zero.mpr hx0)

/-! ## `conjH`, `S(ad_H)` and `κ̂(ad_H)` in the adjoint functional calculus

Every multiplier below is `f(ad_H) = Killing.Resolution.fAd f` for a resolution `R` of `H` (`R.H = H`):
`e^{iτH} · e^{-iτH} = e^{iτ ad_H}` (`conjH_eq_fAd`), weighted cell averages are `(∫ w e^{iτ·})(ad_H)`
(`integral_smul_conjH_eq_fAd`), `S(ad_H) = cellSinc(ad_H)` and, at width below `2π`, `κ̂(ad_H) = (1/S)(ad_H)`
(`cellAvgInv_eq_fAd`). An eigenbasis `H = U D U⋆` is the resolution `Killing.Resolution.ofUnitary` by
`P_p = U E_pp U⋆`. -/

/-- `e^{iτH} Y e^{-iτH} = e^{iτ ad_H} Y`. -/
theorem conjH_eq_fAd {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Killing.Resolution (Fin d) ι) {H : 𝕄}
    (hR : R.H = H) (Y : 𝕄) (τ : ℝ) : conjH H Y τ = R.fAd (fun x ↦ Complex.exp (I * τ * x)) Y := by
  have e : ∀ u : ℝ, evol H u = NormedSpace.exp ((-(I * u)) • H) := fun u ↦ by
    rw [evol, ← Complex.coe_smul, smul_smul]; congr 2; ring
  rw [← R.conj_exp_eq_fAd, hR, conjH, e, e, Complex.ofReal_neg, mul_neg, neg_neg]

/-- `∫ w(τ) e^{iτH} Y e^{-iτH} dτ = (∫ w(τ) e^{iτ·} dτ)(ad_H) Y`. -/
theorem integral_smul_conjH_eq_fAd {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Killing.Resolution (Fin d) ι)
    {H : 𝕄} (hR : R.H = H) {w : ℝ → ℂ} (hw : Continuous w) (Y : 𝕄) :
    ∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), w τ • conjH H Y τ =
      R.fAd (fun x ↦ ∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), w τ * Complex.exp (I * τ * x)) Y := by
  have e : ∀ τ : ℝ, w τ • conjH H Y τ = R.fAd (fun x ↦ w τ * Complex.exp (I * τ * x)) Y := fun τ ↦ by
    rw [conjH_eq_fAd R hR, ← R.fAd_smul_fun]; rfl
  simp_rw [e]
  exact R.integral_fAd (fun x ↦ hw.mul (by fun_prop)) _ _ Y

/-- `S(ad_H) = cellSinc(ad_H)`. -/
theorem cellAvg_eq_fAd {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Killing.Resolution (Fin d) ι) {H : 𝕄}
    (hR : R.H = H) (Y : 𝕄) : cellAvg H Y = R.fAd cellSinc Y := by
  have h := integral_smul_conjH_eq_fAd R hR (w := fun _ ↦ 1) continuous_const Y
  simp only [one_smul, one_mul] at h
  exact h

/-- `(1/S)(ad_H)` inverts `S(ad_H)` on both sides at width below `2π`. -/
theorem fAd_inv_cellSinc {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Killing.Resolution (Fin d) ι) {H : 𝕄}
    (hR : R.H = H) (hw : ∀ p q, |R.μ p - R.μ q| < 2 * π) (Y : 𝕄) :
    R.fAd (fun x ↦ (cellSinc x)⁻¹) (cellAvg H Y) = Y ∧ cellAvg H (R.fAd (fun x ↦ (cellSinc x)⁻¹) Y) = Y := by
  rw [cellAvg_eq_fAd R hR, cellAvg_eq_fAd R hR, R.fAd_fAd, R.fAd_fAd,
    R.fAd_congr (g := 1) fun p q _ ↦ inv_mul_cancel₀ (cellSinc_ne_zero (hw p q)),
    R.fAd_congr (f := cellSinc * _) (g := 1) fun p q _ ↦ mul_inv_cancel₀ (cellSinc_ne_zero (hw p q)), R.fAd_one]
  exact ⟨rfl, rfl⟩

/-- `S(ad_H)` is invertible when the roots of a resolution of `H` are below `2π`. -/
theorem isUnit_cellAvgL_of_fAd {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Killing.Resolution (Fin d) ι)
    {H : 𝕄} (hR : R.H = H) (hw : ∀ p q, |R.μ p - R.μ q| < 2 * π) : IsUnit (cellAvgL H) :=
  ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨Function.LeftInverse.injective (g := R.fAd fun x ↦ (cellSinc x)⁻¹) fun Y ↦ by
      rw [cellAvgL_apply, (fAd_inv_cellSinc R hR hw Y).1],
     fun Y ↦ ⟨_, by rw [cellAvgL_apply, (fAd_inv_cellSinc R hR hw Y).2]⟩⟩

/-- `κ̂(ad_H) = (1/S)(ad_H)` at width below `2π`. -/
theorem cellAvgInv_eq_fAd {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Killing.Resolution (Fin d) ι) {H : 𝕄}
    (hR : R.H = H) (hw : ∀ p q, |R.μ p - R.μ q| < 2 * π) (Z : 𝕄) :
    cellAvgInv H Z = R.fAd (fun x ↦ (cellSinc x)⁻¹) Z := by
  conv_lhs => rw [← (fAd_inv_cellSinc R hR hw Z).2, ← cellAvgL_apply]
  exact cellAvgInv_cellAvgL (isUnit_cellAvgL_of_fAd R hR hw) _

section Eigen

/-- The conjugation in an eigenbasis: the `(p, q)` entry picks up the phase
`e^{iτ(λ_p - λ_q)}`. -/
theorem conjH_eigen_entry {H U : 𝕄} {lam : Fin d → ℝ} (hUU : star U * U = 1) (hUU' : U * star U = 1)
    (hHU : H = U * diagonal (fun i ↦ (lam i : ℂ)) * star U) (Y : 𝕄) (τ : ℝ) (p q : Fin d) :
    (star U * conjH H Y τ * U) p q =
      Complex.exp (I * τ * ((lam p - lam q : ℝ) : ℂ)) * (star U * Y * U) p q := by
  rw [conjH_eq_fAd _ (Killing.Resolution.ofUnitary_H hUU hUU' _ hHU), Killing.Resolution.ofUnitary_fAd_entry]

/-- `S(ad_H)` is invertible when all eigenvalue differences are below `2π`. -/
theorem isUnit_cellAvgL {H U : 𝕄} {lam : Fin d → ℝ} (hUU : star U * U = 1) (hUU' : U * star U = 1)
    (hHU : H = U * diagonal (fun i ↦ (lam i : ℂ)) * star U)
    (hwidth : ∀ p q, |lam p - lam q| < 2 * π) : IsUnit (cellAvgL H) :=
  isUnit_cellAvgL_of_fAd _ (Killing.Resolution.ofUnitary_H hUU hUU' _ hHU) hwidth

end Eigen

/-- The spectral theorem in the form `H = U D U⋆`. -/
theorem eigen_decomp_of_isHermitian {H : 𝕄} (hH : H.IsHermitian) :
    H = (hH.eigenvectorUnitary : 𝕄) * diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) *
      star (hH.eigenvectorUnitary : 𝕄) := by
  have h := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

/-- **Solvability (Lemma `solv`).** For Hermitian `H` of width `w < 2π`, `S(ad_H)` is invertible. -/
theorem isUnit_cellAvgL_of_hermitian {H : 𝕄} (hH : H.IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ p q, |hH.eigenvalues p - hH.eigenvalues q| ≤ w) : IsUnit (cellAvgL H) :=
  isUnit_cellAvgL (Unitary.coe_star_mul_self _) (Unitary.coe_mul_star_self _)
    (eigen_decomp_of_isHermitian hH) (fun p q ↦ (hwidth p q).trans_lt hw)

/-! ## The Taylor coefficients of the corrected generator and the Dyson coefficients -/

/-- `vₘ(τ) = τᵐ/m! H⁽ᵐ⁾(s) + Σ_{l=1}^{m} τ^{m-l}/(m-l)! Φₗ^{(m-l)}(s)` (Definition 1). `Φ 0` is unused. -/
def vCoeff (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (m : ℕ) (s τ : ℝ) : 𝕄 :=
  ((τ ^ m / m.factorial : ℝ) : ℂ) • iteratedDeriv m H s +
    ∑ l ∈ Finset.Icc 1 m,
      ((τ ^ (m - l) / (m - l).factorial : ℝ) : ℂ) • iteratedDeriv (m - l) (Φ l) s

/-- `uₘ(τ) = e^{iτH(s)} vₘ(τ) e^{-iτH(s)}`. -/
def uCoeff (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (m : ℕ) (s τ : ℝ) : 𝕄 :=
  conjH (H s) (vCoeff H Φ m s τ) τ

/-- The Dyson coefficients of the propagator of `-i Σ_m ε^m g_m(τ)` from `τ = -1/2`, for an arbitrary
generator family `g` (`g 0` unused): `U₀ = 1`,
`U_{q+1}(τ) = -i ∫_{-1/2}^{τ} Σ_{m=0}^{q} g_{m+1}(σ) U_{q-m}(σ) dσ`. -/
def dysonG (g : ℕ → ℝ → 𝕄) : ℕ → ℝ → 𝕄
  | 0 => fun _ ↦ 1
  | q + 1 => fun τ ↦ (-I) • ∫ σ in (-1 / 2 : ℝ)..τ,
      ∑ m ∈ Finset.range (q + 1), g (m + 1) σ * dysonG g (q - m) σ
decreasing_by all_goals first | omega | (simp_wf; omega)

/-- The Dyson coefficients of the interaction-picture cell propagator, for the generator family
`uₘ` of Definition 1 at the sample `s`. -/
def dyson (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (s : ℝ) : ℕ → ℝ → 𝕄 :=
  dysonG (fun m τ ↦ uCoeff H Φ m s τ)

theorem dysonG_zero (g : ℕ → ℝ → 𝕄) (τ : ℝ) : dysonG g 0 τ = 1 := by
  rw [dysonG]

theorem dysonG_succ (g : ℕ → ℝ → 𝕄) (q : ℕ) (τ : ℝ) :
    dysonG g (q + 1) τ = (-I) • ∫ σ in (-1 / 2 : ℝ)..τ,
      ∑ m ∈ Finset.range (q + 1), g (m + 1) σ * dysonG g (q - m) σ := by
  rw [dysonG]

theorem continuous_dysonG {g : ℕ → ℝ → 𝕄} (hg : ∀ m, Continuous (g m)) :
    ∀ q, Continuous (dysonG g q) := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    cases q with
    | zero =>
      have : dysonG g 0 = fun _ ↦ 1 := funext fun τ ↦ dysonG_zero g τ
      rw [this]; exact continuous_const
    | succ q =>
      have hint : Continuous (fun σ ↦ ∑ m ∈ Finset.range (q + 1),
          g (m + 1) σ * dysonG g (q - m) σ) :=
        continuous_finset_sum _ fun m hm ↦ (hg (m + 1)).mul
          (ih (q - m) (by have := Finset.mem_range.mp hm; omega))
      have : dysonG g (q + 1) = fun τ ↦ (-I) • ∫ σ in (-1 / 2 : ℝ)..τ,
          ∑ m ∈ Finset.range (q + 1), g (m + 1) σ * dysonG g (q - m) σ :=
        funext fun τ ↦ dysonG_succ g q τ
      rw [this]
      exact (intervalIntegral.continuous_primitive (fun a b ↦ hint.intervalIntegrable a b)
        _).const_smul _

/-- `c_q(s) = U_q(1/2)`: the `ε^q` coefficient of the cell mismatch. -/
def cellCoeff (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (q : ℕ) (s : ℝ) : 𝕄 := dyson H Φ s q (1 / 2)

theorem dyson_zero (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (s τ : ℝ) : dyson H Φ s 0 τ = 1 :=
  dysonG_zero _ τ

theorem dyson_succ (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (s : ℝ) (q : ℕ) (τ : ℝ) :
    dyson H Φ s (q + 1) τ = (-I) • ∫ σ in (-1 / 2 : ℝ)..τ,
      ∑ m ∈ Finset.range (q + 1), uCoeff H Φ (m + 1) s σ * dyson H Φ s (q - m) σ :=
  dysonG_succ _ q τ

/-! ### Continuity in the local time -/

theorem continuous_vCoeff (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (m : ℕ) (s : ℝ) :
    Continuous (fun τ ↦ vCoeff H Φ m s τ) := by
  unfold vCoeff
  refine Continuous.add (Continuous.smul ?_ continuous_const)
    (continuous_finset_sum _ fun l _ ↦ Continuous.smul ?_ continuous_const)
  · exact Complex.continuous_ofReal.comp ((continuous_pow m).div_const _)
  · exact Complex.continuous_ofReal.comp ((continuous_pow (m - l)).div_const _)

theorem continuous_uCoeff (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (m : ℕ) (s : ℝ) :
    Continuous (fun τ ↦ uCoeff H Φ m s τ) := by
  unfold uCoeff conjH
  exact (((continuous_evol' _).comp continuous_neg).mul (continuous_vCoeff H Φ m s)).mul
    (continuous_evol' _)

theorem continuous_dyson (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (s : ℝ) :
    ∀ q, Continuous (dyson H Φ s q) :=
  continuous_dysonG fun m ↦ continuous_uCoeff H Φ m s

theorem continuous_dysonIntegrand (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (s : ℝ) (q : ℕ) :
    Continuous (fun σ ↦ ∑ m ∈ Finset.range (q + 1),
      uCoeff H Φ (m + 1) s σ * dyson H Φ s (q - m) σ) :=
  continuous_finset_sum _ fun m _ ↦ (continuous_uCoeff H Φ (m + 1) s).mul
    (continuous_dyson H Φ s (q - m))

/-! ### Dependence on the corrections -/

/-- `vₘ` uses only `Φ₁, …, Φₘ`. -/
theorem vCoeff_congr (H : ℝ → 𝕄) {Φ Φ' : ℕ → ℝ → 𝕄} {m : ℕ} {s τ : ℝ}
    (h : ∀ l, 1 ≤ l → l ≤ m → Φ l = Φ' l) : vCoeff H Φ m s τ = vCoeff H Φ' m s τ := by
  unfold vCoeff
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_Icc] at hl
  rw [h l hl.1 hl.2]

/-- `Φₘ` enters `vₘ` only as its constant term. -/
theorem vCoeff_update (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) {m : ℕ} (hm : 1 ≤ m) (s τ : ℝ) :
    vCoeff H Φ m s τ = vCoeff H (Function.update Φ m 0) m s τ + Φ m s := by
  have hmem : m ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hm, le_rfl⟩
  unfold vCoeff
  rw [← Finset.sum_erase_add _ _ hmem, ← Finset.sum_erase_add _ _ hmem]
  have hs : ∀ l ∈ (Finset.Icc 1 m).erase m,
      ((τ ^ (m - l) / (m - l).factorial : ℝ) : ℂ) •
          iteratedDeriv (m - l) (Function.update Φ m 0 l) s =
        ((τ ^ (m - l) / (m - l).factorial : ℝ) : ℂ) • iteratedDeriv (m - l) (Φ l) s :=
    fun l hl ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [Finset.sum_congr rfl hs]
  simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    Complex.ofReal_one, one_smul, iteratedDeriv_zero, Function.update_self, Pi.zero_apply,
    add_zero]
  abel

/-- `U_q` uses only `Φ₁, …, Φ_q`. -/
theorem dyson_congr (H : ℝ → 𝕄) {Φ Φ' : ℕ → ℝ → 𝕄} (s : ℝ) :
    ∀ q, (∀ l, 1 ≤ l → l ≤ q → Φ l = Φ' l) → ∀ τ, dyson H Φ s q τ = dyson H Φ' s q τ := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro h τ
    cases q with
    | zero => rw [dyson_zero, dyson_zero]
    | succ q =>
      rw [dyson_succ, dyson_succ]
      refine congrArg (fun X : 𝕄 ↦ (-I) • X) (intervalIntegral.integral_congr fun σ _ ↦ ?_)
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm' := Finset.mem_range.mp hm
      rw [uCoeff, uCoeff, vCoeff_congr H (fun l hl1 hl2 ↦ h l hl1 (by omega)),
        ih (q - m) (by omega) (fun l hl1 hl2 ↦ h l hl1 (by omega)) σ]

/-- **Lemma `solv`, formal part.** `Φ_{q+1}` enters `U_{q+1}` only through
`-i ∫ e^{iσH} Φ_{q+1} e^{-iσH} dσ`. -/
theorem dyson_succ_split (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (s : ℝ) (q : ℕ) (τ : ℝ) :
    dyson H Φ s (q + 1) τ = dyson H (Function.update Φ (q + 1) 0) s (q + 1) τ -
      I • ∫ σ in (-1 / 2 : ℝ)..τ, conjH (H s) (Φ (q + 1) s) σ := by
  have hagree : ∀ l, 1 ≤ l → l ≤ q → Φ l = Function.update Φ (q + 1) 0 l :=
    fun l _ hl ↦ (Function.update_of_ne (by omega) _ _).symm
  have hsum : ∀ σ, ∑ m ∈ Finset.range (q + 1), uCoeff H Φ (m + 1) s σ * dyson H Φ s (q - m) σ =
      (∑ m ∈ Finset.range (q + 1), uCoeff H (Function.update Φ (q + 1) 0) (m + 1) s σ *
        dyson H (Function.update Φ (q + 1) 0) s (q - m) σ) + conjH (H s) (Φ (q + 1) s) σ := by
    intro σ
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self, dyson_zero, dyson_zero,
      mul_one, mul_one, uCoeff, uCoeff, vCoeff_update H Φ (by omega) s σ, conjH_add, add_assoc,
      add_left_inj]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' := Finset.mem_range.mp hm
    rw [uCoeff, uCoeff, vCoeff_congr H (fun l hl1 hl2 ↦ hagree l hl1 (by omega)),
      dyson_congr H s (q - m) (fun l hl1 hl2 ↦ hagree l hl1 (by omega)) σ]
  rw [dyson_succ, dyson_succ]
  simp_rw [hsum]
  rw [intervalIntegral.integral_add
    ((continuous_dysonIntegrand H (Function.update Φ (q + 1) 0) s q).intervalIntegrable _ _)
    ((continuous_conjH _ _).intervalIntegrable _ _), smul_add, neg_smul, neg_smul,
    sub_eq_add_neg]

/-! ## The corrections -/

/-- **The corrections `Φₙ` (Definition 1).** `Phi H 0 = 0` is unused; for `n ≥ 1`,
`Φₙ(s) = -i κ̂(ad_{H(s)}) cₙ(s)|_{Φₙ = 0}`, where `cₙ|_{Φₙ = 0}` is the `n`-th Dyson coefficient
computed with `Φ₁, …, Φ_{n-1}` and `Φₙ = 0`. This is the note's `Φₙ = -κ̂(ad_H) Ωₙ|_{Φₙ=0}`: once the
lower cell coefficients vanish, `cₙ = -iΩₙ` (formal `U = e^{-iΩ}`). -/
def Phi (H : ℝ → 𝕄) : ℕ → ℝ → 𝕄
  | 0 => fun _ ↦ 0
  | n + 1 => fun s ↦ (-I) • cellAvgInv (H s)
      (dyson H (fun l ↦ if h : l < n + 1 then Phi H l else 0) s (n + 1) (1 / 2))
decreasing_by all_goals first | omega | (simp_wf; omega)

/-- The first `n` corrections, with `Φₗ = 0` for `l ≥ n`. -/
def truncPhi (H : ℝ → 𝕄) (n : ℕ) : ℕ → ℝ → 𝕄 := fun l ↦ if l < n then Phi H l else 0

theorem Phi_succ (H : ℝ → 𝕄) (n : ℕ) (s : ℝ) :
    Phi H (n + 1) s = (-I) • cellAvgInv (H s) (cellCoeff H (truncPhi H (n + 1)) (n + 1) s) := by
  rw [Phi]
  first | rfl | simp only [cellCoeff, truncPhi, dite_eq_ite]

theorem update_truncPhi (H : ℝ → 𝕄) {Ψ : ℕ → ℝ → 𝕄} {n : ℕ}
    (hΨ : ∀ l, 1 ≤ l → l ≤ n → Ψ l = Phi H l) :
    ∀ l, 1 ≤ l → l ≤ n + 1 → Function.update Ψ (n + 1) 0 l = truncPhi H (n + 1) l := by
  intro l hl1 hl2
  rcases eq_or_lt_of_le hl2 with rfl | hlt
  · simp [truncPhi]
  · rw [Function.update_of_ne hlt.ne, truncPhi, if_pos hlt, hΨ l hl1 (by omega)]

/-- The cell coefficient of any family, split as in Lemma `solv`:
`c_{n+1}(Ψ)(s) = c_{n+1}|_{Φ_{n+1} = 0}(s) - i S(ad_{H(s)}) Ψ_{n+1}(s)` when `Ψ` agrees with `Phi H`
below order `n + 1`. -/
theorem cellCoeff_succ_eq (H : ℝ → 𝕄) {Ψ : ℕ → ℝ → 𝕄} {n : ℕ}
    (hΨ : ∀ l, 1 ≤ l → l ≤ n → Ψ l = Phi H l) (s : ℝ) :
    cellCoeff H Ψ (n + 1) s =
      cellCoeff H (truncPhi H (n + 1)) (n + 1) s - I • cellAvgL (H s) (Ψ (n + 1) s) := by
  unfold cellCoeff
  rw [dyson_succ_split, dyson_congr H s (n + 1) (update_truncPhi H hΨ), cellAvgL_apply]
  rfl

/-- **Theorem 1, formal part (all orders).** With the corrections `Phi H`, every `ε`-coefficient of
the cell mismatch vanishes: `c_q(s) = 0` for all `q ≥ 1` and all samples `s`. Hypotheses: `H(s)`
Hermitian with eigenvalue differences at most `w < 2π`. -/
theorem cellCoeff_Phi_eq_zero (H : ℝ → 𝕄) (hH : ∀ s, (H s).IsHermitian) {w : ℝ}
    (hw : w < 2 * π)
    (hwidth : ∀ s p q, |(hH s).eigenvalues p - (hH s).eigenvalues q| ≤ w) :
    ∀ q, 1 ≤ q → ∀ s, cellCoeff H (Phi H) q s = 0 := by
  intro q hq s
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  have hunit := isUnit_cellAvgL_of_hermitian (hH s) hw (hwidth s)
  rw [cellCoeff_succ_eq H (fun l _ _ ↦ rfl) s, Phi_succ, cellAvgL_smul, cellAvgL_cellAvgInv hunit,
    smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, sub_self]

/-- **Uniqueness, one order.** If `Ψ` agrees with `Phi H` through order `n` and its cell coefficient
of order `n + 1` vanishes at `s`, then `Ψ_{n+1}(s) = Φ_{n+1}(s)`. -/
theorem Phi_unique (H : ℝ → 𝕄) {s : ℝ} (hunit : IsUnit (cellAvgL (H s))) {Ψ : ℕ → ℝ → 𝕄}
    {n : ℕ} (hΨ : ∀ l, 1 ≤ l → l ≤ n → Ψ l = Phi H l) (hc : cellCoeff H Ψ (n + 1) s = 0) :
    Ψ (n + 1) s = Phi H (n + 1) s := by
  rw [cellCoeff_succ_eq H hΨ s, sub_eq_zero] at hc
  rw [Phi_succ, ← cellAvgInv_cellAvgL hunit (Ψ (n + 1) s), ← cellAvgInv_smul hunit, hc, smul_smul,
    neg_mul, Complex.I_mul_I, neg_neg, one_smul]

/-- **Uniqueness (Theorem 1).** A family whose cell coefficients vanish through order `K` agrees with
`Phi H` through order `K`. -/
theorem Phi_unique_all (H : ℝ → 𝕄) (hH : ∀ s, (H s).IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s p q, |(hH s).eigenvalues p - (hH s).eigenvalues q| ≤ w)
    (Ψ : ℕ → ℝ → 𝕄) (K : ℕ) (hc : ∀ n, 1 ≤ n → n ≤ K → ∀ s, cellCoeff H Ψ n s = 0) :
    ∀ n, 1 ≤ n → n ≤ K → Ψ n = Phi H n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn1 hnK
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    funext s
    exact Phi_unique H (isUnit_cellAvgL_of_hermitian (hH s) hw (hwidth s))
      (fun l hl1 hl2 ↦ ih l (by omega) hl1 (by omega)) (hc (m + 1) hn1 hnK s)

end RoundedClocksExt
