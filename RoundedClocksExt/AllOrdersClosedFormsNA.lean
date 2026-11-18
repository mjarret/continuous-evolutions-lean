/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersClosedForms
public import RoundedClocksExt.AllOrdersNormalForm

/-!
# Proposition `prop:closed` under non-aliasing (no width)

`AllOrdersClosedForms` proves `Φ₁ = -i [H, N(ad_H) H']` and the second-order formula under the width bound
`|λ_p - λ_q| ≤ w < 2π`. The width enters only through the scalar identity `S'(x)/S(x) = -x N(x)` and the
invertibility of the cell average. Both hold at every non-aliased root (`S(x) ≠ 0`, i.e. `x ∉ 2π(ℤ∖0)`):

* `cellSinc'_div_cellSinc_of_ne`: `S'(x)/S(x) = -x N(x)` whenever `S(x) ≠ 0` (equivalently `κ'/κ = x N`).
* `PhiOn_one_eq_commutator_of_ne`, `PhiOn_one_eq_commutator_of_nonAliased`: the commutator form of `Φ₁`.
* `PhiOn_two_eq_ordered_of_isUnit`, `PhiOn_two_eq_of_nonAliased`: the second-order formula.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `S'(x)/S(x) = -x N(x)` at every `x` with `S(x) ≠ 0` (no width bound). -/
theorem cellSinc'_div_cellSinc_of_ne {x : ℝ} (hx : cellSinc x ≠ 0) :
    cellSinc' x / cellSinc x = -((x * Nfun x : ℝ) : ℂ) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [cellSinc'_zero, zero_div]
    simp
  · have hS : cellSinc x = ((2 * Real.sin (x / 2) / x : ℝ) : ℂ) := by
      rw [cellSinc_of_ne_zero hx0]
      push_cast
      rfl
    have hsin : Real.sin (x / 2) ≠ 0 := by
      intro h; apply hx; rw [hS, h]; simp
    rw [cellSinc'_of_ne_zero hx0, hS, ← Complex.ofReal_div, Nfun, if_neg hx0, ← Complex.ofReal_neg]
    congr 1
    field_simp
    ring

/-- **`Φ₁ = -i [H, N(ad_H) H']` under non-aliasing** (in an eigenbasis at none of whose eigenvalue differences
`S` vanishes; no width). -/
theorem PhiOn_one_eq_commutator_of_ne (D : Set ℝ) (H : ℝ → 𝕄) (s : ℝ) {U : 𝕄} {lam : Fin d → ℝ}
    (hUU : star U * U = 1) (hUU' : U * star U = 1)
    (hHU : H s = U * diagonal (fun i ↦ (lam i : ℂ)) * star U)
    (hS : ∀ p q, cellSinc (lam p - lam q) ≠ 0) :
    PhiOn D H 1 s = (-I) • (H s * adFun U lam Nfun (derivWithin H D s) -
      adFun U lam Nfun (derivWithin H D s) * H s) := by
  set R := Killing.Resolution.ofUnitary hUU hUU' lam
  have hR : R.H = H s := Killing.Resolution.ofUnitary_H hUU hUU' _ hHU
  rw [PhiOn_one_eq_fAd_of_ne D H s R hR hS, adFun_eq_fAd hUU hUU', ← hR, ← R.fAd_id, R.fAd_fAd,
    ← R.fAd_smul_fun]
  refine R.fAd_congr fun p q _ ↦ ?_
  simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  rw [cellSinc'_div_cellSinc_of_ne (x := R.μ p - R.μ q) (hS p q)]
  push_cast
  ring

theorem cellSinc_ne_of_nonAliased {H : 𝕄} (hH : H.IsHermitian) (hNA : NonAliased hH) (p q : Fin d) :
    cellSinc (hH.eigenvalues p - hH.eigenvalues q) ≠ 0 := fun h ↦ by
  obtain ⟨k, hk0, hk⟩ := (cellSinc_eq_zero_iff _).mp h
  exact hNA p q k hk0 hk

/-- **Proposition `prop:closed`, first order, under non-aliasing:** `Φ₁ = -i [H, N(ad_H) H']` at every `s ∈ D`
where `H(s)` is Hermitian and non-aliased, eigenbasis from the spectral theorem. -/
theorem PhiOn_one_eq_commutator_of_nonAliased {D : Set ℝ} (H : ℝ → 𝕄)
    (hH : ∀ s ∈ D, (H s).IsHermitian) {s : ℝ} (hs : s ∈ D) (hNA : NonAliased (hH s hs)) :
    PhiOn D H 1 s = (-I) • (H s * adFun ((hH s hs).eigenvectorUnitary : 𝕄) (hH s hs).eigenvalues Nfun
      (derivWithin H D s) - adFun ((hH s hs).eigenvectorUnitary : 𝕄) (hH s hs).eigenvalues Nfun
        (derivWithin H D s) * H s) :=
  PhiOn_one_eq_commutator_of_ne D H s (Unitary.coe_star_mul_self _) (Unitary.coe_mul_star_self _)
    (eigen_decomp_of_isHermitian (hH s hs)) (cellSinc_ne_of_nonAliased _ hNA)

/-- `PhiOn_two_eq_ordered` with invertibility of the cell average at `s` in place of the width. -/
theorem PhiOn_two_eq_ordered_of_isUnit (D : Set ℝ) (H : ℝ → 𝕄) (s : ℝ) {U : 𝕄} {lam : Fin d → ℝ}
    (hUU : star U * U = 1) (hUU' : U * star U = 1)
    (hHU : H s = U * diagonal (fun i ↦ (lam i : ℂ)) * star U)
    (hunit : IsUnit (cellAvgL (H s))) :
    PhiOn D H 2 s = cellAvgInv (H s)
      ((1 / 2 : ℂ) • adFunC U lam cellSinc'' (iteratedDerivWithin 2 H D s) +
        I • adFunC U lam cellSinc' (derivWithin (PhiOn D H 1) D s) +
        I • ∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), uCoeffOn D H (truncPhiOn D H 2) 1 s τ *
          ∫ σ in (-1 / 2 : ℝ)..τ, uCoeffOn D H (truncPhiOn D H 2) 1 s σ) := by
  have e2 : adFunC U lam cellSinc'' (iteratedDerivWithin 2 H D s) =
      -adFunC U lam cellTau2 (iteratedDerivWithin 2 H D s) := by
    rw [adFunC_eq_fAd hUU hUU', adFunC_eq_fAd hUU hUU', ← neg_one_smul ℂ, ← Killing.Resolution.fAd_smul_fun]
    congr 1; funext x; simp [cellSinc'']
  have e1 : adFunC U lam cellSinc' (derivWithin (PhiOn D H 1) D s) =
      I • adFunC U lam cellTau (derivWithin (PhiOn D H 1) D s) := by
    rw [adFunC_eq_fAd hUU hUU', adFunC_eq_fAd hUU hUU', ← Killing.Resolution.fAd_smul_fun]; rfl
  rw [PhiOn_succ, cellCoeffOn_two_trunc, integral_uCoeffOn_two_trunc D H s hUU hUU' hHU, e2, e1,
    ← cellAvgInv_smul hunit]
  congr 1
  simp only [smul_sub, smul_smul, neg_mul_neg, I_mul_I, neg_one_smul, smul_neg]
  rw [neg_smul, sub_neg_eq_add]
  abel

/-- `∫ u₁ = 0` at `s ∈ D`, under invertibility of the cell average on `D`. -/
theorem integral_uCoeffOn_one_trunc2_eq_zero_of_isUnit {D : Set ℝ} (H : ℝ → 𝕄)
    (hunit : ∀ s ∈ D, IsUnit (cellAvgL (H s))) {s : ℝ} (hs : s ∈ D) :
    (∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), uCoeffOn D H (truncPhiOn D H 2) 1 s τ) = 0 := by
  have hc : cellCoeffOn D H (truncPhiOn D H 2) 1 s = 0 := by
    rw [← cellCoeffOn_PhiOn_eq_zero_of_isUnit H hunit 1 le_rfl s hs]
    unfold cellCoeffOn
    exact dysonOn_congr H hs 1
      (fun l _ hl x _ ↦ congrFun (truncPhiOn_eq_PhiOn D H (show l < 2 by omega)) x) _
  rw [cellCoeffOn, dysonOn_one, smul_eq_zero] at hc
  exact hc.resolve_left (neg_ne_zero.mpr I_ne_zero)

/-- **Proposition `prop:closed`, second order, under non-aliasing** (no width): for `s ∈ D` with `H` Hermitian
and non-aliased on `D`, and any eigenbasis `H(s) = U D U⋆`, with `u₁(τ) = (τH' + Φ₁)_τ`:
`Φ₂ = κ̂(ad_H) [½ S''(ad_H) H'' + i S'(ad_H) Φ₁' + (i/2) ∬_{τ₁>τ₂} [u₁(τ₁), u₁(τ₂)] dτ₁ dτ₂]`. -/
theorem PhiOn_two_eq_of_nonAliased {D : Set ℝ} (H : ℝ → 𝕄) (hH : ∀ s ∈ D, (H s).IsHermitian)
    (hNA : ∀ s (hs : s ∈ D), NonAliased (hH s hs))
    {s : ℝ} (hs : s ∈ D) {U : 𝕄} {lam : Fin d → ℝ}
    (hUU : star U * U = 1) (hUU' : U * star U = 1)
    (hHU : H s = U * diagonal (fun i ↦ (lam i : ℂ)) * star U) :
    PhiOn D H 2 s = cellAvgInv (H s)
      ((1 / 2 : ℂ) • adFunC U lam cellSinc'' (iteratedDerivWithin 2 H D s) +
        I • adFunC U lam cellSinc' (derivWithin (PhiOn D H 1) D s) +
        (I / 2) • ∫ τ₁ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ∫ τ₂ in (-1 / 2 : ℝ)..τ₁,
          (uCoeffOn D H (truncPhiOn D H 2) 1 s τ₁ * uCoeffOn D H (truncPhiOn D H 2) 1 s τ₂ -
            uCoeffOn D H (truncPhiOn D H 2) 1 s τ₂ * uCoeffOn D H (truncPhiOn D H 2) 1 s τ₁)) := by
  have hunit : ∀ s ∈ D, IsUnit (cellAvgL (H s)) := fun s hs ↦
    (isUnit_cellAvgL_iff_nonAliased (hH s hs)).mpr (hNA s hs)
  rw [PhiOn_two_eq_ordered_of_isUnit D H s hUU hUU' hHU (hunit s hs)]
  congr 2
  set u := uCoeffOn D H (truncPhiOn D H 2) 1 s with hu
  have huc : Continuous u := continuous_uCoeffOn D H _ 1 s
  rw [ordered_double_integral_eq_half_commutator huc
    (integral_uCoeffOn_one_trunc2_eq_zero_of_isUnit H hunit hs), smul_smul,
    show I * (1 / 2 : ℂ) = I / 2 by ring]
  congr 1
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  have hL : ∀ A : 𝕄, (∫ σ in (-1 / 2 : ℝ)..τ, A * u σ) = A * ∫ σ in (-1 / 2 : ℝ)..τ, u σ := fun A ↦ by
    have := (ContinuousLinearMap.mulLeftRight ℂ 𝕄 A (1 : 𝕄)).intervalIntegral_comp_comm
      (μ := volume) (huc.intervalIntegrable (-1 / 2 : ℝ) τ)
    simp only [ContinuousLinearMap.mulLeftRight_apply, mul_one] at this
    exact this
  have hR : ∀ A : 𝕄, (∫ σ in (-1 / 2 : ℝ)..τ, u σ * A) = (∫ σ in (-1 / 2 : ℝ)..τ, u σ) * A := fun A ↦ by
    have := (ContinuousLinearMap.mulLeftRight ℂ 𝕄 (1 : 𝕄) A).intervalIntegral_comp_comm
      (μ := volume) (huc.intervalIntegrable (-1 / 2 : ℝ) τ)
    simp only [ContinuousLinearMap.mulLeftRight_apply, one_mul] at this
    exact this
  have hi1 : IntervalIntegrable (fun σ ↦ u τ * u σ) volume (-1 / 2 : ℝ) τ :=
    (continuous_const.mul huc).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun σ ↦ u σ * u τ) volume (-1 / 2 : ℝ) τ :=
    (huc.mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi1 hi2, hL, hR]

end RoundedClocksExt
