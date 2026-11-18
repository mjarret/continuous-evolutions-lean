/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersSecondOrder

/-!
# All orders: linear response at first order (Proposition `lin`, `n = 1`)

Proposition `lin` of `analysis/higher-order/allorders.tex`: for `H = H₀ + δ h(s)` with constant `H₀`,
`Φₙ = δ (-i)ⁿ/n! (κ̂⁽ⁿ⁾/κ̂)(ad_{H₀}) h⁽ⁿ⁾ + O(δ²)`. This file proves the case `n = 1` as a statement
about the derivative in `δ` at `δ = 0`: with `κ̂ = 1/S`, `κ̂'/κ̂ = -S'/S`, so the claimed coefficient is
`-i (κ̂'/κ̂)(ad_{H₀}) h' = i (S'/S)(ad_{H₀}) h'`, and

* `PhiOn_one_linFam`: `Φ₁(δ) = δ · G(δ)` with `G(δ) = -i κ̂(ad_{H₀+δh})(-i ∫ τ (h')_τ)` (exact, all `δ`);
* `linear_response_one`: `d/dδ|₀ Φ₁(δ) = i (S'/S)(ad_{H₀}) h'(s)` (read in an eigenbasis of `H₀`, `adFunC`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The perturbed family `H_δ(s) = H₀ + δ h(s)`. -/
def linFam (H₀ : 𝕄) (h : ℝ → 𝕄) (δ : ℝ) : ℝ → 𝕄 := fun s ↦ H₀ + δ • h s

theorem derivWithin_linFam {D : Set ℝ} (hD : UniqueDiffOn ℝ D) {h : ℝ → 𝕄}
    (hh : DifferentiableOn ℝ h D) (H₀ : 𝕄) (δ : ℝ) {s : ℝ} (hs : s ∈ D) :
    derivWithin (linFam H₀ h δ) D s = δ • derivWithin h D s :=
  (((hh s hs).hasDerivWithinAt.const_smul δ).const_add H₀).derivWithin (hD s hs)

/-- The first moment `∫_{-1/2}^{1/2} τ e^{iτX} Y e^{-iτX} dτ`. -/
def firstMoment (X Y : 𝕄) : 𝕄 := ∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (τ : ℂ) • conjH X Y τ

theorem firstMoment_real_smul (X Y : 𝕄) (c : ℝ) : firstMoment X (c • Y) = c • firstMoment X Y := by
  unfold firstMoment
  simp_rw [conjH_real_smul, smul_comm (_ : ℂ) c]
  rw [intervalIntegral.integral_smul]

theorem PhiOn_one_eq_firstMoment (D : Set ℝ) (H : ℝ → 𝕄) (s : ℝ) :
    PhiOn D H 1 s = (-I) • cellAvgInv (H s) ((-I) • firstMoment (H s) (derivWithin H D s)) := by
  rw [PhiOn_succ, cellCoeffOn_one_trunc]
  rfl

/-- **`Φ₁(δ) = δ G(δ)`** with `G(δ) = -i κ̂(ad_{H₀+δh(s)}) (-i ∫ τ (h'(s))_τ dτ)`. -/
theorem PhiOn_one_linFam {D : Set ℝ} (hD : UniqueDiffOn ℝ D) {h : ℝ → 𝕄}
    (hh : DifferentiableOn ℝ h D) (H₀ : 𝕄) (δ : ℝ) {s : ℝ} (hs : s ∈ D) :
    PhiOn D (linFam H₀ h δ) 1 s = δ • ((-I) • cellAvgInv (H₀ + δ • h s)
      ((-I) • firstMoment (H₀ + δ • h s) (derivWithin h D s))) := by
  rw [PhiOn_one_eq_firstMoment, derivWithin_linFam hD hh H₀ δ hs, firstMoment_real_smul,
    smul_comm (-I) δ, map_smul, smul_comm (-I) δ]
  rfl

/-- `G` is smooth in `δ` near `0` when `S(ad_{H₀})` is invertible. -/
theorem contDiffAt_linG (H₀ : 𝕄) (hunit : IsUnit (cellAvgL H₀)) (Z Y : 𝕄) :
    ContDiffAt ℝ ∞ (fun δ : ℝ ↦ (-I) • cellAvgInv (H₀ + δ • Z) ((-I) • firstMoment (H₀ + δ • Z) Y))
      0 := by
  have hA : ContDiff ℝ ∞ (fun δ : ℝ ↦ H₀ + δ • Z) := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hinv : ContDiffAt ℝ ∞ (fun δ : ℝ ↦ cellAvgInv (H₀ + δ • Z)) 0 :=
    contDiffAt_cellAvgInv hA (by simpa using hunit)
  have hM : ContDiff ℝ ∞ (fun δ : ℝ ↦ firstMoment (H₀ + δ • Z) Y) := by
    have hG : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (p.2 : ℂ) • conjH (H₀ + p.1 • Z) Y p.2) := by
      unfold conjH
      exact (Complex.ofRealCLM.contDiff.comp contDiff_snd).smul
        (((contDiff_evol_param hA contDiff_snd.neg).mul contDiff_const).mul
          (contDiff_evol_param hA contDiff_snd))
    exact contDiff_parametric_integral hG (-1 / 2) (1 / 2)
  exact (hinv.clm_apply (hM.contDiffAt.const_smul (-I))).const_smul (-I)

/-- **Proposition `lin`, `n = 1`.** For `H_δ = H₀ + δ h` with `H₀` Hermitian of width below `2π`
(eigenbasis `H₀ = U D U⋆`) and `h` differentiable on `D`: at every `s ∈ D`,
`d/dδ|_{δ=0} Φ₁[H_δ](s) = i (S'/S)(ad_{H₀}) h'(s) = -i (κ̂'/κ̂)(ad_{H₀}) h'(s)`. -/
theorem linear_response_one {D : Set ℝ} (hD : UniqueDiffOn ℝ D) (H₀ : 𝕄) {U : 𝕄} {lam : Fin d → ℝ}
    (hUU : star U * U = 1) (hUU' : U * star U = 1)
    (hHU : H₀ = U * diagonal (fun i ↦ (lam i : ℂ)) * star U)
    (hwidth : ∀ p q, |lam p - lam q| < 2 * π) {h : ℝ → 𝕄} (hh : DifferentiableOn ℝ h D) {s : ℝ}
    (hs : s ∈ D) :
    HasDerivAt (fun δ : ℝ ↦ PhiOn D (linFam H₀ h δ) 1 s)
      (adFunC U lam (fun x ↦ I * (cellSinc' x / cellSinc x)) (derivWithin h D s)) 0 := by
  have hunit := isUnit_cellAvgL hUU hUU' hHU hwidth
  set G : ℝ → 𝕄 := fun δ ↦ (-I) • cellAvgInv (H₀ + δ • h s)
    ((-I) • firstMoment (H₀ + δ • h s) (derivWithin h D s)) with hGdef
  have hfun : (fun δ : ℝ ↦ PhiOn D (linFam H₀ h δ) 1 s) = fun δ ↦ δ • G δ :=
    funext fun δ ↦ PhiOn_one_linFam hD hh H₀ δ hs
  have hG : HasDerivAt G (deriv G 0) 0 :=
    ((contDiffAt_linG H₀ hunit (h s) (derivWithin h D s)).differentiableAt (by simp)).hasDerivAt
  have hd := (hasDerivAt_id (0 : ℝ)).smul hG
  rw [hfun]
  convert hd using 1
  -- `G 0 = i (S'/S)(ad_{H₀}) h'`
  simp only [id, zero_smul, zero_add, one_smul, hGdef, add_zero]
  rw [adFunC_eq_fAd hUU hUU']
  exact (cellAvgInv_firstMoment_eq_fAd _ (Killing.Resolution.ofUnitary_H hUU hUU' _ hHU) hwidth _).symm

/-- `Φ₁ = 0` at `δ = 0` (so `Φ₁(δ) = δ · i(S'/S)(ad_{H₀}) h' + o(δ)`). -/
theorem PhiOn_one_linFam_zero {D : Set ℝ} (hD : UniqueDiffOn ℝ D) {h : ℝ → 𝕄}
    (hh : DifferentiableOn ℝ h D) (H₀ : 𝕄) {s : ℝ} (hs : s ∈ D) :
    PhiOn D (linFam H₀ h 0) 1 s = 0 := by
  rw [PhiOn_one_linFam hD hh H₀ 0 hs, zero_smul]

end RoundedClocksExt
