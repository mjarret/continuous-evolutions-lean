/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersLinearIdentity
public import RoundedClocksExt.AllOrdersNonAliased

/-!
# Solvability as the derivative of the exponential (driver 12, target S3)

The derivative of `X ↦ e^{-iX}` at `H` in the direction `Y` is `-i e^{-iH/2} S(ad_H)(Y) e^{-iH/2}`, with
`S(ad_H)` the cell average (`cellAvg`; on the root space of `x = λ_p - λ_q` it multiplies by
`sin(x/2)/(x/2)`). The outer factors are invertible, so this derivative is invertible exactly when `S(ad_H)` is,
that is (for Hermitian `H`) exactly when `H` is non-aliased.

* `evolDeriv_eq_cellAvg`: the formula (any `H`).
* `hasFDerivAt_evol_one_cellAvg`: `X ↦ e^{-iX}` is differentiable at Hermitian `H` with that derivative.
* `bijective_evolDeriv_iff_isUnit_cellAvgL`, `bijective_evolDeriv_iff_nonAliased`: the derivative is invertible
  iff `S(ad_H)` is invertible iff `H` is non-aliased.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Corrector

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **The derivative of the exponential through the cell average:**
`D(e^{-i·})(H) Y = -i e^{-iH/2} S(ad_H)(Y) e^{-iH/2}`. -/
theorem evolDeriv_eq_cellAvg [NeZero d] (H Y : 𝕄) :
    evolDeriv H Y = -I • (evol H (1 / 2) * cellAvg H Y * evol H (1 / 2)) := by
  rw [evolDeriv_apply, evol_mul_phiSeries_eq, evol_half_mul_cellAvg_mul_evol_half]

/-- `X ↦ e^{-iX}` is differentiable at a Hermitian `H`, with derivative `Y ↦ -i e^{-iH/2} S(ad_H)(Y) e^{-iH/2}`. -/
theorem hasFDerivAt_evol_one_cellAvg [NeZero d] {H : 𝕄} (hH : H.IsHermitian) :
    HasFDerivAt (fun X : 𝕄 ↦ evol X 1) (evolDeriv H) H ∧
      ∀ Y, evolDeriv H Y = -I • (evol H (1 / 2) * cellAvg H Y * evol H (1 / 2)) :=
  ⟨hasFDerivAt_evol_one hH, evolDeriv_eq_cellAvg H⟩

/-- **The derivative of the exponential is invertible iff the cell average is.** -/
theorem bijective_evolDeriv_iff_isUnit_cellAvgL [NeZero d] (H : 𝕄) :
    Function.Bijective (evolDeriv H) ↔ IsUnit (cellAvgL H) := by
  set c := evol H (1 / 2) with hcdef
  set c' := evol H (-1 / 2) with hc'def
  have hcc' : c * c' = 1 := by rw [hcdef, hc'def, ← evol_add]; norm_num [evol_zero]
  have hc'c : c' * c = 1 := by rw [hcdef, hc'def, ← evol_add]; norm_num [evol_zero]
  set Φ : 𝕄 → 𝕄 := fun Z ↦ -I • (c * Z * c) with hΦ
  set Ψ : 𝕄 → 𝕄 := fun Z ↦ I • (c' * Z * c') with hΨ
  have hΨΦ : Function.LeftInverse Ψ Φ := fun Z ↦ by
    have e : c' * (c * Z * c) * c' = Z := by
      rw [show c' * (c * Z * c) * c' = (c' * c) * Z * (c * c') by noncomm_ring, hc'c, hcc', one_mul,
        mul_one]
    simp only [hΦ, hΨ, mul_smul_comm, smul_mul_assoc, smul_smul, e]
    rw [show I * -I = 1 by rw [mul_neg, I_mul_I, neg_neg], one_smul]
  have hΦΨ : Function.RightInverse Ψ Φ := fun Z ↦ by
    have e : c * (c' * Z * c') * c = Z := by
      rw [show c * (c' * Z * c') * c = (c * c') * Z * (c' * c) by noncomm_ring, hc'c, hcc', one_mul,
        mul_one]
    simp only [hΦ, hΨ, mul_smul_comm, smul_mul_assoc, smul_smul, e]
    rw [show -I * I = 1 by rw [neg_mul, I_mul_I, neg_neg], one_smul]
  have hΦb : Function.Bijective Φ := ⟨hΨΦ.injective, hΦΨ.surjective⟩
  have hfun : ⇑(evolDeriv H) = Φ ∘ ⇑(cellAvgL H) := by
    funext Y
    rw [Function.comp_apply, cellAvgL_apply, evolDeriv_eq_cellAvg]
  rw [hfun, Function.Bijective.of_comp_iff' hΦb, ContinuousLinearMap.isUnit_iff_bijective]

/-- **Solvability is the invertibility of the derivative of the exponential:** for Hermitian `H`, the
derivative of `X ↦ e^{-iX}` at `H` is invertible iff no eigenvalue difference of `H` lies in `2π(ℤ ∖ {0})`. -/
theorem bijective_evolDeriv_iff_nonAliased [NeZero d] {H : 𝕄} (hH : H.IsHermitian) :
    Function.Bijective (evolDeriv H) ↔ NonAliased hH :=
  (bijective_evolDeriv_iff_isUnit_cellAvgL H).trans (isUnit_cellAvgL_iff_nonAliased hH)

end RoundedClocksExt
