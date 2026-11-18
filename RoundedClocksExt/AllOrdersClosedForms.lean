/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersSecondOrder

/-!
# All orders: Proposition `12` with the canonical eigenbasis

`AllOrdersFirstOrder`/`AllOrdersSecondOrder` state Proposition `12` for any unitary diagonalization
`H(s) = U D U⋆` given as data. Here the same statements with the eigenbasis supplied by Mathlib's
spectral theorem (`Matrix.IsHermitian.eigenvectorUnitary`, `eigenvalues`), under the standing
hypotheses of the note only (Hermitian on `D`, eigenvalue differences `≤ w < 2π`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **Proposition `12`, first order:** `Φ₁ = -i [H, N(ad_H) H']`, eigenbasis from the spectral theorem. -/
theorem PhiOn_one_eq_commutator_of_hermitian {D : Set ℝ} (H : ℝ → 𝕄)
    (hH : ∀ s ∈ D, (H s).IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ D) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    {s : ℝ} (hs : s ∈ D) :
    PhiOn D H 1 s = (-I) • (H s * adFun ((hH s hs).eigenvectorUnitary : 𝕄) (hH s hs).eigenvalues Nfun
      (derivWithin H D s) - adFun ((hH s hs).eigenvectorUnitary : 𝕄) (hH s hs).eigenvalues Nfun
        (derivWithin H D s) * H s) :=
  PhiOn_one_eq_commutator D H s (Unitary.coe_star_mul_self _) (Unitary.coe_mul_star_self _)
    (eigen_decomp_of_isHermitian (hH s hs)) (fun p q ↦ (hwidth s hs p q).trans_lt hw)

/-- **Proposition `12`, first order, multiplier form:** `(U⋆ Φ₁ U)_{pq} = i (S'/S)(λ_p - λ_q) (U⋆ H' U)_{pq}`. -/
theorem PhiOn_one_eigen_entry_of_hermitian {D : Set ℝ} (H : ℝ → 𝕄)
    (hH : ∀ s ∈ D, (H s).IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ D) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    {s : ℝ} (hs : s ∈ D) (p q : Fin d) :
    (star ((hH s hs).eigenvectorUnitary : 𝕄) * PhiOn D H 1 s * ((hH s hs).eigenvectorUnitary : 𝕄)) p q =
      I * (cellSinc' ((hH s hs).eigenvalues p - (hH s hs).eigenvalues q) /
        cellSinc ((hH s hs).eigenvalues p - (hH s hs).eigenvalues q)) *
        (star ((hH s hs).eigenvectorUnitary : 𝕄) * derivWithin H D s *
          ((hH s hs).eigenvectorUnitary : 𝕄)) p q :=
  PhiOn_one_eigen_entry D H s (Unitary.coe_star_mul_self _) (Unitary.coe_mul_star_self _)
    (eigen_decomp_of_isHermitian (hH s hs)) (fun p q ↦ (hwidth s hs p q).trans_lt hw) p q

/-- **Proposition `12`, second order**, eigenbasis from the spectral theorem. -/
theorem PhiOn_two_eq_of_hermitian {D : Set ℝ} (H : ℝ → 𝕄)
    (hH : ∀ s ∈ D, (H s).IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ D) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    {s : ℝ} (hs : s ∈ D) :
    PhiOn D H 2 s = cellAvgInv (H s)
      ((1 / 2 : ℂ) • adFunC ((hH s hs).eigenvectorUnitary : 𝕄) (hH s hs).eigenvalues cellSinc''
          (iteratedDerivWithin 2 H D s) +
        I • adFunC ((hH s hs).eigenvectorUnitary : 𝕄) (hH s hs).eigenvalues cellSinc'
          (derivWithin (PhiOn D H 1) D s) +
        (I / 2) • ∫ τ₁ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ∫ τ₂ in (-1 / 2 : ℝ)..τ₁,
          (uCoeffOn D H (truncPhiOn D H 2) 1 s τ₁ * uCoeffOn D H (truncPhiOn D H 2) 1 s τ₂ -
            uCoeffOn D H (truncPhiOn D H 2) 1 s τ₂ * uCoeffOn D H (truncPhiOn D H 2) 1 s τ₁)) :=
  PhiOn_two_eq H hH hw hwidth hs (Unitary.coe_star_mul_self _) (Unitary.coe_mul_star_self _)
    (eigen_decomp_of_isHermitian (hH s hs)) (fun p q ↦ (hwidth s hs p q).trans_lt hw)

end RoundedClocksExt
