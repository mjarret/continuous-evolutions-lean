/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import UnitaryProducts.PaperProof.ClosedCellCorrector
public import UnitaryProducts.Prose.UnitStepsWalks

/-! # Matrix forms of the series calculations in Appendix A -/
@[expose] public section
open scoped BigOperators Matrix.Norms.L2Operator
open Complex Real Set Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper.UnitStepsProse
noncomputable section
namespace UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ


/-- Powers of the commutator in any unitary diagonalization, not a selected
basis. This makes the basis-independence assertion precise. -/
theorem ad_power_arbitrary_eigenbasis_entry (Ω E : 𝕄) (U : Matrix.unitaryGroup (Fin d) ℂ)
    (ev : Fin d → ℝ)
    (hdiag : star (U : 𝕄) * Ω * (U : 𝕄) = diagonal (fun p ↦ (ev p : ℂ)))
    (n : ℕ) (p q : Fin d) :
    (star (U : 𝕄) * (adL Ω ^ n) E * (U : 𝕄)) p q =
      ((ev p - ev q : ℝ) : ℂ) ^ n * (star (U : 𝕄) * E * (U : 𝕄)) p q :=
  adL_pow_entry U ev hdiag E n p q

/-- The Section 4.1 multiplier `frameOp Ω E` has entries `N(evp-evq) E_pq`
in every unitary eigenbasis. Its definition is therefore independent of the basis. -/
theorem frameOp_arbitrary_eigenbasis_entry [NeZero d] {Ω : 𝕄}
    (hΩ : Ω.IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w)
    (E : 𝕄) (U : Matrix.unitaryGroup (Fin d) ℂ) (ev : Fin d → ℝ)
    (hdiag : star (U : 𝕄) * Ω * (U : 𝕄) = diagonal (fun p ↦ (ev p : ℂ)))
    (hev : ∀ p q, |ev p - ev q| < 2 * π) (p q : Fin d) :
    (star (U : 𝕄) * frameOp Ω E * (U : 𝕄)) p q =
      (frameMult (ev p - ev q) : ℂ) * (star (U : 𝕄) * E * (U : 𝕄)) p q :=
  frameOp_entry ((show ‖adL Ω‖ ≤ w by simpa using ad_power_norm_le hΩ hwidth 1).trans_lt hw)
    U ev hdiag E (hev p q)

end UnitaryProducts.PaperProof
