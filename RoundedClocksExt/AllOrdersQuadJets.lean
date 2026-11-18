/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersQuadLeading
public import RoundedClocksExt.AllOrdersLinearCoef

/-!
# Target G2, second order: the coefficient identity as a sum of leading operators on the jets

The order-`m` coefficient identity (`linear_identity_coeff`) is written through the two conjugated cell values of
`κ_m(s, τ) = Σ_{n+j=m} τ^j/j! Φ_n^{(j)}(s)`. Expanding the sum, it is exactly
`Σ_{n+j=m} E_j(A) Φ_n^{(j)}(s) = δ_{m,1} S(A) H′(s)` with the leading operators `E_j` (`leadOp`), the form that the
differentiated identity (`sum_leadOp_deriv_balance_cellAvg`) takes as its hypothesis.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator ContDiff
open Complex Matrix Finset
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- One Taylor term: `E_j(A) Y = e^{iA/2}((½)^j/j! Y) − e^{−iA/2}((−½)^j/j! Y)`. -/
theorem leadOp_eq_conjH_taylor (j : ℕ) (H Y : 𝕄) :
    leadOp j H Y = conjH H ((((1 / 2 : ℝ) ^ j / j.factorial : ℝ) : ℂ) • Y) (1 / 2)
      - conjH H ((((-1 / 2 : ℝ) ^ j / j.factorial : ℝ) : ℂ) • Y) (-1 / 2) := by
  rw [conjH_smul, conjH_smul, leadOp, smul_sub, smul_smul, smul_smul]
  congr 2 <;> push_cast <;> ring

/-- The two conjugated cell values of `κ_m` are the sum of the leading operators on the jets:
`e^{iA/2} κ_m(s,½) − e^{−iA/2} κ_m(s,−½) = E_m(A) H^{(m)}(s) + Σ_{l=1}^{m} E_{m−l}(A) Φ_l^{(m−l)}(s)`. -/
theorem conjH_vCoeff_sub_eq_leadOp_sum (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (m : ℕ) (s : ℝ) :
    conjH (H s) (vCoeff H Φ m s (1 / 2)) (1 / 2) - conjH (H s) (vCoeff H Φ m s (-1 / 2)) (-1 / 2)
      = leadOp m (H s) (iteratedDeriv m H s)
        + ∑ l ∈ Icc 1 m, leadOp (m - l) (H s) (iteratedDeriv (m - l) (Φ l) s) := by
  simp only [vCoeff, conjH_add, conjH_sum, leadOp_eq_conjH_taylor, Finset.sum_sub_distrib]
  abel

/-- **The coefficient identity in leading-operator form (Lean).** Under non-aliasing, for `H` `C^∞` and Hermitian
and the canonical corrections `Φ = PhiOn Set.univ H`, at every order `m ≥ 1`:
`E_m(A) H^{(m)}(s) + Σ_{l=1}^{m} E_{m−l}(A) Φ_l^{(m−l)}(s) = δ_{m,1} S(A) H′(s)`, `A = ad_{H(s)}`. No width bound. -/
theorem linear_identity_leadOp [NeZero d] {H : ℝ → 𝕄} (hH : ContDiff ℝ ∞ H) (hherm : ∀ s, (H s).IsHermitian)
    (hunit : ∀ s, IsUnit (cellAvgL (H s))) {m : ℕ} (hm : 1 ≤ m) (s : ℝ) :
    leadOp m (H s) (iteratedDeriv m H s)
        + ∑ l ∈ Icc 1 m, leadOp (m - l) (H s) (iteratedDeriv (m - l) (PhiOn Set.univ H l) s)
      = if m = 1 then cellAvg (H s) (deriv H s) else 0 := by
  rw [← conjH_vCoeff_sub_eq_leadOp_sum]
  exact linear_identity_coeff hH hherm hunit hm s

end RoundedClocksExt
