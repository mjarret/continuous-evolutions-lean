/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersMagnus

/-!
# Magnus form of the corrections under non-aliasing only

Driver 8 TODO (INTENT 2026-11-15 10:18, item (i)): `PhiMagnus_eq_PhiOn` with the width hypotheses `hw`, `hwidth`
replaced by non-aliasing, `IsUnit (cellAvgL (H s))` on `D`. The proof is the old one: the lower cell coefficients
vanish (`cellCoeffOn_PhiOn_eq_zero_of_isUnit`), so the Magnus coefficient is `i` times the Dyson coefficient
(`logCoeff_succ_eq_of_lower`), and the inverse cell average is linear. No Hermiticity is needed.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `Ωₙ₊₁|_{Φₙ₊₁=0} = i cₙ₊₁|_{Φₙ₊₁=0}` under non-aliasing. -/
theorem magnusOn_truncPhiOn_eq_of_isUnit {D : Set ℝ} (H : ℝ → 𝕄)
    (hunit : ∀ s ∈ D, IsUnit (cellAvgL (H s))) (n : ℕ) {s : ℝ} (hs : s ∈ D) :
    magnusOn D H (truncPhiOn D H (n + 1)) (n + 1) s =
      I • cellCoeffOn D H (truncPhiOn D H (n + 1)) (n + 1) s := by
  have hlow : ∀ q, 1 ≤ q → q < n + 1 → cellCoeffOn D H (truncPhiOn D H (n + 1)) q s = 0 := by
    intro q hq1 hq2
    rw [← cellCoeffOn_PhiOn_eq_zero_of_isUnit H hunit q hq1 s hs]
    unfold cellCoeffOn
    exact dysonOn_congr H hs q
      (fun l _ hl x _ ↦ congrFun (truncPhiOn_eq_PhiOn D H (show l < n + 1 by omega)) x) _
  unfold magnusOn
  rw [logCoeff_succ_eq_of_lower n hlow]

/-- **Magnus form = Dyson form, under non-aliasing only.** On `D`, `Φₙ = -κ([H,·]) Ωₙ|_{Φₙ=0}` produces exactly
`PhiOn D H n`. No width bound. -/
theorem PhiMagnus_eq_PhiOn_of_isUnit {D : Set ℝ} (H : ℝ → 𝕄)
    (hunit : ∀ s ∈ D, IsUnit (cellAvgL (H s))) :
    ∀ n, EqOn (PhiMagnus D H n) (PhiOn D H n) D := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => intro s _; rw [PhiMagnus_zero, PhiOn_zero]
    | succ n =>
      intro s hs
      rw [PhiMagnus_succ, PhiOn_succ]
      have hagree : ∀ l, 1 ≤ l → l ≤ n + 1 →
          EqOn (truncPhiMagnus D H (n + 1) l) (truncPhiOn D H (n + 1) l) D := by
        intro l _ _ x hx
        unfold truncPhiMagnus truncPhiOn
        split_ifs with h
        · exact ih l h hx
        · rfl
      have hcq : ∀ q, 1 ≤ q → q ≤ n + 1 → cellCoeffOn D H (truncPhiMagnus D H (n + 1)) q s =
          cellCoeffOn D H (truncPhiOn D H (n + 1)) q s := fun q _ hq ↦ by
        unfold cellCoeffOn
        exact dysonOn_congr H hs q (fun l hl1 hl2 ↦ hagree l hl1 (by omega)) _
      have hc : magnusOn D H (truncPhiMagnus D H (n + 1)) (n + 1) s =
          magnusOn D H (truncPhiOn D H (n + 1)) (n + 1) s :=
        congrArg (fun X : 𝕄 ↦ I • X) (logCoeff_congr (n + 1) hcq)
      rw [hc, magnusOn_truncPhiOn_eq_of_isUnit H hunit n hs, cellAvgInv_smul (hunit s hs), neg_smul]

/-- Globally: the Magnus-form recursion is `Phi` under non-aliasing at every `s`. -/
theorem PhiMagnus_univ_eq_Phi_of_isUnit (H : ℝ → 𝕄) (hunit : ∀ s, IsUnit (cellAvgL (H s))) (n : ℕ) :
    PhiMagnus univ H n = Phi H n := by
  rw [← PhiOn_univ]
  exact funext fun s ↦ PhiMagnus_eq_PhiOn_of_isUnit H (fun s _ ↦ hunit s) n (mem_univ s)

end RoundedClocksExt
