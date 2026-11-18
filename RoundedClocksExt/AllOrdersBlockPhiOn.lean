/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersCoupled

/-!
# Target H3: the canonical corrections of a block-diagonal family are block diagonal

If every `H(s)` commutes with a fixed family of matrices `P_i` (for example the diagonal matrix units, so that `H` is
a diagonal family), and the family is non-aliased, then every canonical correction `Φ_n(s)` commutes with every `P_i`
(`blockComm_PhiOn`). No projection property of the `P_i` is needed. The key step: the inverse cell average of a
matrix commuting with `P_i` commutes with `P_i` (`blockComm_cellAvgInv`), because `S(ad_H)` commutes with left and
right multiplication by `P_i` and is injective. Used for H3 with `P_i = E_ii`: corrections of a diagonal family are
diagonal (`PhiOn_diagonal_of_diagonal`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Corrector

noncomputable section

namespace RoundedClocksExt

variable {d r : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem cellAvg_mul_left {H P : 𝕄} (h : P * H = H * P) (X : 𝕄) : cellAvg H (P * X) = P * cellAvg H X := by
  unfold cellAvg
  have hc : ∀ τ, conjH H (P * X) τ = P * conjH H X τ := fun τ ↦ by
    unfold conjH
    rw [← Matrix.mul_assoc, ← (commute_evol_right h (-τ)).eq, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  simp only [hc]
  exact ((ContinuousLinearMap.mul ℝ 𝕄) P).intervalIntegral_comp_comm
    ((continuous_conjH H X).intervalIntegrable (μ := MeasureTheory.volume) _ _)

theorem cellAvg_mul_right {H P : 𝕄} (h : P * H = H * P) (X : 𝕄) : cellAvg H (X * P) = cellAvg H X * P := by
  unfold cellAvg
  have hc : ∀ τ, conjH H (X * P) τ = conjH H X τ * P := fun τ ↦ by
    unfold conjH
    rw [show evol H (-τ) * (X * P) * evol H τ = evol H (-τ) * X * (P * evol H τ) by simp only [Matrix.mul_assoc],
      (commute_evol_right h τ).eq, ← Matrix.mul_assoc]
  simp only [hc]
  exact ((ContinuousLinearMap.mul ℝ 𝕄).flip P).intervalIntegral_comp_comm
    ((continuous_conjH H X).intervalIntegrable (μ := MeasureTheory.volume) _ _)

/-- **The inverse cell average preserves commutation.** If `H` and `Y` commute with every `P_i` and `S(ad_H)` is
invertible, then `S(ad_H)⁻¹ Y` commutes with every `P_i`. -/
theorem blockComm_cellAvgInv {P : Fin r → 𝕄} {H : 𝕄} (hH : BlockComm P H) (hu : IsUnit (cellAvgL H)) {Y : 𝕄}
    (hY : BlockComm P Y) : BlockComm P (cellAvgInv H Y) := fun i ↦ by
  set X := cellAvgInv H Y
  have hLX : cellAvgL H X = Y := cellAvgL_cellAvgInv hu Y
  have hZ : cellAvgL H (P i * X - X * P i) = 0 := by
    rw [map_sub, cellAvgL_apply, cellAvgL_apply, cellAvg_mul_left (hH i), cellAvg_mul_right (hH i),
      ← cellAvgL_apply, hLX, hY i, sub_self]
  have h0 := cellAvgInv_cellAvgL hu (P i * X - X * P i)
  rw [hZ, map_zero] at h0
  exact sub_eq_zero.mp h0.symm

/-- **The corrections of a block-diagonal family are block diagonal.** For `H` smooth on `ℝ`, non-aliased at every
point and commuting with every `P_i` at every time, every `Φ_n(s)` commutes with every `P_i`. -/
theorem blockComm_PhiOn {P : Fin r → 𝕄} {H : ℝ → 𝕄} (hH : ContDiff ℝ ∞ H)
    (hunit : ∀ s, IsUnit (cellAvgL (H s))) (hc : ∀ s, BlockComm P (H s)) :
    ∀ n s, BlockComm P (PhiOn univ H n s) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => intro s; rw [PhiOn_zero]; exact BlockComm.zero
    | succ n =>
      intro s
      rw [PhiOn_succ]
      refine BlockComm.smul _ (blockComm_cellAvgInv (hc s) (hunit s) ?_)
      have hsm : ∀ l, ContDiffOn ℝ ∞ (truncPhiOn univ H (n + 1) l) univ := by
        intro l
        unfold truncPhiOn
        split_ifs
        · exact contDiffOn_PhiOn_of_isUnit uniqueDiffOn_univ H (fun s _ ↦ hunit s) hH.contDiffOn l
        · exact contDiffOn_const
      have hcomm : ∀ l, ∀ s ∈ univ, BlockComm P (truncPhiOn univ H (n + 1) l s) := by
        intro l s _
        unfold truncPhiOn
        split_ifs with hl
        · exact ih l hl s
        · exact BlockComm.zero
      exact blockComm_cellCoeffOn uniqueDiffOn_univ hH.contDiffOn hsm (fun s _ ↦ hc s) hcomm (mem_univ s) _ _

/-- A matrix commuting with all diagonal matrix units is diagonal: its off-diagonal entries vanish. -/
theorem offDiag_eq_zero_of_blockComm_single {X : 𝕄} (hX : BlockComm (fun i : Fin d ↦ (single i i 1 : 𝕄)) X)
    {p q : Fin d} (hpq : p ≠ q) : X p q = 0 := by
  have h := congrFun (congrFun (hX p) p) q
  simp only [single_mul_apply_same, one_mul] at h
  rw [Matrix.mul_apply] at h
  simp only [single_apply, mul_ite, mul_one, mul_zero] at h
  rw [Finset.sum_eq_zero fun j _ ↦ by rw [if_neg (by rintro ⟨rfl, rfl⟩; exact hpq rfl)]] at h
  exact h

/-- Diagonal matrices commute with the diagonal matrix units. -/
theorem blockComm_single_diagonal (y : Fin d → ℂ) : BlockComm (fun i : Fin d ↦ (single i i 1 : 𝕄)) (diagonal y) :=
  fun i ↦ by
    ext a b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [single_apply]
    split_ifs with hab
    · obtain ⟨rfl, rfl⟩ := hab; ring
    · simp

/-- **Corrections of a diagonal family are diagonal.** -/
theorem PhiOn_offDiag_eq_zero {H : ℝ → 𝕄} (hH : ContDiff ℝ ∞ H) (hunit : ∀ s, IsUnit (cellAvgL (H s)))
    {y : ℝ → Fin d → ℂ} (hdiag : ∀ s, H s = diagonal (y s)) (n : ℕ) (s : ℝ) {p q : Fin d} (hpq : p ≠ q) :
    PhiOn univ H n s p q = 0 :=
  offDiag_eq_zero_of_blockComm_single
    (blockComm_PhiOn hH hunit (fun s ↦ by rw [hdiag s]; exact blockComm_single_diagonal _) n s) hpq

end RoundedClocksExt
