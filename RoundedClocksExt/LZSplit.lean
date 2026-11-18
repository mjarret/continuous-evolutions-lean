/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersResFrame

/-!
# The split eq:split of lz.tex

`X(1) = A(1)e^{-iTΛ(1)}Z(1)` is the evolution and `X̃(1) = A(1)e^{-iT(Λ(1)-2πn)}Z̃(1)` the evolution of the fold,
written in a common unitary frame `A` (with `A(0) = 1`). The product of `H` is `V = D(1) Ṽ D(0)^†` with
`D(1) = A(1)NA(1)^†`, `D(0) = N`, `N = diag(e^{-iπ n_p})`, and `Ṽ` the product of the fold. This file proves:

* `norm_entry_le_l2`: an entry is bounded by the `L²`-operator norm.
* `lz_split_eq`: the exact identity `A(1)NA(1)^† X̃(1) N − X(1) = A(1)e^{-iTΛ(1)}(NZ̃(1)N − Z(1))` at integer `T`.
* `lz_split`: if `‖V − A(1)NA(1)^† X̃(1) N‖ ≤ R` (the rounded-clock theorem for the fold), then
  `|‖V − X(1)‖ − ‖NZ̃(1)N − Z(1)‖| ≤ R`, `| |(A(1)^†V)_pq| − |N_pp N_qq Z̃(1)_pq| | ≤ R` and
  `|(A(1)^†X(1))_pq| = |Z(1)_pq|`. With `A(1)e_p = ψ_p(1)` and `e_q = ψ_q(0)` these are the second display of
  Theorem `lz` reduced to the frame, and its first display and the evolution's entry reduced to the frame.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Complex Real Matrix

noncomputable section

namespace RoundedClocksExt.LZ

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- An entry is bounded by the `L²`-operator norm. -/
theorem norm_entry_le_l2 (M : 𝕄) (i j : Fin d) : ‖M i j‖ ≤ ‖M‖ := by
  have h := Matrix.l2_opNorm_mulVec M (EuclideanSpace.single j (1 : ℂ))
  rw [EuclideanSpace.norm_single, norm_one, mul_one] at h
  refine le_trans (le_of_eq ?_) ((PiLp.norm_apply_le _ i).trans h)
  simp

theorem phaseDiag_unitary (T : ℝ) (Λ : Fin d → ℝ) : (phaseDiag T Λ : 𝕄) ∈ unitary 𝕄 := by
  have h1 : star (phaseDiag T Λ : 𝕄) * phaseDiag T Λ = 1 := by
    rw [star_phaseDiag, phaseDiag_neg_mul]
  exact Unitary.mem_iff.mpr ⟨h1, mul_eq_one_comm.mp h1⟩

/-- **eq:split, exact form.** -/
theorem lz_split_eq (T : ℕ) (A1 Z Zt X1 Xt1 : 𝕄) (hA1 : star A1 * A1 = 1) (Λ1 : Fin d → ℝ)
    (n : Fin d → ℤ) (hX1 : X1 = A1 * phaseDiag (T : ℝ) (fun p ↦ -Λ1 p) * Z)
    (hXt1 : Xt1 = A1 * phaseDiag (T : ℝ) (fun p ↦ -(Λ1 p - 2 * π * n p)) * Zt) :
    A1 * foldPhase n * star A1 * Xt1 * foldPhase n - X1 =
      A1 * phaseDiag (T : ℝ) (fun p ↦ -Λ1 p) * (foldPhase n * Zt * foldPhase n - Z) := by
  rw [hXt1, phaseDiag_fold, hX1]
  set E := phaseDiag (T : ℝ) (fun p ↦ -Λ1 p)
  set N := foldPhase n
  have hc : N * (E * (Zt * N)) = E * (N * (Zt * N)) := foldPhase_comm_phaseDiag n _ _ _
  calc A1 * N * star A1 * (A1 * E * Zt) * N - A1 * E * Z
      = A1 * (N * ((star A1 * A1) * (E * (Zt * N)))) - A1 * E * Z := by
        simp only [mul_assoc]
    _ = A1 * (E * (N * (Zt * N))) - A1 * E * Z := by rw [hA1, one_mul, hc]
    _ = A1 * E * (N * Zt * N - Z) := by simp only [mul_sub, mul_assoc]

/-- **eq:split with the rounded-clock error of the fold**, and its two consequences. -/
theorem lz_split (T : ℕ) (A1 Z Zt X1 Xt1 V : 𝕄) (hA1 : star A1 * A1 = 1) (Λ1 : Fin d → ℝ)
    (n : Fin d → ℤ) (hX1 : X1 = A1 * phaseDiag (T : ℝ) (fun p ↦ -Λ1 p) * Z)
    (hXt1 : Xt1 = A1 * phaseDiag (T : ℝ) (fun p ↦ -(Λ1 p - 2 * π * n p)) * Zt) {R : ℝ}
    (hV : ‖V - A1 * foldPhase n * star A1 * Xt1 * foldPhase n‖ ≤ R) (p q : Fin d) :
    |‖V - X1‖ - ‖foldPhase n * Zt * foldPhase n - Z‖| ≤ R ∧
    |‖(star A1 * V) p q‖ - ‖foldPhase n p p * foldPhase n q q * Zt p q‖| ≤ R ∧
    ‖(star A1 * X1) p q‖ = ‖Z p q‖ := by
  have hAu : A1 ∈ unitary 𝕄 := Unitary.mem_iff.mpr ⟨hA1, mul_eq_one_comm.mp hA1⟩
  set E := (phaseDiag (T : ℝ) (fun p ↦ -Λ1 p) : 𝕄)
  set N := foldPhase n
  have hE : E ∈ unitary 𝕄 := phaseDiag_unitary _ _
  have hkey := lz_split_eq T A1 Z Zt X1 Xt1 hA1 Λ1 n hX1 hXt1
  -- `V - X1 = (V - A1 N A1^† X̃ N) + A1 E (N Z̃ N - Z)`
  have hdec : V - X1 = (V - A1 * N * star A1 * Xt1 * N) + A1 * E * (N * Zt * N - Z) := by
    rw [← hkey]; abel
  have hnorm : ∀ M : 𝕄, ‖A1 * E * M‖ = ‖M‖ := fun M ↦ by
    rw [mul_assoc, CStarRing.norm_mem_unitary_mul _ hAu, CStarRing.norm_mem_unitary_mul _ hE]
  -- entries of `A1^† A1 E M = E M`
  have hEentry : ∀ (M : 𝕄), ‖(star A1 * (A1 * E * M)) p q‖ = ‖M p q‖ := fun M ↦ by
    rw [← mul_assoc, ← mul_assoc, hA1, one_mul]
    simp only [E, phaseDiag, diagonal_mul, norm_mul]
    rw [Complex.norm_exp]
    simp
  have hNN : ∀ M : 𝕄, (N * M * N) p q = N p p * N q q * M p q := fun M ↦ by
    simp only [N, foldPhase, diagonal_mul, mul_diagonal, diagonal_apply_eq]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hdec]
    refine abs_sub_le_iff.2 ⟨?_, ?_⟩
    · have := norm_add_le (V - A1 * N * star A1 * Xt1 * N) (A1 * E * (N * Zt * N - Z))
      rw [hnorm] at this; linarith
    · have := norm_sub_norm_le (A1 * E * (N * Zt * N - Z))
        (-(V - A1 * N * star A1 * Xt1 * N))
      rw [hnorm, sub_neg_eq_add, add_comm, norm_neg] at this; linarith
  · have hdec' : star A1 * V = star A1 * (V - A1 * N * star A1 * Xt1 * N) +
        star A1 * (A1 * E * (N * Zt * N)) := by
      rw [← mul_add]; congr 1
      have := hkey; rw [hX1] at this
      have h2 : A1 * N * star A1 * Xt1 * N = A1 * E * (N * Zt * N) := by
        have := congrArg (· + A1 * E * Z) this
        simp only [sub_add_cancel] at this
        rw [this, mul_sub, sub_add_cancel]
      rw [h2]; abel
    have hsmall : ‖(star A1 * (V - A1 * N * star A1 * Xt1 * N)) p q‖ ≤ R := by
      refine (norm_entry_le_l2 _ p q).trans ?_
      rw [CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hAu)]; exact hV
    rw [hdec', Matrix.add_apply]
    have hb : ‖(star A1 * (A1 * E * (N * Zt * N))) p q‖ = ‖N p p * N q q * Zt p q‖ := by
      rw [hEentry, hNN]
    rw [← hb]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [add_sub_cancel_right]; exact hsmall
  · rw [hX1]; exact hEentry Z

end RoundedClocksExt.LZ
