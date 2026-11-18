/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDiscreteNFTelescope

/-!
# Target G3: the discrete normal form with residuals (discrete Duhamel estimate)

normalform.tex, `sec:discretenf`, the perturbation step of `eq:omegadnf`. The truncated discrete normal form solves the
step equation `O_k E_k B_k = B_{k+1} E_k D_k` only up to a residual `R_k`. If both sides' steps are contractions
(operator norm `≤ 1`), the telescoped identity `clock_telescope` holds up to the SUM of the residual norms; with `N`
steps and residuals `≤ c` the error is `≤ N c` (so `N = T` steps of residual `O(T^{-(K+1)})` give `O(T^{-K})`).

* `stepProd_norm_le`: a product of contractions is a contraction.
* `clock_telescope_approx`: `‖(∏ M_k) B_0 − B_N (∏ N_k)‖ ≤ Σ_k ‖M_k B_k − B_{k+1} N_k‖`.
* `clock_phases_approx`: the clock version: `‖V_N A_0 B_0 − A_N B_N diag(∏_k (E_k)_pp (D_k)_pp)‖ ≤ Σ_k ‖R_k‖`.
* `clock_phases_approx_uniform`: residuals `≤ c` give the bound `N c`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator
open Complex Matrix

set_option linter.style.longLine false

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The identity matrix has operator norm at most one (it is `0` when `d = 0`). -/
theorem norm_one_matrix_le : ‖(1 : 𝕄)‖ ≤ 1 := by
  have h : ‖(1 : 𝕄)‖ = ‖(1 : 𝕄)‖ * ‖(1 : 𝕄)‖ := by
    simpa using (CStarRing.norm_star_mul_self (x := (1 : 𝕄)))
  nlinarith [norm_nonneg (1 : 𝕄)]

/-- A product of contractions is a contraction. -/
theorem stepProd_norm_le (M : ℕ → 𝕄) (hM : ∀ k, ‖M k‖ ≤ 1) (n : ℕ) : ‖stepProd M n‖ ≤ 1 := by
  induction n with
  | zero => exact norm_one_matrix_le
  | succ n ih =>
    calc ‖stepProd M (n + 1)‖ = ‖M n * stepProd M n‖ := rfl
      _ ≤ ‖M n‖ * ‖stepProd M n‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul (hM n) ih (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- **Discrete Duhamel estimate.** For contractions `M_k`, `N_k` and any `B_k`,
`‖(M_{n−1} ⋯ M_0) B_0 − B_n (N_{n−1} ⋯ N_0)‖ ≤ Σ_{k<n} ‖M_k B_k − B_{k+1} N_k‖`. -/
theorem clock_telescope_approx (M B N : ℕ → 𝕄) (hM : ∀ k, ‖M k‖ ≤ 1) (hN : ∀ k, ‖N k‖ ≤ 1) (n : ℕ) :
    ‖stepProd M n * B 0 - B n * stepProd N n‖ ≤
      ∑ k ∈ Finset.range n, ‖M k * B k - B (k + 1) * N k‖ := by
  induction n with
  | zero => simp [stepProd]
  | succ n ih =>
    have hid : stepProd M (n + 1) * B 0 - B (n + 1) * stepProd N (n + 1) =
        M n * (stepProd M n * B 0 - B n * stepProd N n) +
          (M n * B n - B (n + 1) * N n) * stepProd N n := by
      simp only [stepProd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    rw [hid, Finset.sum_range_succ]
    have h1 : ‖M n * (stepProd M n * B 0 - B n * stepProd N n)‖ ≤
        ‖stepProd M n * B 0 - B n * stepProd N n‖ :=
      (norm_mul_le _ _).trans (by
        simpa using mul_le_mul_of_nonneg_right (hM n) (norm_nonneg (stepProd M n * B 0 - B n * stepProd N n)))
    have h2 : ‖(M n * B n - B (n + 1) * N n) * stepProd N n‖ ≤ ‖M n * B n - B (n + 1) * N n‖ :=
      (norm_mul_le _ _).trans (by
        simpa using mul_le_mul_of_nonneg_left (stepProd_norm_le N hN n) (norm_nonneg (M n * B n - B (n + 1) * N n)))
    exact (norm_add_le _ _).trans (by linarith)

/-- **The clock as a product of phases, up to the residuals.** Unitary frames `A_k` with `‖A_N‖ ≤ 1`, frame-overlap
steps `O_k E_k` and diagonal steps `E_k D_k` of norm `≤ 1`, any gauges `B_k`:
`‖V_N A_0 B_0 − A_N B_N diag(∏_k (E_k)_pp (D_k)_pp)‖ ≤ Σ_k ‖O_k E_k B_k − B_{k+1} E_k D_k‖`. -/
theorem clock_phases_approx (A B : ℕ → 𝕄) (e δ : ℕ → Fin d → ℂ) (hA : ∀ k, A k * (A k)ᴴ = 1) (N : ℕ)
    (hAN : ‖A N‖ ≤ 1)
    (hO : ∀ k, ‖(A (k + 1))ᴴ * A k * diagonal (e k)‖ ≤ 1)
    (hD : ∀ k, ‖diagonal (e k) * diagonal (δ k)‖ ≤ 1) :
    ‖stepProd (fun k ↦ A k * diagonal (e k) * (A k)ᴴ) N * (A 0 * B 0) -
        A N * B N * diagonal (fun p ↦ ∏ k ∈ Finset.range N, (e k p * δ k p))‖ ≤
      ∑ k ∈ Finset.range N,
        ‖(A (k + 1))ᴴ * A k * diagonal (e k) * B k - B (k + 1) * (diagonal (e k) * diagonal (δ k))‖ := by
  rw [clock_eigenframe A _ hA N]
  have hP := stepProd_diagonal (fun k p ↦ e k p * δ k p) N
  have hT := clock_telescope_approx (fun k ↦ (A (k + 1))ᴴ * A k * diagonal (e k)) B
    (fun k ↦ diagonal (e k) * diagonal (δ k)) hO hD N
  simp only [diagonal_mul_diagonal] at hT hP ⊢
  rw [← hP]
  have h0 : (A 0)ᴴ * A 0 = 1 := mul_eq_one_comm.mp (hA 0)
  have hid : A N * stepProd (fun k ↦ (A (k + 1))ᴴ * A k * diagonal (e k)) N * (A 0)ᴴ * (A 0 * B 0) -
        A N * B N * stepProd (fun k ↦ diagonal fun p ↦ e k p * δ k p) N =
      A N * (stepProd (fun k ↦ (A (k + 1))ᴴ * A k * diagonal (e k)) N * B 0 -
        B N * stepProd (fun k ↦ diagonal fun p ↦ e k p * δ k p) N) := by
    calc _ = A N * stepProd (fun k ↦ (A (k + 1))ᴴ * A k * diagonal (e k)) N * ((A 0)ᴴ * A 0) * B 0 -
          A N * B N * stepProd (fun k ↦ diagonal fun p ↦ e k p * δ k p) N := by
            simp only [Matrix.mul_assoc]
      _ = _ := by rw [h0, Matrix.mul_one, Matrix.mul_sub]; simp only [Matrix.mul_assoc]
  rw [hid]
  refine (norm_mul_le _ _).trans ?_
  have := mul_le_mul_of_nonneg_right hAN
    (norm_nonneg (stepProd (fun k ↦ (A (k + 1))ᴴ * A k * diagonal (e k)) N * B 0 -
        B N * stepProd (fun k ↦ diagonal fun p ↦ e k p * δ k p) N))
  linarith

/-- Residuals `≤ c` at every step: the clock is a product of phases up to `N c`. -/
theorem clock_phases_approx_uniform (A B : ℕ → 𝕄) (e δ : ℕ → Fin d → ℂ) (hA : ∀ k, A k * (A k)ᴴ = 1) (N : ℕ)
    (hAN : ‖A N‖ ≤ 1)
    (hO : ∀ k, ‖(A (k + 1))ᴴ * A k * diagonal (e k)‖ ≤ 1)
    (hD : ∀ k, ‖diagonal (e k) * diagonal (δ k)‖ ≤ 1) (c : ℝ)
    (hR : ∀ k < N, ‖(A (k + 1))ᴴ * A k * diagonal (e k) * B k - B (k + 1) * (diagonal (e k) * diagonal (δ k))‖ ≤ c) :
    ‖stepProd (fun k ↦ A k * diagonal (e k) * (A k)ᴴ) N * (A 0 * B 0) -
        A N * B N * diagonal (fun p ↦ ∏ k ∈ Finset.range N, (e k p * δ k p))‖ ≤ N * c := by
  refine (clock_phases_approx A B e δ hA N hAN hO hD).trans ?_
  calc _ ≤ ∑ _k ∈ Finset.range N, c := Finset.sum_le_sum fun k hk ↦ hR k (Finset.mem_range.mp hk)
    _ = N * c := by simp

end RoundedClocksExt
