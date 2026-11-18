/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDiscreteNFPerturb

/-!
# Target G3: the discrete normal form with unit-modulus phases

normalform.tex, `sec:discretenf`, the renormalization step of `eq:omegadnf`. The truncated diagonal factor `D_k` of the
discrete normal form has entries of modulus `1 + O(ε^{K+1})`, so the contraction hypothesis `‖E_k D_k‖ ≤ 1` of
`clock_phases_approx` fails for it. Here every norm hypothesis is discharged by unitarity: the frames are unitary,
`|e_kp| = 1`, and the truncated phases `δ_k` are replaced by ANY unit-modulus `u_k` (e.g. `δ/|δ|`), at the extra
cost `‖B_{k+1}‖ max_p |δ_kp − u_kp|` per step.

* `norm_le_one_of_unitary`, `norm_diagonal_le`: operator-norm bounds for unitaries and diagonal matrices.
* `clock_phases_unit`: `‖V_N A_0 B_0 − A_N B_N diag(∏_k e_kp u_kp)‖ ≤ Σ_k (‖R_k‖ + ‖B_{k+1}‖ η_k)`.
* `norm_sub_normalize`: `|δ − δ/|δ|| = ||δ| − 1|`, so `u = δ/|δ|` costs `η_k = max_p ||δ_kp| − 1|`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator
open Complex Matrix

set_option linter.style.longLine false

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- A matrix with `U Uᴴ = 1` has operator norm at most one. -/
theorem norm_le_one_of_unitary {U : 𝕄} (hU : U * Uᴴ = 1) : ‖U‖ ≤ 1 := by
  have h : ‖Uᴴ‖ * ‖Uᴴ‖ = ‖(1 : 𝕄)‖ := by
    rw [← CStarRing.norm_star_mul_self]; simp [Matrix.star_eq_conjTranspose, hU]
  have h1 := norm_one_matrix_le (d := d)
  have h2 : ‖Uᴴ‖ ≤ 1 := by nlinarith [norm_nonneg Uᴴ]
  simpa [← Matrix.star_eq_conjTranspose, norm_star] using h2

/-- A diagonal matrix whose entries are bounded by `η` has operator norm at most `η`. -/
theorem norm_diagonal_le (v : Fin d → ℂ) {η : ℝ} (hη : 0 ≤ η) (hv : ∀ p, ‖v p‖ ≤ η) : ‖diagonal v‖ ≤ η := by
  rw [Matrix.l2_opNorm_diagonal]; exact (pi_norm_le_iff_of_nonneg hη).mpr hv

/-- **The clock as a product of unit-modulus phases.** Unitary frames `A_k`, unit-modulus eigenphases `e_kp`, any
gauges `B_k`, any diagonal factors `δ_k` (e.g. the truncated discrete normal form) and any unit-modulus `u_k` with
`|δ_kp − u_kp| ≤ η_k`: `‖V_N A_0 B_0 − A_N B_N diag(∏_k e_kp u_kp)‖ ≤ Σ_{k<N} (‖R_k‖ + ‖B_{k+1}‖ η_k)`, where
`R_k = O_k E_k B_k − B_{k+1} E_k D_k` is the residual of the step equation. -/
theorem clock_phases_unit (A B : ℕ → 𝕄) (e δ u : ℕ → Fin d → ℂ) (η : ℕ → ℝ) (hA : ∀ k, A k * (A k)ᴴ = 1)
    (he : ∀ k p, ‖e k p‖ = 1) (hu : ∀ k p, ‖u k p‖ = 1) (N : ℕ) (hη : ∀ k < N, 0 ≤ η k)
    (hδ : ∀ k < N, ∀ p, ‖δ k p - u k p‖ ≤ η k) :
    ‖stepProd (fun k ↦ A k * diagonal (e k) * (A k)ᴴ) N * (A 0 * B 0) -
        A N * B N * diagonal (fun p ↦ ∏ k ∈ Finset.range N, (e k p * u k p))‖ ≤
      ∑ k ∈ Finset.range N,
        (‖(A (k + 1))ᴴ * A k * diagonal (e k) * B k - B (k + 1) * (diagonal (e k) * diagonal (δ k))‖ +
          ‖B (k + 1)‖ * η k) := by
  have hE : ∀ k, ‖diagonal (e k)‖ ≤ 1 := fun k ↦ norm_diagonal_le _ zero_le_one fun p ↦ (he k p).le
  have hO : ∀ k, ‖(A (k + 1))ᴴ * A k * diagonal (e k)‖ ≤ 1 := by
    intro k
    have hAk : ‖A k‖ ≤ 1 := norm_le_one_of_unitary (hA k)
    have hA1 : ‖(A (k + 1))ᴴ‖ ≤ 1 := by
      rw [← Matrix.star_eq_conjTranspose, norm_star]; exact norm_le_one_of_unitary (hA (k + 1))
    calc _ ≤ ‖(A (k + 1))ᴴ‖ * ‖A k‖ * ‖diagonal (e k)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * 1 * 1 := by gcongr; exact hE k
      _ = 1 := by ring
  have hD : ∀ k, ‖diagonal (e k) * diagonal (u k)‖ ≤ 1 := by
    intro k
    rw [diagonal_mul_diagonal]
    exact norm_diagonal_le _ zero_le_one fun p ↦ by rw [norm_mul, he, hu, one_mul]
  refine (clock_phases_approx A B e u hA N (norm_le_one_of_unitary (hA N)) hO hD).trans ?_
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk := Finset.mem_range.mp hk
  have hid : (A (k + 1))ᴴ * A k * diagonal (e k) * B k - B (k + 1) * (diagonal (e k) * diagonal (u k)) =
      ((A (k + 1))ᴴ * A k * diagonal (e k) * B k - B (k + 1) * (diagonal (e k) * diagonal (δ k))) +
        B (k + 1) * (diagonal (e k) * diagonal (fun p ↦ δ k p - u k p)) := by
    have : diagonal (fun p ↦ δ k p - u k p) = diagonal (δ k) - diagonal (u k) := by
      rw [← diagonal_sub]
    rw [this, Matrix.mul_sub, Matrix.mul_sub]; abel
  rw [hid]
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  calc _ ≤ ‖B (k + 1)‖ * (‖diagonal (e k)‖ * ‖diagonal (fun p ↦ δ k p - u k p)‖) :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ ‖B (k + 1)‖ * (1 * η k) := by
        gcongr
        · exact hE k
        · exact norm_diagonal_le _ (hη k hk) (hδ k hk)
    _ = ‖B (k + 1)‖ * η k := by ring

/-- Renormalizing a nonzero complex number to modulus one moves it by `||δ| − 1|`. -/
theorem norm_sub_normalize {δ : ℂ} (hδ : δ ≠ 0) : ‖δ - δ / (‖δ‖ : ℂ)‖ = |‖δ‖ - 1| := by
  have hn : (‖δ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hδ
  have : δ - δ / (‖δ‖ : ℂ) = δ / (‖δ‖ : ℂ) * ((‖δ‖ : ℂ) - 1) := by field_simp
  rw [this, norm_mul, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hδ), one_mul]
  rw [show ((‖δ‖ : ℂ) - 1) = ((‖δ‖ - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs]

/-- The renormalized phase has modulus one. -/
theorem norm_normalize {δ : ℂ} (hδ : δ ≠ 0) : ‖δ / (‖δ‖ : ℂ)‖ = 1 := by
  rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hδ)]

end RoundedClocksExt
