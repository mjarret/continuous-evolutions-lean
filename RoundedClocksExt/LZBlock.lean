/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.LZSplit
public import RoundedClocksExt.AllOrdersOsc

/-!
# The 2×2 block-norm step of lz.tex

For the operator-norm display of Theorem `lz`: the antisymmetric pair `c e_pe_q^† − c̄ e_qe_p^†` (`p ≠ q`) has
`L²`-operator norm exactly `|c|`, so a matrix within `ε` of it has norm within `ε` of `|c|`. The frame matrix
`NZ̃(1)N − Z(1)` is such a matrix with `c = −N_ppN_qqẼ_pq(1)` up to the errors of `lz_chirp`; those errors are
entrywise, and `norm_le_sum_entries` converts entrywise bounds into an `L²`-operator bound.

* `pairMat`, `norm_pairMat`: `‖c E_pq − c̄ E_qp‖ = |c|`.
* `abs_norm_sub_pair_le`: `‖M − pairMat p q c‖ ≤ ε ⇒ |‖M‖ − |c|| ≤ ε`.
* `lz_opnorm`: with `lz_split`, `|‖V − X(1)‖ − |c|| ≤ R + ε`.
* `norm_le_sum_entries`: `‖M‖ ≤ ∑_{i,j} |M_ij|`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Complex Matrix

noncomputable section

namespace RoundedClocksExt.LZ

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The antisymmetric pair `c E_pq − c̄ E_qp`. -/
def pairMat (p q : Fin d) (c : ℂ) : 𝕄 := Matrix.single p q c - Matrix.single q p (star c)

/-- A matrix unit with entry `c` has operator norm `|c|`. -/
theorem norm_single (p q : Fin d) (c : ℂ) : ‖(Matrix.single p q c : 𝕄)‖ = ‖c‖ := by
  have h : (Matrix.single p q c : 𝕄) = c • Matrix.single p q (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [h, norm_smul, RoundedClocksExt.norm_single_one, mul_one]

/-- `‖M‖ ≤ ∑_{i,j} |M_ij|` for the `L²`-operator norm. -/
theorem norm_le_sum_entries (M : 𝕄) : ‖M‖ ≤ ∑ i, ∑ j, ‖M i j‖ := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_))
  exact norm_single i j (M i j)

/-- **The block-norm step.** For `p ≠ q`, `‖c E_pq − c̄ E_qp‖ = |c|`. -/
theorem norm_pairMat {p q : Fin d} (hpq : p ≠ q) (c : ℂ) : ‖pairMat p q c‖ = ‖c‖ := by
  have hstar : star (pairMat p q c) * pairMat p q c =
      Matrix.diagonal (Pi.single q (star c * c) + Pi.single p (c * star c)) := by
    rw [show Matrix.diagonal (Pi.single q (star c * c) + Pi.single p (c * star c)) =
        Matrix.diagonal (Pi.single q (star c * c)) + Matrix.diagonal (Pi.single p (c * star c)) from
        (Matrix.diagonal_add _ _).symm, Matrix.diagonal_single, Matrix.diagonal_single]
    simp only [pairMat, star_sub, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, star_star,
      sub_mul, mul_sub, Matrix.single_mul_single_same]
    simp [Matrix.single_mul_single_of_ne, hpq, hpq.symm]
  have hv : ‖(Pi.single q (star c * c) + Pi.single p (c * star c) : Fin d → ℂ)‖ = ‖c‖ * ‖c‖ := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_) ?_
    · by_cases hi : i = p
      · subst hi; simp [hpq]
      · by_cases hj : i = q
        · subst hj; simp [hi]
        · simp [hi, hj]; positivity
    · have := norm_le_pi_norm (Pi.single q (star c * c) + Pi.single p (c * star c) : Fin d → ℂ) p
      simpa [Pi.single_apply, hpq] using this
  have h := CStarRing.norm_star_mul_self (x := pairMat p q c)
  rw [hstar, Matrix.l2_opNorm_diagonal, hv] at h
  nlinarith [norm_nonneg (pairMat p q c), norm_nonneg c, sq_nonneg (‖pairMat p q c‖ - ‖c‖),
    sq_nonneg (‖pairMat p q c‖ + ‖c‖)]

/-- A matrix `ε`-close to the pair `c E_pq − c̄ E_qp` has operator norm within `ε` of `|c|`. -/
theorem abs_norm_sub_pair_le {p q : Fin d} (hpq : p ≠ q) (c : ℂ) (M : 𝕄) {ε : ℝ}
    (h : ‖M - pairMat p q c‖ ≤ ε) : |‖M‖ - ‖c‖| ≤ ε := by
  rw [← norm_pairMat hpq c]
  exact (abs_norm_sub_norm_le _ _).trans h

/-- **The operator-norm display reduced to one amplitude.** Under the hypotheses of `lz_split`, if the frame
difference `NZ̃(1)N − Z(1)` is within `ε` of the pair `c E_pq − c̄ E_qp`, then `‖V − X(1)‖` is within `R + ε` of
`|c|`. -/
theorem lz_opnorm (T : ℕ) (A1 Z Zt X1 Xt1 V : 𝕄) (hA1 : star A1 * A1 = 1) (Λ1 : Fin d → ℝ)
    (n : Fin d → ℤ) (hX1 : X1 = A1 * phaseDiag (T : ℝ) (fun p ↦ -Λ1 p) * Z)
    (hXt1 : Xt1 = A1 * phaseDiag (T : ℝ) (fun p ↦ -(Λ1 p - 2 * Real.pi * n p)) * Zt) {R ε : ℝ}
    (hV : ‖V - A1 * foldPhase n * star A1 * Xt1 * foldPhase n‖ ≤ R) {p q : Fin d} (hpq : p ≠ q) (c : ℂ)
    (hc : ‖foldPhase n * Zt * foldPhase n - Z - pairMat p q c‖ ≤ ε) :
    |‖V - X1‖ - ‖c‖| ≤ R + ε := by
  have h1 := (lz_split T A1 Z Zt X1 Xt1 V hA1 Λ1 n hX1 hXt1 hV p q).1
  have h2 := abs_norm_sub_pair_le hpq c _ hc
  calc |‖V - X1‖ - ‖c‖|
      = |(‖V - X1‖ - ‖foldPhase n * Zt * foldPhase n - Z‖) +
          (‖foldPhase n * Zt * foldPhase n - Z‖ - ‖c‖)| := by ring_nf
    _ ≤ R + ε := (abs_add_le _ _).trans (add_le_add h1 h2)

end RoundedClocksExt.LZ
