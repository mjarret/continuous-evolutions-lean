/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersKhatInverse
public import RoundedClocksExt.AllOrdersExpHermitianPart

/-!
# `κ̂(ad_X)` preserves Hermiticity; the Hermitian part is bounded by the function

Two small facts used by the iteration of Theorem `exp` (`analysis/higher-order/allorders.tex`, Section 3):

* `khatOp_isHermitian`: for Hermitian `X` and `Y` with `‖ad_X‖ < 2π`, `κ̂(ad_X) Y` is Hermitian
  (`(ad_X^n Y)† = (-1)^n ad_X^n Y`, and `κ̂` is even), so the correction `δE = -κ̂(ad_{H(z)}) G^h(z)` is
  Hermitian at real `z`;
* `norm_hermPart_le`: `‖G^h(z)‖ ≤ sup_{D(ρ)} ‖G‖` on `D(ρ)` (the domain is conjugation-invariant).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter Metric
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `(ad_X^n Y)† = (-1)^n ad_X^n Y` for Hermitian `X`, `Y`. -/
theorem star_adL_pow_apply {X Y : 𝕄} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    ∀ n, star ((adL X ^ n) Y) = ((-1 : ℂ) ^ n) • (adL X ^ n) Y := by
  intro n
  induction n with
  | zero =>
    simp only [pow_zero, ContinuousLinearMap.one_apply, one_smul]
    exact hY.eq
  | succ n ih =>
    have hX' : star X = X := hX.eq
    rw [pow_succ', ContinuousLinearMap.mul_apply, adL_apply, star_sub, Matrix.star_mul,
      Matrix.star_mul, ih, hX', smul_mul_assoc, mul_smul_comm, ← smul_sub, pow_succ, mul_neg,
      mul_one, neg_smul, ← smul_neg, neg_sub]

/-- **`κ̂(ad_X) Y` is Hermitian** for Hermitian `X`, `Y` with `‖ad_X‖ < 2π`. -/
theorem khatOp_isHermitian [NeZero d] {X Y : 𝕄} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hw : ‖adL X‖ < 2 * π) : (khatOp X Y).IsHermitian := by
  rw [IsHermitian, ← star_eq_conjTranspose, khatOp,
    commutatorSeries_eq_tsum nonnegativeSeries_khatCoeff X Y hw, tsum_star]
  congr 1
  funext n
  rw [star_smul, star_adL_pow_apply hX hY n, smul_smul, Complex.star_def, Complex.conj_ofReal]
  rcases Nat.even_or_odd n with hn | hn
  · rw [hn.neg_one_pow, mul_one]
  · rw [khatCoeff_odd hn]
    simp

/-- `‖G^h(z)‖ ≤ M` on `D(ρ)` when `‖G‖ ≤ M` on `D(ρ)`. -/
theorem norm_hermPart_le {ρ M : ℝ} {G : ℂ → 𝕄} (hG : ∀ z ∈ stripDom ρ, ‖G z‖ ≤ M) {z : ℂ}
    (hz : z ∈ stripDom ρ) : ‖hermPart G z‖ ≤ M := by
  have h1 := hG z hz
  have h2 := hG _ (conj_mem_stripDom hz)
  have hM : 0 ≤ M := (norm_nonneg _).trans h1
  unfold hermPart
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  calc 2⁻¹ * ‖G z + star (G (starRingEnd ℂ z))‖
      ≤ 2⁻¹ * (‖G z‖ + ‖star (G (starRingEnd ℂ z))‖) := by gcongr; exact norm_add_le _ _
    _ ≤ 2⁻¹ * (M + M) := by rw [norm_star]; gcongr
    _ = M := by ring

end RoundedClocksExt
