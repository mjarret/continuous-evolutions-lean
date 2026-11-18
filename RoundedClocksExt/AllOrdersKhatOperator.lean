/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersKhatCoeff
public import RoundedClocksExt.AllOrdersComplexCellAnalytic

/-!
# Theorem `exp`: the operator `κ̂(ad_X) = Σ κ̂ₙ ad_Xⁿ` off the reals

For a non-Hermitian `X` (the values `H(z)` of the analytic extension at non-real `z`), the note uses
`κ̂(ad_{H(z)})` as the convergent series `Σ κ̂ₙ ad_{H(z)}ⁿ` (radius `2π`, so it converges for
`‖ad_{H(z)}‖ ≤ w' < 2π`), with `‖κ̂(ad_{H(z)})‖ ≤ κ̂(w') = κ̂'`. This file provides that operator in the frozen
library's form `commutatorSeries khatCoeff X Y` (`khatOp`) and its two properties used in the proof:

* `norm_khatOp_le`: `‖κ̂(ad_X) Y‖ ≤ κ̂(w) ‖Y‖` whenever `‖ad_X‖ ≤ w < 2π` (no Hermiticity), where
  `κ̂(w) = scalarSeries khatCoeff w` (`khatScalar`), more generally `norm_commutatorSeries_le_of_norm_adL`
  for any `NonnegativeSeries`;
* `differentiableOn_khatOp_param`: `z ↦ κ̂(ad_{H(z)}) Y(z)` is holomorphic on an open set where `H`, `Y` are
  holomorphic, `‖ad_{H(z)}‖ ≤ w < 2π` and `‖Y‖` is bounded (termwise: each `z ↦ ad_{H(z)}ⁿ Y(z)` is an
  iterated commutator of holomorphic functions; the series converges uniformly).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter Metric
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `κ̂(w) = Σ κ̂ₙ wⁿ` as the scalar series of the frozen library. -/
def khatScalar (w : ℝ) : ℝ := scalarSeries khatCoeff w

/-- The operator `κ̂(ad_X) Y = Σ κ̂ₙ ad_Xⁿ Y` (the frozen library's `commutatorSeries`). -/
def khatOp (X Y : 𝕄) : 𝕄 := commutatorSeries khatCoeff X Y

/-! ## The norm bound without Hermiticity -/

/-- `‖Σ cₙ ad_Xⁿ Y‖ ≤ (Σ cₙ wⁿ) ‖Y‖` for `‖ad_X‖ ≤ w < 2π` (the frozen library's `general_series_bound`
with the width hypothesis replaced by the operator norm of `ad_X`; no Hermiticity). -/
theorem norm_commutatorSeries_le_of_norm_adL [NeZero d] {c : ℕ → ℝ} (hc : NonnegativeSeries c)
    {X : 𝕄} {w : ℝ} (hX : ‖adL X‖ ≤ w) (hw : w < 2 * π) (Y : 𝕄) :
    ‖commutatorSeries c X Y‖ ≤ scalarSeries c w * ‖Y‖ := by
  have hw0 : 0 ≤ w := (ContinuousLinearMap.opNorm_nonneg (adL X)).trans hX
  have hb (n : ℕ) : ‖(c n : ℂ) • (adL X ^ n) Y‖ ≤ (c n * w ^ n) * ‖Y‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc.nonneg n)]
    have hp : ‖(adL X ^ n) Y‖ ≤ w ^ n * ‖Y‖ :=
      (ContinuousLinearMap.le_opNorm (adL X ^ n) Y).trans
        (mul_le_mul_of_nonneg_right ((norm_pow_le _ n).trans
          (pow_le_pow_left₀ (ContinuousLinearMap.opNorm_nonneg _) hX n))
          (norm_nonneg Y))
    exact (mul_le_mul_of_nonneg_left hp (hc.nonneg n)).trans_eq (by ring)
  have hs := (hc.converges w hw0 hw).mul_right ‖Y‖
  have hn := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb hs
  rw [commutatorSeries_eq_tsum hc X Y (hX.trans_lt hw)]
  exact (norm_tsum_le_tsum_norm hn).trans
    ((hn.tsum_le_tsum hb hs).trans_eq (tsum_mul_right))

/-- **`‖κ̂(ad_X) Y‖ ≤ κ̂(w) ‖Y‖`** for `‖ad_X‖ ≤ w < 2π`. -/
theorem norm_khatOp_le [NeZero d] {X : 𝕄} {w : ℝ} (hX : ‖adL X‖ ≤ w) (hw : w < 2 * π) (Y : 𝕄) :
    ‖khatOp X Y‖ ≤ khatScalar w * ‖Y‖ :=
  norm_commutatorSeries_le_of_norm_adL nonnegativeSeries_khatCoeff hX hw Y

/-! ## Holomorphic dependence on a parameter -/

/-- Iterated commutators of holomorphic functions are holomorphic. -/
theorem differentiableOn_adL_pow_param {Ω : Set ℂ} {H Y : ℂ → 𝕄} (hH : DifferentiableOn ℂ H Ω)
    (hY : DifferentiableOn ℂ Y Ω) :
    ∀ n, DifferentiableOn ℂ (fun z ↦ (adL (H z) ^ n) (Y z)) Ω := by
  intro n
  induction n with
  | zero =>
    simp only [pow_zero, ContinuousLinearMap.one_apply]
    exact hY
  | succ n ih =>
    have e : (fun z ↦ (adL (H z) ^ (n + 1)) (Y z)) =
        fun z ↦ H z * (adL (H z) ^ n) (Y z) - (adL (H z) ^ n) (Y z) * H z := by
      funext z
      rw [pow_succ', ContinuousLinearMap.mul_apply, adL_apply]
    rw [e]
    exact (hH.mul ih).sub (ih.mul hH)

/-- **`z ↦ Σ cₙ ad_{H(z)}ⁿ Y(z)` is holomorphic** on an open set `Ω` where `H`, `Y` are holomorphic,
`‖ad_{H(z)}‖ ≤ w < 2π` and `‖Y(z)‖ ≤ M`. -/
theorem differentiableOn_commutatorSeries_param [NeZero d] {c : ℕ → ℝ} (hc : NonnegativeSeries c)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {H Y : ℂ → 𝕄} (hH : DifferentiableOn ℂ H Ω)
    (hY : DifferentiableOn ℂ Y Ω) {w M : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hwidth : ∀ z ∈ Ω, ‖adL (H z)‖ ≤ w) (hM : ∀ z ∈ Ω, ‖Y z‖ ≤ M) :
    DifferentiableOn ℂ (fun z ↦ commutatorSeries c (H z) (Y z)) Ω := by
  have e : EqOn (fun z ↦ ∑' n, (c n : ℂ) • (adL (H z) ^ n) (Y z))
      (fun z ↦ commutatorSeries c (H z) (Y z)) Ω := fun z hz ↦
    (commutatorSeries_eq_tsum hc (H z) (Y z) ((hwidth z hz).trans_lt hw)).symm
  refine DifferentiableOn.congr ?_ e.symm
  refine differentiableOn_tsum_of_summable_norm (u := fun n ↦ c n * w ^ n * M)
    ((hc.converges w hw0 hw).mul_right M)
    (fun n ↦ (differentiableOn_adL_pow_param hH hY n).fun_const_smul _) hΩ fun n z hz ↦ ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc.nonneg n)]
  have hp : ‖(adL (H z) ^ n) (Y z)‖ ≤ w ^ n * M :=
    (ContinuousLinearMap.le_opNorm (adL (H z) ^ n) (Y z)).trans
      (mul_le_mul ((norm_pow_le _ n).trans
        (pow_le_pow_left₀ (ContinuousLinearMap.opNorm_nonneg _) (hwidth z hz) n))
        (hM z hz) (norm_nonneg _) (pow_nonneg hw0 n))
  exact (mul_le_mul_of_nonneg_left hp (hc.nonneg n)).trans_eq (by ring)

/-- **`z ↦ κ̂(ad_{H(z)}) Y(z)` is holomorphic** under the same hypotheses. -/
theorem differentiableOn_khatOp_param [NeZero d] {Ω : Set ℂ} (hΩ : IsOpen Ω) {H Y : ℂ → 𝕄}
    (hH : DifferentiableOn ℂ H Ω) (hY : DifferentiableOn ℂ Y Ω) {w M : ℝ} (hw0 : 0 ≤ w)
    (hw : w < 2 * π) (hwidth : ∀ z ∈ Ω, ‖adL (H z)‖ ≤ w) (hM : ∀ z ∈ Ω, ‖Y z‖ ≤ M) :
    DifferentiableOn ℂ (fun z ↦ khatOp (H z) (Y z)) Ω :=
  differentiableOn_commutatorSeries_param nonnegativeSeries_khatCoeff hΩ hH hY hw0 hw hwidth hM

end RoundedClocksExt
