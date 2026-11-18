/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersQuadEntries

/-!
# Target G2, second order: the gap-change direction of the cell-average derivative in closed form

For `H₀ = diag(λ)` and a diagonal perturbation `diag(μ)` (a change of the eigenvalues, no coupling), the
σ-integral of `deriv_cellAvgL_line_apply` evaluates in closed form: the derivative of the cell average is
entrywise multiplication by `(μ_p - μ_q) S'(λ_p - λ_q)`, and that of its inverse by
`-(μ_p - μ_q) S'(λ_p - λ_q) / S(λ_p - λ_q)²` (non-aliasing at `H₀`). This is the term `∂_x C` ("the change of the
gap") of the numerator in linear-identity.tex prop:twostate.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `diag(λ) + δ diag(μ) = diag(λ + δμ)`. -/
theorem diagonal_add_smul_diagonal (lam mu : Fin d → ℝ) (δ : ℝ) :
    (diagonal fun p ↦ (lam p : ℂ)) + δ • (diagonal fun p ↦ (mu p : ℂ)) =
      diagonal fun p ↦ ((lam p + δ * mu p : ℝ) : ℂ) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [Matrix.diagonal_apply_eq]
  · simp [Matrix.diagonal_apply_ne _ h]

/-- **The coupling derivative of the cell average along a gap change, in closed form:**
`((∂_δ S(ad_{diag(λ+δμ)})|₀) Y)_{pq} = (μ_p - μ_q) S'(λ_p - λ_q) Y_{pq}`. -/
theorem deriv_cellAvgL_gap_apply (lam mu : Fin d → ℝ) (Y : 𝕄) (p q : Fin d) :
    deriv (fun δ : ℝ ↦ cellAvgL ((diagonal fun p ↦ (lam p : ℂ)) + δ • (diagonal fun p ↦ (mu p : ℂ)))) 0 Y p q =
      ((mu p - mu q : ℝ) : ℂ) * cellSincD 1 (lam p - lam q) * Y p q := by
  set f := fun δ : ℝ ↦ cellAvgL ((diagonal fun p ↦ (lam p : ℂ)) + δ • (diagonal fun p ↦ (mu p : ℂ)))
  have hcd : ContDiff ℝ ∞ f :=
    (contDiff_cellAvgL_mat (d := d)).comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hA := ((hcd.differentiable (by simp)) (0 : ℝ)).hasDerivAt
  have hAY := hA.clm_apply (hasDerivAt_const (0 : ℝ) Y)
  rw [map_zero, add_zero] at hAY
  have hE := ((duhamelEntryCLM (d := d) p q).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hAY
  simp only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars', duhamelEntryCLM_apply] at hE
  -- the same entry as a scalar function: `S(x + δ(μ_p - μ_q)) Y_pq`
  have hfun : (fun δ : ℝ ↦ f δ Y p q) =
      fun δ ↦ cellSinc ((lam p - lam q) + δ * (mu p - mu q)) * Y p q := by
    funext δ
    simp only [f]
    rw [diagonal_add_smul_diagonal, cellAvgL_apply, cellAvg_diagonal_apply]
    congr 2
    ring
  have hlin : HasDerivAt (fun δ : ℝ ↦ (lam p - lam q) + δ * (mu p - mu q)) (mu p - mu q) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (mu p - mu q)).const_add (lam p - lam q)
  have hS := (hasDerivAt_cellSincD 0 ((lam p - lam q) + 0 * (mu p - mu q))).scomp (0 : ℝ) hlin
  rw [cellSincD_zero, zero_mul, add_zero] at hS
  have hS' := hS.mul_const (Y p q)
  rw [hfun] at hE
  have := hE.unique hS'
  rw [this, real_smul, zero_add]

/-- **The coupling derivative of the inverse cell average along a gap change, in closed form**
(non-aliasing at `H₀ = diag(λ)`):
`((S⁻¹ (∂_δ S) S⁻¹) Y)_{pq} = (μ_p - μ_q) S'(λ_p - λ_q) Y_{pq} / S(λ_p - λ_q)²`. -/
theorem deriv_cellAvgInv_gap_apply {lam : Fin d → ℝ}
    (hu : IsUnit (cellAvgL (diagonal fun p ↦ (lam p : ℂ)))) (mu : Fin d → ℝ) (Y : 𝕄) (p q : Fin d) :
    (cellAvgInv (diagonal fun p ↦ (lam p : ℂ)) *
        deriv (fun δ : ℝ ↦ cellAvgL ((diagonal fun p ↦ (lam p : ℂ)) + δ • (diagonal fun p ↦ (mu p : ℂ)))) 0 *
          cellAvgInv (diagonal fun p ↦ (lam p : ℂ))) Y p q =
      ((mu p - mu q : ℝ) : ℂ) * cellSincD 1 (lam p - lam q) * Y p q / cellSinc (lam p - lam q) ^ 2 := by
  have hS := cellSinc_ne_zero_of_isUnit_diagonal hu p q
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, cellAvgInv_diagonal_apply hu,
    deriv_cellAvgL_gap_apply, cellAvgInv_diagonal_apply hu]
  field_simp

/-- Pointwise: `iσx S(σx) e^{iσx/2} = e^{iσx} - 1`. -/
theorem cellSinc_mul_exp_half (σ x : ℝ) :
    I * ((σ * x : ℝ) : ℂ) * cellSinc (σ * x) * Complex.exp (I * ((σ * x / 2 : ℝ) : ℂ)) =
      Complex.exp (I * ((σ * x : ℝ) : ℂ)) - 1 := by
  rcases eq_or_ne (σ * x) 0 with h0 | h0
  · rw [h0]; simp
  · rw [cellSinc_of_ne_zero h0]
    have hxC : ((σ * x : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h0
    have hs := Complex.two_sin (((σ * x : ℝ) : ℂ) / 2)
    have he : Complex.exp (I * ((σ * x : ℝ) : ℂ)) =
        Complex.exp (((σ * x : ℝ) : ℂ) / 2 * I) * Complex.exp (I * ((σ * x / 2 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hm : Complex.exp (-(((σ * x : ℝ) : ℂ) / 2) * I) * Complex.exp (I * ((σ * x / 2 : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring
    field_simp
    rw [he]
    linear_combination (I * Complex.exp (I * ((σ * x / 2 : ℝ) : ℂ))) * hs - hm +
      (Complex.exp (((σ * x : ℝ) : ℂ) / 2 * I) - Complex.exp (-(((σ * x : ℝ) : ℂ) / 2) * I)) *
        Complex.exp (I * ((σ * x / 2 : ℝ) : ℂ)) * Complex.I_sq +
      2 * Complex.exp (I * ((σ * x / 2 : ℝ) : ℂ)) * (Complex.exp (-(((σ * x : ℝ) : ℂ) / 2) * I) -
        Complex.exp (((σ * x : ℝ) : ℂ) / 2 * I)) * Complex.I_sq

/-- **The coupling derivative of the cell average on the commutant, in closed form (the turning of the
eigenframe).** For `H₀ = diag(λ)`, a coupling direction `X` and a diagonal input `Y = diag(y)`, with
`x = λ_p - λ_q`: `x ((∂_δ S(ad_{H₀+δX})|₀) Y)_{pq} = X_{pq} (y_q - y_p) (S(x) - 1)`, i.e. for `x ≠ 0` the
entry is `X_{pq}(y_q - y_p)` times the divided difference `(S(x) - S(0))/x`. -/
theorem deriv_cellAvgL_frame_apply [NeZero d] (lam : Fin d → ℝ) (X : 𝕄) (y : Fin d → ℂ) (p q : Fin d) :
    ((lam p - lam q : ℝ) : ℂ) *
        deriv (fun δ : ℝ ↦ cellAvgL ((diagonal fun p ↦ (lam p : ℂ)) + δ • X)) 0 (diagonal y) p q =
      X p q * (y q - y p) * (cellSinc (lam p - lam q) - 1) := by
  set D : 𝕄 := diagonal fun p ↦ (lam p : ℂ)
  set x : ℝ := lam p - lam q
  rw [deriv_cellAvgL_line_apply]
  have hcong : (∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (deriv (fun δ : ℝ ↦ evol (D + δ • X) (-σ)) 0 * diagonal y *
      evol D σ + evol D (-σ) * diagonal y * deriv (fun δ : ℝ ↦ evol (D + δ • X) σ) 0)) =
      ∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), deriv (fun δ : ℝ ↦ conjH (D + δ • X) (diagonal y) σ) 0 :=
    intervalIntegral.integral_congr fun σ _ ↦ (hasDerivAt_conjH_line D X _ σ).deriv.symm
  rw [hcong]
  have hE := (duhamelEntryCLM (d := d) p q).intervalIntegral_comp_comm
    ((continuous_deriv_conjH_line D X (diagonal y)).intervalIntegrable (μ := MeasureTheory.volume)
      (-1 / 2) (1 / 2))
  simp only [duhamelEntryCLM_apply] at hE
  rw [← hE]
  -- the integrand: `X_pq (y_q - y_p) (e^{iσx} - 1) / x`, written without division
  have hpt : ∀ σ : ℝ, (x : ℂ) * deriv (fun δ : ℝ ↦ conjH (D + δ • X) (diagonal y) σ) 0 p q =
      X p q * (y q - y p) * (Complex.exp (I * σ * x) - 1) := by
    intro σ
    rw [deriv_conjH_line_diagonal_apply]
    simp only [Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have key := cellSinc_mul_exp_half σ x
    have hneg : cellSinc (-σ * x) = cellSinc (σ * x) := by
      rw [show -σ * x = -(σ * x) by ring]
      rcases eq_or_ne (σ * x) 0 with h0 | h0
      · rw [h0, neg_zero]
      · rw [cellSinc_of_ne_zero (neg_ne_zero.mpr h0), cellSinc_of_ne_zero h0]
        push_cast
        rw [neg_div, Complex.sin_neg]
        ring
    try rw [show -σ * (lam p - lam q) = -σ * x from rfl]
    rw [hneg]
    have e1 : Complex.exp (-I * ((-σ * (lam p + lam q) / 2 : ℝ) : ℂ)) * Complex.exp (-I * ((σ * lam q : ℝ) : ℂ)) =
        Complex.exp (I * ((σ * x / 2 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; simp only [x]; push_cast; ring
    have e2 : Complex.exp (-I * ((-σ * lam p : ℝ) : ℂ)) * Complex.exp (-I * ((σ * (lam p + lam q) / 2 : ℝ) : ℂ)) =
        Complex.exp (I * ((σ * x / 2 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; simp only [x]; push_cast; ring
    have e3 : Complex.exp (I * (σ : ℂ) * (x : ℂ)) = Complex.exp (I * ((σ * x : ℝ) : ℂ)) := by
      congr 1; push_cast; ring
    rw [e3, ← key, Complex.ofReal_mul σ x]
    simp only [Complex.ofReal_neg]
    linear_combination ((x : ℂ) * I * (σ : ℂ) * X p q * cellSinc (σ * x) * y q) * e1 -
      ((x : ℂ) * I * (σ : ℂ) * X p q * cellSinc (σ * x) * y p) * e2
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_congr fun σ _ ↦ hpt σ,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun σ : ℝ ↦ Complex.exp (I * σ * x)).intervalIntegrable _ _)
      intervalIntegrable_const]
  simp only [cellSinc, intervalIntegral.integral_const, x]
  norm_num

end RoundedClocksExt
