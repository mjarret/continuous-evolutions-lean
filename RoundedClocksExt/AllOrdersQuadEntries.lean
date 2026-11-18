/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersQuadDuhamel

/-!
# Target G2, second order in the coupling: the one-step recursion in the eigenbasis

For `H₀ = diag(λ)` this file puts every factor of the second-order step (`hasDerivAt_linG_succ_zero` with
`deriv_linU_trunc_zero`) into matrix entries:

* `conjH_diagonal_apply`: `(e^{iσH₀} X e^{-iσH₀})_{pq} = e^{iσλ_p} X_{pq} e^{-iσλ_q}`;
* `cellAvg_diagonal_apply`: `(S(ad_{H₀}) Y)_{pq} = S(λ_p - λ_q) Y_{pq}` (the cell average is entrywise
  multiplication by `S` of the transition);
* `hasDerivAt_conjH_line`, `deriv_cellAvgL_line_apply`: the coupling derivative of the cell average,
  `(∂_δ S(ad_{H₀+δX})|₀) Y = ∫_{-1/2}^{1/2} (E'(-σ) Y e^{-iσH₀} + e^{iσH₀} Y E'(σ)) dσ`;
* `deriv_conjH_line_diagonal_apply`: its integrand entrywise, with `E'` from `deriv_evol_line_diagonal_apply`;
* `deriv_linU_trunc_zero_diagonal_apply`: the coupling derivative of the step generator entrywise.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `e^{iσ diag(λ)} X e^{-iσ diag(λ)}` entrywise. -/
theorem conjH_diagonal_apply (lam : Fin d → ℝ) (X : 𝕄) (σ : ℝ) (p q : Fin d) :
    conjH (diagonal fun p ↦ (lam p : ℂ)) X σ p q =
      Complex.exp (-I * ((-σ * lam p : ℝ) : ℂ)) * X p q * Complex.exp (-I * ((σ * lam q : ℝ) : ℂ)) := by
  simp only [conjH, evol_diagonal_real, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- **The cell average is entrywise multiplication by `S` of the transition:**
`(S(ad_{diag λ}) Y)_{pq} = S(λ_p - λ_q) Y_{pq}`. -/
theorem cellAvg_diagonal_apply (lam : Fin d → ℝ) (Y : 𝕄) (p q : Fin d) :
    cellAvg (diagonal fun p ↦ (lam p : ℂ)) Y p q = cellSinc (lam p - lam q) * Y p q := by
  have hint : IntervalIntegrable (fun σ : ℝ ↦ conjH (diagonal fun p ↦ (lam p : ℂ)) Y σ)
      MeasureTheory.volume (-1 / 2) (1 / 2) := (continuous_conjH _ _).intervalIntegrable _ _
  have hE := (duhamelEntryCLM (d := d) p q).intervalIntegral_comp_comm hint
  simp only [duhamelEntryCLM_apply] at hE
  rw [cellAvg, ← hE, cellSinc, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun σ _ ↦ ?_
  simp only [conjH_diagonal_apply]
  rw [mul_comm (Complex.exp _) (Y p q), mul_assoc, ← Complex.exp_add, mul_comm (Y p q)]
  congr 2
  push_cast
  ring

/-- Non-aliasing at a diagonal `H₀` forces `S(λ_p - λ_q) ≠ 0` for every pair (else `S(ad_{H₀})` kills the
matrix unit `E_{pq}`). -/
theorem cellSinc_ne_zero_of_isUnit_diagonal {lam : Fin d → ℝ}
    (hu : IsUnit (cellAvgL (diagonal fun p ↦ (lam p : ℂ)))) (p q : Fin d) :
    cellSinc (lam p - lam q) ≠ 0 := by
  intro h0
  have hz : cellAvgL (diagonal fun p ↦ (lam p : ℂ)) (Matrix.single p q 1) = 0 := by
    ext i j
    rw [cellAvgL_apply, cellAvg_diagonal_apply, Matrix.single_apply, Matrix.zero_apply]
    split_ifs with hij
    · obtain ⟨rfl, rfl⟩ := hij
      rw [h0, zero_mul]
    · rw [mul_zero]
  have h1 := cellAvgInv_cellAvgL hu (Matrix.single p q 1)
  rw [hz, map_zero] at h1
  have h2 := congrFun (congrFun h1 p) q
  simp at h2

/-- **The inverse cell average is entrywise division by `S` of the transition** (non-aliasing at
`H₀ = diag(λ)`): `(S(ad_{H₀})⁻¹ Y)_{pq} = Y_{pq} / S(λ_p - λ_q)`. This is the explicit step of the
homological equation. -/
theorem cellAvgInv_diagonal_apply {lam : Fin d → ℝ}
    (hu : IsUnit (cellAvgL (diagonal fun p ↦ (lam p : ℂ)))) (Y : 𝕄) (p q : Fin d) :
    cellAvgInv (diagonal fun p ↦ (lam p : ℂ)) Y p q = Y p q / cellSinc (lam p - lam q) := by
  have h := congrFun (congrFun (cellAvgL_cellAvgInv hu Y) p) q
  rw [cellAvgL_apply, cellAvg_diagonal_apply] at h
  rw [eq_div_iff (cellSinc_ne_zero_of_isUnit_diagonal hu p q), ← h, mul_comm]

/-- The coupling derivative of the conjugation along `H₀ + δX`, by the product rule. -/
theorem hasDerivAt_conjH_line (H₀ X Y : 𝕄) (σ : ℝ) :
    HasDerivAt (fun δ : ℝ ↦ conjH (H₀ + δ • X) Y σ)
      (deriv (fun δ : ℝ ↦ evol (H₀ + δ • X) (-σ)) 0 * Y * evol H₀ σ +
        evol H₀ (-σ) * Y * deriv (fun δ : ℝ ↦ evol (H₀ + δ • X) σ) 0) 0 := by
  have hE : ∀ τ : ℝ, HasDerivAt (fun δ : ℝ ↦ evol (H₀ + δ • X) τ)
      (deriv (fun δ : ℝ ↦ evol (H₀ + δ • X) τ) 0) 0 := by
    intro τ
    have hc := contDiff_evol_param' (E := ℝ) (H := fun δ : ℝ ↦ H₀ + δ • X)
      (contDiff_const.add (contDiff_id.smul contDiff_const)) (g := fun _ ↦ τ) contDiff_const
    exact ((hc.comp (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ))))).differentiable (by simp)
      0).hasDerivAt
  have hp := ((hE (-σ)).mul_const Y).mul (hE σ)
  unfold conjH
  convert hp using 1
  simp only [zero_smul, add_zero]

/-- **The coupling derivative of the cell average, applied:**
`(∂_δ S(ad_{H₀+δX})|₀) Y = ∫_{-1/2}^{1/2} ∂_δ (e^{iσ(H₀+δX)} Y e^{-iσ(H₀+δX)})|₀ dσ`. -/
theorem deriv_cellAvgL_line_apply (H₀ X Y : 𝕄) :
    deriv (fun δ : ℝ ↦ cellAvgL (H₀ + δ • X)) 0 Y =
      ∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (deriv (fun δ : ℝ ↦ evol (H₀ + δ • X) (-σ)) 0 * Y * evol H₀ σ +
        evol H₀ (-σ) * Y * deriv (fun δ : ℝ ↦ evol (H₀ + δ • X) σ) 0) := by
  have hcd : ContDiff ℝ ∞ (fun δ : ℝ ↦ cellAvgL (H₀ + δ • X)) :=
    (contDiff_cellAvgL_mat (d := d)).comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hA := ((hcd.differentiable (by simp)) (0 : ℝ)).hasDerivAt
  have hAY := hA.clm_apply (hasDerivAt_const (0 : ℝ) Y)
  rw [map_zero, add_zero] at hAY
  have hG : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ conjH (H₀ + p.1 • X) Y p.2) := by
    unfold conjH
    have h1 := contDiff_evol_param' (E := ℝ) (H := fun δ : ℝ ↦ H₀ + δ • X)
      (contDiff_const.add (contDiff_id.smul contDiff_const)) (g := fun p ↦ -p.2) contDiff_snd.neg
    have h2 := contDiff_evol_param' (E := ℝ) (H := fun δ : ℝ ↦ H₀ + δ • X)
      (contDiff_const.add (contDiff_id.smul contDiff_const)) (g := fun p ↦ p.2) contDiff_snd
    exact (h1.mul contDiff_const).mul h2
  have hI := hasDerivAt_integral_param hG (-1 / 2) (1 / 2) 0 fun σ ↦ hasDerivAt_conjH_line H₀ X Y σ
  have hfun : (fun δ : ℝ ↦ cellAvgL (H₀ + δ • X) Y) =
      fun δ ↦ ∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), conjH (H₀ + δ • X) Y σ := by
    funext δ
    rw [cellAvgL_apply, cellAvg]
  rw [hfun] at hAY
  exact hAY.unique hI

/-- **The integrand of the cell-average derivative, entrywise, in the eigenbasis of `H₀ = diag(λ)`:** with
`E'(τ)_{pq} = -iτ X_{pq} e^{-iτ(λ_p+λ_q)/2} S(τ(λ_p-λ_q))`,
`(∂_δ e^{iσ(H₀+δX)} Y e^{-iσ(H₀+δX)}|₀)_{pq} = (Σ_r E'(-σ)_{pr} Y_{rq}) e^{-iσλ_q} + e^{iσλ_p} Σ_r Y_{pr} E'(σ)_{rq}`. -/
theorem deriv_conjH_line_diagonal_apply [NeZero d] (lam : Fin d → ℝ) (X Y : 𝕄) (σ : ℝ) (p q : Fin d) :
    deriv (fun δ : ℝ ↦ conjH ((diagonal fun p ↦ (lam p : ℂ)) + δ • X) Y σ) 0 p q =
      (∑ r, -I * ((-σ : ℝ) : ℂ) * X p r * Complex.exp (-I * ((-σ * (lam p + lam r) / 2 : ℝ) : ℂ)) *
          cellSinc (-σ * (lam p - lam r)) * Y r q) * Complex.exp (-I * ((σ * lam q : ℝ) : ℂ)) +
        Complex.exp (-I * ((-σ * lam p : ℝ) : ℂ)) * ∑ r, Y p r * (-I * (σ : ℂ) * X r q *
          Complex.exp (-I * ((σ * (lam r + lam q) / 2 : ℝ) : ℂ)) * cellSinc (σ * (lam r - lam q))) := by
  rw [(hasDerivAt_conjH_line _ X Y σ).deriv]
  simp only [evol_diagonal_real]
  rw [Matrix.add_apply, Matrix.mul_diagonal, Matrix.mul_assoc (diagonal _) Y]
  simp only [Matrix.diagonal_mul]
  simp only [Matrix.mul_apply, deriv_evol_line_diagonal_apply]

/-- The integrand of `deriv_cellAvgL_line_apply` is continuous in `σ` (it is a partial derivative of the
jointly smooth conjugation). -/
theorem continuous_deriv_conjH_line (H₀ X Y : 𝕄) :
    Continuous (fun σ : ℝ ↦ deriv (fun δ : ℝ ↦ conjH (H₀ + δ • X) Y σ) 0) := by
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ × ℝ → 𝕄, G = fun p ↦ conjH (H₀ + p.1 • X) Y p.2 := ⟨_, rfl⟩
  have hG : ContDiff ℝ ∞ G := by
    rw [hGdef]
    unfold conjH
    have h1 := contDiff_evol_param' (E := ℝ) (H := fun δ : ℝ ↦ H₀ + δ • X)
      (contDiff_const.add (contDiff_id.smul contDiff_const)) (g := fun p ↦ -p.2) contDiff_snd.neg
    have h2 := contDiff_evol_param' (E := ℝ) (H := fun δ : ℝ ↦ H₀ + δ • X)
      (contDiff_const.add (contDiff_id.smul contDiff_const)) (g := fun p ↦ p.2) contDiff_snd
    exact (h1.mul contDiff_const).mul h2
  have hL : Continuous (fun σ : ℝ ↦ ((fderiv ℝ G (0, σ)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) 1) :=
    (((hG.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)).clm_comp
      continuous_const).clm_apply continuous_const
  refine hL.congr fun σ ↦ ?_
  have hd : HasDerivAt (fun δ : ℝ ↦ G (δ, σ))
      (((fderiv ℝ G (0, σ)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) 1) 0 :=
    (((hG.differentiable (by simp)) (0, σ)).hasFDerivAt.comp (0 : ℝ)
      (hasFDerivAt_prodMk_left (0 : ℝ) σ)).hasDerivAt
  have he : (fun δ : ℝ ↦ conjH (H₀ + δ • X) Y σ) = fun δ ↦ G (δ, σ) := by rw [hGdef]
  rw [he, hd.deriv]

/-- **The coupling derivative of the inverse cell average, entrywise** (non-aliasing at `H₀ = diag(λ)`):
with `Z = S(ad_{H₀})⁻¹ Y` (so `Z_{rq} = Y_{rq}/S(λ_r - λ_q)`),
`((S⁻¹ (∂_δ S) S⁻¹) Y)_{pq} = (∫_{-1/2}^{1/2} (∂_δ e^{iσ(H₀+δX)} Z e^{-iσ(H₀+δX)}|₀)_{pq} dσ) / S(λ_p - λ_q)`,
whose integrand is `deriv_conjH_line_diagonal_apply`. -/
theorem deriv_cellAvgInv_line_diagonal_apply {lam : Fin d → ℝ}
    (hu : IsUnit (cellAvgL (diagonal fun p ↦ (lam p : ℂ)))) (X Y : 𝕄) (p q : Fin d) :
    (cellAvgInv (diagonal fun p ↦ (lam p : ℂ)) *
        deriv (fun δ : ℝ ↦ cellAvgL ((diagonal fun p ↦ (lam p : ℂ)) + δ • X)) 0 *
          cellAvgInv (diagonal fun p ↦ (lam p : ℂ))) Y p q =
      (∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), deriv (fun δ : ℝ ↦ conjH ((diagonal fun p ↦ (lam p : ℂ)) + δ • X)
        (cellAvgInv (diagonal fun p ↦ (lam p : ℂ)) Y) σ) 0 p q) / cellSinc (lam p - lam q) := by
  set D : 𝕄 := diagonal fun p ↦ (lam p : ℂ)
  set Z := cellAvgInv D Y
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, cellAvgInv_diagonal_apply hu,
    deriv_cellAvgL_line_apply]
  congr 1
  have hcong : (∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (deriv (fun δ : ℝ ↦ evol (D + δ • X) (-σ)) 0 * Z * evol D σ +
      evol D (-σ) * Z * deriv (fun δ : ℝ ↦ evol (D + δ • X) σ) 0)) =
      ∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), deriv (fun δ : ℝ ↦ conjH (D + δ • X) Z σ) 0 :=
    intervalIntegral.integral_congr fun σ _ ↦ (hasDerivAt_conjH_line D X Z σ).deriv.symm
  rw [hcong]
  have hE := (duhamelEntryCLM (d := d) p q).intervalIntegral_comp_comm
    ((continuous_deriv_conjH_line D X Z).intervalIntegrable (μ := MeasureTheory.volume) (-1 / 2) (1 / 2))
  simp only [duhamelEntryCLM_apply] at hE
  exact hE.symm

/-- **The coupling derivative of the step generator, entrywise, in the eigenbasis of `H₀ = diag(λ)`.**
With `V = v_m(0, σ)` (the generator data at `δ = 0`) and `W = Σ_{l=1}^{m} σ^{m-l}/(m-l)! ∂_s^{m-l} q_l(s)`
(the second-order coefficients `q_l` of the earlier corrections, `l ≤ n`):
`(∂_δ ũ_m(σ)|₀)_{pq} = (Σ_r E'(-σ)_{pr} V_{rq}) e^{-iσλ_q} + e^{iσλ_p} W_{pq} e^{-iσλ_q} + e^{iσλ_p} Σ_r V_{pr} E'(σ)_{rq}`
with the closed entries of `E'` (`deriv_evol_line_diagonal_apply`). -/
theorem deriv_linU_trunc_zero_diagonal_apply [NeZero d] {h : ℝ → 𝕄} (hh : ContDiff ℝ ∞ h)
    (lam : Fin d → ℝ) {ι : (𝕄 →L[ℝ] 𝕄) → (𝕄 →L[ℝ] 𝕄)} (hι : ContDiff ℝ ∞ ι) (n m : ℕ) (s σ : ℝ)
    (p q : Fin d) :
    deriv (fun δ ↦ linU (diagonal fun p ↦ (lam p : ℂ)) h
        (truncLinG (diagonal fun p ↦ (lam p : ℂ)) h ι (n + 1) δ) δ s m σ) 0 p q =
      (∑ r, -I * ((-σ : ℝ) : ℂ) * h s p r * Complex.exp (-I * ((-σ * (lam p + lam r) / 2 : ℝ) : ℂ)) *
          cellSinc (-σ * (lam p - lam r)) *
            vCoeff h (truncLinG (diagonal fun p ↦ (lam p : ℂ)) h ι (n + 1) 0) m s σ r q) *
          Complex.exp (-I * ((σ * lam q : ℝ) : ℂ)) +
        Complex.exp (-I * ((-σ * lam p : ℝ) : ℂ)) *
          (∑ l ∈ Finset.Icc 1 m, ((σ ^ (m - l) / (m - l).factorial : ℝ) : ℂ) •
            iteratedDeriv (m - l) (fun s' ↦ if l < n + 1 then
              deriv (fun δ ↦ linG (diagonal fun p ↦ (lam p : ℂ)) h ι l δ s') 0 else 0) s) p q *
          Complex.exp (-I * ((σ * lam q : ℝ) : ℂ)) +
        Complex.exp (-I * ((-σ * lam p : ℝ) : ℂ)) *
          ∑ r, vCoeff h (truncLinG (diagonal fun p ↦ (lam p : ℂ)) h ι (n + 1) 0) m s σ p r *
            (-I * (σ : ℂ) * h s r q * Complex.exp (-I * ((σ * (lam r + lam q) / 2 : ℝ) : ℂ)) *
              cellSinc (σ * (lam r - lam q))) := by
  rw [deriv_linU_trunc_zero hh _ hι n m s σ]
  simp only [evol_diagonal_real]
  rw [Matrix.add_apply, Matrix.mul_diagonal, Matrix.add_apply,
    Matrix.mul_assoc (diagonal _) (vCoeff _ _ _ _ _)]
  simp only [Matrix.diagonal_mul]
  simp only [Matrix.mul_apply, deriv_evol_line_diagonal_apply, add_mul]

end RoundedClocksExt
