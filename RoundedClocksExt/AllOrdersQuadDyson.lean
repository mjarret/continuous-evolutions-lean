/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersQuadGap

/-!
# Target G2, second order: the Dyson factors of the step in the eigenbasis

At `δ = 0` the generators of the step are `ũ_m(σ) = e^{iσH₀} v_m(σ) e^{-iσH₀}`. For `H₀ = diag(λ)` their entries
are `e^{iσ(λ_p-λ_q)} (v_m(σ))_{pq}`, the partial cell integrals `∫_{-1/2}^{σ} ũ_k` are entrywise
`∫_{-1/2}^{σ} e^{iρ(λ_p-λ_q)} (v_k(ρ))_{pq} dρ`, and the Dyson cross term `ũ_{m}(σ) (-i ∫_{-1/2}^{σ} ũ_k)` of
`hasDerivAt_linG_succ_zero` is the walk sum over the intermediate level `r`. The division step of the
homological equation is entrywise division by `S(λ_p - λ_q)`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `e^{iσ diag(λ)} X e^{-iσ diag(λ)}` entrywise, with the phase of the transition:
`e^{iσ(λ_p-λ_q)} X_{pq}`. -/
theorem conjH_diagonal_apply' (lam : Fin d → ℝ) (X : 𝕄) (σ : ℝ) (p q : Fin d) :
    conjH (diagonal fun p ↦ (lam p : ℂ)) X σ p q =
      Complex.exp (I * ((σ * (lam p - lam q) : ℝ) : ℂ)) * X p q := by
  rw [conjH_diagonal_apply]
  have : Complex.exp (-I * ((-σ * lam p : ℝ) : ℂ)) * Complex.exp (-I * ((σ * lam q : ℝ) : ℂ)) =
      Complex.exp (I * ((σ * (lam p - lam q) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [← this]; ring

/-- **The generators of the step at `δ = 0`, entrywise:** `(ũ_m(σ))_{pq} = e^{iσ(λ_p-λ_q)} (v_m(σ))_{pq}`. -/
theorem linU_zero_diagonal_apply (lam : Fin d → ℝ) (h : ℝ → 𝕄) (Ψ : ℕ → ℝ → 𝕄) (s : ℝ) (m : ℕ) (σ : ℝ)
    (p q : Fin d) :
    linU (diagonal fun p ↦ (lam p : ℂ)) h Ψ 0 s m σ p q =
      Complex.exp (I * ((σ * (lam p - lam q) : ℝ) : ℂ)) * vCoeff h Ψ m s σ p q := by
  rw [linU, zero_smul, add_zero, conjH_diagonal_apply']

/-- Entries commute with interval integrals of continuous matrix functions. -/
theorem intervalIntegral_matrix_apply {W : ℝ → 𝕄} (hW : Continuous W) (a b : ℝ) (p q : Fin d) :
    (∫ ρ in a..b, W ρ) p q = ∫ ρ in a..b, W ρ p q := by
  have hE := (duhamelEntryCLM (d := d) p q).intervalIntegral_comp_comm
    (hW.intervalIntegrable (μ := MeasureTheory.volume) a b)
  simpa only [duhamelEntryCLM_apply] using hE.symm

/-- **The partial cell integral of a generator, entrywise:**
`(∫_a^b ũ_k)_{pq} = ∫_a^b e^{iρ(λ_p-λ_q)} (v_k(ρ))_{pq} dρ`. -/
theorem integral_linU_zero_diagonal_apply (lam : Fin d → ℝ) (h : ℝ → 𝕄) (Ψ : ℕ → ℝ → 𝕄) (s : ℝ) (k : ℕ)
    (a b : ℝ) (p q : Fin d) :
    (∫ ρ in a..b, linU (diagonal fun p ↦ (lam p : ℂ)) h Ψ 0 s k ρ) p q =
      ∫ ρ in a..b, Complex.exp (I * ((ρ * (lam p - lam q) : ℝ) : ℂ)) * vCoeff h Ψ k s ρ p q := by
  have hc : Continuous (fun ρ ↦ linU (diagonal fun p ↦ (lam p : ℂ)) h Ψ 0 s k ρ) := by
    unfold linU
    exact continuous_conjH_fam _ (continuous_vCoeff h Ψ k s)
  rw [intervalIntegral_matrix_apply hc]
  exact intervalIntegral.integral_congr fun ρ _ ↦ linU_zero_diagonal_apply lam h Ψ s k ρ p q

/-- **The Dyson cross term, entrywise (a walk through the intermediate level `r`):**
`(ũ_m(σ) (-i ∫_{-1/2}^{σ} ũ_k))_{pq} =
  Σ_r e^{iσ(λ_p-λ_r)} (v_m(σ))_{pr} (-i ∫_{-1/2}^{σ} e^{iρ(λ_r-λ_q)} (v_k(ρ))_{rq} dρ)`. -/
theorem dyson_cross_diagonal_apply (lam : Fin d → ℝ) (h : ℝ → 𝕄) (Ψ : ℕ → ℝ → 𝕄) (s : ℝ) (m k : ℕ)
    (σ : ℝ) (p q : Fin d) :
    (linU (diagonal fun p ↦ (lam p : ℂ)) h Ψ 0 s m σ *
        ((-I) • ∫ ρ in (-1 / 2 : ℝ)..σ, linU (diagonal fun p ↦ (lam p : ℂ)) h Ψ 0 s k ρ)) p q =
      ∑ r, Complex.exp (I * ((σ * (lam p - lam r) : ℝ) : ℂ)) * vCoeff h Ψ m s σ p r *
        ((-I) * ∫ ρ in (-1 / 2 : ℝ)..σ,
          Complex.exp (I * ((ρ * (lam r - lam q) : ℝ) : ℂ)) * vCoeff h Ψ k s ρ r q) := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.smul_apply, integral_linU_zero_diagonal_apply, linU_zero_diagonal_apply, smul_eq_mul]

/-- **The division step of the homological equation, entrywise** (non-aliasing at `H₀ = diag(λ)`):
`(-i S(ad_{H₀})⁻¹ (-i ∫_{-1/2}^{1/2} W))_{pq} = -(∫_{-1/2}^{1/2} W_{pq}) / S(λ_p - λ_q)` for continuous `W`. -/
theorem cellAvgInv_step_diagonal_apply {lam : Fin d → ℝ}
    (hu : IsUnit (cellAvgL (diagonal fun p ↦ (lam p : ℂ)))) {W : ℝ → 𝕄} (hW : Continuous W) (p q : Fin d) :
    ((-I) • cellAvgInv (diagonal fun p ↦ (lam p : ℂ)) ((-I) • ∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), W σ)) p q =
      -(∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), W σ p q) / cellSinc (lam p - lam q) := by
  rw [Matrix.smul_apply, cellAvgInv_diagonal_apply hu, Matrix.smul_apply, intervalIntegral_matrix_apply hW,
    smul_eq_mul, smul_eq_mul]
  generalize (∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), W σ p q) = A
  rw [div_eq_mul_inv, div_eq_mul_inv]
  linear_combination (A * (cellSinc (lam p - lam q) : ℂ)⁻¹) * Complex.I_sq

end RoundedClocksExt
