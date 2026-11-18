/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersComplexCell
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.Liouville

/-!
# Theorem `exp`: analytic dependence of the cell propagator on a complex parameter

In the proof of Theorem `exp` (`analysis/higher-order/allorders.tex`, Section 3) the cell propagator `U_E(z)`
of the generator `-i u_E(z, τ)` must be analytic in `z ∈ D(ρ - ε/2)` (its Hermitian part is then analytic and
Cauchy's estimate applies to the next correction `δE`). This file proves that for a general family
`K : ℂ → ℝ → 𝕄` of generators: if `K z` is continuous on the cell for each `z ∈ Ω`, `z ↦ K z σ` is holomorphic
on the open set `Ω` for each `σ` in the cell, and `‖K z σ‖ ≤ V` uniformly, then `z ↦ cellProp (K z) τ` is
holomorphic on `Ω` for each `τ` in the cell (`differentiableOn_cellProp_param`).

The route is the Dyson series: each Dyson coefficient `z ↦ U_q(z, τ)` is holomorphic by induction
(`differentiableOn_dysonG_param`), through **holomorphy of parametric integrals**
(`differentiableOn_intervalIntegral_param`: `z ↦ ∫_a^b F(z, σ) dσ` is holomorphic on `Ω` when `F(z, ·)` is
continuous, `F(·, σ)` is holomorphic and `‖F‖` is uniformly bounded — the derivative under the integral sign
is dominated through Cauchy's estimate on a small ball, and `σ ↦ ∂_z F(z₀, σ)` is measurable as a limit of
difference quotients), and the series converges uniformly on `Ω` (`differentiableOn_tsum_of_summable_norm`).
No joint continuity in `(z, τ)` is needed: the uniform bounds of pass 1 (`norm_dysonG_le_exp`) replace it.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology Interval
open Complex Set Real MeasureTheory Matrix Filter Metric
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

/-! ## Holomorphy of parametric integrals -/

section ParametricIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Holomorphy under the integral sign.** If `F(z, ·)` is continuous on `[a, b]` for each `z ∈ Ω`,
`F(·, σ)` is holomorphic on the open set `Ω` for each `σ ∈ [a, b]`, and `‖F‖ ≤ M` on `Ω × [a, b]`, then
`z ↦ ∫_a^b F(z, σ) dσ` is holomorphic on `Ω`. -/
theorem differentiableOn_intervalIntegral_param {F : ℂ → ℝ → E} {Ω : Set ℂ} (hΩ : IsOpen Ω) {a b : ℝ}
    (hab : a ≤ b) (hFz : ∀ z ∈ Ω, ContinuousOn (F z) (Icc a b))
    (hFa : ∀ σ ∈ Icc a b, DifferentiableOn ℂ (fun z ↦ F z σ) Ω) {M : ℝ}
    (hM : ∀ z ∈ Ω, ∀ σ ∈ Icc a b, ‖F z σ‖ ≤ M) :
    DifferentiableOn ℂ (fun z ↦ ∫ σ in a..b, F z σ) Ω := by
  intro z₀ hz₀
  have hΙ : Ι a b ⊆ Icc a b := by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ z₀ hz₀
  -- the working ball `s = ball z₀ (r/4)`: for `z ∈ s`, `closedBall z (r/4) ⊆ ball z₀ r ⊆ Ω`
  have hsub : ∀ z ∈ ball z₀ (r / 4), closedBall z (r / 4) ⊆ Ω := by
    intro z hz w hw
    apply hball
    rw [mem_ball] at hz ⊢
    rw [mem_closedBall] at hw
    linarith [dist_triangle w z z₀]
  have hs_mem : ball z₀ (r / 4) ∈ 𝓝 z₀ := ball_mem_nhds z₀ (by positivity)
  -- holomorphy at every point of the working ball
  have hderiv : ∀ σ ∈ Icc a b, ∀ z ∈ ball z₀ (r / 4),
      HasDerivAt (fun z ↦ F z σ) (deriv (fun z ↦ F z σ) z) z := fun σ hσ z hz ↦
    ((hFa σ hσ z (hsub z hz (mem_closedBall_self (by positivity)))).differentiableAt
      (hΩ.mem_nhds (hsub z hz (mem_closedBall_self (by positivity))))).hasDerivAt
  -- Cauchy's estimate: `‖∂_z F(z, σ)‖ ≤ M / (r/4)` on the working ball
  have hbound : ∀ σ ∈ Icc a b, ∀ z ∈ ball z₀ (r / 4),
      ‖deriv (fun z ↦ F z σ) z‖ ≤ M / (r / 4) := by
    intro σ hσ z hz
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
      ((hFa σ hσ).diffContOnCl_ball (hsub z hz)) fun w hw ↦ hM w (hsub z hz (sphere_subset_closedBall hw)) σ hσ
  -- measurability of `σ ↦ ∂_z F(z₀, σ)` as a limit of difference quotients
  have hF'meas : AEStronglyMeasurable (fun σ ↦ deriv (fun z ↦ F z σ) z₀) (volume.restrict (Ι a b)) := by
    set h : ℕ → ℂ := fun n ↦ ((r / 2) * (1 / ((n : ℝ) + 1)) : ℝ) with hhdef
    have hhΩ : ∀ n, z₀ + h n ∈ Ω := by
      intro n
      apply hball
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hhdef]
      simp only [Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity)]
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      nlinarith
    have hh0 : ∀ n, h n ≠ 0 := by
      intro n
      rw [hhdef]
      simp only [ne_eq, Complex.ofReal_eq_zero]
      positivity
    have hlim : Tendsto h atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n ↦ hh0 n⟩
      have h1 : Tendsto (fun n : ℕ ↦ (r / 2) * (1 / ((n : ℝ) + 1))) atTop (𝓝 ((r / 2) * 0)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _
      rw [mul_zero] at h1
      have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
      simpa [hhdef, Function.comp_def] using h2
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n σ ↦ (h n)⁻¹ • (F (z₀ + h n) σ - F z₀ σ)) (fun n ↦ ?_) ?_
    · exact ((((hFz _ (hhΩ n)).sub (hFz z₀ hz₀)).const_smul _).mono hΙ).aestronglyMeasurable
        measurableSet_uIoc
    · refine ae_restrict_of_forall_mem measurableSet_uIoc fun σ hσ ↦ ?_
      exact (hderiv σ (hΙ hσ) z₀ (mem_ball_self (by positivity))).tendsto_slope_zero.comp hlim
  -- differentiation under the integral sign
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := fun z σ ↦ deriv (fun z ↦ F z σ) z) (x₀ := z₀) (s := ball z₀ (r / 4))
    (bound := fun _ ↦ M / (r / 4)) (a := a) (b := b) (μ := volume) hs_mem ?_
    ((hFz z₀ hz₀).intervalIntegrable_of_Icc hab) hF'meas ?_ intervalIntegrable_const
    ?_).2.differentiableAt.differentiableWithinAt
  · filter_upwards [hΩ.mem_nhds hz₀] with z hz
    exact ((hFz z hz).mono hΙ).aestronglyMeasurable measurableSet_uIoc
  · exact Eventually.of_forall fun σ hσ z hz ↦ hbound σ (hΙ hσ) z hz
  · exact Eventually.of_forall fun σ hσ z hz ↦ hderiv σ (hΙ hσ) z hz

end ParametricIntegral

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## The Dyson coefficients -/

/-- **The Dyson coefficients depend holomorphically on a parameter.** For a family `g z` of generator
families (`g z m` continuous in `τ` for `z ∈ Ω`, `z ↦ g z m σ` holomorphic on the open set `Ω`, with the
uniform majorant data `M`, `B` of pass 1), every `z ↦ U_q(z, τ)` is holomorphic on `Ω` for `τ` in the cell. -/
theorem differentiableOn_dysonG_param {g : ℂ → ℕ → ℝ → 𝕄} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hgc : ∀ z ∈ Ω, ∀ m, Continuous (g z m))
    (hga : ∀ m, ∀ σ ∈ Icc (-1 / 2 : ℝ) (1 / 2), DifferentiableOn ℂ (fun z ↦ g z m σ) Ω)
    {M : ℕ → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hM : ∀ z ∈ Ω, ∀ m, 1 ≤ m → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖g z m τ‖ ≤ M m)
    (hMB : ∀ q, ∑ m ∈ Finset.range q, M (m + 1) ≤ B) :
    ∀ q, ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), DifferentiableOn ℂ (fun z ↦ dysonG (g z) q τ) Ω := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    cases q with
    | zero =>
      intro τ _
      simp only [dysonG_zero]
      exact differentiableOn_const _
    | succ q =>
      intro τ hτ
      have hτ' : -1 / 2 ≤ τ := hτ.1
      simp only [dysonG_succ]
      refine DifferentiableOn.fun_const_smul ?_ (-I)
      refine differentiableOn_intervalIntegral_param hΩ hτ' (fun z hz ↦ ?_) (fun σ hσ ↦ ?_)
        (M := B * Real.exp B) (fun z hz σ hσ ↦ ?_)
      · -- continuity in `σ`
        exact (continuous_finset_sum _ fun m _ ↦ (hgc z hz (m + 1)).mul
          (continuous_dysonG (hgc z hz) (q - m))).continuousOn
      · -- holomorphy in `z`
        have hσ' : σ ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨hσ.1, hσ.2.trans hτ.2⟩
        exact DifferentiableOn.fun_sum fun m hm ↦ (hga (m + 1) σ hσ').mul
          (ih (q - m) (by have := Finset.mem_range.mp hm; omega) σ hσ')
      · -- the uniform bound `Σ_m ‖g_{m+1}‖ ‖U_{q-m}‖ ≤ B e^B`
        have hσ' : σ ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨hσ.1, hσ.2.trans hτ.2⟩
        refine (norm_sum_le _ _).trans ?_
        calc ∑ m ∈ Finset.range (q + 1), ‖g z (m + 1) σ * dysonG (g z) (q - m) σ‖
            ≤ ∑ m ∈ Finset.range (q + 1), M (m + 1) * Real.exp B := by
              refine Finset.sum_le_sum fun m _ ↦ (norm_mul_le _ _).trans ?_
              exact mul_le_mul (hM z hz (m + 1) (by omega) σ hσ')
                (norm_dysonG_le_exp hB0 (hM z hz) hMB _ σ hσ') (norm_nonneg _)
                ((norm_nonneg _).trans (hM z hz (m + 1) (by omega) σ hσ'))
          _ = (∑ m ∈ Finset.range (q + 1), M (m + 1)) * Real.exp B := by rw [Finset.sum_mul]
          _ ≤ B * Real.exp B := by gcongr; exact hMB (q + 1)

/-! ## The cell propagator -/

/-- **The cell propagator depends holomorphically on a parameter.** If `K z` is continuous on the cell for
`z ∈ Ω`, `z ↦ K z σ` is holomorphic on the open set `Ω` for `σ` in the cell, and `‖K z σ‖ ≤ V` uniformly,
then `z ↦ cellProp (K z) τ` is holomorphic on `Ω` for every `τ` in the cell. -/
theorem differentiableOn_cellProp_param {K : ℂ → ℝ → 𝕄} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hKc : ∀ z ∈ Ω, ContinuousOn (K z) (Icc (-1 / 2 : ℝ) (1 / 2)))
    (hKa : ∀ σ ∈ Icc (-1 / 2 : ℝ) (1 / 2), DifferentiableOn ℂ (fun z ↦ K z σ) Ω)
    {V : ℝ} (hV : 0 ≤ V) (hKb : ∀ z ∈ Ω, ∀ σ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖K z σ‖ ≤ V)
    {τ : ℝ} (hτ : τ ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    DifferentiableOn ℂ (fun z ↦ cellProp (K z) τ) Ω := by
  -- the generator families `singleGen (K z)`
  have hgc : ∀ z ∈ Ω, ∀ m, Continuous (singleGen (K z) m) := fun z hz m ↦
    continuous_singleGen (hKc z hz) m
  have hga : ∀ m, ∀ σ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      DifferentiableOn ℂ (fun z ↦ singleGen (K z) m σ) Ω := by
    intro m σ hσ
    by_cases hm : m = 1
    · subst hm
      have e : (fun z ↦ singleGen (K z) 1 σ) = fun z ↦ (2 : ℝ) • K z σ :=
        funext fun z ↦ singleGen_one (K z) hσ
      rw [e]
      exact (hKa σ hσ).fun_const_smul (2 : ℝ)
    · have e : (fun z ↦ singleGen (K z) m σ) = fun _ ↦ 0 :=
        funext fun z ↦ by rw [singleGen_of_ne (K z) hm, Pi.zero_apply]
      rw [e]
      exact differentiableOn_const _
  have hbounds : ∀ z ∈ Ω, (∀ m, 1 ≤ m → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      ‖singleGen (K z) m τ‖ ≤ (fun m ↦ if m = 1 then 2 * V else 0) m) ∧
      ∀ q, ∑ m ∈ Finset.range q, (fun m ↦ if m = 1 then 2 * V else 0) (m + 1) ≤ 2 * V :=
    fun z hz ↦ singleGen_bounds hV (hKb z hz)
  have hMB : ∀ q, ∑ m ∈ Finset.range q, (fun m ↦ if m = 1 then 2 * V else 0) (m + 1) ≤ 2 * V := by
    intro q
    cases q with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      positivity
    | succ q =>
      rw [Finset.sum_range_succ', Finset.sum_eq_zero (fun m _ ↦ if_neg (by omega)), zero_add]
      simp
  have hdiff := differentiableOn_dysonG_param (g := fun z ↦ singleGen (K z)) hΩ hgc hga
    (by positivity) (fun z hz ↦ (hbounds z hz).1) hMB
  show DifferentiableOn ℂ (fun z ↦ ∑' q, ((1 / 2 : ℝ) ^ q) • dysonG (singleGen (K z)) q τ) Ω
  refine differentiableOn_tsum_of_summable_norm (u := fun q ↦ (1 / 2 : ℝ) ^ q * Real.exp (2 * V))
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _)
    (fun q ↦ (hdiff q τ hτ).fun_const_smul ((1 / 2 : ℝ) ^ q)) hΩ fun q z hz ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (norm_dysonG_le_exp (by positivity) (hbounds z hz).1 hMB q τ hτ) (by positivity)

end RoundedClocksExt
