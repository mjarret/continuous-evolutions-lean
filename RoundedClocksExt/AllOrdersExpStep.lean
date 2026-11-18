/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersComplexCell

/-!
# Theorem `exp`: the Duhamel remainder of one quasi-Newton step

In the "Step" of Theorem `exp`'s proof (`analysis/higher-order/allorders.tex`, Section 3), Duhamel's formula
`U_{E+δE} - U_E = -i ∫ U_{E+δE}(½ ← σ) (K₂ - K₁)(σ) U_E(σ) dσ` is compared with its *main part*
`-i ∫ M₀(σ) dσ` (both propagators replaced by `1`, `δE(z + εσ)` by `δE(z)`), and the remainder is bounded by
`‖R‖ ≤ γ (ε/2) sup ‖δE'‖ + 3γ V_max ‖δE‖` for `V ≤ ¼`. This file proves that bound at the level of the
cell (`norm_duhamel_remainder_le`): for generators `K₁, K₂` with `‖Kᵢ‖ ≤ V ≤ ¼`, `‖K₂ - K₁‖ ≤ m` and
`‖(K₂ - K₁) - M₀‖ ≤ η` on the cell,

  `‖P₂(½) - P₁(½) + i ∫ M₀‖ ≤ 3 V m + η`,

from `A M B - M₀ = (A - 1) M B + M (B - 1) + (M - M₀)` with the two-time propagator `A = P₂(½) Q₂(σ)` and
`B = P₁(σ)`, the Grönwall bounds of `AllOrdersComplexCell`, and `e^{2V} - 1 ≤ 3V` on `[0, ¼]`.
(In the application `M = e^{iσH} δE(z + εσ) e^{-iσH}`, `M₀ = e^{iσH} δE(z) e^{-iσH}`, `m = γ ‖δE‖`,
`η = γ (ε/2) sup ‖δE'‖`, and `-i ∫ M₀ = -i S(ad_H) δE(z) = i G^h(z)`.)
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology Interval
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `e^{2V} - 1 ≤ 3V` for `0 ≤ V ≤ ¼`. -/
theorem exp_two_mul_sub_one_le {V : ℝ} (hV0 : 0 ≤ V) (hV : V ≤ 1 / 4) :
    Real.exp (2 * V) - 1 ≤ 3 * V := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := 2 * V) (by rw [abs_of_nonneg (by linarith)]; linarith)
  have h2 : Real.exp (2 * V) - 1 - 2 * V ≤ (2 * V) ^ 2 := (le_abs_self _).trans h
  nlinarith

/-- **The Duhamel remainder bound.** For generators `K₁, K₂` continuous on the cell with `‖Kᵢ‖ ≤ V ≤ ¼`,
`‖K₂ - K₁‖ ≤ m` and `‖(K₂ - K₁) - M₀‖ ≤ η`: `‖P₂(½) - P₁(½) + i ∫ M₀‖ ≤ 3Vm + η`. -/
theorem norm_duhamel_remainder_le {K₁ K₂ M₀ : ℝ → 𝕄}
    (hK₁ : ContinuousOn K₁ (Icc (-1 / 2 : ℝ) (1 / 2))) (hK₂ : ContinuousOn K₂ (Icc (-1 / 2 : ℝ) (1 / 2)))
    (hM₀ : ContinuousOn M₀ (Icc (-1 / 2 : ℝ) (1 / 2))) {V m η : ℝ} (hV0 : 0 ≤ V) (hV : V ≤ 1 / 4)
    (hK₁b : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖K₁ τ‖ ≤ V)
    (hK₂b : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖K₂ τ‖ ≤ V)
    (hm : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖K₂ τ - K₁ τ‖ ≤ m)
    (hη : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖K₂ τ - K₁ τ - M₀ τ‖ ≤ η) :
    ‖cellProp K₂ (1 / 2) - cellProp K₁ (1 / 2) + I • ∫ σ in (-1 / 2 : ℝ)..(1 / 2), M₀ σ‖ ≤
      3 * V * m + η := by
  have hcell : (1 / 2 : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by norm_num
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm _ hcell)
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη _ hcell)
  -- the Duhamel integrand
  set F : ℝ → 𝕄 := fun σ ↦ cellProp K₂ (1 / 2) * cellPropInv K₂ σ * (K₂ σ - K₁ σ) * cellProp K₁ σ
    with hFdef
  have hFc : ContinuousOn F (Icc (-1 / 2 : ℝ) (1 / 2)) :=
    ((continuousOn_const.mul (continuousOn_cellPropInv hK₂)).mul (hK₂.sub hK₁)).mul
      (continuousOn_cellProp hK₁)
  have hFint : IntervalIntegrable F volume (-1 / 2 : ℝ) (1 / 2) :=
    hFc.intervalIntegrable_of_Icc (by norm_num)
  have hM₀int : IntervalIntegrable M₀ volume (-1 / 2 : ℝ) (1 / 2) :=
    hM₀.intervalIntegrable_of_Icc (by norm_num)
  -- `P₂ - P₁ + i ∫ M₀ = -i ∫ (F - M₀)`
  have hD : cellProp K₂ (1 / 2) - cellProp K₁ (1 / 2) + I • ∫ σ in (-1 / 2 : ℝ)..(1 / 2), M₀ σ =
      (-I) • ∫ σ in (-1 / 2 : ℝ)..(1 / 2), (F σ - M₀ σ) := by
    rw [duhamel hK₁ hK₂, intervalIntegral.integral_sub hFint hM₀int, smul_sub, neg_smul, neg_smul,
      sub_neg_eq_add]
  rw [hD, norm_smul, norm_neg, Complex.norm_I, one_mul]
  -- the pointwise bound on the integrand
  have hpt : ∀ σ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖F σ - M₀ σ‖ ≤ 3 * V * m + η := by
    intro σ hσ
    set A := cellProp K₂ (1 / 2) * cellPropInv K₂ σ with hA
    set B := cellProp K₁ σ with hB
    set M := K₂ σ - K₁ σ with hM
    have hdecomp : F σ - M₀ σ = (A - 1) * M * B + M * (B - 1) + (M - M₀ σ) := by
      simp only [hFdef, hA, hB, hM]
      noncomm_ring
    -- the propagator bounds
    have hA1 : ‖A - 1‖ ≤ Real.exp V - 1 := by
      refine (norm_cellProp_mul_cellPropInv_sub_one_le hK₂ hV0 hK₂b hσ hcell hσ.2).trans ?_
      have : V * (1 / 2 - σ) ≤ V := by nlinarith [hσ.1]
      linarith [Real.exp_le_exp.mpr this]
    have hB0 : ‖B‖ ≤ Real.exp V := by
      refine (norm_cellProp_le hK₁ hK₁b σ hσ).trans ?_
      have : V * (σ + 1 / 2) ≤ V := by nlinarith [hσ.2]
      exact Real.exp_le_exp.mpr this
    have hB1 : ‖B - 1‖ ≤ Real.exp V - 1 := by
      refine (norm_cellProp_sub_one_le hK₁ hV0 hK₁b σ hσ).trans ?_
      have : V * (σ + 1 / 2) ≤ V := by nlinarith [hσ.2]
      linarith [Real.exp_le_exp.mpr this]
    have hMb : ‖M‖ ≤ m := hm σ hσ
    have hMη : ‖M - M₀ σ‖ ≤ η := hη σ hσ
    have he1 : 0 ≤ Real.exp V - 1 := by linarith [Real.one_le_exp hV0]
    have hkey : (Real.exp V - 1) * m * Real.exp V + m * (Real.exp V - 1) + η ≤ 3 * V * m + η := by
      have : (Real.exp V - 1) * Real.exp V + (Real.exp V - 1) = Real.exp (2 * V) - 1 := by
        rw [two_mul, Real.exp_add]; ring
      have h3 := exp_two_mul_sub_one_le hV0 hV
      nlinarith [mul_le_mul_of_nonneg_right h3 hm0]
    have h1 : ‖(A - 1) * M * B‖ ≤ (Real.exp V - 1) * m * Real.exp V :=
      calc ‖(A - 1) * M * B‖ ≤ ‖(A - 1) * M‖ * ‖B‖ := norm_mul_le _ _
        _ ≤ ‖A - 1‖ * ‖M‖ * ‖B‖ := by gcongr; exact norm_mul_le _ _
        _ ≤ (Real.exp V - 1) * m * Real.exp V := by gcongr
    have h2 : ‖M * (B - 1)‖ ≤ m * (Real.exp V - 1) :=
      calc ‖M * (B - 1)‖ ≤ ‖M‖ * ‖B - 1‖ := norm_mul_le _ _
        _ ≤ m * (Real.exp V - 1) := by gcongr
    rw [hdecomp]
    calc ‖(A - 1) * M * B + M * (B - 1) + (M - M₀ σ)‖
        ≤ ‖(A - 1) * M * B‖ + ‖M * (B - 1)‖ + ‖M - M₀ σ‖ := norm_add₃_le
      _ ≤ (Real.exp V - 1) * m * Real.exp V + m * (Real.exp V - 1) + η :=
          add_le_add_three h1 h2 hMη
      _ ≤ 3 * V * m + η := hkey
  -- integrate the bound
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 / 2 : ℝ)) (b := 1 / 2)
    (C := 3 * V * m + η) (f := fun σ ↦ F σ - M₀ σ) fun σ hσ ↦ by
      rw [uIoc_of_le (by norm_num)] at hσ
      exact hpt σ (Ioc_subset_Icc_self hσ)
  refine this.trans (le_of_eq ?_)
  norm_num

end RoundedClocksExt
