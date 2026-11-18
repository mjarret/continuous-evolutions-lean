/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersExpGamma
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Convex.PathConnected

/-!
# Theorem `exp`: the Hermitian part of the defect, by analytic continuation

In the proof of Theorem `exp` (`analysis/higher-order/allorders.tex`, Section 3), with `D = U - 1` the
defect of the cell propagator and `G = iD`, the Hermitian part `G^h(z) = ½(G(z) + G(z̄)†)` replaces `G`
at the cost of `‖G - G^h‖ ≤ ½ sup ‖D‖²`: "On the reals, unitarity gives `D + D† = -D†D`, so
`G(z) - G(z̄)† = -i D(z̄)† D(z)` identically". This file proves that:

* `sub_star_conj_eq_of_unitary`: for `U` analytic on `D(ρ)` and unitary on `[0, 1]`, the identity
  `G(z) - G(z̄)† = -i D(z̄)† D(z)` holds on all of `D(ρ)` (the identity theorem on the convex, hence
  connected, domain `D(ρ)`, both sides being analytic and equal on the real segment);
* `norm_sub_hermPart_le`: `‖G(z) - G^h(z)‖ ≤ δ²/2` when `‖D‖ ≤ δ` on `D(ρ)`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter Metric
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `z ↦ G(z̄)†` is analytic on `D(ρ)` when `G` is. -/
theorem differentiableOn_star_comp_conj {ρ : ℝ} {G : ℂ → 𝕄} (hG : DifferentiableOn ℂ G (stripDom ρ)) :
    DifferentiableOn ℂ (fun w ↦ star (G (starRingEnd ℂ w))) (stripDom ρ) := by
  intro z hz
  have h2 : DifferentiableAt ℂ G (starRingEnd ℂ z) :=
    hG.differentiableAt ((isOpen_stripDom ρ).mem_nhds (conj_mem_stripDom hz))
  exact (hasDerivAt_star_comp_conj h2.hasDerivAt).differentiableAt.differentiableWithinAt

/-- On the reals, unitarity `U†U = 1` gives `D + D† = -D†D` for `D = U - 1`, i.e.
`iD - (iD)† = -i D†D`. -/
theorem unitary_identity {U : 𝕄} (hU : star U * U = 1) :
    I • (U - 1) - star (I • (U - 1)) = -I • (star (U - 1) * (U - 1)) := by
  set D : 𝕄 := U - 1 with hD
  have hU' : U = D + 1 := by rw [hD, sub_add_cancel]
  rw [hU'] at hU
  simp only [star_add, star_one, add_mul, mul_add, one_mul, mul_one] at hU
  have key : D + star D = -(star D * D) := by
    have h2 : star D * D + (D + star D) + 1 = 1 := by
      calc star D * D + (D + star D) + 1 = star D * D + D + (star D + 1) := by abel
        _ = 1 := hU
    have h3 : star D * D + (D + star D) = 0 := by
      calc star D * D + (D + star D) = (star D * D + (D + star D) + 1) - 1 := by abel
        _ = 0 := by rw [h2, sub_self]
    exact eq_neg_of_add_eq_zero_right h3
  rw [star_smul, Complex.star_def, Complex.conj_I, neg_smul, sub_neg_eq_add, ← smul_add, key,
    smul_neg, neg_smul]

/-- **Analytic continuation of the unitarity identity.** For `U` analytic on `D(ρ)` and unitary on `[0,1]`,
`G(z) - G(z̄)† = -i D(z̄)† D(z)` on `D(ρ)`, where `D = U - 1`, `G = iD`. -/
theorem sub_star_conj_eq_of_unitary {ρ : ℝ} (hρ : 0 < ρ) {U : ℂ → 𝕄}
    (hU : DifferentiableOn ℂ U (stripDom ρ)) (hunit : ∀ x ∈ Icc (0 : ℝ) 1, star (U x) * U x = 1) :
    ∀ z ∈ stripDom ρ, I • (U z - 1) - star (I • (U (starRingEnd ℂ z) - 1)) =
      -I • (star (U (starRingEnd ℂ z) - 1) * (U z - 1)) := by
  set f : ℂ → 𝕄 := fun z ↦ I • (U z - 1) - star (I • (U (starRingEnd ℂ z) - 1)) with hfdef
  set g : ℂ → 𝕄 := fun z ↦ -I • (star (U (starRingEnd ℂ z) - 1) * (U z - 1)) with hgdef
  have hD : DifferentiableOn ℂ (fun z ↦ U z - 1) (stripDom ρ) := hU.sub (differentiableOn_const 1)
  have hf : DifferentiableOn ℂ f (stripDom ρ) :=
    (hD.fun_const_smul I).sub (differentiableOn_star_comp_conj (hD.fun_const_smul I))
  have hg : DifferentiableOn ℂ g (stripDom ρ) :=
    ((differentiableOn_star_comp_conj hD).mul hD).fun_const_smul (-I)
  -- the identity on the real segment
  have hreal : ∀ x ∈ Icc (0 : ℝ) 1, f x = g x := by
    intro x hx
    simp only [hfdef, hgdef, Complex.conj_ofReal]
    exact unitary_identity (hunit x hx)
  -- frequently near the real point `1/2`
  have hhalf : ((1 / 2 : ℝ) : ℂ) ∈ stripDom ρ := ofReal_mem_stripDom hρ (by norm_num)
  have hfreq : ∃ᶠ z in 𝓝[≠] ((1 / 2 : ℝ) : ℂ), f z = g z := by
    have ht : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[≠] (1 / 2 : ℝ)) (𝓝[≠] ((1 / 2 : ℝ) : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(Complex.continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩
      exact eventually_nhdsWithin_of_forall fun x hx h ↦ hx (Complex.ofReal_injective h)
    have hev : ∀ᶠ x : ℝ in 𝓝[≠] (1 / 2 : ℝ), f x = g x := by
      refine eventually_nhdsWithin_of_eventually_nhds ?_
      filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
        with x hx
      exact hreal x (Ioo_subset_Icc_self hx)
    exact ht.frequently hev.frequently
  have hpc : IsPreconnected (stripDom ρ) := (convex_stripDom ρ).isPreconnected
  exact (hf.analyticOnNhd (isOpen_stripDom ρ)).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd (isOpen_stripDom ρ)) hpc hhalf hfreq

/-- **The Hermitian part is close to `G`:** `‖G(z) - G^h(z)‖ ≤ δ²/2` on `D(ρ)` when `U` is analytic on
`D(ρ)`, unitary on `[0, 1]`, and `‖U - 1‖ ≤ δ` on `D(ρ)` (`G = i(U - 1)`). -/
theorem norm_sub_hermPart_le {ρ δ : ℝ} (hρ : 0 < ρ) {U : ℂ → 𝕄}
    (hU : DifferentiableOn ℂ U (stripDom ρ)) (hunit : ∀ x ∈ Icc (0 : ℝ) 1, star (U x) * U x = 1)
    (hδ : ∀ z ∈ stripDom ρ, ‖U z - 1‖ ≤ δ) {z : ℂ} (hz : z ∈ stripDom ρ) :
    ‖I • (U z - 1) - hermPart (fun w ↦ I • (U w - 1)) z‖ ≤ δ ^ 2 / 2 := by
  have hid := sub_star_conj_eq_of_unitary hρ hU hunit z hz
  have e : I • (U z - 1) - hermPart (fun w ↦ I • (U w - 1)) z =
      (2⁻¹ : ℝ) • (I • (U z - 1) - star (I • (U (starRingEnd ℂ z) - 1))) := by
    simp only [hermPart]
    module
  rw [e, hid, norm_smul, norm_smul, norm_neg, Complex.norm_I, one_mul, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  have h1 := hδ _ (conj_mem_stripDom hz)
  have h2 := hδ z hz
  have h0 : 0 ≤ δ := (norm_nonneg _).trans h2
  calc 2⁻¹ * ‖star (U (starRingEnd ℂ z) - 1) * (U z - 1)‖
      ≤ 2⁻¹ * (‖star (U (starRingEnd ℂ z) - 1)‖ * ‖U z - 1‖) := by
        gcongr
        exact norm_mul_le _ _
    _ ≤ 2⁻¹ * (δ * δ) := by
        rw [norm_star]
        gcongr
    _ = δ ^ 2 / 2 := by ring

end RoundedClocksExt
