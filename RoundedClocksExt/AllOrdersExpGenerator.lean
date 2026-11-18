/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersKhatHermitian
public import RoundedClocksExt.AllOrdersExpStep
public import RoundedClocksExt.AllOrdersHermitian

/-!
# Theorem `exp`: the interaction-picture generator `u_E(z, τ)` of the complex cell

The proof of Theorem `exp` (`analysis/higher-order/allorders.tex`, Section 3) works with the propagator
`U_E(z)` over the cell of `-i u_E(z, τ)`, where

  `u_E(z, τ) = e^{iτH(z)} (H(z + ετ) - H(z) + E(z + ετ)) e^{-iτH(z)}`  (`expGen`),

for `E` analytic on `D(ρ)`, Hermitian on the reals, and `z ∈ D(ρ - ε/2)` (so that `z + ετ ∈ D(ρ)` for
`|τ| ≤ ½`, `add_mem_stripDom`). This file records the four properties of `u_E` that the quasi-Newton step
needs (with the standing hypotheses on `H`: analytic on `D(ρ₀)`, `H(z̄)† = H(z)`, `‖H'‖ ≤ h`):

* `continuousOn_expGen`: `τ ↦ u_E(z, τ)` is continuous on the closed cell (so `cellProp (expGen H E ε z)` is
  the propagator `U_E(z)`);
* `differentiableOn_expGen`: `z ↦ u_E(z, τ)` is holomorphic on `D(ρ - ε/2)` (so `z ↦ U_E(z)` is, by
  `differentiableOn_cellProp_param`);
* `norm_expGen_le`: `‖u_E(z, τ)‖ ≤ γ (εh/2 + sup ‖E‖)` with `γ = e^{ρ₀ h}` (the note's `V`);
* `expGen_isHermitian`: `u_E(x, τ)` is Hermitian for real `x` (so `U_E(x)` is unitary,
  `star_cellProp_eq_cellPropInv`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter Metric
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `z ∈ D(ρ - δ)`, `‖w‖ ≤ δ` ⇒ `z + w ∈ D(ρ)`. -/
theorem add_mem_stripDom {ρ δ : ℝ} {z w : ℂ} (hz : z ∈ stripDom (ρ - δ)) (hw : ‖w‖ ≤ δ) :
    z + w ∈ stripDom ρ := by
  rw [mem_stripDom] at hz ⊢
  have h1 : infDist (z + w) unitSegment ≤ infDist z unitSegment + dist (z + w) z :=
    infDist_le_infDist_add_dist
  rw [dist_eq_norm, add_sub_cancel_left] at h1
  linarith

/-- `z ↦ e^{-iuH(z)}` is holomorphic where `H` is. -/
theorem differentiableOn_evol_comp {Ω : Set ℂ} {H : ℂ → 𝕄} (hH : DifferentiableOn ℂ H Ω) (u : ℝ) :
    DifferentiableOn ℂ (fun z ↦ evol (H z) u) Ω := by
  have hexp : DifferentiableOn ℂ (NormedSpace.exp : 𝕄 → 𝕄) univ := fun x _ ↦
    (NormedSpace.exp_analytic (𝕂 := ℂ) x).differentiableAt.differentiableWithinAt
  have hin : DifferentiableOn ℂ (fun z ↦ u • (-I • H z)) Ω :=
    (hH.fun_const_smul (-I)).fun_const_smul u
  exact hexp.comp hin (mapsTo_univ _ _)

/-- The interaction-picture generator `u_E(z, τ) = e^{iτH(z)} (H(z + ετ) - H(z) + E(z + ετ)) e^{-iτH(z)}`. -/
def expGen (H E : ℂ → 𝕄) (ε : ℝ) (z : ℂ) (τ : ℝ) : 𝕄 :=
  conjH (H z) (H (z + ((ε * τ : ℝ) : ℂ)) - H z + E (z + ((ε * τ : ℝ) : ℂ))) τ

/-- `z + ετ ∈ D(ρ)` for `z ∈ D(ρ - ε/2)`, `|τ| ≤ ½`. -/
theorem add_mul_mem_stripDom {ρ ε : ℝ} (hε : 0 ≤ ε) {z : ℂ} (hz : z ∈ stripDom (ρ - ε / 2)) {τ : ℝ}
    (hτ : τ ∈ Icc (-1 / 2 : ℝ) (1 / 2)) : z + ((ε * τ : ℝ) : ℂ) ∈ stripDom ρ := by
  refine add_mem_stripDom hz ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hε]
  have : |τ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hτ.1], hτ.2⟩
  nlinarith

section Properties

variable {ρ₀ ρ h ε : ℝ} {H E : ℂ → Matrix (Fin d) (Fin d) ℂ}

/-- `τ ↦ u_E(z, τ)` is continuous on the closed cell. -/
theorem continuousOn_expGen (hε : 0 ≤ ε) (hρ : ρ ≤ ρ₀) (hHan : DifferentiableOn ℂ H (stripDom ρ₀))
    (hEan : DifferentiableOn ℂ E (stripDom ρ)) {z : ℂ} (hz : z ∈ stripDom (ρ - ε / 2)) :
    ContinuousOn (expGen H E ε z) (Icc (-1 / 2 : ℝ) (1 / 2)) := by
  have hmap : MapsTo (fun τ : ℝ ↦ z + ((ε * τ : ℝ) : ℂ)) (Icc (-1 / 2 : ℝ) (1 / 2)) (stripDom ρ) :=
    fun τ hτ ↦ add_mul_mem_stripDom hε hz hτ
  have hshift : Continuous (fun τ : ℝ ↦ z + ((ε * τ : ℝ) : ℂ)) := by fun_prop
  have hH' : ContinuousOn (fun τ : ℝ ↦ H (z + ((ε * τ : ℝ) : ℂ))) (Icc (-1 / 2 : ℝ) (1 / 2)) :=
    (hHan.continuousOn.mono (stripDom_mono hρ)).comp hshift.continuousOn hmap
  have hE' : ContinuousOn (fun τ : ℝ ↦ E (z + ((ε * τ : ℝ) : ℂ))) (Icc (-1 / 2 : ℝ) (1 / 2)) :=
    hEan.continuousOn.comp hshift.continuousOn hmap
  have hY : ContinuousOn (fun τ : ℝ ↦ H (z + ((ε * τ : ℝ) : ℂ)) - H z + E (z + ((ε * τ : ℝ) : ℂ)))
      (Icc (-1 / 2 : ℝ) (1 / 2)) := (hH'.sub continuousOn_const).add hE'
  show ContinuousOn (fun τ ↦ evol (H z) (-τ) * _ * evol (H z) τ) _
  exact (((continuous_evol' (H z)).comp continuous_neg).continuousOn.mul hY).mul
    (continuous_evol' (H z)).continuousOn

/-- `z ↦ u_E(z, τ)` is holomorphic on `D(ρ - ε/2)`. -/
theorem differentiableOn_expGen (hε : 0 ≤ ε) (hρ : ρ ≤ ρ₀) (hHan : DifferentiableOn ℂ H (stripDom ρ₀))
    (hEan : DifferentiableOn ℂ E (stripDom ρ)) {τ : ℝ} (hτ : τ ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    DifferentiableOn ℂ (fun z ↦ expGen H E ε z τ) (stripDom (ρ - ε / 2)) := by
  have hsub : stripDom (ρ - ε / 2) ⊆ stripDom ρ₀ :=
    (stripDom_mono (by linarith)).trans (stripDom_mono hρ)
  have hmap : MapsTo (fun z : ℂ ↦ z + ((ε * τ : ℝ) : ℂ)) (stripDom (ρ - ε / 2)) (stripDom ρ) :=
    fun z hz ↦ add_mul_mem_stripDom hε hz hτ
  have hshift : DifferentiableOn ℂ (fun z : ℂ ↦ z + ((ε * τ : ℝ) : ℂ)) (stripDom (ρ - ε / 2)) :=
    differentiableOn_id.add_const _
  have hH1 : DifferentiableOn ℂ H (stripDom (ρ - ε / 2)) := hHan.mono hsub
  have hH' : DifferentiableOn ℂ (fun z ↦ H (z + ((ε * τ : ℝ) : ℂ))) (stripDom (ρ - ε / 2)) :=
    (hHan.mono (stripDom_mono hρ)).comp hshift hmap
  have hE' : DifferentiableOn ℂ (fun z ↦ E (z + ((ε * τ : ℝ) : ℂ))) (stripDom (ρ - ε / 2)) :=
    hEan.comp hshift hmap
  have hY : DifferentiableOn ℂ (fun z ↦ H (z + ((ε * τ : ℝ) : ℂ)) - H z + E (z + ((ε * τ : ℝ) : ℂ)))
      (stripDom (ρ - ε / 2)) := (hH'.sub hH1).add hE'
  show DifferentiableOn ℂ (fun z ↦ evol (H z) (-τ) * _ * evol (H z) τ) _
  exact ((differentiableOn_evol_comp hH1 (-τ)).mul hY).mul (differentiableOn_evol_comp hH1 τ)

/-- **The bound `V ≤ γ(εh/2 + sup ‖E‖)`:** `‖u_E(z, τ)‖ ≤ e^{ρ₀h} (εh/2 + e₀)` for `z ∈ D(ρ - ε/2)`,
`|τ| ≤ ½`, when `‖E‖ ≤ e₀` on `D(ρ)`. -/
theorem norm_expGen_le (hε : 0 ≤ ε) (hρ : ρ ≤ ρ₀) (hh : 0 ≤ h)
    (hHan : DifferentiableOn ℂ H (stripDom ρ₀))
    (hHsym : ∀ z ∈ stripDom ρ₀, star (H (starRingEnd ℂ z)) = H z)
    (hH' : ∀ z ∈ stripDom ρ₀, ‖deriv H z‖ ≤ h) {e₀ : ℝ} (hE : ∀ z ∈ stripDom ρ, ‖E z‖ ≤ e₀)
    {z : ℂ} (hz : z ∈ stripDom (ρ - ε / 2)) {τ : ℝ} (hτ : τ ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    ‖expGen H E ε z τ‖ ≤ Real.exp (ρ₀ * h) * (ε * h / 2 + e₀) := by
  have hz₀ : z ∈ stripDom ρ₀ := (stripDom_mono (by linarith)) hz
  have hzc : z + ((ε * τ : ℝ) : ℂ) ∈ stripDom ρ := add_mul_mem_stripDom hε hz hτ
  have hzc₀ : z + ((ε * τ : ℝ) : ℂ) ∈ stripDom ρ₀ := (stripDom_mono hρ) hzc
  have hτ' : |τ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hτ.1], hτ.2⟩
  -- the mean value inequality on the convex domain
  have hdiff : ∀ w ∈ stripDom ρ₀, DifferentiableAt ℂ H w := fun w hw ↦
    hHan.differentiableAt ((isOpen_stripDom ρ₀).mem_nhds hw)
  have hmv : ‖H (z + ((ε * τ : ℝ) : ℂ)) - H z‖ ≤ h * (ε / 2) := by
    refine ((convex_stripDom ρ₀).norm_image_sub_le_of_norm_deriv_le hdiff hH' hz₀ hzc₀).trans ?_
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hε]
    gcongr
    nlinarith [mul_le_mul_of_nonneg_left hτ' hε]
  have hY : ‖H (z + ((ε * τ : ℝ) : ℂ)) - H z + E (z + ((ε * τ : ℝ) : ℂ))‖ ≤ ε * h / 2 + e₀ := by
    refine (norm_add_le _ _).trans ?_
    have := hE _ hzc
    linarith
  -- the conjugation costs at most `γ`
  have hγ := norm_evol_mul_norm_evol_le hh hHan hHsym hH' hz₀ (τ := -τ) (by rwa [abs_neg])
  rw [neg_neg] at hγ
  have hY0 : 0 ≤ ε * h / 2 + e₀ := (norm_nonneg _).trans hY
  show ‖evol (H z) (-τ) * _ * evol (H z) τ‖ ≤ _
  calc ‖evol (H z) (-τ) * (H (z + ((ε * τ : ℝ) : ℂ)) - H z + E (z + ((ε * τ : ℝ) : ℂ))) *
        evol (H z) τ‖
      ≤ ‖evol (H z) (-τ)‖ * ‖H (z + ((ε * τ : ℝ) : ℂ)) - H z + E (z + ((ε * τ : ℝ) : ℂ))‖ *
          ‖evol (H z) τ‖ := by
        refine (norm_mul_le _ _).trans ?_
        gcongr
        exact norm_mul_le _ _
    _ ≤ ‖evol (H z) (-τ)‖ * (ε * h / 2 + e₀) * ‖evol (H z) τ‖ := by gcongr
    _ = (‖evol (H z) (-τ)‖ * ‖evol (H z) τ‖) * (ε * h / 2 + e₀) := by ring
    _ ≤ Real.exp (ρ₀ * h) * (ε * h / 2 + e₀) := by gcongr

/-- **Hermiticity on the reals:** `u_E(x, τ)` is Hermitian for real `x ∈ D(ρ - ε/2)` when `E` is Hermitian
on the real points of `D(ρ)`. -/
theorem expGen_isHermitian (hε : 0 ≤ ε) (hρ : ρ ≤ ρ₀)
    (hHsym : ∀ z ∈ stripDom ρ₀, star (H (starRingEnd ℂ z)) = H z)
    (hEh : ∀ x : ℝ, (x : ℂ) ∈ stripDom ρ → (E x).IsHermitian) {x : ℝ}
    (hx : (x : ℂ) ∈ stripDom (ρ - ε / 2)) {τ : ℝ} (hτ : τ ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    (expGen H E ε x τ).IsHermitian := by
  have hHreal : ∀ y : ℝ, (y : ℂ) ∈ stripDom ρ₀ → (H y).IsHermitian := by
    intro y hy
    have := hHsym _ hy
    rw [Complex.conj_ofReal] at this
    exact this
  have hx₀ : (x : ℂ) ∈ stripDom ρ₀ := (stripDom_mono (by linarith)) hx
  have e : (x : ℂ) + ((ε * τ : ℝ) : ℂ) = ((x + ε * τ : ℝ) : ℂ) := by push_cast; ring
  have hxc : ((x + ε * τ : ℝ) : ℂ) ∈ stripDom ρ := by
    rw [← e]
    exact add_mul_mem_stripDom hε hx hτ
  have hxc₀ : ((x + ε * τ : ℝ) : ℂ) ∈ stripDom ρ₀ := (stripDom_mono hρ) hxc
  unfold expGen
  rw [e]
  exact conjH_isHermitian (hHreal x hx₀) (((hHreal _ hxc₀).sub (hHreal x hx₀)).add (hEh _ hxc)) τ

end Properties

end RoundedClocksExt
