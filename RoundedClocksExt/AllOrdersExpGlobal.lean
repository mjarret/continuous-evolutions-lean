/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersExpMain
public import RoundedClocksExt.AllOrdersEvolution

/-!
# Theorem `exp`: the global corollary

"Consequently `‖∏_{j=1}^{T-1} e^{-iH(j/T)} - Ũ_*(T - ½ ← ½)‖ ≤ C e^{-cT}`, where `Ũ_*` is the evolution of
`H + E_*`" (`analysis/higher-order/allorders.tex`, Theorem `exp`): the telescoping of Theorem `thm:all` over
`T - 1` cells (`norm_orderedProd_sub_le_mul`), with the cell propagators `Ũ_*(j + 1 + τ) Ũ_*(j + ½)⁻¹` of
the evolution (`cellOf`, `orderedProd_cellOf`) and the cell estimate `exp_remainder_cell`. Conventions as in
`all_orders_global` (F7): the evolution is the library's `IsEvolution` of `t ↦ (H + E_*)(t/T)` on `[0, T]`,
`Ũ_*(b ← a) = Ũ_*(b) Ũ_*(a)⋆`, and the product of the samples is `orderedProd` with the latest factor on the
left; `T₀ = 1/ε₀` and `C` are those of `exp_remainder_cell` (depending only on `ρ₀, h, w'`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter Metric
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **Theorem `exp`, global form.** -/
theorem exp_remainder_global [NeZero d] {ρ₀ h w' : ℝ} (hρ₀ : 0 < ρ₀) (hh : 0 ≤ h) (hw'0 : 0 ≤ w')
    (hw' : w' < 2 * π) {H : ℂ → 𝕄} (hHan : DifferentiableOn ℂ H (stripDom ρ₀))
    (hHsym : ∀ z ∈ stripDom ρ₀, star (H (starRingEnd ℂ z)) = H z)
    (hH' : ∀ z ∈ stripDom ρ₀, ‖deriv H z‖ ≤ h) (hwidth : ∀ z ∈ stripDom ρ₀, ‖adL (H z)‖ ≤ w') :
    ∃ T₀ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → T₀ ≤ T → ∃ E : ℂ → 𝕄,
      DifferentiableOn ℂ E (stripDom (ρ₀ / 4)) ∧
      (∀ x : ℝ, (x : ℂ) ∈ stripDom (ρ₀ / 4) → (E x).IsHermitian) ∧
      (∀ z ∈ stripDom (ρ₀ / 4), ‖E z‖ ≤ C / T) ∧
      ∀ U : ℝ → 𝕄, IsEvolution (fun t : ℝ ↦ H ((t / T : ℝ) : ℂ) + E ((t / T : ℝ) : ℂ)) U 0 T →
        ‖orderedProd (T - 1) (fun j ↦ evol (H (((((j : ℕ) + 1 : ℕ) : ℝ) / T : ℝ) : ℂ)) 1) -
          U ((T : ℝ) - 1 / 2) * star (U (1 / 2))‖ ≤
          C * Real.exp (-(ρ₀ / (2 * Real.exp 1 * Real.exp (ρ₀ * h) * khatScalar w')) * T) := by
  obtain ⟨ε₀, C, hε₀, hC0, hmain⟩ := exp_remainder_cell hρ₀ hh hw'0 hw' hHan hHsym hH' hwidth
  refine ⟨1 / ε₀, C, hC0, ?_⟩
  intro T hT hT₀
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by linarith
  have hε : (0 : ℝ) < 1 / T := by positivity
  have hεle : (1 : ℝ) / T ≤ ε₀ := by
    rw [div_le_iff₀ hε₀] at hT₀
    rw [div_le_iff₀ hTpos]
    linarith
  obtain ⟨E, hEan, hEh, hEb, hcell⟩ := hmain (1 / T) hε hεle
  refine ⟨E, hEan, hEh, fun z hz ↦ by have := hEb z hz; rwa [mul_one_div] at this, ?_⟩
  intro U hU
  set G : ℝ → 𝕄 := fun t : ℝ ↦ H ((t / T : ℝ) : ℂ) + E ((t / T : ℝ) : ℂ) with hGdef
  have hρ4 : 0 < ρ₀ / 4 := by positivity
  have hmem : ∀ t ∈ Icc (0 : ℝ) T, (((t / T : ℝ)) : ℂ) ∈ stripDom (ρ₀ / 4) := fun t ht ↦
    ofReal_mem_stripDom hρ4 ⟨div_nonneg ht.1 hTpos.le, by rw [div_le_one hTpos]; exact ht.2⟩
  have hHreal : ∀ y : ℝ, (y : ℂ) ∈ stripDom ρ₀ → (H y).IsHermitian := by
    intro y hy
    have := hHsym _ hy
    rw [Complex.conj_ofReal] at this
    exact this
  have hsub : stripDom (ρ₀ / 4) ⊆ stripDom ρ₀ := stripDom_mono (by linarith)
  have hGherm : ∀ t ∈ Icc (0 : ℝ) T, (G t).IsHermitian := fun t ht ↦
    (hHreal _ (hsub (hmem t ht))).add (hEh _ (hmem t ht))
  have hGc : ContinuousOn G (Icc 0 T) := by
    have hc : Continuous (fun t : ℝ ↦ ((t / T : ℝ) : ℂ)) := by fun_prop
    exact ((hHan.continuousOn.mono hsub).comp hc.continuousOn hmem).add
      (hEan.continuousOn.comp hc.continuousOn hmem)
  have hcellT : ∀ j : Fin (T - 1), ((j : ℕ) : ℝ) + 3 / 2 ≤ T := by
    intro j
    have h2 : ((j : ℕ) : ℝ) + 1 ≤ ((T - 1 : ℕ) : ℝ) := by exact_mod_cast j.isLt
    rw [Nat.cast_sub (by omega), Nat.cast_one] at h2
    linarith
  -- the cell estimates
  have hest : ∀ j : Fin (T - 1), ‖cellOf U j (1 / 2) - evol (H (((((j : ℕ) + 1 : ℕ) : ℝ) / T : ℝ) : ℂ)) 1‖ ≤
      C * (1 / T) * Real.exp (-(ρ₀ / (2 * Real.exp 1 * Real.exp (ρ₀ * h) * khatScalar w')) *
        (1 / (1 / T))) := by
    intro j
    have hj : ((j : ℕ) : ℝ) + 1 ≤ (T : ℝ) - 1 := by
      have h2 : ((j : ℕ) : ℝ) + 1 ≤ ((T - 1 : ℕ) : ℝ) := by exact_mod_cast j.isLt
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at h2
    have hs : ((((j : ℕ) + 1 : ℕ) : ℝ) / T) ∈ Icc (0 : ℝ) 1 := by
      push_cast
      constructor
      · positivity
      · rw [div_le_one hTpos]; linarith
    refine hcell _ hs (cellOf U j) (continuousOn_cellOf hU (hcellT j))
      (cellOf_start hU ⟨by positivity, by linarith [hcellT j]⟩) fun τ hτ ↦ ?_
    have := cellOf_hasDerivAt hTpos hGherm hGc hU (hcellT j) τ hτ
    have e : ((((j : ℕ) + 1 : ℕ) : ℝ) / T + 1 / T * τ) = (((j : ℕ) : ℝ) + 1 + τ) / T := by
      push_cast; field_simp
    convert this using 3
    simp only [hGdef, e]
  -- unit bounds
  have hA : ∀ j : Fin (T - 1), ‖cellOf U j (1 / 2)‖ ≤ 1 := by
    intro j
    unfold cellOf
    have h1 : ‖U (((j : ℕ) : ℝ) + 1 + 1 / 2)‖ ≤ 1 :=
      norm_le_one_of_star_mul_self (hU.2.2.1 _ ⟨by positivity, by linarith [hcellT j]⟩)
    have h2 : ‖star (U (((j : ℕ) : ℝ) + 1 / 2))‖ ≤ 1 := by
      rw [norm_star]
      exact norm_le_one_of_star_mul_self (hU.2.2.1 _ ⟨by positivity, by linarith [hcellT j]⟩)
    exact (norm_mul_le _ _).trans (mul_le_one₀ h1 (norm_nonneg _) h2)
  have hB : ∀ j : Fin (T - 1), ‖evol (H (((((j : ℕ) + 1 : ℕ) : ℝ) / T : ℝ) : ℂ)) 1‖ ≤ 1 := by
    intro j
    have hj : ((j : ℕ) : ℝ) + 1 ≤ (T : ℝ) - 1 := by
      have h2 : ((j : ℕ) : ℝ) + 1 ≤ ((T - 1 : ℕ) : ℝ) := by exact_mod_cast j.isLt
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at h2
    have hs : ((((j : ℕ) + 1 : ℕ) : ℝ) / T) ∈ Icc (0 : ℝ) 1 := by
      push_cast
      constructor
      · positivity
      · rw [div_le_one hTpos]; linarith
    exact norm_evol_le (hHreal _ (ofReal_mem_stripDom hρ₀ hs)) 1
  have hprod := norm_orderedProd_sub_le_mul norm_one_le' (T - 1) _ _ hA hB hest
  rw [orderedProd_cellOf hU (T - 1) (by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith), Nat.cast_sub (by omega),
    Nat.cast_one, norm_sub_rev, show (T : ℝ) - 1 + 1 / 2 = T - 1 / 2 by ring] at hprod
  refine hprod.trans ?_
  rw [one_div_one_div]
  have hX0 : 0 ≤ Real.exp (-(ρ₀ / (2 * Real.exp 1 * Real.exp (ρ₀ * h) * khatScalar w')) * T) :=
    (Real.exp_pos _).le
  have hfac : ((T : ℝ) - 1) * (1 / T) ≤ 1 := by
    rw [← div_eq_mul_one_div, div_le_one hTpos]; linarith
  calc ((T : ℝ) - 1) * (C * (1 / T) *
        Real.exp (-(ρ₀ / (2 * Real.exp 1 * Real.exp (ρ₀ * h) * khatScalar w')) * T))
      = (((T : ℝ) - 1) * (1 / T)) *
          (C * Real.exp (-(ρ₀ / (2 * Real.exp 1 * Real.exp (ρ₀ * h) * khatScalar w')) * T)) := by
        ring
    _ ≤ 1 * (C * Real.exp (-(ρ₀ / (2 * Real.exp 1 * Real.exp (ρ₀ * h) * khatScalar w')) * T)) :=
        mul_le_mul_of_nonneg_right hfac (mul_nonneg hC0 hX0)
    _ = _ := one_mul _

end RoundedClocksExt
