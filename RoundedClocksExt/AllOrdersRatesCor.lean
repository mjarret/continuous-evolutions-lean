/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersRatesOrder
public import RoundedClocksExt.AllOrdersRatesAll

/-!
# Corollary `rates`, every pair, crossings of any order (resonance.tex)

`cor_rates_crossings`: if the folded gap of every pair either never vanishes on `[0, 1]` or has finitely many
zeros, each of finite order `ν` with coupling `O(|s - s₀|^r)` (`osc_crossings_rate`), then
`‖Z(1) - 1‖ ≤ C T^{-β}` for every `β ≤ min(1, min_{s₀} (r+1)/(ν+r+1))` and all `T ≥ T₀`. This generalizes
`cor_rates_transversal` (`ν = 1`, `r = 0`, `β = 1/2`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **A pair without crossing**, its term in Lemma `osc` is `O(1/T) ≤ C T^{-β}` for `β ≤ 1`, `T ≥ 1`. -/
theorem gap_rate_le {β A : ℝ} (hβ : β ≤ 1) {f f' y : ℝ → ℝ} {α α' : ℝ → ℂ}
    (hf : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt f (f' s) s) (hf'c : ContinuousOn f' (Icc 0 1))
    (hne : ∀ s ∈ Icc (0:ℝ) 1, f s ≠ 0)
    (hα : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt α (α' s) s) (hα'c : ContinuousOn α' (Icc 0 1))
    (hyc : ContinuousOn y (Icc 0 1)) (hαA : ∀ s ∈ Icc (0:ℝ) 1, ‖α s‖ ≤ A) :
    ∃ C : ℝ, ∀ (T : ℝ) (Φ : ℝ → ℝ) (G G' : ℝ → 𝕄), 1 ≤ T →
      (∀ s ∈ Icc (0:ℝ) 1, HasDerivAt Φ (f s) s) →
      (∀ s ∈ Icc (0:ℝ) 1, HasDerivAt G (G' s) s) → ContinuousOn G' (Icc 0 1) →
      (∀ s ∈ Icc (0:ℝ) 1, ‖G' s‖ ≤ y s) → (∀ s ∈ Icc (0:ℝ) 1, ‖G s‖ ≤ 1) →
      ‖∫ s in (0:ℝ)..1, (Complex.exp (I * T * Φ s) * α s) • G s‖ ≤ C * T ^ (-β) := by
  have hfc : ContinuousOn (fun s ↦ |f s|) (Icc (0:ℝ) 1) := fun s hs ↦
    (hf s hs).continuousAt.continuousWithinAt.abs
  obtain ⟨s1, hs1, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, zero_le_one⟩ hfc
  set δ := |f s1| with hδdef
  have hδ : 0 < δ := abs_pos.mpr (hne s1 hs1)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hαA 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨(2 * A + (∫ s in (0:ℝ)..1, ‖α' s‖) + A * ∫ s in (0:ℝ)..1, y s) / δ +
    A * ∫ s in (0:ℝ)..1, |f' s| / f s ^ 2, fun T Φ G G' hT hΦ hG hG'c hG'y hG1 ↦ ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT
  have h := osc_pieces_bound (M := 1) (x := fun i ↦ if i = 0 then 0 else 1) hT0 hδ (by simp)
    (by simp) (fun i hi ↦ by interval_cases i; simp) {0} hΦ hf hf'c hα hα'c hG hG'c hyc hG'y
    (fun i hi s hs ↦ by
      rw [Finset.mem_singleton.mp hi] at hs
      exact hmin (by simpa using hs)) hαA hG1
  have hb : (Finset.range 1).filter (· ∉ ({0} : Finset ℕ)) = ∅ := by decide
  have hg : (Finset.range 1).filter (· ∈ ({0} : Finset ℕ)) = {0} := by decide
  simp only [hb, hg, Finset.sum_empty, Finset.sum_singleton, Finset.card_singleton, zero_add,
    Nat.cast_one, mul_one] at h
  simp only [if_pos, one_ne_zero, if_false] at h
  have hy0 : 0 ≤ ∫ s in (0:ℝ)..1, y s :=
    intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ (norm_nonneg _).trans (hG'y s hs)
  have ha0 : 0 ≤ ∫ s in (0:ℝ)..1, ‖α' s‖ :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ norm_nonneg _
  have hv0 : 0 ≤ ∫ s in (0:ℝ)..1, |f' s| / f s ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ div_nonneg (abs_nonneg _) (sq_nonneg _)
  set K := (2 * A + (∫ s in (0:ℝ)..1, ‖α' s‖) + A * ∫ s in (0:ℝ)..1, y s) / δ +
    A * ∫ s in (0:ℝ)..1, |f' s| / f s ^ 2 with hKdef
  have hK0 : 0 ≤ K := by positivity
  have hKT : (2 * A + (∫ s in (0:ℝ)..1, ‖α' s‖) + A * ∫ s in (0:ℝ)..1, y s) / (T * δ) +
      A / T * ∫ s in (0:ℝ)..1, |f' s| / f s ^ 2 = K * (1 / T) := by
    rw [hKdef]; field_simp
  refine h.trans ?_
  rw [hKT]
  refine mul_le_mul_of_nonneg_left ?_ hK0
  rw [one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hT (by linarith)

/-- **Corollary `rates`, every pair, crossings of any order.** -/
theorem cor_rates_crossings {β : ℝ} (hβ1 : β ≤ 1) {Φ f f' : Fin d → Fin d → ℝ → ℝ}
    {α α' : Fin d → Fin d → ℝ → ℂ} {A : Fin d → Fin d → ℝ} {y : ℝ → ℝ} (hyc : ContinuousOn y (Icc 0 1))
    (hΦ : ∀ p q, p ≠ q → ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (Φ p q) (f p q s) s)
    (hf : ∀ p q, p ≠ q → ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (f p q) (f' p q s) s)
    (hf'c : ∀ p q, p ≠ q → ContinuousOn (f' p q) (Icc 0 1))
    (hα : ∀ p q, p ≠ q → ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (α p q) (α' p q s) s)
    (hα'c : ∀ p q, p ≠ q → ContinuousOn (α' p q) (Icc 0 1))
    (hαA : ∀ p q, p ≠ q → ∀ s ∈ Icc (0:ℝ) 1, ‖α p q s‖ ≤ A p q)
    (hcase : ∀ p q, p ≠ q → (∀ s ∈ Icc (0:ℝ) 1, f p q s ≠ 0) ∨
      ∃ (m : ℕ) (x s0 r K ρ' : ℕ → ℝ) (ν : ℕ → ℕ) (D : ℕ → ℝ → ℝ),
        (∀ s ∈ Icc (0:ℝ) 1, D 0 s = f p q s) ∧ (∀ s ∈ Icc (0:ℝ) 1, D 1 s = f' p q s) ∧
        x 0 = 0 ∧ x m = 1 ∧ (∀ k < m, x k < x (k + 1)) ∧ (∀ k < m, 1 ≤ ν k) ∧
        (∀ k < m, ∀ j < ν k, ∀ s, HasDerivAt (D j) (D (j + 1) s) s) ∧
        (∀ k < m, ContinuousAt (D (ν k)) (s0 k)) ∧
        (∀ k < m, ∀ j < ν k, D j (s0 k) = 0) ∧ (∀ k < m, D (ν k) (s0 k) ≠ 0) ∧
        (∀ k < m, s0 k ∈ Icc (x k) (x (k + 1))) ∧
        (∀ k < m, ∀ s ∈ Icc (x k) (x (k + 1)), D 0 s = 0 → s = s0 k) ∧
        (∀ k < m, 0 ≤ r k) ∧ (∀ k < m, 0 ≤ K k) ∧ (∀ k < m, 0 < ρ' k) ∧
        (∀ k < m, ∀ s ∈ Icc (s0 k - ρ' k) (s0 k + ρ' k), s ∈ Icc (0:ℝ) 1 → ‖α p q s‖ ≤ K k * |s - s0 k| ^ r k) ∧
        (∀ k < m, β ≤ (r k + 1) / ((ν k : ℝ) + r k + 1))) :
    ∃ C T0 : ℝ, ∀ (T : ℝ) (Y Z : ℝ → 𝕄), T0 ≤ T →
      (∀ s ∈ Icc (0:ℝ) 1, Y s = ∑ p, ∑ q,
        if p = q then 0 else (Complex.exp (I * T * Φ p q s) * α p q s) • Matrix.single p q (1:ℂ)) →
      (∀ s ∈ Icc (0:ℝ) 1, HasDerivAt Z (-(Y s * Z s)) s) → Z 0 = 1 →
      (∀ s ∈ Icc (0:ℝ) 1, ‖Z s‖ ≤ 1) → (∀ s ∈ Icc (0:ℝ) 1, ‖Y s‖ ≤ y s) →
      ‖Z 1 - 1‖ ≤ C * T ^ (-β) := by
  classical
  have hpair : ∀ p q, ∃ C T0 : ℝ, p ≠ q → ∀ (T : ℝ) (G G' : ℝ → 𝕄), T0 ≤ T →
      (∀ s ∈ Icc (0:ℝ) 1, HasDerivAt G (G' s) s) → ContinuousOn G' (Icc 0 1) →
      (∀ s ∈ Icc (0:ℝ) 1, ‖G' s‖ ≤ y s) → (∀ s ∈ Icc (0:ℝ) 1, ‖G s‖ ≤ 1) →
      ‖∫ s in (0:ℝ)..1, (Complex.exp (I * T * Φ p q s) * α p q s) • G s‖ ≤
        C * T ^ (-β) := by
    intro p q
    by_cases h : p = q
    · exact ⟨0, 0, fun h' ↦ absurd h h'⟩
    rcases hcase p q h with hne | ⟨m, x, s0, r, K, ρ', ν, D, hD0, hD1, hx0, hxm, hx, hν, hD, hDc, hz, hnz, hs0,
        honly, hr, hK, hρ', hαK, hβ⟩
    · obtain ⟨C, hC⟩ := gap_rate_le hβ1 (hf p q h) (hf'c p q h) hne (hα p q h) (hα'c p q h) hyc
        (hαA p q h)
      exact ⟨C, 1, fun _ T G G' hT hG hG'c hG'y hG1 ↦
        hC T (Φ p q) G G' hT (hΦ p q h) hG hG'c hG'y hG1⟩
    · obtain ⟨C, T0, hC⟩ := osc_crossings_rate hx0 hxm hx hν hD hDc hz hnz hs0 honly
        ((hf'c p q h).congr fun s hs ↦ hD1 s hs) hr hK hρ'
        (fun s hs ↦ by rw [hD0 s hs]; exact hΦ p q h s hs) (hα p q h) (hα'c p q h) hyc (hαA p q h) hαK hβ
      exact ⟨C, T0, fun _ T G G' hT hG hG'c hG'y hG1 ↦ hC T hT G G' hG hG'c hG'y hG1⟩
  choose Cf T0f hCT using hpair
  refine ⟨∑ p, ∑ q, if p = q then 0 else Cf p q, 1 + ∑ p, ∑ q, |T0f p q|,
    fun T Y Z hT hY hZ hZ0 hZ1 hYy ↦ ?_⟩
  have hsum0 : 0 ≤ ∑ p, ∑ q, |T0f p q| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hT0pq : ∀ p q, T0f p q ≤ T := by
    intro p q
    have h1 : |T0f p q| ≤ ∑ q', |T0f p q'| :=
      Finset.single_le_sum (f := fun q' ↦ |T0f p q'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ q)
    have h2 : ∑ q', |T0f p q'| ≤ ∑ p', ∑ q', |T0f p' q'| :=
      Finset.single_le_sum (f := fun p' ↦ ∑ q', |T0f p' q'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p)
    linarith [le_abs_self (T0f p q)]
  have hZc : ContinuousOn Z (Icc (0:ℝ) 1) := fun s hs ↦
    (hZ s hs).continuousAt.continuousWithinAt
  have hYc : ContinuousOn Y (Icc (0:ℝ) 1) := by
    refine ContinuousOn.congr ?_ hY
    refine continuousOn_finset_sum _ fun p _ ↦ continuousOn_finset_sum _ fun q _ ↦ ?_
    by_cases h : p = q
    · simp only [h, if_true]; exact continuousOn_const
    · simp only [h, if_false]
      exact ((Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn
          (fun s hs ↦ (hΦ p q h s hs).continuousAt.continuousWithinAt)))).mul
        (fun s hs ↦ (hα p q h s hs).continuousAt.continuousWithinAt)).smul continuousOn_const
  refine (lem_osc_pairs hY hZ hZ0 hΦ hα).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  by_cases h : p = q
  · simp [h]
  rw [if_neg h, if_neg h]
  refine hCT p q h T (fun s ↦ Matrix.single p q (1:ℂ) * Z s)
    (fun s ↦ Matrix.single p q (1:ℂ) * -(Y s * Z s)) (hT0pq p q)
    (fun s hs ↦ (hZ s hs).const_mul _) (continuousOn_const.mul (hYc.mul hZc).neg)
    (fun s hs ↦ ?_) (fun s hs ↦ ?_)
  · calc ‖Matrix.single p q (1:ℂ) * -(Y s * Z s)‖
        ≤ ‖(Matrix.single p q (1:ℂ) : 𝕄)‖ * ‖-(Y s * Z s)‖ := norm_mul_le _ _
      _ = ‖Y s * Z s‖ := by rw [norm_single_one, one_mul, norm_neg]
      _ ≤ ‖Y s‖ * ‖Z s‖ := norm_mul_le _ _
      _ ≤ ‖Y s‖ * 1 := mul_le_mul_of_nonneg_left (hZ1 s hs) (norm_nonneg _)
      _ ≤ y s := by rw [mul_one]; exact hYy s hs
  · calc ‖Matrix.single p q (1:ℂ) * Z s‖
        ≤ ‖(Matrix.single p q (1:ℂ) : 𝕄)‖ * ‖Z s‖ := norm_mul_le _ _
      _ = ‖Z s‖ := by rw [norm_single_one, one_mul]
      _ ≤ 1 := hZ1 s hs

end RoundedClocksExt
