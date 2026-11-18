/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersTransversal

/-!
# Corollary `rates` of resonance.tex for all pairs: `T^{-1/2}` from transversal aliased crossings

`lem_osc_pairs`: Lemma `osc` before the per-pair estimate, `‖Z(1) - 1‖ ≤ ∑_{p≠q} ‖∫ e^{iTΦ_{pq}} α_{pq} E_{pq} Z‖`.
`gap_rate`: a pair whose gap never vanishes contributes `O(1/T) ≤ O(T^{-1/2})`. `cor_rates_transversal`: if every
pair's gap either never vanishes or has a single transversal zero, then `‖Z(1) - 1‖ ≤ C T^{-1/2}` for `T ≥ T₀`,
uniformly over the solutions `Z` (the generator `Y` depends on `T`; its norm is bounded by a fixed `y`, e.g. `‖𝒜‖`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **Lemma `osc`, the pair decomposition** (first line of its proof). -/
theorem lem_osc_pairs {T : ℝ}
    {Φ f : Fin d → Fin d → ℝ → ℝ} {α α' : Fin d → Fin d → ℝ → ℂ} {Y Z : ℝ → 𝕄}
    (hY : ∀ s ∈ Icc (0:ℝ) 1, Y s = ∑ p, ∑ q,
      if p = q then 0 else (Complex.exp (I * T * Φ p q s) * α p q s) • Matrix.single p q (1:ℂ))
    (hZ : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt Z (-(Y s * Z s)) s) (hZ0 : Z 0 = 1)
    (hΦ : ∀ p q, p ≠ q → ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (Φ p q) (f p q s) s)
    (hα : ∀ p q, p ≠ q → ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (α p q) (α' p q s) s) :
    ‖Z 1 - 1‖ ≤ ∑ p, ∑ q, if p = q then 0 else
      ‖∫ s in (0:ℝ)..1, (Complex.exp (I * T * Φ p q s) * α p q s) • (Matrix.single p q (1:ℂ) * Z s)‖ := by
  classical
  set E : Fin d → Fin d → ℝ → 𝕄 := fun p q s ↦ if p = q then 0 else
    (Complex.exp (I * T * Φ p q s) * α p q s) • (Matrix.single p q (1:ℂ) * Z s) with hEdef
  have hZc : ContinuousOn Z (Icc (0:ℝ) 1) := fun s hs ↦
    (hZ s hs).continuousAt.continuousWithinAt
  have hphase : ∀ p q, p ≠ q →
      ContinuousOn (fun s ↦ Complex.exp (I * T * Φ p q s) * α p q s) (Icc (0:ℝ) 1) :=
    fun p q h ↦ (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn
        (fun s hs ↦ (hΦ p q h s hs).continuousAt.continuousWithinAt)))).mul
      (fun s hs ↦ (hα p q h s hs).continuousAt.continuousWithinAt)
  have hYc : ContinuousOn Y (Icc (0:ℝ) 1) := by
    refine ContinuousOn.congr ?_ hY
    refine continuousOn_finset_sum _ fun p _ ↦ continuousOn_finset_sum _ fun q _ ↦ ?_
    by_cases h : p = q
    · simp only [h, if_true]; exact continuousOn_const
    · simp only [h, if_false]; exact (hphase p q h).smul continuousOn_const
  have hEc : ∀ p q, ContinuousOn (E p q) (Icc (0:ℝ) 1) := by
    intro p q
    by_cases h : p = q
    · simp only [hEdef, h, if_true]; exact continuousOn_const
    · simp only [hEdef, h, if_false]; exact (hphase p q h).smul (continuousOn_const.mul hZc)
  have hYZ : ∀ s ∈ Icc (0:ℝ) 1, Y s * Z s = ∑ p, ∑ q, E p q s := by
    intro s hs
    rw [hY s hs, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [hEdef]
    split_ifs
    · exact zero_mul _
    · exact smul_mul_assoc _ _ _
  have hftc : ∫ s in (0:ℝ)..1, -(Y s * Z s) = Z 1 - Z 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hZ s (by rwa [uIcc_of_le zero_le_one] at hs))
      ((hYc.mul hZc).neg.intervalIntegrable_of_Icc zero_le_one)
  have hint : ∫ s in (0:ℝ)..1, Y s * Z s = ∑ p, ∑ q, ∫ s in (0:ℝ)..1, E p q s := by
    rw [intervalIntegral.integral_congr (g := fun s ↦ ∑ p, ∑ q, E p q s)
      (fun s hs ↦ hYZ s (by rwa [uIcc_of_le zero_le_one] at hs))]
    have hi : ∀ p ∈ (Finset.univ : Finset (Fin d)),
        IntervalIntegrable (fun s ↦ ∑ q, E p q s) volume 0 1 := fun p _ ↦
      (continuousOn_finset_sum _ fun q _ ↦ hEc p q).intervalIntegrable_of_Icc zero_le_one
    rw [intervalIntegral.integral_finset_sum hi]
    exact Finset.sum_congr rfl fun p _ ↦ intervalIntegral.integral_finset_sum fun q _ ↦
      (hEc p q).intervalIntegrable_of_Icc zero_le_one
  have hZ1eq : Z 1 - 1 = -∑ p, ∑ q, ∫ s in (0:ℝ)..1, E p q s := by
    rw [← hZ0, ← hftc, intervalIntegral.integral_neg, hint]
  rw [hZ1eq, norm_neg]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_))
  by_cases h : p = q
  · rw [if_pos h]
    simp only [hEdef, if_pos h, intervalIntegral.integral_zero, norm_zero, le_refl]
  rw [if_neg h]
  rw [show (∫ s in (0:ℝ)..1, E p q s) = ∫ s in (0:ℝ)..1,
      (Complex.exp (I * T * Φ p q s) * α p q s) • (Matrix.single p q (1:ℂ) * Z s) by
    simp only [hEdef, if_neg h]]

/-- `T^{-1} ≤ T^{-1/2}` for `T ≥ 1`. -/
theorem inv_le_rpow_neg_half {T : ℝ} (hT : 1 ≤ T) : 1 / T ≤ T ^ (-(1 / 2 : ℝ)) := by
  rw [one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

/-- **A pair without crossing:** if `f` never vanishes on `[0,1]`, its term in Lemma `osc` is
`≤ C T^{-1/2}` (indeed `O(1/T)`) for `T ≥ 1`, uniformly in `G`. -/
theorem gap_rate {A : ℝ} {f f' y : ℝ → ℝ} {α α' : ℝ → ℂ}
    (hf : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt f (f' s) s) (hf'c : ContinuousOn f' (Icc 0 1))
    (hne : ∀ s ∈ Icc (0:ℝ) 1, f s ≠ 0)
    (hα : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt α (α' s) s) (hα'c : ContinuousOn α' (Icc 0 1))
    (hyc : ContinuousOn y (Icc 0 1)) (hαA : ∀ s ∈ Icc (0:ℝ) 1, ‖α s‖ ≤ A) :
    ∃ C : ℝ, ∀ (T : ℝ) (Φ : ℝ → ℝ) (G G' : ℝ → 𝕄), 1 ≤ T →
      (∀ s ∈ Icc (0:ℝ) 1, HasDerivAt Φ (f s) s) →
      (∀ s ∈ Icc (0:ℝ) 1, HasDerivAt G (G' s) s) → ContinuousOn G' (Icc 0 1) →
      (∀ s ∈ Icc (0:ℝ) 1, ‖G' s‖ ≤ y s) → (∀ s ∈ Icc (0:ℝ) 1, ‖G s‖ ≤ 1) →
      ‖∫ s in (0:ℝ)..1, (Complex.exp (I * T * Φ s) * α s) • G s‖ ≤ C * T ^ (-(1 / 2 : ℝ)) := by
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
  exact mul_le_mul_of_nonneg_left (inv_le_rpow_neg_half hT) hK0

/-- **Corollary `rates`, every pair: transversal aliased crossings give `‖Z(1) - 1‖ = O(T^{-1/2})`.** If the gap
`f_{pq}` of every pair either never vanishes on `[0,1]` or has a single zero `s₀ ∈ (0,1)` with `f_{pq}'(s₀) ≠ 0`
(the coupling need not vanish: `r = 0`), then for `T ≥ T₀` every solution `Z` of `Z' = -YZ`, `Z(0) = 1`,
`‖Z‖ ≤ 1`, `‖Y‖ ≤ y`, has `‖Z(1) - 1‖ ≤ C T^{-1/2}`. -/
theorem cor_rates_transversal {Φ f f' : Fin d → Fin d → ℝ → ℝ} {α α' : Fin d → Fin d → ℝ → ℂ}
    {A B : Fin d → Fin d → ℝ} {y : ℝ → ℝ} (hyc : ContinuousOn y (Icc 0 1))
    (hΦ : ∀ p q, p ≠ q → ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (Φ p q) (f p q s) s)
    (hf : ∀ p q, p ≠ q → ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (f p q) (f' p q s) s)
    (hf'c : ∀ p q, p ≠ q → ContinuousOn (f' p q) (Icc 0 1))
    (hα : ∀ p q, p ≠ q → ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (α p q) (α' p q s) s)
    (hα'c : ∀ p q, p ≠ q → ContinuousOn (α' p q) (Icc 0 1))
    (hαA : ∀ p q, p ≠ q → ∀ s ∈ Icc (0:ℝ) 1, ‖α p q s‖ ≤ A p q)
    (hf'B : ∀ p q, p ≠ q → ∀ s ∈ Icc (0:ℝ) 1, |f' p q s| ≤ B p q)
    (hcase : ∀ p q, p ≠ q → (∀ s ∈ Icc (0:ℝ) 1, f p q s ≠ 0) ∨
      ∃ s0 ∈ Ioo (0:ℝ) 1, f p q s0 = 0 ∧ f' p q s0 ≠ 0 ∧
        ∀ s ∈ Icc (0:ℝ) 1, f p q s = 0 → s = s0) :
    ∃ C T0 : ℝ, ∀ (T : ℝ) (Y Z : ℝ → 𝕄), T0 ≤ T →
      (∀ s ∈ Icc (0:ℝ) 1, Y s = ∑ p, ∑ q,
        if p = q then 0 else (Complex.exp (I * T * Φ p q s) * α p q s) • Matrix.single p q (1:ℂ)) →
      (∀ s ∈ Icc (0:ℝ) 1, HasDerivAt Z (-(Y s * Z s)) s) → Z 0 = 1 →
      (∀ s ∈ Icc (0:ℝ) 1, ‖Z s‖ ≤ 1) → (∀ s ∈ Icc (0:ℝ) 1, ‖Y s‖ ≤ y s) →
      ‖Z 1 - 1‖ ≤ C * T ^ (-(1 / 2 : ℝ)) := by
  classical
  have hpair : ∀ p q, ∃ C T0 : ℝ, p ≠ q → ∀ (T : ℝ) (G G' : ℝ → 𝕄), T0 ≤ T →
      (∀ s ∈ Icc (0:ℝ) 1, HasDerivAt G (G' s) s) → ContinuousOn G' (Icc 0 1) →
      (∀ s ∈ Icc (0:ℝ) 1, ‖G' s‖ ≤ y s) → (∀ s ∈ Icc (0:ℝ) 1, ‖G s‖ ≤ 1) →
      ‖∫ s in (0:ℝ)..1, (Complex.exp (I * T * Φ p q s) * α p q s) • G s‖ ≤
        C * T ^ (-(1 / 2 : ℝ)) := by
    intro p q
    by_cases h : p = q
    · exact ⟨0, 0, fun h' ↦ absurd h h'⟩
    rcases hcase p q h with hne | ⟨s0, hs0, hz, hz', hu⟩
    · obtain ⟨C, hC⟩ := gap_rate (hf p q h) (hf'c p q h) hne (hα p q h) (hα'c p q h) hyc
        (hαA p q h)
      exact ⟨C, 1, fun _ T G G' hT hG hG'c hG'y hG1 ↦
        hC T (Φ p q) G G' hT (hΦ p q h) hG hG'c hG'y hG1⟩
    · obtain ⟨C, T0, hC⟩ := transversal_rate hs0 (hf p q h) (hf'c p q h) hz hz' hu (hα p q h)
        (hα'c p q h) hyc (hαA p q h) (hf'B p q h)
      exact ⟨C, T0, fun _ T G G' hT hG hG'c hG'y hG1 ↦
        hC T (Φ p q) G G' hT (hΦ p q h) hG hG'c hG'y hG1⟩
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
