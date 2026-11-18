/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersUniquenessBridgeFinite

/-!
# The analytic uniqueness clause of Theorem `all` with the note's literal hypothesis (`ε = 1/T`)

`eq_PhiOn_of_cell_mismatch_le_finite` assumes the cell mismatch `O(ε^{K+1})` for all real
`0 < ε ≤ ε₀`. The note's sentence ("if `X_1, …, X_K` are smooth and independent of `T`, and the
evolution of `(H + Σ T^{-n} X_n)(t/T)` satisfies the cell condition in place of `Ũ_K`, uniformly in
`s`, then `X_n = Φ_n`") only quantifies over integers `T`. This file proves the clause under that
literal hypothesis: the mismatch bound `C (1/T)^{K+1}` for integers `T ≥ T₀` suffices
(`eq_PhiOn_of_cell_mismatch_le_finite_nat`), via the sequence form of the coefficient lemma
(`coeff_eq_zero_of_norm_sum_le_nat`: a polynomial that is `O(ε^{K+1})` along `ε = 1/T, T ≥ T₀`
has zero coefficients).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- If `‖Σ_{q=1}^{K} (1/T)^q c_q‖ ≤ A (1/T)^{K+1}` for all integers `T ≥ T₀`, then
`c_1 = ⋯ = c_K = 0`. -/
theorem coeff_eq_zero_of_norm_sum_le_nat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℕ → E) (K : ℕ) {A : ℝ} (T₀ : ℕ)
    (h : ∀ T : ℕ, T₀ ≤ T →
      ‖∑ q ∈ Finset.Icc 1 K, (1 / (T : ℝ)) ^ q • c q‖ ≤ A * (1 / (T : ℝ)) ^ (K + 1)) :
    ∀ q, 1 ≤ q → q ≤ K → c q = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn1 hnK
  have hlow : ∀ q, 1 ≤ q → q < n → c q = 0 := fun q hq1 hqn ↦ ih q hqn hq1 (by omega)
  set S : ℝ := ∑ q ∈ Finset.Icc 1 K, ‖c q‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun q _ ↦ norm_nonneg _
  have hA0 : 0 ≤ A := by
    have hle := h (max T₀ 1) (le_max_left _ _)
    have hM : 0 < max T₀ 1 := by have := le_max_right T₀ 1; omega
    have hT : (0 : ℝ) < ((max T₀ 1 : ℕ) : ℝ) := by exact_mod_cast hM
    have hpos : 0 < (1 / ((max T₀ 1 : ℕ) : ℝ)) ^ (K + 1) := pow_pos (by positivity) _
    nlinarith [norm_nonneg (∑ q ∈ Finset.Icc 1 K, (1 / ((max T₀ 1 : ℕ) : ℝ)) ^ q • c q)]
  have hnmem : n ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hn1, hnK⟩
  -- the key bound: `‖c n‖ ≤ ε (A + S)` for every `0 < ε ≤ 1` at which the hypothesis holds
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ‖∑ q ∈ Finset.Icc 1 K, ε ^ q • c q‖ ≤ A * ε ^ (K + 1) → ‖c n‖ ≤ ε * (A + S) := by
    intro ε hε hε1 hbound
    have hsplit := Finset.sum_erase_add (Finset.Icc 1 K) (fun q ↦ ε ^ q • c q) hnmem
    have h1 : ‖ε ^ n • c n‖ ≤ ‖∑ q ∈ Finset.Icc 1 K, ε ^ q • c q‖ +
        ‖∑ q ∈ (Finset.Icc 1 K).erase n, ε ^ q • c q‖ := by
      have heq : ε ^ n • c n = (∑ q ∈ Finset.Icc 1 K, ε ^ q • c q) -
          ∑ q ∈ (Finset.Icc 1 K).erase n, ε ^ q • c q := by
        rw [eq_sub_iff_add_eq, add_comm]
        exact hsplit
      rw [heq]
      exact norm_sub_le _ _
    have h2 : ‖∑ q ∈ (Finset.Icc 1 K).erase n, ε ^ q • c q‖ ≤ ε ^ (n + 1) * S := by
      refine (norm_sum_le _ _).trans ?_
      rw [hS, Finset.mul_sum]
      refine (Finset.sum_le_sum fun q hq ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset n _) fun q _ _ ↦ by positivity)
      have hqn : q ≠ n := Finset.ne_of_mem_erase hq
      have hq' := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hq)
      rcases lt_or_gt_of_ne hqn with hlt | hgt
      · rw [hlow q hq'.1 hlt, smul_zero, norm_zero]
        positivity
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hε.le _)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hε.le hε1 hgt) (norm_nonneg _)
    have h3 : ε ^ (K + 1) ≤ ε ^ (n + 1) := pow_le_pow_of_le_one hε.le hε1 (by omega)
    have h4 : ε ^ n * ‖c n‖ ≤ ε ^ n * (ε * (A + S)) := by
      have : ‖ε ^ n • c n‖ = ε ^ n * ‖c n‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hε.le _)]
      rw [← this]
      calc ‖ε ^ n • c n‖ ≤ A * ε ^ (K + 1) + ε ^ (n + 1) * S :=
            h1.trans (add_le_add hbound h2)
        _ ≤ A * ε ^ (n + 1) + ε ^ (n + 1) * S := by gcongr
        _ = ε ^ n * (ε * (A + S)) := by ring
    exact le_of_mul_le_mul_left h4 (pow_pos hε _)
  -- let `T → ∞`
  by_contra hne
  have hpos : 0 < ‖c n‖ := norm_pos_iff.mpr hne
  obtain ⟨T, hT⟩ := exists_nat_gt (max (T₀ : ℝ) (2 * (A + S + 1) / ‖c n‖))
  have hTT₀ : T₀ ≤ T := by
    have : (T₀ : ℝ) < T := (le_max_left _ _).trans_lt hT
    exact_mod_cast this.le
  have hdiv : 0 < 2 * (A + S + 1) / ‖c n‖ := by positivity
  have hTpos : (0 : ℝ) < T := hdiv.trans ((le_max_right _ _).trans_lt hT)
  have hT1 : (1 : ℝ) ≤ T := by
    have : 0 < T := by exact_mod_cast hTpos
    exact_mod_cast this
  have h1 : 2 * (A + S + 1) < T * ‖c n‖ := by
    have := (le_max_right _ _).trans_lt hT
    rwa [div_lt_iff₀ hpos] at this
  have h2 := key (1 / T) (by positivity) ((div_le_one hTpos).mpr hT1) (h T hTT₀)
  have h3 : 1 / (T : ℝ) * (A + S) < ‖c n‖ := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ hTpos]
    linarith
  linarith

/-- **The analytic uniqueness clause of Theorem `all`, with the note's literal hypothesis.** For
`H ∈ C^{K+1}([0, 1])` Hermitian of width `w < 2π` and Hermitian competitors
`Ψₙ ∈ C^{K+1-n}([0, 1])`: if there are `C` and `T₀` such that for every `s ∈ [0, 1]`, every integer
`T ≥ T₀` with the cell `s + (1/T)[-1/2, 1/2]` inside `[0, 1]`, every cell propagator `P` of
`H + Σ T^{-n} Ψₙ` on that cell satisfies `‖P(1/2) - e^{-iH(s)}‖ ≤ C (1/T)^{K+1}`, then `Ψₙ = Φₙ` on
`[0, 1]` for `1 ≤ n ≤ K`. The real-`ε` form is `eq_PhiOn_of_cell_mismatch_le_finite`. -/
theorem eq_PhiOn_of_cell_mismatch_le_finite_nat (H : ℝ → 𝕄)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q,
      |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (K : ℕ) (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1)) (Ψ : ℕ → ℝ → 𝕄)
    (hΨ : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, (Ψ l t).IsHermitian)
    (hΨsm : ∀ n ∈ Finset.Icc 1 K, ContDiffOn ℝ ((K - n + 1 : ℕ) : WithTop ℕ∞) (Ψ n) (Icc 0 1))
    {C : ℝ} (T₀ : ℕ)
    (hmis : ∀ s ∈ Icc (0 : ℝ) 1, ∀ T : ℕ, T₀ ≤ T →
      (∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), s + (1 / (T : ℝ)) * τ ∈ Icc (0 : ℝ) 1) →
      ∀ P : ℝ → 𝕄, ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2)) → P (-1 / 2) = 1 →
        (∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
          HasDerivAt P
            (-I • (corrGen H Ψ K (1 / (T : ℝ)) (s + (1 / (T : ℝ)) * τ) * P τ)) τ) →
        ‖P (1 / 2) - evol (H s) 1‖ ≤ C * (1 / (T : ℝ)) ^ (K + 1)) :
    ∀ n, 1 ≤ n → n ≤ K → EqOn (Ψ n) (PhiOn (Icc 0 1) H n) (Icc 0 1) := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  -- derivative bounds by compactness
  obtain ⟨CH, hCH⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hsm.continuousOn_iteratedDerivWithin le_rfl hD)
  have hΦb : ∀ n, ∃ C : ℝ, n ∈ Finset.Icc 1 K → ∀ y ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (K - n + 1) (Ψ n) (Icc 0 1) y‖ ≤ C := by
    intro n
    by_cases hn : n ∈ Finset.Icc 1 K
    · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((hΨsm n hn).continuousOn_iteratedDerivWithin le_rfl hD)
      exact ⟨C, fun _ ↦ hC⟩
    · exact ⟨0, fun h ↦ absurd h hn⟩
  choose CΦ hCΦ using hΦb
  have hMb : ∀ m, ∃ Mm : ℝ, m ≤ K → ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2),
      ‖uCoeffOn (Icc 0 1) H Ψ m p.1 p.2‖ ≤ Mm := by
    intro m
    by_cases hm : m ≤ K
    · have hHm : ContDiffOn ℝ (m : WithTop ℕ∞) H (Icc 0 1) :=
        hsm.of_le (by exact_mod_cast (show m ≤ K + 1 by omega))
      have hΦm : ∀ l ∈ Finset.Icc 1 m,
          ContDiffOn ℝ ((m - l : ℕ) : WithTop ℕ∞) (Ψ l) (Icc 0 1) := by
        intro l hl
        have hl' := Finset.mem_Icc.mp hl
        exact (hΨsm l (Finset.mem_Icc.mpr ⟨hl'.1, by omega⟩)).of_le
          (by exact_mod_cast (show m - l ≤ K - l + 1 by omega))
      obtain ⟨Mm, hMm⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        ((continuousOn_uCoeffOn_prod_finite hD m hHm hΦm).mono
          (Set.prod_mono le_rfl (Set.subset_univ _)))
      exact ⟨Mm, fun _ ↦ hMm⟩
    · exact ⟨0, fun h ↦ absurd h hm⟩
  choose M hM using hMb
  have hM0 : ∀ m, m ≤ K → 0 ≤ M m := fun m hm ↦
    (norm_nonneg _).trans (hM m hm (0, 0) (Set.mk_mem_prod (by norm_num) (by norm_num)))
  set B := ∑ m ∈ Finset.range K, M (m + 1) with hBdef
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun m hm ↦
    hM0 (m + 1) (by have := Finset.mem_range.mp hm; omega)
  have hexp : 0 ≤ Real.exp B - 1 := by linarith [Real.one_le_exp hB0]
  set A : ℝ := C + ((CH + ∑ n ∈ Finset.Icc 1 K, CΦ n) + 2 * (Real.exp B - 1)) with hA
  -- the cell coefficients vanish at interior samples
  have hvan : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ q, 1 ≤ q → q ≤ K → cellCoeffOn (Icc 0 1) H Ψ q s = 0 := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
    set ε₁ : ℝ := min (1 / 2) (min (2 * s) (2 * (1 - s))) with hε₁
    have hε₁0 : 0 < ε₁ := lt_min (by norm_num)
      (lt_min (by linarith [hs.1]) (by linarith [hs.2]))
    refine coeff_eq_zero_of_norm_sum_le_nat (fun q ↦ cellCoeffOn (Icc 0 1) H Ψ q s) K
      (A := A) (max T₀ (⌈1 / ε₁⌉₊ + 2)) fun T hT ↦ ?_
    have hTT₀ : T₀ ≤ T := (le_max_left _ _).trans hT
    have hTc : ⌈1 / ε₁⌉₊ + 2 ≤ T := (le_max_right _ _).trans hT
    have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
    set ε : ℝ := 1 / (T : ℝ) with hεdef
    have hε : 0 < ε := by positivity
    have hεε₁ : ε ≤ ε₁ := by
      have hc : (⌈1 / ε₁⌉₊ : ℝ) ≤ T := by exact_mod_cast (show ⌈1 / ε₁⌉₊ ≤ T by omega)
      have h1 : 1 / ε₁ ≤ T := (Nat.le_ceil _).trans hc
      rw [div_le_iff₀ hε₁0] at h1
      rw [hεdef, div_le_iff₀ hTpos]
      linarith
    have hεhalf : ε ≤ 1 / 2 := hεε₁.trans (min_le_left _ _)
    have hε2s : ε ≤ 2 * s := hεε₁.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hε2s' : ε ≤ 2 * (1 - s) := hεε₁.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hcell : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), s + ε * τ ∈ Icc (0 : ℝ) 1 := by
      intro τ hτ
      constructor
      · nlinarith [hτ.1, hε.le]
      · nlinarith [hτ.2, hε.le]
    set Kg : ℝ → 𝕄 := fun τ ↦ corrGen H Ψ K ε (s + ε * τ) with hKg
    have hKc : ContinuousOn Kg (Icc (-1 / 2 : ℝ) (1 / 2)) :=
      (continuousOn_corrGen_finite hsm.continuousOn K
        (fun n hn ↦ (hΨsm n hn).continuousOn) ε).comp
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
        fun τ hτ ↦ hcell τ hτ
    set P : ℝ → 𝕄 := cellProp Kg with hP
    have hPc : ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2)) := continuousOn_cellProp hKc
    have hP0 : P (-1 / 2) = 1 := cellProp_start Kg
    have hP' : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt P (-I • (Kg τ * P τ)) τ :=
      fun τ hτ ↦ hasDerivAt_cellProp hKc hτ
    have h1 : ‖interPict (H s) P (1 / 2) - 1‖ ≤ C * ε ^ (K + 1) := by
      have := hmis s hs' T hTT₀ hcell P hPc hP0 hP'
      rw [← hεdef] at this
      rwa [cellProp_sub_evol, norm_evol_mul_mul_evol (hH s hs') (hH s hs')] at this
    have h2 := one_cell_interaction_on_expansion_finite (Φ := Ψ) hH hΨ hsm hΨsm (K := K) hB0
      (fun m _ hmK τ hτ ↦ hM m hmK (s, τ) (Set.mk_mem_prod hs' hτ)) le_rfl hCH
      (fun n hn ↦ hCΦ n hn) hε.le (by linarith) hs' hcell hPc hP0 hP'
    have htail : (Real.exp B - 1) * ε ^ (K + 1) / (1 - ε) ≤
        2 * (Real.exp B - 1) * ε ^ (K + 1) := by
      rw [div_le_iff₀ (by linarith)]
      have hεK : 0 ≤ ε ^ (K + 1) := pow_nonneg hε.le _
      nlinarith [mul_nonneg hexp hεK]
    have hsum : ∑ q ∈ Finset.Icc 1 K, ε ^ q • cellCoeffOn (Icc 0 1) H Ψ q s =
        (∑ q ∈ Finset.range (K + 1), (ε ^ q) • cellCoeffOn (Icc 0 1) H Ψ q s) - 1 := by
      rw [Finset.sum_range_succ', sum_Icc_one (fun q ↦ ε ^ q • cellCoeffOn (Icc 0 1) H Ψ q s) K]
      simp only [cellCoeffOn, dysonOn, dysonG_zero, pow_zero, one_smul, add_sub_cancel_right]
    rw [hsum]
    calc ‖(∑ q ∈ Finset.range (K + 1), (ε ^ q) • cellCoeffOn (Icc 0 1) H Ψ q s) - 1‖
        ≤ ‖(∑ q ∈ Finset.range (K + 1), (ε ^ q) • cellCoeffOn (Icc 0 1) H Ψ q s) -
            interPict (H s) P (1 / 2)‖ + ‖interPict (H s) P (1 / 2) - 1‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ((CH + ∑ n ∈ Finset.Icc 1 K, CΦ n) * ε ^ (K + 1) +
            (Real.exp B - 1) * ε ^ (K + 1) / (1 - ε)) + C * ε ^ (K + 1) := by
          rw [norm_sub_rev]
          exact add_le_add h2 h1
      _ ≤ ((CH + ∑ n ∈ Finset.Icc 1 K, CΦ n) * ε ^ (K + 1) +
            2 * (Real.exp B - 1) * ε ^ (K + 1)) + C * ε ^ (K + 1) := by gcongr
      _ = A * ε ^ (K + 1) := by rw [hA]; ring
  -- hence on `[0, 1]` by continuity of `s ↦ c_q(s)`, and `Ψₙ = Φₙ` by the formal uniqueness
  have hvan' : ∀ q, 1 ≤ q → q ≤ K → ∀ s ∈ Icc (0 : ℝ) 1, cellCoeffOn (Icc 0 1) H Ψ q s = 0 := by
    intro q hq1 hqK
    have hc : ContinuousOn (cellCoeffOn (Icc 0 1) H Ψ q) (Icc 0 1) := by
      refine (contDiffOn_cellCoeffOn' q (r := 0) (by simp) fun l k hlk ↦ ?_).continuousOn
      by_cases hl : l = 0
      · rw [if_pos hl]
        exact contDiffOn_zero.mpr
          (hsm.continuousOn_iteratedDerivWithin (by exact_mod_cast (show k ≤ K + 1 by omega)) hD)
      · rw [if_neg hl]
        have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr hl
        exact contDiffOn_zero.mpr
          ((hΨsm l (Finset.mem_Icc.mpr ⟨hl1, by omega⟩)).continuousOn_iteratedDerivWithin
            (by exact_mod_cast (show k ≤ K - l + 1 by omega)) hD)
    have hEq : EqOn (cellCoeffOn (Icc 0 1) H Ψ q) (fun _ ↦ (0 : 𝕄)) (Ioo 0 1) :=
      fun s hs ↦ hvan s hs q hq1 hqK
    exact hEq.of_subset_closure hc continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)])
  exact PhiOn_unique_all H hH hw hwidth Ψ K hvan'

end RoundedClocksExt
