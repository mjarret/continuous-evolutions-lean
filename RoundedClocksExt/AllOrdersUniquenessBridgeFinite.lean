/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersUniquenessBridge
public import RoundedClocksExt.AllOrdersFiniteAnalytic

/-!
# The analytic uniqueness clause of Theorem `all`, finite regularity

`eq_PhiOn_of_cell_mismatch_le` (AllOrdersUniquenessBridge.lean) assumes `H` and the competing
corrections `Ψₙ` to be `C^∞` on `[0, 1]`. This file gives the same statement in the finite class of
Theorem `all`: `H ∈ C^{K+1}([0, 1])` and `Ψₙ ∈ C^{K+1-n}([0, 1])` for `1 ≤ n ≤ K`
(`eq_PhiOn_of_cell_mismatch_le_finite`), by the same proof with the finite-regularity one-cell
expansion (`one_cell_interaction_on_expansion_finite`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The one-cell expansion on `[0, 1]` for an arbitrary correction family, finite regularity. -/
theorem one_cell_interaction_on_expansion_finite {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} {s : ℝ}
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, (H t).IsHermitian) (hΦ : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, (Φ l t).IsHermitian)
    {K : ℕ} (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1))
    (hΦsm : ∀ n ∈ Finset.Icc 1 K, ContDiffOn ℝ ((K - n + 1 : ℕ) : WithTop ℕ∞) (Φ n) (Icc 0 1))
    {M : ℕ → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hM : ∀ m, 1 ≤ m → m ≤ K → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      ‖uCoeffOn (Icc 0 1) H Φ m s τ‖ ≤ M m)
    (hMB : ∑ m ∈ Finset.range K, M (m + 1) ≤ B) {CH : ℝ} {CΦ : ℕ → ℝ}
    (hCH : ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin (K + 1) H (Icc 0 1) y‖ ≤ CH)
    (hCΦ : ∀ n ∈ Finset.Icc 1 K, ∀ y ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (K - n + 1) (Φ n) (Icc 0 1) y‖ ≤ CΦ n)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (hcell : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), s + ε * τ ∈ Icc (0 : ℝ) 1)
    {P : ℝ → 𝕄} (hPc : ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2))) (hP0 : P (-1 / 2) = 1)
    (hP : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt P (-I • (corrGen H Φ K ε (s + ε * τ) * P τ)) τ) :
    ‖interPict (H s) P (1 / 2) -
        ∑ q ∈ Finset.range (K + 1), (ε ^ q) • cellCoeffOn (Icc 0 1) H Φ q s‖ ≤
      (CH + ∑ n ∈ Finset.Icc 1 K, CΦ n) * ε ^ (K + 1) +
        (Real.exp B - 1) * ε ^ (K + 1) / (1 - ε) := by
  have h := one_cell_interaction_gen_expansion (g := fun m τ ↦ uCoeffOn (Icc 0 1) H Φ m s τ)
    (fun m ↦ continuous_uCoeffOn _ H Φ m s) (fun m τ ↦ uCoeffOn_isHermitian hH hΦ m hs τ)
    (K := K) hB0 hM hMB hε0 hε1 (u := fun τ ↦ interGen H Φ K ε s τ)
    (fun τ hτ ↦ conjH_isHermitian (hH s hs)
      ((corrGen_isHermitian_on hH hΦ K ε (hcell τ hτ)).sub (hH s hs)) τ)
    (η := (CH + ∑ n ∈ Finset.Icc 1 K, CΦ n) * ε ^ (K + 1)) (fun τ hτ ↦ ?_)
    (U := interPict (H s) P) (continuousOn_interPict _ hPc) (interPict_start _ hP0)
    (fun τ hτ ↦ hasDerivAt_interPict (G := H s) (K := fun τ ↦ corrGen H Φ K ε (s + ε * τ))
      (hP τ hτ))
  · exact h
  · change ‖interGen H Φ K ε s τ -
      ∑ m ∈ Finset.range K, (ε ^ (m + 1)) • uCoeffOn (Icc 0 1) H Φ (m + 1) s τ‖ ≤ _
    rw [norm_interGen_sub_eq_on (Icc 0 1) H Φ K ε s τ (hH s hs)]
    exact norm_corrGen_remainder_within_le_finite K hsm hΦsm hCH hCΦ hε0
      (abs_le.mpr ⟨by linarith [hτ.1], hτ.2⟩) hs (hcell τ hτ)

/-- **Theorem `all`, the uniqueness clause in the note's analytic form, finite regularity:**
`H ∈ C^{K+1}([0, 1])`, `Ψₙ ∈ C^{K+1-n}([0, 1])` Hermitian for `1 ≤ n ≤ K`; if the cell condition
holds up to `O(ε^{K+1})` uniformly in `s` (as in `eq_PhiOn_of_cell_mismatch_le`), then `Ψₙ = Φₙ` on
`[0, 1]` for `1 ≤ n ≤ K`. -/
theorem eq_PhiOn_of_cell_mismatch_le_finite (H : ℝ → 𝕄)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (K : ℕ) (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1)) (Ψ : ℕ → ℝ → 𝕄)
    (hΨ : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, (Ψ l t).IsHermitian)
    (hΨsm : ∀ n ∈ Finset.Icc 1 K, ContDiffOn ℝ ((K - n + 1 : ℕ) : WithTop ℕ∞) (Ψ n) (Icc 0 1))
    {C ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hmis : ∀ s ∈ Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      (∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), s + ε * τ ∈ Icc (0 : ℝ) 1) →
      ∀ P : ℝ → 𝕄, ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2)) → P (-1 / 2) = 1 →
        (∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
          HasDerivAt P (-I • (corrGen H Ψ K ε (s + ε * τ) * P τ)) τ) →
        ‖P (1 / 2) - evol (H s) 1‖ ≤ C * ε ^ (K + 1)) :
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
    set ε₁ : ℝ := min (min ε₀ (1 / 2)) (min (2 * s) (2 * (1 - s))) with hε₁
    have hε₁0 : 0 < ε₁ := lt_min (lt_min hε₀ (by norm_num))
      (lt_min (by linarith [hs.1]) (by linarith [hs.2]))
    refine coeff_eq_zero_of_norm_sum_le (fun q ↦ cellCoeffOn (Icc 0 1) H Ψ q s) K hε₁0
      (A := A) fun ε hε hεε₁ ↦ ?_
    have hεε₀ : ε ≤ ε₀ := hεε₁.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hεhalf : ε ≤ 1 / 2 := hεε₁.trans ((min_le_left _ _).trans (min_le_right _ _))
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
      have := hmis s hs' ε hε hεε₀ hcell P hPc hP0 hP'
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
        exact contDiffOn_zero.mpr ((hΨsm l (Finset.mem_Icc.mpr ⟨hl1, by omega⟩)).continuousOn_iteratedDerivWithin
          (by exact_mod_cast (show k ≤ K - l + 1 by omega)) hD)
    have hEq : EqOn (cellCoeffOn (Icc 0 1) H Ψ q) (fun _ ↦ (0 : 𝕄)) (Ioo 0 1) :=
      fun s hs ↦ hvan s hs q hq1 hqK
    exact hEq.of_subset_closure hc continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)])
  exact PhiOn_unique_all H hH hw hwidth Ψ K hvan'

end RoundedClocksExt
