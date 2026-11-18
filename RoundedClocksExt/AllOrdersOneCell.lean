/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersRemainder
public import RoundedClocksExt.AllOrdersHermitian
public import UnitaryProducts.Evolution.RoundedTransfer

/-!
# All orders: the one-cell estimate in the interaction picture

Lemma `cell` of `analysis/higher-order/allorders.tex`, interaction-picture form
(`one_cell_interaction`): let `u` be a Hermitian generator on the cell `[-1/2, 1/2]` which is within
`η` of the truncated expansion `Σ_{m=1}^{K} ε^m uₘ(τ)` (Definition 1 at the sample `s`), and let `U`
be its propagator from `τ = -1/2`. If the cell coefficients `c_1, …, c_K` vanish at `s` and
`‖uₘ‖ ≤ Mₘ` on the cell with `Σ_{m ≤ K} Mₘ ≤ B`, then

  `‖U(1/2) - 1‖ ≤ η + (e^B - 1) ε^{K+1} / (1 - ε)`   (`0 ≤ ε < 1`).

The proof compares `U` with the Dyson series `V` of the generator truncated at order `K`
(`hasDerivAt_dysonSeries`) by the library's Duhamel bound for a contraction
(`norm_sub_le_of_norm_sub_le_off_countable`, with the two endpoints as the exceptional set), and
bounds `‖V(1/2) - 1‖` by the tail (`norm_dysonSeries_sub_one_le`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem isHermitian_real_smul' (c : ℝ) {A : 𝕄} (hA : A.IsHermitian) : (c • A).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, hA.eq, star_trivial]

/-- The generator family of Definition 1 at the sample `s`, truncated at order `K`. -/
def truncU (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (s : ℝ) (K : ℕ) (m : ℕ) (τ : ℝ) : 𝕄 :=
  if m ≤ K then uCoeff H Φ m s τ else 0

theorem truncU_eq_zero (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (s : ℝ) (K : ℕ) :
    ∀ m, K < m → truncU H Φ s K m = 0 := fun m hm ↦ by
  funext τ; simp [truncU, not_le.mpr hm]

theorem continuous_truncU (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (s : ℝ) (K : ℕ) :
    ∀ m, Continuous (truncU H Φ s K m) := fun m ↦ by
  unfold truncU
  split_ifs
  · exact continuous_uCoeff H Φ m s
  · exact continuous_const

/-- The truncated generator `Σ_{m=1}^{K} ε^m uₘ` of `truncU` is the expansion of Definition 1. -/
theorem truncGen_truncU (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (s : ℝ) (K : ℕ) (ε τ : ℝ) :
    truncGen (truncU H Φ s K) K ε τ =
      ∑ m ∈ Finset.range K, (ε ^ (m + 1)) • uCoeff H Φ (m + 1) s τ := by
  unfold truncGen
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [truncU, if_pos (by have := Finset.mem_range.mp hm; omega)]

/-- The Dyson coefficients of the truncated family agree with the cell coefficients through order
`K`. -/
theorem dysonG_truncU_eq (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (s : ℝ) (K : ℕ) {q : ℕ} (hq : q ≤ K)
    (τ : ℝ) : dysonG (truncU H Φ s K) q τ = dyson H Φ s q τ :=
  dysonG_congr_gen q (fun m _ hm ↦ by funext τ; rw [truncU, if_pos (hm.trans hq)]) τ

/-- **Lemma `cell`, interaction picture.** -/
theorem one_cell_interaction {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} {s : ℝ}
    (hH : ∀ t, (H t).IsHermitian) (hΦ : ∀ l t, (Φ l t).IsHermitian) {K : ℕ}
    (hc : ∀ q, 1 ≤ q → q ≤ K → cellCoeff H Φ q s = 0)
    {M : ℕ → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hM : ∀ m, 1 ≤ m → m ≤ K → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖uCoeff H Φ m s τ‖ ≤ M m)
    (hMB : ∑ m ∈ Finset.range K, M (m + 1) ≤ B) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {u : ℝ → 𝕄} (hu : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), (u τ).IsHermitian) {η : ℝ}
    (hη : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      ‖u τ - ∑ m ∈ Finset.range K, (ε ^ (m + 1)) • uCoeff H Φ (m + 1) s τ‖ ≤ η)
    {U : ℝ → 𝕄} (hUc : ContinuousOn U (Icc (-1 / 2 : ℝ) (1 / 2))) (hU0 : U (-1 / 2) = 1)
    (hU : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt U (-I • (u τ * U τ)) τ) :
    ‖U (1 / 2) - 1‖ ≤ η + (Real.exp B - 1) * ε ^ (K + 1) / (1 - ε) := by
  set g := truncU H Φ s K with hgdef
  have hg : ∀ m, Continuous (g m) := continuous_truncU H Φ s K
  have hK : ∀ m, K < m → g m = 0 := truncU_eq_zero H Φ s K
  -- the majorant data for the truncated family
  set M' : ℕ → ℝ := fun m ↦ if m ≤ K then M m else 0 with hM'def
  have hM0 : ∀ m, 1 ≤ m → m ≤ K → 0 ≤ M m := fun m hm1 hm2 ↦
    (norm_nonneg _).trans (hM m hm1 hm2 0 (by norm_num))
  have hM' : ∀ m, 1 ≤ m → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖g m τ‖ ≤ M' m := by
    intro m hm τ hτ
    simp only [hgdef, hM'def, truncU]
    split_ifs with h
    · exact hM m hm h τ hτ
    · simp
  have hMB' : ∀ q, ∑ m ∈ Finset.range q, M' (m + 1) ≤ B := by
    intro q
    refine le_trans ?_ hMB
    simp only [hM'def]
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun m hm _ ↦ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
      omega
    · exact hM0 (m + 1) (by omega) (by have := Finset.mem_range.mp hm; omega)
  -- the Dyson series of the truncated family
  set V := dysonSeries g ε with hVdef
  have hV0 : V (-1 / 2) = 1 := dysonSeries_start g ε
  have hVc : ContinuousOn V (Icc (-1 / 2 : ℝ) (1 / 2)) :=
    continuousOn_dysonSeries hg hB0 hM' hMB' hε0 hε1
  have hV' : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt V (-I • (truncGen g K ε τ * V τ)) τ := fun τ hτ ↦
    hasDerivAt_dysonSeries hg hB0 hM' hMB' hε0 hε1 hK hτ
  have hcK : ∀ q, 1 ≤ q → q ≤ K → dysonG g q (1 / 2) = 0 := fun q hq1 hq2 ↦ by
    rw [hgdef, dysonG_truncU_eq H Φ s K hq2]
    exact hc q hq1 hq2
  have htail := norm_dysonSeries_sub_one_le hB0 hM' hMB' hε0 hε1 hcK
  -- Duhamel comparison with the exceptional set `{-1/2, 1/2}`
  have hS : ({-1 / 2, 1 / 2} : Set ℝ).Countable :=
    (Set.countable_singleton _).insert _
  have hIoo : ∀ t ∈ Icc (-1 / 2 : ℝ) (1 / 2), t ∉ ({-1 / 2, 1 / 2} : Set ℝ) →
      t ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by
    intro t ht hS
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hS
    exact ⟨lt_of_le_of_ne ht.1 (Ne.symm hS.1), lt_of_le_of_ne ht.2 hS.2⟩
  have hherm : ∀ τ, (truncGen g K ε τ).IsHermitian := fun τ ↦ by
    rw [hgdef, truncGen_truncU]
    exact Finset.sum_induction _ (fun A : 𝕄 ↦ A.IsHermitian) (fun A B hA hB ↦ hA.add hB)
      Matrix.isHermitian_zero fun m _ ↦ isHermitian_real_smul' _ (uCoeff_isHermitian hH hΦ _ s τ)
  have hcmp := norm_sub_le_of_norm_sub_le_off_countable (K := u) (K' := truncGen g K ε)
    (U := U) (U' := V) (a := -1 / 2) (b := 1 / 2) (η := η) _ hS (by norm_num)
    (fun t ht _ ↦ hu t ht) (fun t _ _ ↦ hherm t) hUc hVc
    (fun t ht hS ↦ (hU t (hIoo t ht hS)).hasDerivWithinAt)
    (fun t ht hS ↦ (hV' t (hIoo t ht hS)).hasDerivWithinAt)
    (by rw [hU0]; exact norm_one_le')
    (fun t ht _ ↦ by rw [hgdef, truncGen_truncU]; exact hη t ht)
  rw [hU0, hV0, sub_self, norm_zero, zero_add] at hcmp
  calc ‖U (1 / 2) - 1‖ ≤ ‖U (1 / 2) - V (1 / 2)‖ + ‖V (1 / 2) - 1‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ η * (1 / 2 - -1 / 2) + (Real.exp B - 1) * ε ^ (K + 1) / (1 - ε) := add_le_add hcmp htail
    _ = η + (Real.exp B - 1) * ε ^ (K + 1) / (1 - ε) := by ring

/-! ## The interaction-picture generator of the corrected Hamiltonian -/

theorem conjH_sub (H X Y : 𝕄) (τ : ℝ) : conjH H (X - Y) τ = conjH H X τ - conjH H Y τ := by
  simp [conjH, mul_sub, sub_mul]

theorem conjH_sum (H : 𝕄) {ι : Type*} (s : Finset ι) (f : ι → 𝕄) (τ : ℝ) :
    conjH H (∑ i ∈ s, f i) τ = ∑ i ∈ s, conjH H (f i) τ := by
  simp [conjH, Finset.mul_sum, Finset.sum_mul]

theorem norm_conjH {H : 𝕄} (hH : H.IsHermitian) (X : 𝕄) (τ : ℝ) : ‖conjH H X τ‖ = ‖X‖ :=
  norm_evol_mul_mul_evol hH hH X (-τ) τ

/-- `u(τ) = e^{iτH(s)} (K̃_K(s + ετ) - H(s)) e^{-iτH(s)}`, the interaction-picture generator of the
corrected Hamiltonian on the cell around the sample `s`. -/
def interGen (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (K : ℕ) (ε s τ : ℝ) : 𝕄 :=
  conjH (H s) (corrGen H Φ K ε (s + ε * τ) - H s) τ

theorem corrGen_isHermitian {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} (hH : ∀ t, (H t).IsHermitian)
    (hΦ : ∀ l t, (Φ l t).IsHermitian) (K : ℕ) (ε t : ℝ) : (corrGen H Φ K ε t).IsHermitian := by
  unfold corrGen
  refine (hH t).add ?_
  exact Finset.sum_induction _ (fun A : 𝕄 ↦ A.IsHermitian) (fun A B hA hB ↦ hA.add hB)
    Matrix.isHermitian_zero fun n _ ↦ isHermitian_real_smul' _ (hΦ n t)

theorem interGen_isHermitian {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} (hH : ∀ t, (H t).IsHermitian)
    (hΦ : ∀ l t, (Φ l t).IsHermitian) (K : ℕ) (ε s τ : ℝ) : (interGen H Φ K ε s τ).IsHermitian :=
  conjH_isHermitian (hH s) ((corrGen_isHermitian hH hΦ K ε _).sub (hH s)) τ

/-- The distance from `u` to the truncated expansion is the distance from `K̃_K(s + ετ)` to
`H(s) + Σ_{m=1}^{K} ε^m vₘ(τ)`. -/
theorem norm_interGen_sub_eq (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (K : ℕ) (ε s τ : ℝ)
    (hH : (H s).IsHermitian) :
    ‖interGen H Φ K ε s τ - ∑ m ∈ Finset.range K, (ε ^ (m + 1)) • uCoeff H Φ (m + 1) s τ‖ =
      ‖corrGen H Φ K ε (s + ε * τ) -
        (H s + ∑ m ∈ Finset.Icc 1 K, (ε ^ m) • vCoeff H Φ m s τ)‖ := by
  have h : ∑ m ∈ Finset.range K, (ε ^ (m + 1)) • uCoeff H Φ (m + 1) s τ =
      conjH (H s) (∑ m ∈ Finset.Icc 1 K, (ε ^ m) • vCoeff H Φ m s τ) τ := by
    rw [conjH_sum, sum_Icc_one]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [conjH_real_smul, uCoeff]
  rw [h, interGen, ← conjH_sub, norm_conjH hH, sub_sub]

/-- **Lemma `cell`, interaction picture, with the Taylor remainder.** For `C^∞` Hermitian `H`, `Φ`
with `‖H^{(K+1)}‖ ≤ C_H`, `‖Φₙ^{(K+1-n)}‖ ≤ C_n` on `[0,1]`, cell coefficients `c_1, …, c_K`
vanishing at `s`, `‖uₘ‖ ≤ Mₘ` on the cell with `Σ_{m ≤ K} Mₘ ≤ B`, and a cell inside `[0,1]`: the
propagator `U` of the interaction-picture generator `u` from `τ = -1/2` satisfies
`‖U(1/2) - 1‖ ≤ (C_H + Σ C_n) ε^{K+1} + (e^B - 1) ε^{K+1}/(1 - ε)`. -/
theorem one_cell_interaction' {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} {s : ℝ}
    (hH : ∀ t, (H t).IsHermitian) (hΦ : ∀ l t, (Φ l t).IsHermitian) (hsm : ContDiff ℝ ∞ H)
    (hΦsm : ∀ n, ContDiff ℝ ∞ (Φ n)) {K : ℕ}
    (hc : ∀ q, 1 ≤ q → q ≤ K → cellCoeff H Φ q s = 0)
    {M : ℕ → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hM : ∀ m, 1 ≤ m → m ≤ K → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖uCoeff H Φ m s τ‖ ≤ M m)
    (hMB : ∑ m ∈ Finset.range K, M (m + 1) ≤ B) {CH : ℝ} {CΦ : ℕ → ℝ}
    (hCH : ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv (K + 1) H y‖ ≤ CH)
    (hCΦ : ∀ n ∈ Finset.Icc 1 K, ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv (K - n + 1) (Φ n) y‖ ≤ CΦ n)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (hcell : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), s + ε * τ ∈ Icc (0 : ℝ) 1)
    {U : ℝ → 𝕄} (hUc : ContinuousOn U (Icc (-1 / 2 : ℝ) (1 / 2))) (hU0 : U (-1 / 2) = 1)
    (hU : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt U (-I • (interGen H Φ K ε s τ * U τ)) τ) :
    ‖U (1 / 2) - 1‖ ≤ (CH + ∑ n ∈ Finset.Icc 1 K, CΦ n) * ε ^ (K + 1) +
      (Real.exp B - 1) * ε ^ (K + 1) / (1 - ε) := by
  refine one_cell_interaction hH hΦ hc hB0 hM hMB hε0 hε1
    (fun τ _ ↦ interGen_isHermitian hH hΦ K ε s τ) (η := (CH + ∑ n ∈ Finset.Icc 1 K, CΦ n) * ε ^ (K + 1))
    (fun τ hτ ↦ ?_) hUc hU0 hU
  rw [norm_interGen_sub_eq H Φ K ε s τ (hH s)]
  exact norm_corrGen_remainder_le hsm hΦsm K hCH hCΦ hε0
    (abs_le.mpr ⟨by linarith [hτ.1], hτ.2⟩) hs (hcell τ hτ)

end RoundedClocksExt
