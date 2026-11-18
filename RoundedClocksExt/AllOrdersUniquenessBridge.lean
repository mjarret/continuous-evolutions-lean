/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersIntervalAnalytic
public import RoundedClocksExt.AllOrdersComplexCell

/-!
# Theorem `all`: uniqueness from the analytic cell condition

Theorem `all` of `analysis/higher-order/allorders.tex` ends with: "if `H + Σ_{n≤K} εⁿ Ψₙ`, with `Ψₙ`
smooth and independent of `ε`, satisfies (eq:cell) up to `O(ε^{K+1})` uniformly in `s`, then
`Ψₙ = Φₙ` for `n ≤ K`". The formal uniqueness clause of `thm_all` takes the exact vanishing of the
cell coefficients `c₁, …, c_K` as input; this file supplies the bridge from the analytic hypothesis
to that input, and hence the note's statement (`eq_PhiOn_of_cell_mismatch_le`).

Route. The one-cell expansion without any vanishing hypothesis: for a correction family `Ψ`, the
interaction-picture cell propagator `U` at the sample `s` satisfies
`‖U(1/2) - Σ_{q≤K} ε^q c_q(s)‖ ≤ C' ε^{K+1}` (`one_cell_interaction_on_expansion`; the tail bound
`norm_dysonSeries_sub_partial_le` is the Dyson tail bound of `AllOrdersDysonSeries` with the partial
sum kept, and `one_cell_interaction_gen_expansion` is Lemma `cell`'s generic comparison argument with
the same change). If moreover `‖P(1/2) - e^{-iH(s)}‖ ≤ C ε^{K+1}` for the propagator `P` of the cell,
i.e. `‖U(1/2) - 1‖ ≤ C ε^{K+1}`, then `‖Σ_{q=1}^{K} ε^q c_q(s)‖ ≤ (C + C') ε^{K+1}` for all small
`ε > 0`, and a polynomial with this property has zero coefficients
(`coeff_eq_zero_of_norm_sum_le`). This gives `c_q(s) = 0` for `s` in the open interval (where the
cells `s + ε[-1/2, 1/2]` lie in `[0, 1]` for small `ε`), hence on `[0, 1]` by continuity of
`s ↦ c_q(s)`, and `PhiOn_unique_all` concludes `Ψₙ = Φₙ` on `[0, 1]`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## The Dyson series minus its partial sum -/

/-- **The tail bound with the partial sum kept:** `‖V(ε, 1/2) - Σ_{q≤K} ε^q c_q‖ ≤ (e^B - 1) ε^{K+1} / (1 - ε)`. -/
theorem norm_dysonSeries_sub_partial_le {g : ℕ → ℝ → 𝕄} {M : ℕ → ℝ}
    {B : ℝ} (hB0 : 0 ≤ B) (hM : ∀ m, 1 ≤ m → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖g m τ‖ ≤ M m)
    (hMB : ∀ q, ∑ m ∈ Finset.range q, M (m + 1) ≤ B) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (K : ℕ) :
    ‖dysonSeries g ε (1 / 2) - ∑ q ∈ Finset.range (K + 1), (ε ^ q) • dysonG g q (1 / 2)‖ ≤
      (Real.exp B - 1) * ε ^ (K + 1) / (1 - ε) := by
  have hhalf : (1 / 2 : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by norm_num
  have hV := summable_dysonSeries hB0 hM hMB hε0 hε1 hhalf
  have hsplit := Summable.sum_add_tsum_nat_add (K + 1) hV
  unfold dysonSeries
  rw [← hsplit, add_sub_cancel_left]
  have htail : Summable (fun q ↦ ε ^ (q + (K + 1)) * (Real.exp B - 1)) := by
    simp_rw [pow_add]
    exact ((summable_geometric_of_lt_one hε0 hε1).mul_right _).mul_right _
  have hbound : ∀ q, ‖(ε ^ (q + (K + 1))) • dysonG g (q + (K + 1)) (1 / 2)‖ ≤
      ε ^ (q + (K + 1)) * (Real.exp B - 1) := by
    intro q
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hε0 _)]
    exact mul_le_mul_of_nonneg_left
      (norm_dysonG_le_of_pos hB0 hM hMB (q := q + (K + 1)) (by omega) _ hhalf)
      (pow_nonneg hε0 _)
  refine (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
    htail)).trans ?_
  refine ((Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound htail).tsum_le_tsum hbound
    htail).trans ?_
  simp_rw [pow_add]
  rw [tsum_mul_right, tsum_mul_right, tsum_geometric_of_lt_one hε0 hε1]
  rw [div_eq_mul_inv]
  have h1 : 0 ≤ Real.exp B - 1 := by linarith [Real.one_le_exp hB0]
  have h2 : 0 ≤ ε ^ (K + 1) := pow_nonneg hε0 _
  have h3 : 0 ≤ (1 - ε)⁻¹ := inv_nonneg.2 (by linarith)
  nlinarith [mul_nonneg (mul_nonneg h3 h2) h1]

/-! ## Lemma `cell`'s comparison argument, with the partial sum kept -/

/-- The generic one-cell comparison (`one_cell_interaction_gen`) without the vanishing hypothesis:
`‖U(1/2) - Σ_{q≤K} ε^q c_q‖ ≤ η + (e^B - 1) ε^{K+1} / (1 - ε)`. -/
theorem one_cell_interaction_gen_expansion {g : ℕ → ℝ → 𝕄} (hg : ∀ m, Continuous (g m))
    (hgherm : ∀ m τ, (g m τ).IsHermitian) {K : ℕ}
    {M : ℕ → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hM : ∀ m, 1 ≤ m → m ≤ K → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖g m τ‖ ≤ M m)
    (hMB : ∑ m ∈ Finset.range K, M (m + 1) ≤ B) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {u : ℝ → 𝕄} (hu : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), (u τ).IsHermitian) {η : ℝ}
    (hη : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      ‖u τ - ∑ m ∈ Finset.range K, (ε ^ (m + 1)) • g (m + 1) τ‖ ≤ η)
    {U : ℝ → 𝕄} (hUc : ContinuousOn U (Icc (-1 / 2 : ℝ) (1 / 2))) (hU0 : U (-1 / 2) = 1)
    (hU : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt U (-I • (u τ * U τ)) τ) :
    ‖U (1 / 2) - ∑ q ∈ Finset.range (K + 1), (ε ^ q) • dysonG g q (1 / 2)‖ ≤
      η + (Real.exp B - 1) * ε ^ (K + 1) / (1 - ε) := by
  set g' := truncG g K with hgdef
  have hg' : ∀ m, Continuous (g' m) := continuous_truncG hg K
  have hK : ∀ m, K < m → g' m = 0 := truncG_eq_zero g K
  set M' : ℕ → ℝ := fun m ↦ if m ≤ K then M m else 0 with hM'def
  have hM0 : ∀ m, 1 ≤ m → m ≤ K → 0 ≤ M m := fun m hm1 hm2 ↦
    (norm_nonneg _).trans (hM m hm1 hm2 0 (by norm_num))
  have hM' : ∀ m, 1 ≤ m → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖g' m τ‖ ≤ M' m := by
    intro m hm τ hτ
    simp only [hgdef, hM'def, truncG]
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
  set V := dysonSeries g' ε with hVdef
  have hV0 : V (-1 / 2) = 1 := dysonSeries_start g' ε
  have hVc : ContinuousOn V (Icc (-1 / 2 : ℝ) (1 / 2)) :=
    continuousOn_dysonSeries hg' hB0 hM' hMB' hε0 hε1
  have hV' : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt V (-I • (truncGen g' K ε τ * V τ)) τ := fun τ hτ ↦
    hasDerivAt_dysonSeries hg' hB0 hM' hMB' hε0 hε1 hK hτ
  have htail := norm_dysonSeries_sub_partial_le hB0 hM' hMB' hε0 hε1 K
  have hpart : ∑ q ∈ Finset.range (K + 1), (ε ^ q) • dysonG g' q (1 / 2) =
      ∑ q ∈ Finset.range (K + 1), (ε ^ q) • dysonG g q (1 / 2) :=
    Finset.sum_congr rfl fun q hq ↦ by
      rw [hgdef, dysonG_truncG_eq g K (by have := Finset.mem_range.mp hq; omega)]
  rw [hpart] at htail
  have hS : ({-1 / 2, 1 / 2} : Set ℝ).Countable :=
    (Set.countable_singleton _).insert _
  have hIoo : ∀ t ∈ Icc (-1 / 2 : ℝ) (1 / 2), t ∉ ({-1 / 2, 1 / 2} : Set ℝ) →
      t ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by
    intro t ht hS
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hS
    exact ⟨lt_of_le_of_ne ht.1 (Ne.symm hS.1), lt_of_le_of_ne ht.2 hS.2⟩
  have hherm : ∀ τ, (truncGen g' K ε τ).IsHermitian := fun τ ↦ by
    rw [hgdef, truncGen_truncG]
    exact Finset.sum_induction _ (fun A : 𝕄 ↦ A.IsHermitian) (fun A B hA hB ↦ hA.add hB)
      Matrix.isHermitian_zero fun m _ ↦ isHermitian_real_smul' _ (hgherm _ τ)
  have hcmp := norm_sub_le_of_norm_sub_le_off_countable (K := u) (K' := truncGen g' K ε)
    (U := U) (U' := V) (a := -1 / 2) (b := 1 / 2) (η := η) _ hS (by norm_num)
    (fun t ht _ ↦ hu t ht) (fun t _ _ ↦ hherm t) hUc hVc
    (fun t ht hS ↦ (hU t (hIoo t ht hS)).hasDerivWithinAt)
    (fun t ht hS ↦ (hV' t (hIoo t ht hS)).hasDerivWithinAt)
    (by rw [hU0]; exact norm_one_le')
    (fun t ht _ ↦ by rw [hgdef, truncGen_truncG]; exact hη t ht)
  rw [hU0, hV0, sub_self, norm_zero, zero_add] at hcmp
  calc ‖U (1 / 2) - ∑ q ∈ Finset.range (K + 1), (ε ^ q) • dysonG g q (1 / 2)‖
      ≤ ‖U (1 / 2) - V (1 / 2)‖ +
        ‖V (1 / 2) - ∑ q ∈ Finset.range (K + 1), (ε ^ q) • dysonG g q (1 / 2)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ η * (1 / 2 - -1 / 2) + (Real.exp B - 1) * ε ^ (K + 1) / (1 - ε) := add_le_add hcmp htail
    _ = η + (Real.exp B - 1) * ε ^ (K + 1) / (1 - ε) := by ring

/-- **The one-cell expansion on `[0, 1]`, for an arbitrary smooth Hermitian correction family `Φ`:**
the interaction-picture propagator `U = interPict (H s) P` of any propagator `P` of
`τ ↦ K̃_K(s + ετ)` satisfies `‖U(1/2) - Σ_{q≤K} ε^q c_q(s)‖ ≤ C' ε^{K+1}`, `c_q = cellCoeffOn`. -/
theorem one_cell_interaction_on_expansion {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} {s : ℝ}
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, (H t).IsHermitian) (hΦ : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, (Φ l t).IsHermitian)
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) (hΦsm : ∀ n, ContDiffOn ℝ ∞ (Φ n) (Icc 0 1)) {K : ℕ}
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
    exact norm_corrGen_remainder_within_le hsm hΦsm K hCH hCΦ hε0
      (abs_le.mpr ⟨by linarith [hτ.1], hτ.2⟩) hs (hcell τ hτ)

/-! ## A polynomial that is `O(ε^{K+1})` has zero coefficients -/

/-- If `‖Σ_{q=1}^{K} ε^q c_q‖ ≤ A ε^{K+1}` for all `0 < ε ≤ ε₀`, then `c_1 = ⋯ = c_K = 0`. -/
theorem coeff_eq_zero_of_norm_sum_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℕ → E) (K : ℕ) {A ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ‖∑ q ∈ Finset.Icc 1 K, ε ^ q • c q‖ ≤ A * ε ^ (K + 1)) :
    ∀ q, 1 ≤ q → q ≤ K → c q = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn1 hnK
  have hlow : ∀ q, 1 ≤ q → q < n → c q = 0 := fun q hq1 hqn ↦ ih q hqn hq1 (by omega)
  set S : ℝ := ∑ q ∈ Finset.Icc 1 K, ‖c q‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun q _ ↦ norm_nonneg _
  have hA0 : 0 ≤ A := by
    have := h ε₀ hε₀ le_rfl
    have hpos : 0 < ε₀ ^ (K + 1) := pow_pos hε₀ _
    nlinarith [norm_nonneg (∑ q ∈ Finset.Icc 1 K, ε₀ ^ q • c q)]
  have hnmem : n ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hn1, hnK⟩
  -- the key bound: `‖c n‖ ≤ ε (A + S)` for every `0 < ε ≤ min ε₀ 1`
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ε ≤ 1 → ‖c n‖ ≤ ε * (A + S) := by
    intro ε hε hε₀' hε1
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
            h1.trans (add_le_add (h ε hε hε₀') h2)
        _ ≤ A * ε ^ (n + 1) + ε ^ (n + 1) * S := by gcongr
        _ = ε ^ n * (ε * (A + S)) := by ring
    exact le_of_mul_le_mul_left h4 (pow_pos hε _)
  -- let `ε → 0`
  by_contra hne
  have hpos : 0 < ‖c n‖ := norm_pos_iff.mpr hne
  set ε : ℝ := min (min ε₀ 1) (‖c n‖ / (2 * (A + S + 1))) with hε
  have hε0 : 0 < ε := lt_min (lt_min hε₀ one_pos) (by positivity)
  have hb := key ε hε0 ((min_le_left _ _).trans (min_le_left _ _))
    ((min_le_left _ _).trans (min_le_right _ _))
  have hεle : ε ≤ ‖c n‖ / (2 * (A + S + 1)) := min_le_right _ _
  have : ε * (A + S) ≤ ‖c n‖ / (2 * (A + S + 1)) * (A + S) :=
    mul_le_mul_of_nonneg_right hεle (by positivity)
  have hlt : ‖c n‖ / (2 * (A + S + 1)) * (A + S) < ‖c n‖ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-! ## The bridge: from the analytic cell condition to the vanishing of the cell coefficients -/

/-- **Theorem `all`, the uniqueness clause in the note's analytic form.** For `H` Hermitian, `C^∞`
and of width `w < 2π` on `[0, 1]`: if `Ψ₁, …, Ψ_K` are Hermitian and `C^∞` on `[0, 1]` and the cell
condition holds up to `O(ε^{K+1})` uniformly in `s` — for some `C` and `ε₀ > 0`, for every sample
`s ∈ [0, 1]` and every `0 < ε ≤ ε₀` whose cell `s + ε[-1/2, 1/2]` lies in `[0, 1]`, every propagator
`P` of `τ ↦ (H + Σ_{n≤K} εⁿ Ψₙ)(s + ετ)` on the cell has `‖P(1/2) - e^{-iH(s)}‖ ≤ C ε^{K+1}` — then
`Ψₙ = Φₙ` on `[0, 1]` for `1 ≤ n ≤ K`, `Φ = PhiOn (Icc 0 1) H` the corrections of Definition 1. -/
theorem eq_PhiOn_of_cell_mismatch_le (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) (Ψ : ℕ → ℝ → 𝕄)
    (hΨ : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, (Ψ l t).IsHermitian)
    (hΨsm : ∀ n, ContDiffOn ℝ ∞ (Ψ n) (Icc 0 1)) (K : ℕ) {C ε₀ : ℝ} (hε₀ : 0 < ε₀)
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
    (contDiffOn_iteratedDerivWithin hD hsm (K + 1)).continuousOn
  have hΦb : ∀ n, ∃ C : ℝ, ∀ y ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (K - n + 1) (Ψ n) (Icc 0 1) y‖ ≤ C :=
    fun n ↦ isCompact_Icc.exists_bound_of_continuousOn
      (contDiffOn_iteratedDerivWithin hD (hΨsm n) _).continuousOn
  choose CΦ hCΦ using hΦb
  have hMb : ∀ m, ∃ Mm : ℝ, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2),
      ‖uCoeffOn (Icc 0 1) H Ψ m p.1 p.2‖ ≤ Mm := fun m ↦
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      ((continuousOn_uCoeffOn_prod hD hsm hΨsm m).mono
        (Set.prod_mono le_rfl (Set.subset_univ _)))
  choose M hM using hMb
  have hM0 : ∀ m, 0 ≤ M m := fun m ↦
    (norm_nonneg _).trans (hM m (0, 0) (Set.mk_mem_prod (by norm_num) (by norm_num)))
  set B := ∑ m ∈ Finset.range K, M (m + 1) with hBdef
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun m _ ↦ hM0 (m + 1)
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
    -- the propagator of the cell
    set Kg : ℝ → 𝕄 := fun τ ↦ corrGen H Ψ K ε (s + ε * τ) with hKg
    have hKc : ContinuousOn Kg (Icc (-1 / 2 : ℝ) (1 / 2)) :=
      (continuousOn_corrGen hsm hΨsm K ε).comp
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
        fun τ hτ ↦ hcell τ hτ
    set P : ℝ → 𝕄 := cellProp Kg with hP
    have hPc : ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2)) := continuousOn_cellProp hKc
    have hP0 : P (-1 / 2) = 1 := cellProp_start Kg
    have hP' : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt P (-I • (Kg τ * P τ)) τ :=
      fun τ hτ ↦ hasDerivAt_cellProp hKc hτ
    -- the two estimates in the interaction picture
    have h1 : ‖interPict (H s) P (1 / 2) - 1‖ ≤ C * ε ^ (K + 1) := by
      have := hmis s hs' ε hε hεε₀ hcell P hPc hP0 hP'
      rwa [cellProp_sub_evol, norm_evol_mul_mul_evol (hH s hs') (hH s hs')] at this
    have h2 := one_cell_interaction_on_expansion (Φ := Ψ) hH hΨ hsm hΨsm (K := K) hB0
      (fun m _ _ τ hτ ↦ hM m (s, τ) (Set.mk_mem_prod hs' hτ)) le_rfl hCH (fun n _ ↦ hCΦ n)
      hε.le (by linarith) hs' hcell hPc hP0 hP'
    have htail : (Real.exp B - 1) * ε ^ (K + 1) / (1 - ε) ≤
        2 * (Real.exp B - 1) * ε ^ (K + 1) := by
      rw [div_le_iff₀ (by linarith)]
      have hεK : 0 ≤ ε ^ (K + 1) := pow_nonneg hε.le _
      nlinarith [mul_nonneg hexp hεK]
    -- the partial sum minus `1` is the sum from `q = 1`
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
  -- hence on `[0, 1]` by continuity, and `Ψₙ = Φₙ` by the formal uniqueness
  have hvan' : ∀ q, 1 ≤ q → q ≤ K → ∀ s ∈ Icc (0 : ℝ) 1, cellCoeffOn (Icc 0 1) H Ψ q s = 0 := by
    intro q hq1 hqK
    have hc : ContinuousOn (cellCoeffOn (Icc 0 1) H Ψ q) (Icc 0 1) :=
      (contDiffOn_cellCoeffOn hD hsm hΨsm q).continuousOn
    have hEq : EqOn (cellCoeffOn (Icc 0 1) H Ψ q) (fun _ ↦ (0 : 𝕄)) (Ioo 0 1) :=
      fun s hs ↦ hvan s hs q hq1 hqK
    exact hEq.of_subset_closure hc continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)])
  exact PhiOn_unique_all H hH hw hwidth Ψ K hvan'

end RoundedClocksExt
