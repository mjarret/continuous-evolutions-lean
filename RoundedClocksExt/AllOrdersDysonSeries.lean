/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersMajorant

/-!
# All orders: the Dyson series of a truncated generator

Towards Lemma `cell` of `analysis/higher-order/allorders.tex`. For a generator family `g` vanishing
beyond order `K` and `0 ≤ ε < 1`, the Dyson series `V(ε, τ) = Σ_q ε^q U_q(τ)` converges on the cell
(`summable_dysonSeries`), equals `1` at `τ = -1/2` (`dysonSeries_start`), and solves
`V' = -i (Σ_{m=1}^{K} ε^m g_m) V` in the open cell (`hasDerivAt_dysonSeries`). It is therefore the
propagator `U^{poly}(ε)` of the note, and since `c_q = U_q(1/2) = 0` for `q ≤ K`, its value at
`τ = 1/2` is `1 + O(ε^{K+1})` (`norm_dysonSeries_sub_one_le`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## Derivatives of the general Dyson coefficients -/

/-- `U_q'(τ) = -i Σ_{m=0}^{q-1} g_{m+1}(τ) U_{q-1-m}(τ)`. -/
def dysonDerivG (g : ℕ → ℝ → 𝕄) (q : ℕ) (τ : ℝ) : 𝕄 :=
  (-I) • ∑ m ∈ Finset.range q, g (m + 1) τ * dysonG g (q - 1 - m) τ

theorem hasDerivAt_dysonG {g : ℕ → ℝ → 𝕄} (hg : ∀ m, Continuous (g m)) (q : ℕ) (τ : ℝ) :
    HasDerivAt (dysonG g q) (dysonDerivG g q τ) τ := by
  cases q with
  | zero =>
    have : dysonG g 0 = fun _ ↦ 1 := funext fun τ ↦ dysonG_zero g τ
    rw [this, dysonDerivG, Finset.sum_range_zero, smul_zero]
    exact hasDerivAt_const _ _
  | succ q =>
    have hint : Continuous (fun σ ↦ ∑ m ∈ Finset.range (q + 1),
        g (m + 1) σ * dysonG g (q - m) σ) :=
      continuous_finset_sum _ fun m _ ↦ (hg (m + 1)).mul (continuous_dysonG hg (q - m))
    have : dysonG g (q + 1) = fun τ ↦ (-I) • ∫ σ in (-1 / 2 : ℝ)..τ,
        ∑ m ∈ Finset.range (q + 1), g (m + 1) σ * dysonG g (q - m) σ :=
      funext fun τ ↦ dysonG_succ g q τ
    rw [this]
    simp only [dysonDerivG, Nat.add_sub_cancel]
    exact (hint.integral_hasStrictDerivAt (-1 / 2) τ).hasDerivAt.const_smul (-I)

/-- The derivative is bounded by `B e^B` on the cell. -/
theorem norm_dysonDerivG_le {g : ℕ → ℝ → 𝕄} {M : ℕ → ℝ} {B : ℝ}
    (hB0 : 0 ≤ B) (hM : ∀ m, 1 ≤ m → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖g m τ‖ ≤ M m)
    (hMB : ∀ q, ∑ m ∈ Finset.range q, M (m + 1) ≤ B) (q : ℕ) :
    ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖dysonDerivG g q τ‖ ≤ B * Real.exp B := by
  intro τ hτ
  have hexp := Real.exp_pos B
  rw [dysonDerivG, norm_smul, norm_neg, Complex.norm_I, one_mul]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ m ∈ Finset.range q, ‖g (m + 1) τ * dysonG g (q - 1 - m) τ‖ ≤
      M (m + 1) * Real.exp B := by
    intro m _
    have h1 := hM (m + 1) (by omega) τ hτ
    exact (norm_mul_le _ _).trans (mul_le_mul h1 (norm_dysonG_le_exp hB0 hM hMB _ τ hτ)
      (norm_nonneg _) ((norm_nonneg _).trans h1))
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hMB q) hexp.le

/-! ## The Dyson series -/

/-- `V(ε, τ) = Σ_q ε^q U_q(τ)`. -/
def dysonSeries (g : ℕ → ℝ → 𝕄) (ε τ : ℝ) : 𝕄 := ∑' q, (ε ^ q) • dysonG g q τ

theorem summable_dysonSeries {g : ℕ → ℝ → 𝕄} {M : ℕ → ℝ} {B : ℝ}
    (hB0 : 0 ≤ B) (hM : ∀ m, 1 ≤ m → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖g m τ‖ ≤ M m)
    (hMB : ∀ q, ∑ m ∈ Finset.range q, M (m + 1) ≤ B) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {τ : ℝ} (hτ : τ ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    Summable (fun q ↦ (ε ^ q) • dysonG g q τ) := by
  refine Summable.of_norm_bounded (g := fun q ↦ ε ^ q * Real.exp B)
    ((summable_geometric_of_lt_one hε0 hε1).mul_right _) fun q ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hε0 q)]
  exact mul_le_mul_of_nonneg_left (norm_dysonG_le_exp hB0 hM hMB q τ hτ) (pow_nonneg hε0 q)

/-- `V(ε, -1/2) = 1`. -/
theorem dysonSeries_start (g : ℕ → ℝ → 𝕄) (ε : ℝ) : dysonSeries g ε (-1 / 2) = 1 := by
  unfold dysonSeries
  rw [tsum_eq_single 0 fun q hq ↦ ?_]
  · rw [dysonG_zero, pow_zero, one_smul]
  · obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
    rw [dysonG_succ, intervalIntegral.integral_same, smul_zero, smul_zero]

theorem continuousOn_dysonSeries {g : ℕ → ℝ → 𝕄} (hg : ∀ m, Continuous (g m)) {M : ℕ → ℝ} {B : ℝ}
    (hB0 : 0 ≤ B) (hM : ∀ m, 1 ≤ m → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖g m τ‖ ≤ M m)
    (hMB : ∀ q, ∑ m ∈ Finset.range q, M (m + 1) ≤ B) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    ContinuousOn (dysonSeries g ε) (Icc (-1 / 2 : ℝ) (1 / 2)) := by
  refine continuousOn_tsum (u := fun q ↦ ε ^ q * Real.exp B)
    (fun q ↦ ((continuous_dysonG hg q).const_smul _).continuousOn)
    ((summable_geometric_of_lt_one hε0 hε1).mul_right _) fun q τ hτ ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hε0 q)]
  exact mul_le_mul_of_nonneg_left (norm_dysonG_le_exp hB0 hM hMB q τ hτ) (pow_nonneg hε0 q)

/-- Termwise differentiation of the Dyson series in the open cell. -/
theorem hasDerivAt_dysonSeries_tsum {g : ℕ → ℝ → 𝕄} (hg : ∀ m, Continuous (g m)) {M : ℕ → ℝ} {B : ℝ}
    (hB0 : 0 ≤ B) (hM : ∀ m, 1 ≤ m → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖g m τ‖ ≤ M m)
    (hMB : ∀ q, ∑ m ∈ Finset.range q, M (m + 1) ≤ B) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {τ : ℝ} (hτ : τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    HasDerivAt (dysonSeries g ε) (∑' q, (ε ^ q) • dysonDerivG g q τ) τ := by
  unfold dysonSeries
  have h0 : (0 : ℝ) ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by norm_num
  refine hasDerivAt_tsum_of_isPreconnected (u := fun q ↦ ε ^ q * (B * Real.exp B))
    (t := Ioo (-1 / 2 : ℝ) (1 / 2)) ((summable_geometric_of_lt_one hε0 hε1).mul_right _)
    isOpen_Ioo isPreconnected_Ioo (fun q y _ ↦ (hasDerivAt_dysonG hg q y).const_smul (ε ^ q))
    (fun q y hy ↦ ?_) h0 (summable_dysonSeries hB0 hM hMB hε0 hε1 (Ioo_subset_Icc_self h0)) hτ
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hε0 q)]
  exact mul_le_mul_of_nonneg_left
    (norm_dysonDerivG_le hB0 hM hMB q y (Ioo_subset_Icc_self hy)) (pow_nonneg hε0 q)

/-! ### The rearrangement into the ODE -/

/-- The truncated interaction generator `Σ_{m=1}^{K} ε^m g_m(τ)`. -/
def truncGen (g : ℕ → ℝ → 𝕄) (K : ℕ) (ε τ : ℝ) : 𝕄 :=
  ∑ m ∈ Finset.range K, (ε ^ (m + 1)) • g (m + 1) τ

/-- For a generator vanishing beyond order `K`, the sum defining `U_q'` can be taken over
`m < K` with the indicator `m < q`. -/
theorem dysonDerivG_eq_of_trunc {g : ℕ → ℝ → 𝕄} {K : ℕ} (hK : ∀ m, K < m → g m = 0) (q : ℕ) (τ : ℝ) :
    dysonDerivG g q τ = (-I) • ∑ m ∈ Finset.range K,
      (if m < q then g (m + 1) τ * dysonG g (q - 1 - m) τ else 0) := by
  unfold dysonDerivG
  congr 1
  rw [← Finset.sum_filter]
  have h1 : ∑ m ∈ Finset.range q, g (m + 1) τ * dysonG g (q - 1 - m) τ =
      ∑ m ∈ (Finset.range q).filter (· < K), g (m + 1) τ * dysonG g (q - 1 - m) τ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs with h
    · rfl
    · rw [hK (m + 1) (by omega)]
      simp
  rw [h1]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext m
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- `Σ_q ε^q U_q'(τ) = -i (Σ_m ε^m g_m(τ)) V(ε, τ)` for a generator vanishing beyond order `K`. -/
theorem tsum_dysonDerivG_eq {g : ℕ → ℝ → 𝕄} {M : ℕ → ℝ} {B : ℝ}
    (hB0 : 0 ≤ B) (hM : ∀ m, 1 ≤ m → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖g m τ‖ ≤ M m)
    (hMB : ∀ q, ∑ m ∈ Finset.range q, M (m + 1) ≤ B) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {K : ℕ} (hK : ∀ m, K < m → g m = 0) {τ : ℝ}
    (hτ : τ ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    ∑' q, (ε ^ q) • dysonDerivG g q τ = (-I) • (truncGen g K ε τ * dysonSeries g ε τ) := by
  have hV := summable_dysonSeries hB0 hM hMB hε0 hε1 hτ
  have hexp := norm_dysonG_le_exp hB0 hM hMB
  -- summability of each indicator series
  have hsum : ∀ m, Summable (fun q ↦ if m < q then
      (ε ^ q) • (g (m + 1) τ * dysonG g (q - 1 - m) τ) else 0) := by
    intro m
    have hM0 : 0 ≤ M (m + 1) := (norm_nonneg _).trans (hM (m + 1) (by omega) τ hτ)
    refine Summable.of_norm_bounded (g := fun q ↦ ε ^ q * (M (m + 1) * Real.exp B))
      ((summable_geometric_of_lt_one hε0 hε1).mul_right _) fun q ↦ ?_
    split_ifs
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hε0 q)]
      refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (pow_nonneg hε0 q)
      exact mul_le_mul (hM (m + 1) (by omega) τ hτ) (hexp _ τ hτ) (norm_nonneg _) hM0
    · rw [norm_zero]
      exact mul_nonneg (pow_nonneg hε0 q) (mul_nonneg hM0 (Real.exp_pos B).le)
  -- rewrite the terms with the indicator form
  have hterm : ∀ q, (ε ^ q) • dysonDerivG g q τ = (-I) • ∑ m ∈ Finset.range K,
      (if m < q then (ε ^ q) • (g (m + 1) τ * dysonG g (q - 1 - m) τ) else 0) := by
    intro q
    rw [dysonDerivG_eq_of_trunc hK, smul_comm, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hterm]
  have hS : Summable (fun q ↦ ∑ m ∈ Finset.range K,
      (if m < q then (ε ^ q) • (g (m + 1) τ * dysonG g (q - 1 - m) τ) else 0)) :=
    (hasSum_sum fun m _ ↦ (hsum m).hasSum).summable
  rw [Summable.tsum_const_smul (-I) hS]
  congr 1
  rw [(hasSum_sum fun m _ ↦ (hsum m).hasSum).tsum_eq]
  unfold truncGen dysonSeries
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Summable.sum_add_tsum_nat_add (m + 1) (hsum m)]
  have hzero : ∑ q ∈ Finset.range (m + 1), (if m < q then
      (ε ^ q) • (g (m + 1) τ * dysonG g (q - 1 - m) τ) else 0) = 0 :=
    Finset.sum_eq_zero fun q hq ↦ by
      rw [if_neg (by have := Finset.mem_range.mp hq; omega)]
  rw [hzero, zero_add]
  have hshift : ∀ j, (if m < j + (m + 1) then
      (ε ^ (j + (m + 1))) • (g (m + 1) τ * dysonG g (j + (m + 1) - 1 - m) τ) else 0) =
      (ε ^ (m + 1)) • (g (m + 1) τ * ((ε ^ j) • dysonG g j τ)) := by
    intro j
    rw [if_pos (by omega), show j + (m + 1) - 1 - m = j by omega, pow_add, SemigroupAction.mul_smul,
      mul_smul_comm, smul_comm]
  simp_rw [hshift]
  rw [Summable.tsum_const_smul (ε ^ (m + 1)) (hV.mul_left _), Summable.tsum_mul_left _ hV,
    smul_mul_assoc]

/-- **The Dyson series solves the truncated interaction-picture equation** in the open cell:
`V' = -i (Σ_{m=1}^{K} ε^m g_m) V`. -/
theorem hasDerivAt_dysonSeries {g : ℕ → ℝ → 𝕄} (hg : ∀ m, Continuous (g m)) {M : ℕ → ℝ} {B : ℝ}
    (hB0 : 0 ≤ B) (hM : ∀ m, 1 ≤ m → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖g m τ‖ ≤ M m)
    (hMB : ∀ q, ∑ m ∈ Finset.range q, M (m + 1) ≤ B) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {K : ℕ}
    (hK : ∀ m, K < m → g m = 0) {τ : ℝ} (hτ : τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    HasDerivAt (dysonSeries g ε) ((-I) • (truncGen g K ε τ * dysonSeries g ε τ)) τ := by
  rw [← tsum_dysonDerivG_eq hB0 hM hMB hε0 hε1 hK (Ioo_subset_Icc_self hτ)]
  exact hasDerivAt_dysonSeries_tsum hg hB0 hM hMB hε0 hε1 hτ

/-- **The tail bound.** If the Dyson coefficients vanish at `τ = 1/2` through order `K`, then
`‖V(ε, 1/2) - 1‖ ≤ (e^B - 1) ε^{K+1} / (1 - ε)`. -/
theorem norm_dysonSeries_sub_one_le {g : ℕ → ℝ → 𝕄} {M : ℕ → ℝ} {B : ℝ}
    (hB0 : 0 ≤ B) (hM : ∀ m, 1 ≤ m → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖g m τ‖ ≤ M m)
    (hMB : ∀ q, ∑ m ∈ Finset.range q, M (m + 1) ≤ B) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {K : ℕ}
    (hc : ∀ q, 1 ≤ q → q ≤ K → dysonG g q (1 / 2) = 0) :
    ‖dysonSeries g ε (1 / 2) - 1‖ ≤ (Real.exp B - 1) * ε ^ (K + 1) / (1 - ε) := by
  have hhalf : (1 / 2 : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by norm_num
  have hV := summable_dysonSeries hB0 hM hMB hε0 hε1 hhalf
  -- split off the first K + 1 terms, which are `1 + 0 + ⋯ + 0`
  have hsplit := Summable.sum_add_tsum_nat_add (K + 1) hV
  have hhead : ∑ q ∈ Finset.range (K + 1), (ε ^ q) • dysonG g q (1 / 2) = 1 := by
    rw [Finset.sum_range_succ', dysonG_zero, pow_zero, one_smul]
    rw [Finset.sum_eq_zero fun q hq ↦ ?_, zero_add]
    rw [hc (q + 1) (by omega) (by have := Finset.mem_range.mp hq; omega), smul_zero]
  unfold dysonSeries
  rw [← hsplit, hhead, add_sub_cancel_left]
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

end RoundedClocksExt
