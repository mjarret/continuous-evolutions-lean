/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersUniquenessBridgeNat
public import RoundedClocksExt.AllOrdersQuantThmAllFinite
public import RoundedClocksExt.AllOrdersExpStep

/-!
# The analytic uniqueness clause of Theorem `all` for arbitrary (non-Hermitian) competitors

The note's uniqueness clause (allorders.tex, Theorem `all`) reads: "if `X_1, …, X_K` are smooth and
independent of `T`, and the evolution of `(H + Σ_{n ≤ K} T^{-n} X_n)(t/T)` satisfies the cell
condition in place of `Ũ_K`, uniformly in `s`, then `X_n = Φ_n` for `n ≤ K`." It does not assume
the `X_n` Hermitian. `eq_PhiOn_of_cell_mismatch_le_finite_nat` did (its one-cell expansion compared
unitary propagators). This file removes that hypothesis:

* `norm_sub_le_of_norm_gen_sub_le` — the comparison of two cell propagators of *arbitrary*
  continuous generators `u₁, u₂` with `‖uᵢ‖ ≤ V` and `‖u₂ - u₁‖ ≤ η`:
  `‖U₂(1/2) - U₁(1/2)‖ ≤ e^{2V} η` (Duhamel's formula and Grönwall, `AllOrdersComplexCell`);
* `one_cell_interaction_gen_expansion_general`, `one_cell_interaction_on_expansion_finite_general` —
  the one-cell expansion `U(1/2) = Σ_{q ≤ K} ε^q c_q(s) + O(ε^{K+1})` with no Hermiticity of the
  correction family;
* `eq_PhiOn_of_cell_mismatch_le_general` — the clause itself, with the note's literal hypothesis
  (integers `T ≥ T₀`, `ε = 1/T`), `H ∈ C^{K+1}([0, 1])` Hermitian of width `w < 2π`, and arbitrary
  `X_n ∈ C^{K+1-n}([0, 1])`;
* `thm_all_complete_general` — `thm_all_complete` with this analytic uniqueness clause added.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff Interval
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **Comparison of cell propagators, arbitrary generators.** If `U₁, U₂` solve
`Uᵢ' = -i uᵢ Uᵢ` on the cell from `Uᵢ(-1/2) = 1`, with `uᵢ` continuous, `‖uᵢ‖ ≤ V` and
`‖u₂ - u₁‖ ≤ η`, then `‖U₂(1/2) - U₁(1/2)‖ ≤ e^{2V} η`. No Hermiticity is assumed. -/
theorem norm_sub_le_of_norm_gen_sub_le {u₁ u₂ U₁ U₂ : ℝ → 𝕄}
    (hu₁ : ContinuousOn u₁ (Icc (-1 / 2 : ℝ) (1 / 2)))
    (hu₂ : ContinuousOn u₂ (Icc (-1 / 2 : ℝ) (1 / 2))) {V η : ℝ} (hV : 0 ≤ V)
    (hb₁ : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖u₁ τ‖ ≤ V)
    (hb₂ : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖u₂ τ‖ ≤ V)
    (hη : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖u₂ τ - u₁ τ‖ ≤ η)
    (hU₁c : ContinuousOn U₁ (Icc (-1 / 2 : ℝ) (1 / 2))) (hU₁0 : U₁ (-1 / 2) = 1)
    (hU₁ : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt U₁ (-I • (u₁ τ * U₁ τ)) τ)
    (hU₂c : ContinuousOn U₂ (Icc (-1 / 2 : ℝ) (1 / 2))) (hU₂0 : U₂ (-1 / 2) = 1)
    (hU₂ : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt U₂ (-I • (u₂ τ * U₂ τ)) τ) :
    ‖U₂ (1 / 2) - U₁ (1 / 2)‖ ≤ Real.exp (2 * V) * η := by
  have hhalf : (1 / 2 : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by norm_num
  rw [cellProp_unique hu₁ hU₁c hU₁0 hU₁ _ hhalf, cellProp_unique hu₂ hU₂c hU₂0 hU₂ _ hhalf,
    duhamel hu₁ hu₂, norm_smul, norm_neg, Complex.norm_I, one_mul]
  have hpt : ∀ σ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      ‖cellProp u₂ (1 / 2) * cellPropInv u₂ σ * (u₂ σ - u₁ σ) * cellProp u₁ σ‖ ≤
        Real.exp (2 * V) * η := by
    intro σ hσ
    have hA : ‖cellProp u₂ (1 / 2) * cellPropInv u₂ σ‖ ≤ Real.exp V := by
      have h1 := norm_cellProp_mul_cellPropInv_sub_one_le hu₂ hV hb₂ hσ hhalf hσ.2
      have h2 : V * (1 / 2 - σ) ≤ V := by nlinarith [hσ.1]
      have h3 := Real.exp_le_exp.mpr h2
      calc ‖cellProp u₂ (1 / 2) * cellPropInv u₂ σ‖
          = ‖(cellProp u₂ (1 / 2) * cellPropInv u₂ σ - 1) + 1‖ := by rw [sub_add_cancel]
        _ ≤ ‖cellProp u₂ (1 / 2) * cellPropInv u₂ σ - 1‖ + ‖(1 : 𝕄)‖ := norm_add_le _ _
        _ ≤ (Real.exp V - 1) + 1 := add_le_add (h1.trans (by linarith)) norm_one_le'
        _ = Real.exp V := by ring
    have hB : ‖cellProp u₁ σ‖ ≤ Real.exp V := by
      refine (norm_cellProp_le hu₁ hb₁ σ hσ).trans (Real.exp_le_exp.mpr ?_)
      nlinarith [hσ.2]
    calc ‖cellProp u₂ (1 / 2) * cellPropInv u₂ σ * (u₂ σ - u₁ σ) * cellProp u₁ σ‖
        ≤ ‖cellProp u₂ (1 / 2) * cellPropInv u₂ σ‖ * ‖u₂ σ - u₁ σ‖ * ‖cellProp u₁ σ‖ := by
          refine (norm_mul_le _ _).trans ?_
          gcongr
          exact norm_mul_le _ _
      _ ≤ Real.exp V * η * Real.exp V :=
          mul_le_mul (mul_le_mul hA (hη σ hσ) (norm_nonneg _) (Real.exp_pos _).le) hB
            (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le ((norm_nonneg _).trans (hη σ hσ)))
      _ = Real.exp (2 * V) * η := by rw [two_mul, Real.exp_add]; ring
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 / 2 : ℝ)) (b := 1 / 2)
    (C := Real.exp (2 * V) * η)
    (f := fun σ ↦ cellProp u₂ (1 / 2) * cellPropInv u₂ σ * (u₂ σ - u₁ σ) * cellProp u₁ σ)
    fun σ hσ ↦ by
      rw [uIoc_of_le (by norm_num)] at hσ
      exact hpt σ (Ioc_subset_Icc_self hσ)
  refine this.trans (le_of_eq ?_)
  norm_num

/-- **The one-cell expansion for an arbitrary generator family** (no Hermiticity): if the
continuous generator `u` is within `η` of `Σ_{m ≤ K} ε^m g_m` on the cell, then any propagator
`U` of `u` satisfies `‖U(1/2) - Σ_{q ≤ K} ε^q U_q(1/2)‖ ≤ e^{2(B+η)} η + (e^B - 1) ε^{K+1}/(1-ε)`. -/
theorem one_cell_interaction_gen_expansion_general {g : ℕ → ℝ → 𝕄} (hg : ∀ m, Continuous (g m))
    {K : ℕ} {M : ℕ → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hM : ∀ m, 1 ≤ m → m ≤ K → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖g m τ‖ ≤ M m)
    (hMB : ∑ m ∈ Finset.range K, M (m + 1) ≤ B) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {u : ℝ → 𝕄} (hu : ContinuousOn u (Icc (-1 / 2 : ℝ) (1 / 2))) {η : ℝ}
    (hη : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      ‖u τ - ∑ m ∈ Finset.range K, (ε ^ (m + 1)) • g (m + 1) τ‖ ≤ η)
    {U : ℝ → 𝕄} (hUc : ContinuousOn U (Icc (-1 / 2 : ℝ) (1 / 2))) (hU0 : U (-1 / 2) = 1)
    (hU : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt U (-I • (u τ * U τ)) τ) :
    ‖U (1 / 2) - ∑ q ∈ Finset.range (K + 1), (ε ^ q) • dysonG g q (1 / 2)‖ ≤
      Real.exp (2 * (B + η)) * η + (Real.exp B - 1) * ε ^ (K + 1) / (1 - ε) := by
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
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 (by norm_num))
  -- the bounds on the two generators
  have htc : ContinuousOn (truncGen g' K ε) (Icc (-1 / 2 : ℝ) (1 / 2)) := by
    have : Continuous fun τ ↦ ∑ m ∈ Finset.range K, (ε ^ (m + 1)) • g' (m + 1) τ :=
      continuous_finset_sum _ fun m _ ↦ (hg' (m + 1)).const_smul _
    exact this.continuousOn
  have htb : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      ‖∑ m ∈ Finset.range K, (ε ^ (m + 1)) • g (m + 1) τ‖ ≤ B := by
    intro τ hτ
    calc ‖∑ m ∈ Finset.range K, (ε ^ (m + 1)) • g (m + 1) τ‖
        ≤ ∑ m ∈ Finset.range K, ‖(ε ^ (m + 1)) • g (m + 1) τ‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.range K, M (m + 1) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hmK : m + 1 ≤ K := by have := Finset.mem_range.mp hm; omega
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hε0 _)]
          calc ε ^ (m + 1) * ‖g (m + 1) τ‖ ≤ 1 * M (m + 1) :=
                mul_le_mul (pow_le_one₀ hε0 hε1.le) (hM (m + 1) (by omega) hmK τ hτ)
                  (norm_nonneg _) zero_le_one
            _ = M (m + 1) := one_mul _
      _ ≤ B := hMB
  have htb' : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖truncGen g' K ε τ‖ ≤ B + η := by
    intro τ hτ
    rw [hgdef, truncGen_truncG]
    linarith [htb τ hτ]
  have hub : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖u τ‖ ≤ B + η := by
    intro τ hτ
    calc ‖u τ‖ = ‖(u τ - ∑ m ∈ Finset.range K, (ε ^ (m + 1)) • g (m + 1) τ) +
          ∑ m ∈ Finset.range K, (ε ^ (m + 1)) • g (m + 1) τ‖ := by rw [sub_add_cancel]
      _ ≤ η + B := (norm_add_le _ _).trans (add_le_add (hη τ hτ) (htb τ hτ))
      _ = B + η := add_comm _ _
  have hcmp := norm_sub_le_of_norm_gen_sub_le htc hu (by linarith) htb' hub
    (fun τ hτ ↦ by rw [hgdef, truncGen_truncG]; exact hη τ hτ) hVc hV0 hV' hUc hU0 hU
  calc ‖U (1 / 2) - ∑ q ∈ Finset.range (K + 1), (ε ^ q) • dysonG g q (1 / 2)‖
      ≤ ‖U (1 / 2) - V (1 / 2)‖ +
        ‖V (1 / 2) - ∑ q ∈ Finset.range (K + 1), (ε ^ q) • dysonG g q (1 / 2)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ Real.exp (2 * (B + η)) * η + (Real.exp B - 1) * ε ^ (K + 1) / (1 - ε) :=
        add_le_add hcmp htail

/-- **The one-cell expansion on `[0, 1]` for an arbitrary correction family `Φ`, finite
regularity, no Hermiticity of `Φ`.** With `C₀ = CH + Σ_n CΦ n`:
`‖U(1/2) - Σ_{q ≤ K} ε^q c_q(s)‖ ≤ e^{2(B + C₀)} C₀ ε^{K+1} + (e^B - 1) ε^{K+1}/(1 - ε)`. -/
theorem one_cell_interaction_on_expansion_finite_general {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} {s : ℝ}
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, (H t).IsHermitian)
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
      Real.exp (2 * (B + (CH + ∑ n ∈ Finset.Icc 1 K, CΦ n))) *
          ((CH + ∑ n ∈ Finset.Icc 1 K, CΦ n) * ε ^ (K + 1)) +
        (Real.exp B - 1) * ε ^ (K + 1) / (1 - ε) := by
  set C₀ := CH + ∑ n ∈ Finset.Icc 1 K, CΦ n with hC₀
  have hCH0 : 0 ≤ CH := (norm_nonneg _).trans (hCH 0 (by norm_num))
  have hC₀0 : 0 ≤ C₀ := add_nonneg hCH0 (Finset.sum_nonneg fun n hn ↦
    (norm_nonneg _).trans (hCΦ n hn 0 (by norm_num)))
  have hεK : ε ^ (K + 1) ≤ 1 := pow_le_one₀ hε0 hε1.le
  have hη1 : C₀ * ε ^ (K + 1) ≤ C₀ := by
    calc C₀ * ε ^ (K + 1) ≤ C₀ * 1 := mul_le_mul_of_nonneg_left hεK hC₀0
      _ = C₀ := mul_one _
  -- continuity of the interaction-picture generator
  have hX : ContinuousOn (fun τ ↦ corrGen H Φ K ε (s + ε * τ) - H s)
      (Icc (-1 / 2 : ℝ) (1 / 2)) :=
    ((continuousOn_corrGen_finite hsm.continuousOn K
      (fun n hn ↦ (hΦsm n hn).continuousOn) ε).comp
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      fun τ hτ ↦ hcell τ hτ).sub continuousOn_const
  have hu : ContinuousOn (fun τ ↦ interGen H Φ K ε s τ) (Icc (-1 / 2 : ℝ) (1 / 2)) :=
    ((((continuous_evol' (H s)).comp continuous_neg).continuousOn.mul hX).mul
      (continuous_evol' (H s)).continuousOn)
  have h := one_cell_interaction_gen_expansion_general
    (g := fun m τ ↦ uCoeffOn (Icc 0 1) H Φ m s τ)
    (fun m ↦ continuous_uCoeffOn _ H Φ m s) (K := K) hB0 hM hMB hε0 hε1 hu
    (η := C₀ * ε ^ (K + 1)) (fun τ hτ ↦ ?_)
    (U := interPict (H s) P) (continuousOn_interPict _ hPc) (interPict_start _ hP0)
    (fun τ hτ ↦ hasDerivAt_interPict (G := H s) (K := fun τ ↦ corrGen H Φ K ε (s + ε * τ))
      (hP τ hτ))
  · refine h.trans (add_le_add ?_ le_rfl)
    have hη0 : 0 ≤ C₀ * ε ^ (K + 1) := mul_nonneg hC₀0 (pow_nonneg hε0 _)
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith)) hη0
  · change ‖interGen H Φ K ε s τ -
      ∑ m ∈ Finset.range K, (ε ^ (m + 1)) • uCoeffOn (Icc 0 1) H Φ (m + 1) s τ‖ ≤ _
    rw [norm_interGen_sub_eq_on (Icc 0 1) H Φ K ε s τ (hH s hs)]
    exact norm_corrGen_remainder_within_le_finite K hsm hΦsm hCH hCΦ hε0
      (abs_le.mpr ⟨by linarith [hτ.1], hτ.2⟩) hs (hcell τ hτ)

/-- **The analytic uniqueness clause of Theorem `all`, as stated in the note.** For
`H ∈ C^{K+1}([0, 1])` Hermitian of width `w < 2π` and ARBITRARY (not necessarily Hermitian)
`T`-independent competitors `X_n ∈ C^{K+1-n}([0, 1])`, `1 ≤ n ≤ K`: if there are `C` and `T₀` such
that for every `s ∈ [0, 1]`, every integer `T ≥ T₀` with the cell `s + (1/T)[-1/2, 1/2]` inside
`[0, 1]`, every propagator `P` of `(H + Σ_{n ≤ K} T^{-n} X_n)(s + τ/T)` on the cell satisfies
`‖P(1/2) - e^{-iH(s)}‖ ≤ C (1/T)^{K+1}` (the cell condition `eq:cell` uniformly in `s`), then
`X_n = Φ_n` on `[0, 1]` for `1 ≤ n ≤ K`. -/
theorem eq_PhiOn_of_cell_mismatch_le_general (H : ℝ → 𝕄)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q,
      |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (K : ℕ) (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1)) (Ψ : ℕ → ℝ → 𝕄)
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
  set C₀ : ℝ := CH + ∑ n ∈ Finset.Icc 1 K, CΦ n with hC₀
  set A : ℝ := C + (Real.exp (2 * (B + C₀)) * C₀ + 2 * (Real.exp B - 1)) with hA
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
    have h2 := one_cell_interaction_on_expansion_finite_general (Φ := Ψ) hH hsm hΨsm (K := K)
      hB0 (fun m _ hmK τ hτ ↦ hM m hmK (s, τ) (Set.mk_mem_prod hs' hτ)) le_rfl hCH
      (fun n hn ↦ hCΦ n hn) hε.le (by linarith) hs' hcell hPc hP0 hP'
    rw [← hC₀] at h2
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
      _ ≤ (Real.exp (2 * (B + C₀)) * (C₀ * ε ^ (K + 1)) +
            (Real.exp B - 1) * ε ^ (K + 1) / (1 - ε)) + C * ε ^ (K + 1) := by
          rw [norm_sub_rev]
          exact add_le_add h2 h1
      _ ≤ (Real.exp (2 * (B + C₀)) * (C₀ * ε ^ (K + 1)) +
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

/-- **Theorem `all`, complete, with the note's analytic uniqueness clause for arbitrary
competitors.** The five clauses of `thm_all_complete` (regularity, Hermiticity, cell condition,
formal uniqueness, the dimension-free `C/T^K` bounds with the end factors) and the analytic
uniqueness clause `eq_PhiOn_of_cell_mismatch_le_general` (no Hermiticity of the competitors). -/
theorem thm_all_complete_general (K : ℕ) {w : ℝ} (hw : w < 2 * π) (hw0 : 0 ≤ w) {b : ℝ}
    (hb0 : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero d] (H : ℝ → Matrix (Fin d) (Fin d) ℂ)
      (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian),
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w) →
      ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1) →
      (∀ n, n ≤ K → ContDiffOn ℝ ((K + 1 - n : ℕ) : WithTop ℕ∞) (PhiOn (Icc 0 1) H n) (Icc 0 1)) ∧
      (∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (PhiOn (Icc 0 1) H n s).IsHermitian) ∧
      (∀ q, 1 ≤ q → ∀ s ∈ Icc (0 : ℝ) 1, cellCoeffOn (Icc 0 1) H (PhiOn (Icc 0 1) H) q s = 0) ∧
      (∀ (Ψ : ℕ → ℝ → Matrix (Fin d) (Fin d) ℂ) (K' : ℕ),
        (∀ n, 1 ≤ n → n ≤ K' → ∀ s ∈ Icc (0 : ℝ) 1, cellCoeffOn (Icc 0 1) H Ψ n s = 0) →
        ∀ n, 1 ≤ n → n ≤ K' → EqOn (Ψ n) (PhiOn (Icc 0 1) H n) (Icc 0 1)) ∧
      ((∀ j, 1 ≤ j → j ≤ K + 1 → ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin j H (Icc 0 1) y‖ ≤ b) →
        ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → Matrix (Fin d) (Fin d) ℂ,
        IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T →
        ‖orderedProd (T - 1) (fun j ↦ evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) -
          U ((T : ℝ) - 1 / 2) * star (U (1 / 2))‖ ≤ C / T ^ K ∧
        ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) -
          (evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T))) * U T *
            (star (U (1 / 2)) * evol (H 0) (1 / 2))‖ ≤ C / T ^ K ∧
        ‖star (U (1 / 2)) * evol (H 0) (1 / 2) - 1‖ ≤ C / T ∧
        ‖evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T)) - 1‖ ≤ C / T) ∧
      (∀ (X : ℕ → ℝ → Matrix (Fin d) (Fin d) ℂ),
        (∀ n ∈ Finset.Icc 1 K, ContDiffOn ℝ ((K - n + 1 : ℕ) : WithTop ℕ∞) (X n) (Icc 0 1)) →
        ∀ (C' : ℝ) (T₀ : ℕ),
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ T : ℕ, T₀ ≤ T →
          (∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), s + (1 / (T : ℝ)) * τ ∈ Icc (0 : ℝ) 1) →
          ∀ P : ℝ → Matrix (Fin d) (Fin d) ℂ, ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2)) →
            P (-1 / 2) = 1 →
            (∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
              HasDerivAt P
                (-I • (corrGen H X K (1 / (T : ℝ)) (s + (1 / (T : ℝ)) * τ) * P τ)) τ) →
            ‖P (1 / 2) - evol (H s) 1‖ ≤ C' * (1 / (T : ℝ)) ^ (K + 1)) →
        ∀ n, 1 ≤ n → n ≤ K → EqOn (X n) (PhiOn (Icc 0 1) H n) (Icc 0 1)) := by
  obtain ⟨C, hC0, hC⟩ := thm_all_complete K hw hw0 hb0
  refine ⟨C, hC0, ?_⟩
  intro d _ H hH hwidth hsm
  obtain ⟨h1, h2, h3, h4, h5⟩ := hC d H hH hwidth hsm
  exact ⟨h1, h2, h3, h4, h5, fun X hX C' T₀ hmis ↦
    eq_PhiOn_of_cell_mismatch_le_general H hH hw hwidth K hsm X hX (C := C') T₀ hmis⟩

end RoundedClocksExt
