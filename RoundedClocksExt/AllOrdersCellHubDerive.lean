/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersCellHubCor
public import RoundedClocksExt.AllOrdersLocCont

/-!
# The cell lemmas derived from the cell expansion (driver 12, target S2, completion)

* `coeff_eq_zero_of_littleO_nat`, `dysonG_eq_of_cells_littleO`: the converse of the cell expansion with the
  premise `‖U_T(1/2) - U'_T(1/2)‖ = o(T^{-n})`: for every `δ > 0`, eventually `≤ δ T^{-n}`.
* `one_cell_uniform_on_finite_of_hub`: the statement of `one_cell_uniform_on_finite` (Lemma `cell` on `[0, 1]`,
  finite regularity), proved through `cell_expansion`.
* `samples_one_cell_dimfree_op_of_hub`, `samples_one_cell_dimfree_of_hub`: the statements of
  `samples_one_cell_dimfree_op`, `samples_one_cell_dimfree` (Theorem `vals` (1)), proved through `cell_expansion`
  applied twice (true cell with remainder, sample with remainder `0`) and the coefficient matching.
* `cell_expansion_on_I`, `one_cell_uniform_dimfree_of_hub`: the hub on an arbitrary interval `[lo, hi]` and the
  dimension-free uniform cell bound (the statement of `one_cell_uniform_dimfree_finite_I`) from it.
* `regC`: the continuous nondecreasing regularization of any nonnegative constant `c(w, b)` (grid sum, then the
  line `(2πt/(t+1), t)`, then `t ↦ ∫_t^{t+1}`), the construction of `locConstC` made generic.
* `lem_loc_of_hub`: the statement of `lem_loc` with `C_K = regC (locConstHub K)`, `locConstHub` the constant of
  `one_cell_uniform_dimfree_of_hub`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## The converse with an `o(z^n)` premise -/

/-- A polynomial `Σ_{q=1}^{K} z^q c_q` that is `o(z^K)` along `z = 1/T` has all coefficients zero. -/
theorem coeff_eq_zero_of_littleO_nat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℕ → E) (K : ℕ)
    (h : ∀ δ : ℝ, 0 < δ → ∃ T₁ : ℕ, ∀ T : ℕ, T₁ ≤ T →
      ‖∑ q ∈ Finset.Icc 1 K, (1 / (T : ℝ)) ^ q • c q‖ ≤ δ * (1 / (T : ℝ)) ^ K) :
    ∀ q, 1 ≤ q → q ≤ K → c q = 0 := by
  cases K with
  | zero => intro q h1 h2; omega
  | succ k =>
    obtain ⟨T₁, hT₁⟩ := h 1 one_pos
    have hsplit : ∀ z : ℝ, ∑ q ∈ Finset.Icc 1 (k + 1), z ^ q • c q =
        ∑ q ∈ Finset.Icc 1 k, z ^ q • c q + z ^ (k + 1) • c (k + 1) := fun z ↦
      Finset.sum_Icc_succ_top (by omega) _
    have hlow : ∀ q, 1 ≤ q → q ≤ k → c q = 0 := by
      refine coeff_eq_zero_of_norm_sum_le_nat c k (A := 1 + ‖c (k + 1)‖) (max T₁ 1) fun T hT ↦ ?_
      have hT1 : T₁ ≤ T := (le_max_left _ _).trans hT
      have hz0 : (0 : ℝ) ≤ 1 / (T : ℝ) := by positivity
      have e : ∑ q ∈ Finset.Icc 1 k, (1 / (T : ℝ)) ^ q • c q =
          ∑ q ∈ Finset.Icc 1 (k + 1), (1 / (T : ℝ)) ^ q • c q -
            (1 / (T : ℝ)) ^ (k + 1) • c (k + 1) := by
        rw [hsplit]; abel
      rw [e]
      calc _ ≤ ‖∑ q ∈ Finset.Icc 1 (k + 1), (1 / (T : ℝ)) ^ q • c q‖ +
            ‖(1 / (T : ℝ)) ^ (k + 1) • c (k + 1)‖ := norm_sub_le _ _
        _ ≤ 1 * (1 / (T : ℝ)) ^ (k + 1) + (1 / (T : ℝ)) ^ (k + 1) * ‖c (k + 1)‖ := by
            refine add_le_add (hT₁ T hT1) ?_
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hz0 _)]
        _ = (1 + ‖c (k + 1)‖) * (1 / (T : ℝ)) ^ (k + 1) := by ring
    have htop : c (k + 1) = 0 := by
      by_contra hne
      have hpos : 0 < ‖c (k + 1)‖ := norm_pos_iff.mpr hne
      obtain ⟨T₂, hT₂⟩ := h (‖c (k + 1)‖ / 2) (by positivity)
      have hT : (0 : ℝ) < ((max T₂ 1 : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      have hz : (0 : ℝ) < (1 / ((max T₂ 1 : ℕ) : ℝ)) ^ (k + 1) := by positivity
      have h2 := hT₂ (max T₂ 1) (le_max_left _ _)
      rw [hsplit, Finset.sum_eq_zero fun q hq ↦ by
        rw [hlow q (Finset.mem_Icc.mp hq).1 (Finset.mem_Icc.mp hq).2, smul_zero], zero_add, norm_smul,
        Real.norm_eq_abs, abs_of_pos hz] at h2
      nlinarith
    intro q h1 h2
    rcases Nat.lt_or_ge q (k + 1) with hq | hq
    · exact hlow q h1 (by omega)
    · rw [show q = k + 1 by omega]; exact htop

/-- **The converse of the cell expansion, `o(z^n)` form.** Two families of cells, indexed by integers `T ≥ T₀`,
with `z = 1/T`, generators `u_T = Σ_{m ≤ n} z^m g_m + O(z^{n+1})` and `u'_T = Σ_{m ≤ n} z^m g'_m + O(z^{n+1})`
(sup bounds `A` on the coefficients, remainder constant `R`), whose evolutions agree to `o(z^n)`
(for every `δ > 0`, eventually `‖U_T(1/2) - U'_T(1/2)‖ ≤ δ z^n`), have equal Dyson coefficients through `n`. -/
theorem dysonG_eq_of_cells_littleO (n : ℕ) {g g' : ℕ → ℝ → 𝕄} (hg : ∀ m, Continuous (g m))
    (hg' : ∀ m, Continuous (g' m)) {A R : ℝ} (hA0 : 0 ≤ A) (hR0 : 0 ≤ R)
    (hgA : ∀ m, 1 ≤ m → m ≤ n → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖g m τ‖ ≤ A)
    (hgA' : ∀ m, 1 ≤ m → m ≤ n → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖g' m τ‖ ≤ A) (T₀ : ℕ)
    (u U u' U' : ℕ → ℝ → 𝕄)
    (hu : ∀ T, T₀ ≤ T → ContinuousOn (u T) (Icc (-1 / 2 : ℝ) (1 / 2)))
    (hrem : ∀ T, T₀ ≤ T → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      ‖u T τ - ∑ m ∈ Finset.range n, ((1 / (T : ℝ)) ^ (m + 1)) • g (m + 1) τ‖ ≤ R * (1 / (T : ℝ)) ^ (n + 1))
    (hUc : ∀ T, T₀ ≤ T → ContinuousOn (U T) (Icc (-1 / 2 : ℝ) (1 / 2)))
    (hU0 : ∀ T, T₀ ≤ T → U T (-1 / 2) = 1)
    (hU : ∀ T, T₀ ≤ T → ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt (U T) (-I • (u T τ * U T τ)) τ)
    (hu' : ∀ T, T₀ ≤ T → ContinuousOn (u' T) (Icc (-1 / 2 : ℝ) (1 / 2)))
    (hrem' : ∀ T, T₀ ≤ T → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      ‖u' T τ - ∑ m ∈ Finset.range n, ((1 / (T : ℝ)) ^ (m + 1)) • g' (m + 1) τ‖ ≤
        R * (1 / (T : ℝ)) ^ (n + 1))
    (hUc' : ∀ T, T₀ ≤ T → ContinuousOn (U' T) (Icc (-1 / 2 : ℝ) (1 / 2)))
    (hU0' : ∀ T, T₀ ≤ T → U' T (-1 / 2) = 1)
    (hU' : ∀ T, T₀ ≤ T → ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt (U' T) (-I • (u' T τ * U' T τ)) τ)
    (hclose : ∀ δ : ℝ, 0 < δ → ∃ T₁ : ℕ, ∀ T : ℕ, T₁ ≤ T →
      ‖U T (1 / 2) - U' T (1 / 2)‖ ≤ δ * (1 / (T : ℝ)) ^ n) :
    ∀ q, q ≤ n → dysonG g q (1 / 2) = dysonG g' q (1 / 2) := by
  intro q hq
  rcases Nat.eq_zero_or_pos q with rfl | hq0
  · rw [dysonG_zero, dysonG_zero]
  set c : ℕ → 𝕄 := fun q ↦ dysonG g q (1 / 2) - dysonG g' q (1 / 2) with hc
  suffices h : c q = 0 from sub_eq_zero.mp h
  have hC0 : 0 ≤ cellHubC n A R := cellHubC_nonneg n hA0 hR0
  refine coeff_eq_zero_of_littleO_nat c n ?_ q hq0 hq
  intro δ hδ
  obtain ⟨T₁, hT₁⟩ := hclose (δ / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_ge (4 * cellHubC n A R / δ)
  refine ⟨max (max T₀ 2) (max T₁ N), fun T hT ↦ ?_⟩
  have hT0 : T₀ ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hT2 : (2 : ℝ) ≤ T := by
    exact_mod_cast ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hT1 : T₁ ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hTN : (N : ℝ) ≤ T := by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hTpos : (0 : ℝ) < T := by linarith
  set z : ℝ := 1 / (T : ℝ) with hz
  have hz0 : 0 ≤ z := by positivity
  have hzh : z ≤ 1 / 2 := by rw [hz, div_le_div_iff₀ hTpos (by norm_num)]; linarith
  have hzC : 2 * cellHubC n A R * z ≤ δ / 2 := by
    have h4 : 4 * cellHubC n A R ≤ T * δ := (div_le_iff₀ hδ).mp (hN.trans hTN)
    rw [hz, mul_one_div, div_le_iff₀ hTpos]
    nlinarith
  have h1 := cell_expansion n hg hA0 hR0 hgA hz0 hzh (hu T hT0) (hrem T hT0) (hUc T hT0) (hU0 T hT0)
    (hU T hT0)
  have h2 := cell_expansion n hg' hA0 hR0 hgA' hz0 hzh (hu' T hT0) (hrem' T hT0) (hUc' T hT0)
    (hU0' T hT0) (hU' T hT0)
  set P := ∑ q ∈ Finset.range (n + 1), (z ^ q) • dysonG g q (1 / 2)
  set P' := ∑ q ∈ Finset.range (n + 1), (z ^ q) • dysonG g' q (1 / 2)
  have hsum : ∑ q ∈ Finset.Icc 1 n, (z ^ q) • c q = P - P' := by
    have e : P - P' = ∑ q ∈ Finset.range (n + 1), (z ^ q) • c q := by
      simp only [P, P', hc, smul_sub, Finset.sum_sub_distrib]
    rw [e, sum_Icc_one, Finset.sum_range_succ']
    simp [hc, dysonG_zero]
  rw [hsum]
  calc ‖P - P'‖ = ‖(U' T (1 / 2) - P') - (U T (1 / 2) - P) + (U T (1 / 2) - U' T (1 / 2))‖ := by
        congr 1; abel
    _ ≤ ‖U' T (1 / 2) - P'‖ + ‖U T (1 / 2) - P‖ + ‖U T (1 / 2) - U' T (1 / 2)‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ cellHubC n A R * z ^ (n + 1) + cellHubC n A R * z ^ (n + 1) + δ / 2 * z ^ n :=
        add_le_add (add_le_add h2 h1) (hT₁ T hT1)
    _ = (2 * cellHubC n A R * z) * z ^ n + δ / 2 * z ^ n := by ring
    _ ≤ δ / 2 * z ^ n + δ / 2 * z ^ n :=
        add_le_add (mul_le_mul_of_nonneg_right hzC (pow_nonneg hz0 n)) le_rfl
    _ = δ * z ^ n := by ring

/-! ## Lemma `cell` on `[0, 1]` from the hub -/

theorem le_sum_range_succ_of_nonneg {M : ℕ → ℝ} {K : ℕ} (hM0 : ∀ m, 1 ≤ m → m ≤ K → 0 ≤ M m)
    {m : ℕ} (hm1 : 1 ≤ m) (hmK : m ≤ K) : M m ≤ ∑ i ∈ Finset.range K, M (i + 1) := by
  have h := Finset.single_le_sum (f := fun i ↦ M (i + 1))
    (fun i hi ↦ hM0 (i + 1) (by omega) (by have := Finset.mem_range.mp hi; omega))
    (Finset.mem_range.mpr (show m - 1 < K by omega))
  simp only at h
  rwa [Nat.sub_add_cancel hm1] at h

/-- **Lemma `cell`, uniform form, on `[0, 1]`, finite regularity, from the cell expansion.** Same statement as
`one_cell_uniform_on_finite`; the cell estimate is `one_cell_of_cell_expansion` (an instance of `cell_expansion`)
with `A = Σ_m M_m` and `R = C_H + Σ_n C_{Φ_n}`, the sup bounds obtained by compactness. -/
theorem one_cell_uniform_on_finite_of_hub (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (K : ℕ) (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1)) :
    ∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 2 →
      (∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), s + ε * τ ∈ Icc (0 : ℝ) 1) →
      ∀ P : ℝ → 𝕄, ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2)) → P (-1 / 2) = 1 →
        (∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
          HasDerivAt P (-I • (corrGen H (PhiOn (Icc 0 1) H) K ε (s + ε * τ) * P τ)) τ) →
        ‖P (1 / 2) - evol (H s) 1‖ ≤ C * ε ^ (K + 1) := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hΦsm := contDiffOn_PhiOn_Icc_finite H hH hw hwidth K hsm
  obtain ⟨CH, hCH⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hsm.continuousOn_iteratedDerivWithin le_rfl hD)
  have hΦb : ∀ n, ∃ C : ℝ, n ∈ Finset.Icc 1 K → ∀ y ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (K - n + 1) (PhiOn (Icc 0 1) H n) (Icc 0 1) y‖ ≤ C := by
    intro n
    by_cases hn : n ∈ Finset.Icc 1 K
    · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((hΦsm n hn).continuousOn_iteratedDerivWithin le_rfl hD)
      exact ⟨C, fun _ ↦ hC⟩
    · exact ⟨0, fun h ↦ absurd h hn⟩
  choose CΦ hCΦ using hΦb
  have hMb : ∀ m, ∃ Mm : ℝ, m ≤ K → ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2),
      ‖uCoeffOn (Icc 0 1) H (PhiOn (Icc 0 1) H) m p.1 p.2‖ ≤ Mm := by
    intro m
    by_cases hm : m ≤ K
    · have hHm : ContDiffOn ℝ (m : WithTop ℕ∞) H (Icc 0 1) :=
        hsm.of_le (by exact_mod_cast (show m ≤ K + 1 by omega))
      have hΦm : ∀ l ∈ Finset.Icc 1 m,
          ContDiffOn ℝ ((m - l : ℕ) : WithTop ℕ∞) (PhiOn (Icc 0 1) H l) (Icc 0 1) := by
        intro l hl
        have hl' := Finset.mem_Icc.mp hl
        exact (hΦsm l (Finset.mem_Icc.mpr ⟨hl'.1, by omega⟩)).of_le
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
  refine ⟨cellHubC K B (CH + ∑ n ∈ Finset.Icc 1 K, CΦ n), ?_⟩
  intro s hs ε hε0 hε1 hcell P hPc hP0 hP
  exact one_cell_of_cell_expansion hH hsm hΦsm hB0
    (fun m hm1 hmK τ hτ ↦ (hM m hmK (s, τ) (Set.mk_mem_prod hs hτ)).trans
      (le_sum_range_succ_of_nonneg (fun m _ hm ↦ hM0 m hm) hm1 hmK)) hCH (fun n hn ↦ hCΦ n hn)
    (fun q hq _ ↦ cellCoeffOn_PhiOn_eq_zero H hH hw hwidth q hq s hs) hε0 hε1 hs hcell hPc hP0 hP

/-! ## Theorem `vals` (1) from the hub -/

/-- **Theorem `vals` (1), the one-cell estimate, dimension-free, from the cell expansion.** Same statement as
`samples_one_cell_dimfree_op`. The true cell is `cell_expansion_on` with `Φ = 0` (`A = R = b`), the sample is
`sample_cell_expansion` (`A = gammaSumBound w b K`, `R = 0`), and the two Dyson polynomials coincide through
order `K` (`sampCoeff_truncGammaOn`). -/
theorem samples_one_cell_dimfree_op_of_hub (K : ℕ) {w b : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hb0 : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero d] (H : ℝ → Matrix (Fin d) (Fin d) ℂ),
      (∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) → (∀ s ∈ Icc (0 : ℝ) 1, ‖adL (H s)‖ ≤ w) →
      ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1) →
      (∀ j, 1 ≤ j → j ≤ K + 1 → ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin j H (Icc 0 1) y‖ ≤ b) →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      (∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), s + ε * τ ∈ Icc (0 : ℝ) 1) →
      ∀ P : ℝ → Matrix (Fin d) (Fin d) ℂ, ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2)) →
        P (-1 / 2) = 1 →
        (∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt P (-I • (H (s + ε * τ) * P τ)) τ) →
        ‖evol (H s + ∑ n ∈ Finset.Icc 1 K, (ε ^ n) • gammaOn (Icc 0 1) H n s) 1 - P (1 / 2)‖ ≤
          C * ε ^ (K + 1) := by
  set S := gammaSumBound w b K with hS
  have hS0 : 0 ≤ S := gammaSumBound_nonneg hw0 hb0 K
  refine ⟨cellHubC K S 0 + cellHubC K b b,
    add_nonneg (cellHubC_nonneg K hS0 le_rfl) (cellHubC_nonneg K hb0 hb0), ?_⟩
  intro d _ H hH hwidth hsm hb s hs ε hε hεhalf hcell P hPc hP0 hP
  have hHs := hH s hs
  have hX : ‖adL (H s)‖ ≤ w := hwidth s hs
  have hunit : IsUnit (cellAvgL (H s)) := isUnit_cellAvgL_of_norm_adL (hX.trans_lt hw)
  -- the true cell, from the hub
  have hA := cell_expansion_on (Φ := 0) (s := s) hH hsm (fun n _ ↦ contDiffOn_const) hb0
    (fun m hm1 hmK τ hτ ↦ (norm_uCoeffOn_zero_le hHs m hτ).trans (hb m hm1 (by omega) s hs))
    (CH := b) (CΦ := fun _ ↦ 0) (fun y hy ↦ hb (K + 1) (by omega) le_rfl y hy)
    (fun n _ y _ ↦ by rw [Pi.zero_apply, iteratedDerivWithin_zero_fun', norm_zero])
    hε.le hεhalf hs hcell hPc hP0 (fun τ hτ ↦ by rw [corrGen_zero_family]; exact hP τ hτ)
  simp only [Finset.sum_const_zero, add_zero] at hA
  -- the sample, from the hub
  set γt := truncGammaOn (Icc 0 1) H (K + 1) s with hγt
  have hγb : ∑ l ∈ Finset.range (K + 1), ‖gammaOn (Icc 0 1) H l s‖ ≤ S :=
    norm_gammaOn_le hHs hw0 hw hb0 hX K fun m hm1 hm2 ↦ hb m hm1 (by omega) s hs
  have hγA : ∀ m, 1 ≤ m → m ≤ K → ‖γt m‖ ≤ S := fun m _ hmK ↦ by
    rw [hγt, truncGammaOn, if_pos (by omega)]
    exact (Finset.single_le_sum (f := fun l ↦ ‖gammaOn (Icc 0 1) H l s‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_range.mpr (by omega : m < K + 1))).trans hγb
  have hY := sample_cell_expansion (γ := γt) hHs hS0 hγA hε.le hεhalf
  have hXs : ∑ n ∈ Finset.Icc 1 K, (ε ^ n) • γt n =
      ∑ n ∈ Finset.Icc 1 K, (ε ^ n) • gammaOn (Icc 0 1) H n s :=
    Finset.sum_congr rfl fun n hn ↦ by
      rw [hγt, truncGammaOn, if_pos (by have := (Finset.mem_Icc.mp hn).2; omega)]
  rw [hXs] at hY
  have hcoef : ∑ q ∈ Finset.range (K + 1), (ε ^ q) • sampCoeff (H s) γt q =
      ∑ q ∈ Finset.range (K + 1), (ε ^ q) • cellCoeffOn (Icc 0 1) H 0 q s := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq' := Finset.mem_range.mp hq
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · simp [sampCoeff, dysonG_zero, cellCoeffOn, dysonOn]
    · rw [sampCoeff_truncGammaOn (Icc 0 1) H hunit K q hq0 (by omega)]
  rw [hcoef] at hY
  set Xs : Matrix (Fin d) (Fin d) ℂ := ∑ n ∈ Finset.Icc 1 K, (ε ^ n) • gammaOn (Icc 0 1) H n s with hXs'
  set Q : ℝ → Matrix (Fin d) (Fin d) ℂ := fun τ ↦ evol (H s + Xs) (τ + 1 / 2) with hQ
  have hdiff : evol (H s + Xs) 1 - P (1 / 2) =
      evol (H s) (1 / 2) * (interPict (H s) Q (1 / 2) - interPict (H s) P (1 / 2)) *
        evol (H s) (1 / 2) := by
    have h1 := cellProp_sub_evol (H s) Q
    have h2 := cellProp_sub_evol (H s) P
    have hQh : Q (1 / 2) = evol (H s + Xs) 1 := by simp only [hQ]; norm_num
    rw [hQh] at h1
    calc evol (H s + Xs) 1 - P (1 / 2) =
        (evol (H s + Xs) 1 - evol (H s) 1) - (P (1 / 2) - evol (H s) 1) := by abel
      _ = _ := by rw [h1, h2]; noncomm_ring
  rw [hdiff, norm_evol_mul_mul_evol hHs hHs]
  calc ‖interPict (H s) Q (1 / 2) - interPict (H s) P (1 / 2)‖
      ≤ ‖interPict (H s) Q (1 / 2) -
            ∑ q ∈ Finset.range (K + 1), (ε ^ q) • cellCoeffOn (Icc 0 1) H 0 q s‖ +
        ‖interPict (H s) P (1 / 2) -
            ∑ q ∈ Finset.range (K + 1), (ε ^ q) • cellCoeffOn (Icc 0 1) H 0 q s‖ := by
        rw [← norm_neg (interPict (H s) P (1 / 2) - _)]
        exact (norm_add_le _ _).trans_eq' (by abel_nf)
    _ ≤ cellHubC K S 0 * ε ^ (K + 1) + cellHubC K b b * ε ^ (K + 1) := add_le_add hY hA
    _ = (cellHubC K S 0 + cellHubC K b b) * ε ^ (K + 1) := by ring

/-- **Theorem `vals` (1), eigenvalue form, from the cell expansion.** Same statement as
`samples_one_cell_dimfree`. -/
theorem samples_one_cell_dimfree_of_hub (K : ℕ) {w b : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) (hb0 : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero d] (H : ℝ → Matrix (Fin d) (Fin d) ℂ)
      (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian),
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w) →
      ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1) →
      (∀ j, 1 ≤ j → j ≤ K + 1 → ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin j H (Icc 0 1) y‖ ≤ b) →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      (∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), s + ε * τ ∈ Icc (0 : ℝ) 1) →
      ∀ P : ℝ → Matrix (Fin d) (Fin d) ℂ, ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2)) →
        P (-1 / 2) = 1 →
        (∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt P (-I • (H (s + ε * τ) * P τ)) τ) →
        ‖evol (H s + ∑ n ∈ Finset.Icc 1 K, (ε ^ n) • gammaOn (Icc 0 1) H n s) 1 - P (1 / 2)‖ ≤
          C * ε ^ (K + 1) := by
  obtain ⟨C, hC0, hC⟩ := samples_one_cell_dimfree_op_of_hub K hw0 hw hb0
  exact ⟨C, hC0, fun d _ H hH hwidth ↦ hC d H hH fun s hs ↦
    norm_adL_le_of_eigenvalues (hH s hs) hw0 (hwidth s hs)⟩

/-! ## Lemma `loc` from the hub -/

/-- **The forward cell on an interval `[lo, hi]` as an instance of the cell expansion.** -/
theorem cell_expansion_on_I {lo hi : ℝ} (hlh : lo < hi) {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} {s : ℝ}
    (hH : ∀ t ∈ Icc lo hi, (H t).IsHermitian)
    {K : ℕ} (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc lo hi))
    (hΦsm : ∀ n ∈ Finset.Icc 1 K, ContDiffOn ℝ ((K - n + 1 : ℕ) : WithTop ℕ∞) (Φ n) (Icc lo hi))
    {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ m, 1 ≤ m → m ≤ K → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖uCoeffOn (Icc lo hi) H Φ m s τ‖ ≤ A)
    {CH : ℝ} {CΦ : ℕ → ℝ}
    (hCH : ∀ y ∈ Icc lo hi, ‖iteratedDerivWithin (K + 1) H (Icc lo hi) y‖ ≤ CH)
    (hCΦ : ∀ n ∈ Finset.Icc 1 K, ∀ y ∈ Icc lo hi,
      ‖iteratedDerivWithin (K - n + 1) (Φ n) (Icc lo hi) y‖ ≤ CΦ n)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hs : s ∈ Icc lo hi)
    (hcell : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), s + ε * τ ∈ Icc lo hi)
    {P : ℝ → 𝕄} (hPc : ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2))) (hP0 : P (-1 / 2) = 1)
    (hP : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt P (-I • (corrGen H Φ K ε (s + ε * τ) * P τ)) τ) :
    ‖interPict (H s) P (1 / 2) -
        ∑ q ∈ Finset.range (K + 1), (ε ^ q) • cellCoeffOn (Icc lo hi) H Φ q s‖ ≤
      cellHubC K A (CH + ∑ n ∈ Finset.Icc 1 K, CΦ n) * ε ^ (K + 1) := by
  have hlo : lo ∈ Icc lo hi := left_mem_Icc.mpr hlh.le
  have hCH0 : 0 ≤ CH := (norm_nonneg _).trans (hCH lo hlo)
  have hC₀0 : 0 ≤ CH + ∑ n ∈ Finset.Icc 1 K, CΦ n := add_nonneg hCH0 (Finset.sum_nonneg fun n hn ↦
    (norm_nonneg _).trans (hCΦ n hn lo hlo))
  have hX : ContinuousOn (fun τ ↦ corrGen H Φ K ε (s + ε * τ) - H s)
      (Icc (-1 / 2 : ℝ) (1 / 2)) :=
    ((continuousOn_corrGen_finite hsm.continuousOn K
      (fun n hn ↦ (hΦsm n hn).continuousOn) ε).comp
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      fun τ hτ ↦ hcell τ hτ).sub continuousOn_const
  have hu : ContinuousOn (fun τ ↦ interGen H Φ K ε s τ) (Icc (-1 / 2 : ℝ) (1 / 2)) :=
    ((((continuous_evol' (H s)).comp continuous_neg).continuousOn.mul hX).mul
      (continuous_evol' (H s)).continuousOn)
  exact cell_expansion K (g := fun m τ ↦ uCoeffOn (Icc lo hi) H Φ m s τ)
    (fun m ↦ continuous_uCoeffOn _ H Φ m s) hA0 hC₀0 hA hε0 hε hu
    (fun τ hτ ↦ by
      change ‖interGen H Φ K ε s τ -
        ∑ m ∈ Finset.range K, (ε ^ (m + 1)) • uCoeffOn (Icc lo hi) H Φ (m + 1) s τ‖ ≤ _
      rw [norm_interGen_sub_eq_on (Icc lo hi) H Φ K ε s τ (hH s hs)]
      exact (norm_corrGen_remainder_within_le_finite_I hlh K hsm hΦsm hCH hCΦ hε0
        (abs_le.mpr ⟨by linarith [hτ.1], hτ.2⟩) hs (hcell τ hτ)))
    (continuousOn_interPict _ hPc) (interPict_start _ hP0)
    (fun τ hτ ↦ hasDerivAt_interPict (G := H s) (K := fun τ ↦ corrGen H Φ K ε (s + ε * τ)) (hP τ hτ))

/-- **Lemma `cell` on an interval from the cell expansion** (vanishing cell coefficients). -/
theorem one_cell_of_cell_expansion_I {lo hi : ℝ} (hlh : lo < hi) {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} {s : ℝ}
    (hH : ∀ t ∈ Icc lo hi, (H t).IsHermitian)
    {K : ℕ} (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc lo hi))
    (hΦsm : ∀ n ∈ Finset.Icc 1 K, ContDiffOn ℝ ((K - n + 1 : ℕ) : WithTop ℕ∞) (Φ n) (Icc lo hi))
    {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ m, 1 ≤ m → m ≤ K → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖uCoeffOn (Icc lo hi) H Φ m s τ‖ ≤ A)
    {CH : ℝ} {CΦ : ℕ → ℝ}
    (hCH : ∀ y ∈ Icc lo hi, ‖iteratedDerivWithin (K + 1) H (Icc lo hi) y‖ ≤ CH)
    (hCΦ : ∀ n ∈ Finset.Icc 1 K, ∀ y ∈ Icc lo hi,
      ‖iteratedDerivWithin (K - n + 1) (Φ n) (Icc lo hi) y‖ ≤ CΦ n)
    (hvan : ∀ q, 1 ≤ q → q ≤ K → cellCoeffOn (Icc lo hi) H Φ q s = 0)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hs : s ∈ Icc lo hi)
    (hcell : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), s + ε * τ ∈ Icc lo hi)
    {P : ℝ → 𝕄} (hPc : ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2))) (hP0 : P (-1 / 2) = 1)
    (hP : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt P (-I • (corrGen H Φ K ε (s + ε * τ) * P τ)) τ) :
    ‖P (1 / 2) - evol (H s) 1‖ ≤ cellHubC K A (CH + ∑ n ∈ Finset.Icc 1 K, CΦ n) * ε ^ (K + 1) := by
  have h := cell_expansion_on_I hlh hH hsm hΦsm hA0 hA hCH hCΦ hε0 hε hs hcell hPc hP0 hP
  have hsum : ∑ q ∈ Finset.range (K + 1), (ε ^ q) • cellCoeffOn (Icc lo hi) H Φ q s = 1 := by
    rw [Finset.sum_range_succ', Finset.sum_eq_zero fun q hq ↦ by
      rw [hvan (q + 1) (by omega) (by have := Finset.mem_range.mp hq; omega), smul_zero]]
    simp [cellCoeffOn, dysonOn_zero]
  rw [hsum] at h
  rw [cellProp_sub_evol, norm_evol_mul_mul_evol (hH s hs) (hH s hs)]
  exact h

/-- **Lemma `cell` with dimension-free constants on any interval, from the cell expansion.** Same statement
as `one_cell_uniform_dimfree_finite_I`. -/
theorem one_cell_uniform_dimfree_of_hub (K : ℕ) {w : ℝ} (hw : w < 2 * π) (hw0 : 0 ≤ w) {b : ℝ}
    (hb0 : 0 ≤ b) :
    ∃ C : ℝ, ∀ (lo hi : ℝ), lo < hi → ∀ (d : ℕ) [NeZero d] (H : ℝ → Matrix (Fin d) (Fin d) ℂ)
      (hH : ∀ s ∈ Icc lo hi, (H s).IsHermitian),
      (∀ s (hs : s ∈ Icc lo hi) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w) →
      ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc lo hi) →
      (∀ j, 1 ≤ j → j ≤ K + 1 → ∀ y ∈ Icc lo hi, ‖iteratedDerivWithin j H (Icc lo hi) y‖ ≤ b) →
      ∀ s ∈ Icc lo hi, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 2 →
        (∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), s + ε * τ ∈ Icc lo hi) →
        ∀ P : ℝ → Matrix (Fin d) (Fin d) ℂ, ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2)) →
          P (-1 / 2) = 1 →
          (∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
            HasDerivAt P (-I • (corrGen H (PhiOn (Icc lo hi) H) K ε (s + ε * τ) * P τ)) τ) →
          ‖P (1 / 2) - evol (H s) 1‖ ≤ C * ε ^ (K + 1) := by
  have hC := fun n k ↦ exists_bound_PhiOn_finite n k w b hw hb0
  choose Cφ hCφ0 hCφ using hC
  set CΦ : ℕ → ℝ := fun n ↦ Cφ n (K - n + 1) with hCΦdef
  set M : ℕ → ℝ := fun m ↦ (1 / 2) ^ m / m.factorial * b +
    ∑ l ∈ Finset.Icc 1 m, (1 / 2) ^ (m - l) / (m - l).factorial * Cφ l (m - l) with hMdef
  have hM0 : ∀ m, 0 ≤ M m := fun m ↦ by
    rw [hMdef]
    have : 0 ≤ ∑ l ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ (m - l) / (m - l).factorial * Cφ l (m - l) :=
      Finset.sum_nonneg fun l _ ↦ by have := hCφ0 l (m - l); positivity
    positivity
  set B : ℝ := ∑ m ∈ Finset.range K, M (m + 1) with hBdef
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun m _ ↦ hM0 (m + 1)
  refine ⟨cellHubC K B (b + ∑ n ∈ Finset.Icc 1 K, CΦ n), ?_⟩
  intro lo hi hlh d _ H hH hwidth hsm hb s hs ε hε0 hε1 hcell P hPc hP0 hP
  have hD : UniqueDiffOn ℝ (Icc lo hi) := uniqueDiffOn_Icc hlh
  have hwD : ∀ x ∈ Icc lo hi, ‖adL (H x)‖ ≤ w := fun x hx ↦
    norm_adL_le_of_eigenvalues (hH x hx) hw0 (hwidth x hx)
  have hΦsm := contDiffOn_PhiOn_Icc_finite_I hlh H hH hw hwidth K hsm
  have hΦb : ∀ n k, ∀ y ∈ Icc lo hi, n + k ≤ K + 1 →
      ‖iteratedDerivWithin k (PhiOn (Icc lo hi) H n) (Icc lo hi) y‖ ≤ Cφ n k := fun n k y hy hnk ↦
    hCφ n k d (Icc lo hi) hD H (hsm.of_le (natCast_le_natCast (by omega))) hwD y hy
      fun j hj1 hj ↦ hb j hj1 (by omega) y hy
  have hM : ∀ m, 1 ≤ m → m ≤ K → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      ‖uCoeffOn (Icc lo hi) H (PhiOn (Icc lo hi) H) m s τ‖ ≤ M m := by
    intro m hm1 hmK τ hτ
    unfold uCoeffOn
    rw [norm_conjH (hH s hs)]
    exact norm_vCoeffOn_le H _ m s (abs_le.mpr ⟨by linarith [hτ.1], hτ.2⟩)
      (hb m hm1 (by omega) s hs)
      (fun l hl ↦ hΦb l (m - l) s hs (by have := Finset.mem_Icc.mp hl; omega))
  exact one_cell_of_cell_expansion_I hlh hH hsm hΦsm hB0
    (fun m hm1 hmK τ hτ ↦ (hM m hm1 hmK τ hτ).trans
      (le_sum_range_succ_of_nonneg (fun m _ _ ↦ hM0 m) hm1 hmK))
    (CH := b) (fun y hy ↦ hb (K + 1) (by omega) le_rfl y hy)
    (CΦ := CΦ) (fun n hn y hy ↦ hΦb n (K - n + 1) y hy (by have := Finset.mem_Icc.mp hn; omega))
    (fun q hq _ ↦ cellCoeffOn_PhiOn_eq_zero H hH hw hwidth q hq s hs) hε0 hε1 hs hcell hPc hP0 hP

/-- The regularization of a constant `c(w, b)`: sum over the width grid and integer derivative bounds. -/
def regMono (c : ℝ → ℝ → ℝ) (w b : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (widthIdx w + 1), ∑ k ∈ Finset.range (⌈b⌉₊ + 1), c (widthGrid i) (k : ℝ)

theorem regMono_nonneg {c : ℝ → ℝ → ℝ} (hc : ∀ w b, 0 ≤ c w b) (w b : ℝ) : 0 ≤ regMono c w b :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hc _ _

theorem regMono_mono {c : ℝ → ℝ → ℝ} (hc : ∀ w b, 0 ≤ c w b) {w w' b b' : ℝ} (hw : w ≤ w')
    (hw' : w' < 2 * π) (hb : b ≤ b') : regMono c w b ≤ regMono c w' b' := by
  unfold regMono
  calc ∑ i ∈ Finset.range (widthIdx w + 1), ∑ k ∈ Finset.range (⌈b⌉₊ + 1), c (widthGrid i) (k : ℝ)
      ≤ ∑ i ∈ Finset.range (widthIdx w' + 1), ∑ k ∈ Finset.range (⌈b⌉₊ + 1), c (widthGrid i) (k : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.mpr (Nat.add_le_add_right (widthIdx_mono hw hw') 1))
          fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hc _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.mpr (Nat.add_le_add_right (Nat.ceil_mono hb) 1))
          fun _ _ _ ↦ hc _ _

theorem le_regMono {c : ℝ → ℝ → ℝ} (hc : ∀ w b, 0 ≤ c w b) (w b : ℝ) :
    c (widthGrid (widthIdx w)) (⌈b⌉₊ : ℝ) ≤ regMono c w b := by
  unfold regMono
  refine le_trans ?_ (Finset.single_le_sum (f := fun i ↦ ∑ k ∈ Finset.range (⌈b⌉₊ + 1),
    c (widthGrid i) (k : ℝ)) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hc _ _)
    (Finset.self_mem_range_succ (widthIdx w)))
  exact Finset.single_le_sum (f := fun k : ℕ ↦ c (widthGrid (widthIdx w)) (k : ℝ))
    (fun _ _ ↦ hc _ _) (Finset.self_mem_range_succ _)

/-- `regMono c` along the line `(2πt/(t+1), t)`. -/
def regLine (c : ℝ → ℝ → ℝ) (t : ℝ) : ℝ := regMono c (locWidthOf t) (max t 0)

theorem regLine_mono {c : ℝ → ℝ → ℝ} (hc : ∀ w b, 0 ≤ c w b) : Monotone (regLine c) := fun _ t h ↦
  regMono_mono hc (locWidthOf_mono h) (locWidthOf_lt t) (max_le_max h le_rfl)

/-- **The continuous nondecreasing regularization** `regC c w b = ∫_t^{t+1} regLine c`,
`t = max (w/(2π - w)) b`. -/
def regC (c : ℝ → ℝ → ℝ) (w b : ℝ) : ℝ := smoothUp (regLine c) (max (w / (2 * π - w)) b)

theorem regC_nonneg {c : ℝ → ℝ → ℝ} (hc : ∀ w b, 0 ≤ c w b) (w b : ℝ) : 0 ≤ regC c w b :=
  (regMono_nonneg hc _ _).trans (le_smoothUp (regLine_mono hc) _)

theorem continuousOn_regC {c : ℝ → ℝ → ℝ} (hc : ∀ w b, 0 ≤ c w b) :
    ContinuousOn (fun p : ℝ × ℝ ↦ regC c p.1 p.2) (Ico 0 (2 * π) ×ˢ Ici 0) := by
  unfold regC
  refine (continuous_smoothUp (regLine_mono hc)).comp_continuousOn ?_
  refine continuous_max.comp_continuousOn (ContinuousOn.prodMk ?_ continuousOn_snd)
  refine continuousOn_fst.div (continuousOn_const.sub continuousOn_fst) ?_
  intro p hp
  have := (mem_prod.mp hp).1.2
  linarith

theorem regC_mono {c : ℝ → ℝ → ℝ} (hc : ∀ w b, 0 ≤ c w b) {w w' b b' : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ w')
    (hw' : w' < 2 * π) (hb : b ≤ b') : regC c w b ≤ regC c w' b' := by
  unfold regC
  refine smoothUp_mono (regLine_mono hc) (max_le_max ?_ hb)
  have h1 : 0 < 2 * π - w' := by linarith
  have h2 : 0 < 2 * π - w := by linarith
  rw [div_le_div_iff₀ h2 h1]
  nlinarith

theorem grid_le_regC {c : ℝ → ℝ → ℝ} (hc : ∀ w b, 0 ≤ c w b) {w b : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hb0 : 0 ≤ b) : c (widthGrid (widthIdx w)) (⌈b⌉₊ : ℝ) ≤ regC c w b := by
  set t := max (w / (2 * π - w)) b with ht
  have ht0 : 0 ≤ t := hb0.trans (le_max_right _ _)
  have hwt : w ≤ locWidthOf t := by
    calc w = locWidthOf (w / (2 * π - w)) := (locWidthOf_inv hw0 hw).symm
      _ ≤ locWidthOf t := locWidthOf_mono (le_max_left _ _)
  refine (le_regMono hc w b).trans (le_trans ?_ (le_smoothUp (regLine_mono hc) t))
  unfold regLine
  rw [max_eq_left ht0]
  exact regMono_mono hc hwt (locWidthOf_lt t) (le_max_right _ _)

/-- The constant of `one_cell_uniform_dimfree_of_hub` as a function of `(w, b)` (`0` off the domain). -/
def locConstHub (K : ℕ) (w b : ℝ) : ℝ :=
  if h : w < 2 * π ∧ 0 ≤ w ∧ 0 ≤ b then
    max (Classical.choose (one_cell_uniform_dimfree_of_hub K h.1 h.2.1 h.2.2)) 0
  else 0

theorem locConstHub_nonneg (K : ℕ) (w b : ℝ) : 0 ≤ locConstHub K w b := by
  unfold locConstHub
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

/-- **Lemma `loc`** (resonance.tex) **from the cell expansion.** Same statement as `lem_loc`, with the continuous
nondecreasing constant `C_K = regC (locConstHub K)` built from the hub-derived dimension-free cell bound. -/
theorem lem_loc_of_hub (K : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ regC (locConstHub K) p.1 p.2) (Ico 0 (2 * π) ×ˢ Ici 0) ∧
    (∀ w b, 0 ≤ regC (locConstHub K) w b) ∧
    (∀ {w w' b b' : ℝ}, 0 ≤ w → w ≤ w' → w' < 2 * π → b ≤ b' →
      regC (locConstHub K) w b ≤ regC (locConstHub K) w' b') ∧
    ∀ {w b : ℝ}, w < 2 * π → 0 ≤ w → 0 ≤ b →
    ∀ (lo hi : ℝ), lo < hi → ∀ (d : ℕ) [NeZero d] (H : ℝ → Matrix (Fin d) (Fin d) ℂ)
      (hH : ∀ s ∈ Icc lo hi, (H s).IsHermitian),
      (∀ s (hs : s ∈ Icc lo hi) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w) →
      ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc lo hi) →
      (∀ j, 1 ≤ j → j ≤ K + 1 → ∀ y ∈ Icc lo hi, ‖iteratedDerivWithin j H (Icc lo hi) y‖ ≤ b) →
      ∀ s ∈ Icc lo hi, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 2 →
        (∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), s + ε * τ ∈ Icc lo hi) →
        ∀ P : ℝ → Matrix (Fin d) (Fin d) ℂ, ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2)) →
          P (-1 / 2) = 1 →
          (∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
            HasDerivAt P (-I • (corrGen H (PhiOn (Icc lo hi) H) K ε (s + ε * τ) * P τ)) τ) →
          ‖P (1 / 2) - evol (H s) 1‖ ≤ regC (locConstHub K) w b * ε ^ (K + 1) := by
  have hc := locConstHub_nonneg K
  refine ⟨continuousOn_regC hc, regC_nonneg hc, fun hw0 hw hw' hb ↦ regC_mono hc hw0 hw hw' hb, ?_⟩
  intro w b hw hw0 hb0 lo hi hlh d _ H hH hwidth hsm hb s hs ε hε0 hε1 hcell P hPc hP0 hP
  have hwg := widthGrid_lt (widthIdx w)
  have hwg0 := widthGrid_nonneg (widthIdx w)
  have hbg : (0 : ℝ) ≤ (⌈b⌉₊ : ℝ) := Nat.cast_nonneg _
  have hspec := Classical.choose_spec (one_cell_uniform_dimfree_of_hub K hwg hwg0 hbg)
  have h := hspec lo hi hlh d H hH (fun s hs p q ↦ (hwidth s hs p q).trans (le_widthGrid_widthIdx hw)) hsm
    (fun j h1 h2 y hy ↦ (hb j h1 h2 y hy).trans (Nat.le_ceil _)) s hs ε hε0 hε1 hcell P hPc hP0 hP
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hε0 _))
  refine le_trans ?_ (grid_le_regC hc hw0 hw hb0)
  unfold locConstHub
  rw [dif_pos ⟨hwg, hwg0, hbg⟩]
  exact le_max_left _ _

end RoundedClocksExt
