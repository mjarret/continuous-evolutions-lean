/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersEndFactors

/-!
# Theorem `all` under the note's finite regularity `H ∈ C^{K+1}([0, 1])`

The analytic theorems of `AllOrdersIntervalAnalytic` and `AllOrdersEndFactors` (Lemma `cell`, the
global `C_K/T^K` bounds, the end factors) assume `H ∈ C^∞([0, 1])`. Theorem `all` of
`analysis/higher-order/allorders.tex` assumes, for each fixed `K`, only `H ∈ C^{K+1}([0, 1])`, and
`all_orders_interval_finite` already gives `Φₙ ∈ C^{K+1-n}([0, 1])` for `n ≤ K` in that class. This
file re-proves the analytic package in the finite class, by the same proofs with the regularity
bookkeeping made explicit:

* `norm_taylor_remainder_within_le_finite`: the crude Taylor remainder of order `n` for
  `f ∈ C^{n+1}([0, 1])`;
* `norm_corrGen_remainder_within_le_finite`: the remainder of the corrected generator for
  `H ∈ C^{K+1}`, `Φₙ ∈ C^{K+1-n}`;
* `continuousOn_uCoeffOn_prod_finite`: joint continuity of `uₘ` for `H ∈ C^m`, `Φ_l ∈ C^{m-l}`;
* `one_cell_on_finite`, `one_cell_uniform_on_finite`: Lemma `cell` and its uniform form;
* `global_of_cells_on_finite`, `all_orders_global_on_finite`, `all_orders_global_halfstep_on_finite`,
  `end_factors_sub_one_le_finite`: the global clauses of Theorem `all`;
* `thm_all_finite`: Theorem `all` bundled, for every `K` and every `H ∈ C^{K+1}([0, 1])` Hermitian of
  width `< 2π` on `[0, 1]`: regularity `Φₙ ∈ C^{K+1-n}`, Hermiticity, the cell condition at all
  orders through `K`, formal uniqueness, the two global bounds and the end-factor bounds.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## Taylor's formula with derivatives within `[0, 1]`, finite regularity -/

/-- **Crude Taylor remainder of order `n`, derivatives within `[0, 1]`, for `f ∈ C^{n+1}([0, 1])`.** -/
theorem norm_taylor_remainder_within_le_finite {f : ℝ → 𝕄} :
    ∀ (n : ℕ), ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f (Icc 0 1) → ∀ {C : ℝ},
      (∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin (n + 1) f (Icc 0 1) y‖ ≤ C) →
      ∀ a ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1,
        ‖f x - ∑ k ∈ Finset.range (n + 1),
          ((x - a) ^ k / k.factorial : ℝ) • iteratedDerivWithin k f (Icc 0 1) a‖
          ≤ C * |x - a| ^ (n + 1) := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  intro n
  induction n generalizing f with
  | zero =>
    intro hf C hC a ha x hx
    simp only [zero_add, Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, one_smul, iteratedDerivWithin_zero, pow_one]
    have hsub := Set.uIcc_subset_Icc ha hx
    have hdiff : DifferentiableOn ℝ f (Icc 0 1) := hf.differentiableOn (by simp)
    have h := (convex_uIcc a x).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := derivWithin f (Icc 0 1)) (C := C)
      (fun t ht ↦ (hdiff t (hsub ht)).hasDerivWithinAt.mono hsub)
      (fun t ht ↦ by
        have := hC t (hsub ht)
        rwa [iteratedDerivWithin_one] at this)
      Set.left_mem_uIcc Set.right_mem_uIcc
    simpa only [Real.norm_eq_abs] using h
  | succ n ih =>
    intro hf C hC a ha x hx
    have hf2 : ContDiffOn ℝ (((n + 1 : ℕ) : WithTop ℕ∞) + 1) f (Icc 0 1) := by
      exact_mod_cast hf
    have hdiff : DifferentiableOn ℝ f (Icc 0 1) := ((contDiffOn_succ_iff_derivWithin hD).1 hf2).1
    have hf' : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (derivWithin f (Icc 0 1)) (Icc 0 1) :=
      ((contDiffOn_succ_iff_derivWithin hD).1 hf2).2.2
    have hC' : ∀ y ∈ Icc (0 : ℝ) 1,
        ‖iteratedDerivWithin (n + 1) (derivWithin f (Icc 0 1)) (Icc 0 1) y‖ ≤ C := fun y hy ↦ by
      rw [← iteratedDerivWithin_succ']; exact hC y hy
    set R : ℝ → 𝕄 := fun x ↦ f x - (∑ j ∈ Finset.range (n + 1),
      ((x - a) ^ (j + 1) / (j + 1).factorial : ℝ) • iteratedDerivWithin (j + 1) f (Icc 0 1) a + f a)
      with hRdef
    have hRx : ∀ x, f x - ∑ k ∈ Finset.range (n + 1 + 1),
        ((x - a) ^ k / k.factorial : ℝ) • iteratedDerivWithin k f (Icc 0 1) a = R x := by
      intro x
      simp only [hRdef, Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one,
        div_one, one_smul, iteratedDerivWithin_zero]
    have hsum : ∀ t, HasDerivAt (fun x ↦ ∑ j ∈ Finset.range (n + 1),
        ((x - a) ^ (j + 1) / (j + 1).factorial : ℝ) • iteratedDerivWithin (j + 1) f (Icc 0 1) a)
        (∑ j ∈ Finset.range (n + 1),
          ((t - a) ^ j / j.factorial : ℝ) • iteratedDerivWithin (j + 1) f (Icc 0 1) a)
        t := fun t ↦ by
      have h := HasDerivAt.sum (u := Finset.range (n + 1))
        (A := fun j x ↦ ((x - a) ^ (j + 1) / (j + 1).factorial : ℝ) •
          iteratedDerivWithin (j + 1) f (Icc 0 1) a)
        (A' := fun j ↦ ((t - a) ^ j / j.factorial : ℝ) • iteratedDerivWithin (j + 1) f (Icc 0 1) a)
        (fun j _ ↦ hasDerivAt_taylor_term a _ j t)
      convert h using 1
      funext x
      simp only [Finset.sum_apply]
    have hR' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt R (derivWithin f (Icc 0 1) t -
        ∑ j ∈ Finset.range (n + 1),
          ((t - a) ^ j / j.factorial : ℝ) • iteratedDerivWithin (j + 1) f (Icc 0 1) a)
        (Icc 0 1) t := fun t ht ↦
      (hdiff t ht).hasDerivWithinAt.sub ((hsum t).add_const (f a)).hasDerivWithinAt
    have hRa : R a = 0 := by
      simp only [hRdef, sub_self, zero_pow (Nat.succ_ne_zero _), zero_div, zero_smul,
        Finset.sum_const_zero, zero_add]
    have hsub := Set.uIcc_subset_Icc ha hx
    have hbound : ∀ t ∈ uIcc a x, ‖derivWithin f (Icc 0 1) t - ∑ j ∈ Finset.range (n + 1),
        ((t - a) ^ j / j.factorial : ℝ) • iteratedDerivWithin (j + 1) f (Icc 0 1) a‖ ≤
          C * |x - a| ^ (n + 1) := by
      intro t ht
      have h := ih hf' hC' a ha t (hsub ht)
      simp_rw [← iteratedDerivWithin_succ'] at h
      refine h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
        (Set.abs_sub_left_of_mem_uIcc ht) _) ?_)
      exact (norm_nonneg _).trans (hC 0 (by norm_num))
    have h := (convex_uIcc a x).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := R) (C := C * |x - a| ^ (n + 1)) (fun t ht ↦ (hR' t (hsub ht)).mono hsub) hbound
      Set.left_mem_uIcc Set.right_mem_uIcc
    rw [hRa, sub_zero, Real.norm_eq_abs] at h
    rw [hRx]
    refine h.trans_eq ?_
    ring

/-- **The remainder of the corrected generator on `[0, 1]`, finite regularity:** `H ∈ C^{K+1}`,
`Φₙ ∈ C^{K+1-n}` for `1 ≤ n ≤ K`. -/
theorem norm_corrGen_remainder_within_le_finite {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} (K : ℕ)
    (hH : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1))
    (hΦ : ∀ n ∈ Finset.Icc 1 K, ContDiffOn ℝ ((K - n + 1 : ℕ) : WithTop ℕ∞) (Φ n) (Icc 0 1))
    {CH : ℝ} {CΦ : ℕ → ℝ}
    (hCH : ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin (K + 1) H (Icc 0 1) y‖ ≤ CH)
    (hCΦ : ∀ n ∈ Finset.Icc 1 K, ∀ y ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (K - n + 1) (Φ n) (Icc 0 1) y‖ ≤ CΦ n)
    {ε s τ : ℝ} (hε0 : 0 ≤ ε) (hτ : |τ| ≤ 1 / 2) (hs : s ∈ Icc (0 : ℝ) 1)
    (hx : s + ε * τ ∈ Icc (0 : ℝ) 1) :
    ‖corrGen H Φ K ε (s + ε * τ) -
      (H s + ∑ m ∈ Finset.Icc 1 K, (ε ^ m) • vCoeffOn (Icc 0 1) H Φ m s τ)‖ ≤
      (CH + ∑ n ∈ Finset.Icc 1 K, CΦ n) * ε ^ (K + 1) := by
  have hx' : s + ε * τ - s = ε * τ := add_sub_cancel_left s (ε * τ)
  have hετ : |ε * τ| ≤ ε := by
    rw [abs_mul, abs_of_nonneg hε0]
    nlinarith [abs_nonneg τ]
  have hετ0 : 0 ≤ |ε * τ| := abs_nonneg _
  have h1 := norm_taylor_remainder_within_le_finite K hH hCH s hs (s + ε * τ) hx
  rw [hx'] at h1
  have h2 : ∀ n ∈ Finset.Icc 1 K, ‖Φ n (s + ε * τ) - ∑ k ∈ Finset.range (K - n + 1),
      ((ε * τ) ^ k / k.factorial : ℝ) • iteratedDerivWithin k (Φ n) (Icc 0 1) s‖ ≤
        CΦ n * |ε * τ| ^ (K - n + 1) := fun n hn ↦ by
    have := norm_taylor_remainder_within_le_finite (K - n) (hΦ n hn) (hCΦ n hn) s hs (s + ε * τ) hx
    rwa [hx'] at this
  rw [← taylor_poly_eq_vCoeffOn (Icc 0 1) H Φ K ε s τ]
  have hdec : corrGen H Φ K ε (s + ε * τ) -
      ((∑ k ∈ Finset.range (K + 1),
        ((ε * τ) ^ k / k.factorial : ℝ) • iteratedDerivWithin k H (Icc 0 1) s) +
        ∑ n ∈ Finset.Icc 1 K, (ε ^ n) • ∑ k ∈ Finset.range (K - n + 1),
          ((ε * τ) ^ k / k.factorial : ℝ) • iteratedDerivWithin k (Φ n) (Icc 0 1) s) =
      (H (s + ε * τ) - ∑ k ∈ Finset.range (K + 1),
        ((ε * τ) ^ k / k.factorial : ℝ) • iteratedDerivWithin k H (Icc 0 1) s) +
      ∑ n ∈ Finset.Icc 1 K, (ε ^ n) • (Φ n (s + ε * τ) - ∑ k ∈ Finset.range (K - n + 1),
        ((ε * τ) ^ k / k.factorial : ℝ) • iteratedDerivWithin k (Φ n) (Icc 0 1) s) := by
    unfold corrGen
    simp only [smul_sub, Finset.sum_sub_distrib]
    abel
  rw [hdec]
  have hCH0 : 0 ≤ CH := (norm_nonneg _).trans (hCH 0 (by norm_num))
  have hεK : |ε * τ| ^ (K + 1) ≤ ε ^ (K + 1) := pow_le_pow_left₀ hετ0 hετ _
  have hterm : ∀ n ∈ Finset.Icc 1 K, ‖(ε ^ n) • (Φ n (s + ε * τ) -
      ∑ k ∈ Finset.range (K - n + 1),
        ((ε * τ) ^ k / k.factorial : ℝ) • iteratedDerivWithin k (Φ n) (Icc 0 1) s)‖
        ≤ CΦ n * ε ^ (K + 1) := by
    intro n hn
    have hnK := (Finset.mem_Icc.mp hn).2
    have hC0 : 0 ≤ CΦ n := (norm_nonneg _).trans (hCΦ n hn 0 (by norm_num))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hε0 n)]
    refine (mul_le_mul_of_nonneg_left (h2 n hn) (pow_nonneg hε0 n)).trans ?_
    have hpow : |ε * τ| ^ (K - n + 1) ≤ ε ^ (K - n + 1) := pow_le_pow_left₀ hετ0 hετ _
    calc ε ^ n * (CΦ n * |ε * τ| ^ (K - n + 1)) ≤ ε ^ n * (CΦ n * ε ^ (K - n + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hC0) (pow_nonneg hε0 n)
      _ = CΦ n * ε ^ (K + 1) := by
          rw [show K + 1 = n + (K - n + 1) by omega, pow_add]; ring
  calc ‖(H (s + ε * τ) - ∑ k ∈ Finset.range (K + 1),
        ((ε * τ) ^ k / k.factorial : ℝ) • iteratedDerivWithin k H (Icc 0 1) s) +
      ∑ n ∈ Finset.Icc 1 K, (ε ^ n) • (Φ n (s + ε * τ) - ∑ k ∈ Finset.range (K - n + 1),
        ((ε * τ) ^ k / k.factorial : ℝ) • iteratedDerivWithin k (Φ n) (Icc 0 1) s)‖
      ≤ CH * |ε * τ| ^ (K + 1) + ∑ n ∈ Finset.Icc 1 K, CΦ n * ε ^ (K + 1) :=
        (norm_add_le _ _).trans (add_le_add h1 ((norm_sum_le _ _).trans
          (Finset.sum_le_sum hterm)))
    _ ≤ CH * ε ^ (K + 1) + ∑ n ∈ Finset.Icc 1 K, CΦ n * ε ^ (K + 1) :=
        add_le_add (mul_le_mul_of_nonneg_left hεK hCH0) le_rfl
    _ = (CH + ∑ n ∈ Finset.Icc 1 K, CΦ n) * ε ^ (K + 1) := by
        rw [add_mul, Finset.sum_mul]

/-! ## Joint continuity of `uₘ`, finite regularity -/

/-- `(s, τ) ↦ uₘ(s, τ)` is continuous on `D × ℝ` for `H ∈ C^m(D)` and `Φ_l ∈ C^{m-l}(D)`, `1 ≤ l ≤ m`. -/
theorem continuousOn_uCoeffOn_prod_finite {D : Set ℝ} (hD : UniqueDiffOn ℝ D) {H : ℝ → 𝕄}
    {Φ : ℕ → ℝ → 𝕄} (m : ℕ) (hH : ContDiffOn ℝ (m : WithTop ℕ∞) H D)
    (hΦ : ∀ l ∈ Finset.Icc 1 m, ContDiffOn ℝ ((m - l : ℕ) : WithTop ℕ∞) (Φ l) D) :
    ContinuousOn (fun p : ℝ × ℝ ↦ uCoeffOn D H Φ m p.1 p.2) (D ×ˢ univ) := by
  have hev : Continuous (fun p : 𝕄 × ℝ ↦ evol p.1 p.2) :=
    (contDiff_evol_param' (E := 𝕄) contDiff_id contDiff_snd).continuous
  have hfst : MapsTo (fun p : ℝ × ℝ ↦ p.1) (D ×ˢ univ) D := fun p hp ↦ hp.1
  have hHc : ContinuousOn (fun p : ℝ × ℝ ↦ H p.1) (D ×ˢ univ) :=
    hH.continuousOn.comp continuousOn_fst hfst
  have hE1 : ContinuousOn (fun p : ℝ × ℝ ↦ evol (H p.1) (-p.2)) (D ×ˢ univ) :=
    hev.comp_continuousOn (hHc.prodMk (continuous_snd.neg).continuousOn)
  have hE2 : ContinuousOn (fun p : ℝ × ℝ ↦ evol (H p.1) p.2) (D ×ˢ univ) :=
    hev.comp_continuousOn (hHc.prodMk continuous_snd.continuousOn)
  have hv : ContinuousOn (fun p : ℝ × ℝ ↦ vCoeffOn D H Φ m p.1 p.2) (D ×ˢ univ) := by
    unfold vCoeffOn
    refine ContinuousOn.add (ContinuousOn.smul ?_ ?_)
      (continuousOn_finset_sum _ fun l hl ↦ ContinuousOn.smul ?_ ?_)
    · exact (Complex.continuous_ofReal.comp ((continuous_snd.pow m).div_const _)).continuousOn
    · exact (hH.continuousOn_iteratedDerivWithin le_rfl hD).comp continuousOn_fst hfst
    · exact (Complex.continuous_ofReal.comp
        ((continuous_snd.pow (m - l)).div_const _)).continuousOn
    · exact ((hΦ l hl).continuousOn_iteratedDerivWithin le_rfl hD).comp continuousOn_fst hfst
  unfold uCoeffOn conjH
  exact (hE1.mul hv).mul hE2

/-! ## Lemma `cell` on `[0, 1]`, finite regularity -/

/-- **Lemma `cell`, interaction picture, on `[0, 1]`, finite regularity.** -/
theorem one_cell_interaction_on_finite {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} {s : ℝ}
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, (H t).IsHermitian) (hΦ : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, (Φ l t).IsHermitian)
    {K : ℕ} (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1))
    (hΦsm : ∀ n ∈ Finset.Icc 1 K, ContDiffOn ℝ ((K - n + 1 : ℕ) : WithTop ℕ∞) (Φ n) (Icc 0 1))
    (hc : ∀ q, 1 ≤ q → q ≤ K → cellCoeffOn (Icc 0 1) H Φ q s = 0)
    {M : ℕ → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hM : ∀ m, 1 ≤ m → m ≤ K → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      ‖uCoeffOn (Icc 0 1) H Φ m s τ‖ ≤ M m)
    (hMB : ∑ m ∈ Finset.range K, M (m + 1) ≤ B) {CH : ℝ} {CΦ : ℕ → ℝ}
    (hCH : ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin (K + 1) H (Icc 0 1) y‖ ≤ CH)
    (hCΦ : ∀ n ∈ Finset.Icc 1 K, ∀ y ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (K - n + 1) (Φ n) (Icc 0 1) y‖ ≤ CΦ n)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (hcell : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), s + ε * τ ∈ Icc (0 : ℝ) 1)
    {U : ℝ → 𝕄} (hUc : ContinuousOn U (Icc (-1 / 2 : ℝ) (1 / 2))) (hU0 : U (-1 / 2) = 1)
    (hU : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt U (-I • (interGen H Φ K ε s τ * U τ)) τ) :
    ‖U (1 / 2) - 1‖ ≤ (CH + ∑ n ∈ Finset.Icc 1 K, CΦ n) * ε ^ (K + 1) +
      (Real.exp B - 1) * ε ^ (K + 1) / (1 - ε) := by
  refine one_cell_interaction_gen (g := fun m τ ↦ uCoeffOn (Icc 0 1) H Φ m s τ)
    (fun m ↦ continuous_uCoeffOn _ H Φ m s) (fun m τ ↦ uCoeffOn_isHermitian hH hΦ m hs τ)
    (K := K) hc hB0 hM hMB hε0 hε1
    (fun τ hτ ↦ conjH_isHermitian (hH s hs)
      ((corrGen_isHermitian_on hH hΦ K ε (hcell τ hτ)).sub (hH s hs)) τ)
    (η := (CH + ∑ n ∈ Finset.Icc 1 K, CΦ n) * ε ^ (K + 1)) (fun τ hτ ↦ ?_) hUc hU0 hU
  change ‖interGen H Φ K ε s τ -
    ∑ m ∈ Finset.range K, (ε ^ (m + 1)) • uCoeffOn (Icc 0 1) H Φ (m + 1) s τ‖ ≤ _
  rw [norm_interGen_sub_eq_on (Icc 0 1) H Φ K ε s τ (hH s hs)]
  exact norm_corrGen_remainder_within_le_finite K hsm hΦsm hCH hCΦ hε0
    (abs_le.mpr ⟨by linarith [hτ.1], hτ.2⟩) hs (hcell τ hτ)

/-- **Lemma `cell`, on `[0, 1]`, finite regularity.** -/
theorem one_cell_on_finite {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} {s : ℝ}
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, (H t).IsHermitian) (hΦ : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, (Φ l t).IsHermitian)
    {K : ℕ} (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1))
    (hΦsm : ∀ n ∈ Finset.Icc 1 K, ContDiffOn ℝ ((K - n + 1 : ℕ) : WithTop ℕ∞) (Φ n) (Icc 0 1))
    (hc : ∀ q, 1 ≤ q → q ≤ K → cellCoeffOn (Icc 0 1) H Φ q s = 0)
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
    ‖P (1 / 2) - evol (H s) 1‖ ≤ (CH + ∑ n ∈ Finset.Icc 1 K, CΦ n) * ε ^ (K + 1) +
      (Real.exp B - 1) * ε ^ (K + 1) / (1 - ε) := by
  have hU := one_cell_interaction_on_finite (U := interPict (H s) P) hH hΦ hsm hΦsm hc hB0 hM hMB
    hCH hCΦ hε0 hε1 hs hcell (continuousOn_interPict _ hPc) (interPict_start _ hP0)
    (fun τ hτ ↦ hasDerivAt_interPict (G := H s) (K := fun τ ↦ corrGen H Φ K ε (s + ε * τ))
      (hP τ hτ))
  rw [cellProp_sub_evol, norm_evol_mul_mul_evol (hH s hs) (hH s hs)]
  exact hU

/-- `Φₙ ∈ C^{K+1-n}([0, 1])` for `1 ≤ n ≤ K`, in the form used below. -/
theorem contDiffOn_PhiOn_Icc_finite (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (K : ℕ) (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1)) :
    ∀ n ∈ Finset.Icc 1 K,
      ContDiffOn ℝ ((K - n + 1 : ℕ) : WithTop ℕ∞) (PhiOn (Icc 0 1) H n) (Icc 0 1) := by
  intro n hn
  have hnK := (Finset.mem_Icc.mp hn).2
  have h := contDiffOn_PhiOn_finite (uniqueDiffOn_Icc zero_lt_one) H hH hw hwidth K hsm n hnK
  rwa [show K + 1 - n = K - n + 1 by omega] at h

/-- **Lemma `cell`, uniform form, on `[0, 1]`, finite regularity:** for `H ∈ C^{K+1}([0, 1])`
Hermitian of width `w < 2π`, with the corrections `Φ = PhiOn (Icc 0 1) H`, there is `C` such that
for every sample `s ∈ [0, 1]`, every `0 ≤ ε ≤ 1/2` with the cell `s + ε[-1/2, 1/2]` inside `[0, 1]`,
and every propagator `P` of `τ ↦ K̃_K(s + ετ)` on the cell, `‖P(1/2) - e^{-iH(s)}‖ ≤ C ε^{K+1}`. -/
theorem one_cell_uniform_on_finite (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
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
  have hΦ : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, (PhiOn (Icc 0 1) H l t).IsHermitian :=
    PhiOn_isHermitian H hH hw hwidth
  -- derivative bounds by compactness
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
  -- bounds on the generators by compactness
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
  refine ⟨(CH + ∑ n ∈ Finset.Icc 1 K, CΦ n) + 2 * (Real.exp B - 1), ?_⟩
  intro s hs ε hε0 hε1 hcell P hPc hP0 hP
  have h := one_cell_on_finite hH hΦ hsm hΦsm (K := K)
    (fun q hq _ ↦ cellCoeffOn_PhiOn_eq_zero H hH hw hwidth q hq s hs) hB0
    (fun m _ hmK τ hτ ↦ hM m hmK (s, τ) (Set.mk_mem_prod hs hτ)) le_rfl hCH
    (fun n hn ↦ hCΦ n hn) hε0 (by linarith) hs hcell hPc hP0 hP
  refine h.trans ?_
  have hexp : 0 ≤ Real.exp B - 1 := by linarith [Real.one_le_exp hB0]
  have hεK : 0 ≤ ε ^ (K + 1) := pow_nonneg hε0 _
  have htail : (Real.exp B - 1) * ε ^ (K + 1) / (1 - ε) ≤ 2 * (Real.exp B - 1) * ε ^ (K + 1) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hexp hεK]
  nlinarith [htail]

/-! ## Theorem `all` on the interval, finite regularity -/

/-- Continuity of the corrected generator from continuity of `H` and of `Φ₁, …, Φ_K`. -/
theorem continuousOn_corrGen_finite {D : Set ℝ} {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄}
    (hH : ContinuousOn H D) (K : ℕ) (hΦ : ∀ n ∈ Finset.Icc 1 K, ContinuousOn (Φ n) D) (ε : ℝ) :
    ContinuousOn (corrGen H Φ K ε) D := by
  unfold corrGen
  exact hH.add (continuousOn_finset_sum _ fun n hn ↦ (hΦ n hn).const_smul _)

/-- **Theorem 1, global bound, given the cell propagators, on `[0, 1]`, finite regularity.** -/
theorem global_of_cells_on_finite (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (K : ℕ) (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → ∀ P : Fin (T - 1) → ℝ → 𝕄,
      (∀ j, ContinuousOn (P j) (Icc (-1 / 2 : ℝ) (1 / 2))) → (∀ j, P j (-1 / 2) = 1) →
      (∀ j, ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt (P j)
        (-I • (corrGen H (PhiOn (Icc 0 1) H) K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T + (1 / T) * τ) *
          P j τ)) τ) →
      ‖orderedProd (T - 1) (fun j ↦ P j (1 / 2)) -
        orderedProd (T - 1) (fun j ↦ evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1)‖ ≤ C / T ^ K := by
  obtain ⟨C, hC⟩ := one_cell_uniform_on_finite H hH hw hwidth K hsm
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro T hT P hPc hP0 hP
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by linarith
  have hε0 : (0 : ℝ) ≤ 1 / T := by positivity
  have hε1 : (1 : ℝ) / T ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hTpos (by norm_num)]; linarith
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hcellin : ∀ j : Fin (T - 1), ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      (((j : ℕ) + 1 : ℕ) : ℝ) / T + (1 / T) * τ ∈ Icc (0 : ℝ) 1 := by
    intro j τ hτ
    have hj : ((j : ℕ) : ℝ) + 1 ≤ (T : ℝ) - 1 := by
      have h2 : ((j : ℕ) : ℝ) + 1 ≤ ((T - 1 : ℕ) : ℝ) := by exact_mod_cast j.isLt
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at h2
    push_cast
    have e : (((j : ℕ) : ℝ) + 1) / T + 1 / T * τ = (((j : ℕ) : ℝ) + 1 + τ) / T := by
      field_simp
    rw [e]
    constructor
    · apply div_nonneg _ hTpos.le; linarith [hτ.1]
    · rw [div_le_one hTpos]; linarith [hτ.2]
  have hcell : ∀ j : Fin (T - 1), ‖P j (1 / 2) - evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1‖ ≤
      max C 0 * (1 / T) ^ (K + 1) := by
    intro j
    have hs : ((((j : ℕ) + 1 : ℕ) : ℝ) / T) ∈ Icc (0 : ℝ) 1 := by
      have := hcellin j 0 (by norm_num)
      simpa using this
    have := hC _ hs (1 / T) hε0 hε1 (hcellin j) (P j) (hPc j) (hP0 j) (hP j)
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hε0 _))
  have hΦ : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, (PhiOn (Icc 0 1) H l t).IsHermitian :=
    PhiOn_isHermitian H hH hw hwidth
  have hA : ∀ j : Fin (T - 1), ‖P j (1 / 2)‖ ≤ 1 := fun j ↦
    norm_cellProp_le_one'
      (fun τ hτ ↦ corrGen_isHermitian_on hH hΦ K _ (hcellin j τ hτ)) (hPc j) (hP0 j) (hP j)
  have hB : ∀ j : Fin (T - 1), ‖evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1‖ ≤ 1 := fun j ↦
    norm_evol_le (hH _ (by simpa using hcellin j 0 (by norm_num))) 1
  have h := norm_orderedProd_sub_le_mul norm_one_le' (T - 1) _ _ hA hB hcell
  refine h.trans ?_
  rw [Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one]
  have hfac : ((T : ℝ) - 1) * (1 / T) ≤ 1 := by
    rw [← div_eq_mul_one_div, div_le_one hTpos]; linarith
  calc ((T : ℝ) - 1) * (max C 0 * (1 / T) ^ (K + 1))
      = max C 0 * (1 / T) ^ K * (((T : ℝ) - 1) * (1 / T)) := by ring
    _ ≤ max C 0 * (1 / T) ^ K * 1 :=
        mul_le_mul_of_nonneg_left hfac (mul_nonneg hC0 (pow_nonneg hε0 _))
    _ = max C 0 / T ^ K := by rw [mul_one, _root_.one_div_pow, ← div_eq_mul_one_div]

/-- The corrected generator `t ↦ K̃_K(t/T)` is continuous on `[0, T]` in the finite class. -/
theorem continuousOn_corrGen_div_finite (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (K : ℕ) (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1)) {T : ℝ} (hTpos : 0 < T) :
    ContinuousOn (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) (Icc 0 T) := by
  have hmaps : MapsTo (fun t : ℝ ↦ t / T) (Icc 0 T) (Icc 0 1) := fun t ht ↦
    ⟨div_nonneg ht.1 hTpos.le, (div_le_one hTpos).mpr ht.2⟩
  exact (continuousOn_corrGen_finite hsm.continuousOn K
    (fun n hn ↦ (contDiffOn_PhiOn_Icc_finite H hH hw hwidth K hsm n hn).continuousOn) _).comp
      (continuous_id.div_const _).continuousOn hmaps

/-- **Theorem 1 (all orders), first inequality, `H ∈ C^{K+1}([0, 1])`.** -/
theorem all_orders_global_on_finite (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (K : ℕ) (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄,
      IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T →
      ‖orderedProd (T - 1) (fun j ↦ evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) -
        U ((T : ℝ) - 1 / 2) * star (U (1 / 2))‖ ≤ C / T ^ K := by
  obtain ⟨C, hC0, hC⟩ := global_of_cells_on_finite H hH hw hwidth K hsm
  refine ⟨C, hC0, ?_⟩
  intro T hT U hU
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by linarith
  set G : ℝ → 𝕄 := fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T) with hGdef
  have hmaps : MapsTo (fun t : ℝ ↦ t / T) (Icc 0 T) (Icc 0 1) := fun t ht ↦
    ⟨div_nonneg ht.1 hTpos.le, (div_le_one hTpos).mpr ht.2⟩
  have hGherm : ∀ t ∈ Icc (0 : ℝ) T, (G t).IsHermitian := fun t ht ↦
    corrGen_isHermitian_on hH (PhiOn_isHermitian H hH hw hwidth) K _ (hmaps ht)
  have hGc : ContinuousOn G (Icc 0 T) :=
    continuousOn_corrGen_div_finite H hH hw hwidth K hsm hTpos
  have hcell : ∀ j : Fin (T - 1), ((j : ℕ) : ℝ) + 3 / 2 ≤ T := by
    intro j
    have h2 : ((j : ℕ) : ℝ) + 1 ≤ ((T - 1 : ℕ) : ℝ) := by exact_mod_cast j.isLt
    rw [Nat.cast_sub (by omega), Nat.cast_one] at h2
    linarith
  have h := hC T hT (fun j : Fin (T - 1) ↦ cellOf U j)
    (fun j ↦ continuousOn_cellOf hU (hcell j))
    (fun j ↦ cellOf_start hU ⟨by positivity, by linarith [hcell j]⟩)
    (fun j τ hτ ↦ by
      have := cellOf_hasDerivAt hTpos hGherm hGc hU (hcell j) τ hτ
      convert this using 3
      simp only [hGdef]
      congr 1
      push_cast
      ring)
  rw [orderedProd_cellOf hU (T - 1) (by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith), Nat.cast_sub (by omega),
    Nat.cast_one, norm_sub_rev, show (T : ℝ) - 1 + 1 / 2 = T - 1 / 2 by ring] at h
  exact h

/-- **Theorem 1 (all orders), half-step form, `H ∈ C^{K+1}([0, 1])`.** -/
theorem all_orders_global_halfstep_on_finite (H : ℝ → 𝕄)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (K : ℕ) (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄,
      IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T →
      ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) -
        (evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T))) * U T *
          (star (U (1 / 2)) * evol (H 0) (1 / 2))‖ ≤ C / T ^ K := by
  obtain ⟨C, hC0, hC⟩ := all_orders_global_on_finite H hH hw hwidth K hsm
  refine ⟨C, hC0, ?_⟩
  intro T hT U hU
  have h := hC T hT U hU
  have hH1 : (H 1).IsHermitian := hH 1 (by norm_num)
  have hH0 : (H 0).IsHermitian := hH 0 (by norm_num)
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  rw [unitProduct_eq_orderedProd, Nat.add_sub_cancel] at *
  have hUT : star (U ((T' + 1 : ℕ) : ℝ)) * U ((T' + 1 : ℕ) : ℝ) = 1 :=
    hU.2.2.1 _ ⟨by positivity, le_rfl⟩
  have e0 : evol (H 0) 1 * evol (H 0) (-(1 / 2)) = evol (H 0) (1 / 2) := by
    rw [← evol_add]; norm_num
  have hexpr : evol (H 1) (1 / 2) *
        (orderedProd T' (fun j ↦ evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / (T' + 1 : ℕ))) 1) *
          evol (H 0) 1) * evol (H 0) (-(1 / 2)) -
      (evol (H 1) (1 / 2) * (U (((T' + 1 : ℕ) : ℝ) - 1 / 2) * star (U ((T' + 1 : ℕ) : ℝ)))) *
        U ((T' + 1 : ℕ) : ℝ) * (star (U (1 / 2)) * evol (H 0) (1 / 2)) =
      evol (H 1) (1 / 2) *
        (orderedProd T' (fun j ↦ evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / (T' + 1 : ℕ))) 1) -
          U (((T' + 1 : ℕ) : ℝ) - 1 / 2) * star (U (1 / 2))) * evol (H 0) (1 / 2) := by
    rw [mul_sub, sub_mul]
    congr 1
    · simp only [mul_assoc, e0]
    · simp only [mul_assoc]
      congr 2
      rw [← mul_assoc (star (U _)), hUT, one_mul]
  rw [hexpr, norm_evol_mul_mul_evol hH1 hH0]
  exact h

/-- **The end factors `F₀, F₁ = 1 + O(1/T)`, `H ∈ C^{K+1}([0, 1])`.** -/
theorem end_factors_sub_one_le_finite (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (K : ℕ) (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄,
      IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T →
      ‖star (U (1 / 2)) * evol (H 0) (1 / 2) - 1‖ ≤ C / T ∧
      ‖evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T)) - 1‖ ≤ C / T := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hdiff : DifferentiableOn ℝ H (Icc 0 1) := hsm.differentiableOn (by simp)
  have hderc : ContinuousOn (derivWithin H (Icc 0 1)) (Icc 0 1) :=
    hsm.continuousOn_derivWithin hD (by exact_mod_cast (show 1 ≤ K + 1 by omega))
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hderc
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 ⟨le_rfl, zero_le_one⟩)
  have hLip : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ‖H y - H x‖ ≤ L * ‖y - x‖ :=
    fun x hx y hy ↦ (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_derivWithin_le hdiff hL hx hy
  have hΦsm := contDiffOn_PhiOn_Icc_finite H hH hw hwidth K hsm
  have hΦb : ∀ n, ∃ M : ℝ, n ∈ Finset.Icc 1 K → ∀ x ∈ Icc (0 : ℝ) 1,
      ‖PhiOn (Icc 0 1) H n x‖ ≤ M := by
    intro n
    by_cases hn : n ∈ Finset.Icc 1 K
    · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hΦsm n hn).continuousOn
      exact ⟨M, fun _ ↦ hM⟩
    · exact ⟨0, fun h ↦ absurd h hn⟩
  choose M hM using hΦb
  have hM0 : ∀ n ∈ Finset.Icc 1 K, 0 ≤ M n := fun n hn ↦
    (norm_nonneg _).trans (hM n hn 0 ⟨le_rfl, zero_le_one⟩)
  set Mtot : ℝ := ∑ n ∈ Finset.Icc 1 K, M n with hMtot
  have hMtot0 : 0 ≤ Mtot := Finset.sum_nonneg fun n hn ↦ hM0 n hn
  set B : ℝ := L / 2 + Mtot with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨B / 2, by positivity, ?_⟩
  intro T hT U hU
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  set G : ℝ → 𝕄 := fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T) with hGdef
  have hmaps : MapsTo (fun t : ℝ ↦ t / T) (Icc 0 T) (Icc 0 1) := fun t ht ↦
    ⟨div_nonneg ht.1 hTpos.le, (div_le_one hTpos).mpr ht.2⟩
  have hGc : ContinuousOn G (Icc 0 T) :=
    continuousOn_corrGen_div_finite H hH hw hwidth K hsm hTpos
  have hgen : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s₀ ∈ Icc (0 : ℝ) 1, ‖s - s₀‖ ≤ 1 / (2 * T) →
      ‖corrGen H (PhiOn (Icc 0 1) H) K (1 / T) s - H s₀‖ ≤ B / T := by
    intro s hs s₀ hs₀ hd
    unfold corrGen
    rw [add_sub_right_comm]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖H s - H s₀‖ ≤ L * (1 / (2 * T)) :=
      (hLip s₀ hs₀ s hs).trans (mul_le_mul_of_nonneg_left hd hL0)
    have h2 : ‖∑ n ∈ Finset.Icc 1 K, (1 / (T : ℝ)) ^ n • PhiOn (Icc 0 1) H n s‖ ≤ Mtot / T := by
      refine (norm_sum_le _ _).trans ?_
      rw [hMtot, Finset.sum_div]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hpow : (1 / (T : ℝ)) ^ n ≤ (1 / (T : ℝ)) ^ 1 :=
        pow_le_pow_of_le_one (by positivity) ((div_le_one hTpos).mpr hT1) hn1
      calc (1 / (T : ℝ)) ^ n * ‖PhiOn (Icc 0 1) H n s‖ ≤ (1 / (T : ℝ)) ^ 1 * M n :=
            mul_le_mul hpow (hM n hn s hs) (norm_nonneg _) (by positivity)
        _ = M n / T := by rw [pow_one]; ring
    calc ‖H s - H s₀‖ + ‖∑ n ∈ Finset.Icc 1 K, (1 / (T : ℝ)) ^ n • PhiOn (Icc 0 1) H n s‖
        ≤ L * (1 / (2 * T)) + Mtot / T := add_le_add h1 h2
      _ = B / T := by rw [hB]; field_simp
  have hhalf : ∀ (a : ℝ) (s₀ : ℝ), 0 ≤ a → a + 1 / 2 ≤ T → s₀ ∈ Icc (0 : ℝ) 1 →
      (∀ t ∈ Icc a (a + 1 / 2), ‖t / T - s₀‖ ≤ 1 / (2 * T)) →
      ‖U (a + 1 / 2) * star (U a) - evol (H s₀) (1 / 2)‖ ≤ B / 2 / T := by
    intro a s₀ ha haT hs₀ hclose
    have hV : IsEvolution G (fun t ↦ U t * star (U a)) a (a + 1 / 2) :=
      IsEvolution.restart hU ha (by linarith) haT
    have hW : IsEvolution (fun _ ↦ H s₀) (fun t ↦ evol (H s₀) (t - a)) a (a + 1 / 2) :=
      isEvolution_evol_sub (hH s₀ hs₀) a (a + 1 / 2)
    have hsub : Icc a (a + 1 / 2) ⊆ Icc 0 T := Icc_subset_Icc ha haT
    have hdu := duhamel (by linarith : a ≤ a + 1 / 2)
      (UnitaryProducts.Prose.regulated_of_continuousOn (hGc.mono hsub))
      (UnitaryProducts.Prose.regulated_of_continuousOn (continuousOn_const (c := H s₀))) hV hW
    simp only [add_sub_cancel_left] at hdu
    refine hdu.trans ?_
    have hint : (∫ t in a..a + 1 / 2, ‖G t - H s₀‖) ≤ B / T * |a + 1 / 2 - a| := by
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
      rw [uIoc_of_le (by linarith)] at ht
      rw [norm_norm]
      exact hgen (t / T) (hmaps (hsub ⟨ht.1.le, ht.2⟩)) s₀ hs₀ (hclose t ⟨ht.1.le, ht.2⟩)
    refine hint.trans (le_of_eq ?_)
    rw [show a + 1 / 2 - a = (1 / 2 : ℝ) by ring, abs_of_pos (by norm_num)]
    ring
  constructor
  · have hU0 : U 0 = 1 := hU.2.1
    have h := hhalf 0 0 le_rfl (by linarith) ⟨le_rfl, zero_le_one⟩ (fun t ht ↦ by
      rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ht.1 hTpos.le)]
      rw [div_le_div_iff₀ hTpos (by positivity)]
      have := mul_le_mul_of_nonneg_right ht.2 hTpos.le
      linarith)
    rw [hU0, star_one, mul_one, zero_add] at h
    have hUhalf : star (U (1 / 2)) * U (1 / 2) = 1 := hU.2.2.1 _ ⟨by norm_num, by linarith⟩
    have hF0 : star (U (1 / 2)) * evol (H 0) (1 / 2) - 1 =
        star (U (1 / 2)) * (evol (H 0) (1 / 2) - U (1 / 2)) := by
      rw [mul_sub, hUhalf]
    rw [hF0]
    calc ‖star (U (1 / 2)) * (evol (H 0) (1 / 2) - U (1 / 2))‖
        ≤ ‖star (U (1 / 2))‖ * ‖evol (H 0) (1 / 2) - U (1 / 2)‖ := norm_mul_le _ _
      _ ≤ 1 * ‖evol (H 0) (1 / 2) - U (1 / 2)‖ := by
          gcongr
          exact norm_le_one_of_star_mul_self (by rw [star_star]; exact mul_eq_one_comm.mp hUhalf)
      _ ≤ B / 2 / T := by rw [one_mul, norm_sub_rev]; exact h
  · have h := hhalf ((T : ℝ) - 1 / 2) 1 (by linarith) (by linarith) ⟨zero_le_one, le_rfl⟩
      (fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_sub_comm,
          abs_of_nonneg (by rw [sub_nonneg, div_le_one hTpos]; linarith [ht.2])]
        rw [show (1 : ℝ) - t / T = (T - t) / T by field_simp, div_le_div_iff₀ hTpos (by positivity)]
        have := mul_le_mul_of_nonneg_right (show (T : ℝ) - t ≤ 1 / 2 by linarith [ht.1]) hTpos.le
        linarith)
    rw [show (T : ℝ) - 1 / 2 + 1 / 2 = T by ring] at h
    set Z : 𝕄 := U T * star (U ((T : ℝ) - 1 / 2)) with hZ
    have hZZ : star Z * Z = 1 :=
      (IsEvolution.restart hU (a := (T : ℝ) - 1 / 2) (b := T) (by linarith) (by linarith)
        le_rfl).2.2.1 T ⟨by linarith, le_rfl⟩
    have hZZ' : Z * star Z = 1 := mul_eq_one_comm.mp hZZ
    have hstarZ : U ((T : ℝ) - 1 / 2) * star (U T) = star Z := by
      rw [hZ, StarMul.star_mul, star_star]
    have hF1 : evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T)) - 1 =
        (evol (H 1) (1 / 2) - Z) * star Z := by
      rw [hstarZ, sub_mul, hZZ']
    rw [hF1]
    calc ‖(evol (H 1) (1 / 2) - Z) * star Z‖ ≤ ‖evol (H 1) (1 / 2) - Z‖ * ‖star Z‖ := norm_mul_le _ _
      _ ≤ ‖evol (H 1) (1 / 2) - Z‖ * 1 := by
          gcongr
          exact norm_le_one_of_star_mul_self (by rw [star_star]; exact hZZ')
      _ ≤ B / 2 / T := by rw [mul_one, norm_sub_rev]; exact h

/-! ## Theorem `all`, bundled, finite regularity -/

/-- **Theorem `all` of `allorders.tex` under its own hypotheses: for every `K ≥ 0` and every
`H ∈ C^{K+1}([0, 1])` Hermitian of width `w < 2π` on `[0, 1]`,** with the corrections
`Φ = PhiOn (Icc 0 1) H` of Definition 1: (i) `Φₙ ∈ C^{K+1-n}([0, 1])` for `n ≤ K`; (ii) every `Φₙ`
is Hermitian on `[0, 1]`; (iii) every cell coefficient `c_q`, `q ≥ 1`, vanishes on `[0, 1]`;
(iv) formal uniqueness: any `Ψ` with `c_1 = ⋯ = c_{K'} = 0` on `[0, 1]` agrees with `Φ` through
order `K'` on `[0, 1]`; (v) there is `C_K` such that for every `T ≥ 2` and every evolution `Ũ_K`
of `t ↦ K̃_K(t/T)` on `[0, T]`: `‖∏_{j=1}^{T-1} e^{-iH(j/T)} - Ũ_K(T - 1/2) Ũ_K(1/2)⁻¹‖ ≤ C_K/T^K`,
`‖V(T) - F₁ Ũ_K(T) F₀‖ ≤ C_K/T^K`, and `‖F₀ - 1‖, ‖F₁ - 1‖ ≤ C_K/T`
(`F₀ = Ũ_K(1/2)⁻¹ e^{-iH(0)/2}`, `F₁ = e^{-iH(1)/2} Ũ_K(T ← T - 1/2)⁻¹`). The analytic form of the
uniqueness clause is `eq_PhiOn_of_cell_mismatch_le` (`AllOrdersUniquenessBridge`, `C^∞` data). -/
theorem thm_all_finite (K : ℕ) (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) {w : ℝ}
    (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1)) :
    (∀ n, n ≤ K → ContDiffOn ℝ ((K + 1 - n : ℕ) : WithTop ℕ∞) (PhiOn (Icc 0 1) H n) (Icc 0 1)) ∧
      (∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (PhiOn (Icc 0 1) H n s).IsHermitian) ∧
      (∀ q, 1 ≤ q → ∀ s ∈ Icc (0 : ℝ) 1, cellCoeffOn (Icc 0 1) H (PhiOn (Icc 0 1) H) q s = 0) ∧
      (∀ (Ψ : ℕ → ℝ → 𝕄) (K' : ℕ),
        (∀ n, 1 ≤ n → n ≤ K' → ∀ s ∈ Icc (0 : ℝ) 1, cellCoeffOn (Icc 0 1) H Ψ n s = 0) →
        ∀ n, 1 ≤ n → n ≤ K' → EqOn (Ψ n) (PhiOn (Icc 0 1) H n) (Icc 0 1)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄,
        IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T →
        ‖orderedProd (T - 1) (fun j ↦ evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) -
          U ((T : ℝ) - 1 / 2) * star (U (1 / 2))‖ ≤ C / T ^ K ∧
        ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) -
          (evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T))) * U T *
            (star (U (1 / 2)) * evol (H 0) (1 / 2))‖ ≤ C / T ^ K ∧
        ‖star (U (1 / 2)) * evol (H 0) (1 / 2) - 1‖ ≤ C / T ∧
        ‖evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T)) - 1‖ ≤ C / T) := by
  obtain ⟨h1, h2, h3, h4⟩ := all_orders_interval_finite K H hH hw hwidth hsm
  refine ⟨h1, h2, h3, h4, ?_⟩
  obtain ⟨C₁, hC₁0, hC₁⟩ := all_orders_global_on_finite H hH hw hwidth K hsm
  obtain ⟨C₂, hC₂0, hC₂⟩ := all_orders_global_halfstep_on_finite H hH hw hwidth K hsm
  obtain ⟨C₃, hC₃0, hC₃⟩ := end_factors_sub_one_le_finite H hH hw hwidth K hsm
  refine ⟨C₁ + C₂ + C₃, by positivity, fun T hT U hU ↦ ?_⟩
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  obtain ⟨hF0, hF1⟩ := hC₃ T hT U hU
  refine ⟨(hC₁ T hT U hU).trans ?_, (hC₂ T hT U hU).trans ?_, hF0.trans ?_, hF1.trans ?_⟩
  · gcongr; linarith
  · gcongr; linarith
  · gcongr; linarith
  · gcongr; linarith

end RoundedClocksExt
