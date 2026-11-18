/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersInterval
public import RoundedClocksExt.AllOrdersEvolution

/-!
# All orders on an interval: Lemma `cell` and Theorem 1 with hypotheses only on `[0, 1]`

The analytic part of `analysis/higher-order/allorders.tex` (Lemma `cell`, Theorem 1) with every
hypothesis on `H` restricted to `[0, 1]` (Hermitian, width `w < 2π`, `C^∞`), the corrections being
`PhiOn (Icc 0 1) H` of `AllOrdersInterval` (Definition 1 read with derivatives within `[0, 1]`).

* `norm_taylor_remainder_within_le`: the crude two-sided Taylor bound of `AllOrdersTaylor` with
  derivatives within `[0, 1]`.
* `norm_corrGen_remainder_within_le`: `‖K̃_K(s + ετ) - (H(s) + Σ_{m ≤ K} ε^m vₘ(τ))‖ ≤ C ε^{K+1}`.
* `one_cell_interaction_gen`: Lemma `cell` in the interaction picture for a general generator family
  (the argument of `one_cell_interaction`, which was tied to the global objects).
* `one_cell_on`, `one_cell_uniform_on`: Lemma `cell` on the interval.
* `global_of_cells_on`, `all_orders_global_on`, `all_orders_global_halfstep_on`: **Theorem 1** on the
  interval: for every evolution `Ũ_K` of `t ↦ K̃_K(t/T)` on `[0, T]`,
  `‖∏_{j=1}^{T-1} e^{-iH(j/T)} - Ũ_K(T - 1/2) Ũ_K(1/2)⁻¹‖ ≤ C_K / T^K` and the half-step form
  `‖V(T) - F₁ Ũ_K(T) F₀‖ ≤ C_K / T^K`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## Taylor's formula with derivatives within `[0, 1]` -/

/-- **Crude Taylor remainder, derivatives within `[0, 1]`.** -/
theorem norm_taylor_remainder_within_le {f : ℝ → 𝕄} (hf : ContDiffOn ℝ ∞ f (Icc 0 1)) :
    ∀ (n : ℕ) {C : ℝ}, (∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin (n + 1) f (Icc 0 1) y‖ ≤ C) →
      ∀ a ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1,
        ‖f x - ∑ k ∈ Finset.range (n + 1),
          ((x - a) ^ k / k.factorial : ℝ) • iteratedDerivWithin k f (Icc 0 1) a‖
          ≤ C * |x - a| ^ (n + 1) := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  intro n
  induction n generalizing f with
  | zero =>
    intro C hC a ha x hx
    simp only [zero_add, Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, one_smul, iteratedDerivWithin_zero, pow_one]
    have hsub := Set.uIcc_subset_Icc ha hx
    have h := (convex_uIcc a x).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := derivWithin f (Icc 0 1)) (C := C)
      (fun t ht ↦ ((hf.differentiableOn (by simp)) t (hsub ht)).hasDerivWithinAt.mono hsub)
      (fun t ht ↦ by
        have := hC t (hsub ht)
        rwa [iteratedDerivWithin_one] at this)
      Set.left_mem_uIcc Set.right_mem_uIcc
    simpa only [Real.norm_eq_abs] using h
  | succ n ih =>
    intro C hC a ha x hx
    have hf' : ContDiffOn ℝ ∞ (derivWithin f (Icc 0 1)) (Icc 0 1) :=
      ((contDiffOn_infty_iff_derivWithin hD).1 hf).2
    have hC' : ∀ y ∈ Icc (0 : ℝ) 1,
        ‖iteratedDerivWithin (n + 1) (derivWithin f (Icc 0 1)) (Icc 0 1) y‖ ≤ C := fun y hy ↦ by
      rw [← iteratedDerivWithin_succ']; exact hC y hy
    -- the remainder and its derivative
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
      ((hf.differentiableOn (by simp)) t ht).hasDerivWithinAt.sub
        ((hsum t).add_const (f a)).hasDerivWithinAt
    have hRa : R a = 0 := by
      simp only [hRdef, sub_self, zero_pow (Nat.succ_ne_zero _), zero_div, zero_smul,
        Finset.sum_const_zero, zero_add]
    have hsub := Set.uIcc_subset_Icc ha hx
    -- the derivative bound on the segment, from the induction hypothesis for `derivWithin f`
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

/-! ## The remainder of the corrected generator, derivatives within `[0, 1]` -/

/-- `vₘ` (within `D`) with real scalars. -/
theorem vCoeffOn_eq_real_smul (D : Set ℝ) (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (m : ℕ) (s τ : ℝ) :
    vCoeffOn D H Φ m s τ = (τ ^ m / m.factorial : ℝ) • iteratedDerivWithin m H D s +
      ∑ l ∈ Finset.Icc 1 m,
        (τ ^ (m - l) / (m - l).factorial : ℝ) • iteratedDerivWithin (m - l) (Φ l) D s := by
  unfold vCoeffOn
  simp_rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

/-- **The Taylor polynomials (within `D`) reassemble into the expansion of Definition 1.** -/
theorem taylor_poly_eq_vCoeffOn (D : Set ℝ) (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (K : ℕ) (ε s τ : ℝ) :
    (∑ k ∈ Finset.range (K + 1), ((ε * τ) ^ k / k.factorial : ℝ) • iteratedDerivWithin k H D s) +
      ∑ n ∈ Finset.Icc 1 K, (ε ^ n) • ∑ k ∈ Finset.range (K - n + 1),
        ((ε * τ) ^ k / k.factorial : ℝ) • iteratedDerivWithin k (Φ n) D s =
    H s + ∑ m ∈ Finset.Icc 1 K, (ε ^ m) • vCoeffOn D H Φ m s τ := by
  -- the `H` part
  have hH : ∑ k ∈ Finset.range (K + 1), ((ε * τ) ^ k / k.factorial : ℝ) •
        iteratedDerivWithin k H D s =
      H s + ∑ m ∈ Finset.Icc 1 K, (ε ^ m) •
        ((τ ^ m / m.factorial : ℝ) • iteratedDerivWithin m H D s) := by
    rw [Finset.sum_range_succ', sum_Icc_one, add_comm]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul,
      iteratedDerivWithin_zero]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, mul_pow]
    congr 1
    ring
  -- the `Φ` part
  have hΦ : ∑ n ∈ Finset.Icc 1 K, (ε ^ n) • ∑ k ∈ Finset.range (K - n + 1),
        ((ε * τ) ^ k / k.factorial : ℝ) • iteratedDerivWithin k (Φ n) D s =
      ∑ m ∈ Finset.Icc 1 K, (ε ^ m) • ∑ l ∈ Finset.Icc 1 m,
        (τ ^ (m - l) / (m - l).factorial : ℝ) • iteratedDerivWithin (m - l) (Φ l) D s := by
    simp_rw [Finset.smul_sum]
    have e1 : ∑ n ∈ Finset.Icc 1 K, ∑ k ∈ Finset.range (K - n + 1),
        (ε ^ n) • (((ε * τ) ^ k / k.factorial : ℝ) • iteratedDerivWithin k (Φ n) D s) =
        ∑ l ∈ Finset.Icc 1 K, ∑ k ∈ Finset.range (K - l + 1),
          (ε ^ (l + k)) • ((τ ^ k / k.factorial : ℝ) • iteratedDerivWithin k (Φ l) D s) := by
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_smul, smul_smul, mul_pow, pow_add]
      congr 1
      ring
    have e2 : ∑ m ∈ Finset.Icc 1 K, ∑ l ∈ Finset.Icc 1 m,
        (ε ^ m) • ((τ ^ (m - l) / (m - l).factorial : ℝ) • iteratedDerivWithin (m - l) (Φ l) D s) =
        ∑ m ∈ Finset.Icc 1 K, ∑ l ∈ Finset.Icc 1 m,
          (ε ^ (l + (m - l))) • ((τ ^ (m - l) / (m - l).factorial : ℝ) •
            iteratedDerivWithin (m - l) (Φ l) D s) := by
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Nat.add_sub_cancel' (Finset.mem_Icc.mp hl).2]
    rw [e1, e2, sum_Icc_Icc_eq (fun l k ↦ (ε ^ (l + k)) •
      ((τ ^ k / k.factorial : ℝ) • iteratedDerivWithin k (Φ l) D s)) K]
  rw [hH, hΦ, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [vCoeffOn_eq_real_smul, smul_add]

/-- **The remainder of the corrected generator (Lemma `cell`, Taylor step), on `[0, 1]`.** -/
theorem norm_corrGen_remainder_within_le {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄}
    (hH : ContDiffOn ℝ ∞ H (Icc 0 1)) (hΦ : ∀ n, ContDiffOn ℝ ∞ (Φ n) (Icc 0 1)) (K : ℕ)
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
  -- Taylor for `H`
  have h1 := norm_taylor_remainder_within_le hH K hCH s hs (s + ε * τ) hx
  rw [hx'] at h1
  -- Taylor for the `Φₙ`
  have h2 : ∀ n ∈ Finset.Icc 1 K, ‖Φ n (s + ε * τ) - ∑ k ∈ Finset.range (K - n + 1),
      ((ε * τ) ^ k / k.factorial : ℝ) • iteratedDerivWithin k (Φ n) (Icc 0 1) s‖ ≤
        CΦ n * |ε * τ| ^ (K - n + 1) := fun n hn ↦ by
    have := norm_taylor_remainder_within_le (hΦ n) (K - n) (hCΦ n hn) s hs (s + ε * τ) hx
    rwa [hx'] at this
  -- the decomposition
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
  -- the bounds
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

/-! ## Lemma `cell` in the interaction picture, for a general generator family -/

/-- A generator family truncated at order `K`. -/
def truncG (g : ℕ → ℝ → 𝕄) (K m : ℕ) (τ : ℝ) : 𝕄 := if m ≤ K then g m τ else 0

theorem truncG_eq_zero (g : ℕ → ℝ → 𝕄) (K : ℕ) : ∀ m, K < m → truncG g K m = 0 := fun m hm ↦ by
  funext τ; simp [truncG, not_le.mpr hm]

theorem continuous_truncG {g : ℕ → ℝ → 𝕄} (hg : ∀ m, Continuous (g m)) (K : ℕ) :
    ∀ m, Continuous (truncG g K m) := fun m ↦ by
  unfold truncG
  split_ifs
  · exact hg m
  · exact continuous_const

theorem truncGen_truncG (g : ℕ → ℝ → 𝕄) (K : ℕ) (ε τ : ℝ) :
    truncGen (truncG g K) K ε τ = ∑ m ∈ Finset.range K, (ε ^ (m + 1)) • g (m + 1) τ := by
  unfold truncGen
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [truncG, if_pos (by have := Finset.mem_range.mp hm; omega)]

theorem dysonG_truncG_eq (g : ℕ → ℝ → 𝕄) (K : ℕ) {q : ℕ} (hq : q ≤ K) (τ : ℝ) :
    dysonG (truncG g K) q τ = dysonG g q τ :=
  dysonG_congr_gen q (fun m _ hm ↦ by funext τ; rw [truncG, if_pos (hm.trans hq)]) τ

/-- **Lemma `cell`, interaction picture, general generator family.** Let `g_m` be continuous
Hermitian generators on the cell with Dyson coefficients `U_q(1/2) = 0` for `1 ≤ q ≤ K` and
`‖g_m‖ ≤ M_m`, `Σ_{m ≤ K} M_m ≤ B`. If the Hermitian generator `u` is within `η` of
`Σ_{m=1}^{K} ε^m g_m` on the cell, its propagator `U` from `-1/2` satisfies
`‖U(1/2) - 1‖ ≤ η + (e^B - 1) ε^{K+1}/(1 - ε)`. -/
theorem one_cell_interaction_gen {g : ℕ → ℝ → 𝕄} (hg : ∀ m, Continuous (g m))
    (hgherm : ∀ m τ, (g m τ).IsHermitian) {K : ℕ}
    (hc : ∀ q, 1 ≤ q → q ≤ K → dysonG g q (1 / 2) = 0)
    {M : ℕ → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hM : ∀ m, 1 ≤ m → m ≤ K → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖g m τ‖ ≤ M m)
    (hMB : ∑ m ∈ Finset.range K, M (m + 1) ≤ B) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {u : ℝ → 𝕄} (hu : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), (u τ).IsHermitian) {η : ℝ}
    (hη : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      ‖u τ - ∑ m ∈ Finset.range K, (ε ^ (m + 1)) • g (m + 1) τ‖ ≤ η)
    {U : ℝ → 𝕄} (hUc : ContinuousOn U (Icc (-1 / 2 : ℝ) (1 / 2))) (hU0 : U (-1 / 2) = 1)
    (hU : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt U (-I • (u τ * U τ)) τ) :
    ‖U (1 / 2) - 1‖ ≤ η + (Real.exp B - 1) * ε ^ (K + 1) / (1 - ε) := by
  set g' := truncG g K with hgdef
  have hg' : ∀ m, Continuous (g' m) := continuous_truncG hg K
  have hK : ∀ m, K < m → g' m = 0 := truncG_eq_zero g K
  -- the majorant data for the truncated family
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
  -- the Dyson series of the truncated family
  set V := dysonSeries g' ε with hVdef
  have hV0 : V (-1 / 2) = 1 := dysonSeries_start g' ε
  have hVc : ContinuousOn V (Icc (-1 / 2 : ℝ) (1 / 2)) :=
    continuousOn_dysonSeries hg' hB0 hM' hMB' hε0 hε1
  have hV' : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt V (-I • (truncGen g' K ε τ * V τ)) τ := fun τ hτ ↦
    hasDerivAt_dysonSeries hg' hB0 hM' hMB' hε0 hε1 hK hτ
  have hcK : ∀ q, 1 ≤ q → q ≤ K → dysonG g' q (1 / 2) = 0 := fun q hq1 hq2 ↦ by
    rw [hgdef, dysonG_truncG_eq g K hq2]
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
  calc ‖U (1 / 2) - 1‖ ≤ ‖U (1 / 2) - V (1 / 2)‖ + ‖V (1 / 2) - 1‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ η * (1 / 2 - -1 / 2) + (Real.exp B - 1) * ε ^ (K + 1) / (1 - ε) := add_le_add hcmp htail
    _ = η + (Real.exp B - 1) * ε ^ (K + 1) / (1 - ε) := by ring

/-! ## The interaction-picture generator on the interval -/

theorem corrGen_isHermitian_on {D : Set ℝ} {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄}
    (hH : ∀ t ∈ D, (H t).IsHermitian) (hΦ : ∀ l, ∀ t ∈ D, (Φ l t).IsHermitian) (K : ℕ) (ε : ℝ)
    {t : ℝ} (ht : t ∈ D) : (corrGen H Φ K ε t).IsHermitian := by
  unfold corrGen
  refine (hH t ht).add ?_
  exact Finset.sum_induction _ (fun A : 𝕄 ↦ A.IsHermitian) (fun A B hA hB ↦ hA.add hB)
    Matrix.isHermitian_zero fun n _ ↦ isHermitian_real_smul' _ (hΦ n t ht)

theorem continuousOn_corrGen {D : Set ℝ} {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} (hH : ContDiffOn ℝ ∞ H D)
    (hΦ : ∀ n, ContDiffOn ℝ ∞ (Φ n) D) (K : ℕ) (ε : ℝ) : ContinuousOn (corrGen H Φ K ε) D := by
  unfold corrGen
  exact hH.continuousOn.add
    (continuousOn_finset_sum _ fun n _ ↦ (hΦ n).continuousOn.const_smul _)

/-- The distance from `u` to the truncated expansion (within `D`) is the distance from
`K̃_K(s + ετ)` to `H(s) + Σ_{m=1}^{K} ε^m vₘ(τ)`. -/
theorem norm_interGen_sub_eq_on (D : Set ℝ) (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (K : ℕ) (ε s τ : ℝ)
    (hH : (H s).IsHermitian) :
    ‖interGen H Φ K ε s τ - ∑ m ∈ Finset.range K, (ε ^ (m + 1)) • uCoeffOn D H Φ (m + 1) s τ‖ =
      ‖corrGen H Φ K ε (s + ε * τ) -
        (H s + ∑ m ∈ Finset.Icc 1 K, (ε ^ m) • vCoeffOn D H Φ m s τ)‖ := by
  have h : ∑ m ∈ Finset.range K, (ε ^ (m + 1)) • uCoeffOn D H Φ (m + 1) s τ =
      conjH (H s) (∑ m ∈ Finset.Icc 1 K, (ε ^ m) • vCoeffOn D H Φ m s τ) τ := by
    rw [conjH_sum, sum_Icc_one]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [conjH_real_smul, uCoeffOn]
  rw [h, interGen, ← conjH_sub, norm_conjH hH, sub_sub]

/-- `(s, τ) ↦ uₘ(s, τ)` (within `D`) is continuous on `D × ℝ` for `C^∞` data on `D`. -/
theorem continuousOn_uCoeffOn_prod {D : Set ℝ} (hD : UniqueDiffOn ℝ D) {H : ℝ → 𝕄}
    {Φ : ℕ → ℝ → 𝕄} (hH : ContDiffOn ℝ ∞ H D) (hΦ : ∀ l, ContDiffOn ℝ ∞ (Φ l) D) (m : ℕ) :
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
      (continuousOn_finset_sum _ fun l _ ↦ ContinuousOn.smul ?_ ?_)
    · exact (Complex.continuous_ofReal.comp ((continuous_snd.pow m).div_const _)).continuousOn
    · exact (contDiffOn_iteratedDerivWithin hD hH m).continuousOn.comp continuousOn_fst hfst
    · exact (Complex.continuous_ofReal.comp
        ((continuous_snd.pow (m - l)).div_const _)).continuousOn
    · exact (contDiffOn_iteratedDerivWithin hD (hΦ l) (m - l)).continuousOn.comp
        continuousOn_fst hfst
  unfold uCoeffOn conjH
  exact (hE1.mul hv).mul hE2

/-- **Lemma `cell`, interaction picture, on `[0, 1]`.** -/
theorem one_cell_interaction_on' {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} {s : ℝ}
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, (H t).IsHermitian) (hΦ : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, (Φ l t).IsHermitian)
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) (hΦsm : ∀ n, ContDiffOn ℝ ∞ (Φ n) (Icc 0 1)) {K : ℕ}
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
  exact norm_corrGen_remainder_within_le hsm hΦsm K hCH hCΦ hε0
    (abs_le.mpr ⟨by linarith [hτ.1], hτ.2⟩) hs (hcell τ hτ)

/-! ## Lemma `cell` on the interval -/

/-- **Lemma `cell`, on `[0, 1]`.** -/
theorem one_cell_on {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} {s : ℝ}
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, (H t).IsHermitian) (hΦ : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, (Φ l t).IsHermitian)
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) (hΦsm : ∀ n, ContDiffOn ℝ ∞ (Φ n) (Icc 0 1)) {K : ℕ}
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
  have hU := one_cell_interaction_on' (U := interPict (H s) P) hH hΦ hsm hΦsm hc hB0 hM hMB hCH
    hCΦ hε0 hε1 hs hcell (continuousOn_interPict _ hPc) (interPict_start _ hP0)
    (fun τ hτ ↦ hasDerivAt_interPict (G := H s) (K := fun τ ↦ corrGen H Φ K ε (s + ε * τ))
      (hP τ hτ))
  rw [cellProp_sub_evol, norm_evol_mul_mul_evol (hH s hs) (hH s hs)]
  exact hU

/-- `one_cell_uniform_on`, abstract form: for any correction family `Φ` that is `C^∞` and Hermitian on `[0, 1]` and solves the
cell condition there at every order. -/
theorem one_cell_uniform_on_abs (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) {Φ : ℕ → ℝ → 𝕄} (hΦsm : ∀ n, ContDiffOn ℝ ∞ (Φ n) (Icc 0 1))
    (hΦh : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (Φ n s).IsHermitian)
    (hΦcell : ∀ q, 1 ≤ q → ∀ s ∈ Icc (0 : ℝ) 1, cellCoeffOn (Icc 0 1) H Φ q s = 0)
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) (K : ℕ) :
    ∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 2 →
      (∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), s + ε * τ ∈ Icc (0 : ℝ) 1) →
      ∀ P : ℝ → 𝕄, ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2)) → P (-1 / 2) = 1 →
        (∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
          HasDerivAt P (-I • (corrGen H (Φ) K ε (s + ε * τ) * P τ)) τ) →
        ‖P (1 / 2) - evol (H s) 1‖ ≤ C * ε ^ (K + 1) := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hΦsm : ∀ n, ContDiffOn ℝ ∞ (Φ n) (Icc 0 1) :=
    hΦsm
  have hΦ : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, (Φ l t).IsHermitian :=
    hΦh
  -- derivative bounds by compactness
  obtain ⟨CH, hCH⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (contDiffOn_iteratedDerivWithin hD hsm (K + 1)).continuousOn
  have hΦb : ∀ n, ∃ C : ℝ, ∀ y ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (K - n + 1) (Φ n) (Icc 0 1) y‖ ≤ C :=
    fun n ↦ isCompact_Icc.exists_bound_of_continuousOn
      (contDiffOn_iteratedDerivWithin hD (hΦsm n) _).continuousOn
  choose CΦ hCΦ using hΦb
  -- bounds on the generators by compactness
  have hMb : ∀ m, ∃ Mm : ℝ, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2),
      ‖uCoeffOn (Icc 0 1) H (Φ) m p.1 p.2‖ ≤ Mm := fun m ↦
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      ((continuousOn_uCoeffOn_prod hD hsm hΦsm m).mono
        (Set.prod_mono le_rfl (Set.subset_univ _)))
  choose M hM using hMb
  have hM0 : ∀ m, 0 ≤ M m := fun m ↦
    (norm_nonneg _).trans (hM m (0, 0) (Set.mk_mem_prod (by norm_num) (by norm_num)))
  set B := ∑ m ∈ Finset.range K, M (m + 1) with hBdef
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun m _ ↦ hM0 (m + 1)
  refine ⟨(CH + ∑ n ∈ Finset.Icc 1 K, CΦ n) + 2 * (Real.exp B - 1), ?_⟩
  intro s hs ε hε0 hε1 hcell P hPc hP0 hP
  have h := one_cell_on hH hΦ hsm hΦsm (K := K)
    (fun q hq _ ↦ hΦcell q hq s hs) hB0
    (fun m _ _ τ hτ ↦ hM m (s, τ) (Set.mk_mem_prod hs hτ)) le_rfl hCH
    (fun n _ ↦ hCΦ n) hε0 (by linarith) hs hcell hPc hP0 hP
  refine h.trans ?_
  have hexp : 0 ≤ Real.exp B - 1 := by linarith [Real.one_le_exp hB0]
  have hεK : 0 ≤ ε ^ (K + 1) := pow_nonneg hε0 _
  have htail : (Real.exp B - 1) * ε ^ (K + 1) / (1 - ε) ≤ 2 * (Real.exp B - 1) * ε ^ (K + 1) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hexp hεK]
  nlinarith [htail]

/-- Non-aliased form of `one_cell_uniform_on`: the width hypothesis is replaced by invertibility of the cell average
`S(ad_{H(s)})` (`cellAvgL`) for every `s`; see `isUnit_cellAvgL_iff_nonAliased`. -/
theorem one_cell_uniform_on_of_isUnit (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s)))
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) (K : ℕ) :
    ∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 2 →
      (∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), s + ε * τ ∈ Icc (0 : ℝ) 1) →
      ∀ P : ℝ → 𝕄, ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2)) → P (-1 / 2) = 1 →
        (∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
          HasDerivAt P (-I • (corrGen H (PhiOn (Icc 0 1) H) K ε (s + ε * τ) * P τ)) τ) →
        ‖P (1 / 2) - evol (H s) 1‖ ≤ C * ε ^ (K + 1) :=
  one_cell_uniform_on_abs (H := H) (hH := hH) (hsm := hsm) (K := K)
    (hΦsm := contDiffOn_PhiOn_of_isUnit (uniqueDiffOn_Icc zero_lt_one) H hunit hsm)
    (hΦh := PhiOn_isHermitian_of_isUnit H hH hunit) (hΦcell := cellCoeffOn_PhiOn_eq_zero_of_isUnit H hunit)

/-- **Lemma `cell`, uniform form, on `[0, 1]`.** For `H` Hermitian, `C^∞` and of width `w < 2π` on
`[0, 1]`, with the corrections `Φ = PhiOn (Icc 0 1) H`, there is `C` such that for every sample
`s ∈ [0, 1]`, every `0 ≤ ε ≤ 1/2` with the cell `s + ε[-1/2, 1/2]` inside `[0, 1]`, and every
propagator `P` of `τ ↦ K̃_K(s + ετ)` on the cell, `‖P(1/2) - e^{-iH(s)}‖ ≤ C ε^{K+1}`. -/
theorem one_cell_uniform_on (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) {w : ℝ}
    (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) (K : ℕ) :
    ∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 2 →
      (∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), s + ε * τ ∈ Icc (0 : ℝ) 1) →
      ∀ P : ℝ → 𝕄, ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2)) → P (-1 / 2) = 1 →
        (∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
          HasDerivAt P (-I • (corrGen H (PhiOn (Icc 0 1) H) K ε (s + ε * τ) * P τ)) τ) →
        ‖P (1 / 2) - evol (H s) 1‖ ≤ C * ε ^ (K + 1) :=
  one_cell_uniform_on_of_isUnit (H := H) (hH := hH) (hsm := hsm) (K := K)
    (hunit := fun s hs ↦ isUnit_cellAvgL_of_hermitian (hH s hs) hw (hwidth s hs))

/-! ## Theorem 1 on the interval -/

/-- A cell propagator of a generator Hermitian on the closed cell is a contraction at the end. -/
theorem norm_cellProp_le_one' {K P : ℝ → 𝕄} (hK : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), (K τ).IsHermitian)
    (hPc : ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2))) (hP0 : P (-1 / 2) = 1)
    (hP : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt P (-I • (K τ * P τ)) τ) :
    ‖P (1 / 2)‖ ≤ 1 := by
  have hS : ({-1 / 2, 1 / 2} : Set ℝ).Countable := (Set.countable_singleton _).insert _
  have hIoo : ∀ t ∈ Icc (-1 / 2 : ℝ) (1 / 2), t ∉ ({-1 / 2, 1 / 2} : Set ℝ) →
      t ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by
    intro t ht hS
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hS
    exact ⟨lt_of_le_of_ne ht.1 (Ne.symm hS.1), lt_of_le_of_ne ht.2 hS.2⟩
  exact norm_le_one_of_hermitian_off_countable (K := K) (U := P) (a := -1 / 2) (b := 1 / 2) _ hS
    (fun t ht _ ↦ hK t ht) hPc (fun t ht hS ↦ (hP t (hIoo t ht hS)).hasDerivWithinAt)
    (by rw [hP0]; exact norm_one_le') (1 / 2) (by norm_num)

/-- The one-cell bound of Lemma `cell` with constant `C`, as a hypothesis (used to make the constants of
Theorem 1 explicit in the one-cell constant). -/
def OneCellBound (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (K : ℕ) (C : ℝ) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 2 →
    (∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), s + ε * τ ∈ Icc (0 : ℝ) 1) →
    ∀ P : ℝ → 𝕄, ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2)) → P (-1 / 2) = 1 →
      (∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
        HasDerivAt P (-I • (corrGen H Φ K ε (s + ε * τ) * P τ)) τ) →
      ‖P (1 / 2) - evol (H s) 1‖ ≤ C * ε ^ (K + 1)

/-- `global_of_cells_on_abs` with the constant explicit: a one-cell constant `C` gives the global
constant `max C 0`. -/
theorem global_of_cells_on_of_cell (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    {Φ : ℕ → ℝ → 𝕄} (hΦh : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (Φ n s).IsHermitian) (K : ℕ) {C : ℝ}
    (hC : OneCellBound H Φ K C) :
    ∀ T : ℕ, 2 ≤ T → ∀ P : Fin (T - 1) → ℝ → 𝕄,
      (∀ j, ContinuousOn (P j) (Icc (-1 / 2 : ℝ) (1 / 2))) → (∀ j, P j (-1 / 2) = 1) →
      (∀ j, ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt (P j)
        (-I • (corrGen H (Φ) K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T + (1 / T) * τ) *
          P j τ)) τ) →
      ‖orderedProd (T - 1) (fun j ↦ P j (1 / 2)) -
        orderedProd (T - 1) (fun j ↦ evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1)‖ ≤
          max C 0 / T ^ K := by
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
  -- each cell
  have hcell : ∀ j : Fin (T - 1), ‖P j (1 / 2) - evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1‖ ≤
      max C 0 * (1 / T) ^ (K + 1) := by
    intro j
    have hs : ((((j : ℕ) + 1 : ℕ) : ℝ) / T) ∈ Icc (0 : ℝ) 1 := by
      have := hcellin j 0 (by norm_num)
      simpa using this
    have := hC _ hs (1 / T) hε0 hε1 (hcellin j) (P j) (hPc j) (hP0 j) (hP j)
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hε0 _))
  have hΦ : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, (Φ l t).IsHermitian :=
    hΦh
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

/-- `global_of_cells_on`, abstract form: for any correction family `Φ` that is `C^∞` and Hermitian on `[0, 1]` and solves the
cell condition there at every order. -/
theorem global_of_cells_on_abs (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) {Φ : ℕ → ℝ → 𝕄} (hΦsm : ∀ n, ContDiffOn ℝ ∞ (Φ n) (Icc 0 1))
    (hΦh : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (Φ n s).IsHermitian)
    (hΦcell : ∀ q, 1 ≤ q → ∀ s ∈ Icc (0 : ℝ) 1, cellCoeffOn (Icc 0 1) H Φ q s = 0)
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → ∀ P : Fin (T - 1) → ℝ → 𝕄,
      (∀ j, ContinuousOn (P j) (Icc (-1 / 2 : ℝ) (1 / 2))) → (∀ j, P j (-1 / 2) = 1) →
      (∀ j, ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt (P j)
        (-I • (corrGen H (Φ) K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T + (1 / T) * τ) *
          P j τ)) τ) →
      ‖orderedProd (T - 1) (fun j ↦ P j (1 / 2)) -
        orderedProd (T - 1) (fun j ↦ evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1)‖ ≤ C / T ^ K := by
  obtain ⟨C, hC⟩ := one_cell_uniform_on_abs H hH hΦsm hΦh hΦcell hsm K
  exact ⟨max C 0, le_max_right _ _, global_of_cells_on_of_cell H hH hΦh K hC⟩

/-- Non-aliased form of `global_of_cells_on`: the width hypothesis is replaced by invertibility of the cell average
`S(ad_{H(s)})` (`cellAvgL`) for every `s`; see `isUnit_cellAvgL_iff_nonAliased`. -/
theorem global_of_cells_on_of_isUnit (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s)))
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → ∀ P : Fin (T - 1) → ℝ → 𝕄,
      (∀ j, ContinuousOn (P j) (Icc (-1 / 2 : ℝ) (1 / 2))) → (∀ j, P j (-1 / 2) = 1) →
      (∀ j, ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt (P j)
        (-I • (corrGen H (PhiOn (Icc 0 1) H) K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T + (1 / T) * τ) *
          P j τ)) τ) →
      ‖orderedProd (T - 1) (fun j ↦ P j (1 / 2)) -
        orderedProd (T - 1) (fun j ↦ evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1)‖ ≤ C / T ^ K :=
  global_of_cells_on_abs (H := H) (hH := hH) (hsm := hsm) (K := K)
    (hΦsm := contDiffOn_PhiOn_of_isUnit (uniqueDiffOn_Icc zero_lt_one) H hunit hsm)
    (hΦh := PhiOn_isHermitian_of_isUnit H hH hunit) (hΦcell := cellCoeffOn_PhiOn_eq_zero_of_isUnit H hunit)

/-- **Theorem 1, global bound, given the cell propagators, on `[0, 1]`.** -/
theorem global_of_cells_on (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) {w : ℝ}
    (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → ∀ P : Fin (T - 1) → ℝ → 𝕄,
      (∀ j, ContinuousOn (P j) (Icc (-1 / 2 : ℝ) (1 / 2))) → (∀ j, P j (-1 / 2) = 1) →
      (∀ j, ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt (P j)
        (-I • (corrGen H (PhiOn (Icc 0 1) H) K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T + (1 / T) * τ) *
          P j τ)) τ) →
      ‖orderedProd (T - 1) (fun j ↦ P j (1 / 2)) -
        orderedProd (T - 1) (fun j ↦ evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1)‖ ≤ C / T ^ K :=
  global_of_cells_on_of_isUnit (H := H) (hH := hH) (hsm := hsm) (K := K)
    (hunit := fun s hs ↦ isUnit_cellAvgL_of_hermitian (hH s hs) hw (hwidth s hs))

/-- `all_orders_global_on_abs` with the constant explicit: a one-cell constant `C` gives `max C 0`. -/
theorem all_orders_global_on_of_cell (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    {Φ : ℕ → ℝ → 𝕄} (hΦsm : ∀ n, ContDiffOn ℝ ∞ (Φ n) (Icc 0 1))
    (hΦh : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (Φ n s).IsHermitian)
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) (K : ℕ) {C₁ : ℝ} (hC₁ : OneCellBound H Φ K C₁) :
    ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄,
      IsEvolution (fun t ↦ corrGen H (Φ) K (1 / T) (t / T)) U 0 T →
      ‖orderedProd (T - 1) (fun j ↦ evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) -
        U ((T : ℝ) - 1 / 2) * star (U (1 / 2))‖ ≤ max C₁ 0 / T ^ K := by
  have hC := global_of_cells_on_of_cell H hH hΦh K hC₁
  intro T hT U hU
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by linarith
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  set G : ℝ → 𝕄 := fun t ↦ corrGen H (Φ) K (1 / T) (t / T) with hGdef
  have hmaps : MapsTo (fun t : ℝ ↦ t / T) (Icc 0 T) (Icc 0 1) := fun t ht ↦
    ⟨div_nonneg ht.1 hTpos.le, (div_le_one hTpos).mpr ht.2⟩
  have hGherm : ∀ t ∈ Icc (0 : ℝ) T, (G t).IsHermitian := fun t ht ↦
    corrGen_isHermitian_on hH hΦh K _ (hmaps ht)
  have hGc : ContinuousOn G (Icc 0 T) :=
    (continuousOn_corrGen hsm hΦsm K _).comp
      (continuous_id.div_const _).continuousOn hmaps
  -- the cell propagators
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

/-- `all_orders_global_on`, abstract form: for any correction family `Φ` that is `C^∞` and Hermitian on `[0, 1]` and solves the
cell condition there at every order. -/
theorem all_orders_global_on_abs (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) {Φ : ℕ → ℝ → 𝕄} (hΦsm : ∀ n, ContDiffOn ℝ ∞ (Φ n) (Icc 0 1))
    (hΦh : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (Φ n s).IsHermitian)
    (hΦcell : ∀ q, 1 ≤ q → ∀ s ∈ Icc (0 : ℝ) 1, cellCoeffOn (Icc 0 1) H Φ q s = 0)
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄,
      IsEvolution (fun t ↦ corrGen H (Φ) K (1 / T) (t / T)) U 0 T →
      ‖orderedProd (T - 1) (fun j ↦ evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) -
        U ((T : ℝ) - 1 / 2) * star (U (1 / 2))‖ ≤ C / T ^ K := by
  obtain ⟨C, hC⟩ := one_cell_uniform_on_abs H hH hΦsm hΦh hΦcell hsm K
  exact ⟨max C 0, le_max_right _ _, all_orders_global_on_of_cell H hH hΦsm hΦh hsm K hC⟩

/-- Non-aliased form of `all_orders_global_on`: the width hypothesis is replaced by invertibility of the cell average
`S(ad_{H(s)})` (`cellAvgL`) for every `s`; see `isUnit_cellAvgL_iff_nonAliased`. -/
theorem all_orders_global_on_of_isUnit (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s)))
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄,
      IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T →
      ‖orderedProd (T - 1) (fun j ↦ evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) -
        U ((T : ℝ) - 1 / 2) * star (U (1 / 2))‖ ≤ C / T ^ K :=
  all_orders_global_on_abs (H := H) (hH := hH) (hsm := hsm) (K := K)
    (hΦsm := contDiffOn_PhiOn_of_isUnit (uniqueDiffOn_Icc zero_lt_one) H hunit hsm)
    (hΦh := PhiOn_isHermitian_of_isUnit H hH hunit) (hΦcell := cellCoeffOn_PhiOn_eq_zero_of_isUnit H hunit)

/-- **Theorem 1 (all orders), first inequality, hypotheses only on `[0, 1]`.** For `H` Hermitian,
`C^∞` and of width `w < 2π` on `[0, 1]`, with the corrections `Φ = PhiOn (Icc 0 1) H` of Definition 1
(derivatives within `[0, 1]`), there is `C_K` such that for every `T ≥ 2` and every evolution `Ũ_K`
of `t ↦ K̃_K(t/T) = H(t/T) + Σ_{n=1}^{K} T^{-n} Φₙ(t/T)` on `[0, T]`,
`‖∏_{j=1}^{T-1} e^{-iH(j/T)} - Ũ_K(T - 1/2) Ũ_K(1/2)⁻¹‖ ≤ C_K / T^K`. -/
theorem all_orders_global_on (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) {w : ℝ}
    (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄,
      IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T →
      ‖orderedProd (T - 1) (fun j ↦ evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) -
        U ((T : ℝ) - 1 / 2) * star (U (1 / 2))‖ ≤ C / T ^ K :=
  all_orders_global_on_of_isUnit (H := H) (hH := hH) (hsm := hsm) (K := K)
    (hunit := fun s hs ↦ isUnit_cellAvgL_of_hermitian (hH s hs) hw (hwidth s hs))

/-- `all_orders_global_halfstep_on_abs` with the constant explicit. -/
theorem all_orders_global_halfstep_on_of_cell (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    {Φ : ℕ → ℝ → 𝕄} (hΦsm : ∀ n, ContDiffOn ℝ ∞ (Φ n) (Icc 0 1))
    (hΦh : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (Φ n s).IsHermitian)
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) (K : ℕ) {C₁ : ℝ} (hC₁ : OneCellBound H Φ K C₁) :
    ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄,
      IsEvolution (fun t ↦ corrGen H (Φ) K (1 / T) (t / T)) U 0 T →
      ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) -
        (evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T))) * U T *
          (star (U (1 / 2)) * evol (H 0) (1 / 2))‖ ≤ max C₁ 0 / T ^ K := by
  have hC := all_orders_global_on_of_cell H hH hΦsm hΦh hsm K hC₁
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

/-- `all_orders_global_halfstep_on`, abstract form: for any correction family `Φ` that is `C^∞` and Hermitian on `[0, 1]` and solves the
cell condition there at every order. -/
theorem all_orders_global_halfstep_on_abs (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    {Φ : ℕ → ℝ → 𝕄} (hΦsm : ∀ n, ContDiffOn ℝ ∞ (Φ n) (Icc 0 1))
    (hΦh : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (Φ n s).IsHermitian)
    (hΦcell : ∀ q, 1 ≤ q → ∀ s ∈ Icc (0 : ℝ) 1, cellCoeffOn (Icc 0 1) H Φ q s = 0)
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄,
      IsEvolution (fun t ↦ corrGen H (Φ) K (1 / T) (t / T)) U 0 T →
      ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) -
        (evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T))) * U T *
          (star (U (1 / 2)) * evol (H 0) (1 / 2))‖ ≤ C / T ^ K := by
  obtain ⟨C, hC⟩ := one_cell_uniform_on_abs H hH hΦsm hΦh hΦcell hsm K
  exact ⟨max C 0, le_max_right _ _, all_orders_global_halfstep_on_of_cell H hH hΦsm hΦh hsm K hC⟩

/-- Non-aliased form of `all_orders_global_halfstep_on`: the width hypothesis is replaced by invertibility of the cell average
`S(ad_{H(s)})` (`cellAvgL`) for every `s`; see `isUnit_cellAvgL_iff_nonAliased`. -/
theorem all_orders_global_halfstep_on_of_isUnit (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s)))
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄,
      IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T →
      ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) -
        (evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T))) * U T *
          (star (U (1 / 2)) * evol (H 0) (1 / 2))‖ ≤ C / T ^ K :=
  all_orders_global_halfstep_on_abs (H := H) (hH := hH) (hsm := hsm) (K := K)
    (hΦsm := contDiffOn_PhiOn_of_isUnit (uniqueDiffOn_Icc zero_lt_one) H hunit hsm)
    (hΦh := PhiOn_isHermitian_of_isUnit H hH hunit) (hΦcell := cellCoeffOn_PhiOn_eq_zero_of_isUnit H hunit)

/-- **Theorem 1 (all orders), half-step form, hypotheses only on `[0, 1]`.** With
`V(T) = e^{-iH(1)/2} e^{-iH((T-1)/T)} ⋯ e^{-iH(0)} e^{iH(0)/2}` (the library's `unitProduct`),
`F₀ = Ũ_K(1/2 ← 0)⁻¹ e^{-iH(0)/2}` and `F₁ = e^{-iH(1)/2} Ũ_K(T ← T - 1/2)⁻¹` (inverses written
as adjoints): `‖V(T) - F₁ Ũ_K(T) F₀‖ ≤ C_K / T^K` for every evolution `Ũ_K` of `t ↦ K̃_K(t/T)` on
`[0, T]`, `T ≥ 2`, with the constant of `all_orders_global_on`. -/
theorem all_orders_global_halfstep_on (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄,
      IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T →
      ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) -
        (evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T))) * U T *
          (star (U (1 / 2)) * evol (H 0) (1 / 2))‖ ≤ C / T ^ K :=
  all_orders_global_halfstep_on_of_isUnit (H := H) (hH := hH) (hsm := hsm) (K := K)
    (hunit := fun s hs ↦ isUnit_cellAvgL_of_hermitian (hH s hs) hw (hwidth s hs))

/-! ## Theorem 1, bundled -/

/-- Non-aliased form of `thm_all`: the width hypothesis is replaced by invertibility of the cell average
`S(ad_{H(s)})` (`cellAvgL`) for every `s`; see `isUnit_cellAvgL_iff_nonAliased`. -/
theorem thm_all_of_isUnit (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s)))
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) :
    (∀ n, ContDiffOn ℝ ∞ (PhiOn (Icc 0 1) H n) (Icc 0 1)) ∧
      (∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (PhiOn (Icc 0 1) H n s).IsHermitian) ∧
      (∀ q, 1 ≤ q → ∀ s ∈ Icc (0 : ℝ) 1, cellCoeffOn (Icc 0 1) H (PhiOn (Icc 0 1) H) q s = 0) ∧
      (∀ (Ψ : ℕ → ℝ → 𝕄) (K : ℕ),
        (∀ n, 1 ≤ n → n ≤ K → ∀ s ∈ Icc (0 : ℝ) 1, cellCoeffOn (Icc 0 1) H Ψ n s = 0) →
        ∀ n, 1 ≤ n → n ≤ K → EqOn (Ψ n) (PhiOn (Icc 0 1) H n) (Icc 0 1)) ∧
      (∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄,
        IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T →
        ‖orderedProd (T - 1) (fun j ↦ evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) -
          U ((T : ℝ) - 1 / 2) * star (U (1 / 2))‖ ≤ C / T ^ K ∧
        ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) -
          (evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T))) * U T *
            (star (U (1 / 2)) * evol (H 0) (1 / 2))‖ ≤ C / T ^ K) := by
  obtain ⟨h1, h2, h3, h4⟩ := all_orders_interval_of_isUnit H hH hunit hsm
  refine ⟨h1, h2, h3, h4, fun K ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := all_orders_global_on_of_isUnit H hH hunit hsm K
  obtain ⟨C', hC0', hC'⟩ := all_orders_global_halfstep_on_of_isUnit H hH hunit hsm K
  refine ⟨max C C', le_trans hC0 (le_max_left _ _), fun T hT U hU ↦ ⟨?_, ?_⟩⟩
  · exact (hC T hT U hU).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact (hC' T hT U hU).trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))

/-- **Theorem `all` of `allorders.tex`, bundled, hypotheses only on `[0, 1]`.** For `H` Hermitian,
`C^∞` and of width `w < 2π` on `[0, 1]`, with the corrections `Φ = PhiOn (Icc 0 1) H` of Definition 1:
(i) every `Φₙ` is `C^∞` on `[0, 1]`; (ii) Hermitian; (iii) every cell coefficient `c_q`, `q ≥ 1`,
vanishes on `[0, 1]`; (iv) uniqueness: any `Ψ` with `c_1 = ⋯ = c_K = 0` on `[0, 1]` agrees with `Φ`
through order `K` on `[0, 1]`; (v) for every `K` there is `C_K` such that for every `T ≥ 2` and every
evolution `Ũ_K` of `t ↦ K̃_K(t/T)` on `[0, T]`,
`‖∏_{j=1}^{T-1} e^{-iH(j/T)} - Ũ_K(T - 1/2) Ũ_K(1/2)⁻¹‖ ≤ C_K / T^K` and
`‖V(T) - F₁ Ũ_K(T) F₀‖ ≤ C_K / T^K` (`F₀ = Ũ_K(1/2)⁻¹ e^{-iH(0)/2}`, `F₁ = e^{-iH(1)/2} Ũ_K(T ← T-1/2)⁻¹`).
The finite classes `Φₙ ∈ C^{K+1-n}` under `H ∈ C^{K+1}` are `all_orders_interval_finite`; the Magnus
form of the recursion is `PhiMagnus_eq_PhiOn` (`AllOrdersMagnus`). -/
theorem thm_all (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) {w : ℝ}
    (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) :
    (∀ n, ContDiffOn ℝ ∞ (PhiOn (Icc 0 1) H n) (Icc 0 1)) ∧
      (∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (PhiOn (Icc 0 1) H n s).IsHermitian) ∧
      (∀ q, 1 ≤ q → ∀ s ∈ Icc (0 : ℝ) 1, cellCoeffOn (Icc 0 1) H (PhiOn (Icc 0 1) H) q s = 0) ∧
      (∀ (Ψ : ℕ → ℝ → 𝕄) (K : ℕ),
        (∀ n, 1 ≤ n → n ≤ K → ∀ s ∈ Icc (0 : ℝ) 1, cellCoeffOn (Icc 0 1) H Ψ n s = 0) →
        ∀ n, 1 ≤ n → n ≤ K → EqOn (Ψ n) (PhiOn (Icc 0 1) H n) (Icc 0 1)) ∧
      (∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄,
        IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T →
        ‖orderedProd (T - 1) (fun j ↦ evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) -
          U ((T : ℝ) - 1 / 2) * star (U (1 / 2))‖ ≤ C / T ^ K ∧
        ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) -
          (evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T))) * U T *
            (star (U (1 / 2)) * evol (H 0) (1 / 2))‖ ≤ C / T ^ K) :=
  thm_all_of_isUnit (H := H) (hH := hH) (hsm := hsm)
    (hunit := fun s hs ↦ isUnit_cellAvgL_of_hermitian (hH s hs) hw (hwidth s hs))

end RoundedClocksExt
