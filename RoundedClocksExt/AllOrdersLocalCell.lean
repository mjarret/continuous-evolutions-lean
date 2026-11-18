/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersFold

/-!
# Lemma `cell` on an arbitrary interval (resonance.tex, Lemma `loc`)

The finite-regularity chain of `AllOrdersFiniteAnalytic.lean` and the dimension-free one-cell theorem of
`AllOrdersQuantThmAllFinite.lean`, with `[0, 1]` replaced by an arbitrary interval `I = [lo, hi]`
(`lo < hi`) and the corrections built from `H` on `I` (`PhiOn (Icc lo hi) H`). The proofs are the same:
only the jet of `H` within `I` at the sample enters. `one_cell_uniform_dimfree_finite_I` is Lemma `loc` with a
constant depending only on `K`, the width bound `w < 2π` and the derivative bound `b` on `I`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ


/-- **Crude Taylor remainder of order `n`, derivatives within `[0, 1]`, for `f ∈ C^{n+1}([0, 1])`.** -/
theorem norm_taylor_remainder_within_le_finite_I {lo hi : ℝ} (hlh : lo < hi) {f : ℝ → 𝕄} :
    ∀ (n : ℕ), ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f (Icc lo hi) → ∀ {C : ℝ},
      (∀ y ∈ Icc lo hi, ‖iteratedDerivWithin (n + 1) f (Icc lo hi) y‖ ≤ C) →
      ∀ a ∈ Icc lo hi, ∀ x ∈ Icc lo hi,
        ‖f x - ∑ k ∈ Finset.range (n + 1),
          ((x - a) ^ k / k.factorial : ℝ) • iteratedDerivWithin k f (Icc lo hi) a‖
          ≤ C * |x - a| ^ (n + 1) := by
  have hD : UniqueDiffOn ℝ (Icc lo hi) := uniqueDiffOn_Icc hlh
  intro n
  induction n generalizing f with
  | zero =>
    intro hf C hC a ha x hx
    simp only [zero_add, Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, one_smul, iteratedDerivWithin_zero, pow_one]
    have hsub := Set.uIcc_subset_Icc ha hx
    have hdiff : DifferentiableOn ℝ f (Icc lo hi) := hf.differentiableOn (by simp)
    have h := (convex_uIcc a x).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := derivWithin f (Icc lo hi)) (C := C)
      (fun t ht ↦ (hdiff t (hsub ht)).hasDerivWithinAt.mono hsub)
      (fun t ht ↦ by
        have := hC t (hsub ht)
        rwa [iteratedDerivWithin_one] at this)
      Set.left_mem_uIcc Set.right_mem_uIcc
    simpa only [Real.norm_eq_abs] using h
  | succ n ih =>
    intro hf C hC a ha x hx
    have hf2 : ContDiffOn ℝ (((n + 1 : ℕ) : WithTop ℕ∞) + 1) f (Icc lo hi) := by
      exact_mod_cast hf
    have hdiff : DifferentiableOn ℝ f (Icc lo hi) := ((contDiffOn_succ_iff_derivWithin hD).1 hf2).1
    have hf' : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (derivWithin f (Icc lo hi)) (Icc lo hi) :=
      ((contDiffOn_succ_iff_derivWithin hD).1 hf2).2.2
    have hC' : ∀ y ∈ Icc lo hi,
        ‖iteratedDerivWithin (n + 1) (derivWithin f (Icc lo hi)) (Icc lo hi) y‖ ≤ C := fun y hy ↦ by
      rw [← iteratedDerivWithin_succ']; exact hC y hy
    set R : ℝ → 𝕄 := fun x ↦ f x - (∑ j ∈ Finset.range (n + 1),
      ((x - a) ^ (j + 1) / (j + 1).factorial : ℝ) • iteratedDerivWithin (j + 1) f (Icc lo hi) a + f a)
      with hRdef
    have hRx : ∀ x, f x - ∑ k ∈ Finset.range (n + 1 + 1),
        ((x - a) ^ k / k.factorial : ℝ) • iteratedDerivWithin k f (Icc lo hi) a = R x := by
      intro x
      simp only [hRdef, Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one,
        div_one, one_smul, iteratedDerivWithin_zero]
    have hsum : ∀ t, HasDerivAt (fun x ↦ ∑ j ∈ Finset.range (n + 1),
        ((x - a) ^ (j + 1) / (j + 1).factorial : ℝ) • iteratedDerivWithin (j + 1) f (Icc lo hi) a)
        (∑ j ∈ Finset.range (n + 1),
          ((t - a) ^ j / j.factorial : ℝ) • iteratedDerivWithin (j + 1) f (Icc lo hi) a)
        t := fun t ↦ by
      have h := HasDerivAt.sum (u := Finset.range (n + 1))
        (A := fun j x ↦ ((x - a) ^ (j + 1) / (j + 1).factorial : ℝ) •
          iteratedDerivWithin (j + 1) f (Icc lo hi) a)
        (A' := fun j ↦ ((t - a) ^ j / j.factorial : ℝ) • iteratedDerivWithin (j + 1) f (Icc lo hi) a)
        (fun j _ ↦ hasDerivAt_taylor_term a _ j t)
      convert h using 1
      funext x
      simp only [Finset.sum_apply]
    have hR' : ∀ t ∈ Icc lo hi, HasDerivWithinAt R (derivWithin f (Icc lo hi) t -
        ∑ j ∈ Finset.range (n + 1),
          ((t - a) ^ j / j.factorial : ℝ) • iteratedDerivWithin (j + 1) f (Icc lo hi) a)
        (Icc lo hi) t := fun t ht ↦
      (hdiff t ht).hasDerivWithinAt.sub ((hsum t).add_const (f a)).hasDerivWithinAt
    have hRa : R a = 0 := by
      simp only [hRdef, sub_self, zero_pow (Nat.succ_ne_zero _), zero_div, zero_smul,
        Finset.sum_const_zero, zero_add]
    have hsub := Set.uIcc_subset_Icc ha hx
    have hbound : ∀ t ∈ uIcc a x, ‖derivWithin f (Icc lo hi) t - ∑ j ∈ Finset.range (n + 1),
        ((t - a) ^ j / j.factorial : ℝ) • iteratedDerivWithin (j + 1) f (Icc lo hi) a‖ ≤
          C * |x - a| ^ (n + 1) := by
      intro t ht
      have h := ih hf' hC' a ha t (hsub ht)
      simp_rw [← iteratedDerivWithin_succ'] at h
      refine h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
        (Set.abs_sub_left_of_mem_uIcc ht) _) ?_)
      exact (norm_nonneg _).trans (hC lo (left_mem_Icc.mpr hlh.le))
    have h := (convex_uIcc a x).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := R) (C := C * |x - a| ^ (n + 1)) (fun t ht ↦ (hR' t (hsub ht)).mono hsub) hbound
      Set.left_mem_uIcc Set.right_mem_uIcc
    rw [hRa, sub_zero, Real.norm_eq_abs] at h
    rw [hRx]
    refine h.trans_eq ?_
    ring

/-- **The remainder of the corrected generator on `[0, 1]`, finite regularity:** `H ∈ C^{K+1}`,
`Φₙ ∈ C^{K+1-n}` for `1 ≤ n ≤ K`. -/
theorem norm_corrGen_remainder_within_le_finite_I {lo hi : ℝ} (hlh : lo < hi) {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} (K : ℕ)
    (hH : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc lo hi))
    (hΦ : ∀ n ∈ Finset.Icc 1 K, ContDiffOn ℝ ((K - n + 1 : ℕ) : WithTop ℕ∞) (Φ n) (Icc lo hi))
    {CH : ℝ} {CΦ : ℕ → ℝ}
    (hCH : ∀ y ∈ Icc lo hi, ‖iteratedDerivWithin (K + 1) H (Icc lo hi) y‖ ≤ CH)
    (hCΦ : ∀ n ∈ Finset.Icc 1 K, ∀ y ∈ Icc lo hi,
      ‖iteratedDerivWithin (K - n + 1) (Φ n) (Icc lo hi) y‖ ≤ CΦ n)
    {ε s τ : ℝ} (hε0 : 0 ≤ ε) (hτ : |τ| ≤ 1 / 2) (hs : s ∈ Icc lo hi)
    (hx : s + ε * τ ∈ Icc lo hi) :
    ‖corrGen H Φ K ε (s + ε * τ) -
      (H s + ∑ m ∈ Finset.Icc 1 K, (ε ^ m) • vCoeffOn (Icc lo hi) H Φ m s τ)‖ ≤
      (CH + ∑ n ∈ Finset.Icc 1 K, CΦ n) * ε ^ (K + 1) := by
  have hx' : s + ε * τ - s = ε * τ := add_sub_cancel_left s (ε * τ)
  have hετ : |ε * τ| ≤ ε := by
    rw [abs_mul, abs_of_nonneg hε0]
    nlinarith [abs_nonneg τ]
  have hετ0 : 0 ≤ |ε * τ| := abs_nonneg _
  have h1 := norm_taylor_remainder_within_le_finite_I hlh K hH hCH s hs (s + ε * τ) hx
  rw [hx'] at h1
  have h2 : ∀ n ∈ Finset.Icc 1 K, ‖Φ n (s + ε * τ) - ∑ k ∈ Finset.range (K - n + 1),
      ((ε * τ) ^ k / k.factorial : ℝ) • iteratedDerivWithin k (Φ n) (Icc lo hi) s‖ ≤
        CΦ n * |ε * τ| ^ (K - n + 1) := fun n hn ↦ by
    have := norm_taylor_remainder_within_le_finite_I hlh (K - n) (hΦ n hn) (hCΦ n hn) s hs (s + ε * τ) hx
    rwa [hx'] at this
  rw [← taylor_poly_eq_vCoeffOn (Icc lo hi) H Φ K ε s τ]
  have hdec : corrGen H Φ K ε (s + ε * τ) -
      ((∑ k ∈ Finset.range (K + 1),
        ((ε * τ) ^ k / k.factorial : ℝ) • iteratedDerivWithin k H (Icc lo hi) s) +
        ∑ n ∈ Finset.Icc 1 K, (ε ^ n) • ∑ k ∈ Finset.range (K - n + 1),
          ((ε * τ) ^ k / k.factorial : ℝ) • iteratedDerivWithin k (Φ n) (Icc lo hi) s) =
      (H (s + ε * τ) - ∑ k ∈ Finset.range (K + 1),
        ((ε * τ) ^ k / k.factorial : ℝ) • iteratedDerivWithin k H (Icc lo hi) s) +
      ∑ n ∈ Finset.Icc 1 K, (ε ^ n) • (Φ n (s + ε * τ) - ∑ k ∈ Finset.range (K - n + 1),
        ((ε * τ) ^ k / k.factorial : ℝ) • iteratedDerivWithin k (Φ n) (Icc lo hi) s) := by
    unfold corrGen
    simp only [smul_sub, Finset.sum_sub_distrib]
    abel
  rw [hdec]
  have hCH0 : 0 ≤ CH := (norm_nonneg _).trans (hCH lo (left_mem_Icc.mpr hlh.le))
  have hεK : |ε * τ| ^ (K + 1) ≤ ε ^ (K + 1) := pow_le_pow_left₀ hετ0 hετ _
  have hterm : ∀ n ∈ Finset.Icc 1 K, ‖(ε ^ n) • (Φ n (s + ε * τ) -
      ∑ k ∈ Finset.range (K - n + 1),
        ((ε * τ) ^ k / k.factorial : ℝ) • iteratedDerivWithin k (Φ n) (Icc lo hi) s)‖
        ≤ CΦ n * ε ^ (K + 1) := by
    intro n hn
    have hnK := (Finset.mem_Icc.mp hn).2
    have hC0 : 0 ≤ CΦ n := (norm_nonneg _).trans (hCΦ n hn lo (left_mem_Icc.mpr hlh.le))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hε0 n)]
    refine (mul_le_mul_of_nonneg_left (h2 n hn) (pow_nonneg hε0 n)).trans ?_
    have hpow : |ε * τ| ^ (K - n + 1) ≤ ε ^ (K - n + 1) := pow_le_pow_left₀ hετ0 hετ _
    calc ε ^ n * (CΦ n * |ε * τ| ^ (K - n + 1)) ≤ ε ^ n * (CΦ n * ε ^ (K - n + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hC0) (pow_nonneg hε0 n)
      _ = CΦ n * ε ^ (K + 1) := by
          rw [show K + 1 = n + (K - n + 1) by omega, pow_add]; ring
  calc ‖(H (s + ε * τ) - ∑ k ∈ Finset.range (K + 1),
        ((ε * τ) ^ k / k.factorial : ℝ) • iteratedDerivWithin k H (Icc lo hi) s) +
      ∑ n ∈ Finset.Icc 1 K, (ε ^ n) • (Φ n (s + ε * τ) - ∑ k ∈ Finset.range (K - n + 1),
        ((ε * τ) ^ k / k.factorial : ℝ) • iteratedDerivWithin k (Φ n) (Icc lo hi) s)‖
      ≤ CH * |ε * τ| ^ (K + 1) + ∑ n ∈ Finset.Icc 1 K, CΦ n * ε ^ (K + 1) :=
        (norm_add_le _ _).trans (add_le_add h1 ((norm_sum_le _ _).trans
          (Finset.sum_le_sum hterm)))
    _ ≤ CH * ε ^ (K + 1) + ∑ n ∈ Finset.Icc 1 K, CΦ n * ε ^ (K + 1) :=
        add_le_add (mul_le_mul_of_nonneg_left hεK hCH0) le_rfl
    _ = (CH + ∑ n ∈ Finset.Icc 1 K, CΦ n) * ε ^ (K + 1) := by
        rw [add_mul, Finset.sum_mul]

/-! ## Lemma `cell` on `[0, 1]`, finite regularity -/

/-- **Lemma `cell`, interaction picture, on `[0, 1]`, finite regularity.** -/
theorem one_cell_interaction_on_finite_I {lo hi : ℝ} (hlh : lo < hi) {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} {s : ℝ}
    (hH : ∀ t ∈ Icc lo hi, (H t).IsHermitian) (hΦ : ∀ l, ∀ t ∈ Icc lo hi, (Φ l t).IsHermitian)
    {K : ℕ} (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc lo hi))
    (hΦsm : ∀ n ∈ Finset.Icc 1 K, ContDiffOn ℝ ((K - n + 1 : ℕ) : WithTop ℕ∞) (Φ n) (Icc lo hi))
    (hc : ∀ q, 1 ≤ q → q ≤ K → cellCoeffOn (Icc lo hi) H Φ q s = 0)
    {M : ℕ → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hM : ∀ m, 1 ≤ m → m ≤ K → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      ‖uCoeffOn (Icc lo hi) H Φ m s τ‖ ≤ M m)
    (hMB : ∑ m ∈ Finset.range K, M (m + 1) ≤ B) {CH : ℝ} {CΦ : ℕ → ℝ}
    (hCH : ∀ y ∈ Icc lo hi, ‖iteratedDerivWithin (K + 1) H (Icc lo hi) y‖ ≤ CH)
    (hCΦ : ∀ n ∈ Finset.Icc 1 K, ∀ y ∈ Icc lo hi,
      ‖iteratedDerivWithin (K - n + 1) (Φ n) (Icc lo hi) y‖ ≤ CΦ n)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hs : s ∈ Icc lo hi)
    (hcell : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), s + ε * τ ∈ Icc lo hi)
    {U : ℝ → 𝕄} (hUc : ContinuousOn U (Icc (-1 / 2 : ℝ) (1 / 2))) (hU0 : U (-1 / 2) = 1)
    (hU : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt U (-I • (interGen H Φ K ε s τ * U τ)) τ) :
    ‖U (1 / 2) - 1‖ ≤ (CH + ∑ n ∈ Finset.Icc 1 K, CΦ n) * ε ^ (K + 1) +
      (Real.exp B - 1) * ε ^ (K + 1) / (1 - ε) := by
  refine one_cell_interaction_gen (g := fun m τ ↦ uCoeffOn (Icc lo hi) H Φ m s τ)
    (fun m ↦ continuous_uCoeffOn _ H Φ m s) (fun m τ ↦ uCoeffOn_isHermitian hH hΦ m hs τ)
    (K := K) hc hB0 hM hMB hε0 hε1
    (fun τ hτ ↦ conjH_isHermitian (hH s hs)
      ((corrGen_isHermitian_on hH hΦ K ε (hcell τ hτ)).sub (hH s hs)) τ)
    (η := (CH + ∑ n ∈ Finset.Icc 1 K, CΦ n) * ε ^ (K + 1)) (fun τ hτ ↦ ?_) hUc hU0 hU
  change ‖interGen H Φ K ε s τ -
    ∑ m ∈ Finset.range K, (ε ^ (m + 1)) • uCoeffOn (Icc lo hi) H Φ (m + 1) s τ‖ ≤ _
  rw [norm_interGen_sub_eq_on (Icc lo hi) H Φ K ε s τ (hH s hs)]
  exact norm_corrGen_remainder_within_le_finite_I hlh K hsm hΦsm hCH hCΦ hε0
    (abs_le.mpr ⟨by linarith [hτ.1], hτ.2⟩) hs (hcell τ hτ)

/-- **Lemma `cell`, on `[0, 1]`, finite regularity.** -/
theorem one_cell_on_finite_I {lo hi : ℝ} (hlh : lo < hi) {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} {s : ℝ}
    (hH : ∀ t ∈ Icc lo hi, (H t).IsHermitian) (hΦ : ∀ l, ∀ t ∈ Icc lo hi, (Φ l t).IsHermitian)
    {K : ℕ} (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc lo hi))
    (hΦsm : ∀ n ∈ Finset.Icc 1 K, ContDiffOn ℝ ((K - n + 1 : ℕ) : WithTop ℕ∞) (Φ n) (Icc lo hi))
    (hc : ∀ q, 1 ≤ q → q ≤ K → cellCoeffOn (Icc lo hi) H Φ q s = 0)
    {M : ℕ → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hM : ∀ m, 1 ≤ m → m ≤ K → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      ‖uCoeffOn (Icc lo hi) H Φ m s τ‖ ≤ M m)
    (hMB : ∑ m ∈ Finset.range K, M (m + 1) ≤ B) {CH : ℝ} {CΦ : ℕ → ℝ}
    (hCH : ∀ y ∈ Icc lo hi, ‖iteratedDerivWithin (K + 1) H (Icc lo hi) y‖ ≤ CH)
    (hCΦ : ∀ n ∈ Finset.Icc 1 K, ∀ y ∈ Icc lo hi,
      ‖iteratedDerivWithin (K - n + 1) (Φ n) (Icc lo hi) y‖ ≤ CΦ n)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hs : s ∈ Icc lo hi)
    (hcell : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), s + ε * τ ∈ Icc lo hi)
    {P : ℝ → 𝕄} (hPc : ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2))) (hP0 : P (-1 / 2) = 1)
    (hP : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt P (-I • (corrGen H Φ K ε (s + ε * τ) * P τ)) τ) :
    ‖P (1 / 2) - evol (H s) 1‖ ≤ (CH + ∑ n ∈ Finset.Icc 1 K, CΦ n) * ε ^ (K + 1) +
      (Real.exp B - 1) * ε ^ (K + 1) / (1 - ε) := by
  have hU := one_cell_interaction_on_finite_I hlh (U := interPict (H s) P) hH hΦ hsm hΦsm hc hB0 hM hMB
    hCH hCΦ hε0 hε1 hs hcell (continuousOn_interPict _ hPc) (interPict_start _ hP0)
    (fun τ hτ ↦ hasDerivAt_interPict (G := H s) (K := fun τ ↦ corrGen H Φ K ε (s + ε * τ))
      (hP τ hτ))
  rw [cellProp_sub_evol, norm_evol_mul_mul_evol (hH s hs) (hH s hs)]
  exact hU

/-- `Φₙ ∈ C^{K+1-n}([0, 1])` for `1 ≤ n ≤ K`, in the form used below. -/
theorem contDiffOn_PhiOn_Icc_finite_I {lo hi : ℝ} (hlh : lo < hi) (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc lo hi, (H s).IsHermitian)
    {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc lo hi) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (K : ℕ) (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc lo hi)) :
    ∀ n ∈ Finset.Icc 1 K,
      ContDiffOn ℝ ((K - n + 1 : ℕ) : WithTop ℕ∞) (PhiOn (Icc lo hi) H n) (Icc lo hi) := by
  intro n hn
  have hnK := (Finset.mem_Icc.mp hn).2
  have h := contDiffOn_PhiOn_finite (uniqueDiffOn_Icc hlh) H hH hw hwidth K hsm n hnK
  rwa [show K + 1 - n = K - n + 1 by omega] at h


/-- **Lemma `cell` with dimension-free constants (finite class):** for every `K`, every width
`0 ≤ w < 2π` and every `b ≥ 0` there is `C` such that for EVERY dimension `d` and every
`H ∈ C^{K+1}([0, 1])` Hermitian of width `≤ w` with `‖H^{(m)}‖ ≤ b` on `[0, 1]` for `1 ≤ m ≤ K + 1`,
every cell propagator of `K̃_K` satisfies `‖P(1/2) - e^{-iH(s)}‖ ≤ C ε^{K+1}`. -/
theorem one_cell_uniform_dimfree_finite_I (K : ℕ) {w : ℝ} (hw : w < 2 * π) (hw0 : 0 ≤ w) {b : ℝ}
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
  -- the dimension-free constants of Lemma `reg`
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
  refine ⟨(b + ∑ n ∈ Finset.Icc 1 K, CΦ n) + 2 * (Real.exp B - 1), ?_⟩
  intro lo hi hlh d _ H hH hwidth hsm hb s hs ε hε0 hε1 hcell P hPc hP0 hP
  have hD : UniqueDiffOn ℝ (Icc lo hi) := uniqueDiffOn_Icc hlh
  have hwD : ∀ x ∈ Icc lo hi, ‖adL (H x)‖ ≤ w := fun x hx ↦
    norm_adL_le_of_eigenvalues (hH x hx) hw0 (hwidth x hx)
  have hΦsm := contDiffOn_PhiOn_Icc_finite_I hlh H hH hw hwidth K hsm
  have hΦ : ∀ l, ∀ t ∈ Icc lo hi, (PhiOn (Icc lo hi) H l t).IsHermitian :=
    PhiOn_isHermitian H hH hw hwidth
  -- the derivative bounds of the corrections, from Lemma `reg`
  have hΦb : ∀ n k, ∀ y ∈ Icc lo hi, n + k ≤ K + 1 →
      ‖iteratedDerivWithin k (PhiOn (Icc lo hi) H n) (Icc lo hi) y‖ ≤ Cφ n k := fun n k y hy hnk ↦
    hCφ n k d (Icc lo hi) hD H (hsm.of_le (natCast_le_natCast (by omega))) hwD y hy
      fun j hj1 hj ↦ hb j hj1 (by omega) y hy
  -- the generator bounds
  have hM : ∀ m, 1 ≤ m → m ≤ K → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      ‖uCoeffOn (Icc lo hi) H (PhiOn (Icc lo hi) H) m s τ‖ ≤ M m := by
    intro m hm1 hmK τ hτ
    unfold uCoeffOn
    rw [norm_conjH (hH s hs)]
    exact norm_vCoeffOn_le H _ m s (abs_le.mpr ⟨by linarith [hτ.1], hτ.2⟩)
      (hb m hm1 (by omega) s hs)
      (fun l hl ↦ hΦb l (m - l) s hs (by have := Finset.mem_Icc.mp hl; omega))
  have h := one_cell_on_finite_I hlh hH hΦ hsm hΦsm (K := K)
    (fun q hq _ ↦ cellCoeffOn_PhiOn_eq_zero H hH hw hwidth q hq s hs) hB0 hM le_rfl
    (CH := b) (fun y hy ↦ hb (K + 1) (by omega) le_rfl y hy)
    (CΦ := CΦ) (fun n hn y hy ↦ hΦb n (K - n + 1) y hy (by have := Finset.mem_Icc.mp hn; omega))
    hε0 (by linarith) hs hcell hPc hP0 hP
  refine h.trans ?_
  have hexp : 0 ≤ Real.exp B - 1 := by linarith [Real.one_le_exp hB0]
  have hεK : 0 ≤ ε ^ (K + 1) := pow_nonneg hε0 _
  have htail : (Real.exp B - 1) * ε ^ (K + 1) / (1 - ε) ≤ 2 * (Real.exp B - 1) * ε ^ (K + 1) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hexp hεK]
  nlinarith [htail]

/-! ## Proposition `switch`: folds that change from cell to cell -/

/-- The constant of Lemma `loc` as a function of the width bound `w` and the derivative bound `b`
(`0` outside `0 ≤ w < 2π`, `0 ≤ b`). -/
def locConst (K : ℕ) (w b : ℝ) : ℝ :=
  if h : w < 2 * π ∧ 0 ≤ w ∧ 0 ≤ b then
    max (Classical.choose (one_cell_uniform_dimfree_finite_I K h.1 h.2.1 h.2.2)) 0
  else 0

theorem locConst_nonneg (K : ℕ) (w b : ℝ) : 0 ≤ locConst K w b := by
  unfold locConst
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

/-- The sample `s_j = (j+1)/T` and the cell `I_j = [s_j - 1/(2T), s_j + 1/(2T)]`. -/
def cellSample (T : ℕ) (j : ℕ) : ℝ := ((j + 1 : ℕ) : ℝ) / T

def cellInt (T : ℕ) (j : ℕ) : Set ℝ :=
  Icc (cellSample T j - 1 / (2 * T)) (cellSample T j + 1 / (2 * T))

/-- **Proposition `switch`, cell-propagator form.** For each cell `j` let `F_j` be a fold of `H` at the
sample (`H(s_j) = F_j(s_j) + 2πQ_j`, `[F_j, Q_j] = 0`, `e^{2πiQ_j} = 1`) that is `C^{K+1}` and Hermitian
of width `≤ w_j < 2π` on the cell `I_j`, with `‖F_j^{(m)}‖ ≤ b_j` there, and let `P_j` be the cell
propagator of the corrected Hamiltonian of `F_j` built on `I_j`. Then
`‖∏_j P_j(1/2) - ∏_j e^{-iH(s_j)}‖ ≤ T^{-K-1} Σ_j C_K(w_j, b_j)`, `C_K = locConst K`. -/
theorem prop_switch [NeZero d] (K : ℕ) (H : ℝ → 𝕄) (T : ℕ) (hT : 2 ≤ T)
    (F Q : Fin (T - 1) → ℝ → 𝕄) (w b : Fin (T - 1) → ℝ)
    (hw : ∀ j, w j < 2 * π) (hw0 : ∀ j, 0 ≤ w j) (hb0 : ∀ j, 0 ≤ b j)
    (hF : ∀ j : Fin (T - 1), ∀ s ∈ cellInt T j, (F j s).IsHermitian)
    (hwidth : ∀ (j : Fin (T - 1)) s (hs : s ∈ cellInt T j) p q,
      |(hF j s hs).eigenvalues p - (hF j s hs).eigenvalues q| ≤ w j)
    (hsm : ∀ j : Fin (T - 1), ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) (F j) (cellInt T j))
    (hb : ∀ j : Fin (T - 1), ∀ m, 1 ≤ m → m ≤ K + 1 → ∀ y ∈ cellInt T j,
      ‖iteratedDerivWithin m (F j) (cellInt T j) y‖ ≤ b j)
    (hfold : ∀ j : Fin (T - 1), H (cellSample T j) =
      F j (cellSample T j) + ((2 * π : ℝ) : ℂ) • Q j (cellSample T j))
    (hFQ : ∀ j : Fin (T - 1), Commute (F j (cellSample T j)) (Q j (cellSample T j)))
    (hQ : ∀ j : Fin (T - 1), NormedSpace.exp ((2 * π * I : ℂ) • Q j (cellSample T j)) = 1)
    (P : Fin (T - 1) → ℝ → 𝕄) (hPc : ∀ j, ContinuousOn (P j) (Icc (-1 / 2 : ℝ) (1 / 2)))
    (hP0 : ∀ j, P j (-1 / 2) = 1)
    (hP : ∀ j, ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt (P j)
      (-I • (corrGen (F j) (PhiOn (cellInt T j) (F j)) K (1 / T)
        (cellSample T j + (1 / T) * τ) * P j τ)) τ) :
    ‖orderedProd (T - 1) (fun j ↦ P j (1 / 2)) -
        orderedProd (T - 1) (fun j ↦ evol (H (cellSample T j)) 1)‖ ≤
      (1 / (T : ℝ)) ^ (K + 1) * ∑ j, locConst K (w j) (b j) := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hε0 : (0 : ℝ) ≤ 1 / T := by positivity
  have hε1 : (1 : ℝ) / T ≤ 1 / 2 := by rw [div_le_div_iff₀ hTpos (by norm_num)]; linarith
  have hh : (0 : ℝ) < 1 / (2 * T) := by positivity
  have hlh : ∀ j : ℕ, cellSample T j - 1 / (2 * T) < cellSample T j + 1 / (2 * T) := fun j ↦ by
    linarith
  have hcell : ∀ j : ℕ, ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), cellSample T j + (1 / T) * τ ∈ cellInt T j := by
    intro j τ hτ
    have e : (1 : ℝ) / T * (1 / 2) = 1 / (2 * T) := by field_simp
    constructor
    · nlinarith [hτ.1]
    · nlinarith [hτ.2]
  have hs : ∀ j : ℕ, cellSample T j ∈ cellInt T j := fun j ↦ ⟨by linarith, by linarith⟩
  have hS : ({-1 / 2, 1 / 2} : Set ℝ).Countable := (Set.countable_singleton _).insert _
  have hIoo : ∀ t ∈ Icc (-1 / 2 : ℝ) (1 / 2), t ∉ ({-1 / 2, 1 / 2} : Set ℝ) →
      t ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by
    intro t ht hS
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hS
    exact ⟨lt_of_le_of_ne ht.1 (Ne.symm hS.1), lt_of_le_of_ne ht.2 hS.2⟩
  have hsamp : ∀ j : Fin (T - 1), evol (H (cellSample T j)) 1 = evol (F j (cellSample T j)) 1 :=
    fun j ↦ by rw [hfold j, evol_fold_one _ _ (hFQ j) (hQ j)]
  -- the cell bounds
  have hδ : ∀ j : Fin (T - 1), ‖P j (1 / 2) - evol (H (cellSample T j)) 1‖ ≤
      locConst K (w j) (b j) * (1 / (T : ℝ)) ^ (K + 1) := by
    intro j
    have hspec := Classical.choose_spec (one_cell_uniform_dimfree_finite_I K (hw j) (hw0 j) (hb0 j))
    have h := hspec _ _ (hlh j) d (F j) (hF j) (hwidth j) (hsm j) (hb j) _ (hs j) (1 / T) hε0 hε1
      (hcell j) (P j) (hPc j) (hP0 j) (hP j)
    rw [hsamp j]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hε0 _))
    unfold locConst
    rw [dif_pos ⟨hw j, hw0 j, hb0 j⟩]
    exact le_max_left _ _
  -- contractions
  have hA : ∀ j : Fin (T - 1), ‖P j (1 / 2)‖ ≤ 1 := by
    intro j
    refine norm_le_one_of_hermitian_off_countable (K := fun τ ↦ corrGen (F j)
      (PhiOn (cellInt T j) (F j)) K (1 / T) (cellSample T j + (1 / T) * τ)) (U := P j)
      (a := -1 / 2) (b := 1 / 2) _ hS (fun t ht _ ↦ corrGen_isHermitian_on (hF j)
        (fun l x hx ↦ PhiOn_isHermitian (F j) (hF j) (hw j) (hwidth j) l x hx) K (1 / T)
        (hcell j t ht)) (hPc j) (fun t ht hn ↦ (hP j t (hIoo t ht hn)).hasDerivWithinAt)
      (by rw [hP0 j]; exact norm_one_le') (1 / 2) (by norm_num)
  have hB : ∀ j : Fin (T - 1), ‖evol (H (cellSample T j)) 1‖ ≤ 1 := fun j ↦ by
    rw [hsamp j]; exact norm_evol_le (hF j _ (hs j)) 1
  refine (orderedProd_sub_le_sum (T - 1) _ _ hA hB _ hδ).trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _


end RoundedClocksExt
