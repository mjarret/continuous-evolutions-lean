/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersL1Width
public import RoundedClocksExt.AllOrdersEndFactors

/-!
# A pointwise width `< 2π` is a uniform width `≤ w < 2π` (FORKS F27)

allorders.tex and resonance.tex assume that every `H(s)`, `s ∈ [0, 1]`, has width `< 2π`. The Lean theorems take a
uniform bound `w < 2π`. For continuous `H` the two hypotheses are equivalent: the width is continuous (Weyl,
`hermWidth_weyl`), so it attains its maximum on the compact `[0, 1]`, and that maximum is `< 2π`.

* `continuousOn_hermWidth`, **`exists_uniform_width`**.
* `thm_all_full_pointwise`, `thm_L1_sum_pointwise`, `thm_L1_limsup_width_pointwise`: Theorem `all` of allorders.tex
  and Theorem `L1` of resonance.tex under the pointwise hypothesis, as the .tex states them.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff Interval
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The width of a continuous Hermitian family is continuous: `|width H(y) − width H(s)| ≤ 2‖H(y) − H(s)‖`. -/
theorem continuousOn_hermWidth [NeZero d] {H : ℝ → 𝕄} {D : Set ℝ} (hc : ContinuousOn H D)
    (hH : ∀ s ∈ D, (H s).IsHermitian) : ContinuousOn (fun s ↦ hermWidth (H s)) D := by
  intro s hs
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.mp (hc s hs) (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun {y} hy hys ↦ ?_⟩
  have h1 := hermWidth_weyl (hH s hs) (hH y hy)
  have h2 := hermWidth_weyl (hH y hy) (hH s hs)
  have h3 := h hy hys
  rw [dist_eq_norm] at h3
  rw [norm_sub_rev] at h1
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **A pointwise width `< 2π` on `[0, 1]` is a uniform width `≤ w < 2π`** for continuous `H`. -/
theorem exists_uniform_width {H : ℝ → 𝕄} (hc : ContinuousOn H (Icc 0 1))
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hlt : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q,
      |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| < 2 * π) :
    ∃ w : ℝ, 0 ≤ w ∧ w < 2 * π ∧ ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q,
      |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨0, le_rfl, by positivity, fun _ _ p ↦ p.elim0⟩
  haveI : NeZero d := ⟨hd.ne'⟩
  obtain ⟨s0, hs0, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (continuousOn_hermWidth hc hH)
  refine ⟨hermWidth (H s0), hermWidth_nonneg (hH s0 hs0), ?_, fun s hs p q ↦
    (le_hermWidth (hH s hs) p q).trans (show hermWidth (H s) ≤ hermWidth (H s0) from hmax hs)⟩
  rw [hermWidth, dif_pos (hH s0 hs0)]
  obtain ⟨p, hp⟩ := exists_eq_ciSup_of_finite
    (f := fun p ↦ ⨆ q, |(hH s0 hs0).eigenvalues p - (hH s0 hs0).eigenvalues q|)
  obtain ⟨q, hq⟩ := exists_eq_ciSup_of_finite
    (f := fun q ↦ |(hH s0 hs0).eigenvalues p - (hH s0 hs0).eigenvalues q|)
  rw [← hp, ← hq]
  exact hlt s0 hs0 p q

/-- **Theorem `all` of allorders.tex with the pointwise width hypothesis**: every `H(s)` of width `< 2π`. -/
theorem thm_all_full_pointwise (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hlt : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q,
      |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| < 2 * π)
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
            (star (U (1 / 2)) * evol (H 0) (1 / 2))‖ ≤ C / T ^ K ∧
        ‖star (U (1 / 2)) * evol (H 0) (1 / 2) - 1‖ ≤ C / T ∧
        ‖evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T)) - 1‖ ≤ C / T) := by
  obtain ⟨w, -, hw, hwidth⟩ := exists_uniform_width hsm.continuousOn hH hlt
  exact thm_all_full H hH hw hwidth hsm

/-- **Theorem `L1` of resonance.tex, first inequality, with the pointwise width hypothesis.** -/
theorem thm_L1_sum_pointwise [NeZero d] (K : ℕ) (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hlt : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q,
      |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| < 2 * π)
    (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1)) (T : ℕ) (hT : 2 ≤ T)
    (wc bc : Fin (T - 1) → ℝ) (hwc : ∀ j, wc j < 2 * π) (hwc0 : ∀ j, 0 ≤ wc j) (hbc0 : ∀ j, 0 ≤ bc j)
    (hwidthc : ∀ (j : Fin (T - 1)) s (hs : s ∈ cellInt T j) p q,
      |(hH s (Ioo_subset_Icc_self (cellInt_subset_Ioo hT j.isLt hs))).eigenvalues p -
        (hH s (Ioo_subset_Icc_self (cellInt_subset_Ioo hT j.isLt hs))).eigenvalues q| ≤ wc j)
    (hbc : ∀ (j : Fin (T - 1)) m, 1 ≤ m → m ≤ K + 1 → ∀ y ∈ cellInt T j,
      ‖iteratedDerivWithin m H (Icc 0 1) y‖ ≤ bc j)
    (U : ℝ → 𝕄) (hU : IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T) :
    ‖orderedProd (T - 1) (fun j ↦ evol (H (cellSample T j)) 1) -
        U ((T : ℝ) - 1 / 2) * star (U (1 / 2))‖ ≤
      (1 / (T : ℝ)) ^ (K + 1) * ∑ j, locConst K (wc j) (bc j) := by
  obtain ⟨w, -, hw, hwidth⟩ := exists_uniform_width hsm.continuousOn hH hlt
  exact thm_L1_sum K H hH hw hwidth hsm T hT wc bc hwc hwc0 hbc0 hwidthc hbc U hU

/-- **Theorem `L1` of resonance.tex, limsup clause, with the pointwise width hypothesis.** -/
theorem thm_L1_limsup_width_pointwise [NeZero d] (K : ℕ) (H : ℝ → 𝕄)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hlt : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q,
      |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| < 2 * π)
    (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ U : ℝ → 𝕄,
      IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T →
      (T : ℝ) ^ K * ‖orderedProd (T - 1) (fun j ↦ evol (H (cellSample T j)) 1) -
          U ((T : ℝ) - 1 / 2) * star (U (1 / 2))‖ ≤
        (∫ s in (0:ℝ)..1, locConstU K (hermWidth (H s)) (derivMax K H s)) + ε := by
  obtain ⟨w, -, hw, hwidth⟩ := exists_uniform_width hsm.continuousOn hH hlt
  exact thm_L1_limsup_width K H hH hw hwidth hsm hε

end RoundedClocksExt
