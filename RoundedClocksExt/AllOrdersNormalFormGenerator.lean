/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersNormalFormRemainder

/-!
# Item (15a): the generator form of the truncated normal form

For the non-unitary gauge `G = 1 + Y`, `Y = Σ_{n=1}^K εⁿ X_n` (`nfX`), there is `ε₀ > 0` such that for
`0 ≤ ε ≤ ε₀` the gauge `G(s)` is invertible on `[0, 1]` and the gauged generator satisfies
`‖G⁻¹ (D + Σ εⁿ L_n) G − iε G⁻¹ Y' − (D + Σ εⁿ Γ_n)‖ ≤ M ε^{K+1}` uniformly (`nf_generator_le`):
the remainder of `nf_remainder_le` multiplied by `G⁻¹`, with `‖G⁻¹‖ ≤ ‖1‖ + 1` by the Neumann series.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix Filter

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- Neumann bound: `‖t‖ ≤ 1/2` gives `1 + t` invertible with `‖(1 + t)⁻¹‖ ≤ ‖1‖ + 1`. -/
theorem inverse_one_add_le (t : 𝕄) (ht : ‖t‖ ≤ 1 / 2) :
    IsUnit (1 + t) ∧ ‖Ring.inverse (1 + t)‖ ≤ ‖(1 : 𝕄)‖ + 1 := by
  have ht' : ‖-t‖ < 1 := by rw [norm_neg]; linarith
  have he : (1 : 𝕄) + t = 1 - -t := by abel
  refine ⟨he ▸ (Units.oneSub (-t) ht').isUnit, ?_⟩
  rw [he, NormedRing.inverse_one_sub _ ht']
  change ‖∑' n : ℕ, (-t) ^ n‖ ≤ _
  have h1 := tsum_geometric_le_of_norm_lt_one (-t) ht'
  have h2 : (1 - ‖-t‖)⁻¹ ≤ 2 := inv_le_of_inv_le₀ (by norm_num) (by rw [norm_neg]; linarith)
  linarith

/-- **Generator form of the normal form.** -/
theorem nf_generator_le {lam : Fin d → ℝ → ℝ} {L : ℕ → ℝ → 𝕄}
    (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1)) (hL : ∀ n, ContDiffOn ℝ ∞ (L n) (Icc 0 1))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s) (K : ℕ) :
    ∃ ε₀ > 0, ∃ M : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ ε ∈ Icc (0 : ℝ) ε₀,
      IsUnit (1 + ∑ k ∈ Finset.Ioc 0 K, ε ^ k • nfX lam L k s) ∧
      ‖Ring.inverse (1 + ∑ k ∈ Finset.Ioc 0 K, ε ^ k • nfX lam L k s) *
          ((diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, ε ^ n • L n s) *
            (1 + ∑ k ∈ Finset.Ioc 0 K, ε ^ k • nfX lam L k s) -
            I • (ε • ∑ n ∈ Finset.Ioc 0 K, ε ^ n • derivWithin (nfX lam L n) (Icc 0 1) s)) -
          (diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, ε ^ n • nfΓ lam L n s)‖ ≤
        M * ε ^ (K + 1) := by
  obtain ⟨M, hM⟩ := nf_remainder_le hlam hL hsep K
  have hnf := contDiffOn_nfRes hlam hL hsep
  choose bX hbX using fun n ↦ isCompact_Icc.exists_bound_of_continuousOn (hnf n).2.1.continuousOn
  set B := ∑ k ∈ Finset.Ioc 0 K, max (bX k) 0 with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun k _ ↦ le_max_right _ _
  refine ⟨min 1 (1 / (2 * (B + 1))), lt_min one_pos (by positivity), (‖(1 : 𝕄)‖ + 1) * M,
    fun s hs ε hε ↦ ?_⟩
  have hε0 : 0 ≤ ε := hε.1
  have hε1 : ε ≤ 1 := hε.2.trans (min_le_left _ _)
  have hεB : ε * (B + 1) ≤ 1 / 2 := by
    have := hε.2.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  have hY : ‖∑ k ∈ Finset.Ioc 0 K, ε ^ k • nfX lam L k s‖ ≤ 1 / 2 := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ k ∈ Finset.Ioc 0 K, ‖ε ^ k • nfX lam L k s‖ ≤ ε * max (bX k) 0 := by
      intro k hk
      rw [Finset.mem_Ioc] at hk
      rw [norm_smul, norm_pow, Real.norm_of_nonneg hε0]
      have hp : ε ^ k ≤ ε := by
        simpa using pow_le_pow_of_le_one hε0 hε1 (show 1 ≤ k by omega)
      exact mul_le_mul hp ((hbX k s hs).trans (le_max_left _ _)) (norm_nonneg _) hε0
    refine (Finset.sum_le_sum this).trans ?_
    rw [← Finset.mul_sum]
    nlinarith
  obtain ⟨hu, hinv⟩ := inverse_one_add_le _ hY
  refine ⟨hu, ?_⟩
  set G := 1 + ∑ k ∈ Finset.Ioc 0 K, ε ^ k • nfX lam L k s
  have hGG : Ring.inverse G * G = 1 := Ring.inverse_mul_cancel _ hu
  set A := diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, ε ^ n • L n s
  set N := diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, ε ^ n • nfΓ lam L n s
  set Q := I • (ε • ∑ n ∈ Finset.Ioc 0 K, ε ^ n • derivWithin (nfX lam L n) (Icc 0 1) s)
  have hrw : Ring.inverse G * (A * G - Q) - N = Ring.inverse G * (A * G - Q - G * N) := by
    rw [mul_sub (Ring.inverse G) (A * G - Q), ← mul_assoc, hGG, one_mul]
  rw [hrw]
  refine (norm_mul_le _ _).trans ?_
  have hE := hM s hs ε ⟨hε0, hε1⟩
  have hM0 : 0 ≤ M * ε ^ (K + 1) := (norm_nonneg _).trans hE
  rw [mul_assoc]
  exact mul_le_mul hinv hE (norm_nonneg _) (by positivity)

end RoundedClocksExt
