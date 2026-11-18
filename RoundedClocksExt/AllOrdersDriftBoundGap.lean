/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDriftStructure
public import RoundedClocksExt.AllOrdersResonance

/-!
# The every-order drift bound with explicit parameters (F2(e))

`nfDrift_PhiOn_bound` is stated for an abstract compact set of eigenvalue vectors. Here it is specialised to the set
`{|y_a| ≤ R, |y_a − y_b| ≥ g (a ≠ b), |y_a − y_b − 2πk| ≥ η (k ≠ 0)}`, giving the paper's constant
`C_n(g, η, R, M, d)`: spectral radius `R`, gap `g`, aliasing margin `η`, entry bound `M` of the framed jets.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- Eigenvalue vectors with spectral radius `R`, gap `g` and aliasing margin `η`. -/
def specSet (d : ℕ) (R g η : ℝ) : Set (Fin d → ℝ) :=
  {y | (∀ a, |y a| ≤ R) ∧ (∀ a b, a ≠ b → g ≤ |y a - y b|) ∧
    ∀ a b, ∀ k : ℤ, k ≠ 0 → η ≤ |y a - y b - 2 * π * k|}

theorem isCompact_specSet (R g η : ℝ) : IsCompact (specSet d R g η) := by
  have hc : ∀ a b : Fin d, Continuous fun y : Fin d → ℝ ↦ y a - y b := fun a b ↦
    (continuous_apply a).sub (continuous_apply b)
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · rw [specSet, Set.setOf_and, Set.setOf_and]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun a ↦ isClosed_le (continuous_apply a).abs continuous_const
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ isClosed_iInter fun _ ↦
        isClosed_le continuous_const (hc a b).abs
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
        isClosed_le continuous_const ((hc a b).sub continuous_const).abs
  · refine (Metric.isBounded_closedBall (x := (0 : Fin d → ℝ)) (r := max R 0)).subset fun y hy ↦ ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
    exact fun a ↦ (Real.norm_eq_abs _).le.trans ((hy.1 a).trans (le_max_left _ _))

theorem specSet_subset_ΩNA {R g η : ℝ} (hg : 0 < g) (hη : 0 < η) : specSet d R g η ⊆ ΩNA d := by
  intro y hy
  refine ⟨fun a b hab ↦ ?_, fun a b h0 ↦ ?_⟩
  · by_contra hne
    have := hy.2.1 a b hne
    rw [hab, sub_self, abs_zero] at this
    linarith
  · obtain ⟨k, hk, hx⟩ := (cellSinc_eq_zero_iff _).1 h0
    have := hy.2.2 a b k hk
    rw [hx, sub_self, abs_zero] at this
    linarith

/-- **The bound (F2(e)) with explicit parameters.** For `n`, `d`, gap `g > 0`, aliasing margin `η > 0`, spectral
radius `R` and jet bound `M ≥ 0` there is `C = C_n(g, η, R, M, d)` such that `|ω_p^{(n)}| ≤ C` for every family
satisfying the hypotheses of `nfDrift_PhiOn_eq_driftKer` whose eigenvalues satisfy `|λ_a| ≤ R`,
`|λ_a − λ_b| ≥ g` (`a ≠ b`) and `|λ_a − λ_b − 2πk| ≥ η` (`k ≠ 0`) on `[0, 1]`, and whose framed jets
`h_k = A⋆ H^{(k)} A`, `0 ≤ k ≤ n`, have entries bounded by `M`. -/
theorem nfDrift_PhiOn_bound_gap (n : ℕ) {R g η M : ℝ} (hg : 0 < g) (hη : 0 < η) (hM : 0 ≤ M) :
    ∃ C, ∀ (H A : ℝ → 𝕄) (lam : Fin d → ℝ → ℝ),
    ContDiffOn ℝ ∞ H (Icc 0 1) →
    (∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ A (Icc 0 1) s) →
    (∀ v, ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ (lam v) (Icc 0 1) s) →
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s) →
    (∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1) →
    (∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1) →
    (∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ))) →
    (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s))) →
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ p, (star (A s) * derivWithin A (Icc 0 1) s) p p = 0) →
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ a, |lam a s| ≤ R) →
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ a b, a ≠ b → g ≤ |lam a s - lam b s|) →
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ a b, ∀ k : ℤ, k ≠ 0 → η ≤ |lam a s - lam b s - 2 * π * k|) →
    (∀ k ≤ n, ∀ s ∈ Icc (0 : ℝ) 1, ∀ a b, ‖(star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) a b‖ ≤ M) →
    ∀ p, ‖nfDrift lam A (PhiOn (Icc 0 1) H) p n‖ ≤ C := by
  obtain ⟨C, hC⟩ := nfDrift_PhiOn_bound (d := d) n (isCompact_specSet R g η) (specSet_subset_ΩNA hg hη) hM
  exact ⟨C, fun H A lam hHs hA hlam hsep hAu hAu' hHA hunit h0 hR hgap hη' hjet ↦
    hC H A lam hHs hA hlam hsep hAu hAu' hHA hunit h0 (fun s hs ↦ ⟨hR s hs, hgap s hs, hη' s hs⟩) hjet⟩

end RoundedClocksExt
