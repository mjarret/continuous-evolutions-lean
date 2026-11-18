/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersWalkCorrUniv

/-!
# Structure of the drift numbers at every order (F2)

Consequences of the universal closed-walk formula `nfDrift_PhiOn_eq_driftKer`:

* `nfDrift_PhiOn_phase` (F2(a)): the drift numbers do not depend on the choice of the parallel eigenframe
  (constant phases `ψ_p ↦ φ_p ψ_p`, `|φ_p| = 1`, are the only freedom of a parallel frame with simple spectrum).
* `nfDrift_PhiOn_bound` (F2(e)): for every compact set `Kc` of non-aliased injective eigenvalue vectors and every
  `M ≥ 0` there is `C = C(n, d, Kc, M)` with `|ω_p^{(n)}| ≤ C` for every family whose eigenvalue vector stays in
  `Kc` and whose framed jets `h_1, …, h_n` have entries bounded by `M`. (With
  `Kc = {|y| ≤ M, |y_a − y_b| ≥ g, dist(y_a − y_b, 2π(ℤ∖0)) ≥ η}` this is the paper's `C_n(g, η, M, d)`.)
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ### Frame independence (F2(a)) -/

theorem conjDiag_apply (φ : Fin d → ℂ) (M : 𝕄) (a b : Fin d) :
    (star (diagonal φ) * M * diagonal φ) a b = star (φ a) * M a b * φ b := by
  rw [Matrix.mul_diagonal, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul]
  rfl

/-- Conjugating the letters by diagonal phases multiplies a walk sum by the endpoint phases. -/
theorem walkE_conjDiag (lam : Fin d → ℝ) (h : ℕ → 𝕄) (φ : Fin d → ℂ) (hφ : ∀ p, star (φ p) * φ p = 1)
    (α : List ℕ) : ∀ (f : List ℝ → ℂ) (p q : Fin d),
    walkE lam (fun k ↦ star (diagonal φ) * h k * diagonal φ) α f p q = star (φ p) * φ q * walkE lam h α f p q := by
  induction α with
  | nil =>
    intro f p q
    simp only [walkE]
    split_ifs with hpq
    · subst hpq; rw [hφ, one_mul]
    · rw [mul_zero]
  | cons k α ih =>
    intro f p q
    simp only [walkE]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [ih, conjDiag_apply]
    linear_combination (star (φ p) * h k p r * φ q * walkE lam h α (fun xs ↦ f (lam p :: xs)) r q) * hφ r

/-- **Frame independence (F2(a)).** Replacing the parallel eigenframe `A` by `A · diag(φ)` with constant unimodular
phases leaves every drift number unchanged. -/
theorem nfDrift_PhiOn_phase {H A : ℝ → 𝕄} {lam : Fin d → ℝ → ℝ}
    (hHs : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ A (Icc 0 1) s)
    (hlam : ∀ v, ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ (lam v) (Icc 0 1) s)
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s)))
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, (star (A s) * derivWithin A (Icc 0 1) s) p p = 0)
    (φ : Fin d → ℂ) (hφ : ∀ p, star (φ p) * φ p = 1) (p : Fin d) (n : ℕ) :
    nfDrift lam (fun s ↦ A s * diagonal φ) (PhiOn (Icc 0 1) H) p n = nfDrift lam A (PhiOn (Icc 0 1) H) p n := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hDD : star (diagonal φ) * diagonal φ = 1 := by
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext hφ)
  have hDD' : diagonal φ * star (diagonal φ) = 1 := by
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun p ↦ by rw [mul_comm]; exact hφ p)
  have hA' : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ (fun s ↦ A s * diagonal φ) (Icc 0 1) s :=
    fun s hs ↦ (hA s hs).mul_const _
  have hAu₁ : ∀ s ∈ Icc (0 : ℝ) 1, star (A s * diagonal φ) * (A s * diagonal φ) = 1 := fun s hs ↦ by
    rw [Matrix.star_mul, show star (diagonal φ) * star (A s) * (A s * diagonal φ) =
      star (diagonal φ) * (star (A s) * A s) * diagonal φ by simp only [Matrix.mul_assoc], hAu s hs, Matrix.mul_one, hDD]
  have hAu₁' : ∀ s ∈ Icc (0 : ℝ) 1, A s * diagonal φ * star (A s * diagonal φ) = 1 := fun s hs ↦ by
    rw [Matrix.star_mul, show A s * diagonal φ * (star (diagonal φ) * star (A s)) =
      A s * (diagonal φ * star (diagonal φ)) * star (A s) by simp only [Matrix.mul_assoc], hDD', Matrix.mul_one,
      hAu' s hs]
  have hHA₁ : ∀ s ∈ Icc (0 : ℝ) 1, H s * (A s * diagonal φ) =
      A s * diagonal φ * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) := fun s hs ↦ by
    rw [← Matrix.mul_assoc, hHA s hs, Matrix.mul_assoc, Matrix.mul_assoc, diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp only [mul_comm]
  have h0₁ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, (star (A s * diagonal φ) * derivWithin (fun s ↦ A s * diagonal φ)
      (Icc 0 1) s) p p = 0 := fun s hs p ↦ by
    rw [derivWithin_mul_const (hA s hs), Matrix.star_mul, show star (diagonal φ) * star (A s) *
      (derivWithin A (Icc 0 1) s * diagonal φ) = star (diagonal φ) * (star (A s) * derivWithin A (Icc 0 1) s) *
        diagonal φ by simp only [Matrix.mul_assoc], conjDiag_apply, h0 s hs p, mul_zero, zero_mul]
  obtain ⟨-, e⟩ := nfDrift_PhiOn_eq_driftKer hHs hA hlam hsep hAu hAu' hHA hunit h0 p n
  obtain ⟨-, e₁⟩ := nfDrift_PhiOn_eq_driftKer hHs hA' hlam hsep hAu₁ hAu₁' hHA₁ hunit h0₁ p n
  rw [e, e₁]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  beta_reduce
  congr 1
  refine List.map_congr_left fun t _ ↦ ?_
  have eh : (fun k ↦ star (A s * diagonal φ) * iteratedDerivWithin k H (Icc 0 1) s * (A s * diagonal φ)) =
      fun k ↦ star (diagonal φ) * (star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) * diagonal φ := by
    funext k
    rw [Matrix.star_mul]
    simp only [Matrix.mul_assoc]
  rw [eh, walkE_conjDiag _ _ φ hφ, hφ, one_mul]

/-! ### The bound (F2(e)) -/

/-- A walk sum is bounded by `(d M)^{|α|}` times a bound of its kernel on the walks. -/
theorem norm_walkE_le (lam : Fin d → ℝ) (h : ℕ → 𝕄) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) :
    ∀ (α : List ℕ), (∀ k ∈ α, ∀ a b, ‖h k a b‖ ≤ M) → ∀ (f : List ℝ → ℂ),
      (∀ cs : List (Fin d), cs.length = α.length + 1 → ‖f (cs.map lam)‖ ≤ B) →
        ∀ p q, ‖walkE lam h α f p q‖ ≤ (d * M) ^ α.length * B := by
  intro α
  induction α with
  | nil =>
    intro _ f hf p q
    simp only [walkE, List.length_nil, pow_zero, one_mul]
    split_ifs
    · exact hf [p] rfl
    · simpa using hB
  | cons k α ih =>
    intro hh f hf p q
    simp only [walkE]
    have hr : ∀ r, ‖h k p r * walkE lam h α (fun xs ↦ f (lam p :: xs)) r q‖ ≤ M * ((d * M) ^ α.length * B) := by
      intro r
      rw [norm_mul]
      exact mul_le_mul (hh k List.mem_cons_self p r)
        (ih (fun j hj ↦ hh j (List.mem_cons_of_mem k hj)) _ (fun cs hcs ↦ by
          simpa using hf (p :: cs) (by simp [hcs])) r q) (norm_nonneg _) hM
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun r _ ↦ hr r).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, List.length_cons, pow_succ]
    ring

theorem norm_listSum_le {β : Type*} (l : List β) (g : β → ℂ) (c : β → ℝ) (h : ∀ t ∈ l, ‖g t‖ ≤ c t) :
    ‖(l.map g).sum‖ ≤ (l.map c).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add (h t List.mem_cons_self) (ih fun u hu ↦ h u (List.mem_cons_of_mem t hu)))

/-- A stratified-smooth kernel is bounded on every compact subset of `ΩNA`, uniformly over the walks of a given
length. -/
theorem exists_bound_strat {Kc : Set (Fin d → ℝ)} (hK : IsCompact Kc) (hKΩ : Kc ⊆ ΩNA d) {f : List ℝ → ℂ}
    (hf : StratSmooth (ΩNA d) f) (m : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ y ∈ Kc, ∀ cs : List (Fin d), cs.length = m → ‖f (cs.map y)‖ ≤ B := by
  classical
  have hb : ∀ c : Fin m → Fin d, ∃ B, ∀ y ∈ Kc, ‖f ((List.ofFn c).map y)‖ ≤ B := fun c ↦
    hK.exists_bound_of_continuousOn ((hf (List.ofFn c)).continuousOn.mono hKΩ)
  choose B hB using hb
  refine ⟨∑ c, max (B c) 0, Finset.sum_nonneg fun c _ ↦ le_max_right _ _, fun y hy cs hcs ↦ ?_⟩
  subst hcs
  have hc := hB (fun i ↦ cs.get i) y hy
  simp only [List.ofFn_get] at hc
  exact hc.trans ((le_max_left _ _).trans (Finset.single_le_sum (f := fun c ↦ max (B c) 0)
    (fun c _ ↦ le_max_right _ _) (Finset.mem_univ _)))

/-- **The bound (F2(e)).** For a compact set `Kc` of non-aliased injective vectors and `M ≥ 0` there is
`C = C(n, d, Kc, M)` such that `|ω_p^{(n)}| ≤ C` for every family satisfying the hypotheses of
`nfDrift_PhiOn_eq_driftKer` whose eigenvalue vector stays in `Kc` on `[0, 1]` and whose framed jets
`h_k = A⋆ H^{(k)} A`, `0 ≤ k ≤ n`, have entries bounded by `M`. -/
theorem nfDrift_PhiOn_bound (n : ℕ) {Kc : Set (Fin d → ℝ)} (hK : IsCompact Kc) (hKΩ : Kc ⊆ ΩNA d) {M : ℝ}
    (hM : 0 ≤ M) : ∃ C, ∀ (H A : ℝ → 𝕄) (lam : Fin d → ℝ → ℝ),
    ContDiffOn ℝ ∞ H (Icc 0 1) →
    (∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ A (Icc 0 1) s) →
    (∀ v, ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ (lam v) (Icc 0 1) s) →
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s) →
    (∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1) →
    (∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1) →
    (∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ))) →
    (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s))) →
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ p, (star (A s) * derivWithin A (Icc 0 1) s) p p = 0) →
    (∀ s ∈ Icc (0 : ℝ) 1, (fun v ↦ lam v s) ∈ Kc) →
    (∀ k ≤ n, ∀ s ∈ Icc (0 : ℝ) 1, ∀ a b, ‖(star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) a b‖ ≤ M) →
    ∀ p, ‖nfDrift lam A (PhiOn (Icc 0 1) H) p n‖ ≤ C := by
  classical
  by_cases hS : ∀ t ∈ driftKer n, StratSmooth (ΩNA d) t.2
  swap
  · refine ⟨0, fun H A lam hHs hA hlam hsep hAu hAu' hHA hunit h0 _ _ p ↦ ?_⟩
    exact absurd (fun t ht ↦ ((nfDrift_PhiOn_eq_driftKer hHs hA hlam hsep hAu hAu' hHA hunit h0 p n).1 t ht).2) hS
  have hb : ∀ t : List ℕ × (List ℝ → ℂ), ∃ B, 0 ≤ B ∧ (t ∈ driftKer n → ∀ y ∈ Kc, ∀ cs : List (Fin d),
      cs.length = t.1.length + 1 → ‖t.2 (cs.map y)‖ ≤ B) := by
    intro t
    by_cases ht : t ∈ driftKer n
    · obtain ⟨B, hB0, hB⟩ := exists_bound_strat hK hKΩ (hS t ht) (t.1.length + 1)
      exact ⟨B, hB0, fun _ ↦ hB⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h ht⟩
  choose B hB0 hB using hb
  refine ⟨((driftKer n).map fun t ↦ (d * M) ^ t.1.length * B t).sum,
    fun H A lam hHs hA hlam hsep hAu hAu' hHA hunit h0 hKc hjet p ↦ ?_⟩
  obtain ⟨hm, e⟩ := nfDrift_PhiOn_eq_driftKer hHs hA hlam hsep hAu hAu' hHA hunit h0 p n
  rw [e]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ((driftKer n).map fun t ↦ (d * M) ^ t.1.length * B t).sum) fun s hs ↦ ?_).trans (by simp)
  rw [Set.uIoc_of_le zero_le_one] at hs
  have hs' : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
  refine norm_listSum_le _ _ _ fun t ht ↦ ?_
  exact norm_walkE_le (lam · s) _ hM (hB0 t) t.1
    (fun k hk a b ↦ hjet k ((hm t ht).1 ▸ List.le_sum_of_mem hk) s hs' a b) t.2
    (fun cs hcs ↦ hB t ht _ (hKc s hs') cs hcs) p p

end RoundedClocksExt
