/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDriftStructure
public import RoundedClocksExt.AllOrdersCommutingExp

/-!
# Commuting families have no drift at any order (F2(c))

If the values `H(s)`, `s ∈ [0, 1]`, commute, `H` has simple spectrum with a constant eigenframe `A`, the cell
average is invertible (non-aliasing; no width bound) and all derivatives of `H` vanish at the ends, then
`ω_p^{(n)} = 0` for every `n` and `p` (`nfDrift_PhiOn_commute`).

The argument: `Φ_n = b_n H^{(n)}` (Proposition `comm`, here under non-aliasing only: `PhiOn_eq_commPhi_of_isUnit`);
in the constant frame the frame corrections are the diagonal matrices `b_n A⋆H^{(n)}A`, so every homological
solve vanishes and the normal-form residuals are the corrections themselves (`nfRes_eq_of_offDiag`); finally
`∫₀¹ λ_p^{(n)} = [λ_p^{(n-1)}]₀¹ = 0` for `n ≥ 2`, and `b_1 = 0`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **Proposition `comm` under non-aliasing.** For a commuting smooth family with `S(adj H(s))` invertible,
`Φₙ = bₙ H^{(n)}` on `D` (no width bound). -/
theorem PhiOn_eq_commPhi_of_isUnit {D : Set ℝ} (hD : UniqueDiffOn ℝ D) (H : ℝ → 𝕄)
    (hunit : ∀ s ∈ D, IsUnit (cellAvgL (H s)))
    (hsm : ContDiffOn ℝ ∞ H D) (hcomm : ∀ s ∈ D, ∀ t ∈ D, Commute (H s) (H t)) :
    ∀ n, 1 ≤ n → EqOn (commPhi D H n) (PhiOn D H n) D := by
  intro n hn
  refine PhiOn_unique_all_of_isUnit H hunit (commPhi D H) n ?_ n hn le_rfl
  intro q hq _ s hs
  have hu : ∀ m τ, uCoeffOn D H (commPhi D H) m s τ =
      (∑ l ∈ Finset.range (m + 1), ((τ ^ (m - l) / (m - l).factorial : ℝ) : ℂ) * invMoment l) •
        iteratedDerivWithin m H D s := fun m τ ↦ uCoeffOn_commPhi hD hsm hcomm m hs τ
  have h0 : ∀ m, 1 ≤ m → (∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), uCoeffOn D H (commPhi D H) m s τ) = 0 := by
    intro m hm
    simp_rw [hu]
    rw [intervalIntegral.integral_smul_const]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have : (∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ∑ l ∈ Finset.range (m' + 1 + 1),
        ((τ ^ (m' + 1 - l) / (m' + 1 - l).factorial : ℝ) : ℂ) * invMoment l) =
        ∑ l ∈ Finset.range (m' + 1 + 1), cellMoment (m' + 1 - l) * invMoment l := by
      rw [intervalIntegral.integral_finset_sum]
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [intervalIntegral.integral_mul_const]
        rfl
      · intro l _
        exact ((Complex.continuous_ofReal.comp ((continuous_pow _).div_const _)).mul
          continuous_const).intervalIntegrable _ _
    rw [this, sum_cellMoment_invMoment, zero_smul]
  have hcomm' : ∀ m m' τ τ', Commute (uCoeffOn D H (commPhi D H) m s τ)
      (uCoeffOn D H (commPhi D H) m' s τ') := by
    intro m m' τ τ'
    rw [hu, hu]
    exact (commute_iteratedDerivWithin hD hsm hcomm m m' s hs s hs).smul_left _ |>.smul_right _
  have hcont : ∀ m, Continuous (fun τ ↦ uCoeffOn D H (commPhi D H) m s τ) := fun m ↦
    continuous_uCoeffOn D H _ m s
  unfold cellCoeffOn dysonOn
  exact dysonG_eq_zero_of_commute hcont hcomm' h0 hq

theorem homSolve_eq_zero_of_offDiag (lam : Fin d → ℝ) {R : 𝕄} (hR : ∀ p q, p ≠ q → R p q = 0) :
    homSolve lam R = 0 := by
  ext p q
  by_cases hpq : p = q
  · simp [homSolve, hpq]
  · simp [homSolve, hpq, hR p q hpq]

/-- **Diagonal corrections are already in normal form.** If every `L_n` (`n ≥ 1`) is diagonal on `[0, 1]`, the
normal-form residuals are `R_n = L_n` there. -/
theorem nfRes_eq_of_offDiag (lam : Fin d → ℝ → ℝ) {L : ℕ → ℝ → 𝕄}
    (hL : ∀ n, 1 ≤ n → ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → L n s p q = 0) :
    ∀ n, 1 ≤ n → ∀ s ∈ Icc (0 : ℝ) 1, nfRes lam L n s = L n s := by
  have hz : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, homSolve (fun p ↦ lam p s) (nfRes lam L n s) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro s hs
      refine homSolve_eq_zero_of_offDiag _ fun p q hpq ↦ ?_
      cases n with
      | zero => rw [nfRes]; rfl
      | succ n =>
        rw [nfRes]
        have hd : derivWithin (fun t ↦ homSolve (fun p ↦ lam p t) (nfRes lam L n t)) (Icc 0 1) s = 0 := by
          rw [← derivWithin_congr (f₁ := fun _ ↦ (0 : 𝕄))
            (f := fun t ↦ homSolve (fun p ↦ lam p t) (nfRes lam L n t))
            (fun t ht ↦ (ih n (by omega) t ht).symm) (ih n (by omega) s hs).symm]
          simp
        have hk : ∀ k : Fin (n + 1), (if hk : (k : ℕ) = 0 then (0 : 𝕄) else
            L (n + 1 - k) s * homSolve (fun p ↦ lam p s) (nfRes lam L k s) -
              homSolve (fun p ↦ lam p s) (nfRes lam L k s) * diagonal (fun p ↦ nfRes lam L (n + 1 - k) s p p)) = 0 := by
          intro k
          split_ifs
          · rfl
          · rw [ih k (by omega) s hs]; simp
        simp only [hk, Finset.sum_const_zero, add_zero, hd, smul_zero, sub_zero]
        exact hL (n + 1) (by omega) s hs p q hpq
  intro n hn s hs
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [nfRes]
  have hd : derivWithin (fun t ↦ homSolve (fun p ↦ lam p t) (nfRes lam L n t)) (Icc 0 1) s = 0 := by
    rw [← derivWithin_congr (f₁ := fun _ ↦ (0 : 𝕄)) (f := fun t ↦ homSolve (fun p ↦ lam p t) (nfRes lam L n t))
      (fun t ht ↦ (hz n t ht).symm) (hz n s hs).symm]
    simp
  have hk : ∀ k : Fin (n + 1), (if hk : (k : ℕ) = 0 then (0 : 𝕄) else
      L (n + 1 - k) s * homSolve (fun p ↦ lam p s) (nfRes lam L k s) -
        homSolve (fun p ↦ lam p s) (nfRes lam L k s) * diagonal (fun p ↦ nfRes lam L (n + 1 - k) s p p)) = 0 := by
    intro k
    split_ifs
    · rfl
    · rw [hz k s hs]; simp
  simp only [hk, Finset.sum_const_zero, add_zero, hd, smul_zero, sub_zero]

/-- **Commuting families have no drift (F2(c)).** `H` smooth on `[0, 1]` with commuting values, a constant
eigenframe `A` with simple spectrum, `S(adj H(s))` invertible, and all derivatives vanishing at `0` and `1`: every
drift number vanishes. -/
theorem nfDrift_PhiOn_commute {H : ℝ → 𝕄} {A : 𝕄} {lam : Fin d → ℝ → ℝ}
    (hHs : ContDiffOn ℝ ∞ H (Icc 0 1)) (hcomm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, Commute (H s) (H t))
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s)))
    (hAu : star A * A = 1) (hAu' : A * star A = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A = A * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (hflat : ∀ k, 1 ≤ k → iteratedDerivWithin k H (Icc 0 1) 0 = 0 ∧ iteratedDerivWithin k H (Icc 0 1) 1 = 0)
    (p : Fin d) (n : ℕ) : nfDrift lam (fun _ ↦ A) (PhiOn (Icc 0 1) H) p n = 0 := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  -- the frame corrections in the constant frame
  have hfr : ∀ (Φ : ℕ → ℝ → 𝕄) m s, frameL (fun _ ↦ A) Φ m s = star A * Φ m s * A := by
    intro Φ m s
    simp [frameL]
  -- framed derivatives are diagonal
  have hdiag : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q →
      (star A * iteratedDerivWithin k H (Icc 0 1) s * A) p q = 0 := by
    intro k s hs p q hpq
    have hc := commute_iteratedDerivWithin hD hHs hcomm k 0 s hs s hs
    rw [iteratedDerivWithin_zero] at hc
    have hHd : star A * H s * A = diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) := by
      rw [Matrix.mul_assoc, hHA s hs, ← Matrix.mul_assoc, hAu, Matrix.one_mul]
    set X := star A * iteratedDerivWithin k H (Icc 0 1) s * A
    have hXc : X * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) = diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) * X := by
      rw [← hHd]
      simp only [X]
      rw [show star A * iteratedDerivWithin k H (Icc 0 1) s * A * (star A * H s * A) =
          star A * (iteratedDerivWithin k H (Icc 0 1) s * (A * star A) * H s) * A by simp only [Matrix.mul_assoc],
        show star A * H s * A * (star A * iteratedDerivWithin k H (Icc 0 1) s * A) =
          star A * (H s * (A * star A) * iteratedDerivWithin k H (Icc 0 1) s) * A by simp only [Matrix.mul_assoc],
        hAu', Matrix.mul_one, Matrix.mul_one, hc.eq]
    have he := congrFun (congrFun hXc p) q
    rw [mul_diagonal, diagonal_mul] at he
    have hne : ((lam p s : ℝ) : ℂ) - ((lam q s : ℝ) : ℂ) ≠ 0 := by
      rw [sub_ne_zero, Ne, Complex.ofReal_inj]; exact hsep s hs p q hpq
    have : X p q * (((lam p s : ℝ) : ℂ) - ((lam q s : ℝ) : ℂ)) = 0 := by linear_combination -he
    exact (mul_eq_zero.mp this).resolve_right hne
  have hΦ : ∀ m, 1 ≤ m → ∀ s ∈ Icc (0 : ℝ) 1, star A * PhiOn (Icc 0 1) H m s * A =
      invMoment m • (star A * iteratedDerivWithin m H (Icc 0 1) s * A) := by
    intro m hm s hs
    rw [← PhiOn_eq_commPhi_of_isUnit hD H hunit hHs hcomm m hm hs, commPhi, Matrix.mul_smul, Matrix.smul_mul]
  have hR : ∀ m, 1 ≤ m → ∀ s ∈ Icc (0 : ℝ) 1, nfRes lam (frameL (fun _ ↦ A) (PhiOn (Icc 0 1) H)) m s =
      invMoment m • (star A * iteratedDerivWithin m H (Icc 0 1) s * A) := by
    intro m hm s hs
    rw [nfRes_eq_of_offDiag lam (fun k hk t ht a b hab ↦ by
      rw [hfr, hΦ k hk t ht, Matrix.smul_apply, hdiag k t ht a b hab, smul_zero]) m hm s hs, hfr, hΦ m hm s hs]
  have hR₀ : ∀ m, 1 ≤ m → ∀ s ∈ Icc (0 : ℝ) 1, nfRes lam (frameL (fun _ ↦ A) (fun _ _ ↦ 0)) m s = 0 := by
    intro m hm s hs
    rw [nfRes_eq_of_offDiag lam (fun k hk t ht a b hab ↦ by rw [hfr]; simp) m hm s hs, hfr]
    simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [nfDrift, nfRes]
  rw [nfDrift, intervalIntegral.integral_congr (g := fun s ↦ invMoment n *
      (star A * iteratedDerivWithin n H (Icc 0 1) s * A) p p) fun s hs ↦ by
    rw [uIcc_of_le zero_le_one] at hs
    simp only [hR n hn s hs, hR₀ n hn s hs, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, sub_zero]]
  rw [intervalIntegral.integral_const_mul]
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · obtain rfl : n = 1 := by omega
    rw [invMoment_one, zero_mul]
  -- `∫₀¹ (A⋆ H^{(n)} A)_pp = [(A⋆ H^{(n-1)} A)_pp]₀¹ = 0`
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hcm : ContDiffOn ℝ ∞ (iteratedDerivWithin m H (Icc 0 1)) (Icc 0 1) := contDiffOn_iteratedDerivWithin hD hHs m
  have hcm1 : ContDiffOn ℝ ∞ (iteratedDerivWithin (m + 1) H (Icc 0 1)) (Icc 0 1) :=
    contDiffOn_iteratedDerivWithin hD hHs (m + 1)
  have hFTC : (∫ s in (0 : ℝ)..1, iteratedDerivWithin (m + 1) H (Icc 0 1) s) =
      iteratedDerivWithin m H (Icc 0 1) 1 - iteratedDerivWithin m H (Icc 0 1) 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hcm.continuousOn
      (fun x hx ↦ ?_) (hcm1.continuousOn.intervalIntegrable_of_Icc zero_le_one)
    have hx' : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
    have hdk := (hcm.differentiableOn (by simp) x hx').hasDerivWithinAt
    rw [← iteratedDerivWithin_succ] at hdk
    exact (hdk.hasDerivAt (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt
  have hent := conj_entry_intervalIntegral A (hcm1.continuousOn.intervalIntegrable_of_Icc zero_le_one) p p
  rw [← hent, hFTC, (hflat m (by omega)).1, (hflat m (by omega)).2]
  simp

end RoundedClocksExt
