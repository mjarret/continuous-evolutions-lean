/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersQuadVariation
public import RoundedClocksExt.AllOrdersBlockPhiOn
public import RoundedClocksExt.AllOrdersQuadGap

/-!
# Target H3: the varied identity around a diagonal base, entry by entry

`linear-identity.tex`, sec:H3, first differentiation. Let the base `H(s) = diag(λ(s))` be a smooth diagonal family
(not necessarily constant) and `h` a smooth Hermitian coupling direction, with `H + δh` non-aliased for `|δ| < ε`.
On the transition entry `(p, q)` with gap `x(s) = λ_p(s) − λ_q(s)`, the varied coefficient identity
(`linear_identity_leadOp_variation_local`) becomes a scalar identity (`variation_entry_diagonal_base`): the leading
operators act as their symbols `E_j(x(s))`, and the coupling derivatives of the leading operators and of the cell
average act on the (diagonal) base jets as divided differences of the symbols. Multiplied by `x(s)` it reads

`x (E_m(x) h_pq^{(m)} + Σ_{l=1}^m E_{m−l}(x) (Ψ_l^{(m−l)})_pq)
   = δ_{m1}(h_pq (H′_qq − H′_pp)(S(x) − 1) + x S(x) h′_pq)
     − h_pq (H^{(m)}_qq − H^{(m)}_pp)(E_m(x) − E_m(0)) − Σ_l h_pq (Φ_l^{(m−l)}_qq − Φ_l^{(m−l)}_pp)(E_{m−l}(x) − E_{m−l}(0))`,

`Ψ_l = ∂_δΦ_l[H + δh]|₀` (`corrVar`). The base jets `H^{(k)}` and `Φ_l^{(k)}` are diagonal (`blockComm_PhiOn`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix Finset
open UnitaryProducts UnitaryProducts.Corrector

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem eq_diagonal_of_offDiag {X : 𝕄} (h : ∀ p q, p ≠ q → X p q = 0) : X = diagonal (fun i ↦ X i i) := by
  ext a b
  by_cases hab : a = b
  · subst hab; simp
  · rw [h a b hab, diagonal_apply_ne _ hab]

/-- Iterated derivatives of a smooth family of diagonal matrices are diagonal. -/
theorem iteratedDeriv_offDiag {F : ℝ → 𝕄} (hF : ContDiff ℝ ∞ F) (hoff : ∀ s p q, p ≠ q → F s p q = 0) (k : ℕ)
    (s : ℝ) {p q : Fin d} (hpq : p ≠ q) : iteratedDeriv k F s p q = 0 := by
  have hc : ∀ s ∈ univ, BlockComm (fun i : Fin d ↦ (single i i 1 : 𝕄)) (F s) := fun s _ ↦ by
    rw [eq_diagonal_of_offDiag (hoff s)]; exact blockComm_single_diagonal _
  have h := blockComm_iteratedDerivWithin uniqueDiffOn_univ hF.contDiffOn hc k (mem_univ s)
  rw [iteratedDerivWithin_univ] at h
  exact offDiag_eq_zero_of_blockComm_single h hpq

theorem isHermitian_diagonal_real (y : Fin d → ℝ) : (diagonal fun i ↦ (y i : ℂ)).IsHermitian :=
  isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)

/-- **The varied identity around a diagonal base, on a transition entry.** -/
theorem variation_entry_diagonal_base [NeZero d] {H h : ℝ → 𝕄} {lam : ℝ → Fin d → ℝ} (hH : ContDiff ℝ ∞ H)
    (hdiag : ∀ s, H s = diagonal (fun i ↦ (lam s i : ℂ))) (hh : ContDiff ℝ ∞ h) (hhh : ∀ s, (h s).IsHermitian)
    {ε : ℝ} (hε : 0 < ε) (hunit : ∀ δ : ℝ, |δ| < ε → ∀ s, IsUnit (cellAvgL (H s + δ • h s))) {m : ℕ}
    (hm : 1 ≤ m) (s : ℝ) {p q : Fin d} (hpq : p ≠ q) :
    ((lam s p - lam s q : ℝ) : ℂ) * (cellStep m (lam s p - lam s q) * iteratedDeriv m h s p q
        + ∑ l ∈ Icc 1 m, cellStep (m - l) (lam s p - lam s q) * iteratedDeriv (m - l) (corrVar H h l) s p q)
      = (if m = 1 then h s p q * (deriv H s q q - deriv H s p p) * (cellSinc (lam s p - lam s q) - 1)
            + ((lam s p - lam s q : ℝ) : ℂ) * (cellSinc (lam s p - lam s q) * deriv h s p q) else 0)
        - (h s p q * (iteratedDeriv m H s q q - iteratedDeriv m H s p p)
              * (cellStep m (lam s p - lam s q) - cellStep m 0)
          + ∑ l ∈ Icc 1 m, h s p q * (iteratedDeriv (m - l) (PhiOn univ H l) s q q
              - iteratedDeriv (m - l) (PhiOn univ H l) s p p)
              * (cellStep (m - l) (lam s p - lam s q) - cellStep (m - l) 0)) := by
  set x : ℂ := ((lam s p - lam s q : ℝ) : ℂ) with hx
  have hherm : ∀ s, (H s).IsHermitian := fun s ↦ by rw [hdiag s]; exact isHermitian_diagonal_real _
  have hunit0 : ∀ s, IsUnit (cellAvgL (H s)) := fun s ↦ by simpa using hunit 0 (by simpa using hε) s
  have hoffH : ∀ s p q, p ≠ q → H s p q = 0 := fun s p q hpq ↦ by rw [hdiag s, diagonal_apply_ne _ hpq]
  have hdH : ∀ k, iteratedDeriv k H s = diagonal (fun i ↦ iteratedDeriv k H s i i) := fun k ↦
    eq_diagonal_of_offDiag fun p q hpq ↦ iteratedDeriv_offDiag hH hoffH k s hpq
  have hΦs : ∀ l, ContDiff ℝ ∞ (PhiOn univ H l) := fun l ↦
    contDiffOn_univ.1 (contDiffOn_PhiOn_of_isUnit uniqueDiffOn_univ H (fun s _ ↦ hunit0 s) hH.contDiffOn l)
  have hdΦ : ∀ l k, iteratedDeriv k (PhiOn univ H l) s =
      diagonal (fun i ↦ iteratedDeriv k (PhiOn univ H l) s i i) := fun l k ↦
    eq_diagonal_of_offDiag fun p q hpq ↦ iteratedDeriv_offDiag (hΦs l)
      (fun s p q hpq ↦ PhiOn_offDiag_eq_zero hH hunit0 (fun s ↦ hdiag s) l s hpq) k s hpq
  have key := linear_identity_leadOp_variation_local hH hh hherm hhh hε hunit hm s
  have e := congrArg (fun M : 𝕄 ↦ x * M p q) key
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply] at e
  rw [hdiag s] at e
  -- the symbols
  simp only [leadOp_diagonal_apply] at e
  -- the frame terms
  have hfr : ∀ j (Y : 𝕄), Y = diagonal (fun i ↦ Y i i) →
      x * deriv (fun δ : ℝ ↦ leadOp j ((diagonal fun i ↦ (lam s i : ℂ)) + δ • h s) Y) 0 p q
        = h s p q * (Y q q - Y p p) * (cellStep j (lam s p - lam s q) - cellStep j 0) := by
    intro j Y hY
    have h0 := deriv_leadOp_frame_apply j (lam s) (h s) (fun i ↦ Y i i) p q
    rw [← hY] at h0
    rw [hx]; exact h0
  have hcell : x * deriv (fun δ : ℝ ↦ cellAvgL ((diagonal fun i ↦ (lam s i : ℂ)) + δ • h s)) 0 (deriv H s) p q
      = h s p q * (deriv H s q q - deriv H s p p) * (cellSinc (lam s p - lam s q) - 1) := by
    have h1 : deriv H s = diagonal (fun i ↦ deriv H s i i) := by
      simpa only [iteratedDeriv_one] using hdH 1
    have h0 := deriv_cellAvgL_frame_apply (lam s) (h s) (fun i ↦ deriv H s i i) p q
    rw [← h1] at h0
    rw [hx]; exact h0
  have hS : cellAvgL (diagonal fun i ↦ (lam s i : ℂ)) (deriv h s) p q = cellSinc (lam s p - lam s q) * deriv h s p q := by
    rw [cellAvgL_apply, cellAvg_diagonal_apply]
  have hA := hfr m _ (hdH m)
  have hsum : x * ∑ l ∈ Icc 1 m, deriv (fun δ : ℝ ↦ leadOp (m - l) ((diagonal fun i ↦ (lam s i : ℂ)) + δ • h s)
        (iteratedDeriv (m - l) (PhiOn univ H l) s)) 0 p q
      = ∑ l ∈ Icc 1 m, h s p q * (iteratedDeriv (m - l) (PhiOn univ H l) s q q
          - iteratedDeriv (m - l) (PhiOn univ H l) s p p)
          * (cellStep (m - l) (lam s p - lam s q) - cellStep (m - l) 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ hfr _ _ (hdΦ l _)
  by_cases hm1 : m = 1
  · simp only [if_pos hm1, Matrix.add_apply] at e ⊢
    rw [hS] at e
    linear_combination e + hcell - hA - hsum
  · simp only [if_neg hm1, Matrix.zero_apply] at e ⊢
    linear_combination e - hA - hsum

end RoundedClocksExt
