/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersNormalFormFixed
public import RoundedClocksExt.AllOrdersDriftEquivariant

/-!
# Drift numbers of rotating families: reduction to constant data (toward F3 in Lean)

For a rotating family `H(s) = W(s) H(0) W(s)⋆` the corrections rotate with it (`Phi_rotating_zero`). In the frame
`A(s) = W(s) V₀` (not parallel; `nfDrift` and `nf_cor_fixed_evolution` accept any smooth unitary eigenframe) the frame
corrections `L_n = A⋆Φ_nA − [n = 1] iA⋆A'` are *constant* when `A' = Z A` and `Z` commutes with `W(s)`
(`frameL_rotating`). With constant eigenvalues the normal-form recursion then has no derivative terms: it is the
Rayleigh–Schrödinger recursion `rsRes` of constant data (`nfRes_const`), and the drift numbers are differences of its
diagonals (`nfDrift_const`, `nfDrift_rotating`). At order `3` the diagonal is explicit (`rsRes_three_diag`):

  `(R₃)_pp = (L₃)_pp + Σ_q ((L₂)_pq (X₁)_qp + (L₁)_pq (X₂)_qp)`.

This is step (ii)/(iii) of the Lean route of normalform.tex prop:oddprec (decision D34 in AO-STATE6.md); what
remains is the value of `Φ₁(0), Φ₂(0), Φ₃(0)` for the constant-rate precessing family.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The normal-form recursion for constant data (Rayleigh–Schrödinger): `nfRes` without the derivative term. -/
def rsRes (μ : Fin d → ℝ) (C : ℕ → 𝕄) : ℕ → 𝕄
  | 0 => 0
  | n + 1 => C (n + 1) +
      ∑ k : Fin (n + 1), (if hk : (k : ℕ) = 0 then 0 else
        C (n + 1 - k) * homSolve μ (rsRes μ C k) -
          homSolve μ (rsRes μ C k) * diagonal (fun p ↦ rsRes μ C (n + 1 - k) p p))
termination_by n => n
decreasing_by all_goals (first | exact k.isLt | omega)

theorem rsRes_succ (μ : Fin d → ℝ) (C : ℕ → 𝕄) (n : ℕ) :
    rsRes μ C (n + 1) = C (n + 1) +
      ∑ k ∈ Finset.Ico 1 (n + 1), (C (n + 1 - k) * homSolve μ (rsRes μ C k) -
        homSolve μ (rsRes μ C k) * diagonal (fun p ↦ rsRes μ C (n + 1 - k) p p)) := by
  rw [rsRes]
  congr 1
  rw [Finset.sum_fin_eq_sum_range, Finset.range_eq_Ico]
  rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) (Nat.succ_le_succ (Nat.zero_le n))]
  rw [Finset.sum_eq_zero (s := Finset.Ico 0 1) (fun x hx ↦ by
    rw [Finset.mem_Ico] at hx
    have hx0 : x = 0 := by omega
    subst hx0
    simp), zero_add]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  rw [dif_pos (by omega), dif_neg (fun h ↦ by simp only [Fin.val_mk] at h; omega)]

/-- **Constant data.** If the eigenvalues and the frame corrections are constant on `[0, 1]`, the normal-form
residuals are the Rayleigh–Schrödinger residuals there. -/
theorem nfRes_const {lam : Fin d → ℝ → ℝ} {L : ℕ → ℝ → 𝕄} {μ : Fin d → ℝ} {C : ℕ → 𝕄}
    (hlam : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, lam p s = μ p) (hL : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, L n s = C n) :
    ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, nfRes lam L n s = rsRes μ C n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hs
    have hlams : (fun p ↦ lam p s) = μ := funext fun p ↦ hlam p s hs
    cases n with
    | zero => rw [nfRes, rsRes]
    | succ n =>
      rw [nfRes_succ, rsRes_succ, hL (n + 1) s hs]
      have hEq : EqOn (nfX lam L n) (fun _ ↦ homSolve μ (rsRes μ C n)) (Icc 0 1) := fun t ht ↦ by
        simp only [nfX, ih n (Nat.lt_succ_self n) t ht, funext fun p ↦ hlam p t ht]
      have hder : derivWithin (nfX lam L n) (Icc 0 1) s = 0 := by
        rw [derivWithin_congr hEq (hEq hs)]
        simp
      rw [hder, smul_zero, sub_zero]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      simp only [nfX, nfΓ, hlams, ih k (by omega) s hs, ih (n + 1 - k) (by omega) s hs, hL (n + 1 - k) s hs]

/-- **Drift numbers from constant data.** -/
theorem nfDrift_const {lam : Fin d → ℝ → ℝ} {A : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} {μ : Fin d → ℝ} {C C₀ : ℕ → 𝕄}
    (hlam : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, lam p s = μ p) (hL : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, frameL A Φ n s = C n)
    (hL₀ : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, frameL A (fun _ _ ↦ 0) n s = C₀ n) (p : Fin d) (n : ℕ) :
    nfDrift lam A Φ p n = rsRes μ C n p p - rsRes μ C₀ n p p := by
  rw [nfDrift, intervalIntegral.integral_congr (g := fun _ ↦ rsRes μ C n p p - rsRes μ C₀ n p p)
    (fun s hs ↦ by
      rw [uIcc_of_le zero_le_one] at hs
      simp only [nfRes_const hlam hL n s hs, nfRes_const hlam hL₀ n s hs])]
  simp

/-- **Frame corrections of a rotating family.** For `A(s) = W(s)V₀`, `A' = ZA` on `[0, 1]`, `W(s)⋆ZW(s) = Z` and
`Φ_n(s) = W(s)Φ_n(0)W(s)⋆` on `[0, 1]`: `L_n = V₀⋆Φ_n(0)V₀ − [n = 1] iV₀⋆ZV₀`, constant in `s`. -/
theorem frameL_rotating {A W : ℝ → 𝕄} {V₀ Z : 𝕄} {Φ : ℕ → ℝ → 𝕄} (hA : ∀ s, A s = W s * V₀)
    (hWu : ∀ s, star (W s) * W s = 1) (hZW : ∀ s, star (W s) * Z * W s = Z)
    (hA' : ∀ s ∈ Icc (0 : ℝ) 1, derivWithin A (Icc 0 1) s = Z * A s)
    (hΦ : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, Φ n s = W s * Φ n 0 * star (W s)) (n : ℕ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    frameL A Φ n s = star V₀ * Φ n 0 * V₀ - (if n = 1 then I • (star V₀ * Z * V₀) else 0) := by
  have h1 : star (A s) * Φ n s * A s = star V₀ * Φ n 0 * V₀ := by
    rw [hΦ n s hs, hA s, Matrix.star_mul]
    calc star V₀ * star (W s) * (W s * Φ n 0 * star (W s)) * (W s * V₀)
        = star V₀ * (star (W s) * W s) * Φ n 0 * (star (W s) * W s) * V₀ := by noncomm_ring
      _ = star V₀ * Φ n 0 * V₀ := by rw [hWu, Matrix.mul_one, Matrix.mul_one]
  have h2 : star (A s) * derivWithin A (Icc 0 1) s = star V₀ * Z * V₀ := by
    rw [hA' s hs, hA s, Matrix.star_mul]
    calc star V₀ * star (W s) * (Z * (W s * V₀)) = star V₀ * (star (W s) * Z * W s) * V₀ := by noncomm_ring
      _ = star V₀ * Z * V₀ := by rw [hZW]
  rw [frameL, h1, h2]

/-- **Drift numbers of a rotating family** in the frame `A = W V₀`, with constant eigenvalues: differences of the
Rayleigh–Schrödinger diagonals of `L_n = V₀⋆Φ_n(0)V₀ − [n = 1] iV₀⋆ZV₀` and of `L⁰_n = −[n = 1] iV₀⋆ZV₀`. -/
theorem nfDrift_rotating {lam : Fin d → ℝ → ℝ} {A W : ℝ → 𝕄} {V₀ Z : 𝕄} {Φ : ℕ → ℝ → 𝕄} {μ : Fin d → ℝ}
    (hlam : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, lam p s = μ p) (hA : ∀ s, A s = W s * V₀)
    (hWu : ∀ s, star (W s) * W s = 1) (hZW : ∀ s, star (W s) * Z * W s = Z)
    (hA' : ∀ s ∈ Icc (0 : ℝ) 1, derivWithin A (Icc 0 1) s = Z * A s)
    (hΦ : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, Φ n s = W s * Φ n 0 * star (W s)) (p : Fin d) (n : ℕ) :
    nfDrift lam A Φ p n =
      rsRes μ (fun m ↦ star V₀ * Φ m 0 * V₀ - (if m = 1 then I • (star V₀ * Z * V₀) else 0)) n p p -
        rsRes μ (fun m ↦ star V₀ * (0 : 𝕄) * V₀ - (if m = 1 then I • (star V₀ * Z * V₀) else 0)) n p p :=
  nfDrift_const hlam (frameL_rotating hA hWu hZW hA' hΦ)
    (frameL_rotating (Φ := fun _ _ ↦ 0) hA hWu hZW hA' (fun _ _ _ ↦ by simp)) p n

theorem rsRes_one (μ : Fin d → ℝ) (C : ℕ → 𝕄) : rsRes μ C 1 = C 1 := by
  rw [rsRes_succ]; simp

theorem rsRes_two (μ : Fin d → ℝ) (C : ℕ → 𝕄) :
    rsRes μ C 2 = C 2 + (C 1 * homSolve μ (C 1) - homSolve μ (C 1) * diagonal (fun p ↦ C 1 p p)) := by
  rw [rsRes_succ]; simp [rsRes_one]

theorem homSolve_mul_diagonal_diag (μ : Fin d → ℝ) (R : 𝕄) (v : Fin d → ℂ) (p : Fin d) :
    (homSolve μ R * diagonal v) p p = 0 := by
  rw [mul_diagonal, homSolve_diag, zero_mul]

/-- **Order 2, diagonal**: `(R₂)_pp = (L₂)_pp + Σ_q (L₁)_pq (X₁)_qp`. -/
theorem rsRes_two_diag (μ : Fin d → ℝ) (C : ℕ → 𝕄) (p : Fin d) :
    rsRes μ C 2 p p = C 2 p p + ∑ q, C 1 p q * homSolve μ (C 1) q p := by
  rw [rsRes_two, Matrix.add_apply, Matrix.sub_apply, homSolve_mul_diagonal_diag, sub_zero, Matrix.mul_apply]

/-- **Order 3, diagonal**: `(R₃)_pp = (L₃)_pp + Σ_q ((L₂)_pq (X₁)_qp + (L₁)_pq (X₂)_qp)`, `X_k = homSolve μ R_k`. -/
theorem rsRes_three_diag (μ : Fin d → ℝ) (C : ℕ → 𝕄) (p : Fin d) :
    rsRes μ C 3 p p = C 3 p p +
      ∑ q, (C 2 p q * homSolve μ (C 1) q p + C 1 p q * homSolve μ (rsRes μ C 2) q p) := by
  rw [rsRes_succ, show Finset.Ico 1 (2 + 1) = {1, 2} from rfl, Finset.sum_pair (by norm_num)]
  simp only [Matrix.add_apply, Matrix.sub_apply, homSolve_mul_diagonal_diag, sub_zero, rsRes_one,
    show 2 + 1 - 1 = 2 from rfl, show 2 + 1 - 2 = 1 from rfl]
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]

end RoundedClocksExt
