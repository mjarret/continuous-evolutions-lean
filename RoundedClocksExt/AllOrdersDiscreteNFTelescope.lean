/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDiscreteNF

/-!
# Target G3: the discrete normal form turns the clock into a product of diagonal matrices

normalform.tex, `sec:discretenf`, the exact (non-formal) algebra behind `eq:omegadnf`. The clock is the product
`V_N = M_{N−1} ⋯ M_0` of its steps `M_k = A_k E_k A_k†` (`A_k` unitary eigenframes, `E_k` diagonal).

* `clock_eigenframe`: `V_N = A_N (O_{N−1} E_{N−1} ⋯ O_0 E_0) A_0†` with the overlaps `O_k = A_{k+1}† A_k`.
* `clock_telescope`: if invertible gauges `B_k` solve the discrete normal form equation
  `O_k E_k B_k = B_{k+1} E_k D_k` at every step, then `(∏ O_k E_k) B_0 = B_N (∏ E_k D_k)`.
* `stepProd_diagonal`: a product of diagonal steps is diagonal, with the products of the entries.
* `dnfOverlap`: the Taylor coefficients `O_n = (1/n!) (A^{(n)})† A` of `O(s) = A(s+ε)† A(s)`;
  `dnfOverlap_zero` (`O_0 = 1` for a unitary frame).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator
open Complex Matrix

set_option linter.style.longLine false

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The ordered product `M_{n−1} ⋯ M_1 M_0` of the steps (later steps to the left). -/
def stepProd (M : ℕ → 𝕄) : ℕ → 𝕄
  | 0 => 1
  | n + 1 => M n * stepProd M n

/-- **The clock in the moving eigenframe.** With unitary frames `A_k`,
`M_{N−1} ⋯ M_0 = A_N (O_{N−1} E_{N−1} ⋯ O_0 E_0) A_0†` for `M_k = A_k E_k A_k†`, `O_k = A_{k+1}† A_k`. -/
theorem clock_eigenframe (A E : ℕ → 𝕄) (hA : ∀ k, A k * (A k)ᴴ = 1) (N : ℕ) :
    stepProd (fun k ↦ A k * E k * (A k)ᴴ) N =
      A N * stepProd (fun k ↦ (A (k + 1))ᴴ * A k * E k) N * (A 0)ᴴ := by
  induction N with
  | zero => simp [stepProd, hA 0]
  | succ n ih =>
    simp only [stepProd, ih]
    have h := hA (n + 1)
    calc A n * E n * (A n)ᴴ * (A n * stepProd (fun k ↦ (A (k + 1))ᴴ * A k * E k) n * (A 0)ᴴ)
        = A n * E n * ((A n)ᴴ * A n) * stepProd (fun k ↦ (A (k + 1))ᴴ * A k * E k) n * (A 0)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = A n * E n * stepProd (fun k ↦ (A (k + 1))ᴴ * A k * E k) n * (A 0)ᴴ := by
          rw [(Matrix.mul_eq_one_comm).mp (hA n), Matrix.mul_one]
      _ = (A (n + 1) * (A (n + 1))ᴴ) * A n * E n * stepProd (fun k ↦ (A (k + 1))ᴴ * A k * E k) n *
            (A 0)ᴴ := by rw [h, Matrix.one_mul]
      _ = A (n + 1) * ((A (n + 1))ᴴ * A n * E n * stepProd (fun k ↦ (A (k + 1))ᴴ * A k * E k) n) *
            (A 0)ᴴ := by simp only [Matrix.mul_assoc]

/-- **Telescoping.** If `O_k E_k B_k = B_{k+1} E_k D_k` for all `k < N` (the discrete normal form equation
along the grid), then `(O_{N−1} E_{N−1} ⋯ O_0 E_0) B_0 = B_N (E_{N−1} D_{N−1} ⋯ E_0 D_0)`. -/
theorem clock_telescope (O E B D : ℕ → 𝕄) (N : ℕ)
    (h : ∀ k < N, O k * E k * B k = B (k + 1) * E k * D k) :
    stepProd (fun k ↦ O k * E k) N * B 0 = B N * stepProd (fun k ↦ E k * D k) N := by
  induction N with
  | zero => simp [stepProd]
  | succ n ih =>
    have ih' := ih fun k hk ↦ h k (by omega)
    simp only [stepProd]
    calc O n * E n * stepProd (fun k ↦ O k * E k) n * B 0
        = O n * E n * (stepProd (fun k ↦ O k * E k) n * B 0) := by simp only [Matrix.mul_assoc]
      _ = O n * E n * B n * stepProd (fun k ↦ E k * D k) n := by rw [ih']; simp only [Matrix.mul_assoc]
      _ = B (n + 1) * E n * D n * stepProd (fun k ↦ E k * D k) n := by rw [h n (by omega)]
      _ = B (n + 1) * (E n * D n * stepProd (fun k ↦ E k * D k) n) := by simp only [Matrix.mul_assoc]

/-- A product of diagonal steps is diagonal, entry by entry the product of the entries. -/
theorem stepProd_diagonal (e : ℕ → Fin d → ℂ) (N : ℕ) :
    stepProd (fun k ↦ diagonal (e k)) N = diagonal fun p ↦ ∏ k ∈ Finset.range N, e k p := by
  induction N with
  | zero => simp [stepProd]
  | succ n ih =>
    simp only [stepProd, ih, diagonal_mul_diagonal, Finset.prod_range_succ]
    congr 1; funext p; ring

/-- **The clock as a product of phases.** Unitary frames, diagonal steps `E_k`, gauges `B_k` solving the
discrete normal form equation with diagonal `D_k`: `V_N A_0 B_0 = A_N B_N diag(∏_k (E_k)_pp (D_k)_pp)`. -/
theorem clock_phases (A B : ℕ → 𝕄) (e δ : ℕ → Fin d → ℂ) (hA : ∀ k, A k * (A k)ᴴ = 1) (N : ℕ)
    (h : ∀ k < N, (A (k + 1))ᴴ * A k * diagonal (e k) * B k = B (k + 1) * diagonal (e k) * diagonal (δ k)) :
    stepProd (fun k ↦ A k * diagonal (e k) * (A k)ᴴ) N * (A 0 * B 0) =
      A N * B N * diagonal fun p ↦ ∏ k ∈ Finset.range N, (e k p * δ k p) := by
  rw [clock_eigenframe A _ hA N]
  have hT := clock_telescope (fun k ↦ (A (k + 1))ᴴ * A k) (fun k ↦ diagonal (e k)) B
    (fun k ↦ diagonal (δ k)) N h
  have hD := stepProd_diagonal (fun k p ↦ e k p * δ k p) N
  simp only [diagonal_mul_diagonal] at hT
  rw [← hD, Matrix.mul_assoc (A N) (B N), ← hT]
  have h0 : (A 0)ᴴ * A 0 = 1 := (Matrix.mul_eq_one_comm).mp (hA 0)
  calc A N * stepProd (fun k ↦ (A (k + 1))ᴴ * A k * diagonal (e k)) N * (A 0)ᴴ * (A 0 * B 0)
      = A N * stepProd (fun k ↦ (A (k + 1))ᴴ * A k * diagonal (e k)) N * ((A 0)ᴴ * A 0) * B 0 := by
        simp only [Matrix.mul_assoc]
    _ = A N * (stepProd (fun k ↦ (A (k + 1))ᴴ * A k * diagonal (e k)) N * B 0) := by
        rw [h0, Matrix.mul_one, Matrix.mul_assoc]

/-- The Taylor coefficients of the overlap `O(s) = A(s+ε)† A(s)`: `O_n = (1/n!) (A^{(n)}(s))† A(s)`. -/
def dnfOverlap (A : ℝ → 𝕄) (n : ℕ) (s : ℝ) : 𝕄 :=
  (((n.factorial : ℝ) : ℂ)⁻¹ • (iteratedDeriv n A s)ᴴ) * A s

/-- `O_0 = A† A = 1` for a unitary frame (the normalization used by `dnf_identity`). -/
theorem dnfOverlap_zero (A : ℝ → 𝕄) (hA : ∀ s, (A s)ᴴ * A s = 1) (s : ℝ) : dnfOverlap A 0 s = 1 := by
  simp [dnfOverlap, hA s]

/-- `O_1 = (A')† A`, so by `dnf_one_diag` the first phase correction is `(D_1)_pp = ((A')† A)_pp`,
zero for a parallel frame. -/
theorem dnfD_one_overlap (lam : Fin d → ℝ → ℝ) (A : ℝ → 𝕄) (s : ℝ) (p : Fin d) :
    dnfD lam (dnfOverlap A) 1 s p p = ((deriv A s)ᴴ * A s) p p := by
  rw [dnf_one_diag]; simp [dnfOverlap]

end RoundedClocksExt
