/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDriftCommuting

/-!
# The drift numbers as multiple operator integrals (F4, every order)

For eigenvalues `λ_q` and spectral projections `P_q` of `H(s)`, the multiple operator integral of a kernel
`f(x_0, …, x_j)` applied to matrices `X_1, …, X_j` is
`moiE λ P [X_1, …, X_j] f = Σ_{q_0, …, q_j} f(λ_{q_0}, …, λ_{q_j}) P_{q_0} X_1 P_{q_1} ⋯ X_j P_{q_j}`,
the multivariable functional calculus of `adj H` with one variable per transition. It depends on `H(s)` only through
its spectral resolution (no eigenframe phases). `walkM_eq_moiE` identifies walk sums with these operators, and
`nfDrift_PhiOn_eq_moi` writes every drift number as
`ω_p^{(n)} = ∫₀¹ Σ_{t ∈ driftKer n} ⟨ψ_p, moiE λ P [H^{(α_1)}, …, H^{(α_j)}] ϖ_t ψ_p⟩ ds`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The multiple operator integral `Σ f(λ_{q_0}, …, λ_{q_j}) P_{q_0} X_1 P_{q_1} ⋯ X_j P_{q_j}`. -/
def moiE (lam : Fin d → ℝ) (P : Fin d → 𝕄) : List 𝕄 → (List ℝ → ℂ) → 𝕄
  | [], f => ∑ q, f [lam q] • P q
  | X :: Xs, f => ∑ q, P q * X * moiE lam P Xs (fun xs ↦ f (lam q :: xs))

/-- **Walk sums are multiple operator integrals.** If `A⋆ P_q A = e_q e_q⋆` (`P_q` the spectral projections of an
eigenframe `A`), then `A⋆ moiE λ P [Y_{α_1}, …, Y_{α_j}] f A = walkM λ (A⋆ Y A) α f`. -/
theorem walkM_eq_moiE {A : 𝕄} (hAu : star A * A = 1) (hAu' : A * star A = 1) (lam : Fin d → ℝ) (P : Fin d → 𝕄)
    (hP : ∀ q, star A * P q * A = diagonal (fun x ↦ if x = q then (1 : ℂ) else 0)) (Y : ℕ → 𝕄) :
    ∀ (α : List ℕ) (f : List ℝ → ℂ),
      star A * moiE lam P (α.map Y) f * A = walkM lam (fun k ↦ star A * Y k * A) α f := by
  intro α
  induction α with
  | nil =>
    intro f
    ext p r
    simp only [List.map_nil, moiE, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hP,
      Matrix.sum_apply, Matrix.smul_apply, diagonal_apply, walkM, walkE, Matrix.of_apply, smul_eq_mul]
    by_cases hpr : p = r
    · subst hpr; simp
    · simp [hpr]
  | cons k α ih =>
    intro f
    have e : ∀ q, star A * (P q * Y k * moiE lam P (α.map Y) (fun xs ↦ f (lam q :: xs))) * A =
        (star A * P q * A) * (star A * Y k * A) * (star A * moiE lam P (α.map Y) (fun xs ↦ f (lam q :: xs)) * A) := by
      intro q
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc A (star A), hAu', Matrix.one_mul, ← Matrix.mul_assoc A (star A), hAu', Matrix.one_mul]
    ext p r
    simp only [List.map_cons, moiE, Matrix.mul_sum, Matrix.sum_mul, e, hP, ih, Matrix.sum_apply]
    simp only [Matrix.mul_assoc (diagonal _), diagonal_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [walkM, walkE, Matrix.of_apply, Matrix.mul_apply]

/-- **(F4) at every order.** Under the hypotheses of `nfDrift_PhiOn_eq_driftKer`, with `P_q(s) = A(s) e_q e_q⋆ A(s)⋆`
the spectral projections of `H(s)` and `ψ_p(s) = A(s) e_p`:
`ω_p^{(n)} = ∫₀¹ Σ_{t ∈ driftKer n} ⟨ψ_p, moiE λ(s) P(s) [H^{(α_1)}(s), …, H^{(α_j)}(s)] ϖ_t ψ_p⟩ ds`. -/
theorem nfDrift_PhiOn_eq_moi {H A : ℝ → 𝕄} {lam : Fin d → ℝ → ℝ}
    (hHs : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ A (Icc 0 1) s)
    (hlam : ∀ v, ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ (lam v) (Icc 0 1) s)
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s)))
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, (star (A s) * derivWithin A (Icc 0 1) s) p p = 0) (p : Fin d) (n : ℕ) :
    nfDrift lam A (PhiOn (Icc 0 1) H) p n = ∫ s in (0 : ℝ)..1, ((driftKer n).map fun t ↦
      (star (A s) * moiE (lam · s) (fun q ↦ A s * diagonal (fun x ↦ if x = q then (1 : ℂ) else 0) * star (A s))
        (t.1.map fun k ↦ iteratedDerivWithin k H (Icc 0 1) s) t.2 * A s) p p).sum := by
  obtain ⟨-, e⟩ := nfDrift_PhiOn_eq_driftKer hHs hA hlam hsep hAu hAu' hHA hunit h0 p n
  rw [e]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le zero_le_one] at hs
  beta_reduce
  congr 1
  refine List.map_congr_left fun t _ ↦ ?_
  have hP : ∀ q, star (A s) * (A s * diagonal (fun x ↦ if x = q then (1 : ℂ) else 0) * star (A s)) * A s =
      diagonal (fun x ↦ if x = q then (1 : ℂ) else 0) := fun q ↦ by
    rw [show star (A s) * (A s * diagonal (fun x ↦ if x = q then (1 : ℂ) else 0) * star (A s)) * A s =
      (star (A s) * A s) * diagonal (fun x ↦ if x = q then (1 : ℂ) else 0) * (star (A s) * A s) by
        simp only [Matrix.mul_assoc], hAu s hs, Matrix.one_mul, Matrix.mul_one]
  rw [walkM_eq_moiE (hAu s hs) (hAu' s hs) (lam · s) _ hP (fun k ↦ iteratedDerivWithin k H (Icc 0 1) s) t.1 t.2]
  rfl

end RoundedClocksExt
