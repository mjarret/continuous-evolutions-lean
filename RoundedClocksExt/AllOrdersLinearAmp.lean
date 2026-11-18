/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersLinearExist

/-!
# Target G3: the continuous linear amplitude recursion (normalform.tex sec:linamp)

In a smooth parallel eigenframe `A` of `H = A Λ A†` (connection `a = A†A'`, zero diagonal), the evolution of
`i ε ∂_s U = H U` is sought as `U(s) A(0) ≈ A(s) W(s) F(s)` with `F = diag(e^{−iT∫λ_p})` and *unnormalized*
amplitudes `W = Σ ε^n W_n`. Then `[Λ, W] = i ε (W' + a W)`, which is linear in `W`. Order by order:

* `(W_n)_pq = i (W_{n−1}' + a W_{n−1})_pq / (λ_p − λ_q)` off the diagonal (division by the transition), and
* `(W_n)_pp(s) = −∫_0^s (a W_n)_pp` on the diagonal (the diagonal of the next order, which by `a_pp = 0` involves
  only the off-diagonal entries of `W_n`).

* `linAmp`: the recursion.
* `contDiff_linAmp`: every coefficient is smooth (smooth separated eigenvalues, smooth `a`).
* `linAmp_offDiag`, `hasDerivAt_linAmp_diag`: the two halves of the step.
* `linAmp_identity`: the identity of every order, `Λ W_{n+1} − W_{n+1} Λ = i (W_n' + a W_n)`.
* `linAmp_diag_zero`: the diagonal starts at `0` at `s = 0`.

The discrete recursion, the Duhamel estimates for these amplitudes and the formula
`ω_p^{(n)} = i [ε^{n−1}] (log z_p − log w_p)` (thm:linamp) are paper only.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- Off-diagonal step: `(W_{n+1})_pq = i (W_n' + a W_n)_pq / (λ_p − λ_q)`, zero on the diagonal. -/
def ampOff (lam : Fin d → ℝ → ℝ) (a W : ℝ → 𝕄) (s : ℝ) : 𝕄 :=
  Matrix.of fun p q ↦ if p = q then 0 else
    I * (deriv W s + a s * W s) p q / (((lam p s - lam q s : ℝ)) : ℂ)

/-- One step of the recursion: off-diagonal part plus the diagonal `−∫_0^s (a W_{n+1})_pp`. -/
def ampNext (lam : Fin d → ℝ → ℝ) (a W : ℝ → 𝕄) (s : ℝ) : 𝕄 :=
  ampOff lam a W s + diagonal fun p ↦ -∫ t in (0 : ℝ)..s, (a t * ampOff lam a W t) p p

/-- **The continuous linear amplitude recursion** `W_n`. -/
def linAmp (lam : Fin d → ℝ → ℝ) (a : ℝ → 𝕄) : ℕ → ℝ → 𝕄
  | 0 => fun _ ↦ 1
  | n + 1 => ampNext lam a (linAmp lam a n)

theorem linAmp_succ (lam : Fin d → ℝ → ℝ) (a : ℝ → 𝕄) (n : ℕ) :
    linAmp lam a (n + 1) = ampNext lam a (linAmp lam a n) := rfl

theorem contDiff_ampOff {lam : Fin d → ℝ → ℝ} {a W : ℝ → 𝕄} (hlam : ∀ p, ContDiff ℝ ∞ (lam p))
    (hsep : ∀ s p q, p ≠ q → lam p s ≠ lam q s) (ha : ContDiff ℝ ∞ a) (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (ampOff lam a W) := by
  have hW' : ContDiff ℝ ∞ (deriv W) := (contDiff_infty_iff_deriv.1 hW).2
  have hV : ContDiff ℝ ∞ (fun s ↦ deriv W s + a s * W s) := hW'.add (dnf_contDiff_mul ha hW)
  rw [dnf_contDiff_iff_entry] at hV ⊢
  intro p q
  simp only [ampOff, Matrix.of_apply]
  by_cases hpq : p = q
  · subst hpq; simp only [if_true]; exact contDiff_const
  · simp only [if_neg hpq]
    have e : (fun s ↦ I * (deriv W s + a s * W s) p q / (((lam p s - lam q s : ℝ)) : ℂ)) =
        fun s ↦ I * (deriv W s + a s * W s) p q * (((lam p s - lam q s)⁻¹ : ℝ) : ℂ) := by
      funext s; rw [div_eq_mul_inv, Complex.ofReal_inv]
    rw [e]
    exact (contDiff_const.mul (hV p q)).mul (Complex.ofRealCLM.contDiff.comp
      (((hlam p).sub (hlam q)).inv fun s ↦ sub_ne_zero.mpr (hsep s p q hpq)))

theorem contDiff_ampNext {lam : Fin d → ℝ → ℝ} {a W : ℝ → 𝕄} (hlam : ∀ p, ContDiff ℝ ∞ (lam p))
    (hsep : ∀ s p q, p ≠ q → lam p s ≠ lam q s) (ha : ContDiff ℝ ∞ a) (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (ampNext lam a W) := by
  have ho := contDiff_ampOff hlam hsep ha hW
  have hm := dnf_contDiff_mul ha ho
  rw [dnf_contDiff_iff_entry] at hm
  exact ho.add (contDiff_diagonal_fun fun p ↦ (contDiff_primitive (hm p p) 0).neg)

/-- Every coefficient of the recursion is smooth. -/
theorem contDiff_linAmp {lam : Fin d → ℝ → ℝ} {a : ℝ → 𝕄} (hlam : ∀ p, ContDiff ℝ ∞ (lam p))
    (hsep : ∀ s p q, p ≠ q → lam p s ≠ lam q s) (ha : ContDiff ℝ ∞ a) (n : ℕ) :
    ContDiff ℝ ∞ (linAmp lam a n) := by
  induction n with
  | zero => exact contDiff_const
  | succ n ih => exact contDiff_ampNext hlam hsep ha ih

/-- Off-diagonal half of the step: `(λ_p − λ_q)(W_{n+1})_pq = i (W_n' + a W_n)_pq`. -/
theorem linAmp_offDiag (lam : Fin d → ℝ → ℝ) (a : ℝ → 𝕄) (n : ℕ) (s : ℝ) {p q : Fin d} (hpq : p ≠ q)
    (hs : lam p s ≠ lam q s) :
    (((lam p s - lam q s : ℝ)) : ℂ) * linAmp lam a (n + 1) s p q =
      I * (deriv (linAmp lam a n) s + a s * linAmp lam a n s) p q := by
  have hx : (((lam p s - lam q s : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr hs
  simp only [linAmp_succ, ampNext, ampOff, Matrix.add_apply, Matrix.of_apply, if_neg hpq,
    diagonal_apply_ne _ hpq, add_zero]
  field_simp

theorem mul_ampNext_diag {lam : Fin d → ℝ → ℝ} {a W : ℝ → 𝕄} (hdiag : ∀ s p, a s p p = 0) (s : ℝ) (p : Fin d) :
    (a s * ampNext lam a W s) p p = (a s * ampOff lam a W s) p p := by
  simp [ampNext, Matrix.mul_add, Matrix.mul_diagonal, hdiag]

/-- Diagonal half of the step: `(W_n)_pp' = −(a W_n)_pp` (for every `n`, including `W_0 = 1`). -/
theorem hasDerivAt_linAmp_diag {lam : Fin d → ℝ → ℝ} {a : ℝ → 𝕄} (hlam : ∀ p, ContDiff ℝ ∞ (lam p))
    (hsep : ∀ s p q, p ≠ q → lam p s ≠ lam q s) (ha : ContDiff ℝ ∞ a) (hdiag : ∀ s p, a s p p = 0)
    (n : ℕ) (s : ℝ) (p : Fin d) :
    HasDerivAt (fun s ↦ linAmp lam a n s p p) (-(a s * linAmp lam a n s) p p) s := by
  cases n with
  | zero => simp [linAmp, hdiag]; exact hasDerivAt_const s (1 : ℂ)
  | succ n =>
    have ho := contDiff_ampOff hlam hsep ha (contDiff_linAmp hlam hsep ha n)
    have hm := dnf_contDiff_mul ha ho
    rw [dnf_contDiff_iff_entry] at hm
    have hI := ((hm p p).continuous.integral_hasStrictDerivAt 0 s).hasDerivAt.neg
    rw [linAmp_succ, mul_ampNext_diag hdiag]
    have e : (fun s ↦ ampNext lam a (linAmp lam a n) s p p) =
        fun s ↦ -∫ t in (0 : ℝ)..s, (a t * ampOff lam a (linAmp lam a n) t) p p := by
      funext r; simp [ampNext, ampOff]
    rw [e]; exact hI

theorem hasDerivAt_entry {F : ℝ → 𝕄} {s : ℝ} (hF : DifferentiableAt ℝ F s) (p q : Fin d) :
    HasDerivAt (fun r ↦ F r p q) (deriv F s p q) s := by
  let L : 𝕄 →L[ℝ] ℂ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) q).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ Fin d → ℂ) p)
  exact L.hasFDerivAt.comp_hasDerivAt s hF.hasDerivAt

/-- **The identity of every order**: `Λ W_{n+1} − W_{n+1} Λ = i (W_n' + a W_n)` at every `s`. -/
theorem linAmp_identity {lam : Fin d → ℝ → ℝ} {a : ℝ → 𝕄} (hlam : ∀ p, ContDiff ℝ ∞ (lam p))
    (hsep : ∀ s p q, p ≠ q → lam p s ≠ lam q s) (ha : ContDiff ℝ ∞ a) (hdiag : ∀ s p, a s p p = 0)
    (n : ℕ) (s : ℝ) :
    diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) * linAmp lam a (n + 1) s -
        linAmp lam a (n + 1) s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) =
      I • (deriv (linAmp lam a n) s + a s * linAmp lam a n s) := by
  ext p q
  simp only [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases hpq : p = q
  · subst hpq
    have hd := (hasDerivAt_entry ((contDiff_linAmp hlam hsep ha n).differentiable (by simp) s) p p).unique
      (hasDerivAt_linAmp_diag hlam hsep ha hdiag n s p)
    rw [Matrix.add_apply, hd]; ring
  · rw [← linAmp_offDiag lam a n s hpq (hsep s p q hpq)]; push_cast; ring

/-- The diagonal of every correction vanishes at `s = 0`. -/
theorem linAmp_diag_zero (lam : Fin d → ℝ → ℝ) (a : ℝ → 𝕄) (n : ℕ) (p : Fin d) :
    linAmp lam a (n + 1) 0 p p = 0 := by
  simp [linAmp_succ, ampNext, ampOff]

end RoundedClocksExt
