/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDriftTwoFrame

/-!
# Driver 8, (F4): the adjoint form of `ω^{(2)}`

normalform.tex, Section "Drift numbers at every order: explicit form", Proposition `prop:adjtwo`.

* `adjFun f H X`: `f(\adj{H}) X` for Hermitian `H` (the Killing calculus `fAd` of the eigen-resolution; `0` otherwise).
* `driftKernelG x = 𝒩(x)/x` for `x ≠ 0`, `0` at `x = 0` (odd, smooth off `2πℤ`).
* `adjFun_eq_frame`: in any unitary eigenframe of `H`, `(A⋆ f(\adj{H})(X) A)_pq = f(λ_p − λ_q)(A⋆XA)_pq`.
* `driftKernelG_entry`: `(A⋆ g(\adj{H})(X) X A)_pp = Σ_{q≠p} (A⋆XA)_pq (A⋆XA)_qp 𝒩(x_pq)/x_pq`.
* `nfDrift_two_eq_adjoint`: under the hypotheses of `nfDrift_two_eq`,
  `ω_p^{(2)} = −∫₀¹ ⟨ψ_p, g(\adj{H})(H') H' ψ_p⟩ ds = ∫₀¹ ⟨ψ_p, H' g(\adj{H})(H') ψ_p⟩ ds`, `ψ_p = A e_p`.

Sign: since `g` is odd, `⟨ψ_p, H' g(\adj{H})(H') ψ_p⟩ = −⟨ψ_p, g(\adj{H})(H') H' ψ_p⟩`; the form
`−∫⟨ψ_p, H' g(\adj{H})(H')ψ_p⟩` of the driver-8 brief has the opposite sign (recorded in FORKS.md).
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `f(\adj{H}) X` for Hermitian `H` (Killing calculus of the eigen-resolution), `0` for non-Hermitian `H`. -/
def adjFun (f : ℝ → ℂ) (H X : 𝕄) : 𝕄 :=
  if h : H.IsHermitian then (Killing.Resolution.ofHermitian h).fAd f X else 0

/-- The kernel `g(x) = 𝒩(x)/x` (`g(0) = 0`). -/
def driftKernelG (x : ℝ) : ℂ := if x = 0 then 0 else ((driftKernelN x / x : ℝ) : ℂ)

theorem driftKernelN_neg (x : ℝ) : driftKernelN (-x) = driftKernelN x := by
  simp only [driftKernelN, neg_div, Real.cos_neg, Real.sin_neg, div_neg, neg_sq]
  ring_nf

theorem driftKernelG_neg (x : ℝ) : driftKernelG (-x) = -driftKernelG x := by
  by_cases hx : x = 0
  · simp [driftKernelG, hx]
  · simp only [driftKernelG, neg_eq_zero, hx, if_false, driftKernelN_neg, div_neg, ofReal_neg]

theorem isHermitian_of_frame {U H : 𝕄} {e : Fin d → ℝ} (hH : H = U * diagonal (fun i ↦ ((e i : ℝ) : ℂ)) * star U) :
    H.IsHermitian := by
  rw [hH, IsHermitian, conjTranspose_mul, conjTranspose_mul, Matrix.mul_assoc]
  simp only [star_eq_conjTranspose, conjTranspose_conjTranspose, diagonal_conjTranspose]
  congr 2
  ext i j
  simp [diagonal_apply]

/-- **`f(\adj{H})` in an eigenframe.** -/
theorem adjFun_eq_frame {U H : 𝕄} (hUU : star U * U = 1) (hUU' : U * star U = 1) {e : Fin d → ℝ}
    (hH : H = U * diagonal (fun i ↦ ((e i : ℝ) : ℂ)) * star U) (f : ℝ → ℂ) (X : 𝕄) (p q : Fin d) :
    (star U * adjFun f H X * U) p q = f (e p - e q) * (star U * X * U) p q := by
  have hh := isHermitian_of_frame hH
  have hR := Killing.Resolution.ofUnitary_H hUU hUU' e hH
  rw [adjFun, dif_pos hh, Killing.Resolution.fAd_eq _ (Killing.Resolution.ofUnitary hUU hUU' e)
    (by rw [Killing.Resolution.ofHermitian_H, hR]), Killing.Resolution.ofUnitary_fAd_entry]

/-- **The diagonal of `g(\adj{H})(X) X` in an eigenframe.** -/
theorem driftKernelG_entry {U H : 𝕄} (hUU : star U * U = 1) (hUU' : U * star U = 1) {e : Fin d → ℝ}
    (hH : H = U * diagonal (fun i ↦ ((e i : ℝ) : ℂ)) * star U) (X : 𝕄) (p : Fin d) :
    (star U * (adjFun driftKernelG H X * X) * U) p p = ∑ q, (if q = p then 0 else
      (star U * X * U) p q * (star U * X * U) q p * ((driftKernelN (e p - e q) / (e p - e q) : ℝ) : ℂ)) := by
  have hsplit : star U * (adjFun driftKernelG H X * X) * U =
      (star U * adjFun driftKernelG H X * U) * (star U * X * U) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U (star U), hUU', Matrix.one_mul]
  rw [hsplit, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [adjFun_eq_frame hUU hUU' hH]
  by_cases hq : q = p
  · subst hq; simp [driftKernelG]
  · rw [if_neg hq, driftKernelG]
    by_cases hx : e p - e q = 0
    · simp [hx]
    · rw [if_neg hx]; ring

/-- The other order: `(A⋆ X g(\adj{H})(X) A)_pp = −(A⋆ g(\adj{H})(X) X A)_pp`. -/
theorem driftKernelG_entry_swap {U H : 𝕄} (hUU : star U * U = 1) (hUU' : U * star U = 1) {e : Fin d → ℝ}
    (hH : H = U * diagonal (fun i ↦ ((e i : ℝ) : ℂ)) * star U) (X : 𝕄) (p : Fin d) :
    (star U * (X * adjFun driftKernelG H X) * U) p p = -(star U * (adjFun driftKernelG H X * X) * U) p p := by
  have hsplit : ∀ Y Z : 𝕄, star U * (Y * Z) * U = (star U * Y * U) * (star U * Z * U) := fun Y Z ↦ by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U (star U), hUU', Matrix.one_mul]
  rw [hsplit, hsplit, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [adjFun_eq_frame hUU hUU' hH, adjFun_eq_frame hUU hUU' hH,
    show e q - e p = -(e p - e q) by ring, driftKernelG_neg]
  ring

/-- **(F4) `ω^{(2)}` in adjoint form.** Under the hypotheses of `nfDrift_two_eq`, with `ψ_p = A e_p`:
`ω_p^{(2)} = −∫₀¹ ⟨ψ_p, g(\adj{H})(H') H' ψ_p⟩ ds`, `g(x) = 𝒩(x)/x`. -/
theorem nfDrift_two_eq_adjoint {H A : ℝ → 𝕄} {lam : Fin d → ℝ → ℝ}
    (hHs : ContDiffOn ℝ ∞ H (Icc 0 1)) (hAs : ContDiffOn ℝ ∞ A (Icc 0 1))
    (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s)))
    (hflat0 : derivWithin H (Icc 0 1) 0 = 0) (hflat1 : derivWithin H (Icc 0 1) 1 = 0) (p : Fin d) :
    nfDrift lam A (PhiOn (Icc 0 1) H) p 2 = -∫ s in (0 : ℝ)..1,
      (star (A s) * (adjFun driftKernelG (H s) (derivWithin H (Icc 0 1) s) * derivWithin H (Icc 0 1) s) * A s) p p := by
  rw [nfDrift_two_eq hHs hAs hlam hsep hAu hAu' hHA hunit hflat0 hflat1 p]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le zero_le_one] at hs
  have hHU : H s = A s * diagonal (fun i ↦ ((lam i s : ℝ) : ℂ)) * star (A s) := by
    rw [← hHA s hs, Matrix.mul_assoc, hAu' s hs, Matrix.mul_one]
  exact (driftKernelG_entry (hAu s hs) (hAu' s hs) hHU _ p).symm

/-- **(F4), the other order.** `ω_p^{(2)} = ∫₀¹ ⟨ψ_p, H' g(\adj{H})(H') ψ_p⟩ ds`. -/
theorem nfDrift_two_eq_adjoint' {H A : ℝ → 𝕄} {lam : Fin d → ℝ → ℝ}
    (hHs : ContDiffOn ℝ ∞ H (Icc 0 1)) (hAs : ContDiffOn ℝ ∞ A (Icc 0 1))
    (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s)))
    (hflat0 : derivWithin H (Icc 0 1) 0 = 0) (hflat1 : derivWithin H (Icc 0 1) 1 = 0) (p : Fin d) :
    nfDrift lam A (PhiOn (Icc 0 1) H) p 2 = ∫ s in (0 : ℝ)..1,
      (star (A s) * (derivWithin H (Icc 0 1) s * adjFun driftKernelG (H s) (derivWithin H (Icc 0 1) s)) * A s) p p := by
  rw [nfDrift_two_eq_adjoint hHs hAs hlam hsep hAu hAu' hHA hunit hflat0 hflat1 p, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le zero_le_one] at hs
  have hHU : H s = A s * diagonal (fun i ↦ ((lam i s : ℝ) : ℂ)) * star (A s) := by
    rw [← hHA s hs, Matrix.mul_assoc, hAu' s hs, Matrix.mul_one]
  simp only [driftKernelG_entry_swap (hAu s hs) (hAu' s hs) hHU]

end RoundedClocksExt
