/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersLinearRec
public import RoundedClocksExt.AllOrdersLinearConverse

/-!
# Target G1: the exact freedom in the linear identity (simple spectrum)

linear-identity.tex, `prop:freedom`. Let `Ψ` be corrections that agree with the canonical ones `Φ = PhiOn univ H`
below order `m` and satisfy the coefficient identities of orders `m` and `m + 1` everywhere. With a `C¹` unitary
eigenframe `H(s) = U(s) diag(λ(s)) U(s)⋆` and `sin((λ_p − λ_q)/2) ≠ 0` for `p ≠ q`, the first difference is

  `Ψ_m(s) − Φ_m(s) = Σ_p c_p P_p(s)`,  `P_p(s) = U(s) e_p e_p⋆ U(s)⋆`,

with constants `c_p` independent of `s` (`linCoef_freedom`). The order-`m` identity forces the difference into the
commutant of `H(s)` (diagonal in the frame); the order-`(m+1)` identity kills `tr(P_p Δ')`, and `tr(P_p′ Δ) = 0`
because `Δ` commutes with the idempotent `P_p`, so `tr(P_p Δ)` is constant.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Corrector

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- A matrix commuting with `diag(λ)`, `λ` injective, is diagonal. -/
theorem eq_diagonal_of_commute_diagonal {D : 𝕄} {lam : Fin d → ℝ} (hlam : ∀ p q, p ≠ q → lam p ≠ lam q)
    (hc : diagonal (fun i ↦ (lam i : ℂ)) * D = D * diagonal (fun i ↦ (lam i : ℂ))) :
    D = diagonal (fun p ↦ D p p) := by
  ext p q
  by_cases hpq : p = q
  · subst hpq; simp
  · rw [diagonal_apply_ne _ hpq]
    have h := congrFun (congrFun hc p) q
    simp only [diagonal_mul, mul_diagonal] at h
    have hne : ((lam p : ℂ) - (lam q : ℂ)) ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast hlam p q hpq
    have : D p q * ((lam p : ℂ) - (lam q : ℂ)) = 0 := by rw [mul_sub]; rw [mul_comm] at h; rw [h]; ring
    exact (mul_eq_zero.1 this).resolve_right hne

/-- **The freedom in the linear identity (simple spectrum).** Under non-aliasing, with a `C¹` unitary eigenframe
`H(s) = U(s) diag(λ(s)) U(s)⋆` and `sin((λ_p(s) − λ_q(s))/2) ≠ 0` for `p ≠ q`: if `Ψ` agrees with the canonical
corrections below order `m`, satisfies the identities of orders `m` and `m + 1` at every `s`, and `Ψ_m` is
differentiable, then `Ψ_m − Φ_m = U diag(c) U⋆ = Σ_p c_p P_p` with a constant vector `c`. -/
theorem linCoef_freedom [NeZero d] {H : ℝ → 𝕄} (hH : ContDiff ℝ ∞ H) (hherm : ∀ s, (H s).IsHermitian)
    (hunit : ∀ s, IsUnit (cellAvgL (H s))) {U : ℝ → 𝕄} {lam : ℝ → Fin d → ℝ} (hUc : ContDiff ℝ 1 U)
    (hUU : ∀ s, star (U s) * U s = 1) (hUU' : ∀ s, U s * star (U s) = 1)
    (hHU : ∀ s, H s = U s * diagonal (fun i ↦ (lam s i : ℂ)) * star (U s))
    (hsin : ∀ s p q, p ≠ q → Real.sin ((lam s p - lam s q) / 2) ≠ 0)
    {Ψ : ℕ → ℝ → 𝕄} {m : ℕ} (hm : 1 ≤ m) (hlow : ∀ l, 1 ≤ l → l < m → Ψ l = PhiOn univ H l)
    (hdΨ : Differentiable ℝ (Ψ m)) (hΨm : ∀ s, LinCoef H Ψ m s) (hΨm1 : ∀ s, LinCoef H Ψ (m + 1) s) :
    ∃ c : Fin d → ℂ, ∀ s, Ψ m s - PhiOn univ H m s = U s * diagonal c * star (U s) := by
  have hΦs : ContDiff ℝ ∞ (PhiOn univ H m) :=
    contDiffOn_univ.1 (contDiffOn_PhiOn_of_isUnit uniqueDiffOn_univ H (fun s _ ↦ hunit s) hH.contDiffOn m)
  have hdΦ : Differentiable ℝ (PhiOn univ H m) := hΦs.differentiable (by simp)
  set Δ : ℝ → 𝕄 := fun r ↦ Ψ m r - PhiOn univ H m r with hΔdef
  have hdΔ : Differentiable ℝ Δ := hdΨ.sub hdΦ
  have hPc : ∀ p, ContDiff ℝ 1 (frameProj U p) := by
    intro p
    have hs : ContDiff ℝ 1 (fun s ↦ star (U s)) :=
      ((starL' ℝ : 𝕄 ≃L[ℝ] 𝕄) : 𝕄 →L[ℝ] 𝕄).contDiff.comp hUc
    exact (hUc.mul contDiff_const).mul hs
  have hdP : ∀ p, Differentiable ℝ (frameProj U p) := fun p ↦ (hPc p).differentiable one_ne_zero
  -- `Δ(s)` is diagonal in the frame
  have hdiag : ∀ s, Δ s = U s * diagonal (fun p ↦ (star (U s) * Δ s * U s) p p) * star (U s) := by
    intro s
    have hc := linCoef_diff_commute hH hherm hunit hm hlow s (hΨm s)
    have hlam : ∀ p q, p ≠ q → lam s p ≠ lam s q := by
      intro p q hpq h
      exact hsin s p q hpq (by rw [h, sub_self, zero_div, Real.sin_zero])
    have hΛ : star (U s) * H s * U s = diagonal (fun i ↦ (lam s i : ℂ)) := by
      rw [hHU s]
      simp only [← Matrix.mul_assoc, hUU s, Matrix.one_mul]
      rw [Matrix.mul_assoc, hUU s, Matrix.mul_one]
    have hcD : diagonal (fun i ↦ (lam s i : ℂ)) * (star (U s) * Δ s * U s)
        = (star (U s) * Δ s * U s) * diagonal (fun i ↦ (lam s i : ℂ)) := by
      rw [← hΛ]
      calc star (U s) * H s * U s * (star (U s) * Δ s * U s)
          = star (U s) * (H s * (U s * star (U s)) * Δ s) * U s := by simp only [Matrix.mul_assoc]
        _ = star (U s) * (Δ s * (U s * star (U s)) * H s) * U s := by
            rw [hUU' s, Matrix.mul_one, Matrix.mul_one]; exact congrArg (fun X ↦ star (U s) * X * U s) hc
        _ = star (U s) * Δ s * U s * (star (U s) * H s * U s) := by simp only [Matrix.mul_assoc]
    have hD := eq_diagonal_of_commute_diagonal hlam hcD
    calc Δ s = U s * (star (U s) * Δ s * U s) * star (U s) := by
          simp only [← Matrix.mul_assoc, hUU' s, Matrix.one_mul]
          rw [Matrix.mul_assoc, hUU' s, Matrix.mul_one]
      _ = _ := by rw [← hD]
  -- `tr(P_p Δ)` is constant
  have hconst : ∀ p, ∀ s, trace (frameProj U p s * Δ s) = trace (frameProj U p 0 * Δ 0) := by
    intro p
    have hN : ∀ s, HasDerivAt (fun r ↦ trace (frameProj U p r * Δ r)) 0 s := by
      intro s
      have h1 := ((hdP p s).hasDerivAt).mul (hdΔ s).hasDerivAt
      have h2 := (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin d) ℝ ℂ)).hasFDerivAt.comp_hasDerivAt s h1
      refine h2.congr_deriv ?_
      simp only [LinearMap.coe_toContinuousLinearMap', Matrix.traceLinearMap_apply, Matrix.trace_add]
      have hcomm : frameProj U p s * Δ s = Δ s * frameProj U p s := by
        rw [hdiag s]; exact frameProj_commute hUU p s _
      have hX : frameProj U p s * H s = H s * frameProj U p s := by
        rw [hHU s]; exact frameProj_commute hUU p s _
      rw [trace_deriv_idem_mul (hdP p) (frameProj_idem hUU p) s hcomm,
        linCoef_diff_deriv_trace hH hherm hunit hm hlow s (hdΨ s) (hdΦ s) (hΨm1 s) hX, add_zero]
    intro s
    exact is_const_of_deriv_eq_zero (fun r ↦ (hN r).differentiableAt) (fun r ↦ (hN r).deriv) s 0
  refine ⟨fun p ↦ trace (frameProj U p 0 * Δ 0), fun s ↦ ?_⟩
  show Δ s = _
  rw [hdiag s]
  congr 3
  funext p
  rw [← hconst p s, trace_frameProj_mul]

end RoundedClocksExt
