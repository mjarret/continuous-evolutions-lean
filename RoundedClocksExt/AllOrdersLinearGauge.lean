/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersLinearExist

/-!
# Targets G1/G2: the explicit recursion from an arbitrary point, and Hermitian freedom

linear-identity.tex, `cor:explicitrec` and `prop:formal`.

* `genPhi_eq_PhiOn`: with a smooth unitary eigenframe, smooth eigenvalues and `sin((λ_p − λ_q)/2) ≠ 0` for
  `p ≠ q`, the explicit linear recursion (transition entries of the right side divided by `2i sin((λ_p − λ_q)/2)`,
  diagonal entries integrated from an arbitrary point `s₀`) started at the diagonal values of the canonical
  corrections at `s₀` reproduces the canonical corrections at every order and every `s`. No flat point is needed:
  the only non-recursive input is `d` numbers per order, the diagonal of `Φ_m(s₀)` in the eigenframe.
* `linCoef_exists_hermitian`: a real vector `c` of the freedom gives a Hermitian correction at order `m`.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff ComplexOrder
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Corrector

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **The explicit linear recursion from any point (no flat point).** Started at the eigenframe diagonal of the
canonical corrections at `s₀`, the explicit recursion `genPhi` equals the canonical corrections at every order. -/
theorem genPhi_eq_PhiOn [NeZero d] {H : ℝ → 𝕄} (hH : ContDiff ℝ ∞ H) (hherm : ∀ s, (H s).IsHermitian)
    (hunit : ∀ s, IsUnit (cellAvgL (H s))) {U : ℝ → 𝕄} {lam : ℝ → Fin d → ℝ} (hU : ContDiff ℝ ∞ U)
    (hlam : ∀ p, ContDiff ℝ ∞ (fun s ↦ lam s p))
    (hUU : ∀ s, star (U s) * U s = 1) (hUU' : ∀ s, U s * star (U s) = 1)
    (hHU : ∀ s, H s = U s * diagonal (fun i ↦ (lam s i : ℂ)) * star (U s))
    (hsin : ∀ s p q, p ≠ q → Real.sin ((lam s p - lam s q) / 2) ≠ 0) (s₀ : ℝ) :
    ∀ n, 1 ≤ n → genPhi U lam H s₀ (fun l p ↦ trace (frameProj U p s₀ * PhiOn univ H l s₀)) n
      = PhiOn univ H n := by
  have hU1 : ContDiff ℝ 1 U := hU.of_le (by exact_mod_cast le_top)
  set a₀ : ℕ → Fin d → ℂ := fun l p ↦ trace (frameProj U p s₀ * PhiOn univ H l s₀) with ha₀
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  have hlow : ∀ l, 1 ≤ l → l < n → genPhi U lam H s₀ a₀ l = PhiOn univ H l := fun l hl hln ↦ ih l hln hl
  obtain ⟨c', hc'⟩ := linCoef_freedom hH hherm hunit hU1 hUU hUU' hHU hsin hn hlow
    ((contDiff_genPhi hU hlam hsin hH n).differentiable (by simp))
    (fun s ↦ genPhi_linCoef hH hherm hunit hU hlam hUU hUU' hHU hsin s₀ a₀ hn s)
    (fun s ↦ genPhi_linCoef hH hherm hunit hU hlam hUU hUU' hHU hsin s₀ a₀ (by omega) s)
  have hv : c' = 0 := by
    funext p
    have h := congrArg (fun X ↦ trace (frameProj U p s₀ * X)) (hc' s₀)
    simp only [Matrix.mul_sub, Matrix.trace_sub, trace_frameProj_frame_diag hUU] at h
    rw [← h, trace_frameProj_genPhi U lam H s₀ a₀ hUU, explicitDiag_eq_integral, intervalIntegral.integral_same,
      add_zero, ha₀, sub_self, Pi.zero_apply]
  funext s
  have h := hc' s
  rw [hv] at h
  simpa [sub_eq_zero] using h

/-- **Hermitian freedom.** A real vector `c` of the freedom at order `m` gives a Hermitian correction there. -/
theorem linCoef_exists_hermitian [NeZero d] {H : ℝ → 𝕄} (hH : ContDiff ℝ ∞ H) (hherm : ∀ s, (H s).IsHermitian)
    (hunit : ∀ s, IsUnit (cellAvgL (H s))) {U : ℝ → 𝕄} {lam : ℝ → Fin d → ℝ} (hU : ContDiff ℝ ∞ U)
    (hlam : ∀ p, ContDiff ℝ ∞ (fun s ↦ lam s p))
    (hUU : ∀ s, star (U s) * U s = 1) (hUU' : ∀ s, U s * star (U s) = 1)
    (hHU : ∀ s, H s = U s * diagonal (fun i ↦ (lam s i : ℂ)) * star (U s))
    (hsin : ∀ s p q, p ≠ q → Real.sin ((lam s p - lam s q) / 2) ≠ 0) {m : ℕ} (hm : 1 ≤ m) (c : Fin d → ℝ) :
    ∃ Ψ : ℕ → ℝ → 𝕄, (∀ l, ContDiff ℝ ∞ (Ψ l)) ∧ (∀ l, 1 ≤ l → ∀ s, LinCoef H Ψ l s) ∧
      (∀ l, 1 ≤ l → l < m → Ψ l = PhiOn univ H l) ∧
      (∀ s, Ψ m s - PhiOn univ H m s = U s * diagonal (fun p ↦ (c p : ℂ)) * star (U s)) ∧
      ∀ s, (Ψ m s).IsHermitian := by
  obtain ⟨Ψ, h1, h2, h3, h4⟩ :=
    linCoef_exists hH hherm hunit hU hlam hUU hUU' hHU hsin hm (fun p ↦ (c p : ℂ))
  refine ⟨Ψ, h1, h2, h3, h4, fun s ↦ ?_⟩
  have hΦ := PhiOn_isHermitian_of_isUnit (D := univ) H (fun s _ ↦ hherm s) (fun s _ ↦ hunit s) m s (mem_univ s)
  have hD : (diagonal (fun p ↦ (c p : ℂ))).IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Complex.conj_ofReal]
    · simp [diagonal_apply_ne _ hij, diagonal_apply_ne _ (Ne.symm hij)]
  have hE : U s * diagonal (fun p ↦ (c p : ℂ)) * star (U s) = Ψ m s - PhiOn univ H m s := (h4 s).symm
  have hcj : (U s * diagonal (fun p ↦ (c p : ℂ)) * star (U s)).IsHermitian := by
    have := isHermitian_mul_mul_conjTranspose (U s) hD
    simpa [Matrix.star_eq_conjTranspose] using this
  rw [hE] at hcj
  have := hcj.add hΦ
  simpa using this

end RoundedClocksExt
