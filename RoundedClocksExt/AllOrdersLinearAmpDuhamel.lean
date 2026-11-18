/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersLinearAmp
public import RoundedClocksExt.AllOrdersNormalFormDuhamel

/-!
# Target G3: the truncated linear amplitudes track the evolution (normalform.tex sec:linamp)

With `Ŵ_K(ε, s) = Σ_{n ≤ K} ε^n W_n(s)` (`ampSum`, the coefficients `W_n = linAmp`), the identity of every order
telescopes to an *exact* remainder:

  `Λ Ŵ_K − Ŵ_K Λ − i ε (Ŵ_K' + a Ŵ_K) = −i ε^{K+1} (W_K' + a W_K)`   (`linAmp_remainder`).

In a frame `A` with `A' = A a` and `H A = A Λ`, Duhamel through the (non-unitary) gauge `A Ŵ_K` then gives
`‖A(1) Ŵ_K(1) Ψ(1) − U(1) A(0) Ŵ_K(0)‖ ≤ C T^{-K}` for the evolution `U` of `T·H` and any `Ψ` solving the diagonal
equation `iΨ' = TΛΨ`, `Ψ(0) = 1`, `‖Ψ‖ ≤ 1` (`linAmp_duhamel`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The truncated amplitude `Ŵ_K(ε, s) = Σ_{n ≤ K} ε^n W_n(s)`. -/
def ampSum (lam : Fin d → ℝ → ℝ) (a : ℝ → 𝕄) (K : ℕ) (ε : ℂ) (s : ℝ) : 𝕄 :=
  ∑ n ∈ Finset.range (K + 1), ε ^ n • linAmp lam a n s

/-- Its derivative in `s`, termwise. -/
def ampSumDeriv (lam : Fin d → ℝ → ℝ) (a : ℝ → 𝕄) (K : ℕ) (ε : ℂ) (s : ℝ) : 𝕄 :=
  ∑ n ∈ Finset.range (K + 1), ε ^ n • deriv (linAmp lam a n) s

theorem hasDerivAt_ampSum {lam : Fin d → ℝ → ℝ} {a : ℝ → 𝕄} (hlam : ∀ p, ContDiff ℝ ∞ (lam p))
    (hsep : ∀ s p q, p ≠ q → lam p s ≠ lam q s) (ha : ContDiff ℝ ∞ a) (K : ℕ) (ε : ℂ) (s : ℝ) :
    HasDerivAt (ampSum lam a K ε) (ampSumDeriv lam a K ε s) s := by
  have : ampSum lam a K ε = fun s ↦ ∑ n ∈ Finset.range (K + 1), ε ^ n • linAmp lam a n s := rfl
  rw [this, ampSumDeriv]
  have h := HasDerivAt.sum (u := Finset.range (K + 1)) (A := fun n r ↦ ε ^ n • linAmp lam a n r)
    (A' := fun n ↦ ε ^ n • deriv (linAmp lam a n) s) (x := s) fun n _ ↦
      (((contDiff_linAmp hlam hsep ha n).differentiable (by simp) s).hasDerivAt).const_smul (ε ^ n)
  convert h using 1
  funext r; simp [Finset.sum_apply]

/-- **Exact remainder of the truncated amplitudes**:
`Λ Ŵ_K − Ŵ_K Λ − i ε (Ŵ_K' + a Ŵ_K) = −i ε^{K+1} (W_K' + a W_K)`. -/
theorem linAmp_remainder {lam : Fin d → ℝ → ℝ} {a : ℝ → 𝕄} (hlam : ∀ p, ContDiff ℝ ∞ (lam p))
    (hsep : ∀ s p q, p ≠ q → lam p s ≠ lam q s) (ha : ContDiff ℝ ∞ a) (hdiag : ∀ s p, a s p p = 0)
    (K : ℕ) (ε : ℂ) (s : ℝ) :
    diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) * ampSum lam a K ε s -
        ampSum lam a K ε s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) -
        I • (ε • (ampSumDeriv lam a K ε s + a s * ampSum lam a K ε s)) =
      -(I • (ε ^ (K + 1) • (deriv (linAmp lam a K) s + a s * linAmp lam a K s))) := by
  induction K with
  | zero =>
    have h1 : linAmp lam a 0 = fun _ ↦ (1 : 𝕄) := rfl
    simp [ampSum, ampSumDeriv, h1]
  | succ K ih =>
    have hid := linAmp_identity hlam hsep ha hdiag K s
    have hS : ampSum lam a (K + 1) ε s = ampSum lam a K ε s + ε ^ (K + 1) • linAmp lam a (K + 1) s :=
      Finset.sum_range_succ _ _
    have hD : ampSumDeriv lam a (K + 1) ε s =
        ampSumDeriv lam a K ε s + ε ^ (K + 1) • deriv (linAmp lam a (K + 1)) s :=
      Finset.sum_range_succ _ _
    rw [hS, hD]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul] at ih hid ⊢
    linear_combination (norm := module) ih + ε ^ (K + 1) • hid

/-- **Duhamel for the linear amplitudes.** In a frame `A` with `A' = A a` on `[0,1]`, `‖A‖ ≤ 1` and `H A = A Λ`,
the evolution `Z` of `T·H` satisfies `‖A(1) Ŵ_K(1) Ψ(1) − Z(1) A(0) Ŵ_K(0)‖ ≤ C T^{-K}` (`ε = 1/T`) for every
`Ψ` solving `iΨ' = TΛΨ`, `Ψ(0) = 1`, `‖Ψ‖ ≤ 1` (e.g. `Ψ = diag(e^{−iT∫λ_p})`). -/
theorem linAmp_duhamel {lam : Fin d → ℝ → ℝ} {a : ℝ → 𝕄} (hlam : ∀ p, ContDiff ℝ ∞ (lam p))
    (hsep : ∀ s p q, p ≠ q → lam p s ≠ lam q s) (ha : ContDiff ℝ ∞ a) (hdiag : ∀ s p, a s p p = 0)
    {H A : ℝ → 𝕄} (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt A (A s * a s) (Icc 0 1) s)
    (hAn : ∀ s ∈ Icc (0 : ℝ) 1, ‖A s‖ ≤ 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ))) (K : ℕ) :
    ∃ C : ℝ, ∀ T : ℝ, 0 < T → ∀ Z Ψ : ℝ → 𝕄,
      IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • H s) Z 0 1 →
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Ψ
        (-I • (((T : ℝ) : ℂ) • (diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) * Ψ s))) (Icc 0 1) s) →
      Ψ 0 = 1 → (∀ s ∈ Icc (0 : ℝ) 1, ‖Ψ s‖ ≤ 1) →
      ‖A 1 * ampSum lam a K ((1 / T : ℝ) : ℂ) 1 * Ψ 1 -
          Z 1 * (A 0 * ampSum lam a K ((1 / T : ℝ) : ℂ) 0)‖ ≤ C / T ^ K := by
  set R : ℝ → 𝕄 := fun s ↦ deriv (linAmp lam a K) s + a s * linAmp lam a K s with hR
  have hRc : Continuous R := by
    have hW := contDiff_linAmp hlam hsep ha K
    exact ((contDiff_infty_iff_deriv.1 hW).2.continuous).add (ha.continuous.mul hW.continuous)
  obtain ⟨c, hc⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hRc.continuousOn
  refine ⟨c, fun T hT Z Ψ hZ hΨ hΨ0 hΨn ↦ ?_⟩
  set ε : ℂ := ((1 / T : ℝ) : ℂ) with hε
  set G : ℝ → 𝕄 := fun s ↦ A s * ampSum lam a K ε s with hG
  set G' : ℝ → 𝕄 := fun s ↦ A s * a s * ampSum lam a K ε s + A s * ampSumDeriv lam a K ε s with hG'
  have hGd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt G (G' s) (Icc 0 1) s := fun s hs ↦
    (hA s hs).mul (hasDerivAt_ampSum hlam hsep ha K ε s).hasDerivWithinAt
  have hE : ∀ s ∈ Icc (0 : ℝ) 1,
      H s * G s - ((1 / T : ℝ) : ℂ) • (I • G' s) - G s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) =
        A s * -(I • (ε ^ (K + 1) • R s)) := by
    intro s hs
    rw [hR, ← linAmp_remainder hlam hsep ha hdiag K ε s, hG, hG', ← hε, ← Matrix.mul_assoc, hHA s hs]
    simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc]
    module
  have hAc : ContinuousOn A (Icc 0 1) := fun s hs ↦ (hA s hs).continuousWithinAt
  have hεn : ‖ε‖ = 1 / T := by
    rw [hε, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have key := nonunitary_duhamel (L := H) (N := fun s ↦ diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    (G := G) (G' := G') (Ψ := Ψ) (Z := Z) (c := c) (B := 1) (K := K) hT hH hZ hGd hΨ hΨ0 hΨn
    ((hAc.mul (((hRc.continuousOn.const_smul (ε ^ (K + 1))).const_smul I).neg)).congr
      fun s hs ↦ hE s hs) ?_
  · simpa [hG, Matrix.mul_assoc] using key
  · intro s hs
    rw [hE s hs]
    calc ‖A s * -(I • (ε ^ (K + 1) • R s))‖ ≤ ‖A s‖ * ‖-(I • (ε ^ (K + 1) • R s))‖ := norm_mul_le _ _
      _ ≤ 1 * ((1 / T) ^ (K + 1) * c) := by
          refine mul_le_mul (hAn s hs) ?_ (norm_nonneg _) zero_le_one
          rw [norm_neg, norm_smul, Complex.norm_I, one_mul, norm_smul, norm_pow, hεn]
          exact mul_le_mul_of_nonneg_left (hc s hs) (by positivity)
      _ = c / T ^ (K + 1) := by rw [one_mul, _root_.one_div_pow]; ring

end RoundedClocksExt
