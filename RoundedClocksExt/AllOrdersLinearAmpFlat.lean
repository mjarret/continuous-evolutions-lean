/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersLinearAmpDuhamel
public import RoundedClocksExt.AllOrdersNormalFormFlat
public import RoundedClocksExt.AllOrdersResFrame

/-!
# Target G3: the linear amplitudes at a point where the frame is flat (normalform.tex sec:linamp)

If the connection `a` is flat at `s₀` (all derivatives vanish there), then for every `n` the remainder
`W_n' + a W_n` is flat at `s₀` (`linAmp_rem_flat`). Hence the off-diagonal entries of every correction
`W_{n+1}` vanish at `s₀` (`linAmp_offDiag_eq_zero_of_flat`); at `s₀ = 0`, where the diagonal also starts at `0`,
every correction vanishes and the truncated amplitude is `1` (`ampSum_zero_of_flat`).
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem linAmp_zero_apply (lam : Fin d → ℝ → ℝ) (a : ℝ → 𝕄) (s : ℝ) : linAmp lam a 0 s = 1 := rfl

/-- The off-diagonal step is the homological solution, times `−i`. -/
theorem ampOff_eq_homSolve (lam : Fin d → ℝ → ℝ) (a W : ℝ → 𝕄) (s : ℝ) :
    ampOff lam a W s = (-I) • homSolve (fun p ↦ lam p s) (deriv W s + a s * W s) := by
  ext p q
  by_cases hpq : p = q
  · subst hpq; simp [ampOff, homSolve]
  · simp only [ampOff, homSolve, Matrix.of_apply, if_neg hpq, Matrix.smul_apply, smul_eq_mul]
    ring

theorem diagonal_diag_eq_sum (X : 𝕄) :
    diagonal (fun p ↦ X p p) = ∑ p, single p p (1 : ℂ) * X * single p p (1 : ℂ) := by
  rw [← sum_single_eq_diagonal]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [single_mul_mul_single]
  simp

/-- The diagonal part of a flat function is flat. -/
theorem flatAt_diagPart {X : ℝ → 𝕄} {s₀ : ℝ} (hX : ContDiff ℝ ∞ X) (h : FlatAt univ X s₀) :
    FlatAt univ (fun s ↦ diagonal (fun p ↦ X s p p)) s₀ := by
  have e : (fun s ↦ diagonal (fun p ↦ X s p p)) =
      fun s ↦ ∑ p, single p p (1 : ℂ) * X s * single p p (1 : ℂ) :=
    funext fun s ↦ diagonal_diag_eq_sum (X s)
  rw [e]
  have hD : UniqueDiffOn ℝ (univ : Set ℝ) := uniqueDiffOn_univ
  refine flatAt_sum hD (mem_univ _) _
    (fun p _ ↦ (contDiffOn_const.mul hX.contDiffOn).mul contDiffOn_const) fun p _ ↦ ?_
  exact flatAt_mul_right hD (mem_univ _) (contDiffOn_const.mul hX.contDiffOn) contDiffOn_const
    (flatAt_mul_left hD (mem_univ _) contDiffOn_const hX.contDiffOn h)

/-- **The remainder of every order is flat where the connection is flat.** -/
theorem linAmp_rem_flat {lam : Fin d → ℝ → ℝ} {a : ℝ → 𝕄} (hlam : ∀ p, ContDiff ℝ ∞ (lam p))
    (hsep : ∀ s p q, p ≠ q → lam p s ≠ lam q s) (ha : ContDiff ℝ ∞ a) {s₀ : ℝ} (haf : FlatAt univ a s₀)
    (n : ℕ) : FlatAt univ (fun s ↦ deriv (linAmp lam a n) s + a s * linAmp lam a n s) s₀ := by
  have hD : UniqueDiffOn ℝ (univ : Set ℝ) := uniqueDiffOn_univ
  have hs : s₀ ∈ (univ : Set ℝ) := mem_univ _
  induction n with
  | zero =>
    have e : (fun s ↦ deriv (linAmp lam a 0) s + a s * linAmp lam a 0 s) = a := by
      funext s; simp [linAmp]
    rw [e]; exact haf
  | succ n ih =>
    have hW : ContDiff ℝ ∞ (linAmp lam a n) := contDiff_linAmp hlam hsep ha n
    set F : ℝ → 𝕄 := ampOff lam a (linAmp lam a n) with hF
    have hFc : ContDiff ℝ ∞ F := contDiff_ampOff hlam hsep ha hW
    have hR : ContDiff ℝ ∞ (fun s ↦ deriv (linAmp lam a n) s + a s * linAmp lam a n s) :=
      (contDiff_infty_iff_deriv.1 hW).2.add (dnf_contDiff_mul ha hW)
    have hFf : FlatAt univ F s₀ := by
      have e : F = fun s ↦ (-I) • homSolve (fun p ↦ lam p s)
          (deriv (linAmp lam a n) s + a s * linAmp lam a n s) :=
        funext fun s ↦ ampOff_eq_homSolve lam a _ s
      rw [e]
      exact flatAt_const_smul _ (flatAt_homSolve hD hs (fun p ↦ (hlam p).contDiffOn) hR.contDiffOn
        (fun s _ p q h ↦ hsep s p q h) ih)
    set G : ℝ → 𝕄 := fun s ↦ diagonal fun p ↦ -∫ t in (0 : ℝ)..s, (a t * F t) p p with hG
    have hm : ContDiff ℝ ∞ (fun s ↦ a s * F s) := dnf_contDiff_mul ha hFc
    have hm' := hm
    rw [dnf_contDiff_iff_entry] at hm'
    have hGc : ContDiff ℝ ∞ G := contDiff_diagonal_fun fun p ↦ (contDiff_primitive (hm' p p) 0).neg
    have hGd : ∀ s, deriv G s = diagonal fun p ↦ -(a s * F s) p p := fun s ↦
      (hasDerivAt_diagonal fun p ↦
        ((hm' p p).continuous.integral_hasStrictDerivAt 0 s).hasDerivAt.neg).deriv
    have hWn : linAmp lam a (n + 1) = fun s ↦ F s + G s := rfl
    have hder : ∀ s, deriv (linAmp lam a (n + 1)) s = deriv F s + deriv G s := fun s ↦ by
      rw [hWn]; exact deriv_add (hFc.differentiable (by simp) s) (hGc.differentiable (by simp) s)
    have e : (fun s ↦ deriv (linAmp lam a (n + 1)) s + a s * linAmp lam a (n + 1) s) =
        fun s ↦ (deriv F s + diagonal (fun p ↦ -(a s * F s) p p)) + a s * (F s + G s) := by
      funext s; rw [hder, hGd, hWn]
    rw [e]
    have hF' : ContDiff ℝ ∞ (deriv F) := (contDiff_infty_iff_deriv.1 hFc).2
    have hFd : FlatAt univ (deriv F) s₀ := by
      have := flatAt_derivWithin hFf
      simpa [derivWithin_univ] using this
    have hdgc : ContDiff ℝ ∞ (fun s ↦ (diagonal (fun p ↦ -(a s * F s) p p) : 𝕄)) :=
      contDiff_diagonal_fun fun p ↦ (hm' p p).neg
    have hdg : FlatAt univ (fun s ↦ (diagonal (fun p ↦ -(a s * F s) p p) : 𝕄)) s₀ := by
      have h1 := flatAt_diagPart hm (flatAt_mul_right hD hs ha.contDiffOn hFc.contDiffOn haf)
      have e2 : (fun s ↦ (diagonal (fun p ↦ -(a s * F s) p p) : 𝕄)) =
          fun s ↦ (-1 : ℂ) • diagonal (fun p ↦ (a s * F s) p p) := by
        funext s; ext p q
        by_cases h : p = q <;> simp [diagonal_apply, h]
      rw [e2]
      exact flatAt_const_smul (-1) h1
    exact flatAt_add hD hs (hF'.contDiffOn.add hdgc.contDiffOn)
      (dnf_contDiff_mul ha (hFc.add hGc)).contDiffOn
      (flatAt_add hD hs hF'.contDiffOn hdgc.contDiffOn hFd hdg)
      (flatAt_mul_right hD hs ha.contDiffOn (hFc.add hGc).contDiffOn haf)

/-- **Off the diagonal, every correction vanishes where the connection is flat.** -/
theorem linAmp_offDiag_eq_zero_of_flat {lam : Fin d → ℝ → ℝ} {a : ℝ → 𝕄} (hlam : ∀ p, ContDiff ℝ ∞ (lam p))
    (hsep : ∀ s p q, p ≠ q → lam p s ≠ lam q s) (ha : ContDiff ℝ ∞ a) {s₀ : ℝ} (haf : FlatAt univ a s₀)
    (n : ℕ) {p q : Fin d} (hpq : p ≠ q) : linAmp lam a (n + 1) s₀ p q = 0 := by
  have h : deriv (linAmp lam a n) s₀ + a s₀ * linAmp lam a n s₀ = 0 :=
    (linAmp_rem_flat hlam hsep ha haf n).apply
  simp only [linAmp_succ, ampNext, ampOff, Matrix.add_apply, Matrix.of_apply, if_neg hpq,
    diagonal_apply_ne _ hpq, add_zero]
  rw [← Matrix.add_apply, h]
  simp

/-- At `s = 0`, where the frame is flat, every correction vanishes. -/
theorem linAmp_eq_zero_of_flat_zero {lam : Fin d → ℝ → ℝ} {a : ℝ → 𝕄} (hlam : ∀ p, ContDiff ℝ ∞ (lam p))
    (hsep : ∀ s p q, p ≠ q → lam p s ≠ lam q s) (ha : ContDiff ℝ ∞ a) (haf : FlatAt univ a 0) (n : ℕ) :
    linAmp lam a (n + 1) 0 = 0 := by
  ext p q
  by_cases hpq : p = q
  · subst hpq; rw [linAmp_diag_zero]; rfl
  · rw [linAmp_offDiag_eq_zero_of_flat hlam hsep ha haf n hpq]; rfl

/-- **The truncated amplitude is `1` at `s = 0`** when the frame is flat there. -/
theorem ampSum_zero_of_flat {lam : Fin d → ℝ → ℝ} {a : ℝ → 𝕄} (hlam : ∀ p, ContDiff ℝ ∞ (lam p))
    (hsep : ∀ s p q, p ≠ q → lam p s ≠ lam q s) (ha : ContDiff ℝ ∞ a) (haf : FlatAt univ a 0) (K : ℕ)
    (ε : ℂ) : ampSum lam a K ε 0 = 1 := by
  rw [ampSum, Finset.sum_range_succ']
  simp only [linAmp_eq_zero_of_flat_zero hlam hsep ha haf, smul_zero, Finset.sum_const_zero, zero_add,
    pow_zero, one_smul]
  rfl

/-- **At `s = 1`, where the frame is flat, the truncated amplitude is diagonal.** -/
theorem ampSum_offDiag_of_flat {lam : Fin d → ℝ → ℝ} {a : ℝ → 𝕄} (hlam : ∀ p, ContDiff ℝ ∞ (lam p))
    (hsep : ∀ s p q, p ≠ q → lam p s ≠ lam q s) (ha : ContDiff ℝ ∞ a) {s₀ : ℝ} (haf : FlatAt univ a s₀)
    (K : ℕ) (ε : ℂ) : ampSum lam a K ε s₀ =
      diagonal (fun p ↦ 1 + ∑ l ∈ Finset.Ico 1 (K + 1), ε ^ l * linAmp lam a l s₀ p p) := by
  ext p q
  rw [ampSum, Matrix.sum_apply, Finset.sum_range_succ']
  by_cases hpq : p = q
  · subst hpq
    rw [diagonal_apply_eq, add_comm, Finset.sum_Ico_eq_sum_range]
    simp only [Matrix.smul_apply, smul_eq_mul, pow_zero, one_mul, linAmp_zero_apply, Matrix.one_apply_eq]
    congr 1
    refine Finset.sum_congr (by simp) fun l _ ↦ ?_
    rw [add_comm 1 l]
  · rw [diagonal_apply_ne _ hpq]
    simp only [Matrix.smul_apply, smul_eq_mul, linAmp_offDiag_eq_zero_of_flat hlam hsep ha haf _ hpq,
      mul_zero, Finset.sum_const_zero, zero_add, pow_zero, one_mul]
    rw [linAmp_zero_apply, Matrix.one_apply_ne hpq]

end RoundedClocksExt
