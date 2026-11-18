/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDiscreteNFParallel
public import RoundedClocksExt.AllOrdersEulerMaclaurin

/-!
# Target G3: eigenvalues are flat where the Hamiltonian is, and their Riemann sums

An ingredient of the identification of the discrete drift numbers with the continuous ones (normalform.tex,
eq:omegadnf): the eigenvalue sum `Σ_{k<N} λ_p(k/N)` of the clock.

* `eigenvalue_flat`: for `H = A Λ A†` with `A` a smooth unitary frame and `λ_p` smooth, `λ_p' = (A† H' A)_pp`
  (Hellmann–Feynman: the diagonal of `MΛ − ΛM` vanishes), so if every derivative of order `≥ 1` of `H` vanishes at
  `s₀`, so does every derivative of order `≥ 1` of `λ_p`. No condition on the spectrum.
* `eigenvalue_trapezoid`: if `H` is flat at `0` and `1`, then
  `|Σ_{k<N} λ_p(k/N) + (λ_p(1) − λ_p(0))/2 − N ∫₀¹ λ_p| ≤ C N^{-m}` for every `m`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Matrix

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **Eigenvalues are flat where the Hamiltonian is.** -/
theorem eigenvalue_flat {lam : Fin d → ℝ → ℝ} (hlam : ∀ p, ContDiff ℝ ∞ (lam p)) {A : ℝ → 𝕄}
    (hA : ContDiff ℝ ∞ A) (hAu : ∀ s, (A s)ᴴ * A s = 1) {s₀ : ℝ}
    (hflat : ∀ j, 1 ≤ j →
      iteratedDeriv j (fun t ↦ A t * diagonal (fun p ↦ (lam p t : ℂ)) * (A t)ᴴ) s₀ = 0)
    (p : Fin d) : ∀ j, 1 ≤ j → iteratedDeriv j (lam p) s₀ = 0 := by
  set H : ℝ → 𝕄 := fun t ↦ A t * diagonal (fun p ↦ (lam p t : ℂ)) * (A t)ᴴ with hHdef
  have hΛ : ContDiff ℝ ∞ (fun t ↦ (diagonal (fun p ↦ (lam p t : ℂ)) : 𝕄)) :=
    dnf_contDiff_iff_entry.mpr fun q r ↦ by
      simp only [diagonal_apply]
      split_ifs with h
      · subst h; exact Complex.ofRealCLM.contDiff.comp (hlam q)
      · exact contDiff_const
  have hH : ContDiff ℝ ∞ H := (hA.mul hΛ).mul (contDiff_star_mat hA)
  have hF : MFlat s₀ (fun s ↦ (A s)ᴴ * deriv H s * A s) :=
    ((mflat_deriv_of_flat hH hflat).mul_left (contDiff_star_mat hA)).mul_right hA
  -- Hellmann–Feynman: the `(p, p)` entry is `λ_p'`
  have hpp : (fun s ↦ ((A s)ᴴ * deriv H s * A s) p p) = fun s ↦ ((deriv (lam p) s : ℝ) : ℂ) := by
    funext s
    rw [hHdef, frame_connection_identity (fun q ↦ ((hlam q).differentiable (by simp)).differentiableAt)
      (hA.differentiable (by simp)) hAu]
    simp only [Matrix.add_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, diagonal_apply_eq]
    ring
  have hflp : Flat s₀ (fun s ↦ ((deriv (lam p) s : ℝ) : ℂ)) := hpp ▸ hF p p
  intro j hj
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hd : ContDiff ℝ ∞ (deriv (lam p)) := (hlam p).iterate_deriv 1
  have h1 := iteratedDeriv_clm_comp Complex.ofRealCLM hd k s₀
  simp only [Complex.ofRealCLM_apply] at h1
  rw [hflp.2 k] at h1
  rw [iteratedDeriv_succ']
  exact_mod_cast h1.symm

/-- **The eigenvalue Riemann sum at flat ends.** -/
theorem eigenvalue_trapezoid {lam : Fin d → ℝ → ℝ} (hlam : ∀ p, ContDiff ℝ ∞ (lam p)) {A : ℝ → 𝕄}
    (hA : ContDiff ℝ ∞ A) (hAu : ∀ s, (A s)ᴴ * A s = 1)
    (hflat0 : ∀ j, 1 ≤ j →
      iteratedDeriv j (fun t ↦ A t * diagonal (fun p ↦ (lam p t : ℂ)) * (A t)ᴴ) 0 = 0)
    (hflat1 : ∀ j, 1 ≤ j →
      iteratedDeriv j (fun t ↦ A t * diagonal (fun p ↦ (lam p t : ℂ)) * (A t)ᴴ) 1 = 0)
    (p : Fin d) (m : ℕ) :
    ∃ C, ∀ N : ℕ, 0 < N →
      ‖∑ k ∈ Finset.range N, ((lam p ((k : ℝ) / N) : ℝ) : ℂ) + ((lam p 1 : ℂ) - lam p 0) / 2 -
          (N : ℂ) * ∫ x in (0 : ℝ)..1, ((lam p x : ℝ) : ℂ)‖ ≤ C / (N : ℝ) ^ m := by
  have hf : ContDiff ℝ ∞ (fun s ↦ ((lam p s : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp (hlam p)
  refine trapezoid_flat hf m fun j hj _ ↦ ?_
  have e : ∀ s, iteratedDeriv j (fun s ↦ ((lam p s : ℝ) : ℂ)) s = ((iteratedDeriv j (lam p) s : ℝ) : ℂ) :=
    fun s ↦ by simpa only [Complex.ofRealCLM_apply] using iteratedDeriv_clm_comp Complex.ofRealCLM (hlam p) j s
  rw [e, e, eigenvalue_flat hlam hA hAu hflat0 p j hj, eigenvalue_flat hlam hA hAu hflat1 p j hj]

end RoundedClocksExt
