/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDriftPrecess

/-!
# Reparametrized rotating families: the weight-three jet (F3, flat-ended route, step 1)

For `H(s) = W(φ(s)) G W(φ(s))⋆` (entrywise `rotC z G (φ s)`), the derivatives up to order three are
`H' = φ' R₁`, `H'' = φ'' R₁ + φ'² R₂`, `H''' = φ''' R₁ + 3φ'φ'' R₂ + φ'³ R₃` with `R_j(s) = W(φ(s)) ρ_j(G) W(φ(s))⋆`
(`iteratedDeriv_rotC_comp_one/two/three`). In the frame `W(φ(s)) V₀` the matrices `R_j` are constant, so every
weight-three walk term of the drift density is a combination of `φ'³`, `φ'φ''`, `φ'''` with constant coefficients;
the last two integrate to zero at flat ends (normalform.tex prop:oddprec, Lean route D35).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real Matrix

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

section

variable {φ φ₁ φ₂ φ₃ : ℝ → ℝ}

theorem hasDerivAt_rotC_comp (z : Fin d → ℂ) (G : 𝕄) (j : ℕ) (hφ : ∀ s, HasDerivAt φ (φ₁ s) s) (s : ℝ) :
    HasDerivAt (fun t ↦ rotC z (rotRho z j G) (φ t))
      (((φ₁ s : ℝ) : ℂ) • rotC z (rotRho z (j + 1) G) (φ s)) s := by
  have h := (hasDerivAt_rotC z (rotRho z j G) (φ s)).scomp s (hφ s)
  rw [rotRho_rotRho] at h
  refine h.congr_deriv ?_
  rw [Complex.coe_smul]

theorem iteratedDeriv_rotC_comp_one (z : Fin d → ℂ) (G : 𝕄) (hφ : ∀ s, HasDerivAt φ (φ₁ s) s) :
    iteratedDeriv 1 (fun t ↦ rotC z G (φ t)) =
      fun s ↦ ((φ₁ s : ℝ) : ℂ) • rotC z (rotRho z 1 G) (φ s) := by
  rw [iteratedDeriv_one]
  funext s
  have h := hasDerivAt_rotC_comp z G 0 hφ s
  have e : rotRho z 0 G = G := by ext p q; simp [rotRho]
  rw [e] at h
  exact h.deriv

theorem hasDerivAt_rotC_comp_two (z : Fin d → ℂ) (G : 𝕄) (hφ : ∀ s, HasDerivAt φ (φ₁ s) s) (hφ₁ : ∀ s, HasDerivAt φ₁ (φ₂ s) s) (s : ℝ) :
    HasDerivAt (fun t ↦ ((φ₁ t : ℝ) : ℂ) • rotC z (rotRho z 1 G) (φ t))
      (((φ₂ s : ℝ) : ℂ) • rotC z (rotRho z 1 G) (φ s) +
        (((φ₁ s : ℝ) : ℂ) ^ 2) • rotC z (rotRho z 2 G) (φ s)) s := by
  have h := ((hφ₁ s).ofReal_comp).smul (hasDerivAt_rotC_comp z G 1 hφ s)
  convert h using 1
  ext p q
  simp [Matrix.add_apply, Matrix.smul_apply]
  ring

theorem iteratedDeriv_rotC_comp_two (z : Fin d → ℂ) (G : 𝕄) (hφ : ∀ s, HasDerivAt φ (φ₁ s) s) (hφ₁ : ∀ s, HasDerivAt φ₁ (φ₂ s) s) :
    iteratedDeriv 2 (fun t ↦ rotC z G (φ t)) =
      fun s ↦ ((φ₂ s : ℝ) : ℂ) • rotC z (rotRho z 1 G) (φ s) +
        (((φ₁ s : ℝ) : ℂ) ^ 2) • rotC z (rotRho z 2 G) (φ s) := by
  rw [iteratedDeriv_succ, iteratedDeriv_rotC_comp_one z G hφ]
  funext s
  exact (hasDerivAt_rotC_comp_two z G hφ hφ₁ s).deriv

theorem hasDerivAt_rotC_comp_three (z : Fin d → ℂ) (G : 𝕄) (hφ : ∀ s, HasDerivAt φ (φ₁ s) s) (hφ₁ : ∀ s, HasDerivAt φ₁ (φ₂ s) s)
    (hφ₂ : ∀ s, HasDerivAt φ₂ (φ₃ s) s) (s : ℝ) :
    HasDerivAt (fun t ↦ ((φ₂ t : ℝ) : ℂ) • rotC z (rotRho z 1 G) (φ t) +
        (((φ₁ t : ℝ) : ℂ) ^ 2) • rotC z (rotRho z 2 G) (φ t))
      (((φ₃ s : ℝ) : ℂ) • rotC z (rotRho z 1 G) (φ s) +
        (3 * ((φ₁ s : ℝ) : ℂ) * ((φ₂ s : ℝ) : ℂ)) • rotC z (rotRho z 2 G) (φ s) +
        (((φ₁ s : ℝ) : ℂ) ^ 3) • rotC z (rotRho z 3 G) (φ s)) s := by
  have h₁ := ((hφ₂ s).ofReal_comp).smul (hasDerivAt_rotC_comp z G 1 hφ s)
  have h₂ := ((((hφ₁ s).ofReal_comp).pow 2)).smul (hasDerivAt_rotC_comp z G 2 hφ s)
  convert h₁.add h₂ using 1
  ext p q
  simp [Matrix.add_apply, Matrix.smul_apply]
  ring

theorem iteratedDeriv_rotC_comp_three (z : Fin d → ℂ) (G : 𝕄) (hφ : ∀ s, HasDerivAt φ (φ₁ s) s)
    (hφ₁ : ∀ s, HasDerivAt φ₁ (φ₂ s) s) (hφ₂ : ∀ s, HasDerivAt φ₂ (φ₃ s) s) :
    iteratedDeriv 3 (fun t ↦ rotC z G (φ t)) =
      fun s ↦ ((φ₃ s : ℝ) : ℂ) • rotC z (rotRho z 1 G) (φ s) +
        (3 * ((φ₁ s : ℝ) : ℂ) * ((φ₂ s : ℝ) : ℂ)) • rotC z (rotRho z 2 G) (φ s) +
        (((φ₁ s : ℝ) : ℂ) ^ 3) • rotC z (rotRho z 3 G) (φ s) := by
  rw [iteratedDeriv_succ, iteratedDeriv_rotC_comp_two z G hφ hφ₁]
  funext s
  exact (hasDerivAt_rotC_comp_three z G hφ hφ₁ hφ₂ s).deriv

end

end RoundedClocksExt
