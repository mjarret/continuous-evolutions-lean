/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module

public import ContinuousEvolutions.Definitions.Basic

/-!
# Evolutions
-/

@[expose] public noncomputable section

namespace ContinuousEvolutions
open Set
open Complex (I)
variable {A : Type*} [CStarAlgebra A]

/-- **Definition 2.1 (i)**. The evolution starts at one and solves Schrödinger's equation. -/
def IsEvolution (H U : ℝ → A) (a b : ℝ) : Prop :=
  U a = 1 ∧ ∀ t ∈ Icc a b, HasDerivWithinAt U (-I • (H t * U t)) (Icc a b) t

/-- **Definition 2.1 (i)**. The solution on [a,b], or the constant identity if none exists. -/
def evolution (H : ℝ → A) (a b : ℝ) : ℝ → A :=
  open Classical in if h : ∃ U, IsEvolution H U a b then h.choose else fun _ ↦ 1

/-- **Definition 2.1 (ii)**. The evolution from t₀ to t₁ is U(t₁) U(t₀)⁻¹.
For a unitary evolution the adjoint gives the inverse. -/
abbrev evolutionBetween (U : ℝ → A) (t₁ t₀ : ℝ) : A := U t₁ * star (U t₀)

/-- The evolution of the constant generator G for time t is exp(-itG). -/
def evol {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (G : A) (t : ℝ) : A := NormedSpace.exp (t • (-I • G))

end ContinuousEvolutions
end
