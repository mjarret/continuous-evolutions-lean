/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module

public import ContinuousEvolutions.Definitions.ApproximateEvolution

/-!
# The recursion for the corrections
-/

@[expose] public noncomputable section

namespace ContinuousEvolutions
open Complex (I)
variable {A : Type*} [CStarAlgebra A]
variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

/-- Equation (3.12). The entire sinc function is defined by its even power series. -/
def sinc (X : B) : B :=
  ∑' k : ℕ, ((-1 : ℂ) ^ k / ((2 * k + 1).factorial : ℂ)) • X ^ (2 * k)

/-- The operator sinc(ad H / 2) multiplying the new correction in the matching equation. -/
abbrev sincAd {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (H : A) : A →L[ℂ] A :=
  sinc ((2 : ℂ)⁻¹ • adjointMap H)

/-- Keep the entries strictly below order n when forming the remainder. -/
def before {E : Type*} [Zero E] (n : ℕ) (c : ℕ → E) (m : ℕ) := if m < n then c m else 0

/-- Equation (3.14). The corrections start with Y₀ = H. At order n the Dyson
remainder uses only the lower orders. The inverse is zero for a singular operator. -/
def corrections (H : ℝ → A) : ℕ → ℝ → A
  | 0 => H
  | n + 1 => fun s ↦ (-I) • Ring.inverse (sincAd (H s))
      (dysonEndpoint (fun l ↦ if l < n + 1 then corrections H l else 0) (n + 1) s)
decreasing_by omega

/-- The bound κ of Definition 4.1 on the norm of the inverse of sinc(ad H(s)/2) for s in [0,1]. -/
abbrev IsInverseSincBound (H : ℝ → A) (κ : ℝ) : Prop :=
  ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖Ring.inverse (sincAd (H s))‖ ≤ κ

end ContinuousEvolutions
end
