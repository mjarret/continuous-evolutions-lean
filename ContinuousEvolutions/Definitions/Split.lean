/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module

public import ContinuousEvolutions.Definitions.SpectralPartition

/-!
# Families with a spectral split
-/

@[expose] public noncomputable section

namespace ContinuousEvolutions
open Set
variable {A : Type*} [CStarAlgebra A]
local notation "I₀" => Icc (0 : ℝ) 1

/-- **Definition 5.1**. For positive δ the two nonempty spectral groups stay at least
δ apart and P projects onto the first. Use dist on the line and
InnerProductGeometry.angle on the unit circle. -/
def IsSplit (d : ℂ → ℂ → ℝ) (Z : ℝ → A) (δ : ℝ) (P : ℝ → A) : Prop :=
  ∃ S R : ℝ → Set ℂ, IsSpectralPartition Z S R ∧
    AreNonempty S R ∧
    (∀ s ∈ I₀, AreApart d (S s) (R s) δ) ∧
    (∀ s ∈ I₀, spectralProjection (Z s) (S s) = P s)

end ContinuousEvolutions
end
