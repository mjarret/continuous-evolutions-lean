/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module

public import ContinuousEvolutions.Definitions.Basic

/-!
# Non-aliased Hamiltonians
-/

@[expose] public noncomputable section

namespace ContinuousEvolutions
open Set
variable {A : Type*} [CStarAlgebra A]
local notation "I₀" => Icc (0 : ℝ) 1

/-- **Definition 3.2**. No spectral difference is a nonzero multiple of 2π. -/
def IsNonAliased (H : A) : Prop :=
  ∀ x ∈ spectrum ℝ H, ∀ y ∈ spectrum ℝ H, ∀ k : ℤ, k ≠ 0 → x - y ≠ 2 * Real.pi * k

/-- **Definition 3.2**. The family is non-aliased at each point of the unit interval. -/
abbrev IsNonAliasedFamily (H : ℝ → A) : Prop := ∀ s ∈ I₀, IsNonAliased (H s)

/-- **Definition 3.2**. Width is the difference of the extreme points of the real spectrum. -/
def spectralWidth (H : A) : ℝ := sSup (spectrum ℝ H) - sInf (spectrum ℝ H)

/-- On [0,1] the width of H(s) is at most w. -/
abbrev HasWidthAtMost (H : ℝ → A) (w : ℝ) : Prop := ∀ s ∈ I₀, spectralWidth (H s) ≤ w

end ContinuousEvolutions
end
