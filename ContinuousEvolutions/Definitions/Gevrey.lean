/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module

public import ContinuousEvolutions.Definitions.Basic

/-!
# Gevrey families
-/

@[expose] public noncomputable section

namespace ContinuousEvolutions
open Set
open scoped ContDiff
local notation "I₀" => Icc (0 : ℝ) 1

/-- **Definition 4.7**. A smooth family is Gevrey of order a ≥ 1 with positive constants C and D
if its derivative norms satisfy the factorial bound at every order. -/
def IsGevreyWith {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a C D₀ : ℝ) (Z : ℝ → E) : Prop :=
  1 ≤ a ∧ ContDiffOn ℝ ∞ Z I₀ ∧ 0 < C ∧ 0 < D₀ ∧
    ∀ j : ℕ, ‖derivOrder j Z‖∞ ≤ C * D₀ ^ j * (j.factorial : ℝ) ^ a

/-- **Definition 4.7**. The Gevrey class of order a allows any two positive constants. -/
def IsGevreyOfOrder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (Z : ℝ → E) : Prop :=
  ∃ C D₀, IsGevreyWith a C D₀ Z

end ContinuousEvolutions
end
