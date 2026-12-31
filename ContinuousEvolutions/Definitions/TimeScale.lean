/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module

public import ContinuousEvolutions.Definitions.Basic

/-!
# The time scale
-/

@[expose] public noncomputable section

namespace ContinuousEvolutions
open Set
variable {A : Type*} [CStarAlgebra A]
local notation "I₀" => Icc (0 : ℝ) 1

/-- The supremum norm of the derivative of order j. -/
abbrev derivativeNorm (H : ℝ → A) (j : ℕ) : ℝ := ‖derivOrder j H‖∞

/-- The sum of the derivative suprema in the definition of the time scale. -/
def scaleSum (H : ℝ → A) (K : ℕ) (κ T₀ : ℝ) :=
  ∑ j ∈ Finset.Icc 1 K, (2 * κ * K / T₀) ^ j / j.factorial * derivativeNorm H j

/-- **Definition 4.1**. The time scale is zero for a constant family. Otherwise it is the positive
time at which the weighted derivative sum equals 1/(5κ). -/
def IsTimeScale (H : ℝ → A) (K : ℕ) (κ T₀ : ℝ) : Prop :=
  (IsConstantFamily H ∧ T₀ = 0) ∨
    (¬ IsConstantFamily H ∧ 0 < T₀ ∧ scaleSum H K κ T₀ = 1 / (5 * κ))

/-- **Definition 4.1**. The unique time scale, with value zero if there is no solution. -/
def timeScale (H : ℝ → A) (K : ℕ) (κ : ℝ) : ℝ :=
  open Classical in if h : ∃ t, IsTimeScale H K κ t then h.choose else 0

end ContinuousEvolutions
end
