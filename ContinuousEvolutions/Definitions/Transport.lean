/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module

public import ContinuousEvolutions.Definitions.Basic

/-!
# Transport errors and leakage
-/

@[expose] public noncomputable section

namespace ContinuousEvolutions
variable {A : Type*} [CStarAlgebra A]

/-- The error in carrying P to Q by X. -/
def transportError (X P Q : A) : ℝ := ‖X * P - Q * X‖

/-- Leakage of X from the range of P to the orthogonal complement of the range of Q. -/
def leakage (X P Q : A) : ℝ := ‖(1 - Q) * X * P‖

end ContinuousEvolutions
end
