/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module

public import ContinuousEvolutions.Definitions.Basic

/-!
# The adjoint map
-/

@[expose] public noncomputable section

namespace ContinuousEvolutions
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- **Definition 2.3**. The adjoint map takes X to the commutator H X − X H. -/
def adjointMap (H : A) : A →L[ℂ] A :=
  ContinuousLinearMap.mul ℂ A H - (ContinuousLinearMap.mul ℂ A).flip H

end ContinuousEvolutions
end
