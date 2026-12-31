/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module

public import ContinuousEvolutions.Definitions.Truncation

/-!
# Taylor polynomials
-/

@[expose] public noncomputable section

namespace ContinuousEvolutions
open Set
local notation "I₀" => Icc (0 : ℝ) 1

/-- **Definition 4.2**. A Taylor polynomial has continuous coefficients in the center s.
For K = S.k + 1 we keep n < K and n + j ≤ K. The norm is the weighted sum of
coefficient norms. Jet.d differentiates in the displacement and multiplies by 1/T. -/
abbrev TaylorPolynomial (S : JetScale) (A : Type*) [TopologicalSpace A] := Jet S C(I₀, A)

end ContinuousEvolutions
end
