/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module

public import ContinuousEvolutions.Definitions.TaylorPolynomial
public import ContinuousEvolutions.Definitions.TimeScale

/-!
# Taylor polynomials of families
-/

@[expose] public noncomputable section

namespace ContinuousEvolutions
open Set
variable {A : Type*} [CStarAlgebra A]
local notation "I₀" => Icc (0 : ℝ) 1

/-- The norms of Definition 4.2 for the order K and the time scale T₀. -/
structure HasOrderAndTimeScale (S : JetScale) (K : ℕ) (T₀ κ : ℝ) : Prop where
  /-- The powers of 1/T below K are kept. -/
  order : S.k + 1 = K
  /-- Each factor 1/T contributes 1/T₀ to the weight. -/
  time : S.T₀ = T₀
  /-- Each factor x contributes 2κK/T₀ to the weight. -/
  weight : S.r = 2 * κ * K / T₀

/-- The norms of Definition 4.2 for the order K and the time scale T₀ of H. -/
abbrev IsScaleOf (S : JetScale) (H : ℝ → A) (K : ℕ) (κ : ℝ) : Prop :=
  HasOrderAndTimeScale S K (timeScale H K κ) κ

/-- X is the Taylor polynomial in 1/T and x of the family Z₀(s+x) + T⁻¹ Z₁(s+x) + T⁻² Z₂(s+x) + ⋯.
For Z = corrections H the family is H_T. For Z = Pi.single 0 H it is H. -/
def IsTaylorPolynomial {S : JetScale} (X : TaylorPolynomial S A) (Z : ℕ → ℝ → A) : Prop :=
  ∀ (n j : ℕ) (s : I₀), n < S.k + 1 → n + j ≤ S.k + 1 →
    X.coeff (n, j) s = (j.factorial : ℝ)⁻¹ • derivOrder j (Z n) s

end ContinuousEvolutions
end
