/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module

public import ContinuousEvolutions.Definitions.Basic

/-!
# Truncated polynomials in 1/T and the displacement
-/

@[expose] public noncomputable section

namespace ContinuousEvolutions

namespace TaylorNorm
open Finset

/-- The powers of 1/T and of the displacement x. -/
abbrev Idx := ℕ × ℕ

/-- Retain powers through order K and total degree through q. -/
def tri (K q : ℕ) := ((range (K + 1)) ×ˢ (range (q + 1))).filter
  fun p ↦ p.1 + p.2 ≤ q

end TaylorNorm

section
open Finset TaylorNorm

/-- The Taylor polynomial in z = 1/T and the displacement x retains powers of z through
k = K − 1 and total degree at most K. The weight of x is r = 2κK/T₀. -/
structure JetScale where
  /-- The largest retained power of 1/T, which is K − 1. -/
  k : ℕ
  /-- The time scale T₀, whose powers weight the orders in 1/T. -/
  T₀ : ℝ
  /-- The weight of one power of the displacement x, which is 2κK/T₀ in the paper. -/
  r : ℝ
  /-- The time scale is positive. -/
  ht : 0 < T₀
  /-- The weight of the displacement is positive. -/
  hr : 0 < r

/-- The powers retained at this scale. -/
def JetScale.indices (S : JetScale) := tri S.k (S.k + 1)

/-- Taylor polynomials in z and x, modulo z^(k+1) and terms of degree above k+1. -/
def Jet (S : JetScale) (A : Type*) := ↥S.indices → A

namespace Jet
variable {S : JetScale} {A : Type*} [CStarAlgebra A]

/-- The weight of the term of bidegree p. -/
def w (S : JetScale) (p : Idx) :=
  (S.T₀ ^ p.1)⁻¹ * if p.2 = 0 then (S.k : ℝ) + 1 else S.r ^ p.2

/-- Coefficients outside the triangle are zero. -/
def coeff (f : Jet S A) (p : Idx) : A := if hp : p ∈ S.indices then f ⟨p, hp⟩ else 0

/-- A monomial with the indicated coefficient, zero if the index is discarded. -/
def mon (S : JetScale) (p : Idx) (a : A) : Jet S A := fun i ↦ if p = i.val then a else 0

/-- The derivation z times differentiation with respect to x. -/
def d (S : JetScale) (f : Jet S A) : Jet S A := fun p ↦
  match p.val.1 with
  | 0 => 0
  | n + 1 => ((p.val.2 : ℝ) + 1) • f.coeff (n, p.val.2 + 1)

end Jet
end

end ContinuousEvolutions
end
