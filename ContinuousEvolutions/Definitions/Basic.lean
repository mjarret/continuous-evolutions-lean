/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module

public import ContinuousEvolutions.Definitions.Elementary

/-!
# Hamiltonians, unitary families, and norms
-/

@[expose] public noncomputable section

namespace ContinuousEvolutions
open Set
variable {A : Type*} [CStarAlgebra A]
local notation "I₀" => Icc (0 : ℝ) 1

/-- An operator is Hermitian if it equals its adjoint. -/
abbrev IsHermitian (X : A) : Prop := IsSelfAdjoint X

/-- A Hamiltonian is a bounded Hermitian operator. -/
abbrev IsHamiltonian (H : A) : Prop := IsHermitian H

/-- A time-dependent Hamiltonian is a family of Hamiltonians on [0,1]. -/
abbrev IsTimeDependentHamiltonian (H : ℝ → A) : Prop := ∀ s ∈ I₀, IsHamiltonian (H s)

/-- Every value of F on the set S is a Hamiltonian. -/
abbrev IsHamiltonianOn {ι : Type*} (F : ι → A) (S : Set ι) : Prop := ∀ x ∈ S, IsHamiltonian (F x)

/-- Each member of the family on [0,1] is unitary. -/
abbrev IsUnitaryFamily (W : ℝ → A) : Prop := ∀ s ∈ I₀, W s ∈ unitary A

/-- The derivative of order j on the unit interval, with order zero giving f. -/
abbrev derivOrder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (j : ℕ) (f : ℝ → E) :=
  iteratedDerivWithin j f I₀

/-- The supremum of the norms of the values of f on the unit interval. -/
def supNorm {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) : ℝ :=
  sSup ((fun s ↦ ‖f s‖) '' I₀)

@[inherit_doc] scoped notation "‖" f "‖∞" => supNorm f

/-- The family is constant on [0,1]. -/
abbrev IsConstantFamily {E : Type*} (f : ℝ → E) : Prop := EqOn f (fun _ ↦ f 0) I₀

/-- All derivatives of f of positive order less than m vanish at both ends of [0,1].
For m = ⊤ these are the derivatives of every positive order. -/
def HasVanishingEndDerivatives {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ∞) (f : ℝ → E) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j < m → derivOrder j f 0 = 0 ∧ derivOrder j f 1 = 0

/-- The bound f(T) = O(T^(−m)) for a nonnegative f, such as a norm: one constant C gives
f(T) ≤ C/Tᵐ for every integer T ≥ 1. -/
abbrev IsBigOInvPow (f : ℕ → ℝ) (m : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T : ℕ, 1 ≤ T → f T ≤ C / (T : ℝ) ^ m

/-- The integer K(T) is within 1/2 of the real number x(T) for every large T. -/
abbrev IsNearestInteger (K : ℕ → ℕ) (x : ℕ → ℝ) : Prop :=
  ∀ᶠ T in Filter.atTop, |(K T : ℝ) - x T| ≤ 1 / 2

/-- For every integer T ≥ 1 the operator P(T) is an orthogonal projection. -/
abbrev IsProjectionSequence (P : ℕ → A) : Prop := ∀ T, 1 ≤ T → IsStarProjection (P T)

/-- Every point of S and every point of R are at least δ apart in the distance d. -/
abbrev AreApart {α : Type*} (d : α → α → ℝ) (S R : Set α) (δ : ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ R, δ ≤ d x y

/-- The norm of f is at most M on the set S. -/
abbrev IsBoundedOn {ι E : Type*} [Norm E] (f : ι → E) (S : Set ι) (M : ℝ) : Prop :=
  ∀ x ∈ S, ‖f x‖ ≤ M

/-- The norm of f is at most M everywhere. -/
abbrev IsBoundedBy {ι E : Type*} [Norm E] (f : ι → E) (M : ℝ) : Prop := ∀ x, ‖f x‖ ≤ M

/-- The terms of orders 1, …, n − 1 vanish. -/
abbrev VanishesFromOneBelow {E : Type*} [Zero E] (f : ℕ → E) (n : ℕ) : Prop :=
  ∀ m, 1 ≤ m → m < n → f m = 0

/-- The terms of every order m ≥ 1 vanish. -/
abbrev VanishesFromOne {E : Type*} [Zero E] (f : ℕ → E) : Prop := ∀ m, 1 ≤ m → f m = 0

/-- The function f on the set S is the restriction of g. -/
abbrev IsRestriction {α E : Type*} {S : Set α} (f : S → E) (g : α → E) : Prop :=
  ∀ s : S, f s = g s

end ContinuousEvolutions
end
