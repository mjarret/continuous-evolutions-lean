/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module

public import ContinuousEvolutions.Definitions.Basic

/-!
# Partitions of the spectrum
-/

@[expose] public noncomputable section

namespace ContinuousEvolutions
open Set
open Filter
open scoped Topology
variable {A : Type*} [CStarAlgebra A]
local notation "I₀" => Icc (0 : ℝ) 1

/-- The two inclusions in the open Hausdorff neighborhood of a compact set.
This formulation also distinguishes the empty set from a nonempty one. -/
def IsHausdorffContinuousOn (S : ℝ → Set ℂ) : Prop :=
  ∀ s ∈ I₀, ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[I₀] s,
    (∀ z ∈ S t, ∃ v ∈ S s, dist z v < ε) ∧
    (∀ v ∈ S s, ∃ z ∈ S t, dist v z < ε)

/-- A partition into disjoint Hausdorff-continuous compact parts. -/
structure IsSpectralPartition {A : Type*} [Ring A] [Algebra ℂ A] (W : ℝ → A)
    (S R : ℝ → Set ℂ) : Prop where
  /-- The two groups together are the spectrum of W(s). -/
  cover : ∀ s ∈ I₀, spectrum ℂ (W s) = S s ∪ R s
  /-- The first group is compact. -/
  compactInner : ∀ s ∈ I₀, IsCompact (S s)
  /-- The second group is compact. -/
  compactOuter : ∀ s ∈ I₀, IsCompact (R s)
  /-- The first group moves continuously in the Hausdorff distance. -/
  continuousInner : IsHausdorffContinuousOn S
  /-- The second group moves continuously in the Hausdorff distance. -/
  continuousOuter : IsHausdorffContinuousOn R
  /-- The two groups do not meet. -/
  disjoint : ∀ s ∈ I₀, Disjoint (S s) (R s)

/-- At every s in [0,1] both groups are nonempty. -/
abbrev AreNonempty (S R : ℝ → Set ℂ) : Prop := ∀ s ∈ I₀, (S s).Nonempty ∧ (R s).Nonempty

/-- Continuous paths l i split into two groups that never meet. At every s their points form the
spectrum of W(s), which for a matrix is its set of eigenvalues. The first group has i in I. -/
structure HasSplitEigenvaluePaths {A : Type*} [Ring A] [Algebra ℂ A] (W : ℝ → A) {ι : Type*}
    (l : ι → ℝ → ℂ) (I : Set ι) : Prop where
  /-- Each path is continuous. -/
  continuous : ∀ i, ContinuousOn (l i) I₀
  /-- The points of the paths at s are the spectrum of W(s). -/
  spectrum_eq : ∀ s ∈ I₀, spectrum ℂ (W s) = range fun i ↦ l i s
  /-- No path of the first group meets a path of the second. -/
  separate : ∀ s ∈ I₀, ∀ i ∈ I, ∀ j ∉ I, l i s ≠ l j s

/-- The spectral projection for the group S is its indicator applied to the operator. -/
def spectralProjection (W : A) (S : Set ℂ) : A :=
  cfc (S.indicator (fun _ ↦ (1 : ℂ))) W

end ContinuousEvolutions
end
