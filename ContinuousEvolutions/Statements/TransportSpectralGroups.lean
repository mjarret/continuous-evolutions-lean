/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module

public import ContinuousEvolutions.Statements.AdiabaticTransport

/-!
# Transport of spectral groups
-/

public section
namespace ContinuousEvolutions
open Set
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "Op" => E →L[ℂ] E
local notation "I₀" => Icc (0 : ℝ) 1

/-- **Theorem B**. For a smooth unitary family with two disjoint continuous spectral
groups the interior product carries projections between the half-step endpoints
with error O(T^(1−K)).
Up to O(T^(1−K)), the first K − 2 derivatives of the spectral projection P,
the jth weighted by T^(−j), bound the distance to P. If the first m − 1 derivatives
vanish at both ends, the full product has leakage O(T⁻ᵐ). -/
theorem adiabatic_transport_of_partition {W : ℝ → Op}
    (smooth : ContDiffOn ℝ ∞ W I₀) (unit : IsUnitaryFamily W)
    {S R : ℝ → Set ℂ} (sp : IsSpectralPartition W S R)
    (ne : AreNonempty S R) :
    let P := fun s ↦ spectralProjection (W s) (S s)
    (∀ K : ℕ, 2 ≤ K → ∃ Q : ℕ → ℝ → Op,
      (∀ T : ℕ, 1 ≤ T → ∀ s ∈ I₀, IsStarProjection (Q T s)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ T : ℕ, 1 ≤ T →
        transportError (interiorProduct W T) (Q T (1 / (2 * T))) (Q T (1 - 1 / (2 * T))) ≤
          C / (T : ℝ) ^ (K - 1) ∧
        ∀ s ∈ I₀, ‖Q T s - P s‖ ≤ C * (1 / (T : ℝ) ^ (K - 1) +
          ∑ j ∈ Finset.Icc 1 (K - 2), 1 / (T : ℝ) ^ j * ‖derivOrder j P s‖)) ∧
    ∀ m : ℕ, 1 ≤ m → HasVanishingEndDerivatives m P →
      IsBigOInvPow (fun T ↦ leakage (product W T) (P 0) (P 1)) m := by
  obtain ⟨δ, pos, split⟩ := SpectralGroups.exists_angular_gap unit sp ne
  obtain ⟨bounds, decay⟩ := adiabatic_transport smooth unit pos split
  refine ⟨fun K hk ↦ ?_, decay⟩
  obtain ⟨Q, proj, C, hc, bound⟩ := bounds K hk
  exact ⟨Q, proj, C, hc, fun T ht ↦ ⟨(bound T ht).1, (bound T ht).2.1⟩⟩

end ContinuousEvolutions
