/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module

public import ContinuousEvolutions.Statements.AdiabaticTransport

/-!
# Leakage when all derivatives vanish at the ends
-/

public section
namespace ContinuousEvolutions
open Set Filter Superadiabatic SpectralGroups
open scoped ContDiff Topology
local notation "I₀" => Icc (0 : ℝ) 1
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "Op" => E →L[ℂ] E

/-- **Corollary 6.2**. Smooth unitaries whose eigenvalue paths split into two disjoint groups, with
all derivatives zero at both ends, have leakage at most C_k T^{−k} for every k. -/
theorem leakage_of_flat {W : ℝ → Op} (smooth : ContDiffOn ℝ ∞ W I₀)
    (unit : IsUnitaryFamily W)
    {ι : Type*} [Finite ι] {l : ι → ℝ → ℂ} {I : Set ι} (paths : HasSplitEigenvaluePaths W l I)
    (flat : HasVanishingEndDerivatives ⊤ W) :
    let P := fun s ↦ spectralProjection (W s) ((fun i ↦ l i s) '' I)
    ∀ k : ℕ, 1 ≤ k → IsBigOInvPow (fun T ↦ leakage (product W T) (P 0) (P 1)) k := by
  intro P k hk
  rcases I.eq_empty_or_nonempty with rfl | ne
  · have zero : P 0 = 0 := by simp [P, spectralProjection]
    refine ⟨1, one_pos, fun T _ ↦ ?_⟩
    simp only [leakage, zero, mul_zero, norm_zero]
    positivity
  rcases Iᶜ.eq_empty_or_nonempty with full | ne'
  · have one : P 1 = 1 := by
      have h1 : (1 : ℝ) ∈ I₀ := by simp
      haveI := isStarNormal_of_mem_unitary (unit 1 h1)
      have h : P 1 = cfc (fun _ : ℂ ↦ (1 : ℂ)) (W 1) := by
        refine cfc_congr fun z hz ↦ ?_
        rw [paths.spectrum_eq 1 h1] at hz
        rw [show I = univ by simpa using congrArg (fun s : Set ι ↦ sᶜ) full, image_univ]
        exact indicator_of_mem hz _
      rw [h, cfc_const_one ℂ (W 1)]
    refine ⟨1, one_pos, fun T _ ↦ ?_⟩
    simp only [leakage, one, sub_self, zero_mul, norm_zero]
    positivity
  have sp := paths_split paths
  have parts : AreNonempty (fun s ↦ (fun i ↦ l i s) '' I) (fun s ↦ (fun i ↦ l i s) '' Iᶜ) :=
    fun s _ ↦ ⟨ne.image _, ne'.image _⟩
  obtain ⟨δ, pos, split⟩ := exists_angular_gap unit sp parts
  change IsSplit InnerProductGeometry.angle W δ P at split
  obtain ⟨H, reg, herm, _, _, gap⟩ := (split_iff_logarithm pos unit).mp ⟨smooth, split⟩
  letI := nontrivial_of_split gap
  obtain ⟨regP, proj⟩ := spectral_projection_regular pos gap reg herm
  have flatP (e : ℝ) (he : e ∈ I₀) (h : ∀ j, 1 ≤ j → derivOrder j W e = 0) :=
    projection_flat he (unit e he) smooth regP (fun _ _ ↦ rfl)
      (fun s hs ↦ (proj s hs).isIdempotentElem) h
  have h0 : (0 : ℝ) ∈ I₀ := by simp
  have h1 : (1 : ℝ) ∈ I₀ := by simp
  -- Theorem 6.1 holds for every T ≥ 1, so its constant already covers the small times.
  exact (adiabatic_transport smooth unit pos split).2 k hk fun j hj _ ↦
    ⟨flatP 0 h0 (fun i hi ↦ (flat i hi (ENat.coe_lt_top i)).1) j hj,
      flatP 1 h1 (fun i hi ↦ (flat i hi (ENat.coe_lt_top i)).2) j hj⟩

end ContinuousEvolutions
