/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Logarithm
import all ContinuousEvolutions.Preliminaries.Propagator

/-!
# Uniform angular gap between two disjoint spectral groups
-/

noncomputable section
namespace ContinuousEvolutions
open Set Filter
open scoped ContDiff
local notation "I₀" => Icc (0 : ℝ) 1

namespace SpectralGroups
variable {A : Type*} [CStarAlgebra A] {W : ℝ → A} {S R : ℝ → Set ℂ}

/-- The compact graphs of disjoint groups have positive distance. -/
public theorem exists_angular_gap (unit : IsUnitaryFamily W)
    (sp : IsSpectralPartition W S R) (ne : AreNonempty S R) :
    ∃ δ : ℝ, 0 < δ ∧ IsSplit InnerProductGeometry.angle W δ
      (fun s ↦ spectralProjection (W s) (S s)) := by
  have ks := compact_graph sp.continuousInner sp.compactInner
  have kr := compact_graph sp.continuousOuter sp.compactOuter
  have dis : Disjoint (sheetGraph S) (sheetGraph R) :=
    disjoint_left.mpr fun ⦃p⦄ hp hq ↦ disjoint_left.mp (sp.disjoint _ p.1.2) hp hq
  obtain ⟨δ, pos, sep⟩ := Metric.exists_pos_forall_lt_edist ks kr.isClosed dis
  refine ⟨δ, NNReal.coe_lt_coe.mpr pos, S, R, sp, ne, ?_, fun _ _ ↦ rfl⟩
  intro s hs z hz w hw
  have d := sep ((⟨s, hs⟩ : unitInterval), z) hz ((⟨s, hs⟩ : unitInterval), w) hw
  rw [edist_nndist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nndist,
    Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm] at d
  have norm (u : ℂ) (h : u ∈ S s ∪ R s) : ‖u‖ = 1 :=
    spectrum.norm_eq_one_of_unitary (unit s hs) (by rwa [sp.cover s hs])
  exact d.le.trans (Complex.norm_sub_mem_Icc_angle (norm z (Or.inl hz)) (norm w (Or.inr hw))).2

end SpectralGroups

end ContinuousEvolutions
end
