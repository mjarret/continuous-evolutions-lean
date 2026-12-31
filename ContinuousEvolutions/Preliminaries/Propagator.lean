/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Preliminaries.Paths
public import ContinuousEvolutions.Preliminaries.Series

/-!
# Existence of evolutions and the first sample
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology ContDiff
local notation "I₀" => Icc (0 : ℝ) 1

namespace ContinuousEvolutions

open Complex

section SpectralPartition

/-- The graph of the spectral group over the closed unit interval. -/
private def sheetGraph (S : ℝ → Set ℂ) := {p : unitInterval × ℂ | p.2 ∈ S p.1}

/-- The spectral graph is the union of the compact family of slices {t} × S(t). -/
private theorem compact_graph {S : ℝ → Set ℂ} (hc : IsHausdorffContinuousOn S)
    (hs : ∀ t ∈ I₀, IsCompact (S t)) : IsCompact (sheetGraph S) := by
  let K (t : unitInterval) : TopologicalSpace.Compacts ℂ := ⟨S t, hs t t.2⟩
  have continuousK : Continuous K := continuous_iff_continuousAt.mpr fun t ↦ by
    apply (nhds_basis_uniformity
      (Metric.uniformity_basis_dist (α := ℂ)).uniformity_compacts).tendsto_right_iff.mpr
    intro r hr
    have near := hc t t.2 r hr
    rw [nhdsWithin_eq_map_subtype_coe t.2, eventually_map] at near
    filter_upwards [near] with u hu
    exact ⟨fun _ ↦ hu.1 _, fun x hx ↦ (hu.2 x hx).imp fun z hz ↦
      ⟨hz.1, show dist z x < r from (dist_comm x z) ▸ hz.2⟩⟩
  let slice (t : unitInterval) := ({t} : TopologicalSpace.Compacts unitInterval) ×ˢ K t
  have cont : Continuous slice :=
    (TopologicalSpace.Compacts.lipschitz_prod (α := unitInterval) (β := ℂ)).continuous.comp
    (TopologicalSpace.Compacts.isometry_singleton.continuous.prodMk continuousK)
  convert TopologicalSpace.Compacts.isCompact_biUnion_coe_of_isCompact
    (isCompact_range cont) using 1
  ext p
  rw [biUnion_range]
  change p.2 ∈ S p.1 ↔ p ∈ ⋃ t : unitInterval, ({t} : Set unitInterval) ×ˢ S t
  simp only [mem_iUnion, mem_prod, mem_singleton_iff, exists_eq_left']

end SpectralPartition

section Propagator

open MeasureTheory
variable {A : Type*} [CStarAlgebra A]

/-- A norm-continuous generator has a solution on the closed time interval,
with one-sided derivatives at both endpoints. -/
theorem exists_evolution_unit_interval (H : ℝ → A) (hH : ContinuousOn H I₀) :
    ∃ U : ℝ → A, U 0 = 1 ∧ ∀ s ∈ I₀, HasDerivWithinAt U (-I • (H s * U s)) I₀ s := by
  obtain ⟨V, start, ode, _⟩ := polynomial_solution (fun _ t ↦ H (t + 1/2)) 1 (fun _ ↦
    hH.comp (continuous_id.add continuous_const).continuousOn
      (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)) 1
  refine ⟨fun s ↦ V (s-1/2), by simpa only [zero_sub, neg_div] using start, fun s hs ↦ ?_⟩
  simpa using ((ode (s-1/2) ⟨by linarith [hs.1], by linarith [hs.2]⟩).comp_sub_const
    s (1/2)).hasDerivWithinAt

/-- A constant Hamiltonian generates exp(−i(t−a)H) starting at a. -/
theorem isEvolution_const (H : A) (a b : ℝ) :
    IsEvolution (fun _ ↦ H) (fun t ↦ evol H (t - a)) a b := by
  refine ⟨by simp [evol_zero], fun t _ ↦ ?_⟩
  simpa only [smul_mul_assoc] using
    ((hasDerivAt_evol H (t - a)).comp_sub_const t a).hasDerivWithinAt

end Propagator

variable {M : Type*} [CStarAlgebra M]

/-- Restart an evolution at the left endpoint of a subinterval. -/
theorem IsUnitaryPath.segment {G U : ℝ → M} {a b T : ℝ} (path : IsUnitaryPath G U 0 T)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    IsUnitaryPath G (fun t ↦ evolutionBetween U t a) a b := by
  simpa only [deriv_id, id_eq, one_smul] using path.reparam (f := id)
    (fun t ↦ (hasDerivAt_id t).differentiableAt) (Icc_subset_Icc ha hb) hab

/-- The first sample is the rightmost factor of the product. -/
theorem product_eq_interiorProduct_mul (W : ℝ → M) {T : ℕ} (ht : 0 < T) :
    product W T = interiorProduct W T * W 0 := by
  have split (j : ℕ) (f : ℕ → M) : orderedProd (j+1) (fun i ↦ f i) =
      orderedProd j (fun i ↦ f (i.val+1)) * f 0 := by
    induction j with
    | zero => simp [orderedProd]
    | succ j ih => change _ * _ = (_ * _) * _; rw [mul_assoc]; exact congrArg (f (j+1) * ·) ih
  cases T with
  | zero => omega
  | succ T =>
    simpa [product, interiorProduct] using
      split T (fun n ↦ W ((n : ℝ) / (T+1 : ℕ)))

end ContinuousEvolutions

end
