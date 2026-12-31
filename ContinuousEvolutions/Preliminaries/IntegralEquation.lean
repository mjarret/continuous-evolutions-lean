/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Preliminaries.Propagator

/-!
# The differential and integral equations for unitary evolutions
-/

@[expose] public noncomputable section
open Complex Set MeasureTheory
open scoped Topology
namespace ContinuousEvolutions
variable {A : Type*} [CStarAlgebra A]

/-- A unitary path with continuous generator satisfies the integral equation. -/
theorem IsUnitaryPath.integral {H U : ℝ → A} {a b t : ℝ} (h : IsUnitaryPath H U a b)
    (hc : ContinuousOn H (Icc a b)) (ht : t ∈ Icc a b) :
    U t = 1 - I • ∫ u in a..t, H u * U u := by
  obtain ⟨cu, start, -, hd⟩ := h
  have sub := Icc_subset_Icc (le_refl a) ht.2
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun u ↦ -I • (H u * U u)) ht.1 (cu.mono sub)
    (fun u hu ↦ (hd u (sub (Ioo_subset_Icc_self hu))).hasDerivAt
      (Icc_mem_nhds hu.1 (hu.2.trans_le ht.2)))
    ((((hc.mul cu).const_smul (-I)).mono sub).intervalIntegrable_of_Icc ht.1)
  rw [intervalIntegral.integral_smul, neg_smul, start] at ft
  rw [sub_eq_add_neg, ft, add_comm, sub_add_cancel]

/-- The zeroth term of the correction sequence is the original Hamiltonian. -/
theorem corrections_zero (H : ℝ → A) : corrections H 0 = H := by
  rw [corrections]

end ContinuousEvolutions
