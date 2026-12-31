/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Preliminaries.Exponential

/-!
# Unitary paths and the Duhamel bound
-/

@[expose] public noncomputable section
open Complex Set
namespace ContinuousEvolutions
variable {A : Type*} [CStarAlgebra A]

section
open MeasureTheory NormedSpace

/-- Reparametrizing the interval multiplies the generator by the derivative. -/
theorem IsUnitaryPath.reparam {H U : ℝ → A} {a b l r : ℝ}
    (h : IsUnitaryPath H U a b) {f : ℝ → ℝ}
    (df : Differentiable ℝ f) (inside : MapsTo f (Icc l r) (Icc a b)) (hl : l ≤ r) :
    IsUnitaryPath (fun t ↦ deriv f t • H (f t)) (fun t ↦ U (f t) * star (U (f l))) l r := by
  obtain ⟨hc, _, hu, hd⟩ := h
  have left := hu _ (inside (left_mem_Icc.mpr hl))
  refine ⟨(hc.comp df.continuous.continuousOn inside).mul continuousOn_const,
    Unitary.mul_star_self_of_mem left,
    fun t ht ↦ mul_mem (hu _ (inside ht)) (Unitary.star_mem left),
    fun t ht ↦ ?_⟩
  simpa only [Function.comp_def, smul_mul_assoc, mul_assoc, smul_comm (deriv f t) (-I)] using
    ((hd _ (inside ht)).scomp t (df t).hasDerivAt.hasDerivWithinAt inside).mul_const
      (star (U (f l)))

/-- For two evolutions of the same Hamiltonian, U†V solves X′ = 0 with X(a) = 1. -/
theorem IsEvolution.star_mul_eq_one {H U V : ℝ → A} {a b : ℝ}
    (hU : IsEvolution H U a b) (hV : IsEvolution H V a b)
    (herm : IsHamiltonianOn H (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    star (U t) * V t = 1 := by
  have d (u : ℝ) (hu : u ∈ Icc a b) :
      HasDerivWithinAt (fun x ↦ star (U x) * V x) 0 (Icc a b) u := by
    simpa [star_smul, (herm u hu).star_eq, mul_assoc] using
      (hU.2 u hu).star.fun_mul (hV.2 u hu)
  simpa only [hU.1, hV.1, star_one, one_mul] using
    constant_of_has_deriv_right_zero (fun u hu ↦ (d u hu).continuousWithinAt)
      (fun u hu ↦ (d u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hu)) t ht

/-- **Section 2**. A Hermitian generator gives a unitary evolution. -/
theorem IsEvolution.unitary_path {H U : ℝ → A} {a b : ℝ} (hU : IsEvolution H U a b)
    (herm : IsHamiltonianOn H (Icc a b)) : IsUnitaryPath H U a b := by
  have hc : ContinuousOn U (Icc a b) := fun t ht ↦ (hU.2 t ht).continuousWithinAt
  refine ⟨hc, hU.1, ?_, hU.2⟩
  -- The path of isometries starts at 1. Invertibility is open and unitarity is closed.
  intro t ht
  by_contra h
  obtain ⟨_, ⟨u, hu, rfl⟩, hunit, hbad⟩ := (isPreconnected_Icc.image U hc)
    {x | IsUnit x} (unitary A : Set A)ᶜ Units.isOpen isClosed_unitary.isOpen_compl
    (fun x _ ↦ (Classical.em (x ∈ unitary A)).imp_left fun hx ↦ Unitary.isUnit_coe (U := ⟨x, hx⟩))
    ⟨1, ⟨a, left_mem_Icc.mpr (ht.1.trans ht.2), hU.1⟩, isUnit_one⟩ ⟨U t, ⟨t, ht, rfl⟩, h⟩
  exact hbad (IsUnit.mem_unitary_of_star_mul_self hunit (hU.star_mul_eq_one hU herm hu))

/-- Unitary factors on either side preserve the norm. -/
theorem norm_sandwich {u v : A} (hu : u ∈ unitary A) (hv : v ∈ unitary A) (X : A) :
    ‖u * X * v‖ = ‖X‖ :=
  (CStarRing.norm_mul_mem_unitary _ hv).trans (CStarRing.norm_mem_unitary_mul _ hu)

/-- Between the times a and b the generators H and G differ in norm by at most k. -/
abbrev DifferBy (H G : ℝ → A) (k : ℝ → ℝ) (a b : ℝ) : Prop := ∀ t ∈ Ioo a b, ‖H t - G t‖ ≤ k t

/-- Integrate any scalar majorant of the generator difference. -/
theorem duhamel {H G U V : ℝ → A} {a b : ℝ} {k : ℝ → ℝ}
    (hab : a ≤ b) (hi : IntervalIntegrable k volume a b)
    (hU : IsUnitaryPath H U a b) (hV : IsUnitaryPath G V a b)
    (bound : DifferBy H G k a b := by intros; exact le_rfl) :
    ‖U b - V b‖ ≤ ∫ t in a..b, k t := by
  obtain ⟨hUc, hUa, hu, hdU⟩ := hU
  obtain ⟨hVc, hVa, hv, hdV⟩ := hV
  let W (t : ℝ) := star (U t) * V t
  have cancel t (ht : t ∈ Icc a b) : U t * W t = V t :=
    (Unitary.toUnits ⟨U t, hu t ht⟩).mul_inv_cancel_left (V t)
  have hd t (ht : t ∈ Ioo a b) :
      DifferentiableAt ℝ W t ∧ ‖deriv W t‖ ≤ k t := by
    have mem := Ioo_subset_Icc_self ht
    have nh := Icc_mem_nhds ht.1 ht.2
    have dU := (hdU t mem).hasDerivAt nh
    have dV := (hdV t mem).hasDerivAt nh
    have dw : DifferentiableAt ℝ W t := (dU.star.mul dV).differentiableAt
    have agree : U * W =ᶠ[nhds t] V := Filter.eventually_of_mem nh cancel
    have e := (dU.mul dw.hasDerivAt).unique (dV.congr_of_eventuallyEq agree)
    rw [smul_mul_assoc, mul_assoc, cancel t mem] at e
    rw [← CStarRing.norm_mem_unitary_mul _ (hu t mem), eq_sub_of_add_eq' e, ← smul_sub, ← sub_mul,
      norm_smul, norm_neg, Complex.norm_I, one_mul,
      CStarRing.norm_mul_mem_unitary _ (hv t mem), norm_sub_rev]
    exact ⟨dw, bound t ht⟩
  have hb := hu b ⟨hab, le_rfl⟩
  rw [← CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hb), mul_sub,
    Unitary.star_mul_self_of_mem hb, norm_sub_rev, ← show W a = 1 by simp [W, hUa, hVa]]
  exact norm_sub_le_integral_of_norm_deriv_le_of_le (f := W) hab (hUc.star.mul hVc)
    (fun t ht ↦ (hd t ht).1.differentiableWithinAt)
    (Filter.Eventually.of_forall fun t ht ↦ (hd t ht).2) hi

end

end ContinuousEvolutions
end
