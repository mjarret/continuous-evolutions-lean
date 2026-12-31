/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Preliminaries.Exponential
public import ContinuousEvolutions.Preliminaries.Paths
public import ContinuousEvolutions.Preliminaries.Series
public import ContinuousEvolutions.Preliminaries.IntegralEquation
public import ContinuousEvolutions.Preliminaries.Products
public import ContinuousEvolutions.Preliminaries.Propagator

/-!
# Evolutions and samples

A continuous Hamiltonian generates a unique unitary evolution. On a unit of time
a constant Hamiltonian generates the corresponding sample.
-/

public section
namespace ContinuousEvolutions

open Set Complex
variable {A : Type*} [CStarAlgebra A] {a b : ℝ} {H U V : ℝ → A}

/-- **Definition 2.1**. A continuous generator has a solution on the closed interval,
with one-sided derivatives at both ends. -/
theorem exists_evolution (hc : ContinuousOn H (Icc a b)) :
    ∃ U, IsEvolution H U a b := by
  by_cases h : a < b
  · let d := b - a
    have hd : 0 < d := sub_pos.mpr h
    let f (s : ℝ) := a + d * s
    have maps : MapsTo f (Icc 0 1) (Icc a b) := by
      intro s hs
      exact ⟨le_add_of_nonneg_right (mul_nonneg hd.le hs.1),
        by unfold f; linarith [mul_le_of_le_one_right hd.le hs.2, show d = b - a from rfl]⟩
    obtain ⟨W, start, ode⟩ := exists_evolution_unit_interval
      (fun s ↦ d • H (f s)) ((hc.comp (by unfold f; fun_prop) maps).const_smul d)
    refine ⟨fun t ↦ W ((t - a) / d), by simp [start], fun t ht ↦ ?_⟩
    have back : MapsTo (fun t ↦ (t - a) / d) (Icc a b) (Icc 0 1) :=
      fun u hu ↦ ⟨div_nonneg (sub_nonneg.mpr hu.1) hd.le,
        (div_le_one hd).mpr (by unfold d; linarith [hu.2])⟩
    have e := (ode _ (back ht)).scomp t
      (((hasDerivAt_id t).sub_const a).div_const d).hasDerivWithinAt back
    have eq : f ((t - a) / d) = t := by unfold f; rw [mul_div_cancel₀ _ hd.ne']; ring
    simpa only [Function.comp_def, id_eq, eq, smul_mul_assoc, one_div,
      smul_comm d⁻¹ (-I), smul_smul, inv_mul_cancel₀ hd.ne', one_smul] using e
  refine ⟨fun t ↦ evol (H a) (t - a), by simp [evol_zero], fun t ht ↦ ?_⟩
  have e : t = a := le_antisymm (ht.2.trans (le_of_not_gt h)) ht.1
  subst t
  simpa only [smul_mul_assoc] using
    ((hasDerivAt_evol (H a) (a - a)).comp_sub_const a a).hasDerivWithinAt

/-- The chosen evolution solves the initial value problem. -/
theorem isEvolution_evolution (hc : ContinuousOn H (Icc a b)) :
    IsEvolution H (evolution H a b) a b := by
  rw [evolution, dif_pos (exists_evolution hc)]
  exact (exists_evolution hc).choose_spec

/-- **Definition 2.1**. Two evolutions of the same Hamiltonian agree throughout [a,b]. -/
theorem IsEvolution.unique (hU : IsEvolution H U a b) (hV : IsEvolution H V a b)
    (herm : IsHamiltonianOn H (Icc a b)) : EqOn U V (Icc a b) := by
  intro t ht
  have unit := (hU.unitary_path herm).2.2.1 t ht
  calc
    U t = U t * (star (U t) * V t) := by rw [hU.star_mul_eq_one hV herm ht, mul_one]
    _ = V t := by rw [← mul_assoc, Unitary.mul_star_self_of_mem unit, one_mul]

/-- **Definition 2.1 (ii)**. The evolution from t₀ to t₁ uses the inverse at t₀. -/
theorem IsEvolution.between_eq_mul_inverse (h : IsEvolution H U a b)
    (herm : IsHamiltonianOn H (Icc a b)) {t₀ : ℝ} (ht : t₀ ∈ Icc a b) (t₁ : ℝ) :
    evolutionBetween U t₁ t₀ = U t₁ * Ring.inverse (U t₀) := by
  let u : unitary A := ⟨U t₀, (h.unitary_path herm).2.2.1 _ ht⟩
  exact congrArg (U t₁ * ·) (Ring.inverse_unit (Unitary.toUnits u)).symm

/-- **Definition 2.2**. A sample is the exponential of −i times the Hamiltonian. -/
theorem sample_eq_exp (H : ℝ → A) (s : ℝ) : sample H s = NormedSpace.exp (-I • H s) := by
  simp [sample, evol]

/-- **Section 2**. Each sample is the evolution of the constant Hamiltonian on its unit.
The product takes the units in time order, with the later factors on the left. -/
theorem product_eq_constant_evolutions (hH : IsTimeDependentHamiltonian H) (T : ℕ) :
    product (sample H) T = orderedProd T (fun j ↦
      evolution (fun _ ↦ H ((j.val : ℝ) / T)) j.val (j.val + 1) (j.val + 1)) := by
  refine congrArg (orderedProd T) (funext fun j ↦ ?_)
  let G := H ((j.val : ℝ) / T)
  have herm : IsHamiltonian G := hH _ (UnitaryProducts.Paper.unit_sample_mem_le j.isLt.le)
  have h := isEvolution_const G j.val (j.val + 1)
  have e := h.unique (isEvolution_evolution continuousOn_const) (fun _ _ ↦ herm)
    (right_mem_Icc.mpr (by linarith))
  simpa only [add_sub_cancel_left] using e

end ContinuousEvolutions
