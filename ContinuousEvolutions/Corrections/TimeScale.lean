/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Matching

/-!
# The time scale of a Hamiltonian
-/

@[expose] public noncomputable section
namespace ContinuousEvolutions
open Set
local notation "I₀" => Icc (0 : ℝ) 1

namespace GevreyBounds
variable {A : Type*} [CStarAlgebra A] {H : ℝ → A}

/-- The sinc and its inverse fix the identity, so κ is at least one. -/
theorem one_le [Nontrivial A] (na : HasInverseAverage H) {κ : ℝ}
    (inv : IsInverseSincBound H κ) : 1 ≤ κ := by
  have fix : sincAd (H 0) 1 = 1 := by
    rw [sincAd_eq_cellAvg, cellAvg]
    simp only [conjH, mul_one, ← evol_add, neg_add_cancel, evol_zero]
    norm_num
  have unit := na.nonAliased 0 ⟨le_rfl, zero_le_one⟩
  have iden := ((solve_average unit 1 1).mp fix).symm
  have h := (Ring.inverse (sincAd (H 0))).le_opNorm (1 : A)
  rw [iden, CStarRing.norm_one, mul_one] at h
  exact h.trans (inv 0 ⟨le_rfl, zero_le_one⟩)

end GevreyBounds

variable {A : Type*} [CStarAlgebra A] {H : ℝ → A} {K : ℕ} {κ T₀ : ℝ}

/-- The supremum norm of a derivative is nonnegative. -/
theorem derivativeNorm_nonneg (H : ℝ → A) (j : ℕ) : 0 ≤ derivativeNorm H j :=
  Real.sSup_nonneg (forall_mem_image.mpr fun _ _ ↦ norm_nonneg _)

/-- A constant family has its own norm at order zero and zero at every higher order. -/
theorem derivativeNorm_const {c : A} (hc : EqOn H (fun _ ↦ c) I₀) (j : ℕ) :
    derivativeNorm H j = ‖if j = 0 then c else 0‖ := by
  have e : EqOn (fun s ↦ ‖derivOrder j H s‖) (fun _ ↦ ‖if j = 0 then c else 0‖) I₀ := by
    intro s hs
    simp only [derivOrder, iteratedDerivWithin_congr hc hs, iteratedDerivWithin_const]
  rw [derivativeNorm, supNorm, e.image_eq, (nonempty_Icc.mpr zero_le_one).image_const,
    csSup_singleton]

/-- If a family of class C^K with K ≥ 2 is not constant on [0,1], the supremum norm of its first
derivative is positive. -/
private theorem derivativeNorm_one_pos (sm : ContDiffOn ℝ K H I₀) (hK : 2 ≤ K)
    (hc : ¬ IsConstantFamily H) : 0 < derivativeNorm H 1 := by
  by_contra! hn
  have h : ContDiffOn ℝ 1 H I₀ := sm.of_le (by exact_mod_cast (show 1 ≤ K by omega))
  have zero (s : ℝ) (hs : s ∈ I₀) : ‖derivWithin H I₀ s‖ ≤ 0 := by
    rw [← iteratedDerivWithin_one]
    exact (le_derivativeNorm (n := 1) (by simpa using h) hs).trans hn
  apply hc
  intro s hs
  have e := Convex.norm_image_sub_le_of_norm_derivWithin_le (h.differentiableOn one_ne_zero)
    zero (convex_Icc (0 : ℝ) 1) (show 0 ∈ I₀ by simp) hs
  simpa [sub_eq_zero] using e

/-- For a nonconstant family of class C^K with K ≥ 2 and κ > 0, the weighted derivative sum is
strictly decreasing in T₀ > 0 and equals 1/(5κ) at some positive T₀. -/
private theorem scaleSum_strictAntiOn_exists (sm : ContDiffOn ℝ K H I₀) (hK : 2 ≤ K) (hk : 0 < κ)
    (hc : ¬ IsConstantFamily H) :
    StrictAntiOn (scaleSum H K κ) (Ioi 0) ∧ ∃ t > 0, scaleSum H K κ t = 1 / (5 * κ) := by
  have hp : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  let a (j : ℕ) := 5 * κ * ((2 * κ * K) ^ j / j.factorial * derivativeNorm H j)
  have nn (j : ℕ) : 0 ≤ a j := by
    have := derivativeNorm_nonneg H j
    unfold a
    positivity
  have nz : ¬ ∀ j ∈ Finset.Icc 1 K, a j = 0 := by
    intro z
    have := derivativeNorm_one_pos sm hK hc
    exact (show 0 < a 1 by unfold a; positivity).ne' (z 1 (by simp; omega))
  have eq (t : ℝ) : (∑ j ∈ Finset.Icc 1 K, a j * t⁻¹ ^ j) = 5 * κ * scaleSum H K κ t := by
    rw [scaleSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [div_eq_mul_inv (2 * κ * K) t, mul_pow]
    unfold a
    ring
  obtain ⟨dec, t, ht, he⟩ := inverse_power_sum_crossing K a nn nz
  refine ⟨fun x hx y hy lt ↦ ?_, t, ht, ?_⟩
  · have e := dec hx hy lt
    simp only [eq] at e
    exact lt_of_mul_lt_mul_left e (by positivity)
  · simp only [eq] at he
    exact (eq_div_iff (by positivity)).mpr ((mul_comm ..).trans he)

/-- Every non-aliased family has a unique time scale. -/
theorem existsUnique_timeScale (na : HasInverseAverage H) (sm : ContDiffOn ℝ K H I₀) (hK : 2 ≤ K)
    (inv : IsInverseSincBound H κ) : ∃! T₀, IsTimeScale H K κ T₀ := by
  by_cases hc : IsConstantFamily H
  · exact ⟨0, Or.inl ⟨hc, rfl⟩, fun t ht ↦ ht.elim And.right fun h ↦ (h.1 hc).elim⟩
  haveI : Nontrivial A := not_subsingleton_iff_nontrivial.mp fun h ↦ hc fun _ _ ↦ h.elim ..
  have hk := zero_lt_one.trans_le (GevreyBounds.one_le na inv)
  obtain ⟨dec, t, ht, he⟩ := scaleSum_strictAntiOn_exists sm hK hk hc
  refine ⟨t, Or.inr ⟨hc, ht, he⟩, fun u hu ↦ ?_⟩
  rcases hu with ⟨h, _⟩ | ⟨_, hp, eq⟩
  · exact (hc h).elim
  exact dec.injOn hp ht (eq.trans he.symm)

/-- **Definition 4.1**. There is a unique time scale. It is zero for a constant family. -/
theorem timeScale_spec {K : ℕ} {H : ℝ → A} {κ : ℝ}
    (hK : 2 ≤ K) (herm : IsTimeDependentHamiltonian H)
    (sm : ContDiffOn ℝ K H I₀) (spec : IsNonAliasedFamily H)
    (inv : IsInverseSincBound H κ) :
    IsTimeScale H K κ (timeScale H K κ) ∧
      ∀ t, IsTimeScale H K κ t → t = timeScale H K κ := by
  have h := existsUnique_timeScale (has_inverse herm spec) sm hK inv
  have sol : IsTimeScale H K κ (timeScale H K κ) := by
    rw [timeScale, dif_pos h.exists]
    exact h.exists.choose_spec
  exact ⟨sol, fun _ ht ↦ h.unique ht sol⟩

end ContinuousEvolutions
end
