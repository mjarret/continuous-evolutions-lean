/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Adiabatic.Recursion
public import ContinuousEvolutions.Matching

/-!
# Nenciu's theorem for a smooth family of bounded Hamiltonians

The parameter z is 1/T. The coefficient equations cancel all but the last derivative
in the defect of the partial sum. Differentiating the spectral projection equations
bounds the defect of the projection itself by that of the sum.
-/

@[expose] public noncomputable section
namespace ContinuousEvolutions.Superadiabatic
open Set
open Complex (I)
open scoped ContDiff
local notation "I₀" => Icc (0 : ℝ) 1
variable {A : Type*} [CStarAlgebra A] {b : ℝ} {G P Q Y : ℝ × ℝ → A}

/-- Nenciu (2.45) retains the coefficients through degree k. -/
def partialSum (G P : ℝ × ℝ → A) (k : ℕ) (x : ℝ × ℝ) :=
  ∑ n ∈ Finset.range (k + 1), x.1 ^ n • entry G P n x

/-- At zero the partial sum reduces to the initial spectral projection. -/
lemma partialSum_zero (G P : ℝ × ℝ → A) (k : ℕ) (s : ℝ) :
    partialSum G P k (0, s) = P (0, s) := by
  simp only [partialSum, Finset.sum_range_succ', zero_pow (Nat.succ_ne_zero _),
    zero_smul, Finset.sum_const_zero, zero_add, pow_zero, one_smul]
  rw [entry, coefficient]

/-- The defect in the equation i z Q′ = [G,Q]. -/
def defect (G Q : ℝ × ℝ → A) (x : ℝ × ℝ) :=
  I • (x.1 • timeDeriv Q x) - adjointMap (G x) (Q x)

/-- A smooth family on the rectangle is differentiable in scaled time at fixed parameter,
with one-sided derivatives at the ends. -/
private lemma time_derivative (sm : ContDiffOn ℝ ∞ Q (rectangle b))
    {x : ℝ × ℝ} (hx : x ∈ rectangle b) :
    HasDerivWithinAt (fun t ↦ Q (x.1, t)) (timeDeriv Q x) I₀ x.2 :=
  ((smooth_slice sm hx.1).differentiableOn (by simp) _ hx.2).hasDerivWithinAt

/-- The defect of the partial sum through order k is i zᵏ⁺¹ times the time derivative of the
coefficient of order k. -/
private lemma defect_partialSum (h : IsRegular G P b) (k : ℕ) {x : ℝ × ℝ}
    (hx : x ∈ rectangle b) :
    defect G (partialSum G P k) x = I • (x.1 ^ (k + 1) • timeDeriv (entry G P k) x) := by
  let E := entry G P
  have d : timeDeriv (partialSum G P k) x =
      ∑ n ∈ Finset.range (k + 1), x.1 ^ n • timeDeriv (E n) x :=
    (HasDerivWithinAt.fun_sum (A := fun n t ↦ x.1 ^ n • E n (x.1, t))
      (fun n _ ↦ (time_derivative (h.smooth_entry n) hx).const_smul (x.1 ^ n))).derivWithin
        (uniqueDiffOn_Icc zero_lt_one _ hx.2)
  have base : adjointMap (G x) (E 0 x) = 0 := by
    rw [adjointMap_apply, show E 0 x = P x by simp only [E, entry, coefficient],
      (h.spec x hx).comm.eq, sub_self]
  have comm (n) : adjointMap (G x) (E (n + 1) x) = I • timeDeriv (E n) x :=
    h.commutator n hx
  rw [defect, d, partialSum, map_sum]
  change _ - ∑ n ∈ Finset.range (k + 1), adjointMap (G x) (x.1 ^ n • E n x) = _
  rw [Finset.sum_range_succ' (fun n ↦ adjointMap (G x) (x.1 ^ n • E n x)),
    Finset.sum_range_succ]
  simp only [ContinuousLinearMap.map_smul_of_tower, base, comm, smul_zero, add_zero,
    smul_add, Finset.smul_sum, smul_smul (x.1), ← pow_succ', smul_comm I (_ ^ _ : ℝ)]
  abel

/-- The defect satisfies the product rule. -/
private lemma defect_mul (G : ℝ × ℝ → A) (sy : ContDiffOn ℝ ∞ Y (rectangle b))
    (sq : ContDiffOn ℝ ∞ Q (rectangle b)) {x : ℝ × ℝ} (hx : x ∈ rectangle b) :
    defect G (Y * Q) x = defect G Y x * Q x + Y x * defect G Q x := by
  have d : timeDeriv (Y * Q) x = timeDeriv Y x * Q x + Y x * timeDeriv Q x :=
    ((time_derivative sy hx).mul (time_derivative sq hx)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one _ hx.2)
  simp only [defect, d, Pi.mul_apply, adjointMap_apply, smul_add, sub_mul, mul_sub,
    smul_mul_assoc, mul_smul_comm, mul_assoc]
  abel

/-- Two families that agree on the rectangle have the same defect there. -/
private lemma defect_congr (G : ℝ × ℝ → A) (eq : EqOn Y Q (rectangle b))
    {x : ℝ × ℝ} (hx : x ∈ rectangle b) : defect G Y x = defect G Q x := by
  have h : EqOn (fun t ↦ Y (x.1, t)) (fun t ↦ Q (x.1, t)) I₀ := fun t ht ↦
    eq (show (x.1, t) ∈ rectangle b from ⟨hx.1, ht⟩)
  rw [defect, defect, eq hx, timeDeriv, timeDeriv, derivWithin_congr h (h hx.2)]

/-- If Q is the spectral projection of Y throughout the rectangle, the norm of its defect is at most
that of the defect of Y times the norm of the contour integral in Nenciu’s (2.3). -/
private lemma defect_projection (G : ℝ × ℝ → A) (sy : ContDiffOn ℝ ∞ Y (rectangle b))
    (sq : ContDiffOn ℝ ∞ Q (rectangle b)) (spec : ∀ x ∈ rectangle b, IsSpectral (Y x) (Q x))
    {x : ℝ × ℝ} (hx : x ∈ rectangle b) :
    ‖defect G Q x‖ ≤ ‖nenciuIntegral (Y x) (Q x)‖ * ‖defect G Y x‖ := by
  have idem : EqOn (Q * Q) Q (rectangle b) := fun _ ht ↦ (spec _ ht).proj.1
  have com : EqOn (Y * Q) (Q * Y) (rectangle b) := fun _ ht ↦ (spec _ ht).comm
  have id := defect_congr G idem hx
  have eq := defect_congr G com hx
  rw [defect_mul G sq sq hx, add_comm] at id
  rw [defect_mul G sy sq hx, defect_mul G sq sy hx] at eq
  -- The defect is off-diagonal, so its commutator with Q determines it.
  obtain ⟨X, comm, tw⟩ := (spec x hx).nenciuIntegral_spec (defect G Y x)
  have same : adjointMap (Q x) X = adjointMap (Q x) (defect G Q x) := by
    rw [← sub_eq_zero, ← map_sub]
    apply (spec x hx).central
    rw [map_sub, comm, sub_eq_zero, adjointMap_apply, adjointMap_apply]
    symm
    rw [sub_eq_sub_iff_add_eq_add, add_comm, eq, add_comm]
  have p := (spec x hx).proj
  have zero := congrArg (Q x * ·) id
  beta_reduce at zero
  rw [mul_add, ← mul_assoc, p.1.eq, add_eq_left] at zero
  let Z := nenciuIntegral (Y x) (Q x) (defect G Y x)
  have solve : defect G Q x = adjointMap (Q x) Z := by
    unfold Z
    rw [tw, same, adjointMap_apply, adjointMap_apply, mul_sub, sub_mul,
      ← mul_assoc, p.1.eq, mul_assoc, mul_assoc, p.1.eq, zero]
    simpa using id.symm
  rw [solve, adjointMap_apply, norm_sub_rev]
  apply le_trans _ ((nenciuIntegral (Y x) (Q x)).le_opNorm _)
  simpa using transfer_of_comparison (X := Z) (Y := 0) p p

/-- Nenciu (1993), Theorem 1(a) and §4(b), for bounded Hamiltonians.
The Hamiltonian G and its isolated spectral projection P vary smoothly on a compact
parameter rectangle, so the derivatives and contour integrals are uniformly bounded.
For small z, the spectral projection of the sum through order k near 1 is smooth,
agrees with P at zero, and has defect at most C z^(k+1), including at both ends. -/
theorem exists_superadiabatic_projection [Nontrivial A] (h : IsRegular G P b) (k : ℕ) :
    ∃ a ∈ Ioc 0 b, ∃ Q : ℝ × ℝ → A, ContDiffOn ℝ ∞ Q (rectangle a) ∧
      (∀ x ∈ rectangle a, IsSpectral (partialSum G P k x) (Q x)) ∧
      (∀ s ∈ I₀, Q (0, s) = P (0, s)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x ∈ rectangle a, ‖defect G Q x‖ ≤ C * x.1 ^ (k + 1) := by
  let Y := partialSum G P k
  have sy : ContDiffOn ℝ ∞ Y (rectangle b) :=
    ContDiffOn.sum fun n _ ↦ (contDiffOn_fst.pow n).smul (h.smooth_entry n)
  have herm (x) (hx : x ∈ rectangle b) : IsHamiltonian (Y x) :=
    isSelfAdjoint_sum _ fun n _ ↦ (IsSelfAdjoint.all _).smul (h.hermitian n x hx)
  have base (s : ℝ) : Y (0, s) = P (0, s) := partialSum_zero G P k s
  have proj (s) (hs : s ∈ I₀) : IsStarProjection (Y (0, s)) := by
    rw [base]
    exact (h.spec _ ⟨⟨le_rfl, h.pos.le⟩, hs⟩).proj
  have fixed : IsHausdorffContinuousOn (fun _ ↦ {(1 : ℂ)}) := by
    intro _ _ ε he
    exact Filter.Eventually.of_forall fun _ ↦ by simp [he]
  have gap (s) (hs : s ∈ I₀) : ∀ z ∈ spectrum ℂ (Y (0, s)) \ {(1 : ℂ)},
      ∀ w ∈ ({1} : Set ℂ), 1 ≤ dist z w := by
    rintro z ⟨hz, out⟩ w rflw
    have mem := (proj s hs).1.spectrum_subset ℂ hz
    simp only [mem_insert_iff, mem_singleton_iff] at mem out rflw
    rw [mem.resolve_right out, rflw]
    simp
  obtain ⟨a, ha, Q, sq, spec, init⟩ := spectral_family h.pos sy herm one_pos fixed gap
  have sub : rectangle a ⊆ rectangle b := prod_mono (Icc_subset_Icc_right ha.2) Subset.rfl
  refine ⟨a, ha, Q, sq, spec, fun s hs ↦ ?_, ?_⟩
  · rw [init s hs, ← base s]
    refine Eq.trans ?_ (cfc_id ℂ _ (proj s hs).isStarNormal)
    apply cfc_congr
    intro z hz
    rcases (proj s hs).1.spectrum_subset ℂ hz with rfl | hz
    · simp
    rw [mem_singleton_iff.mp hz]
    simp
  -- Compactness bounds the contour integral and the last derivative.
  have integral : ContinuousOn (fun x ↦ nenciuIntegral (Y x) (Q x)) (rectangle a) := fun x hx ↦
    (spec x hx).smooth_nenciuIntegral.continuousAt.comp_continuousWithinAt
      (f := fun y ↦ (Y y, Q y))
      (((sy.mono sub).continuousOn x hx).prodMk (sq.continuousOn x hx))
  have cd := (smooth_timeDeriv h.pos (h.smooth_entry k)).continuousOn.mono sub
  obtain ⟨C, bound⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (integral.norm.mul cd.norm)
  refine ⟨max 1 C, by positivity, fun x hx ↦ ?_⟩
  apply (defect_projection G (sy.mono sub) sq spec hx).trans
  rw [defect_partialSum h k (sub hx), norm_smul, Complex.norm_I, one_mul, norm_smul,
    Real.norm_of_nonneg (pow_nonneg hx.1.1 _), mul_left_comm, mul_comm (x.1 ^ _)]
  exact mul_le_mul_of_nonneg_right
    (((le_abs_self _).trans (bound x hx)).trans (le_max_right ..)) (pow_nonneg hx.1.1 _)

end ContinuousEvolutions.Superadiabatic
end
