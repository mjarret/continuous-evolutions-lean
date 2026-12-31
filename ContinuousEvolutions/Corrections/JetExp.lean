/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Corrections.JetFrame
public import ContinuousEvolutions.Corrections.DysonMajorant

/-!
# Exponential bounds in the truncated norms
-/

@[expose] public noncomputable section
namespace ContinuousEvolutions.JetSeries
open Jet Real intervalIntegral
open Complex (I)

variable {S : JetScale} {A : Type*} [CStarAlgebra A] {G : A} {Δ : Jet S A} {a : ℝ}

/-- The rotation is conjugation by the evolution of the constant polynomial, times −i. -/
theorem rot_eq_conjH (G : A) (t : ℝ) (X : Jet S A) :
    rot S G t X = (-I) • conjH (mon S 0 G) X t := by
  apply Jet.ext
  intro p hp
  rw [coeff_rot _ _ _ hp, coeff_smul, conjH, conjH, evol_mon_zero, evol_mon_zero,
    coeff_mul_mon_zero, coeff_mon_zero_mul]

/-- Multiplication on the left by the constant evolution preserves each coefficient norm. -/
theorem normUpTo_evol_mon_zero_mul (hg : IsHamiltonian G) (n : ℕ) (t : ℝ) (X : Jet S A) :
    normUpTo n (evol (mon S 0 G) t * X) = normUpTo n X := by
  unfold normUpTo
  simp only [norm_eq, evol_mon_zero]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [coeff_trunc, coeff_trunc, coeff_mon_zero_mul]
  split
  · rw [CStarRing.norm_mem_unitary_mul _ (evol_mem_unitary hg t)]
  · rfl

/-- Multiplication on the right by the constant evolution preserves each coefficient norm. -/
private theorem normUpTo_mul_evol_mon_zero (hg : IsHamiltonian G) (n : ℕ) (t : ℝ) (X : Jet S A) :
    normUpTo n (X * evol (mon S 0 G) t) = normUpTo n X := by
  unfold normUpTo
  simp only [norm_eq, evol_mon_zero]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [coeff_trunc, coeff_trunc, coeff_mul_mon_zero]
  split
  · rw [CStarRing.norm_mul_mem_unitary _ (evol_mem_unitary hg t)]
  · rfl

/-- The inverse evolution has generator iH on the right. -/
theorem deriv_evol_neg (H : Jet S A) (t : ℝ) :
    HasDerivAt (fun s ↦ evol H (-s)) (evol H (-t) * (I • H)) t := by
  have h : HasDerivAt (evol H) (evol H (-t) * (-I • H)) (-t) :=
    ((hasDerivAt_exp_smul_const (𝕂 := ℂ) (-I • H) ((-t : ℝ) : ℂ)).scomp (-t)
      Complex.ofRealCLM.hasDerivAt).congr_deriv (one_smul ℂ _)
  simpa only [neg_smul, mul_neg, one_smul, neg_neg] using h.scomp t (hasDerivAt_neg t)

/-- In the relative evolution only the difference of the two generators remains. -/
private theorem deriv_relative (F H : Jet S A) (t : ℝ) :
    HasDerivAt (fun s ↦ evol F (-s) * evol H s - 1)
      (evol F (-t) * (-I • (H - F)) * evol H t) t := by
  apply (((deriv_evol_neg F t).mul (hasDerivAt_evol H t)).sub_const 1).congr_deriv
  rw [smul_sub, neg_smul, neg_smul]
  noncomm_ring

/-- The two relative exponentials solve the integral equations in the rotating frame. -/
theorem center_evol (G : A) (Δ : Jet S A) :
    ∃ W V, ToCenter (fun t ↦ rot S G t Δ) W ∧ FromCenter (fun t ↦ rot S G t Δ) V ∧
      (∀ t, 1 + W t = evol (mon S 0 G + Δ) (-t) * evol (mon S 0 G) t) ∧
      ∀ t, 1 + V t = evol (mon S 0 G) (-t) * evol (mon S 0 G + Δ) t := by
  let F := mon S 0 G
  let H := F + Δ
  let W t := evol H (-t) * evol F t - 1
  let V t := evol F (-t) * evol H t - 1
  have cw : Continuous W :=
    (((continuous_evol H).comp continuous_neg).mul (continuous_evol F)).sub continuous_const
  have cv : Continuous V :=
    (((continuous_evol F).comp continuous_neg).mul (continuous_evol H)).sub continuous_const
  have cc := continuous_rot (F := G) (fun _ ↦ Δ) continuous_const
  have hw (t) : 1 + W t = evol H (-t) * evol F t := by simp [W]
  have hv (t) : 1 + V t = evol F (-t) * evol H t := by simp [V]
  refine ⟨W, V, ⟨cw, fun t ↦ ?_⟩, ⟨cv, fun t ↦ ?_⟩, hw, hv⟩
  · have dw (s) : HasDerivAt W (-((1 + W s) * rot S G s Δ)) s := by
      apply (deriv_relative H F s).congr_deriv
      rw [hw, rot_eq_conjH, conjH, show F - H = -Δ by simp [H]]
      simp only [mul_smul_comm, smul_mul_assoc, ← mul_assoc, smul_neg, mul_neg, neg_mul]
      rw [mul_assoc (evol H (-s)) (evol F s), ← evol_add, add_neg_cancel, evol_zero, mul_one]
    rw [integral_eq_sub_of_hasDerivAt (fun s _ ↦ dw s)
      (((continuous_const.add cw).mul cc).neg.intervalIntegrable ..)]
    simp [W, evol_zero]
  · have dv (s) : HasDerivAt V (rot S G s Δ * (1 + V s)) s := by
      apply (deriv_relative F H s).congr_deriv
      rw [hv, rot_eq_conjH, conjH, show H - F = Δ by simp [H]]
      simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
      rw [← mul_assoc (evol F s), ← evol_add, add_neg_cancel, evol_zero, one_mul]
    rw [integral_eq_sub_of_hasDerivAt (fun s _ ↦ dv s)
      ((cc.mul (continuous_const.add cv)).intervalIntegrable ..)]
    simp [V, evol_zero]

/-- The relative evolutions differ from one by at most exp(a|t|) − 1. -/
private theorem relative_bounds (hg : IsHamiltonian G) (hΔ : ‖Δ‖ ≤ a) (t : ℝ) :
    ∃ W V : Jet S A, evol (mon S 0 G + Δ) (-t) = (1 + W) * evol (mon S 0 G) (-t) ∧
      evol (mon S 0 G + Δ) t = evol (mon S 0 G) t * (1 + V) ∧
      ‖W‖ ≤ exp (a * |t|) - 1 ∧ ‖V‖ ≤ exp (a * |t|) - 1 := by
  obtain ⟨W, V, hw, hv, left, right⟩ := center_evol G Δ
  have cc := continuous_rot (F := G) (fun _ ↦ Δ) continuous_const
  have hc (s) : ‖rot S G s Δ‖ ≤ a := by
    simpa only [normUpTo, trunc_top] using (normUpTo_rot hg S.k s Δ).le.trans
      ((normUpTo_le ..).trans hΔ)
  refine ⟨W t, V t, ?_, ?_, ?_, hv.bound cc hc t⟩
  · rw [left, mul_assoc, ← evol_add, add_neg_cancel, evol_zero, mul_one]
  · rw [right, ← mul_assoc, ← evol_add, add_neg_cancel, evol_zero, one_mul]
  have c : Continuous fun s ↦ -((1 + W s) * rot S G s Δ) :=
    ((continuous_const.add hw.1).mul cc).neg
  refine norm_change_le hw.1 (by rw [hw.2, integral_same]) (fun s ↦
    (c.integral_hasStrictDerivAt 0 s).hasDerivAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall hw.2)) (fun s ↦ ?_) t
  rw [norm_neg, add_mul, one_mul, add_comm, mul_comm a]
  exact (norm_add_le ..).trans (add_le_add
    ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (hc s) (norm_nonneg _))) (hc s))

/-- Left multiplication by the exponential costs at most exp(a|t|). -/
theorem normUpTo_evol_mul_le (hg : IsHamiltonian G) (hΔ : ‖Δ‖ ≤ a)
    (n : ℕ) (t : ℝ) (X : Jet S A) :
    normUpTo n (evol (mon S 0 G + Δ) t * X) ≤ exp (a * |t|) * normUpTo n X := by
  obtain ⟨_, V, _, eq, _, hv⟩ := relative_bounds hg hΔ t
  rw [eq, mul_assoc, normUpTo_evol_mon_zero_mul hg]
  exact norm_one_add_mul hv n X

/-- Right multiplication by the exponential costs at most exp(a|t|). -/
theorem normUpTo_mul_evol_le (hg : IsHamiltonian G) (hΔ : ‖Δ‖ ≤ a)
    (n : ℕ) (t : ℝ) (X : Jet S A) :
    normUpTo n (X * evol (mon S 0 G + Δ) t) ≤ exp (a * |t|) * normUpTo n X := by
  obtain ⟨_, V, _, eq, _, hv⟩ := relative_bounds hg hΔ t
  rw [eq, ← mul_assoc, mul_comm (exp _), ← normUpTo_mul_evol_mon_zero hg n t X]
  exact norm_mul_one_add hv n _

/-- Removing the two evolutions costs at most their joint exponential minus one. -/
private theorem norm_product_sub {U W : Jet S A} {a : ℝ}
    (hw : ‖W‖ ≤ exp a - 1) (hu : ‖U‖ ≤ exp a - 1) (n : ℕ) (Z : Jet S A) :
    normUpTo n ((1 + W) * Z * (1 + U) - Z) ≤ (exp (a + a) - 1) * normUpTo n Z := by
  have left := (normUpTo_mul_le n W Z).trans
    (mul_le_mul_of_nonneg_right ((normUpTo_le ..).trans hw) (norm_nonneg _))
  have right := (normUpTo_mul_le n ((1 + W) * Z) U).trans (mul_le_mul
    (norm_one_add_mul hw n Z) ((normUpTo_le ..).trans hu) (norm_nonneg _)
    (mul_nonneg (exp_pos _).le (norm_nonneg _)))
  rw [show (1 + W) * Z * (1 + U) - Z = W * Z + (1 + W) * Z * U by noncomm_ring, exp_add]
  linarith only [normUpTo_add_le n (W * Z) ((1 + W) * Z * U), left, right]

/-- Perturbing a constant Hamiltonian by Δ changes its conjugation by at most exp(2a|t|) − 1. -/
theorem norm_conj_sub_le (hg : IsHamiltonian G) (hΔ : ‖Δ‖ ≤ a)
    (n : ℕ) (t : ℝ) (X : Jet S A) :
    normUpTo n (conjH (mon S 0 G + Δ) X t - conjH (mon S 0 G) X t) ≤
      (exp (a * |t| + a * |t|) - 1) * normUpTo n X := by
  obtain ⟨W, V, left, right, hw, hv⟩ := relative_bounds hg hΔ t
  have h := norm_product_sub hw hv n (conjH (mon S 0 G) X t)
  rw [conjH, normUpTo_mul_evol_mon_zero hg, normUpTo_evol_mon_zero_mul hg] at h
  simpa only [conjH, left, right, mul_assoc] using h

end ContinuousEvolutions.JetSeries
end
