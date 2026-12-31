/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Corrections.JetDyson
public import ContinuousEvolutions.Matching.Dyson

/-!
# Translation and rotation of Taylor polynomials
-/

@[expose] public noncomputable section
namespace ContinuousEvolutions.JetSeries
open TaylorNorm Jet Finset
open Complex (I)

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For z = 1/T the shift x ↦ x + t z is the exponential of t d truncated at order k. -/
def shift (d : E →ₗ[ℝ] E) (k : ℕ) (t : ℝ) : E →ₗ[ℝ] E :=
  ∑ j ∈ range (k + 1), (t ^ j / j.factorial) • d ^ j

/-- The translation is the finite Taylor sum in the scaled derivative. -/
theorem shift_apply (d : E →ₗ[ℝ] E) (k : ℕ) (t : ℝ) (x : E) :
    shift d k t x = ∑ j ∈ range (k + 1), (t ^ j / j.factorial) • ((d ^ j) x) := by
  simp only [shift, LinearMap.sum_apply, LinearMap.smul_apply]

/-- Translation is continuous in time. -/
theorem continuous_shift (d : E →ₗ[ℝ] E) (k : ℕ) (x : E) :
    Continuous (fun t ↦ shift d k t x) := by
  simp only [shift_apply]
  fun_prop

end

variable {S : JetScale} {A : Type*} [CStarAlgebra A] {F : A} {κ : ℝ}

local notation "πₜ" => Jet.trunc (S := S) (A := A)
local notation "D" => dLinear (A := A) S

/-- On Taylor polynomials T⁻¹ ∂ₓ has norm at most 1/(2κ). -/
abbrev HasDerivativeBound (S : JetScale) (A : Type*) [CStarAlgebra A] (κ : ℝ) : Prop :=
  ∀ z : Jet S A, ‖dLinear (A := A) S z‖ ≤ 1 / (2 * κ) * ‖z‖

/-- The change under translation through order n + 1 uses only the norm through order n. -/
theorem norm_shift_sub_le (hk : 1 ≤ κ) (hd : HasDerivativeBound S A κ)
    (n : ℕ) (t : ℝ) (x : Jet S A) :
    normUpTo (n + 1) (shift D S.k t x - x) ≤ (Real.exp (|t| / (2 * κ)) - 1) * normUpTo n x := by
  have step (i : ℕ) : normUpTo (n + 1) ((D ^ (i + 1)) x) ≤
      (1 / (2 * κ)) ^ (i + 1) * normUpTo n x := by
    induction i with
    | zero => rw [zero_add, pow_one, pow_one, normUpTo, trunc_d]; exact hd _
    | succ i ih =>
      rw [pow_succ' D, Module.End.mul_apply, normUpTo, trunc_d, pow_succ' (1 / _), mul_assoc]
      exact (hd _).trans (mul_le_mul_of_nonneg_left ((normUpTo_mono n.le_succ _).trans ih)
        (by positivity))
  have series := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ |t| / (2 * κ)) (S.k + 1)
  rw [sum_range_succ'] at series
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at series
  rw [shift_apply, sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Module.End.one_apply,
    one_smul, add_sub_cancel_right]
  rw [normUpTo, map_sum]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr series) (norm_nonneg (πₜ n x))))
  rw [sum_mul]
  refine sum_le_sum fun i _ ↦ ?_
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
  refine (mul_le_mul_of_nonneg_left (step i) (by positivity)).trans_eq ?_
  rw [div_pow, div_pow, one_pow]
  ring

/-- In the rotating frame, each coefficient of the generator is multiplied by -i
and conjugated by the evolution of F. -/
def rot (S : JetScale) (F : A) (t : ℝ) : Jet S A →ₗ[ℝ] Jet S A where
  toFun x p := (-I) • conjH F (x p) t
  map_add' x y := by
    funext p
    change (-I) • conjH F (x p + y p) t = (-I) • conjH F (x p) t + (-I) • conjH F (y p) t
    rw [conjH, conjH, conjH, mul_add, add_mul, smul_add]
  map_smul' c x := by
    funext p
    change (-I) • conjH F (c • x p) t = c • (-I) • conjH F (x p) t
    rw [conjH, conjH, mul_smul_comm, smul_mul_assoc, smul_comm]

/-- Rotation conjugates each coefficient. -/
theorem coeff_rot (F : A) (t : ℝ) (x : Jet S A) {p : Idx} (hp : p ∈ S.indices) :
    (rot S F t x).coeff p = (-I) • conjH F (x.coeff p) t := by
  rw [coeff, dif_pos hp, coeff, dif_pos hp]
  rfl

/-- Rotation by a Hamiltonian preserves every truncated norm. -/
theorem normUpTo_rot (hf : IsHamiltonian F) (n : ℕ) (t : ℝ) (x : Jet S A) :
    normUpTo n (rot S F t x) = normUpTo n x := by
  unfold normUpTo
  rw [norm_eq, norm_eq (πₜ n x)]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [coeff_trunc, coeff_trunc]
  split
  · rw [coeff_rot F t x hp, norm_smul, norm_neg, Complex.norm_I, one_mul, norm_conjH hf]
  · rfl

/-- Rotation varies continuously in time. -/
theorem continuous_rot (x : ℝ → Jet S A) (hx : Continuous x) :
    Continuous (fun t ↦ rot S F t (x t)) := by
  refine continuous_of_coeff fun p hp ↦ ?_
  simp only [coeff_rot _ _ _ hp, conjH]
  exact continuous_const.smul ((((continuous_evol F).comp continuous_neg).mul
    ((evalCLM (A := A) S p).continuous.comp hx)).mul (continuous_evol F))

variable {n : ℕ} {x : Jet S A}

/-- Rotation preserves vanishing order. -/
theorem HasOrderAtLeast.rot (F : A) (hx : HasOrderAtLeast n x) (t : ℝ) :
    HasOrderAtLeast n (rot S F t x) := by
  intro p hp lt
  simp [coeff_rot F t x hp, hx p hp lt, conjH]

/-- Generator in the frame rotating with F, for the polynomial F + x. -/
def shifted (F : A) (x : Jet S A) (t : ℝ) :=
  rot S F t (shift (dLinear (A := A) S) S.k t x)

/-- The translated and rotated Taylor polynomial is continuous in time. -/
theorem continuous_shifted (F : A) (x : Jet S A) : Continuous (shifted F x) :=
  continuous_rot _ (continuous_shift _ _ _)

/-- Translation fixes the constant term of the Hamiltonian. -/
theorem shift_const_add (F : A) (x : Jet S A) (t : ℝ) :
    shift D S.k t (mon S 0 F + x) = mon S 0 F + shift D S.k t x := by
  have h : D (mon S 0 F) = 0 := by
    change D (mon S (0, 0) F) = 0
    simp [d_mon]
  rw [map_add, shift_apply, sum_range_succ']
  simp [pow_succ D, Module.End.mul_apply, h]

/-- Every term introduced by the shift has a factor 1/T. -/
theorem order_shift_sub (x : Jet S A) (t : ℝ) :
    HasOrderAtLeast (S.k + 2) (shift D S.k t x - x) := by
  rw [shift_apply, sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Module.End.one_apply,
    one_smul, add_sub_cancel_right]
  rintro ⟨_ | i, j⟩ hp lt
  · rw [coeff_sum]
    refine sum_eq_zero fun l _ ↦ ?_
    rw [coeff_smul, pow_succ' D, Module.End.mul_apply, coeff_d_zero, smul_zero]
  · simp only [Nat.mul_succ] at lt
    omega

/-- Translation and rotation preserve vanishing of the constant term. -/
theorem HasOrderAtLeast.shifted (F : A) (hx : HasOrderAtLeast 1 x) (t : ℝ) :
    HasOrderAtLeast 1 (shifted F x t) := by
  apply HasOrderAtLeast.rot
  have h := ((order_shift_sub x t).mono (show 1 ≤ S.k + 2 by omega)).add hx
  rwa [sub_add_cancel] at h

/-- A polynomial whose terms all contain a factor 1/T has no part of order zero in 1/T. -/
theorem HasOrderAtLeast.trunc_zero (hx : HasOrderAtLeast (S.k + 2) x) :
    Jet.trunc (S := S) (A := A) 0 x = 0 := by
  apply Jet.ext
  rintro ⟨_ | i, j⟩ hp
  · have h := (mem_tri.mp hp).2
    rw [coeff_trunc, if_pos (le_refl 0), hx _ hp (by simp only [mul_zero] at *; omega),
      coeff_zero]
  · simp [coeff_trunc]

end ContinuousEvolutions.JetSeries
end
