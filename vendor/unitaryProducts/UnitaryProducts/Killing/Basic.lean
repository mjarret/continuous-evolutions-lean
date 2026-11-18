/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The Killing form of `𝔤𝔩(n, ℂ)`

Mathlib's `killingForm` is `K(x, y) = tr(ad x ∘ ad y)`. For matrices it is
`K(X, Y) = 2n tr(XY) − 2 tr X tr Y` (`killingForm_eq`). Three consequences organise the rest of the library:

* it is invariant under conjugation (`killingForm_conj`), so statements about `Ad`-orbits are basis-free;
* its radical is exactly the scalars (`killingForm_eq_zero_iff`): global phases are what it cannot see;
* on `Xᴴ, X` it is `2n` times the trace form of the traceless part (`killingForm_star_self`), so it measures
  a matrix modulo phases.
-/

@[expose] public section

open Matrix LieAlgebra

namespace Killing

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "K" => killingForm ℂ (Matrix n n ℂ)

/-- The trace of an endomorphism of `Matrix n n R`, computed in the standard basis. -/
theorem trace_endo {R : Type*} [CommRing R] (f : Matrix n n R →ₗ[R] Matrix n n R) :
    LinearMap.trace R _ f = ∑ i, ∑ j, f (single i j 1) i j := by
  rw [LinearMap.trace_eq_matrix_trace R (stdBasis R n n), Matrix.trace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [diag_apply, LinearMap.toMatrix_apply, stdBasis_eq_single]
  simp [stdBasis]

theorem sum_mul_single_mul {R : Type*} [CommRing R] (A B : Matrix n n R) :
    ∑ i, ∑ j, (A * (single i j 1 : Matrix n n R) * B) i j = trace A * trace B := by
  simp [Matrix.mul_apply, single_apply, ite_and, Matrix.trace, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- **The Killing form of `𝔤𝔩(n, ℂ)`**: `K(X, Y) = 2n tr(XY) − 2 tr X tr Y`. -/
theorem killingForm_eq (X Y : Matrix n n ℂ) :
    K X Y = 2 * Fintype.card n * trace (X * Y) - 2 * trace X * trace Y := by
  rw [killingForm_apply_apply, trace_endo]
  have h : ∀ Z : Matrix n n ℂ, ⁅X, ⁅Y, Z⁆⁆ = X * Y * Z * 1 - X * Z * Y - Y * Z * X + 1 * Z * (Y * X) := fun Z ↦ by
    simp only [Ring.lie_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one]; abel
  simp only [LinearMap.comp_apply, ad_apply, h, add_apply, sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_mul_single_mul]
  rw [trace_one, trace_mul_comm Y X]; ring

/-- **The Killing form is invariant under conjugation.** -/
theorem killingForm_conj {U V : Matrix n n ℂ} (h : U * V = 1) (X Y : Matrix n n ℂ) :
    K (U * X * V) (U * Y * V) = K X Y := by
  have hVU : V * U = 1 := Matrix.mul_eq_one_comm.mp h
  have ht : ∀ Z : Matrix n n ℂ, trace (U * Z * V) = trace Z := fun Z ↦ by
    rw [trace_mul_cycle, hVU, Matrix.one_mul]
  have hm : U * X * V * (U * Y * V) = U * (X * Y) * V := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc V, hVU, Matrix.one_mul]
  rw [killingForm_eq, killingForm_eq, hm, ht, ht, ht]

theorem trace_mul_single (X : Matrix n n ℂ) (i j : n) : trace (X * single i j 1) = X j i := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, single_apply, mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_eq_single j fun x hx ↦ by simp [Ne.symm hx], Finset.sum_eq_single i (fun x _ hx ↦ by simp [Ne.symm hx]) (by simp)]
  simp

/-- **The radical of the Killing form is the scalars**: `K(X, ·) = 0` exactly when `X` is a global phase generator. -/
theorem killingForm_eq_zero_iff (X : Matrix n n ℂ) : (∀ Y, K X Y = 0) ↔ ∃ c : ℂ, X = c • 1 := by
  constructor
  · intro h
    refine ⟨trace X / Fintype.card n, ?_⟩
    ext i j
    have hN : (Fintype.card n : ℂ) ≠ 0 := by
      have : 0 < Fintype.card n := Fintype.card_pos_iff.mpr ⟨i⟩
      exact_mod_cast this.ne'
    have e := h (single j i 1)
    have e2 : trace (single j i (1 : ℂ)) = if i = j then 1 else 0 := by
      simpa [one_apply] using trace_mul_single (1 : Matrix n n ℂ) j i
    rw [killingForm_eq, trace_mul_single, e2] at e
    by_cases hij : i = j
    · subst hij
      simp only [if_true, mul_one] at e
      simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one]
      field_simp; linear_combination e / 2
    · simp only [hij, if_false, mul_zero, sub_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, hN] at e
      simp [hij, e]
  · rintro ⟨c, rfl⟩ Y
    rw [killingForm_eq, Matrix.smul_mul, Matrix.one_mul, trace_smul, trace_smul, trace_one, smul_eq_mul, smul_eq_mul]
    ring

/-- **On `Xᴴ, X` the Killing form is `2n` times the trace form of the traceless part**
`X₀ = X − (tr X / n) 1`: it measures `X` modulo global phases. -/
theorem killingForm_star_self [Nonempty n] (X : Matrix n n ℂ) :
    K (star X) X = 2 * Fintype.card n *
      trace (star (X - (trace X / Fintype.card n) • 1) * (X - (trace X / Fintype.card n) • 1)) := by
  have hN : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [killingForm_eq, star_sub, star_smul, star_one, Matrix.sub_mul, Matrix.mul_sub, trace_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, trace_smul, trace_one, smul_eq_mul,
    Matrix.star_eq_conjTranspose, trace_conjTranspose, star_div₀, star_natCast]
  field_simp
  ring

end Killing
