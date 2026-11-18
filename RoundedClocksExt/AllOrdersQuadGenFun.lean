/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersQuadKernel
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Target H3: the generating function of the second-order kernels as formal power series

`linear-identity.tex`, prop:twostate. Write two-variable formal power series over `ℂ` as power series in `Y` whose
coefficients are power series in `X` (`quadSer k = Σ_{a,b} k[a, b] X^a Y^b`). With the leading symbol
`E(x, X + Y) = Σ_j E_j(x) (X + Y)^j = Σ_{a,b} E_{a+b}(x) C(a+b, a) X^a Y^b` (`quadE`) and the numerator
`N(X, Y)` (`quadNum`), the kernel table of the explicit recursion satisfies

`E(x, X + Y) · K(X, Y) = N(X, Y)` in `ℂ⟦X, Y⟧` (`quadKernel_genfun`),

and it is the only table that does (`quadSer_mul_eq_iff`). Since `E(x, 0) = 2i sin(x/2) ≠ 0`, `E(x, X + Y)` is a unit
of `ℂ⟦X, Y⟧`, so this is the identity `K = N / E(x, X + Y)` of prop:twostate.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace RoundedClocksExt

/-- The two-variable series `Σ_{a,b} k[a, b] X^a Y^b`, as a series in `Y` with coefficients in `ℂ⟦X⟧`. -/
def quadSer (k : ℕ → ℕ → ℂ) : PowerSeries (PowerSeries ℂ) :=
  PowerSeries.mk fun b ↦ PowerSeries.mk fun a ↦ k a b

/-- The leading symbol at the total frequency, `E(x, X + Y)`. -/
def quadE (x : ℝ) : PowerSeries (PowerSeries ℂ) :=
  quadSer fun a b ↦ cellStep (a + b) x * ((a + b).choose a : ℂ)

theorem coeff_quadSer (k : ℕ → ℕ → ℂ) (a b : ℕ) :
    PowerSeries.coeff a (PowerSeries.coeff b (quadSer k)) = k a b := by
  simp [quadSer]

theorem sum_antidiagonal_rev {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) (n : ℕ) :
    ∑ ij ∈ Finset.antidiagonal n, f ij.1 ij.2 = ∑ i ∈ Finset.range (n + 1), f (n - i) i := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ f n, ← Finset.sum_range_reflect]
  exact Finset.sum_congr rfl fun i hi ↦ by
    have := Finset.mem_range.mp hi
    rw [show n + 1 - 1 - i = n - i by omega, show n - (n - i) = i by omega]

/-- Coefficients of a product of two-variable series. -/
theorem coeff_quadSer_mul (k' k : ℕ → ℕ → ℂ) (a b : ℕ) :
    PowerSeries.coeff a (PowerSeries.coeff b (quadSer k' * quadSer k)) =
      ∑ a' ∈ Finset.range (a + 1), ∑ b' ∈ Finset.range (b + 1), k' (a - a') (b - b') * k a' b' := by
  rw [PowerSeries.coeff_mul, map_sum]
  simp_rw [PowerSeries.coeff_mul]
  simp only [coeff_quadSer]
  rw [sum_antidiagonal_rev (fun b₁ b₂ ↦ ∑ r ∈ Finset.antidiagonal a, k' r.1 b₁ * k r.2 b₂) b]
  refine (Finset.sum_congr rfl fun i _ ↦ sum_antidiagonal_rev (fun a₁ a₂ ↦ k' a₁ (b - i) * k a₂ i) a).trans ?_
  exact Finset.sum_comm

/-- `E(x, X + Y) K` has the coefficients `quadLHS`. -/
theorem coeff_quadE_mul (k : ℕ → ℕ → ℂ) (x : ℝ) (a b : ℕ) :
    PowerSeries.coeff a (PowerSeries.coeff b (quadE x * quadSer k)) = quadLHS k x a b := by
  rw [quadE, coeff_quadSer_mul, quadLHS]

/-- **The generating function of prop:twostate (formal power series).** For `sin(x/2) ≠ 0`,
`E(x, X + Y) K(X, Y) = N(X, Y)` in `ℂ⟦X, Y⟧`, `K` the kernel table of the explicit recursion. -/
theorem quadKernel_genfun {x : ℝ} (hsin : Real.sin (x / 2) ≠ 0) :
    quadE x * quadSer (quadKernelRec x) = quadSer (quadNum x) := by
  refine PowerSeries.ext fun b ↦ PowerSeries.ext fun a ↦ ?_
  rw [coeff_quadE_mul, coeff_quadSer]
  exact isQuadKernel_rec hsin a b

/-- **Uniqueness.** A table solves the generating-function identity iff it is the kernel table. -/
theorem quadSer_mul_eq_iff {k : ℕ → ℕ → ℂ} {x : ℝ} (hsin : Real.sin (x / 2) ≠ 0) :
    quadE x * quadSer k = quadSer (quadNum x) ↔ k = quadKernelRec x := by
  rw [← isQuadKernel_iff hsin]
  constructor
  · intro h a b
    have := congrArg (fun F ↦ PowerSeries.coeff a (PowerSeries.coeff b F)) h
    simpa only [coeff_quadE_mul, coeff_quadSer] using this
  · intro hk
    refine PowerSeries.ext fun b ↦ PowerSeries.ext fun a ↦ ?_
    rw [coeff_quadE_mul, coeff_quadSer]
    exact hk a b

/-- The constant term of `E(x, X + Y)` is `E_0(x) = 2i sin(x/2)`, so `E(x, X + Y)` is invertible when
`sin(x/2) ≠ 0`. -/
theorem isUnit_quadE {x : ℝ} (hsin : Real.sin (x / 2) ≠ 0) : IsUnit (quadE x) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.isUnit_iff_constantCoeff]
  have h : PowerSeries.constantCoeff (PowerSeries.constantCoeff (quadE x)) = cellStep 0 x := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      quadE, coeff_quadSer]
    simp
  rw [h, cellStep_zero]
  exact isUnit_iff_ne_zero.mpr (two_I_sin_ne_zero hsin)

end RoundedClocksExt
