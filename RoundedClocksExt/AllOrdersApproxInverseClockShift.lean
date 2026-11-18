/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersApproxInverseClockFalse

/-!
# The endpoint failure of H5 comes from the bulk constraint, not from the clock

`approx_inverse_clock_not_flat` shows that for `d = 1`, `G(s) = s²` the unchanged rounded clock of the approximate
inverse `H^{(T)} = G − T^{-1}Ψ₁ − T^{-2}Ψ₂` misses `U_G(T)` by order `1/T`. The corrections `Ψₙ` there are forced
by the bulk requirement `(H^{(T)})_K = G + O(T^{-K-1})`, which fixes `Ψ₂ = −1/12` (the midpoint-versus-cell-average
correction of `s²`).

Here the bulk requirement is dropped: the family `H^{(T)}(s) = s² − 1/(6T²)` (a constant `Ψ₂ = 1/6`, not the bulk
value) makes the unchanged rounded clock EXACTLY equal to `U_G(T)` for every integer `T ≥ 1`. The total phase of the
clock is `(1/2)·0 + Σ_{j=1}^{T−1} (j/T)² + (1/2)·1 − T/(6T²) = T/3 = ∫_0^T (t/T)² dt`. So the unchanged clock can
follow `U_G(T)` with a `T`-independent correction, but only with a correction that is wrong in the bulk: the
endpoint defect and the bulk defect cannot both be removed by one `T`-independent family `Ψₙ(s)`.

* `sum_range_succ_sq`: `Σ_{j<n} (j+1)² = n(n+1)(2n+1)/6`.
* `orderedProd₁`: the entry of an ordered product of `1 × 1` matrices is the product of the entries.
* `sq_clock_exact_shift`: the exact identity.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Paper

namespace RoundedClocksExt

local notation "𝕄₁" => Matrix (Fin 1) (Fin 1) ℂ

theorem sum_range_succ_sq (n : ℕ) :
    ∑ j ∈ Finset.range n, ((j : ℝ) + 1) ^ 2 = (n : ℝ) * (n + 1) * (2 * n + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem orderedProd₁ (n : ℕ) (A : Fin n → 𝕄₁) : orderedProd n A 0 0 = ∏ j, A j 0 0 := by
  induction n with
  | zero => simp [orderedProd]
  | succ n ih => rw [orderedProd, mul₁, ih, Fin.prod_univ_castSucc, mul_comm]

/-- The shifted family `s² − 1/(6T²)`. -/
noncomputable def sqShift (T s : ℝ) : 𝕄₁ := ((s ^ 2 - 1 / (6 * T ^ 2) : ℝ) : ℂ) • (1 : 𝕄₁)

/-- **The unchanged rounded clock of `s² − 1/(6T²)` is exact.** For every integer `T ≥ 1`,
`e^{−iH(1)/2} e^{−iH((T−1)/T)} ⋯ e^{−iH(1/T)} e^{−iH(0)/2} = U(T)` with `H = s² − 1/(6T²)` and `U` the explicit
evolution `e^{−it³/(3T²)}` of `t ↦ (t/T)²`. -/
theorem sq_clock_exact_shift (T : ℕ) (hT : 1 ≤ T) :
    evol (sqShift T 1) (1 / 2) *
        orderedProd (T - 1) (fun j ↦ evol (sqShift T ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) *
        evol (sqShift T 0) (1 / 2) = sqEvol T T := by
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [eq_diag₁ (_ * _ * _), eq_diag₁ (sqEvol T T)]
  congr 1
  funext _
  rw [mul₁, mul₁, orderedProd₁]
  simp only [evol₁, sqShift, sqEvol, smul_apply, one_apply_eq, smul_eq_mul, mul_one]
  rw [← Complex.exp_sum, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ -I * ((1 : ℝ) * ((((((j + 1 : ℕ) : ℝ) / T) ^ 2 -
      1 / (6 * (T : ℝ) ^ 2) : ℝ)) : ℂ))) (T - 1), ← Finset.mul_sum, ← mul_add, ← mul_add]
  congr 1
  have hreal : (1 / 2 : ℝ) * (1 ^ 2 - 1 / (6 * (T : ℝ) ^ 2)) +
      ∑ i ∈ Finset.range (T - 1), (1 : ℝ) * ((((i + 1 : ℕ) : ℝ) / T) ^ 2 - 1 / (6 * (T : ℝ) ^ 2)) +
      (1 / 2 : ℝ) * (0 ^ 2 - 1 / (6 * (T : ℝ) ^ 2)) = (T : ℝ) ^ 3 / (3 * (T : ℝ) ^ 2) := by
    simp only [one_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      div_pow, ← Finset.sum_div]
    push_cast
    rw [sum_range_succ_sq, Nat.cast_sub hT]
    field_simp
    ring
  rw [← hreal]
  push_cast
  ring

end RoundedClocksExt
