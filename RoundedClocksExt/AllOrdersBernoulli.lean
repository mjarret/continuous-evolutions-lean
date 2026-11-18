/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersCommutingExp
public import Mathlib.NumberTheory.Bernoulli

/-!
# All orders: the commuting-case coefficients are Bernoulli numbers

Proposition `comm` of `analysis/higher-order/allorders.tex` writes the commuting-case corrections as
`Φ_{2k} = (2 - 2^{2k}) B_{2k} / ((2k)! 4^k) H^{(2k)}`. `AllOrdersCommutingExp` proved `Φₙ = bₙ H^{(n)}`
with `bₙ` the inverse series of `M(x) = Σ_k m_k x^k`, `m_k = ∫_{-1/2}^{1/2} τ^k/k! dτ` (`invMoment`). Here:

* `X_mul_momentSeries`: `x M(x) = e^{x/2} - e^{-x/2}` (Mathlib `PowerSeries.exp`, `rescale`);
* `momentSeries_mul_bernSeries`: `M(x) · (2 B(x/2) - B(x)) = 1` with `B(x) = x/(e^x - 1)` the Bernoulli
  series (`bernoulliPowerSeries_mul_exp_sub_one`), i.e. `(x/2)/sinh(x/2) = 2B(x/2) - B(x)`;
* `invMoment_eq`: `bₙ = (2 (1/2)^n - 1) Bₙ / n!`, hence `invMoment_even`:
  `b_{2k} = (2 - 2^{2k}) B_{2k} / ((2k)! 4^k)`, and `PhiOn_even_eq_of_commute`, the note's formula.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter PowerSeries
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## The moment series and the Bernoulli series -/

/-- `M(x) = Σ_k m_k x^k`, `m_k = ∫_{-1/2}^{1/2} τ^k/k! dτ = ((1/2)^{k+1} - (-1/2)^{k+1})/(k+1)!`, over `ℚ`. -/
def momentSeries : PowerSeries ℚ :=
  PowerSeries.mk fun k ↦ ((1 / 2 : ℚ) ^ (k + 1) - (-1 / 2 : ℚ) ^ (k + 1)) / (k + 1).factorial

theorem coeff_momentSeries (k : ℕ) :
    coeff k momentSeries = ((1 / 2 : ℚ) ^ (k + 1) - (-1 / 2 : ℚ) ^ (k + 1)) / (k + 1).factorial :=
  coeff_mk _ _

/-- `cellMoment k` is the `k`-th coefficient of `momentSeries`, cast to `ℂ`. -/
theorem cellMoment_eq_coeff (k : ℕ) : cellMoment k = ((coeff k momentSeries : ℚ) : ℂ) := by
  rw [cellMoment_eq, coeff_momentSeries, Nat.factorial_succ]
  push_cast
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  field_simp

/-- `x M(x) = e^{x/2} - e^{-x/2}`. -/
theorem X_mul_momentSeries :
    (X : PowerSeries ℚ) * momentSeries = rescale (1 / 2 : ℚ) (exp ℚ) - rescale (-1 / 2 : ℚ) (exp ℚ) := by
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_X_mul, map_sub, coeff_rescale, coeff_rescale]
    simp [coeff_exp]
  | succ n =>
    rw [coeff_succ_X_mul, coeff_momentSeries, map_sub, coeff_rescale, coeff_rescale, coeff_exp]
    simp only [eq_ratCast, Rat.cast_id]
    ring

/-- `2 B(x/2) - B(x)`, the claimed inverse of `M`. -/
def bernSeries : PowerSeries ℚ :=
  C (2 : ℚ) * rescale (1 / 2 : ℚ) (bernoulliPowerSeries ℚ) - bernoulliPowerSeries ℚ

theorem coeff_bernSeries (n : ℕ) :
    coeff n bernSeries = 2 * (1 / 2 : ℚ) ^ n * (bernoulli n / n.factorial) - bernoulli n / n.factorial := by
  rw [bernSeries, map_sub, coeff_C_mul, coeff_rescale, bernoulliPowerSeries, coeff_mk]
  simp only [eq_ratCast, Rat.cast_id]
  ring

/-- **`M(x) · (2B(x/2) - B(x)) = 1`**, i.e. `(x/2)/sinh(x/2) = 2 B(x/2) - B(x)`. -/
theorem momentSeries_mul_bernSeries : momentSeries * bernSeries = 1 := by
  have hX : (X : PowerSeries ℚ) ≠ 0 := X_ne_zero
  apply mul_left_cancel₀ hX
  rw [← mul_assoc, X_mul_momentSeries, mul_one]
  set E := exp ℚ with hE
  set B := bernoulliPowerSeries ℚ with hBdef
  set Eh := rescale (1 / 2 : ℚ) E with hEh
  set Em := rescale (-1 / 2 : ℚ) E with hEm
  set Bh := rescale (1 / 2 : ℚ) B with hBh'
  have hB : B * (E - 1) = X := by
    rw [hBdef, hE]; exact bernoulliPowerSeries_mul_exp_sub_one ℚ
  have hBh : Bh * (Eh - 1) = C (1 / 2 : ℚ) * X := by
    have := congrArg (rescale (1 / 2 : ℚ)) hB
    rw [map_mul, map_sub, map_one, rescale_X] at this
    exact this
  have hEE : Eh * Eh = E := by
    rw [hEh, hE, exp_mul_exp_eq_exp_add, show (1 / 2 : ℚ) + 1 / 2 = 1 by norm_num, rescale_one,
      RingHom.id_apply]
  have hE0 : Eh * Em = 1 := by
    rw [hEh, hEm, hE, exp_mul_exp_eq_exp_add, show (1 / 2 : ℚ) + -1 / 2 = 0 by norm_num, rescale_zero,
      RingHom.comp_apply, constantCoeff_exp, map_one]
  have hC : C (2 : ℚ) * C (1 / 2 : ℚ) = 1 := by
    rw [← map_mul, show (2 : ℚ) * (1 / 2) = 1 by norm_num, map_one]
  unfold bernSeries
  rw [← hBdef, ← hBh']
  calc (Eh - Em) * (C (2 : ℚ) * Bh - B)
      = Em * (Eh * ((Eh - Em) * (C (2 : ℚ) * Bh - B))) := by
        rw [← mul_assoc, mul_comm Em Eh, hE0, one_mul]
    _ = Em * (Eh * X) := by
        congr 1
        linear_combination (-B) * hEE + (-(C (2 : ℚ) * Bh - B)) * hE0 + (-1 : PowerSeries ℚ) * hB +
          (C (2 : ℚ) * (Eh + 1)) * hBh + ((Eh + 1) * X) * hC
    _ = X := by rw [← mul_assoc, mul_comm Em Eh, hE0, one_mul]

/-! ## The coefficients -/

/-- The defining recursion also holds for the coefficients of `bernSeries`. -/
theorem sum_coeff_momentSeries_bernSeries (n : ℕ) :
    ∑ l ∈ Finset.range (n + 1 + 1), coeff (n + 1 - l) momentSeries * coeff l bernSeries = 0 := by
  have h := congrArg (coeff (n + 1)) momentSeries_mul_bernSeries
  rw [coeff_mul, coeff_one, if_neg (Nat.succ_ne_zero n),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i momentSeries * coeff j bernSeries),
    ← Finset.sum_range_reflect] at h
  refine Eq.trans (Finset.sum_congr rfl fun l hl ↦ ?_) h
  have hl' := Finset.mem_range.mp hl
  rw [show n + 1 + 1 - 1 - l = n + 1 - l by omega, Nat.sub_sub_self (by omega : l ≤ n + 1)]

/-- **`bₙ = (2 (1/2)^n - 1) Bₙ / n!`.** -/
theorem invMoment_eq : ∀ n, invMoment n = ((coeff n bernSeries : ℚ) : ℂ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      rw [invMoment_zero, coeff_bernSeries]
      push_cast
      norm_num [bernoulli_zero]
    | succ n =>
      have h := sum_coeff_momentSeries_bernSeries n
      have hM0 : coeff 0 momentSeries = 1 := by rw [coeff_momentSeries]; norm_num
      rw [Finset.sum_range_succ, Nat.sub_self, hM0, one_mul] at h
      have hb : coeff (n + 1) bernSeries =
          -∑ l ∈ Finset.range (n + 1), coeff (n + 1 - l) momentSeries * coeff l bernSeries := by
        linear_combination h
      rw [invMoment_succ, hb]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [cellMoment_eq_coeff, ih l (Finset.mem_range.mp hl)]

theorem invMoment_eq' (n : ℕ) :
    invMoment n = ((2 * (1 / 2 : ℚ) ^ n * (bernoulli n / n.factorial) - bernoulli n / n.factorial : ℚ) : ℂ) := by
  rw [invMoment_eq, coeff_bernSeries]

/-- **The note's coefficients:** `b_{2k} = (2 - 2^{2k}) B_{2k} / ((2k)! 4^k)`. -/
theorem invMoment_even (k : ℕ) :
    invMoment (2 * k) = (((2 - 2 ^ (2 * k)) * bernoulli (2 * k) / ((2 * k).factorial * 4 ^ k) : ℚ) : ℂ) := by
  rw [invMoment_eq']
  congr 1
  have h4 : (4 : ℚ) ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
  rw [h4, _root_.one_div_pow]
  have hf : ((2 * k).factorial : ℚ) ≠ 0 := by exact_mod_cast (2 * k).factorial_ne_zero
  have h2 : (2 : ℚ) ^ (2 * k) ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp

/-- **Proposition `comm` (all orders, the note's form).** If all `H(t)`, `t ∈ D`, commute, then on `D`
`Φ_{2k} = (2 - 2^{2k}) B_{2k} / ((2k)! 4^k) · H^{(2k)}` and `Φ_{2k+1} = 0`
(`PhiOn_odd_eq_zero_of_commute`). -/
theorem PhiOn_even_eq_of_commute {D : Set ℝ} (hD : UniqueDiffOn ℝ D) (H : ℝ → 𝕄)
    (hH : ∀ s ∈ D, (H s).IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ D) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hsm : ContDiffOn ℝ ∞ H D) (hcomm : ∀ s ∈ D, ∀ t ∈ D, Commute (H s) (H t)) {k : ℕ} (hk : 1 ≤ k) :
    ∀ s ∈ D, PhiOn D H (2 * k) s =
      (((2 - 2 ^ (2 * k)) * bernoulli (2 * k) / ((2 * k).factorial * 4 ^ k) : ℚ) : ℂ) •
        iteratedDerivWithin (2 * k) H D s := by
  intro s hs
  rw [← PhiOn_eq_commPhi hD H hH hw hwidth hsm hcomm (2 * k) (by omega) hs, commPhi, invMoment_even]

end RoundedClocksExt
