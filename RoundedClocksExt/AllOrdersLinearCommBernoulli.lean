/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersLinearComm
public import Mathlib.NumberTheory.BernoulliPolynomials

/-!
# Target G2: the commuting-case coefficients in closed form

For a commuting family the canonical corrections are `Φ_n = c_n H^{(n)}` (`PhiOn_eq_commCoef_of_commute`), with
`c_n = commCoef n` given by the linear recursion `(e^{z/2} − e^{−z/2}) Σ c_n z^n = z`. Since
`e^{z/2} − e^{−z/2} = (e^z − 1) e^{−z/2}`, this says `Σ c_n z^n = z e^{z/2}/(e^z − 1)`, the generating function of the
Bernoulli polynomials at `1/2`:

* `commCoef_eq_bernoulli`: `c_n = B_n(1/2)/n!` for every `n`.

(`B_n(1/2) = (2^{1−n} − 1) B_n`; so `c_2 = −1/24`, the odd `c_n` vanish.)
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open UnitaryProducts UnitaryProducts.Corrector

noncomputable section

namespace RoundedClocksExt

/-- `B_n(½)/n!`, the coefficients of `z e^{z/2}/(e^z − 1) = (z/2)/sinh(z/2)`. -/
def bernHalf (n : ℕ) : ℝ := Polynomial.aeval (1 / 2 : ℝ) ((1 / (n.factorial : ℚ)) • Polynomial.bernoulli n)

/-- The power series of the `a_j` is `e^{z/2} − e^{−z/2}`. -/
theorem mk_aCoef : PowerSeries.mk aCoef =
    PowerSeries.rescale (1 / 2 : ℝ) (PowerSeries.exp ℝ) - PowerSeries.rescale (-1 / 2 : ℝ) (PowerSeries.exp ℝ) := by
  ext n
  simp only [PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, aCoef]
  simp only [one_div, map_inv₀, map_natCast]
  ring

/-- **The generating function.** `(Σ_n B_n(½) z^n/n!) (e^{z/2} − e^{−z/2}) = z`. -/
theorem bernHalf_series : PowerSeries.mk bernHalf * PowerSeries.mk aCoef = PowerSeries.X := by
  have hG := Polynomial.bernoulli_generating_function (A := ℝ) (1 / 2 : ℝ)
  have h1 : PowerSeries.exp ℝ * PowerSeries.rescale (-1 / 2 : ℝ) (PowerSeries.exp ℝ) =
      PowerSeries.rescale (1 / 2 : ℝ) (PowerSeries.exp ℝ) := by
    have h := PowerSeries.exp_mul_exp_eq_exp_add (A := ℝ) 1 (-1 / 2)
    rw [PowerSeries.rescale_one, show (1 : ℝ) + -1 / 2 = 1 / 2 by norm_num] at h
    simpa using h
  have hE : (PowerSeries.exp ℝ - 1) * PowerSeries.rescale (-1 / 2 : ℝ) (PowerSeries.exp ℝ) =
      PowerSeries.mk aCoef := by
    rw [mk_aCoef, sub_mul, one_mul, h1]
  have h0 : PowerSeries.rescale (1 / 2 : ℝ) (PowerSeries.exp ℝ) *
      PowerSeries.rescale (-1 / 2 : ℝ) (PowerSeries.exp ℝ) = 1 := by
    rw [PowerSeries.exp_mul_exp_eq_exp_add, show (1 / 2 : ℝ) + -1 / 2 = 0 by norm_num, PowerSeries.rescale_zero]
    simp [PowerSeries.constantCoeff_exp]
  rw [← hE, ← mul_assoc]
  have hB : PowerSeries.mk bernHalf =
      PowerSeries.mk fun n ↦ Polynomial.aeval (1 / 2 : ℝ) ((1 / (n.factorial : ℚ)) • Polynomial.bernoulli n) := rfl
  rw [hB, hG, mul_assoc, h0, mul_one]

/-- The scalar identity for `B_n(½)/n!`: `Σ_{l ≤ m} c_l a_{m−l} = δ_{m,1}`. -/
theorem bernHalf_identity (m : ℕ) :
    ∑ l ∈ Finset.range (m + 1), bernHalf l * aCoef (m - l) = if m = 1 then 1 else 0 := by
  have h := congrArg (PowerSeries.coeff m) bernHalf_series
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_X,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (PowerSeries.mk bernHalf) * PowerSeries.coeff j (PowerSeries.mk aCoef))] at h
  simpa only [PowerSeries.coeff_mk] using h

theorem bernHalf_zero : bernHalf 0 = 1 := by simp [bernHalf, Polynomial.bernoulli_zero]

/-- **Closed form of the commuting-case coefficients.** `c_n = B_n(1/2)/n!` for every `n`: the canonical
corrections of a commuting non-aliased family flat at one point are `Φ_n = (B_n(½)/n!) H^{(n)}`. -/
theorem commCoef_eq_bernoulli (n : ℕ) :
    commCoef n = Polynomial.aeval (1 / 2 : ℝ) ((1 / (n.factorial : ℚ)) • Polynomial.bernoulli n) := by
  show commCoef n = bernHalf n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [bernHalf_zero, commCoef]
    | succ n =>
      rw [commCoef_succ n]
      have hid := bernHalf_identity (n + 2)
      rw [if_neg (by omega), Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self, aCoef_zero,
        show n + 2 - (n + 1) = 1 by omega, aCoef_one] at hid
      have hs : ∑ l ∈ Finset.range (n + 1), commCoef l * aCoef (n + 2 - l) =
          ∑ l ∈ Finset.range (n + 1), bernHalf l * aCoef (n + 2 - l) :=
        Finset.sum_congr rfl fun l hl ↦ by rw [ih l (by simp at hl; omega)]
      rw [hs]
      linarith

variable {d : ℕ}

open Set in
/-- **The commuting case with Bernoulli coefficients.** Smooth Hermitian commuting non-aliased family, flat at one
point: `Φ_n = (B_n(½)/n!) H^{(n)}` for every `n ≥ 1`. -/
theorem PhiOn_eq_bernoulli_of_commute [NeZero d] {H : ℝ → Matrix (Fin d) (Fin d) ℂ} (hH : ContDiff ℝ ∞ H)
    (hherm : ∀ s, (H s).IsHermitian)
    (hunit : ∀ s, IsUnit (cellAvgL (H s))) (hcomm : ∀ s t, Commute (H s) (H t)) {s₀ : ℝ}
    (hflat : ∀ k, 1 ≤ k → iteratedDeriv k H s₀ = 0) {n : ℕ} (hn : 1 ≤ n) :
    PhiOn univ H n = fun r ↦ ((Polynomial.aeval (1 / 2 : ℝ) ((1 / (n.factorial : ℚ)) • Polynomial.bernoulli n) : ℝ) :
      ℂ) • iteratedDeriv n H r := by
  rw [← commCoef_eq_bernoulli]
  exact PhiOn_eq_commCoef_of_commute hH hherm hunit hcomm hflat hn

end RoundedClocksExt
