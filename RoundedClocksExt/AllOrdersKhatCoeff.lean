/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersBernoulli
public import Mathlib.NumberTheory.ZetaValues

/-!
# The Taylor coefficients of `κ̂(x) = (x/2)/sin(x/2)`: positive, radius `2π`

`analysis/higher-order/allorders.tex` uses repeatedly that "`κ̂` has positive coefficients and radius `2π`"
(Lemma `reg`, Lemma `maj`, and the constant `κ̂' = κ̂(w')` of Theorem `exp`). With
`B(y) = (y/2)/sinh(y/2) = Σ bₙ yⁿ` (`bernSeries`, `bₙ = (2·2⁻ⁿ - 1) Bₙ/n!`, pass 3) one has
`κ̂(x) = B(ix)`, so the coefficients of `κ̂` are `κ̂_{2k} = (-1)^k b_{2k}`, `κ̂_{2k+1} = 0` (`khatCoeff`).
The Bernoulli–zeta formula `ζ(2k) = (-1)^{k+1} 2^{2k-1} π^{2k} B_{2k}/(2k)!` (Mathlib `hasSum_zeta_nat`)
gives the closed form

  `κ̂_{2k} = (1 - 2/4^k) · 2ζ(2k)/(2π)^{2k}`  (`k ≥ 1`),

hence `κ̂ₙ ≥ 0` and `κ̂ₙ ≤ 6/(2π)ⁿ` (`khatCoeff_nonneg`, `khatCoeff_le`), so `khatCoeff` is a
`NonnegativeSeries` of the frozen library (`nonnegativeSeries_khatCoeff`): the series `Σ κ̂ₙ rⁿ` converges
for `0 ≤ r < 2π`.
-/

@[expose] public section

open scoped BigOperators
open Real PowerSeries
open UnitaryProducts UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

/-- The Taylor coefficients of `κ̂(x) = (x/2)/sin(x/2)`: `κ̂_{2k} = (-1)^k b_{2k}`, `κ̂_{2k+1} = 0`, where
`bₙ` are the coefficients of `(y/2)/sinh(y/2)` (`bernSeries`). -/
def khatCoeff (n : ℕ) : ℝ :=
  if Even n then (-1) ^ (n / 2) * ((coeff n bernSeries : ℚ) : ℝ) else 0

theorem coeff_bernSeries_odd {n : ℕ} (hn : Odd n) : coeff n bernSeries = 0 := by
  rw [coeff_bernSeries]
  obtain ⟨k, rfl⟩ := hn
  cases k with
  | zero => norm_num [bernoulli_one]
  | succ k =>
    have h0 : bernoulli (2 * (k + 1) + 1) = 0 := by
      rw [bernoulli_eq_bernoulli'_of_ne_one (by omega)]
      exact bernoulli'_eq_zero_of_odd ⟨k + 1, rfl⟩ (by omega)
    rw [h0]
    simp

theorem khatCoeff_odd {n : ℕ} (hn : Odd n) : khatCoeff n = 0 := by
  rw [khatCoeff, if_neg (Nat.not_even_iff_odd.mpr hn)]

theorem khatCoeff_two_mul (k : ℕ) :
    khatCoeff (2 * k) = (-1) ^ k * ((coeff (2 * k) bernSeries : ℚ) : ℝ) := by
  rw [khatCoeff, if_pos (even_two_mul k), Nat.mul_div_cancel_left k two_pos]

theorem khatCoeff_zero : khatCoeff 0 = 1 := by
  rw [show (0 : ℕ) = 2 * 0 from rfl, khatCoeff_two_mul, coeff_bernSeries]
  norm_num [bernoulli_zero]

/-! ## The zeta values -/

/-- `ζ(2k) = Σ_{n ≥ 1} 1/n^{2k}`. -/
def zetaEven (k : ℕ) : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * k)

theorem hasSum_zetaEven {k : ℕ} (hk : k ≠ 0) :
    HasSum (fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 * k)) (zetaEven k) :=
  (hasSum_zeta_nat hk).summable.hasSum

theorem zetaEven_eq {k : ℕ} (hk : k ≠ 0) :
    zetaEven k = (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * π ^ (2 * k) *
      bernoulli (2 * k) / (2 * k).factorial :=
  (hasSum_zeta_nat hk).tsum_eq

theorem one_le_zetaEven {k : ℕ} (hk : k ≠ 0) : 1 ≤ zetaEven k := by
  have h := le_hasSum (hasSum_zetaEven hk) 1 fun j _ ↦ by positivity
  simpa using h

theorem zetaEven_le_three {k : ℕ} (hk : k ≠ 0) : zetaEven k ≤ 3 := by
  have h1 : zetaEven k ≤ π ^ 2 / 6 := by
    refine hasSum_le (fun n ↦ ?_) (hasSum_zetaEven hk) hasSum_zeta_two
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.cast_zero, zero_pow (by omega), zero_pow (by norm_num)]
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_right₀ hn1 (by omega)
  have h2 : π ^ 2 ≤ 16 := by nlinarith [Real.pi_le_four, Real.pi_pos]
  linarith

/-! ## The closed form and the bounds -/

/-- **The closed form** `κ̂_{2k} = (1 - 2/4^k) · 2ζ(2k)/(2π)^{2k}` for `k ≥ 1`. -/
theorem khatCoeff_two_mul_eq {k : ℕ} (hk : k ≠ 0) :
    khatCoeff (2 * k) = (1 - 2 / 4 ^ k) * (2 * zetaEven k / (2 * π) ^ (2 * k)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [khatCoeff_two_mul, coeff_bernSeries, zetaEven_eq hk]
  push_cast
  have e1 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
  rw [e1]
  have hF : ((2 * (j + 1)).factorial : ℝ) ≠ 0 := by exact_mod_cast (2 * (j + 1)).factorial_ne_zero
  have h4 : (4 : ℝ) ^ (j + 1) = 2 ^ (2 * (j + 1)) := by rw [pow_mul]; norm_num
  have h5 : (2 : ℝ) ^ (2 * j + 1) = 2 ^ (2 * (j + 1)) / 2 := by
    rw [eq_div_iff two_ne_zero, ← pow_succ]
    congr 1
  rw [one_div_pow, h4, h5, mul_pow]
  have hT : (2 : ℝ) ^ (2 * (j + 1)) ≠ 0 := by positivity
  have hπ : π ^ (2 * (j + 1)) ≠ 0 := by positivity
  field_simp
  ring

theorem khatCoeff_nonneg (n : ℕ) : 0 ≤ khatCoeff n := by
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp hn
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [mul_zero, khatCoeff_zero]; exact zero_le_one
    · rw [khatCoeff_two_mul_eq hk.ne']
      have h4 : (4 : ℝ) ≤ 4 ^ k := by
        calc (4 : ℝ) = 4 ^ 1 := (pow_one _).symm
          _ ≤ 4 ^ k := pow_le_pow_right₀ (by norm_num) hk
      have h1 : (0 : ℝ) ≤ 1 - 2 / (4 : ℝ) ^ k := by
        rw [sub_nonneg, div_le_one (by positivity)]; linarith
      have h2 := one_le_zetaEven hk.ne'
      exact mul_nonneg h1 (div_nonneg (by linarith) (by positivity))
  · rw [khatCoeff_odd hn]

theorem khatCoeff_le (n : ℕ) : khatCoeff n ≤ 6 / (2 * π) ^ n := by
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp hn
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [mul_zero, khatCoeff_zero]; norm_num
    · rw [khatCoeff_two_mul_eq hk.ne']
      have h1 : (1 : ℝ) - 2 / (4 : ℝ) ^ k ≤ 1 := by
        have : 0 ≤ 2 / (4 : ℝ) ^ k := by positivity
        linarith
      have h1' : 0 ≤ 1 - 2 / (4 : ℝ) ^ k := by
        have h4 : (4 : ℝ) ≤ 4 ^ k := by
          calc (4 : ℝ) = 4 ^ 1 := (pow_one _).symm
            _ ≤ 4 ^ k := pow_le_pow_right₀ (by norm_num) hk
        rw [sub_nonneg, div_le_one (by positivity)]; linarith
      have h2 := zetaEven_le_three hk.ne'
      have h3 := one_le_zetaEven hk.ne'
      have hπ : 0 < (2 * π) ^ (2 * k) := by positivity
      calc (1 - 2 / 4 ^ k) * (2 * zetaEven k / (2 * π) ^ (2 * k))
          ≤ 1 * (2 * 3 / (2 * π) ^ (2 * k)) := by gcongr
        _ = 6 / (2 * π) ^ (2 * k) := by ring
  · rw [khatCoeff_odd hn]; positivity

/-- **`κ̂` has positive coefficients and radius `2π`** (the frozen library's `NonnegativeSeries`). -/
theorem nonnegativeSeries_khatCoeff : NonnegativeSeries khatCoeff where
  nonneg := khatCoeff_nonneg
  converges := by
    intro r hr0 hr
    have hq0 : 0 ≤ r / (2 * π) := by positivity
    have hq1 : r / (2 * π) < 1 := by rw [div_lt_one (by positivity)]; exact hr
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (khatCoeff_nonneg n) (pow_nonneg hr0 n))
      (fun n ↦ ?_) ((summable_geometric_of_lt_one hq0 hq1).mul_left 6)
    calc khatCoeff n * r ^ n ≤ 6 / (2 * π) ^ n * r ^ n :=
          mul_le_mul_of_nonneg_right (khatCoeff_le n) (pow_nonneg hr0 n)
      _ = 6 * (r / (2 * π)) ^ n := by rw [div_pow]; ring

end RoundedClocksExt
