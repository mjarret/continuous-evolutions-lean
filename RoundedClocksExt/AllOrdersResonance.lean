/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersCell

/-!
# All orders: the resonances of the cell average

The cell average `S(ad_H)` acts in the eigenbasis of `H` by the multiplier
`cellSinc x = ∫_{-1/2}^{1/2} e^{iτx} dτ = sin(x/2)/(x/2)` at the eigenvalue difference `x`
(`cellAvg_eq_fAd`). `cellSinc_eq_zero_iff`: the multiplier vanishes exactly at the nonzero
multiples of `2π`, so `S(ad_H)` is invertible iff no eigenvalue difference of `H(s)` lies in
`2πℤ ∖ {0}` (a resonance; `analysis/higher-order/allorders.tex`, Remark "What sets the rate").
The width condition `w < 2π` is the sharp *uniform sufficient* condition for this (every
difference then has modulus `< 2π`); it is not necessary for an individual spectrum (eigenvalues
`0, 3π` have differences `0, ±3π`, none a resonance).
-/

@[expose] public section

open Complex Set Real

noncomputable section

namespace RoundedClocksExt

/-- **The resonances.** `S(x) = 0` iff `x ∈ 2πℤ ∖ {0}`. -/
theorem cellSinc_eq_zero_iff (x : ℝ) : cellSinc x = 0 ↔ ∃ k : ℤ, k ≠ 0 ∧ x = 2 * π * k := by
  constructor
  · intro h
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [cellSinc_zero] at h
      exact one_ne_zero h
    rw [cellSinc_of_ne_zero hx0] at h
    have hsin : Complex.sin ((x : ℂ) / 2) = 0 := by
      rcases mul_eq_zero.mp (div_eq_zero_iff.mp h |>.resolve_right (by exact_mod_cast hx0)) with
        h2 | h2
      · exact absurd h2 two_ne_zero
      · exact h2
    have hsin' : Real.sin (x / 2) = 0 := by
      have : ((Real.sin (x / 2) : ℝ) : ℂ) = 0 := by
        rw [Complex.ofReal_sin]; push_cast; exact hsin
      exact_mod_cast this
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin'
    refine ⟨k, ?_, by linarith⟩
    rintro rfl
    simp at hk
    exact hx0 (by linarith)
  · rintro ⟨k, hk, rfl⟩
    have hx0 : (2 * π * k : ℝ) ≠ 0 := by
      have : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      positivity
    rw [cellSinc_of_ne_zero hx0]
    have : Complex.sin (((2 * π * k : ℝ) : ℂ) / 2) = 0 := by
      have h : Real.sin ((2 * π * k) / 2) = 0 := by
        rw [show (2 * π * k) / 2 = k * π by ring]
        exact Real.sin_eq_zero_iff.mpr ⟨k, rfl⟩
      have := congrArg (fun r : ℝ ↦ (r : ℂ)) h
      simp only [Complex.ofReal_sin, Complex.ofReal_zero] at this
      push_cast at this ⊢
      exact this
    rw [this, mul_zero, zero_div]

/-- The width condition `|x| < 2π` is exactly "not a resonance" for the eigenvalue differences
`x` with `|x| < 2π`: the only zeros of `S` are the nonzero multiples of `2π`, and `cellSinc_ne_zero`
is the special case. -/
theorem cellSinc_ne_zero_iff (x : ℝ) : cellSinc x ≠ 0 ↔ ∀ k : ℤ, k ≠ 0 → x ≠ 2 * π * k := by
  rw [Ne, cellSinc_eq_zero_iff]
  push_neg
  rfl

end RoundedClocksExt
