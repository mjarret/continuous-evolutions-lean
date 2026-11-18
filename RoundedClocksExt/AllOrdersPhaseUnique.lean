/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import Mathlib

/-!
# Target G3: uniqueness of asymptotic phase coefficients

An ingredient of the identification of the discrete drift numbers with the continuous ones (normalform.tex,
eq:omegadnf): asymptotic expansions in powers of `1/N` have unique coefficients, and for phases the leading
constant is determined modulo `2π`.

* `poly_coeff_eq_zero`: if `|Σ_{j<n} c_j N^{-j}| ≤ C N^{-n}` for all large `N`, every `c_j` vanishes;
* `phase_coeff_unique`: if `|exp(i Σ_{j<n} a_j N^{-j}) − 1| ≤ C N^{-n}` for all large `N`, then `a_0 ∈ 2πℤ` and
  `a_j = 0` for `1 ≤ j < n`.
-/

@[expose] public section

open Filter Topology Complex

noncomputable section

namespace RoundedClocksExt

theorem tendsto_poly_inv_nat (n : ℕ) (c : ℕ → ℝ) :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range (n + 1), c j * ((N : ℝ)⁻¹) ^ j) atTop (𝓝 (c 0)) := by
  have hc : Continuous (fun x : ℝ ↦ ∑ j ∈ Finset.range (n + 1), c j * x ^ j) := by fun_prop
  have h := (hc.tendsto 0).comp tendsto_inv_atTop_nhds_zero_nat
  have h0 : (∑ j ∈ Finset.range (n + 1), c j * (0 : ℝ) ^ j) = c 0 := by
    rw [Finset.sum_range_succ']; simp
  rw [h0] at h
  exact h

/-- **Uniqueness of asymptotic coefficients.** -/
theorem poly_coeff_eq_zero (n : ℕ) : ∀ (c : ℕ → ℝ) (C : ℝ) (N₀ : ℕ),
    (∀ N : ℕ, N₀ ≤ N → |∑ j ∈ Finset.range n, c j * ((N : ℝ)⁻¹) ^ j| ≤ C * ((N : ℝ)⁻¹) ^ n) →
    ∀ j < n, c j = 0 := by
  induction n with
  | zero => intro c C N₀ _ j hj; omega
  | succ n ih =>
    intro c C N₀ h
    have hb : Tendsto (fun N : ℕ ↦ C * ((N : ℝ)⁻¹) ^ (n + 1)) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_nhds_zero_nat.pow (n + 1)).const_mul C
      simpa using this
    have hc0 : c 0 = 0 := by
      have ht := (tendsto_poly_inv_nat n c).abs
      have hle : |c 0| ≤ 0 := le_of_tendsto_of_tendsto ht hb
        (eventually_atTop.2 ⟨N₀, fun N hN ↦ h N hN⟩)
      exact abs_nonpos_iff.1 hle
    have hrest : ∀ N : ℕ, max N₀ 1 ≤ N →
        |∑ j ∈ Finset.range n, c (j + 1) * ((N : ℝ)⁻¹) ^ j| ≤ C * ((N : ℝ)⁻¹) ^ n := by
      intro N hN
      have hx : 0 < (N : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (lt_of_lt_of_le one_pos (le_of_max_le_right hN)))
      have h1 := h N (le_of_max_le_left hN)
      have hs : ∑ j ∈ Finset.range (n + 1), c j * ((N : ℝ)⁻¹) ^ j =
          (N : ℝ)⁻¹ * ∑ j ∈ Finset.range n, c (j + 1) * ((N : ℝ)⁻¹) ^ j := by
        rw [Finset.sum_range_succ', hc0, Finset.mul_sum]
        simp only [zero_mul, add_zero, pow_succ]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hs, abs_mul, abs_of_pos hx, pow_succ] at h1
      exact le_of_mul_le_mul_left (by linarith [h1, show C * ((N : ℝ)⁻¹ ^ n * (N : ℝ)⁻¹) =
        (N : ℝ)⁻¹ * (C * (N : ℝ)⁻¹ ^ n) by ring]) hx
    intro j hj
    rcases j with _ | j
    · exact hc0
    · exact ih (fun j ↦ c (j + 1)) C (max N₀ 1) hrest j (by omega)

/-- **Uniqueness of asymptotic phases.** If the phase `Σ_{j<n} a_j N^{-j}` (with `n ≥ 1`) has
`|exp(i·phase) − 1| ≤ C N^{-n}` for all large `N`, then `exp(i a_0) = 1` and `a_j = 0` for `1 ≤ j < n`. -/
theorem phase_coeff_unique {n : ℕ} (a : ℕ → ℝ) (C : ℝ) (N₀ : ℕ)
    (h : ∀ N : ℕ, N₀ ≤ N →
      ‖Complex.exp (I * ((∑ j ∈ Finset.range (n + 1), a j * ((N : ℝ)⁻¹) ^ j : ℝ) : ℂ)) - 1‖ ≤
        C * ((N : ℝ)⁻¹) ^ (n + 1)) :
    Complex.exp (I * (a 0 : ℂ)) = 1 ∧ ∀ j, 1 ≤ j → j < n + 1 → a j = 0 := by
  set f : ℕ → ℝ := fun N ↦ ∑ j ∈ Finset.range (n + 1), a j * ((N : ℝ)⁻¹) ^ j with hf
  have hb : Tendsto (fun N : ℕ ↦ C * ((N : ℝ)⁻¹) ^ (n + 1)) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_nhds_zero_nat.pow (n + 1)).const_mul C
    simpa using this
  have hcont : Continuous (fun x : ℝ ↦ Complex.exp (I * (x : ℂ)) - 1) := by fun_prop
  have hlim : Tendsto (fun N ↦ Complex.exp (I * (f N : ℂ)) - 1) atTop (𝓝 (Complex.exp (I * (a 0 : ℂ)) - 1)) :=
    (hcont.tendsto _).comp (tendsto_poly_inv_nat n a)
  have hz : ‖Complex.exp (I * (a 0 : ℂ)) - 1‖ ≤ 0 :=
    le_of_tendsto_of_tendsto hlim.norm hb (eventually_atTop.2 ⟨N₀, fun N hN ↦ h N hN⟩)
  have he : Complex.exp (I * (a 0 : ℂ)) = 1 := sub_eq_zero.1 (norm_le_zero_iff.1 hz)
  refine ⟨he, ?_⟩
  -- the remainder `g = f − a₀` is small and `|g| ≤ (π/2)|e^{ig} − 1|`
  set g : ℕ → ℝ := fun N ↦ f N - a 0 with hg
  have hgt : Tendsto g atTop (𝓝 0) := by
    have := (tendsto_poly_inv_nat n a).sub_const (a 0)
    rw [sub_self] at this
    exact this
  have hgexp : ∀ N, Complex.exp (I * (g N : ℂ)) - 1 = (Complex.exp (I * (f N : ℂ)) - 1) * Complex.exp (-(I * (a 0 : ℂ))) := by
    intro N
    have : Complex.exp (-(I * (a 0 : ℂ))) = 1 := by rw [Complex.exp_neg, he, inv_one]
    rw [this, mul_one, hg]
    simp only [Complex.ofReal_sub, mul_sub, Complex.exp_sub, he, div_one]
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hgt.eventually (Metric.ball_mem_nhds (0 : ℝ) Real.pi_pos))
  have hbound : ∀ N : ℕ, max N₀ N₁ ≤ N →
      |∑ j ∈ Finset.range (n + 1), (if j = 0 then 0 else a j) * ((N : ℝ)⁻¹) ^ j| ≤
        (Real.pi / 2 * C) * ((N : ℝ)⁻¹) ^ (n + 1) := by
    intro N hN
    have hsum : ∑ j ∈ Finset.range (n + 1), (if j = 0 then 0 else a j) * ((N : ℝ)⁻¹) ^ j = g N := by
      simp only [hg, hf]
      rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun j ↦ a j * _)]
      simp
    rw [hsum]
    have hsmall : |g N| < Real.pi := by
      have := hN₁ N (le_of_max_le_right hN)
      simpa [Real.dist_eq] using this
    have hnorm : ‖Complex.exp (I * (g N : ℂ)) - 1‖ ≤ C * ((N : ℝ)⁻¹) ^ (n + 1) := by
      rw [hgexp N, norm_mul]
      have h1 : ‖Complex.exp (-(I * (a 0 : ℂ)))‖ = 1 := by
        rw [show -(I * (a 0 : ℂ)) = I * ((-a 0 : ℝ) : ℂ) by push_cast; ring]
        exact Complex.norm_exp_I_mul_ofReal _
      rw [h1, mul_one]
      exact h N (le_of_max_le_left hN)
    rw [Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_two] at hnorm
    -- `|g|/2 ≤ π/2` so `(2/π)·|g|/2 ≤ |sin(|g|/2)| = |sin(g/2)|`
    have hy0 : 0 ≤ |g N| / 2 := by positivity
    have hy1 : |g N| / 2 ≤ Real.pi / 2 := by linarith
    have hsin := Real.mul_le_sin hy0 hy1
    have hs : |Real.sin (g N / 2)| = Real.sin (|g N| / 2) := by
      rcases le_total 0 (g N) with h0 | h0
      · rw [abs_of_nonneg h0]
        exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_nonneg h0]))
      · rw [abs_of_nonpos h0, neg_div, Real.sin_neg]
        have hn := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(g N / 2)) (by linarith)
          (by linarith [abs_of_nonpos h0])
        rw [Real.sin_neg] at hn
        exact abs_of_nonpos (by linarith)
    rw [hs] at hnorm
    have hpi := Real.pi_pos
    have : 2 / Real.pi * (|g N| / 2) ≤ C * ((N : ℝ)⁻¹) ^ (n + 1) / 2 := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hpi] at this
    nlinarith
  intro j hj1 hj2
  have := poly_coeff_eq_zero (n + 1) _ _ _ hbound j hj2
  simpa [show j ≠ 0 by omega] using this

end RoundedClocksExt
