/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDiscreteNFExtension
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Target G3: Euler–Maclaurin for flat-ended functions

The phases of the discrete normal form are Riemann sums `∑_{k<N} ℓ(k/N)` of smooth functions. For the passage to
integrals (normalform.tex, sec:discretenf) one needs: if all derivatives of positive order of `ℓ` agree at the two ends
(e.g. vanish there, as at flat ends), the trapezoidal sum equals `N ∫₀¹ ℓ` up to `O(N^{-m})` for every `m`.

The proof is the classical one: on each cell `[k/N,(k+1)/N]` integrate by parts against the Bernoulli kernels
`q_m = B_m/m!` (`q_1(x) = x - 1/2`, `q_{m+1}' = q_m`, `q_m(0) = q_m(1)` for `m ≥ 2`); the boundary terms telescope to
`q_{m+1}(0)(ℓ^{(m)}(1) - ℓ^{(m)}(0)) = 0`.

* `emq`: the kernel `q_m`; `hasDerivAt_emq`, `emq_one_eq_zero`, `emq_zero`, `emq_one`;
* `cell_ibp`: integration by parts on one cell;
* `trapR_one`, `trapR_succ`: the trapezoidal error is `N^{-1} R_1`, and `R_{j+1} = -N R_j` under flatness at order `j`;
* `trapezoid_flat`: `‖∑_{k<N} ℓ(k/N) + (ℓ(1) - ℓ(0))/2 - N ∫₀¹ ℓ‖ ≤ C / N^m`;
* `riemann_flat`: if also `ℓ(1) = ℓ(0)`, `‖∑_{k<N} ℓ(k/N) - N ∫₀¹ ℓ‖ ≤ C / N^m`.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Topology ContDiff
open Set

noncomputable section

namespace RoundedClocksExt

/-- The Bernoulli kernel `q_m = B_m / m!` on `ℝ`. -/
def emq (m : ℕ) (x : ℝ) : ℝ :=
  ((Polynomial.bernoulli m).map (algebraMap ℚ ℝ)).eval x / (m.factorial : ℝ)

theorem continuous_emq (m : ℕ) : Continuous (emq m) :=
  ((Polynomial.bernoulli m).map (algebraMap ℚ ℝ)).continuous.div_const _

theorem hasDerivAt_emq (m : ℕ) (x : ℝ) : HasDerivAt (emq (m + 1)) (emq m x) x := by
  unfold emq
  have hd : ((Polynomial.bernoulli (m + 1)).map (algebraMap ℚ ℝ)).derivative
      = ((m : Polynomial ℝ) + 1) * (Polynomial.bernoulli m).map (algebraMap ℚ ℝ) := by
    rw [Polynomial.derivative_map, Polynomial.derivative_bernoulli_add_one]
    simp
  have h := (((Polynomial.bernoulli (m + 1)).map (algebraMap ℚ ℝ)).hasDerivAt x).div_const
    ((m + 1).factorial : ℝ)
  rw [hd] at h
  convert h using 1
  rw [Polynomial.eval_mul]
  simp only [Polynomial.eval_add, Polynomial.eval_natCast, Polynomial.eval_one, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ]
  have h1 : (m.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((m : ℝ) + 1) * (m.factorial : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff h1 h2]
  ring

theorem emq_one_eq_zero {m : ℕ} (hm : m ≠ 1) : emq m 1 = emq m 0 := by
  unfold emq
  rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.eval₂_at_one, Polynomial.eval₂_at_zero,
    Polynomial.coeff_zero_eq_eval_zero, Polynomial.bernoulli_eval_one, Polynomial.bernoulli_eval_zero,
    bernoulli_eq_bernoulli'_of_ne_one hm]

theorem emq_zero (x : ℝ) : emq 0 x = 1 := by
  norm_num [emq, Polynomial.bernoulli_zero]

theorem emq_one (x : ℝ) : emq 1 x = x - 1 / 2 := by
  norm_num [emq, Polynomial.bernoulli_one]

variable {f : ℝ → ℂ}

/-- Integration by parts on one cell `[k/N, (k+1)/N]`, rescaled to `[0,1]`. -/
theorem cell_ibp (hf : ContDiff ℝ ∞ f) (j : ℕ) {N : ℕ} (hN : 0 < N) (k : ℝ) :
    ∫ x in (0 : ℝ)..1, (emq (j + 1) x : ℂ) * iteratedDeriv (j + 1) f ((k + x) / N) =
      (emq (j + 1) 1 : ℂ) * ((N : ℂ) * iteratedDeriv j f ((k + 1) / N))
        - (emq (j + 1) 0 : ℂ) * ((N : ℂ) * iteratedDeriv j f (k / N))
        - (N : ℂ) * ∫ x in (0 : ℝ)..1, (emq j x : ℂ) * iteratedDeriv j f ((k + x) / N) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hF : ∀ y, HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f y) y := by
    intro y
    have hd : Differentiable ℝ (iteratedDeriv j f) :=
      (hf.of_le (by exact_mod_cast le_top) : ContDiff ℝ (j + 1) f).differentiable_iteratedDeriv' j
    rw [iteratedDeriv_succ]
    exact (hd y).hasDerivAt
  have hv : ∀ x, HasDerivAt (fun x => (N : ℂ) * iteratedDeriv j f ((k + x) / N))
      (iteratedDeriv (j + 1) f ((k + x) / N)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => (k + x) / N) (1 / N) x :=
      ((hasDerivAt_id' x).const_add k).div_const (N : ℝ)
    have h2 := ((hF ((k + x) / N)).scomp x h1).const_mul (N : ℂ)
    convert h2 using 1
    rw [Complex.real_smul, ← mul_assoc]
    push_cast
    rw [mul_one_div_cancel (by exact_mod_cast hN.ne'), one_mul]
  have hcont : Continuous fun x : ℝ => iteratedDeriv (j + 1) f ((k + x) / N) :=
    (hf.continuous_iteratedDeriv (j + 1) (by exact_mod_cast le_top)).comp
      ((continuous_const.add continuous_id).div_const _)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
    (u := fun x => (emq (j + 1) x : ℂ)) (u' := fun x => (emq j x : ℂ))
    (v := fun x => (N : ℂ) * iteratedDeriv j f ((k + x) / N))
    (v' := fun x => iteratedDeriv (j + 1) f ((k + x) / N))
    (fun x _ => (hasDerivAt_emq j x).ofReal_comp) (fun x _ => hv x)
    ((Complex.continuous_ofReal.comp (continuous_emq j)).intervalIntegrable _ _)
    (hcont.intervalIntegrable _ _)
  simp only [add_zero] at hibp
  rw [hibp]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext x
  ring

/-- The rescaled remainder `R_m = ∑_k ∫₀¹ q_m(x) ℓ^{(m)}((k+x)/N) dx`. -/
def trapR (f : ℝ → ℂ) (N m : ℕ) : ℂ :=
  ∑ k ∈ Finset.range N, ∫ x in (0 : ℝ)..1, (emq m x : ℂ) * iteratedDeriv m f (((k : ℝ) + x) / N)

/-- `R_{j+1} = -N R_j` when `ℓ^{(j)}(1) = ℓ^{(j)}(0)`, `j ≥ 1`. -/
theorem trapR_succ (hf : ContDiff ℝ ∞ f) {N : ℕ} (hN : 0 < N) {j : ℕ} (hj : 1 ≤ j)
    (hflat : iteratedDeriv j f 1 = iteratedDeriv j f 0) :
    trapR f N (j + 1) = -(N : ℂ) * trapR f N j := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  unfold trapR
  simp_rw [cell_ibp hf j hN, emq_one_eq_zero (m := j + 1) (by omega)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have htel := Finset.sum_range_sub
    (fun k : ℕ => (emq (j + 1) 0 : ℂ) * ((N : ℂ) * iteratedDeriv j f ((k : ℝ) / N))) N
  push_cast at htel
  rw [htel, div_self hNr.ne', zero_div, hflat, sub_self, zero_sub, neg_mul]

/-- The trapezoidal error is `N^{-1} R_1`. -/
theorem trapR_one (hf : ContDiff ℝ ∞ f) {N : ℕ} (hN : 0 < N) :
    trapR f N 1 = (N : ℂ) * (∑ k ∈ Finset.range N, f ((k : ℝ) / N) + (f 1 - f 0) / 2
      - (N : ℂ) * ∫ x in (0 : ℝ)..1, f x) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hcell : ∀ k : ℝ, ∫ x in (0 : ℝ)..1, (emq 1 x : ℂ) * iteratedDeriv 1 f ((k + x) / N) =
      (1 / 2 : ℂ) * ((N : ℂ) * f ((k + 1) / N)) - (-1 / 2 : ℂ) * ((N : ℂ) * f (k / N))
        - (N : ℂ) * ((N : ℂ) * ∫ x in k / N..(k + 1) / N, f x) := by
    intro k
    have h := cell_ibp hf 0 hN k
    simp only [zero_add, emq_zero, iteratedDeriv_zero, Complex.ofReal_one, one_mul] at h
    rw [h, emq_one, emq_one]
    have hsub : ∫ x in (0 : ℝ)..1, f ((k + x) / N) = (N : ℂ) * ∫ x in k / N..(k + 1) / N, f x := by
      have e : (fun x : ℝ => f ((k + x) / N)) = fun x => f (x / N + k / N) := by
        funext x; congr 1; ring
      rw [e, intervalIntegral.integral_comp_div_add f (by exact_mod_cast hN.ne') (k / N), zero_div, zero_add,
        show (1 : ℝ) / N + k / N = (k + 1) / N by ring, Complex.real_smul, Complex.ofReal_natCast]
    rw [hsub]
    push_cast
    ring
  unfold trapR
  simp_rw [hcell]
  have hint : ∀ k < N, IntervalIntegrable f MeasureTheory.volume ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N) :=
    fun k _ => (hf.continuous.intervalIntegrable _ _)
  have hadj := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ) / N) hint
  push_cast at hadj
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hadj, zero_div,
    div_self hNr.ne']
  have htel := Finset.sum_range_sub (fun k : ℕ => f ((k : ℝ) / N)) N
  push_cast at htel
  rw [div_self hNr.ne', zero_div] at htel
  have hsplit : ∀ k : ℕ, (1 / 2 : ℂ) * ((N : ℂ) * f (((k : ℝ) + 1) / N)) - (-1 / 2 : ℂ) * ((N : ℂ) * f ((k : ℝ) / N))
      = (N / 2 : ℂ) * (f (((k : ℝ) + 1) / N) - f ((k : ℝ) / N)) + (N : ℂ) * f ((k : ℝ) / N) := by
    intro k; ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htel]
  ring

/-- **Euler–Maclaurin for flat-ended functions.** If `ℓ` is smooth and `ℓ^{(j)}(1) = ℓ^{(j)}(0)` for
`1 ≤ j ≤ m` (e.g. all these derivatives vanish at both ends), then the left Riemann sum corrected by the end
term, i.e. the trapezoidal sum, equals `N ∫₀¹ ℓ` up to `C N^{-m}`. -/
theorem trapezoid_flat (hf : ContDiff ℝ ∞ f) (m : ℕ)
    (hflat : ∀ j, 1 ≤ j → j ≤ m → iteratedDeriv j f 1 = iteratedDeriv j f 0) :
    ∃ C, ∀ N : ℕ, 0 < N →
      ‖∑ k ∈ Finset.range N, f ((k : ℝ) / N) + (f 1 - f 0) / 2 - (N : ℂ) * ∫ x in (0 : ℝ)..1, f x‖
        ≤ C / (N : ℝ) ^ m := by
  obtain ⟨Q, hQ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_emq (m + 1)).continuousOn
  obtain ⟨F, hF⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hf.continuous_iteratedDeriv (m + 1) (by exact_mod_cast le_top)).continuousOn
  refine ⟨Q * F, fun N hN => ?_⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set E := ∑ k ∈ Finset.range N, f ((k : ℝ) / N) + (f 1 - f 0) / 2 - (N : ℂ) * ∫ x in (0 : ℝ)..1, f x
  -- iterate the recursion
  have hiter : ∀ i ≤ m, trapR f N (i + 1) = (-(N : ℂ)) ^ i * trapR f N 1 := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      rw [trapR_succ hf hN (by omega) (hflat (i + 1) (by omega) hi), ih (by omega), pow_succ]
      ring
  have hR : trapR f N (m + 1) = (-(N : ℂ)) ^ m * ((N : ℂ) * E) := by
    rw [hiter m le_rfl, trapR_one hf hN]
  -- bound the remainder
  have hcellb : ∀ k ∈ Finset.range N, ‖∫ x in (0 : ℝ)..1, (emq (m + 1) x : ℂ) *
      iteratedDeriv (m + 1) f (((k : ℝ) + x) / N)‖ ≤ Q * F := by
    intro k hk
    have hk' : (k : ℝ) + 1 ≤ N := by
      have := Finset.mem_range.mp hk
      exact_mod_cast this
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := Q * F)
      (f := fun x => (emq (m + 1) x : ℂ) * iteratedDeriv (m + 1) f (((k : ℝ) + x) / N)) (by
        intro x hx
        rw [Set.uIoc_of_le zero_le_one] at hx
        have hx0 : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
        have hy : ((k : ℝ) + x) / N ∈ Icc (0 : ℝ) 1 := by
          constructor
          · exact div_nonneg (by linarith [hx.1, (Nat.cast_nonneg k : (0:ℝ) ≤ k)]) hNr.le
          · rw [div_le_one hNr]; linarith [hx.2]
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul (hQ x hx0) (hF _ hy) (norm_nonneg _) ((norm_nonneg _).trans (hQ x hx0)))
    simpa using this
  have hRb : ‖trapR f N (m + 1)‖ ≤ N * (Q * F) := by
    unfold trapR
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum hcellb).trans ?_
    simp
  rw [hR, norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_natCast] at hRb
  rw [le_div_iff₀ (pow_pos hNr m)]
  have h3 : (N : ℝ) * (‖E‖ * (N : ℝ) ^ m) ≤ N * (Q * F) := by
    calc (N : ℝ) * (‖E‖ * (N : ℝ) ^ m) = (N : ℝ) ^ m * ((N : ℝ) * ‖E‖) := by ring
      _ ≤ N * (Q * F) := hRb
  exact le_of_mul_le_mul_left h3 hNr

/-- The left Riemann sum of a smooth function whose value and derivatives of order `1..m` agree at the two ends
(e.g. the phase densities `ℓ_{n,p}`, which vanish to infinite order at flat ends) is `N ∫₀¹ ℓ + O(N^{-m})`. -/
theorem riemann_flat (hf : ContDiff ℝ ∞ f) (m : ℕ) (h0 : f 1 = f 0)
    (hflat : ∀ j, 1 ≤ j → j ≤ m → iteratedDeriv j f 1 = iteratedDeriv j f 0) :
    ∃ C, ∀ N : ℕ, 0 < N →
      ‖∑ k ∈ Finset.range N, f ((k : ℝ) / N) - (N : ℂ) * ∫ x in (0 : ℝ)..1, f x‖ ≤ C / (N : ℝ) ^ m := by
  obtain ⟨C, hC⟩ := trapezoid_flat hf m hflat
  refine ⟨C, fun N hN => ?_⟩
  have := hC N hN
  rwa [h0, sub_self, zero_div, add_zero] at this

end RoundedClocksExt
