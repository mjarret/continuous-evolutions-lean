/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersKhatInverse

/-!
# The closed form `κ̂(w) · sin(w/2)/(w/2) = 1`

The constant `κ̂' = κ̂(w')` of Theorem `exp` is `khatScalar w' = Σ κ̂ₙ w'ⁿ`. This file identifies it with the
note's closed form `κ̂(x) = (x/2)/sin(x/2) = 1/S(x)`, `S = cellSinc`: for `|x| < 2π`,
`(khatScalar x : ℂ) * cellSinc x = 1` (`khatScalar_mul_cellSinc`). The proof is the scalar Cauchy product of
`cellSinc x = Σ_k m_k (ix)^k` (`cellSinc_eq_tsum`, termwise integration of the exponential series) with
`Σ κ̂ₙ xⁿ`, whose antidiagonal sums vanish by `sum_antidiagonal_cellMoment_khatCoeff`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter Metric
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

/-- `S(x) = ∫_{-1/2}^{1/2} e^{iτx} dτ = Σ_k m_k (ix)^k`. -/
theorem cellSinc_eq_tsum (x : ℝ) : cellSinc x = ∑' k : ℕ, cellMoment k * (I * x) ^ k := by
  have hexp : ∀ τ : ℝ, Complex.exp (I * τ * x) =
      ∑' k : ℕ, (I * τ * x) ^ k / (k.factorial : ℂ) := by
    intro τ
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  let f : ℕ → C(ℝ, ℂ) := fun k ↦ ⟨fun τ ↦ (I * τ * x) ^ k / (k.factorial : ℂ), by fun_prop⟩
  have hf_sum : Summable fun k ↦
      ‖(f k).restrict (⟨uIcc (-1 / 2 : ℝ) (1 / 2), isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (Real.summable_pow_div_factorial (|x| / 2))
    rw [ContinuousMap.norm_le _ (by positivity)]
    rintro ⟨τ, hτ⟩
    have hτ2 : τ ∈ uIcc (-1 / 2 : ℝ) (1 / 2) := hτ
    rw [uIcc_of_le (by norm_num)] at hτ2
    have hτ' : |τ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hτ2.1], hτ2.2⟩
    simp only [f, ContinuousMap.restrict_apply, ContinuousMap.coe_mk]
    rw [norm_div, norm_pow, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_natCast]
    calc (|τ| * |x|) ^ k / (k.factorial : ℝ) ≤ (1 / 2 * |x|) ^ k / (k.factorial : ℝ) := by gcongr
      _ = (|x| / 2) ^ k / (k.factorial : ℝ) := by ring
  have hswap := intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm
    (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) hf_sum
  unfold cellSinc
  rw [intervalIntegral.integral_congr fun τ _ ↦ hexp τ]
  have e : ∀ τ : ℝ, (∑' k : ℕ, (I * τ * x) ^ k / (k.factorial : ℂ)) = ∑' k, f k τ := fun τ ↦ rfl
  simp_rw [e]
  rw [← hswap]
  congr 1
  funext k
  show (∫ τ in (-1 / 2 : ℝ)..(1 / 2), (I * τ * x) ^ k / (k.factorial : ℂ)) = cellMoment k * (I * x) ^ k
  have e2 : ∀ τ : ℝ, (I * τ * x) ^ k / (k.factorial : ℂ) =
      (I * x) ^ k * ((τ ^ k / k.factorial : ℝ) : ℂ) := by
    intro τ
    push_cast
    rw [show I * τ * x = (I * x) * τ by ring, mul_pow]
    ring
  simp_rw [e2]
  rw [intervalIntegral.integral_const_mul, cellMoment, mul_comm]

/-- **The closed form:** `κ̂(x) · S(x) = 1` for `|x| < 2π`, i.e. `κ̂(x) = (x/2)/sin(x/2)`. -/
theorem khatScalar_mul_cellSinc {x : ℝ} (hx : |x| < 2 * π) : (khatScalar x : ℂ) * cellSinc x = 1 := by
  have hs : Summable fun n ↦ ‖(khatCoeff n : ℂ) * (x : ℂ) ^ n‖ := by
    have := nonnegativeSeries_khatCoeff.converges |x| (abs_nonneg x) hx
    refine this.congr fun n ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (khatCoeff_nonneg n), norm_pow,
      Complex.norm_real, Real.norm_eq_abs]
  have hk : Summable fun k ↦ ‖(cellMoment k * I ^ k) * (x : ℂ) ^ k‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (Real.summable_pow_div_factorial (|x| / 2))
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one, norm_pow, Complex.norm_real,
      Real.norm_eq_abs]
    calc ‖cellMoment k‖ * |x| ^ k ≤ (1 / 2) ^ k / (k.factorial : ℝ) * |x| ^ k := by
          gcongr
          exact norm_cellMoment_le k
      _ = (|x| / 2) ^ k / (k.factorial : ℝ) := by rw [div_pow, div_pow, one_pow]; ring
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hk hs
  have h1 : (khatScalar x : ℂ) = ∑' n, (khatCoeff n : ℂ) * (x : ℂ) ^ n := by
    unfold khatScalar scalarSeries
    rw [Complex.ofReal_tsum]
    push_cast
    rfl
  have h2 : cellSinc x = ∑' k, (cellMoment k * I ^ k) * (x : ℂ) ^ k := by
    rw [cellSinc_eq_tsum]
    congr 1
    funext k
    rw [mul_pow]
    ring
  rw [h1, h2, mul_comm, hprod]
  have h3 : ∀ N, ∑ ij ∈ Finset.antidiagonal N,
      (cellMoment ij.1 * I ^ ij.1) * (x : ℂ) ^ ij.1 * ((khatCoeff ij.2 : ℂ) * (x : ℂ) ^ ij.2) =
        if N = 0 then 1 else 0 := by
    intro N
    have e : ∀ ij ∈ Finset.antidiagonal N,
        (cellMoment ij.1 * I ^ ij.1) * (x : ℂ) ^ ij.1 * ((khatCoeff ij.2 : ℂ) * (x : ℂ) ^ ij.2) =
          ((cellMoment ij.1 * I ^ ij.1) * (khatCoeff ij.2 : ℂ)) * (x : ℂ) ^ N := by
      intro ij hij
      rw [← Finset.mem_antidiagonal.mp hij, pow_add]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.sum_mul, sum_antidiagonal_cellMoment_khatCoeff]
    split_ifs with hN
    · subst hN; simp
    · simp
  simp_rw [h3]
  rw [tsum_eq_single 0 fun N hN ↦ if_neg hN]
  simp

end RoundedClocksExt
