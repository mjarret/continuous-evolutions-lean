/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersHadamard

/-!
# `S(ad_X) κ̂(ad_X) = 1` for `‖ad_X‖ < 2π`, without Hermiticity

With the series forms `S(ad_X) = Σ_k m_k i^k ad_X^k` (`cellAvg_eq_tsum`) and `κ̂(ad_X) = Σ_n κ̂_n ad_X^n`
(`khatOp`), the identity `S(ad_X) κ̂(ad_X) Y = Y` (`cellAvg_khatOp`) is the Cauchy product of two absolutely
convergent series in the Banach algebra of operators on `𝕄` (`tsum_smul_pow_mul_tsum_smul_pow_eq_one`, in a
generic normed algebra), whose antidiagonal coefficient sums vanish because `M(y) · B(y) = 1` for the
moment series `M` and its inverse `B` (`sum_cellMoment_invMoment`, pass 3) and `κ̂ₙ = bₙ iⁿ`
(`khatCoeff_eq_invMoment_mul_I_pow`). This is the step "`-iS(ad_H) δE = iG^h`" of Theorem `exp`'s proof at
non-real `z`, where `H(z)` is not Hermitian.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter Metric
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

/-! ## The Cauchy product in a generic Banach algebra -/

section Generic

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- Two absolutely convergent power series in `a` whose coefficient sequences are inverse to each other
(`Σ_{i+j=N} sᵢ kⱼ = [N = 0]`) multiply to `1`. -/
theorem tsum_smul_pow_mul_tsum_smul_pow_eq_one {s k : ℕ → ℂ} {a : A}
    (hs : Summable fun n ↦ ‖s n • a ^ n‖) (hk : Summable fun n ↦ ‖k n • a ^ n‖)
    (hsk : ∀ N, ∑ ij ∈ Finset.antidiagonal N, s ij.1 * k ij.2 = if N = 0 then 1 else 0) :
    (∑' n, s n • a ^ n) * (∑' n, k n • a ^ n) = 1 := by
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs hk]
  have h : ∀ N, ∑ ij ∈ Finset.antidiagonal N, s ij.1 • a ^ ij.1 * k ij.2 • a ^ ij.2 =
      if N = 0 then (1 : A) else 0 := by
    intro N
    have e : ∀ ij ∈ Finset.antidiagonal N, s ij.1 • a ^ ij.1 * k ij.2 • a ^ ij.2 =
        (s ij.1 * k ij.2) • a ^ N := by
      intro ij hij
      rw [smul_mul_smul_comm, ← pow_add, Finset.mem_antidiagonal.mp hij]
    rw [Finset.sum_congr rfl e, ← Finset.sum_smul, hsk N]
    split_ifs with hN
    · subst hN; simp
    · simp
  simp_rw [h]
  rw [tsum_eq_single 0 fun N hN ↦ if_neg hN]
  simp

end Generic

section GenericEval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The product identity evaluated on a vector: `Σ sₙ aⁿ (Σ kₘ aᵐ Y) = Y`, for operators `a` on `E`. -/
theorem tsum_apply_tsum_apply_eq_self {s k : ℕ → ℂ} {a : E →L[ℂ] E}
    (hs : Summable fun n ↦ ‖s n • a ^ n‖) (hk : Summable fun n ↦ ‖k n • a ^ n‖)
    (hsk : ∀ N, ∑ ij ∈ Finset.antidiagonal N, s ij.1 * k ij.2 = if N = 0 then 1 else 0) (Y : E) :
    ∑' n, s n • (a ^ n) (∑' m, k m • (a ^ m) Y) = Y := by
  have hprod := tsum_smul_pow_mul_tsum_smul_pow_eq_one hs hk hsk
  have hK : (∑' m, k m • a ^ m) Y = ∑' m, k m • (a ^ m) Y := by
    have := (ContinuousLinearMap.apply ℂ E Y).map_tsum hk.of_norm
    simpa only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply] using this
  have hS : ∀ Z, (∑' n, s n • a ^ n) Z = ∑' n, s n • (a ^ n) Z := by
    intro Z
    have := (ContinuousLinearMap.apply ℂ E Z).map_tsum hs.of_norm
    simpa only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply] using this
  rw [← hK, ← hS, ← ContinuousLinearMap.mul_apply, hprod, ContinuousLinearMap.one_apply]

end GenericEval

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## The coefficients -/

/-- `κ̂ₙ = bₙ iⁿ`, with `bₙ` the coefficients of `(y/2)/sinh(y/2)` (`invMoment`). -/
theorem khatCoeff_eq_invMoment_mul_I_pow (n : ℕ) : (khatCoeff n : ℂ) = invMoment n * I ^ n := by
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp hn
    rw [khatCoeff_two_mul, invMoment_eq, pow_mul, I_sq]
    push_cast
    ring
  · rw [khatCoeff_odd hn, invMoment_eq, coeff_bernSeries_odd hn]
    simp

/-- The antidiagonal sums of `sₖ = mₖ iᵏ` and `κ̂ₙ` vanish except at `N = 0`. -/
theorem sum_antidiagonal_cellMoment_khatCoeff (N : ℕ) :
    ∑ ij ∈ Finset.antidiagonal N, (cellMoment ij.1 * I ^ ij.1) * (khatCoeff ij.2 : ℂ) =
      if N = 0 then 1 else 0 := by
  have e : ∀ ij ∈ Finset.antidiagonal N,
      (cellMoment ij.1 * I ^ ij.1) * (khatCoeff ij.2 : ℂ) = I ^ N * (cellMoment ij.1 * invMoment ij.2) := by
    intro ij hij
    rw [khatCoeff_eq_invMoment_mul_I_pow, ← Finset.mem_antidiagonal.mp hij, pow_add]
    ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
  cases N with
  | zero =>
    simp [cellMoment_zero, invMoment_zero]
  | succ n =>
    rw [if_neg (Nat.succ_ne_zero n)]
    have h := sum_cellMoment_invMoment n
    rw [← Finset.Nat.sum_antidiagonal_swap]
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ cellMoment j * invMoment i),
      Nat.succ_eq_add_one, h, mul_zero]

/-! ## The bound on the moments and the summability of the moment series -/

theorem norm_cellMoment_le (k : ℕ) : ‖cellMoment k‖ ≤ (1 / 2) ^ k / (k.factorial : ℝ) := by
  unfold cellMoment
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 / 2) ^ k / (k.factorial : ℝ))
    fun τ hτ ↦ ?_).trans (le_of_eq ?_)
  · rw [uIoc_of_le (by norm_num)] at hτ
    have hτ' : |τ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hτ.1], hτ.2⟩
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    gcongr
  · norm_num

/-- `Σ_k ‖mₖ iᵏ aᵏ‖ < ∞` for every `a` with `‖aᵏ‖ ≤ rᵏ` (entire series). -/
theorem summable_norm_cellMoment_smul_pow {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {a : A} {r : ℝ} (ha : ∀ k, ‖a ^ k‖ ≤ r ^ k) :
    Summable fun k ↦ ‖(cellMoment k * I ^ k) • a ^ k‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (Real.summable_pow_div_factorial (r / 2))
  rw [norm_smul, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one]
  calc ‖cellMoment k‖ * ‖a ^ k‖ ≤ (1 / 2) ^ k / (k.factorial : ℝ) * r ^ k :=
        mul_le_mul (norm_cellMoment_le k) (ha k) (norm_nonneg _) (by positivity)
    _ = (r / 2) ^ k / (k.factorial : ℝ) := by rw [div_pow, div_pow, one_pow]; ring

/-! ## The identity -/

/-- **`S(ad_X) κ̂(ad_X) Y = Y` for `‖ad_X‖ < 2π`** (no Hermiticity): the cell average inverts `κ̂(ad_X)`. -/
theorem cellAvg_khatOp [NeZero d] {X : 𝕄} (hX : ‖adL X‖ < 2 * π) (Y : 𝕄) :
    cellAvg X (khatOp X Y) = Y := by
  -- the two operator series
  have hs : Summable fun k ↦ ‖(cellMoment k * I ^ k) • adL X ^ k‖ :=
    summable_norm_cellMoment_smul_pow (A := 𝕄 →L[ℂ] 𝕄) (a := adL X) (r := ‖adL X‖)
      (fun k ↦ norm_pow_le (adL X) k)
  have hk : Summable fun n ↦ ‖(khatCoeff n : ℂ) • adL X ^ n‖ :=
    nonnegativeSeries_khatCoeff.summable_norm (A := 𝕄 →L[ℂ] 𝕄) (a := adL X) (r := ‖adL X‖)
      (le_refl ‖adL X‖) hX
  rw [cellAvg_eq_tsum, khatOp, commutatorSeries_eq_tsum nonnegativeSeries_khatCoeff X Y hX]
  exact tsum_apply_tsum_apply_eq_self (E := 𝕄) hs hk sum_antidiagonal_cellMoment_khatCoeff Y

end RoundedClocksExt
