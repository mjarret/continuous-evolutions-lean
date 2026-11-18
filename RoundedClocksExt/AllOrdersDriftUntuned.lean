/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDriftPartial

/-!
# the untuned expansion (former eq:untuned of samples.tex; in the current proof the corresponding display is eq:duh), the frame step (item (11))

The paper removes `Φ₁ = i[A, H_φ]` by the frame `e^{-iA/T}`. Here the frame is truncated at second order and applied in the
interaction picture: with `W` the evolution of `T H` and `Z` that of `T H + Φ₁ + T⁻¹ Φ₂` (slow time `s ∈ [0, 1]`), and
`F = 1 − (i/T) A − A²/(2T²)`, the function `Ω̂ = W⁻¹ F Z` has derivative `W⁻¹ E Z` with
`E + (i/T) Y₀ = −(A'A + AA')/(2T²) − A²[A,H]/(2T²) − AΦ₂/T² + iA²Φ₂/(2T³)` (`frame_identity`), where
`Y₀ = Φ₂ + ½[A,[A,H]] + A'`. No derivative of a matrix exponential is needed. Since `A = 0` at both ends,
`W(1)⁻¹ Z(1) = 1 − (i/T) ∫₀¹ W⁻¹ Y₀ W + O(T⁻²)` (`frame_expansion`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The algebra of the truncated frame (checked symbolically; `c` is `T`). -/
theorem frame_identity (A A' H P : 𝕄) (c : ℂ) (hc : c ≠ 0) :
    (c * I) • (H * (1 - (c⁻¹ * I) • A - (2 * c ^ 2)⁻¹ • (A * A))) +
      (-(c⁻¹ * I) • A' - (2 * c ^ 2)⁻¹ • (A' * A + A * A')) -
      I • ((1 - (c⁻¹ * I) • A - (2 * c ^ 2)⁻¹ • (A * A)) * (c • H + I • (A * H - H * A) + c⁻¹ • P)) +
      (c⁻¹ * I) • (P + (1 / 2 : ℂ) • (A * (A * H - H * A) - (A * H - H * A) * A) + A') =
    -(2 * c ^ 2)⁻¹ • (A' * A + A * A') - (2 * c ^ 2)⁻¹ • (A * A * (A * H - H * A)) - (c ^ 2)⁻¹ • (A * P) +
      ((2 * c ^ 3)⁻¹ * I) • (A * A * P) := by
  simp only [mul_add, mul_sub, sub_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, smul_add,
    smul_sub, smul_smul, Matrix.mul_assoc, neg_smul]
  match_scalars <;> field_simp <;> ring_nf <;> (try simp only [Complex.I_sq]) <;> (try ring_nf) <;>
    first | linear_combination (2 * I) * Complex.I_sq | linear_combination (-2 * I) * Complex.I_sq

/-- The fundamental theorem of calculus as an estimate: derivative inside, continuity on the closed interval. -/
theorem norm_sub_sub_integral_le' {F f g : ℝ → 𝕄} {a b ε : ℝ} (hab : a ≤ b) (hFc : ContinuousOn F (Icc a b))
    (hF : ∀ s ∈ Ioo a b, HasDerivAt F (f s) s) (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b))
    (hfg : ∀ s ∈ Icc a b, ‖f s - g s‖ ≤ ε) : ‖F b - F a - ∫ s in a..b, g s‖ ≤ ε * (b - a) := by
  have hfi : IntervalIntegrable f volume a b := hfc.intervalIntegrable_of_Icc hab
  have hgi : IntervalIntegrable g volume a b := hgc.intervalIntegrable_of_Icc hab
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hFc hF hfi,
    ← intervalIntegral.integral_sub hfi hgi]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (f := fun s ↦ f s - g s)
    (C := ε) (fun s hs ↦ hfg s (by rw [uIoc_of_le hab] at hs; exact Ioc_subset_Icc_self hs))
  rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at this

/-- The derivative of `W⁻¹ F Z` minus `−(i/T) W⁻¹ Y₀ Z` is `W⁻¹ R Z`, pointwise. -/
theorem frame_deriv_eq (Ws Zs A A' H P : 𝕄) (c : ℂ) (hc : c ≠ 0) :
    ((c * I) • (star Ws * H) * (1 - (c⁻¹ * I) • A - (2 * c ^ 2)⁻¹ • (A * A)) +
        star Ws * (-(c⁻¹ * I) • A' - (2 * c ^ 2)⁻¹ • (A' * A + A * A'))) * Zs +
      star Ws * (1 - (c⁻¹ * I) • A - (2 * c ^ 2)⁻¹ • (A * A)) *
        (-I • ((c • H + I • (A * H - H * A) + c⁻¹ • P) * Zs)) -
      -(c⁻¹ * I) • (star Ws * (P + (1 / 2 : ℂ) • (A * (A * H - H * A) - (A * H - H * A) * A) + A') * Zs) =
    star Ws * (-(2 * c ^ 2)⁻¹ • (A' * A + A * A') - (2 * c ^ 2)⁻¹ • (A * A * (A * H - H * A)) -
      (c ^ 2)⁻¹ • (A * P) + ((2 * c ^ 3)⁻¹ * I) • (A * A * P)) * Zs := by
  rw [← frame_identity A A' H P c hc]
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, Matrix.mul_assoc, neg_smul,
    smul_add, smul_sub, sub_neg_eq_add, neg_mul, mul_neg, smul_smul, mul_one, one_mul]
  module

theorem norm_frameR_le (A A' H P : 𝕄) {T a a' h p : ℝ} (hT : 1 ≤ T) (ha : ‖A‖ ≤ a) (ha' : ‖A'‖ ≤ a')
    (hh : ‖H‖ ≤ h) (hp : ‖P‖ ≤ p) :
    ‖-(2 * (T : ℂ) ^ 2)⁻¹ • (A' * A + A * A') - (2 * (T : ℂ) ^ 2)⁻¹ • (A * A * (A * H - H * A)) -
      ((T : ℂ) ^ 2)⁻¹ • (A * P) + ((2 * (T : ℂ) ^ 3)⁻¹ * I) • (A * A * P)‖ ≤
      (a * a' + a ^ 3 * h + a * p + a ^ 2 * p) / T ^ 2 := by
  have hT0 : 0 < T := by linarith
  have hcn : ‖(T : ℂ)‖ = T := by rw [Complex.norm_real, Real.norm_of_nonneg hT0.le]
  have a0 : 0 ≤ a := (norm_nonneg _).trans ha
  have a'0 : 0 ≤ a' := (norm_nonneg _).trans ha'
  have h0 : 0 ≤ h := (norm_nonneg _).trans hh
  have p0 : 0 ≤ p := (norm_nonneg _).trans hp
  have nAA : ‖A * A‖ ≤ a ^ 2 := (norm_mul_le _ _).trans (by nlinarith [norm_nonneg A])
  have n1 : ‖A' * A + A * A'‖ ≤ 2 * (a * a') := by
    refine (norm_add_le _ _).trans ?_
    have := norm_mul_le A' A; have := norm_mul_le A A'
    nlinarith [norm_nonneg A, norm_nonneg A', mul_le_mul ha' ha (norm_nonneg _) a'0,
      mul_le_mul ha ha' (norm_nonneg _) a0]
  have nC : ‖A * H - H * A‖ ≤ 2 * (a * h) := by
    refine (norm_sub_le _ _).trans ?_
    have := norm_mul_le A H; have := norm_mul_le H A
    nlinarith [norm_nonneg A, norm_nonneg H, mul_le_mul ha hh (norm_nonneg _) a0,
      mul_le_mul hh ha (norm_nonneg _) h0]
  have n2 : ‖A * A * (A * H - H * A)‖ ≤ 2 * (a ^ 3 * h) := by
    refine (norm_mul_le _ _).trans ?_
    have := mul_le_mul nAA nC (norm_nonneg _) (sq_nonneg a)
    nlinarith
  have n3 : ‖A * P‖ ≤ a * p := (norm_mul_le _ _).trans (mul_le_mul ha hp (norm_nonneg _) a0)
  have n4 : ‖A * A * P‖ ≤ a ^ 2 * p := (norm_mul_le _ _).trans (mul_le_mul nAA hp (norm_nonneg _) (sq_nonneg a))
  have hT2 : 0 < T ^ 2 := by positivity
  have t1 : ‖-(2 * (T : ℂ) ^ 2)⁻¹ • (A' * A + A * A')‖ ≤ a * a' / T ^ 2 := by
    rw [norm_smul, norm_neg, norm_inv, norm_mul, norm_pow, hcn, Complex.norm_two]
    rw [le_div_iff₀ hT2]
    have := mul_le_mul_of_nonneg_left n1 (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * T ^ 2))
    calc (2 * T ^ 2)⁻¹ * ‖A' * A + A * A'‖ * T ^ 2 ≤ (2 * T ^ 2)⁻¹ * (2 * (a * a')) * T ^ 2 :=
          mul_le_mul_of_nonneg_right this hT2.le
      _ = a * a' := by field_simp
  have t2 : ‖(2 * (T : ℂ) ^ 2)⁻¹ • (A * A * (A * H - H * A))‖ ≤ a ^ 3 * h / T ^ 2 := by
    rw [norm_smul, norm_inv, norm_mul, norm_pow, hcn, Complex.norm_two]
    rw [le_div_iff₀ hT2]
    have := mul_le_mul_of_nonneg_left n2 (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * T ^ 2))
    calc (2 * T ^ 2)⁻¹ * ‖A * A * (A * H - H * A)‖ * T ^ 2 ≤ (2 * T ^ 2)⁻¹ * (2 * (a ^ 3 * h)) * T ^ 2 :=
          mul_le_mul_of_nonneg_right this hT2.le
      _ = a ^ 3 * h := by field_simp
  have t3 : ‖((T : ℂ) ^ 2)⁻¹ • (A * P)‖ ≤ a * p / T ^ 2 := by
    rw [norm_smul, norm_inv, norm_pow, hcn, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right n3 hT2.le
  have t4 : ‖((2 * (T : ℂ) ^ 3)⁻¹ * I) • (A * A * P)‖ ≤ a ^ 2 * p / T ^ 2 := by
    rw [norm_smul, norm_mul, Complex.norm_I, mul_one, norm_inv, norm_mul, norm_pow, hcn, Complex.norm_two]
    rw [le_div_iff₀ hT2]
    have hT3 : T ^ 2 ≤ 2 * T ^ 3 := by nlinarith
    have hq : (2 * T ^ 3)⁻¹ * T ^ 2 ≤ 1 := by
      rw [inv_mul_le_iff₀ (by positivity)]; linarith
    calc (2 * T ^ 3)⁻¹ * ‖A * A * P‖ * T ^ 2 = ((2 * T ^ 3)⁻¹ * T ^ 2) * ‖A * A * P‖ := by ring
      _ ≤ 1 * (a ^ 2 * p) := mul_le_mul hq n4 (norm_nonneg _) zero_le_one
      _ = a ^ 2 * p := one_mul _
  calc _ ≤ ‖-(2 * (T : ℂ) ^ 2)⁻¹ • (A' * A + A * A')‖ + ‖(2 * (T : ℂ) ^ 2)⁻¹ • (A * A * (A * H - H * A))‖ +
        ‖((T : ℂ) ^ 2)⁻¹ • (A * P)‖ + ‖((2 * (T : ℂ) ^ 3)⁻¹ * I) • (A * A * P)‖ := by
        set X₁ := -(2 * (T : ℂ) ^ 2)⁻¹ • (A' * A + A * A')
        set X₂ := (2 * (T : ℂ) ^ 2)⁻¹ • (A * A * (A * H - H * A))
        set X₃ := ((T : ℂ) ^ 2)⁻¹ • (A * P)
        set X₄ := ((2 * (T : ℂ) ^ 3)⁻¹ * I) • (A * A * P)
        have e1 := norm_add_le (X₁ - X₂ - X₃) X₄
        have e2 := norm_sub_le (X₁ - X₂) X₃
        have e3 := norm_sub_le X₁ X₂
        linarith
    _ ≤ (a * a' + a ^ 3 * h + a * p + a ^ 2 * p) / T ^ 2 := by
      rw [add_div, add_div, add_div]; linarith

/-- **The frame step of the untuned expansion (former eq:untuned)**, abstractly: `W` evolves under `T H`, `Z` under `T H + i[A, H] + T⁻¹ P`, `A` vanishes
at both ends and `Y = P + ½[A,[A,H]] + A'`. Then `W(1)⁻¹ Z(1) = 1 − (i/T) ∫₀¹ W⁻¹ Y W + O(T⁻²)`. -/
theorem frame_expansion {W Z A A' H P Y : ℝ → 𝕄} {T a a' h p y : ℝ} (hT : 1 ≤ T)
    (hWc : ContinuousOn W (Icc 0 1)) (hZc : ContinuousOn Z (Icc 0 1)) (hAc : ContinuousOn A (Icc 0 1))
    (hA'c : ContinuousOn A' (Icc 0 1)) (hHc : ContinuousOn H (Icc 0 1)) (hPc : ContinuousOn P (Icc 0 1))
    (hYc : ContinuousOn Y (Icc 0 1))
    (hWd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt W (-((T : ℂ) * I) • (H s * W s)) s)
    (hZd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt Z
      (-I • (((T : ℂ) • H s + I • (A s * H s - H s * A s) + (T : ℂ)⁻¹ • P s) * Z s)) s)
    (hAd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt A (A' s) s)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hWu : ∀ s ∈ Icc (0 : ℝ) 1, star (W s) * W s = 1) (hZu : ∀ s ∈ Icc (0 : ℝ) 1, star (Z s) * Z s = 1)
    (hW0 : W 0 = 1) (hZ0 : Z 0 = 1) (hA0 : A 0 = 0) (hA1 : A 1 = 0)
    (hY : ∀ s ∈ Icc (0 : ℝ) 1,
      Y s = P s + (1 / 2 : ℂ) • (A s * (A s * H s - H s * A s) - (A s * H s - H s * A s) * A s) + A' s)
    (ha : ∀ s ∈ Icc (0 : ℝ) 1, ‖A s‖ ≤ a) (ha' : ∀ s ∈ Icc (0 : ℝ) 1, ‖A' s‖ ≤ a')
    (hh : ∀ s ∈ Icc (0 : ℝ) 1, ‖H s‖ ≤ h) (hp : ∀ s ∈ Icc (0 : ℝ) 1, ‖P s‖ ≤ p)
    (hy : ∀ s ∈ Icc (0 : ℝ) 1, ‖Y s‖ ≤ y) :
    ‖star (W 1) * Z 1 - (1 - (((1 / T : ℝ)) : ℂ) • (I • ∫ s in (0 : ℝ)..1, star (W s) * Y s * W s))‖ ≤
      ((a * a' + a ^ 3 * h + a * p + a ^ 2 * p) + y * (a + a ^ 2 + (a * a' + a ^ 3 * h + a * p + a ^ 2 * p) + y)) /
        T ^ 2 := by
  have hT0 : 0 < T := by linarith
  set c : ℂ := (T : ℂ) with hcdef
  have hc : c ≠ 0 := by rw [hcdef]; exact_mod_cast hT0.ne'
  have hcn : ‖c‖ = T := by rw [hcdef, Complex.norm_real, Real.norm_of_nonneg hT0.le]
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have a0 : 0 ≤ a := (norm_nonneg _).trans (ha 0 h01)
  have y0 : 0 ≤ y := (norm_nonneg _).trans (hy 0 h01)
  set ρ : ℝ := a * a' + a ^ 3 * h + a * p + a ^ 2 * p with hρ
  have ρ0 : 0 ≤ ρ := by
    have := (norm_nonneg _).trans (norm_frameR_le (A 0) (A' 0) (H 0) (P 0) hT (ha 0 h01) (ha' 0 h01) (hh 0 h01)
      (hp 0 h01))
    have hT2 : 0 < T ^ 2 := by positivity
    exact (div_nonneg_iff.mp this).elim (fun h ↦ h.1) (fun h ↦ absurd h.2 (not_le.mpr hT2))
  have hWn : ∀ s ∈ Icc (0 : ℝ) 1, ‖W s‖ ≤ 1 := fun s hs ↦ norm_le_one_of_star_mul_self (hWu s hs)
  have hWsn : ∀ s ∈ Icc (0 : ℝ) 1, ‖star (W s)‖ ≤ 1 := fun s hs ↦ by rw [norm_star]; exact hWn s hs
  have hZn : ∀ s ∈ Icc (0 : ℝ) 1, ‖Z s‖ ≤ 1 := fun s hs ↦ norm_le_one_of_star_mul_self (hZu s hs)
  have hsand : ∀ s ∈ Icc (0 : ℝ) 1, ∀ X : 𝕄, ‖star (W s) * X * Z s‖ ≤ ‖X‖ := fun s hs X ↦ by
    calc ‖star (W s) * X * Z s‖ ≤ ‖star (W s)‖ * ‖X‖ * ‖Z s‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖X‖ * 1 := by gcongr; exacts [hWsn s hs, hZn s hs]
      _ = ‖X‖ := by ring
  -- the truncated frame
  set Fm : ℝ → 𝕄 := fun s ↦ 1 - (c⁻¹ * I) • A s - (2 * c ^ 2)⁻¹ • (A s * A s) with hFm
  set Fd : ℝ → 𝕄 := fun s ↦ -(c⁻¹ * I) • A' s - (2 * c ^ 2)⁻¹ • (A' s * A s + A s * A' s) with hFd
  set Om : ℝ → 𝕄 := fun s ↦ star (W s) * Fm s * Z s with hOm
  set f : ℝ → 𝕄 := fun s ↦ ((c * I) • (star (W s) * H s) * Fm s + star (W s) * Fd s) * Z s +
    star (W s) * Fm s * (-I • ((c • H s + I • (A s * H s - H s * A s) + c⁻¹ • P s) * Z s)) with hf
  set g : ℝ → 𝕄 := fun s ↦ -(c⁻¹ * I) • (star (W s) * Y s * Z s) with hg
  have hFmc : ContinuousOn Fm (Icc 0 1) :=
    (continuousOn_const.sub (hAc.const_smul _)).sub ((hAc.mul hAc).const_smul _)
  have hOmc : ContinuousOn Om (Icc 0 1) := (hWc.star.mul hFmc).mul hZc
  have hfc : ContinuousOn f (Icc 0 1) := by
    refine ((((hWc.star.mul hHc).const_smul _).mul hFmc).add (hWc.star.mul ?_)).mul hZc |>.add
      ((hWc.star.mul hFmc).mul ((((hHc.const_smul _).add ((hAc.mul hHc).sub (hHc.mul hAc) |>.const_smul _)).add
        (hPc.const_smul _)).mul hZc |>.const_smul _))
    exact ((hA'c.const_smul (c⁻¹ * I)).neg.sub
      (((hA'c.mul hAc).add (hAc.mul hA'c)).const_smul ((2 * c ^ 2)⁻¹))).congr
      (fun s _ ↦ by simp only [hFd, neg_smul, Pi.add_apply, Pi.mul_apply])
  have hgc : ContinuousOn g (Icc 0 1) := ((hWc.star.mul hYc).mul hZc).const_smul _
  have hOmd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt Om (f s) s := by
    intro s hs
    have hs' := Ioo_subset_Icc_self hs
    have hWs : HasDerivAt (fun s ↦ star (W s)) ((c * I) • (star (W s) * H s)) s := by
      refine (hWd s hs).star.congr_deriv ?_
      rw [star_smul, StarMul.star_mul, Matrix.star_eq_conjTranspose (H s), (hH s hs').eq]
      congr 1
      simp [hcdef, mul_comm]
    have hFs : HasDerivAt Fm (Fd s) s := by
      refine (((hasDerivAt_const s (1 : 𝕄)).sub ((hAd s hs).const_smul (c⁻¹ * I))).sub
        (((hAd s hs).mul (hAd s hs)).const_smul ((2 * c ^ 2)⁻¹))).congr_deriv ?_
      simp only [hFd, zero_sub, neg_smul]
    exact (hWs.mul hFs).mul (hZd s hs)
  have hfg : ∀ s ∈ Icc (0 : ℝ) 1, ‖f s - g s‖ ≤ ρ / T ^ 2 := by
    intro s hs
    have e : f s - g s = star (W s) * (-(2 * c ^ 2)⁻¹ • (A' s * A s + A s * A' s) -
        (2 * c ^ 2)⁻¹ • (A s * A s * (A s * H s - H s * A s)) - (c ^ 2)⁻¹ • (A s * P s) +
        ((2 * c ^ 3)⁻¹ * I) • (A s * A s * P s)) * Z s := by
      simp only [hf, hg, hFm, hFd, hY s hs]
      exact frame_deriv_eq (W s) (Z s) (A s) (A' s) (H s) (P s) c hc
    rw [e]
    exact (hsand s hs _).trans (norm_frameR_le _ _ _ _ hT (ha s hs) (ha' s hs) (hh s hs) (hp s hs))
  have hgn : ∀ s ∈ Icc (0 : ℝ) 1, ‖g s‖ ≤ y / T := by
    intro s hs
    rw [hg]; dsimp only
    rw [norm_smul, norm_neg, norm_mul, norm_inv, hcn, Complex.norm_I, mul_one, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right ((hsand s hs _).trans (hy s hs)) hT0.le
  have hFm0 : Fm 0 = 1 := by simp [hFm, hA0]
  have hFm1 : Fm 1 = 1 := by simp [hFm, hA1]
  have hOm0 : Om 0 = 1 := by simp [hOm, hFm0, hW0, hZ0]
  have hOm1 : Om 1 = star (W 1) * Z 1 := by simp [hOm, hFm1]
  -- step 1: FTC on [0, 1]
  have step1 := norm_sub_sub_integral_le' zero_le_one hOmc hOmd hfc hgc hfg
  rw [hOm0, hOm1, sub_zero, mul_one] at step1
  -- step 2: `Z = W + O(1/T)`
  have hZW : ∀ s ∈ Icc (0 : ℝ) 1, ‖Z s - W s‖ ≤ (a + a ^ 2 + ρ + y) / T := by
    intro s hs
    have hsub : Icc 0 s ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hs.2
    have hfb : ∀ u ∈ Icc (0 : ℝ) s, ‖f u - 0‖ ≤ (ρ + y) / T := by
      intro u hu
      have hu' := hsub hu
      rw [sub_zero]
      calc ‖f u‖ = ‖(f u - g u) + g u‖ := by rw [sub_add_cancel]
        _ ≤ ρ / T ^ 2 + y / T := (norm_add_le _ _).trans (add_le_add (hfg u hu') (hgn u hu'))
        _ ≤ ρ / T + y / T := by
            gcongr
            nlinarith
        _ = (ρ + y) / T := by ring
    have hOs := norm_sub_sub_integral_le' hs.1 (hOmc.mono hsub)
      (fun u hu ↦ hOmd u ⟨hu.1, hu.2.trans_le hs.2⟩) (hfc.mono hsub) continuousOn_const hfb
    simp only [intervalIntegral.integral_zero, sub_zero, hOm0] at hOs
    have hOs' : ‖Om s - 1‖ ≤ (ρ + y) / T := hOs.trans (by
      have : 0 ≤ (ρ + y) / T := by positivity
      nlinarith [hs.1, hs.2])
    have hWW : W s * star (W s) = 1 := mul_eq_one_comm.mp (hWu s hs)
    have e : Z s - W s = W s * (star (W s) * (1 - Fm s) * Z s) + W s * (Om s - 1) := by
      simp only [hOm, mul_sub, sub_mul, mul_one, ← Matrix.mul_assoc, hWW, one_mul]
      abel
    have h1F : ‖1 - Fm s‖ ≤ (a + a ^ 2) / T := by
      have e1 : 1 - Fm s = (c⁻¹ * I) • A s + (2 * c ^ 2)⁻¹ • (A s * A s) := by simp only [hFm]; abel
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_mul, norm_inv, hcn, Complex.norm_I, mul_one, norm_inv, norm_mul,
        norm_pow, hcn, Complex.norm_two]
      have nA := ha s hs
      have nAA : ‖A s * A s‖ ≤ a ^ 2 := (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (A s)])
      have i1 : T⁻¹ * ‖A s‖ ≤ a / T := by rw [inv_mul_eq_div]; exact div_le_div_of_nonneg_right nA hT0.le
      have i2 : (2 * T ^ 2)⁻¹ * ‖A s * A s‖ ≤ a ^ 2 / T := by
        rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) hT0]
        have hT2 : T ≤ 2 * T ^ 2 := by nlinarith
        calc ‖A s * A s‖ * T ≤ a ^ 2 * T := mul_le_mul_of_nonneg_right nAA hT0.le
          _ ≤ a ^ 2 * (2 * T ^ 2) := mul_le_mul_of_nonneg_left hT2 (sq_nonneg a)
      calc _ ≤ a / T + a ^ 2 / T := add_le_add i1 i2
        _ = (a + a ^ 2) / T := by ring
    rw [e]
    calc ‖W s * (star (W s) * (1 - Fm s) * Z s) + W s * (Om s - 1)‖
        ≤ ‖star (W s) * (1 - Fm s) * Z s‖ + ‖Om s - 1‖ :=
          (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
            (hWn s hs))) ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hWn s hs))))
      _ ≤ (a + a ^ 2) / T + (ρ + y) / T := add_le_add ((hsand s hs _).trans h1F) hOs'
      _ = (a + a ^ 2 + ρ + y) / T := by ring
  -- step 3: replace `Z` by `W` inside the integral
  set g₂ : ℝ → 𝕄 := fun s ↦ -(c⁻¹ * I) • (star (W s) * Y s * W s) with hg₂
  have hg₂c : ContinuousOn g₂ (Icc 0 1) := ((hWc.star.mul hYc).mul hWc).const_smul _
  have hgg : ‖(∫ s in (0 : ℝ)..1, g s) - ∫ s in (0 : ℝ)..1, g₂ s‖ ≤ y * (a + a ^ 2 + ρ + y) / T ^ 2 := by
    rw [← intervalIntegral.integral_sub (hgc.intervalIntegrable_of_Icc zero_le_one)
      (hg₂c.intervalIntegrable_of_Icc zero_le_one)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun s ↦ g s - g₂ s) (C := y * (a + a ^ 2 + ρ + y) / T ^ 2) (fun s hs ↦ by
        rw [uIoc_of_le zero_le_one] at hs
        have hs' := Ioc_subset_Icc_self hs
        rw [hg, hg₂]; dsimp only
        rw [← smul_sub, ← mul_sub, norm_smul, norm_neg, norm_mul, norm_inv, hcn, Complex.norm_I, mul_one]
        calc T⁻¹ * ‖star (W s) * Y s * (Z s - W s)‖ ≤ T⁻¹ * (y * ((a + a ^ 2 + ρ + y) / T)) := by
              gcongr
              calc ‖star (W s) * Y s * (Z s - W s)‖ ≤ ‖star (W s)‖ * ‖Y s‖ * ‖Z s - W s‖ :=
                    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
                _ ≤ 1 * y * ((a + a ^ 2 + ρ + y) / T) := by
                    gcongr; exacts [hWsn s hs', hy s hs', hZW s hs']
                _ = y * ((a + a ^ 2 + ρ + y) / T) := by ring
          _ = y * (a + a ^ 2 + ρ + y) / T ^ 2 := by field_simp)
    simpa using this
  have hint2 : ∫ s in (0 : ℝ)..1, g₂ s =
      -((((1 / T : ℝ)) : ℂ) • (I • ∫ s in (0 : ℝ)..1, star (W s) * Y s * W s)) := by
    rw [hg₂]; dsimp only
    rw [intervalIntegral.integral_smul, smul_smul, ← neg_smul]
    congr 1
    rw [hcdef]; push_cast; ring
  have key : star (W 1) * Z 1 - (1 - (((1 / T : ℝ)) : ℂ) • (I • ∫ s in (0 : ℝ)..1, star (W s) * Y s * W s)) =
      (star (W 1) * Z 1 - 1 - ∫ s in (0 : ℝ)..1, g s) +
        ((∫ s in (0 : ℝ)..1, g s) - ∫ s in (0 : ℝ)..1, g₂ s) := by
    rw [hint2]; abel
  rw [key]
  calc _ ≤ ρ / T ^ 2 + y * (a + a ^ 2 + ρ + y) / T ^ 2 := (norm_add_le _ _).trans (add_le_add step1 hgg)
    _ = _ := by ring

end RoundedClocksExt
