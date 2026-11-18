/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersKhatOperator
public import RoundedClocksExt.AllOrdersSchrodinger
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# Hadamard's lemma and the series form of the cell average `S(ad_X)`

For an arbitrary (non-Hermitian) matrix `X`,

* **Hadamard's lemma** (`conjH_eq_exp_adL`, `conjH_eq_tsum`): `e^{iτX} Y e^{-iτX} = e^{iτ ad_X} Y =
  Σ_k (iτ)^k/k! · ad_X^k Y` — both sides solve `Z' = i ad_X Z`, `Z(0) = Y`, and the solution is unique
  (Grönwall, `eq_zero_of_hasDerivAt_clm`);
* **the cell average as a series** (`cellAvg_eq_tsum`): `S(ad_X) Y = ∫_{-1/2}^{1/2} e^{iτ ad_X} Y dτ =
  Σ_k m_k i^k ad_X^k Y` with the moments `m_k = ∫_{-1/2}^{1/2} τ^k/k! dτ` (`cellMoment`), by termwise
  integration of the uniformly convergent series.

These are the ingredients of the identity `S(ad_X) κ̂(ad_X) = 1` for `‖ad_X‖ < 2π`, used by Theorem `exp` at
non-real `z` (where `H(z)` is not Hermitian and the eigenbasis argument of pass 1 is unavailable).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter Metric
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## Uniqueness for the linear equation `Z' = B Z` -/

/-- A solution of `f' = B f` (with `B` a bounded operator) vanishing at `0` vanishes identically. -/
theorem eq_zero_of_hasDerivAt_clm {B : 𝕄 →L[ℝ] 𝕄} {f : ℝ → 𝕄}
    (hf : ∀ t, HasDerivAt f (B (f t)) t) (hf0 : f 0 = 0) : ∀ t, f t = 0 := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun t ↦ (hf t).continuousAt
  -- forward in time
  have hfwd : ∀ t, 0 ≤ t → f t = 0 := by
    intro t ht
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := f) (f' := fun t ↦ B (f t))
      (δ := 0) (K := ‖B‖) (ε := 0) (a := 0) (b := t) hcont.continuousOn
      (fun x _ ↦ (hf x).hasDerivWithinAt) (by simp [hf0])
      (fun x _ ↦ by simpa using B.le_opNorm (f x)) t ⟨ht, le_rfl⟩
    rw [gronwallBound_ε0, zero_mul] at h
    exact norm_le_zero_iff.mp h
  -- backward in time, through `g s = f (-s)`
  have hbwd : ∀ t, t ≤ 0 → f t = 0 := by
    intro t ht
    have hg : ∀ s, HasDerivAt (fun s ↦ f (-s)) ((-1 : ℝ) • B (f (-s))) s := fun s ↦
      (hf (-s)).scomp s (hasDerivAt_neg s)
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun s ↦ f (-s))
      (f' := fun s ↦ (-1 : ℝ) • B (f (-s))) (δ := 0) (K := ‖B‖) (ε := 0) (a := 0) (b := -t)
      (hcont.comp continuous_neg).continuousOn (fun x _ ↦ (hg x).hasDerivWithinAt)
      (by simp [hf0]) (fun x _ ↦ by simpa using B.le_opNorm (f (-x))) (-t) ⟨by linarith, le_rfl⟩
    rw [gronwallBound_ε0, zero_mul] at h
    simpa using norm_le_zero_iff.mp h
  intro t
  rcases le_or_gt 0 t with ht | ht
  · exact hfwd t ht
  · exact hbwd t ht.le

/-! ## The exponential series in a generic Banach algebra -/

section Generic

variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- In a complex Banach algebra `A`, for `c • B : A` and a linear evaluation `ev : A →L[ℂ] E` intertwining
left multiplication by `c • B` with an operator `L` on `E`, the function `g(t) = ev(exp(t c B))` solves
`g' = L g`, `g(0) = ev 1`, and `g(t) = Σ_k (tc)^k/k! · ev(B^k)`. (Stated so that `exp` never appears on the
matrix side: the operator algebra `𝕄 →L[ℂ] 𝕄` is instantiated here with its generic instances.) -/
theorem exists_exp_solution (c : ℂ) (B : A) (ev : A →L[ℂ] E) (L : E →L[ℂ] E)
    (hL : ∀ M : A, ev ((c • B) * M) = L (ev M)) :
    ∃ g : ℝ → E, (∀ t, HasDerivAt g (L (g t)) t) ∧ g 0 = ev 1 ∧
      ∀ t : ℝ, g t = ∑' k : ℕ, (((t : ℂ) * c) ^ k / (k.factorial : ℂ)) • ev (B ^ k) := by
  refine ⟨fun t ↦ ev (NormedSpace.exp ((t : ℂ) • (c • B))), fun t ↦ ?_, ?_, fun t ↦ ?_⟩
  · have h1 : HasDerivAt (fun u : ℂ ↦ NormedSpace.exp (u • (c • B)))
        ((c • B) * NormedSpace.exp ((t : ℂ) • (c • B))) (t : ℂ) :=
      hasDerivAt_exp_smul_const' (𝕂 := ℂ) (c • B) (t : ℂ)
    have h2 : HasDerivAt (fun y : ℝ ↦ NormedSpace.exp ((y : ℂ) • (c • B)))
        ((c • B) * NormedSpace.exp ((t : ℂ) • (c • B))) t := by
      have := h1.scomp t Complex.ofRealCLM.hasDerivAt
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] using this
    have h3 := (ev.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h2
    simp only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars'] at h3
    rw [hL] at h3
    exact h3
  · simp [NormedSpace.exp_zero]
  · beta_reduce
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    beta_reduce
    rw [ev.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℂ) _)]
    congr 1
    funext k
    rw [smul_smul, smul_pow, map_smul, map_smul, smul_smul, div_eq_inv_mul]

end Generic

/-! ## Hadamard's lemma -/

/-- **Hadamard's lemma, series form:** `e^{iτX} Y e^{-iτX} = Σ_k (iτ)^k/k! · ad_X^k Y`
(both sides solve `Z' = i ad_X Z`, `Z(0) = Y`). -/
theorem conjH_eq_tsum (X Y : 𝕄) (τ : ℝ) :
    conjH X Y τ = ∑' k : ℕ, ((I * τ) ^ k / (k.factorial : ℂ)) • (adL X ^ k) Y := by
  set B : 𝕄 →L[ℂ] 𝕄 := I • adL X with hB
  -- the exponential solution, from the generic lemma
  obtain ⟨g, hg, hg0, hgs⟩ := exists_exp_solution (A := 𝕄 →L[ℂ] 𝕄) I (adL X)
    (ContinuousLinearMap.apply ℂ 𝕄 Y) B (fun M ↦ by
      simp only [hB, ContinuousLinearMap.apply_apply, ContinuousLinearMap.mul_apply])
  simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.one_apply] at hg0 hgs
  -- the conjugation side solves `Z' = B Z`
  have hconj : ∀ t : ℝ, HasDerivAt (conjH X Y) (B (conjH X Y t)) t := by
    intro t
    have h := ((hasDerivAt_evol_neg X t).mul (hasDerivAt_const t Y)).mul (hasDerivAt_evol X t)
    convert h using 1
    rw [(commute_evol X t).eq]
    simp only [hB, conjH, ContinuousLinearMap.smul_apply, adL_apply, Pi.mul_apply, mul_zero,
      add_zero, smul_mul_assoc, mul_smul_comm, mul_neg, neg_smul, mul_assoc, smul_add,
      smul_neg, sub_eq_add_neg]
  -- uniqueness
  have hdiff := eq_zero_of_hasDerivAt_clm (B := B.restrictScalars ℝ)
    (f := fun t ↦ conjH X Y t - g t)
    (fun t ↦ by
      have := (hconj t).sub (hg t)
      simpa only [map_sub] using this)
    (by simp [conjH, evol_zero, hg0])
  rw [sub_eq_zero.mp (hdiff τ), hgs τ]
  congr 1
  funext k
  rw [mul_comm (τ : ℂ) I]

/-! ## The cell average as a series -/

/-- The termwise integrals: `∫_{-1/2}^{1/2} (iτ)^k/k! dτ = m_k i^k`. -/
theorem integral_I_mul_pow_div_factorial (k : ℕ) :
    ∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (I * τ) ^ k / (k.factorial : ℂ) = cellMoment k * I ^ k := by
  simp_rw [mul_pow, mul_div_assoc]
  rw [intervalIntegral.integral_const_mul, mul_comm, cellMoment]
  congr 1
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  push_cast
  rfl

/-- **The cell average as a series:** `S(ad_X) Y = Σ_k m_k i^k ad_X^k Y`. -/
theorem cellAvg_eq_tsum [NeZero d] (X Y : 𝕄) :
    cellAvg X Y = ∑' k : ℕ, (cellMoment k * I ^ k) • (adL X ^ k) Y := by
  obtain ⟨a, ha, hBa⟩ : ∃ a : ℝ, 0 ≤ a ∧ ∀ k, ‖(adL X ^ k) Y‖ ≤ a ^ k * ‖Y‖ :=
    ⟨‖adL X‖, ContinuousLinearMap.opNorm_nonneg _, fun k ↦ (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_pow_le _ k) (norm_nonneg _))⟩
  -- the continuous summands
  let f : ℕ → C(ℝ, 𝕄) := fun k ↦
    ⟨fun τ ↦ ((I * τ) ^ k / (k.factorial : ℂ)) • (adL X ^ k) Y, by fun_prop⟩
  have hf_sum : Summable fun k ↦
      ‖(f k).restrict (⟨uIcc (-1 / 2 : ℝ) (1 / 2), isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((Real.summable_pow_div_factorial (a / 2)).mul_right ‖Y‖)
    rw [ContinuousMap.norm_le _ (by positivity)]
    rintro ⟨τ, hτ⟩
    have hτ' : |τ| ≤ 1 / 2 := by
      have hτ2 : τ ∈ uIcc (-1 / 2 : ℝ) (1 / 2) := hτ
      rw [uIcc_of_le (by norm_num)] at hτ2
      exact abs_le.mpr ⟨by linarith [hτ2.1], hτ2.2⟩
    simp only [f, ContinuousMap.restrict_apply, ContinuousMap.coe_mk]
    rw [norm_smul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_natCast]
    have hB := hBa k
    calc |τ| ^ k / (k.factorial : ℝ) * ‖(adL X ^ k) Y‖
        ≤ (1 / 2) ^ k / (k.factorial : ℝ) * (a ^ k * ‖Y‖) := by
          gcongr
        _ = (a / 2) ^ k / (k.factorial : ℝ) * ‖Y‖ := by
          rw [div_pow, div_pow, one_pow]; ring
  have hswap := intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm
    (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) hf_sum
  unfold cellAvg
  rw [intervalIntegral.integral_congr fun τ _ ↦ conjH_eq_tsum X Y τ]
  have e : ∀ τ : ℝ, (∑' k : ℕ, ((I * τ) ^ k / (k.factorial : ℂ)) • (adL X ^ k) Y) =
      ∑' k : ℕ, f k τ := fun τ ↦ rfl
  simp_rw [e]
  rw [← hswap]
  congr 1
  funext k
  show (∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ((I * τ) ^ k / (k.factorial : ℂ)) • (adL X ^ k) Y) = _
  rw [intervalIntegral.integral_smul_const, integral_I_mul_pow_div_factorial]

end RoundedClocksExt
