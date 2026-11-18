/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersMajorantsMixed

/-!
# Lemma `maj` (majorants) for a series of arbitrary radius, and the case `r = 0`

Lemma `maj` of `analysis/higher-order/allorders.tex` is stated for `g(x) = Σ gₙ xⁿ` with `gₙ ≥ 0` and
**radius `R`**, for matrices `A, B₁, …, B_j, Y` with `‖ad_A‖ ≤ r < R`. The frozen library's predicate
`NonnegativeSeries` fixes the radius at `2π`, and `lemma_maj` (AllOrdersMajorantsMixed.lean) also needs
`0 < r`. This file removes both restrictions:

* `NonnegSeriesRadius c R` is the note's hypothesis (`cₙ ≥ 0`, `Σ cₙ rⁿ` summable for `0 ≤ r < R`);
  `NonnegativeSeries c ↔ NonnegSeriesRadius c (2π)` (`nonnegativeSeries_iff_radius`).
* The rescaled coefficients `rescale c R n = cₙ (R/2π)ⁿ` form a `NonnegativeSeries`, and
  `g(ad_X) Y = g_R(ad_{(2π/R) X}) Y` termwise (`commutatorSeries_rescale`), so every statement of the
  radius-`2π` theory transfers: the scalar derivatives `g^{(k)}(r) = Σ c_{n+k} (n+k)!/n! rⁿ` for **every**
  `|r| < R` (`NonnegSeriesRadius.iteratedDeriv_scalarSeries_eq_tsum`, proved directly by termwise
  differentiation on the symmetric interval `(-R, R)`, so `r = 0` is included: `g^{(k)}(0) = k! c_k`,
  `NonnegSeriesRadius.iteratedDeriv_scalarSeries_zero`), the analyticity claim
  (`analyticAt_commutatorSeries_affine_real_radius`), and the bound
  `‖∂_{t₁} ⋯ ∂_{t_j} g(ad_{A + Σ tᵢ Bᵢ}) Y |_{t=0}‖ ≤ g^{(j)}(r) ∏ᵢ 2‖Bᵢ‖ ‖Y‖` for `0 ≤ r < R`
  (`lemma_maj_radius`; its radius-`2π` form with `0 ≤ r` is `lemma_maj'`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

/-! ## Nonnegative series of a prescribed radius -/

/-- `g(x) = Σ cₙ xⁿ` with `cₙ ≥ 0` and radius of convergence at least `R` (the note's "`gₙ ≥ 0` and
radius `R`"). -/
structure NonnegSeriesRadius (c : ℕ → ℝ) (R : ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ c n
  converges : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun n ↦ c n * r ^ n)

theorem nonnegativeSeries_iff_radius {c : ℕ → ℝ} :
    NonnegativeSeries c ↔ NonnegSeriesRadius c (2 * π) :=
  ⟨fun h ↦ ⟨h.nonneg, h.converges⟩, fun h ↦ ⟨h.nonneg, h.converges⟩⟩

/-- The rescaled coefficients `cₙ (R/2π)ⁿ`, i.e. the series of `x ↦ g(R x / 2π)`, of radius `2π`. -/
def rescale (c : ℕ → ℝ) (R : ℝ) (n : ℕ) : ℝ := c n * (R / (2 * π)) ^ n

theorem NonnegSeriesRadius.rescale {c : ℕ → ℝ} {R : ℝ} (hc : NonnegSeriesRadius c R) (hR : 0 < R) :
    NonnegativeSeries (RoundedClocksExt.rescale c R) where
  nonneg n := mul_nonneg (hc.nonneg n) (pow_nonneg (by positivity) n)
  converges r hr0 hr := by
    have h := hc.converges (R / (2 * π) * r) (by positivity) (by
      calc R / (2 * π) * r < R / (2 * π) * (2 * π) := by gcongr
        _ = R := by field_simp)
    refine h.congr fun n ↦ ?_
    simp only [RoundedClocksExt.rescale, mul_pow]
    ring

/-- The derivative coefficient series converges inside the radius (by rescaling the library's
`NonnegativeSeries.summable_derivative`). -/
theorem NonnegSeriesRadius.summable_derivative {c : ℕ → ℝ} {R : ℝ} (hc : NonnegSeriesRadius c R)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < R) : Summable (fun n ↦ c n * n * r ^ (n - 1)) := by
  have hR : 0 < R := hr0.trans_lt hr
  have hl : 0 < 2 * π / R := by positivity
  have h := (hc.rescale hR).summable_derivative (r := 2 * π / R * r) (by positivity) (by
    calc 2 * π / R * r < 2 * π / R * R := by gcongr
      _ = 2 * π := by field_simp)
  have h' := h.mul_left (2 * π / R)
  refine h'.congr fun n ↦ ?_
  rcases n with _ | m
  · simp
  · simp only [RoundedClocksExt.rescale, Nat.add_sub_cancel, mul_pow]
    set a : ℝ := 2 * π / R with ha
    set b : ℝ := R / (2 * π) with hb
    have hab : a * b = 1 := by rw [ha, hb]; field_simp
    have key : ∀ x : ℝ, a * (c (m + 1) * b ^ (m + 1) * x * (a ^ m * r ^ m)) =
        c (m + 1) * x * r ^ m := by
      intro x
      calc _ = c (m + 1) * x * r ^ m * (a * b) ^ (m + 1) := by ring
        _ = _ := by rw [hab, one_pow, mul_one]
    exact key _

theorem NonnegSeriesRadius.summable_derivative_abs {c : ℕ → ℝ} {R : ℝ} (hc : NonnegSeriesRadius c R)
    {r : ℝ} (hr : |r| < R) : Summable (fun n ↦ c n * n * r ^ (n - 1)) := by
  refine Summable.of_norm_bounded (hc.summable_derivative (abs_nonneg r) hr) fun n ↦ le_of_eq ?_
  rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (hc.nonneg n), Nat.abs_cast]

/-- Termwise differentiation of `g` on the symmetric interval `(-R, R)`. -/
theorem NonnegSeriesRadius.hasDerivAt_scalar {c : ℕ → ℝ} {R : ℝ} (hc : NonnegSeriesRadius c R)
    {r : ℝ} (hr : |r| < R) :
    HasDerivAt (scalarSeries c) (∑' n, c n * n * r ^ (n - 1)) r := by
  set ρ : ℝ := (|r| + R) / 2 with hρ
  have hrρ : |r| < ρ := by rw [hρ]; linarith
  have hρR : ρ < R := by rw [hρ]; linarith
  have hρ0 : 0 < ρ := (abs_nonneg r).trans_lt hrρ
  have key : HasDerivAt (fun z : ℝ ↦ ∑' n, c n * z ^ n) (∑' n, c n * n * r ^ (n - 1)) r := by
    refine hasDerivAt_tsum_of_isPreconnected (hc.summable_derivative hρ0.le hρR) isOpen_Ioo
      isPreconnected_Ioo (t := Ioo (-ρ) ρ) (y₀ := 0) (g := fun n z ↦ c n * z ^ n)
      (g' := fun n z ↦ c n * n * z ^ (n - 1)) ?_ ?_ ?_ ?_ ?_
    · intro n y _
      have := (hasDerivAt_pow n y).const_mul (c n)
      simpa only [mul_assoc] using this
    · intro n y hy
      rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (hc.nonneg n), Nat.abs_cast]
      have hy' : |y| ≤ ρ := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
      have := hc.nonneg n
      gcongr
    · exact ⟨by linarith, hρ0⟩
    · simpa using hc.converges 0 le_rfl (hρ0.trans hρR)
    · exact ⟨(abs_lt.mp hrρ).1, (abs_lt.mp hrρ).2⟩
  exact key

theorem NonnegSeriesRadius.shiftD {c : ℕ → ℝ} {R : ℝ} (hc : NonnegSeriesRadius c R) :
    NonnegSeriesRadius (RoundedClocksExt.shiftD c) R where
  nonneg n := mul_nonneg (hc.nonneg _) (by positivity)
  converges r hr0 hr := by
    have h := (summable_nat_add_iff 1).2 (hc.summable_derivative hr0 hr)
    refine h.congr fun n ↦ ?_
    simp only [RoundedClocksExt.shiftD, Nat.add_sub_cancel]
    push_cast
    ring

theorem NonnegSeriesRadius.iterate_shiftD {c : ℕ → ℝ} {R : ℝ} (hc : NonnegSeriesRadius c R) :
    ∀ k, NonnegSeriesRadius (RoundedClocksExt.shiftD^[k] c) R := by
  intro k
  induction k with
  | zero => simpa using hc
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.shiftD

theorem NonnegSeriesRadius.tsum_deriv_eq_scalarSeries_shiftD {c : ℕ → ℝ} {R : ℝ}
    (hc : NonnegSeriesRadius c R) {r : ℝ} (hr : |r| < R) :
    (∑' n, c n * n * r ^ (n - 1)) = scalarSeries (RoundedClocksExt.shiftD c) r := by
  rw [scalarSeries, (hc.summable_derivative_abs hr).tsum_eq_zero_add]
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, RoundedClocksExt.shiftD,
    Nat.add_sub_cancel]
  refine tsum_congr fun n ↦ ?_
  push_cast
  ring

theorem NonnegSeriesRadius.hasDerivAt_scalarSeries_shiftD {c : ℕ → ℝ} {R : ℝ}
    (hc : NonnegSeriesRadius c R) {r : ℝ} (hr : |r| < R) :
    HasDerivAt (scalarSeries c) (scalarSeries (RoundedClocksExt.shiftD c) r) r := by
  rw [← hc.tsum_deriv_eq_scalarSeries_shiftD hr]
  exact hc.hasDerivAt_scalar hr

/-- `g^{(k)}` is the scalar series of the `k`-fold shifted coefficients on all of `(-R, R)`. -/
theorem NonnegSeriesRadius.iteratedDeriv_scalarSeries {c : ℕ → ℝ} {R : ℝ}
    (hc : NonnegSeriesRadius c R) :
    ∀ k, ∀ r : ℝ, |r| < R →
      iteratedDeriv k (scalarSeries c) r = scalarSeries (RoundedClocksExt.shiftD^[k] c) r := by
  intro k
  induction k with
  | zero => intro r _; simp
  | succ k ih =>
    intro r hr
    rw [iteratedDeriv_succ]
    have hEq : iteratedDeriv k (scalarSeries c) =ᶠ[𝓝 r]
        scalarSeries (RoundedClocksExt.shiftD^[k] c) := by
      filter_upwards [isOpen_Ioo.mem_nhds (show r ∈ Ioo (-R) R from abs_lt.mp hr)] with y hy
      exact ih y (abs_lt.mpr hy)
    rw [hEq.deriv_eq, Function.iterate_succ_apply']
    exact ((hc.iterate_shiftD k).hasDerivAt_scalarSeries_shiftD hr).deriv

/-- **`g^{(k)}(r) = Σₙ c_{n+k} (n+k)!/n! rⁿ`** for every `|r| < R` (in particular at `r = 0`). -/
theorem NonnegSeriesRadius.iteratedDeriv_scalarSeries_eq_tsum {c : ℕ → ℝ} {R : ℝ}
    (hc : NonnegSeriesRadius c R) (k : ℕ) {r : ℝ} (hr : |r| < R) :
    iteratedDeriv k (scalarSeries c) r =
      ∑' n, c (n + k) * ((n + k).descFactorial k : ℝ) * r ^ n := by
  rw [hc.iteratedDeriv_scalarSeries k r hr, scalarSeries]
  simp_rw [shiftD_iterate]

/-- `g^{(k)}(0) = k! c_k`. -/
theorem NonnegSeriesRadius.iteratedDeriv_scalarSeries_zero {c : ℕ → ℝ} {R : ℝ}
    (hc : NonnegSeriesRadius c R) (hR : 0 < R) (k : ℕ) :
    iteratedDeriv k (scalarSeries c) 0 = (k.factorial : ℝ) * c k := by
  rw [hc.iteratedDeriv_scalarSeries_eq_tsum k (by simpa using hR), tsum_eq_single 0]
  · simp [Nat.descFactorial_self, mul_comm]
  · intro n hn
    simp [hn]

/-- The radius-`2π` form at every `|r| < 2π` (the earlier `iteratedDeriv_scalarSeries_eq_tsum`
needed `0 < r`). -/
theorem iteratedDeriv_scalarSeries_eq_tsum_of_abs_lt {c : ℕ → ℝ} (hc : NonnegativeSeries c) (k : ℕ)
    {r : ℝ} (hr : |r| < 2 * π) :
    iteratedDeriv k (scalarSeries c) r =
      ∑' n, c (n + k) * ((n + k).descFactorial k : ℝ) * r ^ n :=
  (nonnegativeSeries_iff_radius.mp hc).iteratedDeriv_scalarSeries_eq_tsum k hr

theorem NonnegSeriesRadius.summable_descFactorial_mul_pow {c : ℕ → ℝ} {R : ℝ}
    (hc : NonnegSeriesRadius c R) (k : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < R) :
    Summable (fun n ↦ c n * (n.descFactorial k : ℝ) * ρ ^ (n - k)) := by
  have h := (hc.iterate_shiftD k).converges ρ hρ0 hρ
  simp_rw [shiftD_iterate] at h
  refine (summable_nat_add_iff k).1 (h.congr fun n ↦ ?_)
  simp only [Nat.add_sub_cancel]

/-! ## Rescaling the matrix series -/

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem adL_real_smul (a : ℝ) (X : 𝕄) : adL (a • X) = a • adL X := by
  have h := adL_add_real_smul 0 X a
  have h0 : adL (0 : 𝕄) = 0 := by
    refine ContinuousLinearMap.ext fun E ↦ ?_
    simp [adL_apply]
  rwa [zero_add, h0, zero_add] at h

/-- `g(ad_X) Y = g_R(ad_{(2π/R) X}) Y` termwise, where `g_R` has the rescaled coefficients. -/
theorem commutatorSeries_rescale (c : ℕ → ℝ) {R : ℝ} (hR : 0 < R) (X Y : 𝕄) :
    commutatorSeries c X Y = commutatorSeries (rescale c R) ((2 * π / R) • X) Y := by
  haveI : IsScalarTower ℝ (𝕄 →L[ℂ] 𝕄) (𝕄 →L[ℂ] 𝕄) :=
    ⟨fun r f g ↦ ContinuousLinearMap.ext fun x ↦ by
      simp only [smul_eq_mul, ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply]⟩
  haveI : SMulCommClass ℝ (𝕄 →L[ℂ] 𝕄) (𝕄 →L[ℂ] 𝕄) :=
    ⟨fun r f g ↦ ContinuousLinearMap.ext fun x ↦ by
      simp only [smul_eq_mul, ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.map_smul_of_tower]⟩
  show algebraSeries c (adL X) Y = algebraSeries (rescale c R) (adL ((2 * π / R) • X)) Y
  rw [adL_real_smul]
  congr 1
  unfold algebraSeries
  refine tsum_congr fun n ↦ ?_
  rw [smul_pow, ← complex_smul_eq_real_smul, smul_smul]
  congr 1
  have h1 : (R / (2 * π) * (2 * π / R) : ℝ) = 1 := by field_simp
  have h2 : rescale c R n * (2 * π / R) ^ n = c n := by
    rw [rescale, mul_assoc, ← mul_pow, h1, one_pow, mul_one]
  rw [← h2]
  push_cast
  ring

theorem commutatorSeries_affine_rescale (c : ℕ → ℝ) {R : ℝ} (hR : 0 < R) (A : 𝕄) {j : ℕ}
    (B : Fin j → 𝕄) (Y : 𝕄) :
    (fun t : Fin j → ℝ ↦ commutatorSeries c (A + ∑ i, t i • B i) Y) =
      fun t ↦ commutatorSeries (rescale c R)
        ((2 * π / R) • A + ∑ i, t i • (2 * π / R) • B i) Y := by
  funext t
  rw [commutatorSeries_rescale c hR, smul_add, Finset.smul_sum]
  congr 3
  funext i
  exact smul_comm (2 * π / R) (t i) (B i)

/-- **Lemma `maj`, arbitrary radius, coefficient-series form:** for `‖ad_A‖ < R`,
`‖∂_{t₁} ⋯ ∂_{t_j} g(ad_{A + Σ tᵢ Bᵢ}) Y |_{t=0}‖ ≤ (Σₙ gₙ n!/(n-j)! ‖ad_A‖^{n-j}) ∏ᵢ 2‖Bᵢ‖ ‖Y‖`. -/
theorem norm_iteratedFDeriv_commutatorSeries_zero_le_radius [NeZero d] {c : ℕ → ℝ} {R : ℝ}
    (hc : NonnegSeriesRadius c R) (A : 𝕄) {j : ℕ} (B : Fin j → 𝕄) (Y : 𝕄) (hA : ‖adL A‖ < R) :
    ‖iteratedFDeriv ℝ j (fun t : Fin j → ℝ ↦ commutatorSeries c (A + ∑ i, t i • B i) Y) 0
        (fun i ↦ Pi.single i 1)‖ ≤
      (∑' n, c n * (n.descFactorial j : ℝ) * ‖adL A‖ ^ (n - j)) * (∏ i, 2 * ‖B i‖) * ‖Y‖ := by
  have hR : 0 < R := (ContinuousLinearMap.opNorm_nonneg (adL A)).trans_lt hA
  haveI : NormSMulClass ℝ (𝕄 →L[ℂ] 𝕄) := NormedSpace.toNormSMulClass (𝕜 := ℝ) (E := 𝕄 →L[ℂ] 𝕄)
  set l : ℝ := 2 * π / R with hl
  have hl0 : 0 < l := by positivity
  have hlR : l * R = 2 * π := by rw [hl]; field_simp
  rw [commutatorSeries_affine_rescale c hR A B Y]
  have hnormA : ‖adL (l • A)‖ = l * ‖adL A‖ := by
    rw [adL_real_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hl0]
  have hA' : ‖adL (l • A)‖ < 2 * π := by
    rw [hnormA, ← hlR]
    gcongr
  refine (norm_iteratedFDeriv_commutatorSeries_zero_le (hc.rescale hR) (l • A) (fun i ↦ l • B i) Y
    hA').trans (le_of_eq ?_)
  rw [hnormA]
  have hprod : (∏ i, 2 * ‖l • B i‖) = l ^ j * ∏ i, 2 * ‖B i‖ := by
    simp_rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl0,
      show ∀ i, 2 * (l * ‖B i‖) = l * (2 * ‖B i‖) from fun i ↦ by ring]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod]
  have hsum : (∑' n, rescale c R n * (n.descFactorial j : ℝ) * (l * ‖adL A‖) ^ (n - j)) * l ^ j =
      ∑' n, c n * (n.descFactorial j : ℝ) * ‖adL A‖ ^ (n - j) := by
    rw [← tsum_mul_right]
    refine tsum_congr fun n ↦ ?_
    rcases lt_or_ge n j with h | h
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr h]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_sub_cancel_left]
      have hinv : R / (2 * π) = l⁻¹ := by rw [hl, inv_div]
      simp only [rescale, hinv, inv_pow, mul_pow, pow_add]
      field_simp
  rw [← hsum]
  ring

/-- **Lemma `maj` (allorders.tex), the note's form with an arbitrary radius:** for `g(x) = Σ gₙ xⁿ`
with `gₙ ≥ 0` and radius `R`, and `‖ad_A‖ ≤ r < R` (`0 ≤ r`; in particular `r = 0` is allowed),
`‖∂_{t₁} ⋯ ∂_{t_j} g(ad_{A + Σ tᵢ Bᵢ}) Y |_{t=0}‖ ≤ g^{(j)}(r) ∏ᵢ 2‖Bᵢ‖ ‖Y‖`, the mixed partial
derivative being the `j`-th Fréchet derivative at `0` on the standard basis of `ℝ^j`. -/
theorem lemma_maj_radius [NeZero d] {c : ℕ → ℝ} {R : ℝ} (hc : NonnegSeriesRadius c R) (A : 𝕄)
    {j : ℕ} (B : Fin j → 𝕄) (Y : 𝕄) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < R) (hA : ‖adL A‖ ≤ r) :
    ‖iteratedFDeriv ℝ j (fun t : Fin j → ℝ ↦ commutatorSeries c (A + ∑ i, t i • B i) Y) 0
        (fun i ↦ Pi.single i 1)‖ ≤
      iteratedDeriv j (scalarSeries c) r * (∏ i, 2 * ‖B i‖) * ‖Y‖ := by
  refine (norm_iteratedFDeriv_commutatorSeries_zero_le_radius hc A B Y (hA.trans_lt hr)).trans ?_
  have hmono : (∑' n, c n * (n.descFactorial j : ℝ) * ‖adL A‖ ^ (n - j)) ≤
      ∑' n, c n * (n.descFactorial j : ℝ) * r ^ (n - j) := by
    refine Summable.tsum_le_tsum (fun n ↦ ?_)
      (hc.summable_descFactorial_mul_pow j (ContinuousLinearMap.opNorm_nonneg (adL A))
        (hA.trans_lt hr))
      (hc.summable_descFactorial_mul_pow j hr0 hr)
    have := hc.nonneg n
    gcongr
  have hre : (∑' n, c n * (n.descFactorial j : ℝ) * r ^ (n - j)) =
      iteratedDeriv j (scalarSeries c) r := by
    rw [hc.iteratedDeriv_scalarSeries_eq_tsum j (abs_lt.mpr ⟨by linarith, hr⟩),
      ← (hc.summable_descFactorial_mul_pow j hr0 hr).sum_add_tsum_nat_add j]
    have hz : ∑ i ∈ Finset.range j, (c i * (i.descFactorial j : ℝ) * r ^ (i - j)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hi), Nat.cast_zero, mul_zero,
          zero_mul]
    rw [hz, zero_add]
    exact tsum_congr fun n ↦ by rw [Nat.add_sub_cancel]
  have hprod : 0 ≤ ∏ i, 2 * ‖B i‖ := Finset.prod_nonneg fun i _ ↦ by positivity
  gcongr
  exact hmono.trans_eq hre

/-- Lemma `maj` at radius `2π` with `0 ≤ r` (the earlier `lemma_maj` needed `0 < r`). -/
theorem lemma_maj' [NeZero d] {c : ℕ → ℝ} (hc : NonnegativeSeries c) (A : 𝕄) {j : ℕ}
    (B : Fin j → 𝕄) (Y : 𝕄) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 2 * π) (hA : ‖adL A‖ ≤ r) :
    ‖iteratedFDeriv ℝ j (fun t : Fin j → ℝ ↦ commutatorSeries c (A + ∑ i, t i • B i) Y) 0
        (fun i ↦ Pi.single i 1)‖ ≤
      iteratedDeriv j (scalarSeries c) r * (∏ i, 2 * ‖B i‖) * ‖Y‖ :=
  lemma_maj_radius (nonnegativeSeries_iff_radius.mp hc) A B Y hr0 hr hA

/-- The analyticity claim of Lemma `maj` for a series of arbitrary radius `R > ‖ad_A‖`. -/
theorem analyticAt_commutatorSeries_affine_real_radius [NeZero d] {c : ℕ → ℝ} {R : ℝ}
    (hc : NonnegSeriesRadius c R) {j : ℕ} (A : 𝕄) (B : Fin j → 𝕄) (Y : 𝕄) (hA : ‖adL A‖ < R) :
    AnalyticAt ℝ (fun t : Fin j → ℝ ↦ commutatorSeries c (A + ∑ i, t i • B i) Y) 0 := by
  have hR : 0 < R := (ContinuousLinearMap.opNorm_nonneg (adL A)).trans_lt hA
  haveI : NormSMulClass ℝ (𝕄 →L[ℂ] 𝕄) := NormedSpace.toNormSMulClass (𝕜 := ℝ) (E := 𝕄 →L[ℂ] 𝕄)
  set l : ℝ := 2 * π / R with hl
  have hl0 : 0 < l := by positivity
  have hlR : l * R = 2 * π := by rw [hl]; field_simp
  rw [commutatorSeries_affine_rescale c hR A B Y]
  have hA' : ‖adL (l • A)‖ < 2 * π := by
    rw [adL_real_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hl0, ← hlR]
    gcongr
  exact analyticAt_commutatorSeries_affine_real (hc.rescale hR) (l • A) (fun i ↦ l • B i) Y hA'

end RoundedClocksExt
