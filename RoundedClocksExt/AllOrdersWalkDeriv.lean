/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersFoldRegAll
public import RoundedClocksExt.AllOrdersHadamard
public import RoundedClocksExt.AllOrdersMajorants

/-!
# Lemma `foldreg` (iv) in terms of `H` (resonance.tex)

`foldreg_iv_quant_all` bounds the fold through `Ω = W' W*`, `W = e^{-iH}`. Here `Ω` is bounded by `H`:

* `evolDeriv_mul_evol`: `D exp_{-iX}(Y) e^{iX} = −i ∫_{-1}^0 e^{iτX} Y e^{-iτX} dτ` (the library's Duhamel form).
* `integral_conjH_neg_eq_tsum`: that integral is `Σ_k (−i)^k/(k+1)! ad_X^k Y` (Hadamard, `conjH_eq_tsum`).
* `walkOmega_eq`: `Ω(s) = −i Σ_n N^n/(n+1)! (ad_{−iH(s)/N})^n H'(s)`, a positive series (`walkCoeff N`) in `ad` of the
  rescaled matrix `−iH/N`. With `N > ‖H‖_∞/π` this matrix is inside the radius `2π`, for any `‖H‖`.
* `norm_iteratedDerivWithin_walkOmega_le`: `‖Ω^{(k)}(s)‖ ≤ walkBound R b k` when `‖H‖ ≤ R` on `[0, 1]` and
  `‖H^{(i)}(s)‖ ≤ b` (`1 ≤ i ≤ k + 1`). This uses the library's derivative bounds for positive series in `ad`.
* **`foldreg_iv_quant_H`**: Lemma `foldreg` (iv) as in the .tex. `‖F^{(j)}(s)‖` is bounded explicitly in terms of
  `w` (free arc `2π − w`), `‖H‖_∞` and `max_{i ≤ m} ‖H^{(i)}(s)‖`, independently of `d`.
* **`thm_fold_dimfree_H`**: Theorem `fold` with `C_K` depending only on `K`, the free arc, `‖H‖_∞` and
  `‖H^{(m)}‖_∞`, `1 ≤ m ≤ K + 1`, not on the dimension, as stated in resonance.tex.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff Nat
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `D exp_{-iX}(Y) e^{iX} = −i ∫_{-1}^0 e^{iτX} Y e^{-iτX} dτ`. -/
theorem evolDeriv_mul_evol [NeZero d] (X Y : 𝕄) :
    evolDeriv X Y * evol X (-1) = (-I) • ∫ τ in (-1 : ℝ)..0, conjH X Y τ := by
  have hint : IntervalIntegrable (fun u : ℝ ↦ evol X (1 - u) * Y * evol X u) MeasureTheory.volume 0 1 :=
    ((((continuous_evol X).comp (continuous_const.sub continuous_id))).mul
      continuous_const).mul (continuous_evol X) |>.intervalIntegrable 0 1
  have hR := (mulR (evol X (-1))).intervalIntegral_comp_comm hint
  simp only [mulR_apply] at hR
  rw [evolDeriv_apply, evol_mul_phiSeries_eq, smul_mul_assoc, ← hR]
  congr 1
  have h := intervalIntegral.integral_comp_sub_right (a := (0:ℝ)) (b := 1) (fun τ ↦ conjH X Y τ) 1
  rw [show (0:ℝ) - 1 = -1 by norm_num, show (1:ℝ) - 1 = 0 by norm_num] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  simp only [conjH]
  rw [mul_assoc _ (evol X u), ← evol_add]
  ring_nf

/-- `∫_{-1}^0 (iτ)^k/k! dτ = (−i)^k/(k+1)!`. -/
theorem integral_neg_I_mul_pow_div_factorial (k : ℕ) :
    ∫ τ in (-1 : ℝ)..0, (I * τ) ^ k / (k.factorial : ℂ) = (-I) ^ k / ((k + 1).factorial : ℂ) := by
  have e : ∀ τ : ℝ, (I * τ) ^ k / (k.factorial : ℂ) = (I ^ k / (k.factorial : ℂ)) * ((τ ^ k : ℝ) : ℂ) := by
    intro τ; push_cast; ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, integral_pow]
  rw [Nat.factorial_succ, neg_pow]
  push_cast
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [zero_pow (Nat.succ_ne_zero k), pow_succ]
  field_simp
  ring

/-- **Hadamard, integrated over `[-1, 0]`:** `∫_{-1}^0 e^{iτX} Y e^{-iτX} dτ = Σ_k (−i)^k/(k+1)! ad_X^k Y`. -/
theorem integral_conjH_neg_eq_tsum [NeZero d] (X Y : 𝕄) :
    ∫ τ in (-1 : ℝ)..0, conjH X Y τ =
      ∑' k : ℕ, ((-I) ^ k / ((k + 1).factorial : ℂ)) • (adL X ^ k) Y := by
  obtain ⟨a, ha, hBa⟩ : ∃ a : ℝ, 0 ≤ a ∧ ∀ k, ‖(adL X ^ k) Y‖ ≤ a ^ k * ‖Y‖ :=
    ⟨‖adL X‖, ContinuousLinearMap.opNorm_nonneg _, fun k ↦ (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_pow_le _ k) (norm_nonneg _))⟩
  let f : ℕ → C(ℝ, 𝕄) := fun k ↦
    ⟨fun τ ↦ ((I * τ) ^ k / (k.factorial : ℂ)) • (adL X ^ k) Y, by fun_prop⟩
  have hf_sum : Summable fun k ↦
      ‖(f k).restrict (⟨uIcc (-1 : ℝ) 0, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((Real.summable_pow_div_factorial a).mul_right ‖Y‖)
    rw [ContinuousMap.norm_le _ (by positivity)]
    rintro ⟨τ, hτ⟩
    have hτ' : |τ| ≤ 1 := by
      have hτ2 : τ ∈ uIcc (-1 : ℝ) 0 := hτ
      rw [uIcc_of_le (by norm_num)] at hτ2
      exact abs_le.mpr ⟨by linarith [hτ2.1], by linarith [hτ2.2]⟩
    simp only [f, ContinuousMap.restrict_apply, ContinuousMap.coe_mk]
    rw [norm_smul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_natCast]
    have hB := hBa k
    calc |τ| ^ k / (k.factorial : ℝ) * ‖(adL X ^ k) Y‖
        ≤ 1 ^ k / (k.factorial : ℝ) * (a ^ k * ‖Y‖) := by gcongr
      _ = a ^ k / (k.factorial : ℝ) * ‖Y‖ := by rw [one_pow]; ring
  have hswap := intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm
    (a := (-1 : ℝ)) (b := (0 : ℝ)) hf_sum
  rw [intervalIntegral.integral_congr fun τ _ ↦ conjH_eq_tsum X Y τ]
  have e : ∀ τ : ℝ, (∑' k : ℕ, ((I * τ) ^ k / (k.factorial : ℂ)) • (adL X ^ k) Y) =
      ∑' k : ℕ, f k τ := fun τ ↦ rfl
  simp_rw [e]
  rw [← hswap]
  congr 1
  funext k
  show (∫ τ in (-1 : ℝ)..0, ((I * τ) ^ k / (k.factorial : ℂ)) • (adL X ^ k) Y) = _
  rw [intervalIntegral.integral_smul_const, integral_neg_I_mul_pow_div_factorial]

/-- The coefficients `N^n/(n+1)!` of the rescaled walk series. -/
def walkCoeff (N : ℕ) (n : ℕ) : ℝ := (N : ℝ) ^ n / ((n + 1).factorial : ℝ)

theorem nonnegativeSeries_walkCoeff (N : ℕ) : NonnegativeSeries (walkCoeff N) where
  nonneg n := by unfold walkCoeff; positivity
  converges r hr _ := by
    refine Summable.of_nonneg_of_le (fun n ↦ by unfold walkCoeff; positivity) (fun n ↦ ?_)
      (Real.summable_pow_div_factorial ((N : ℝ) * r))
    unfold walkCoeff
    rw [mul_pow, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast Nat.factorial_pos n)
      (by exact_mod_cast Nat.factorial_le (Nat.le_succ n))

/-- The series of `integral_conjH_neg_eq_tsum` as the positive series `walkCoeff N` in `ad_{−iX/N}`. -/
theorem tsum_eq_walkSeries [NeZero d] {N : ℕ} (hN : 0 < N) (X Y : 𝕄)
    (ha : ‖adL (((-I) / (N : ℂ)) • X)‖ < 2 * π) :
    ∑' k : ℕ, ((-I) ^ k / ((k + 1).factorial : ℂ)) • (adL X ^ k) Y =
      commutatorSeries (walkCoeff N) (((-I) / (N : ℂ)) • X) Y := by
  haveI : IsScalarTower ℂ (𝕄 →L[ℂ] 𝕄) (𝕄 →L[ℂ] 𝕄) :=
    ⟨fun r f g ↦ ContinuousLinearMap.ext fun x ↦ by
      simp only [smul_eq_mul, ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply]⟩
  haveI : SMulCommClass ℂ (𝕄 →L[ℂ] 𝕄) (𝕄 →L[ℂ] 𝕄) :=
    ⟨fun r f g ↦ ContinuousLinearMap.ext fun x ↦ by
      simp only [smul_eq_mul, ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply, map_smul]⟩
  rw [commutatorSeries_eq_tsum (nonnegativeSeries_walkCoeff N) _ _ ha, adL_complex_smul]
  congr 1
  funext n
  rw [smul_pow, ContinuousLinearMap.smul_apply, smul_smul]
  congr 1
  unfold walkCoeff
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  push_cast
  rw [div_pow]
  field_simp

/-- **`Ω = W' W*` as a positive series:** for `W = e^{-iH}`, `H(s)` Hermitian, `H` differentiable within `D` at `s`,
`‖ad_{H(s)}‖ < 2πN`: `W'(s) W(s)* = −i Σ_n N^n/(n+1)! (ad_{−iH(s)/N})^n H'(s)`. -/
theorem walkOmega_eq [NeZero d] {H : ℝ → 𝕄} {D : Set ℝ} {s : ℝ} (hHs : (H s).IsHermitian)
    (hHd : DifferentiableWithinAt ℝ H D s) (hD : UniqueDiffWithinAt ℝ D s) {N : ℕ} (hN : 0 < N)
    (ha : ‖adL (((-I) / (N : ℂ)) • H s)‖ < 2 * π) :
    derivWithin (fun z ↦ evol (H z) 1) D s * star (evol (H s) 1) =
      (-I) • commutatorSeries (walkCoeff N) (((-I) / (N : ℂ)) • H s) (derivWithin H D s) := by
  have h1 : HasDerivWithinAt (fun z ↦ evol (H z) 1) (evolDeriv (H s) (derivWithin H D s)) D s :=
    ((hasFDerivAt_evol_one hHs).restrictScalars ℝ).comp_hasDerivWithinAt s hHd.hasDerivWithinAt
  rw [h1.derivWithin hD, star_evol_eq hHs, evolDeriv_mul_evol, integral_conjH_neg_eq_tsum,
    tsum_eq_walkSeries hN _ _ ha]

section BanachSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [Nontrivial E]

/-- `NonnegativeSeries.contDiffAt_apply` of the library at every order `n`. -/
theorem contDiffAt_algebraSeries_apply {c : ℕ → ℝ} (hc : NonnegativeSeries c)
    (L : E →L[ℂ] (E →L[ℂ] E)) (a b : E) (ha : ‖L a‖ < 2 * π) (n : ℕ) :
    ContDiffAt ℂ n (fun p : E × E ↦ algebraSeries c (L p.1) p.2) (a, b) := by
  have hs : ContDiffAt ℂ n (algebraSeries c : (E →L[ℂ] E) → (E →L[ℂ] E)) (L a) :=
    (hc.analytic _ (mem_ball_zero_iff.mpr ha)).contDiffAt
  have hl : ContDiffAt ℂ n (fun p : E × E ↦ L p.1) (a, b) :=
    L.contDiff.contDiffAt.comp (a, b) contDiffAt_fst
  exact (hs.comp (a, b) hl).clm_apply contDiffAt_snd

end BanachSpace

/-- `z ↦ g(ad_{X z}) Y z` is `C^n` for a positive series `g` while `‖ad_{X z}‖ < 2π`. -/
theorem contDiffOn_commutatorSeries_comp [NeZero d] {c : ℕ → ℝ} (hc : NonnegativeSeries c) {X Y : ℝ → 𝕄}
    {S : Set ℝ} {n : ℕ} (hX : ContDiffOn ℝ n X S) (hY : ContDiffOn ℝ n Y S)
    (ha : ∀ z ∈ S, ‖adL (X z)‖ < 2 * π) :
    ContDiffOn ℝ n (fun z ↦ commutatorSeries c (X z) (Y z)) S := by
  intro z hz
  have hloc := (contDiffAt_algebraSeries_apply hc (adLCLM d) (X z) (Y z) (ha z hz) n).restrict_scalars ℝ
  exact hloc.comp_contDiffWithinAt z ((hX.prodMk hY) z hz)

/-! ## The bound on `Ω^{(k)}` -/

/-- The rescaling integer `N = ⌈R/π⌉ + 1 > R/π`. -/
def walkN (R : ℝ) : ℕ := ⌈R / π⌉₊ + 1

theorem walkN_pos (R : ℝ) : 0 < walkN R := Nat.succ_pos _

theorem lt_walkN {R : ℝ} : R / π < walkN R := by
  unfold walkN; push_cast; linarith [Nat.le_ceil (R / π)]

/-- **The bound on `‖Ω^{(k)}(s)‖`** from `‖H‖ ≤ R` on `[0, 1]` and `‖H^{(i)}(s)‖ ≤ b`, `1 ≤ i ≤ k + 1`. -/
def walkBound (R b : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
    (i ! * (∑ j ∈ Finset.range (i + 1),
      iteratedDeriv j (scalarSeries (walkCoeff (walkN R))) (2 * R / walkN R)) * (2 * max 1 b) ^ i) * b

theorem walkBound_nonneg {R b : ℝ} (hR : 0 ≤ R) (hb : 0 ≤ b) (k : ℕ) : 0 ≤ walkBound R b k := by
  have hr : 2 * R / walkN R < 2 * π := by
    have hN : (0 : ℝ) < walkN R := by exact_mod_cast walkN_pos R
    rw [div_lt_iff₀ hN]
    have := lt_walkN (R := R)
    rw [div_lt_iff₀ Real.pi_pos] at this
    nlinarith
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have := Finset.sum_nonneg fun j (_ : j ∈ Finset.range (i + 1)) ↦
    iteratedDeriv_scalarSeries_nonneg (nonnegativeSeries_walkCoeff (walkN R)) j
      (r := 2 * R / walkN R) (by positivity) hr
  have : 0 ≤ 2 * max 1 b := by positivity
  positivity

theorem norm_iteratedDerivWithin_walkOmega_le [NeZero d] (H : ℝ → 𝕄)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) (m : ℕ)
    (hsm : ContDiffOn ℝ (m + 1 : ℕ) H (Icc 0 1)) {R : ℝ} (hR : ∀ z ∈ Icc (0 : ℝ) 1, ‖H z‖ ≤ R) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {b : ℝ} (hb : ∀ i, 1 ≤ i → i ≤ m + 1 → ‖iteratedDerivWithin i H (Icc 0 1) s‖ ≤ b) :
    ∀ k ≤ m, ‖iteratedDerivWithin k
      (fun z ↦ derivWithin (fun y ↦ evol (H y) 1) (Icc 0 1) z * star (evol (H z) 1)) (Icc 0 1) s‖ ≤
        walkBound R b k := by
  intro k hk
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  set N := walkN R with hNdef
  have hNpos : 0 < N := walkN_pos R
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  have hNR : R / π < N := lt_walkN
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR s hs)
  set c : ℂ := (-I) / (N : ℂ) with hcdef
  have hcn : ‖c‖ = 1 / N := by
    rw [hcdef, norm_div, norm_neg, Complex.norm_I, Complex.norm_natCast]
  set X : ℝ → 𝕄 := fun z ↦ c • H z with hXdef
  have hadX : ∀ z ∈ Icc (0 : ℝ) 1, ‖adL (X z)‖ ≤ 2 * R / N := fun z hz ↦ by
    refine (norm_adL_le _).trans ?_
    rw [hXdef]; simp only
    rw [norm_smul, hcn]
    have := hR z hz
    rw [show 2 * R / (N:ℝ) = 2 * (1 / N * R) by ring]
    gcongr
  have hr : 2 * R / N < 2 * π := by
    rw [div_lt_iff₀ (by linarith)]
    rw [div_lt_iff₀ Real.pi_pos] at hNR
    nlinarith
  -- `Ω` as the series, on `[0, 1]`
  have hEq : EqOn (fun z ↦ derivWithin (fun y ↦ evol (H y) 1) (Icc 0 1) z * star (evol (H z) 1))
      (fun z ↦ (-I) • commutatorSeries (walkCoeff N) (X z) (derivWithin H (Icc 0 1) z)) (Icc 0 1) :=
    fun z hz ↦ walkOmega_eq (hH z hz) ((hsm.differentiableOn (by simp)) z hz) (hD z hz) hNpos
      ((hadX z hz).trans_lt hr)
  rw [iteratedDerivWithin_congr hEq hs]
  have hXsm : ContDiffOn ℝ (m + 1 : ℕ) X (Icc 0 1) := hsm.const_smul c
  have hH'sm : ContDiffOn ℝ m (derivWithin H (Icc 0 1)) (Icc 0 1) :=
    hsm.derivWithin hD (by exact_mod_cast le_rfl)
  have hser : ContDiffOn ℝ k (fun z ↦ commutatorSeries (walkCoeff N) (X z) (derivWithin H (Icc 0 1) z))
      (Icc 0 1) :=
    contDiffOn_commutatorSeries_comp (nonnegativeSeries_walkCoeff N)
      (hXsm.of_le (by exact_mod_cast (by omega : k ≤ m + 1))) (hH'sm.of_le (by exact_mod_cast hk))
      (fun z hz ↦ (hadX z hz).trans_lt hr)
  show ‖iteratedDerivWithin k ((-I) • fun z ↦ commutatorSeries (walkCoeff N) (X z)
    (derivWithin H (Icc 0 1) z)) (Icc 0 1) s‖ ≤ _
  rw [iteratedDerivWithin_const_smul (h := hD) (hx := hs) (-I) (hser s hs), norm_smul, norm_neg,
    Complex.norm_I, one_mul]
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 1 le_rfl (by omega))
  set B := max 1 b with hBdef
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedDerivWithin i X (Icc 0 1) s‖ ≤ B ^ i := by
    intro i hi1 hik
    have e : iteratedDerivWithin i X (Icc 0 1) s = c • iteratedDerivWithin i H (Icc 0 1) s :=
      iteratedDerivWithin_const_smul (h := hD) (hx := hs) c
        ((hsm.of_le (by exact_mod_cast (by omega : i ≤ m + 1))) s hs)
    rw [e, norm_smul, hcn]
    have h1 := hb i hi1 (by omega)
    calc 1 / (N : ℝ) * ‖iteratedDerivWithin i H (Icc 0 1) s‖ ≤ 1 * b := by
          gcongr
          · exact (div_le_one (by linarith)).mpr hN1
      _ ≤ B := by rw [one_mul]; exact le_max_right _ _
      _ ≤ B ^ i := le_self_pow₀ hB1 (by omega)
  have h := norm_iteratedDerivWithin_commutatorSeries_comp_le (nonnegativeSeries_walkCoeff N)
    (hXsm.of_le (by exact_mod_cast (by omega : k ≤ m + 1))) (hH'sm.of_le (by exact_mod_cast hk)) hD
    (fun z hz ↦ (hadX z hz).trans_lt hr) hs (hadX s hs) hr hB
  refine h.trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hc0 : 0 ≤ (k.choose i : ℝ) * (i ! * (∑ j ∈ Finset.range (i + 1),
      iteratedDeriv j (scalarSeries (walkCoeff N)) (2 * R / N)) * (2 * B) ^ i) := by
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.range (i + 1)) ↦
      iteratedDeriv_scalarSeries_nonneg (nonnegativeSeries_walkCoeff N) j
        (r := 2 * R / N) (by positivity) hr
    have : 0 ≤ 2 * B := by linarith
    positivity
  refine mul_le_mul_of_nonneg_left ?_ hc0
  rw [← iteratedDerivWithin_succ']
  exact hb _ (by omega) (by omega)

/-- **Lemma `foldreg` (iv), quantitative, every order, in terms of `H`** (resonance.tex). Let `H ∈ C^m[0, 1]`
(`m ≥ 1`) be Hermitian with `‖H‖ ≤ R` on `[0, 1]` and a cut `a` of free arc `2π − w` (`0 ≤ w < 2π`), and let `F`
be the fold. If `‖H^{(i)}(s)‖ ≤ b` for `1 ≤ i ≤ m`, then for `1 ≤ j ≤ m`
`‖F^{(j)}(s)‖ ≤ foldBound w (Σ_{k<m} walkBound R b k) j`, an explicit bound independent of the dimension. -/
theorem foldreg_iv_quant_H [NeZero d] (m : ℕ) (hm : 1 ≤ m) (H : ℝ → 𝕄)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) (hsm : ContDiffOn ℝ m H (Icc 0 1)) {R : ℝ}
    (hR : ∀ z ∈ Icc (0 : ℝ) 1, ‖H z‖ ≤ R) (a : ℝ → ℝ) (ha : ContinuousOn a (Icc (0 : ℝ) 1)) {w : ℝ}
    (hw0 : 0 ≤ w) (hw : w < 2 * π) (F : ℝ → 𝕄) (hF : ∀ s ∈ Icc (0 : ℝ) 1, (F s).IsHermitian)
    (hwin : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) i, (hF s hs).eigenvalues i ∈ Icc (a s) (a s + w))
    (he : ∀ s ∈ Icc (0 : ℝ) 1, evol (F s) 1 = evol (H s) 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {b : ℝ}
    (hb : ∀ i, 1 ≤ i → i ≤ m → ‖iteratedDerivWithin i H (Icc 0 1) s‖ ≤ b) :
    ∀ j, 1 ≤ j → j ≤ m → ‖iteratedDerivWithin j F (Icc 0 1) s‖ ≤
      foldBound w (∑ k ∈ Finset.range m, walkBound R b k) j := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR s hs)
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 1 le_rfl (by omega))
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  refine foldreg_iv_quant_all (m' + 1) hm H hH hsm a ha hw0 hw F hF hwin he s hs _ fun k hk ↦ ?_
  rw [show m' + 1 - 1 = m' by omega] at hk
  refine (norm_iteratedDerivWithin_walkOmega_le H hH m' hsm hR hs hb k hk).trans ?_
  exact Finset.single_le_sum (f := fun k ↦ walkBound R b k) (fun k _ ↦ walkBound_nonneg hR0 hb0 k)
    (Finset.mem_range.mpr (by omega))

/-- **Theorem `fold`, as stated in resonance.tex**: `C_K` depends only on `K`, the free arc `2π − w`, `‖H‖_∞` and
`‖H^{(m)}‖_∞` (`1 ≤ m ≤ K + 1`), not on the dimension. For every `K ≥ 1`, `0 ≤ w < 2π`, `R, b` there is `C` such
that, in every dimension, for `H ∈ C^{K+1}[0, 1]` Hermitian with `‖H‖ ≤ R` and `‖H^{(m)}‖ ≤ b` on `[0, 1]`, its fold
`F` for a cut of free arc `2π − w`, and `H = F + 2πQ` (`Q` Hermitian, commuting with `F`, `e^{2πiQ} = 1`):
`‖V(T) − e^{-iH(1)/2} Ũ_K(T−½ ← ½) e^{-iH(0)/2}‖ ≤ C/T^K` for every `T ≥ 2` and every evolution `Ũ_K` of
`t ↦ F_K(t/T)`. -/
theorem thm_fold_dimfree_H (K : ℕ) (hK : 1 ≤ K) {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) (R b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero d] (H F Q : ℝ → Matrix (Fin d) (Fin d) ℂ)
      (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian),
      ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1) →
      (∀ z ∈ Icc (0 : ℝ) 1, ‖H z‖ ≤ R) →
      (∀ i, 1 ≤ i → i ≤ K + 1 → ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin i H (Icc 0 1) y‖ ≤ b) →
      ∀ (a : ℝ → ℝ), ContinuousOn a (Icc (0 : ℝ) 1) →
      ∀ (hF : ∀ s ∈ Icc (0 : ℝ) 1, (F s).IsHermitian),
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1) i, (hF s hs).eigenvalues i ∈ Icc (a s) (a s + w)) →
      (∀ s ∈ Icc (0 : ℝ) 1, evol (F s) 1 = evol (H s) 1) →
      (∀ s ∈ Icc (0 : ℝ) 1, H s = F s + ((2 * π : ℝ) : ℂ) • Q s) →
      (∀ s ∈ Icc (0 : ℝ) 1, (Q s).IsHermitian) →
      (∀ s ∈ Icc (0 : ℝ) 1, Commute (F s) (Q s)) →
      (∀ s ∈ Icc (0 : ℝ) 1, NormedSpace.exp ((2 * π * I : ℂ) • Q s) = 1) →
      ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → Matrix (Fin d) (Fin d) ℂ,
        IsEvolution (fun t ↦ corrGen F (PhiOn (Icc 0 1) F) K (1 / T) (t / T)) U 0 T →
        ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) -
          evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U (1 / 2))) * evol (H 0) (1 / 2)‖ ≤
            C / T ^ K := by
  set om : ℝ := ∑ k ∈ Finset.range (K + 1), |walkBound R b k| with homdef
  obtain ⟨C, hC0, hC⟩ := thm_fold_dimfree K hK hw0 hw om
  refine ⟨C, hC0, ?_⟩
  intro d _ H F Q hH hsm hR hb a ha hF hwin he hHF hQh hFQ hQ T hT U hU
  refine hC d H F Q hH hsm a ha hF hwin he hHF hQh hFQ hQ (fun s hs j hj ↦ ?_) T hT U hU
  refine (norm_iteratedDerivWithin_walkOmega_le H hH K hsm hR hs (fun i h1 h2 ↦ hb i h1 h2 s hs) j hj).trans ?_
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun k ↦ |walkBound R b k|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr (by omega)))

end RoundedClocksExt
