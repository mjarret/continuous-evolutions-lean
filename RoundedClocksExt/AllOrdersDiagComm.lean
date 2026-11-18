/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersBlockFact
public import Mathlib.Tactic.Module

/-!
# `lem:diag` of samples.tex: the diagonal of `Φ₂[H_φ]` (item (11))

The diagonal blocks of the order-2 corrector of `H_φ` are read off Proposition 12's ordered-integral form
(`PhiOn_two_eq_ordered`): the inverse cell average `κ̂(ad_H)` and every multiplier `f(ad_H)` act as `f(0)` on a diagonal
block, `S''(0) = −1/12`, `S'(0) = 0`, and the off-diagonal blocks of `u₁(τ) = e^{iτH}(τH' + Φ₁)e^{−iτH}` are
`F_{x_{pq}}(τ) P_p H' P_q` with `F_x(τ) = e^{iτx}(τ − i x 𝒩(x))` (`cellF`), because the frame gives `Φ₁ = i[A, H_φ]`.
`cellF_double_integral` then gives the commutator term of `lem:diag`, with the function `−(1/12 − 𝒩 + x²𝒩²)`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}

/-! ## Multipliers on blocks of an orthogonal resolution -/

theorem adFunC_one_eq {U : Matrix (Fin d) (Fin d) ℂ} (hUU : star U * U = 1) (hUU' : U * star U = 1)
    (e : Fin d → ℝ) (Z : Matrix (Fin d) (Fin d) ℂ) : adFunC U e (fun _ ↦ 1) Z = Z :=
  (adFunC_eq_fAd hUU hUU' e _ Z).trans ((Killing.Resolution.ofUnitary hUU hUU' e).fAd_one Z)

theorem conjH_eq_adFunC {h U : Matrix (Fin d) (Fin d) ℂ} {e : Fin d → ℝ} (hUU : star U * U = 1)
    (hUU' : U * star U = 1) (hHU : h = U * diagonal (fun i ↦ (e i : ℂ)) * star U) (Y : Matrix (Fin d) (Fin d) ℂ)
    (τ : ℝ) : conjH h Y τ = adFunC U e (fun x ↦ Complex.exp (I * τ * (x : ℂ))) Y := by
  refine eq_of_conj_eq hUU' ?_
  ext a b
  rw [conjH_eigen_entry hUU hUU' hHU, adFunC_eigen_entry hUU]

theorem trace_proj_mul_eq_sandwich {P X : Matrix (Fin d) (Fin d) ℂ} (hP : P * P = P) :
    (P * X).trace = (P * X * P).trace := by
  rw [Matrix.trace_mul_comm (P * X) P, ← Matrix.mul_assoc, hP]

theorem eigenvalues_window_of_decomp {h : Matrix (Fin d) (Fin d) ℂ} (hh : h.IsHermitian) (μ : Fin d → ℝ)
    (P : Fin d → Matrix (Fin d) (Fin d) ℂ) (hdec : h = ∑ p, ((μ p : ℝ) : ℂ) • P p)
    (hmul : ∀ p q, P p * P q = if p = q then P p else 0) (hsum : ∑ p, P p = 1)
    (hw : ∀ p q, |μ p - μ q| < 2 * π) : ∀ i j, |hh.eigenvalues i - hh.eigenvalues j| < 2 * π := fun i j ↦ by
  obtain ⟨w', hlt, hle⟩ := exists_width_of_decomp hh μ P hdec hmul hsum hw
  exact (hle i j).trans_lt hlt

/-- Blocks of a multiplier in the spectral eigenbasis: `P_r f(ad_h) Z P_t = f(μ_r − μ_t) P_r Z P_t`. -/
theorem proj_adFunC_proj' {h : Matrix (Fin d) (Fin d) ℂ} (hh : h.IsHermitian) (μ : Fin d → ℝ)
    (P : Fin d → Matrix (Fin d) (Fin d) ℂ) (hdec : h = ∑ p, ((μ p : ℝ) : ℂ) • P p)
    (hmul : ∀ p q, P p * P q = if p = q then P p else 0) (hsum : ∑ p, P p = 1) (f : ℝ → ℂ)
    (Z : Matrix (Fin d) (Fin d) ℂ) (r t : Fin d) :
    P r * adFunC (hh.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) hh.eigenvalues f Z * P t =
      f (μ r - μ t) • (P r * Z * P t) := by
  rw [adFunC_eq_sum_blocks (Unitary.coe_star_mul_self _) (Unitary.coe_mul_star_self _)
      (eigen_decomp_of_isHermitian hh) μ P hdec hmul hsum, proj_sandwich_sum_blocks' μ P hmul]

/-- Blocks of `κ̂(ad_h)`: `P_r κ̂(ad_h) Z P_t = S(μ_r − μ_t)⁻¹ P_r Z P_t`. -/
theorem proj_cellAvgInv_proj' {h : Matrix (Fin d) (Fin d) ℂ} (hh : h.IsHermitian) (μ : Fin d → ℝ)
    (P : Fin d → Matrix (Fin d) (Fin d) ℂ) (hdec : h = ∑ p, ((μ p : ℝ) : ℂ) • P p)
    (hmul : ∀ p q, P p * P q = if p = q then P p else 0) (hsum : ∑ p, P p = 1)
    (hw : ∀ p q, |μ p - μ q| < 2 * π) (Z : Matrix (Fin d) (Fin d) ℂ) (r t : Fin d) :
    P r * cellAvgInv h Z * P t = (cellSinc (μ r - μ t))⁻¹ • (P r * Z * P t) := by
  have hwe := eigenvalues_window_of_decomp hh μ P hdec hmul hsum hw
  have hUU := Unitary.coe_star_mul_self hh.eigenvectorUnitary
  have hUU' := Unitary.coe_mul_star_self hh.eigenvectorUnitary
  have hHU := eigen_decomp_of_isHermitian hh
  rw [show cellAvgInv h Z = cellAvgInv h (adFunC (hh.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
      hh.eigenvalues (fun _ ↦ 1) Z) by rw [adFunC_one_eq hUU hUU'],
    cellAvgInv_adFunC hUU hUU' hHU hwe, proj_adFunC_proj' hh μ P hdec hmul hsum]
  simp only [one_div]

/-- Blocks of the conjugation: `P_r e^{iτh} Y e^{−iτh} P_t = e^{iτ(μ_r − μ_t)} P_r Y P_t`. -/
theorem proj_conjH_proj {h : Matrix (Fin d) (Fin d) ℂ} (hh : h.IsHermitian) (μ : Fin d → ℝ)
    (P : Fin d → Matrix (Fin d) (Fin d) ℂ) (hdec : h = ∑ p, ((μ p : ℝ) : ℂ) • P p)
    (hmul : ∀ p q, P p * P q = if p = q then P p else 0) (hsum : ∑ p, P p = 1) (Y : Matrix (Fin d) (Fin d) ℂ)
    (τ : ℝ) (r t : Fin d) :
    P r * conjH h Y τ * P t = Complex.exp (I * τ * ((μ r - μ t : ℝ) : ℂ)) • (P r * Y * P t) := by
  rw [conjH_eq_adFunC (Unitary.coe_star_mul_self _) (Unitary.coe_mul_star_self _) (eigen_decomp_of_isHermitian hh),
    proj_adFunC_proj' hh μ P hdec hmul hsum]

/-- Diagonal blocks of a multiplier in the spectral eigenbasis: `P_r f(ad_h) Z P_r = f(0) P_r Z P_r`. -/
theorem proj_adFunC_proj {h : Matrix (Fin d) (Fin d) ℂ} (hh : h.IsHermitian) (μ : Fin d → ℝ)
    (P : Fin d → Matrix (Fin d) (Fin d) ℂ) (hdec : h = ∑ p, ((μ p : ℝ) : ℂ) • P p)
    (hmul : ∀ p q, P p * P q = if p = q then P p else 0) (hsum : ∑ p, P p = 1) (f : ℝ → ℂ)
    (Z : Matrix (Fin d) (Fin d) ℂ) (r : Fin d) :
    P r * adFunC (hh.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) hh.eigenvalues f Z * P r =
      f 0 • (P r * Z * P r) := by
  rw [proj_adFunC_proj' hh μ P hdec hmul hsum, sub_self]

/-- `κ̂(ad_h)` is the identity on diagonal blocks: `P_r κ̂(ad_h) Z P_r = P_r Z P_r` (`κ̂(0) = 1/S(0) = 1`). -/
theorem proj_cellAvgInv_proj {h : Matrix (Fin d) (Fin d) ℂ} (hh : h.IsHermitian) (μ : Fin d → ℝ)
    (P : Fin d → Matrix (Fin d) (Fin d) ℂ) (hdec : h = ∑ p, ((μ p : ℝ) : ℂ) • P p)
    (hmul : ∀ p q, P p * P q = if p = q then P p else 0) (hsum : ∑ p, P p = 1)
    (hw : ∀ p q, |μ p - μ q| < 2 * π) (Z : Matrix (Fin d) (Fin d) ℂ) (r : Fin d) :
    P r * cellAvgInv h Z * P r = P r * Z * P r := by
  rw [proj_cellAvgInv_proj' hh μ P hdec hmul hsum hw, sub_self, cellSinc_zero, inv_one, one_smul]

theorem proj_mul_of_decomp {h : Matrix (Fin d) (Fin d) ℂ} (μ : Fin d → ℝ) (P : Fin d → Matrix (Fin d) (Fin d) ℂ)
    (hdec : h = ∑ p, ((μ p : ℝ) : ℂ) • P p) (hmul : ∀ p q, P p * P q = if p = q then P p else 0) (r : Fin d) :
    P r * h = ((μ r : ℝ) : ℂ) • P r := by
  simp [hdec, Finset.mul_sum, hmul]

/-! ## The ordered double integral on a diagonal block -/

/-- For `u` whose blocks are `P_a u(τ) P_b = g_{ab}(τ) B_{ab}`:
`tr (P_p ∫ u(τ) ∫_{−1/2}^{τ} u) = Σ_q (∫ g_{pq}(τ) ∫_{−1/2}^{τ} g_{qp}) tr (B_{pq} B_{qp})`. -/
theorem trace_proj_ordered_integral (P : Fin d → Matrix (Fin d) (Fin d) ℂ)
    (hmul : ∀ p q, P p * P q = if p = q then P p else 0) (hsum : ∑ p, P p = 1) {u : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hu : Continuous u) (g : Fin d → Fin d → ℝ → ℂ) (hg : ∀ a b, Continuous (g a b))
    (B : Fin d → Fin d → Matrix (Fin d) (Fin d) ℂ) (hblk : ∀ a b τ, P a * u τ * P b = g a b τ • B a b) (p : Fin d) :
    (P p * ∫ τ in (-1 / 2 : ℝ)..(1 / 2), u τ * ∫ σ in (-1 / 2 : ℝ)..τ, u σ).trace =
      ∑ q, (∫ τ in (-1 / 2 : ℝ)..(1 / 2), g p q τ * ∫ σ in (-1 / 2 : ℝ)..τ, g q p σ) * (B p q * B q p).trace := by
  set Q : ℝ → Matrix (Fin d) (Fin d) ℂ := fun τ ↦ ∫ σ in (-1 / 2 : ℝ)..τ, u σ with hQ
  have hQc : Continuous Q := intervalIntegral.continuous_primitive (fun a b ↦ hu.intervalIntegrable a b) _
  have hGc : ∀ a b, Continuous fun τ ↦ ∫ σ in (-1 / 2 : ℝ)..τ, g a b σ := fun a b ↦
    intervalIntegral.continuous_primitive (fun x y ↦ (hg a b).intervalIntegrable x y) _
  let L : Matrix (Fin d) (Fin d) ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap ((Matrix.traceLinearMap (Fin d) ℂ ℂ).comp (LinearMap.mulLeft ℂ (P p)))
  have hL : ∀ X, L X = (P p * X).trace := fun X ↦ rfl
  have hint : IntervalIntegrable (fun τ ↦ u τ * Q τ) volume (-1 / 2 : ℝ) (1 / 2) :=
    (hu.mul hQc).intervalIntegrable _ _
  rw [← hL, ← L.intervalIntegral_comp_comm hint]
  simp only [hL]
  have hidem : ∀ a, P a * P a = P a := fun a ↦ by rw [hmul, if_pos rfl]
  have hPQP : ∀ a b τ, P a * Q τ * P b = (∫ σ in (-1 / 2 : ℝ)..τ, g a b σ) • B a b := by
    intro a b τ
    have := (ContinuousLinearMap.mulLeftRight ℂ (Matrix (Fin d) (Fin d) ℂ) (P a) (P b)).intervalIntegral_comp_comm
      (μ := volume) (hu.intervalIntegrable (-1 / 2 : ℝ) τ)
    simp only [ContinuousLinearMap.mulLeftRight_apply] at this
    rw [hQ]
    simp only
    rw [← this]
    simp_rw [hblk a b]
    exact intervalIntegral.integral_smul_const _ _
  have hpt : ∀ τ, (P p * (u τ * Q τ)).trace =
      ∑ q, g p q τ * (∫ σ in (-1 / 2 : ℝ)..τ, g q p σ) * (B p q * B q p).trace := by
    intro τ
    have e1 : P p * (u τ * Q τ) = ∑ q, P p * u τ * P q * Q τ := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, hsum, Matrix.mul_one, Matrix.mul_assoc]
    rw [e1, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← trace_sandwich_mul_sandwich (hidem p) (hidem q), hblk, hPQP, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    ring
  simp only [hpt]
  have hi : ∀ q ∈ Finset.univ, IntervalIntegrable
      (fun τ ↦ (g p q τ * ∫ σ in (-1 / 2 : ℝ)..τ, g q p σ) * (B p q * B q p).trace) volume (-1 / 2 : ℝ) (1 / 2) :=
    fun q _ ↦ (((hg p q).mul (hGc q p)).mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_finset_sum hi]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [intervalIntegral.integral_mul_const]

/-! ## The scalar function `F_x(τ) = e^{iτx}(τ − i x 𝒩(x))` -/

/-- `F_x(τ) = e^{iτx}(τ − i x 𝒩(x))`, the block profile of `u₁` (samples.tex, proof of `lem:diag`). -/
def cellF (x τ : ℝ) : ℂ := Complex.exp (((τ * x : ℝ) : ℂ) * I) * ((τ : ℂ) - ((x * frameMult x : ℝ) : ℂ) * I)

theorem continuous_cellF (x : ℝ) : Continuous (cellF x) := by
  unfold cellF; fun_prop

theorem cellF_neg (x τ : ℝ) : cellF (-x) τ = starRingEnd ℂ (cellF x τ) := by
  simp only [cellF, frameMult_neg, map_mul, map_sub, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf

theorem integral_conj' {f : ℝ → ℂ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    ∫ x in a..b, starRingEnd ℂ (f x) = starRingEnd ℂ (∫ x in a..b, f x) := by
  have := (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.intervalIntegral_comp_comm hf
  simpa using this

/-- `cellF_double_integral` for all `|x| < 2π` (at `x = 0` both sides vanish; Lean's `1/0 = 0`). -/
theorem cellF_double_integral' (x : ℝ) (hx : |x| < 2 * π) :
    ∫ τ₁ in (-1 / 2 : ℝ)..(1 / 2), cellF x τ₁ * starRingEnd ℂ (∫ τ₂ in (-1 / 2 : ℝ)..τ₁, cellF x τ₂) =
      I * (((1 / (12 * x) - frameMult x / x + x * frameMult x ^ 2 : ℝ)) : ℂ) := by
  by_cases hx0 : x = 0
  · subst hx0
    have hF : ∀ τ, cellF 0 τ = ((τ : ℝ) : ℂ) := fun τ ↦ by simp [cellF]
    simp only [hF]
    have hin : ∀ τ₁ : ℝ, ∫ τ₂ in (-1 / 2 : ℝ)..τ₁, ((τ₂ : ℝ) : ℂ) = (((τ₁ ^ 2 - 1 / 4) / 2 : ℝ) : ℂ) := by
      intro τ₁
      rw [intervalIntegral.integral_ofReal, integral_id]
      norm_num
    simp only [hin, Complex.conj_ofReal, ← Complex.ofReal_mul]
    rw [intervalIntegral.integral_ofReal]
    have hd : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ ↦ τ ^ 4 / 8 - τ ^ 2 / 16) (τ * ((τ ^ 2 - 1 / 4) / 2)) τ := by
      intro τ
      have := (((hasDerivAt_pow 4 τ).div_const 8).sub ((hasDerivAt_pow 2 τ).div_const 16))
      convert this using 1
      push_cast; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd τ)
      ((by fun_prop : Continuous fun τ : ℝ ↦ τ * ((τ ^ 2 - 1 / 4) / 2)).intervalIntegrable _ _)]
    simp
    norm_num
  · exact cellF_double_integral x hx0 hx

theorem integral_cellF_neg (x τ : ℝ) :
    ∫ σ in (-1 / 2 : ℝ)..τ, cellF (-x) σ = starRingEnd ℂ (∫ σ in (-1 / 2 : ℝ)..τ, cellF x σ) := by
  simp only [cellF_neg]
  exact integral_conj' ((continuous_cellF x).intervalIntegrable _ _)

theorem trace_proj_adFunC {h : Matrix (Fin d) (Fin d) ℂ} (hh : h.IsHermitian) (μ : Fin d → ℝ)
    (P : Fin d → Matrix (Fin d) (Fin d) ℂ) (hdec : h = ∑ p, ((μ p : ℝ) : ℂ) • P p)
    (hmul : ∀ p q, P p * P q = if p = q then P p else 0) (hsum : ∑ p, P p = 1) (f : ℝ → ℂ)
    (Z : Matrix (Fin d) (Fin d) ℂ) (r : Fin d) :
    (P r * adFunC (hh.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) hh.eigenvalues f Z).trace =
      f 0 * (P r * Z).trace := by
  have hPP : P r * P r = P r := by rw [hmul, if_pos rfl]
  rw [trace_proj_mul_eq_sandwich hPP, proj_adFunC_proj hh μ P hdec hmul hsum, Matrix.trace_smul, smul_eq_mul,
    ← trace_proj_mul_eq_sandwich hPP]

/-- The scalar bookkeeping of the commutator term: `φ'⁴ (1/(12x) − 𝒩/x + x𝒩²) = φ'³ (1/12 − 𝒩 + x²𝒩²)/δ` for
`x = φ' δ`, `δ ≠ 0`. -/
theorem comm_term_algebra (a δ N t : ℝ) (hδ : δ ≠ 0) :
    (1 / (12 * (a * δ)) - N / (a * δ) + a * δ * N ^ 2) * (a ^ 4 * t) =
      a ^ 3 * (1 / 12 - N + (a * δ) ^ 2 * N ^ 2) * t / δ := by
  by_cases ha : a = 0
  · subst ha; simp
  · field_simp

/-! ## The diagonal of `Φ₂[H_φ]` -/

section Diag

variable {H : ℝ → Matrix (Fin d) (Fin d) ℂ} {S : SimpleSpectrum H} {φ χ : ℝ → ℝ} {w : ℝ}

theorem Hphi_decomp (h : DriftHyp H S φ χ w) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Hphi H φ s = ∑ p, ((deriv φ s * S.lam p (φ s) : ℝ) : ℂ) • S.P p (φ s) :=
  (S.res_scale_H (h.flat.mapsTo hs)).symm

theorem contDiff_Hphi (h : DriftHyp H S φ χ w) : ContDiff ℝ ∞ (Hphi H φ) := by
  have hd1 := contDiff_infty_iff_deriv.mp h.flat.smooth
  have : Hphi H φ = fun s ↦ ((deriv φ s : ℝ) : ℂ) • H (φ s) := rfl
  rw [this]; exact (Complex.ofRealCLM.contDiff.comp hd1.2).smul (h.smooth.comp h.flat.smooth)

theorem derivWithin_Hphi (h : DriftHyp H S φ χ w) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    derivWithin (Hphi H φ) (Icc 0 1) s = deriv (Hphi H φ) s :=
  ((contDiff_Hphi h).differentiable (by simp) s).derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)

/-- Blocks of `u₁`: `P_a u₁(τ) P_b = F_{x_{ab}}(τ) P_a H_φ' P_b`, `x_{ab} = φ'λ_a − φ'λ_b` (the frame gives
`Φ₁ = i[A, H_φ]`, and `P_a A P_b = 𝒩(x_{ab}) P_a H_φ' P_b`). -/
theorem proj_uCoeffOn_one_proj (h : DriftHyp H S φ χ w) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (a b : Fin d) (τ : ℝ) :
    S.P a (φ s) * uCoeffOn (Icc 0 1) (Hphi H φ) (truncPhiOn (Icc 0 1) (Hphi H φ) 2) 1 s τ * S.P b (φ s) =
      cellF (deriv φ s * S.lam a (φ s) - deriv φ s * S.lam b (φ s)) τ •
        (S.P a (φ s) * deriv (Hphi H φ) s * S.P b (φ s)) := by
  have hφs := h.flat.mapsTo hs
  have hcomm : S.P a (φ s) * (frameA H φ s * Hphi H φ s - Hphi H φ s * frameA H φ s) * S.P b (φ s) =
      -(((deriv φ s * S.lam a (φ s) - deriv φ s * S.lam b (φ s) : ℝ) : ℂ) •
        (S.P a (φ s) * frameA H φ s * S.P b (φ s))) := by
    rw [← neg_sub, Matrix.mul_neg, Matrix.neg_mul, ← S.res_scale_H hφs]
    exact congrArg Neg.neg (((S.res hφs).scale (deriv φ s)).block_ad _ a b)
  rw [uCoeffOn, vCoeffOn_one_trunc2, derivWithin_Hphi h hs, PhiOn_one_eq_frame h s hs,
    proj_conjH_proj (isHermitian_Hphi h.herm φ s) _ _ (Hphi_decomp h hs) (S.mul_proj _ hφs) (S.sum_proj _ hφs),
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hcomm,
    proj_frameA_proj h hs, cellF, mul_sub]
  have he : Complex.exp (I * τ * ((deriv φ s * S.lam a (φ s) - deriv φ s * S.lam b (φ s) : ℝ) : ℂ)) =
      Complex.exp (((τ * (deriv φ s * S.lam a (φ s) - deriv φ s * S.lam b (φ s)) : ℝ) : ℂ) * I) := by
    congr 1; push_cast; ring
  rw [he]
  push_cast
  module

/-- **The diagonal of `Φ₂[H_φ]`** (`lem:diag`, first and commutator terms before integration):
`Re tr (P_p Φ₂) = −(1/24) Re tr (P_p H_φ'') − Σ_{q ≠ p} φ'³ (1/12 − 𝒩(x) + x²𝒩(x)²) |H'_{pq}|²/(λ_p − λ_q)`, all at
`φ(s)`, `x = φ'(λ_p − λ_q)`. -/
theorem trace_proj_PhiOn_two (h : DriftHyp H S φ χ w) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (p : Fin d) :
    (S.P p (φ s) * PhiOn (Icc 0 1) (Hphi H φ) 2 s).trace.re =
      -(1 / 24) * (S.P p (φ s) * deriv (deriv (Hphi H φ)) s).trace.re -
        ∑ q ∈ Finset.univ.erase p, deriv φ s ^ 3 *
          (1 / 12 - frameMult (deriv φ s * (S.lam p (φ s) - S.lam q (φ s))) +
            (deriv φ s * (S.lam p (φ s) - S.lam q (φ s))) ^ 2 *
              frameMult (deriv φ s * (S.lam p (φ s) - S.lam q (φ s))) ^ 2) *
          (S.P p (φ s) * deriv H (φ s) * S.P q (φ s) * deriv H (φ s)).trace.re /
            (S.lam p (φ s) - S.lam q (φ s)) := by
  have hφs := h.flat.mapsTo hs
  have hd1 := contDiff_infty_iff_deriv.mp h.flat.smooth
  have hd2 := contDiff_infty_iff_deriv.mp hd1.2
  have hH1 : Differentiable ℝ H := (contDiff_infty_iff_deriv.mp h.smooth).1
  have hh := isHermitian_Hphi h.herm φ s
  set μ : Fin d → ℝ := fun c ↦ deriv φ s * S.lam c (φ s)
  set P : Fin d → Matrix (Fin d) (Fin d) ℂ := fun c ↦ S.P c (φ s)
  have hPc : ∀ c, S.P c (φ s) = P c := fun c ↦ rfl
  have hμc : ∀ c, deriv φ s * S.lam c (φ s) = μ c := fun c ↦ rfl
  have hdec : Hphi H φ s = ∑ c, ((μ c : ℝ) : ℂ) • P c := Hphi_decomp h hs
  have hmul : ∀ a b, P a * P b = if a = b then P a else 0 := S.mul_proj _ hφs
  have hsum : ∑ c, P c = 1 := S.sum_proj _ hφs
  have hw : ∀ a b, |μ a - μ b| < 2 * π := fun a b ↦ by
    rw [← hμc, ← hμc, ← mul_sub]; exact abs_deriv_mul_gap_lt h hs a b
  have hwe := eigenvalues_window_of_decomp hh μ P hdec hmul hsum hw
  have hPP : P p * P p = P p := by rw [hmul, if_pos rfl]
  have hblk : ∀ a b τ, P a * uCoeffOn (Icc 0 1) (Hphi H φ) (truncPhiOn (Icc 0 1) (Hphi H φ) 2) 1 s τ * P b =
      cellF (μ a - μ b) τ • (P a * deriv (Hphi H φ) s * P b) := fun a b τ ↦ proj_uCoeffOn_one_proj h hs a b τ
  have hS2 : cellSinc'' 0 = -(1 / 12) := by show -cellTau2 0 = _; rw [cellTau2_zero]
  have hS1 : cellSinc' 0 = 0 := by show I * cellTau 0 = 0; rw [cellTau_zero, mul_zero]
  have hK2 : iteratedDerivWithin 2 (Hphi H φ) (Icc 0 1) s = deriv (deriv (Hphi H φ)) s := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (contDiff_infty.mp (contDiff_Hphi h) 2).contDiffAt hs, iteratedDeriv_succ, iteratedDeriv_one]
  -- the blocks of `H_φ'` against `H'`
  have hc : ∀ q, q ≠ p → (P p * deriv (Hphi H φ) s * P q * (P q * deriv (Hphi H φ) s * P p)).trace =
      ((deriv φ s ^ 4 : ℝ) : ℂ) * (P p * deriv H (φ s) * P q * deriv H (φ s)).trace := by
    intro q hqp
    have hZpq := S.proj_derivHphi_proj hH1 hd1.1 hd2.1 hφs (Ne.symm hqp)
    have hZqp := S.proj_derivHphi_proj hH1 hd1.1 hd2.1 hφs hqp
    simp only [hPc] at hZpq hZqp
    rw [hZpq, hZqp, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      trace_sandwich_mul_sandwich hPP (by rw [hmul, if_pos rfl] : P q * P q = P q)]
    push_cast; ring
  simp only [hPc]
  rw [PhiOn_two_eq_ordered (Icc 0 1) (Hphi H φ) s (Unitary.coe_star_mul_self hh.eigenvectorUnitary)
    (Unitary.coe_mul_star_self hh.eigenvectorUnitary) (eigen_decomp_of_isHermitian hh) hwe,
    trace_proj_mul_eq_sandwich hPP, proj_cellAvgInv_proj hh μ P hdec hmul hsum hw, ← trace_proj_mul_eq_sandwich hPP,
    Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    trace_proj_adFunC hh μ P hdec hmul hsum, trace_proj_adFunC hh μ P hdec hmul hsum, hS2, hS1, hK2,
    trace_proj_ordered_integral P hmul hsum (continuous_uCoeffOn _ _ _ 1 s) (fun a b ↦ cellF (μ a - μ b))
      (fun a b ↦ continuous_cellF _) (fun a b ↦ P a * deriv (Hphi H φ) s * P b) hblk p]
  have hint : ∀ q, (∫ τ in (-1 / 2 : ℝ)..(1 / 2), cellF (μ p - μ q) τ * ∫ σ in (-1 / 2 : ℝ)..τ, cellF (μ q - μ p) σ) =
      I * (((1 / (12 * (μ p - μ q)) - frameMult (μ p - μ q) / (μ p - μ q) +
        (μ p - μ q) * frameMult (μ p - μ q) ^ 2 : ℝ)) : ℂ) := by
    intro q
    rw [show μ q - μ p = -(μ p - μ q) by ring]
    simp only [integral_cellF_neg]
    exact cellF_double_integral' _ (hw p q)
  simp only [hint]
  have hII : ∀ r z : ℂ, I * (I * r * z) = -(r * z) := fun r z ↦ by
    ring_nf; rw [Complex.I_sq]; ring
  simp only [smul_eq_mul, zero_mul, mul_zero, add_zero]
  rw [Finset.mul_sum]
  simp only [hII, Finset.sum_neg_distrib]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  simp only [sub_self, mul_zero, div_zero, zero_mul, add_zero, Complex.ofReal_zero, zero_add,
    Complex.add_re, Complex.neg_re, Complex.re_sum]
  have hsum2 : ∑ q ∈ Finset.univ.erase p,
      ((((1 / (12 * (μ p - μ q)) - frameMult (μ p - μ q) / (μ p - μ q) +
        (μ p - μ q) * frameMult (μ p - μ q) ^ 2 : ℝ)) : ℂ) *
        (P p * deriv (Hphi H φ) s * P q * (P q * deriv (Hphi H φ) s * P p)).trace).re =
      ∑ q ∈ Finset.univ.erase p, deriv φ s ^ 3 *
          (1 / 12 - frameMult (deriv φ s * (S.lam p (φ s) - S.lam q (φ s))) +
            (deriv φ s * (S.lam p (φ s) - S.lam q (φ s))) ^ 2 *
              frameMult (deriv φ s * (S.lam p (φ s) - S.lam q (φ s))) ^ 2) *
          (P p * deriv H (φ s) * P q * deriv H (φ s)).trace.re / (S.lam p (φ s) - S.lam q (φ s)) := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqp : q ≠ p := Finset.ne_of_mem_erase hq
    have hgap : S.lam p (φ s) - S.lam q (φ s) ≠ 0 :=
      sub_ne_zero.mpr fun he ↦ hqp ((S.lam_strictMono (φ s) hφs).injective he).symm
    have hx : μ p - μ q = deriv φ s * (S.lam p (φ s) - S.lam q (φ s)) := by rw [← hμc, ← hμc]; ring
    rw [hc q hqp, hx, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    exact comm_term_algebra _ _ _ _ hgap
  rw [hsum2]
  simp only [Complex.mul_re]
  norm_num
  ring

end Diag

/-- The order-`T⁻²` generator `Y = Φ₂[H_φ] + ½[A,[A,H_φ]] + A' + χ H_φ` of the proof of Theorem `thm:drift` (the draft
`secondGen`, verbatim). -/
def secondGen (H : ℝ → Matrix (Fin d) (Fin d) ℂ) (φ χ : ℝ → ℝ) (s : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  let A := frameA H φ s
  let Hs := Hphi H φ s
  PhiOn (Icc 0 1) (Hphi H φ) 2 s + (1 / 2 : ℂ) • (A * (A * Hs - Hs * A) - (A * Hs - Hs * A) * A) +
    deriv (frameA H φ) s + ((χ s : ℝ) : ℂ) • Hs

section Assembly

variable {H : ℝ → Matrix (Fin d) (Fin d) ℂ} {S : SimpleSpectrum H} {φ χ : ℝ → ℝ} {w : ℝ}

/-- `lem:diag` pointwise inside `(0, 1)`: `Re tr (P_p Y) = −(1/24) Re tr (P_p H_φ'') − (1/12) C + 𝒩-sum + Re tr (P_p A')
+ χ φ' λ_p`, where `C = φ'³ Σ_{q≠p} |H'_{pq}|²/(λ_p − λ_q)` and the `𝒩`-sum carries the extra factor `𝒩(x_{pq})`. -/
theorem trace_proj_secondGen (h : DriftHyp H S φ χ w) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (p : Fin d) :
    (S.P p (φ s) * secondGen H φ χ s).trace.re =
      -(1 / 24) * (S.P p (φ s) * deriv (deriv (Hphi H φ)) s).trace.re -
        1 / 12 * (deriv φ s ^ 3 * ∑ q ∈ Finset.univ.erase p,
          (S.P p (φ s) * deriv H (φ s) * S.P q (φ s) * deriv H (φ s)).trace.re / (S.lam p (φ s) - S.lam q (φ s))) +
        deriv φ s ^ 3 * ∑ q ∈ Finset.univ.erase p,
          frameMult (deriv φ s * (S.lam p (φ s) - S.lam q (φ s))) *
            (S.P p (φ s) * deriv H (φ s) * S.P q (φ s) * deriv H (φ s)).trace.re / (S.lam p (φ s) - S.lam q (φ s)) +
        (S.P p (φ s) * derivWithin (frameA H φ) (Icc 0 1) s).trace.re +
        χ s * (deriv φ s * S.lam p (φ s)) := by
  have hs' : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
  have hφs := h.flat.mapsTo hs'
  have hdA : deriv (frameA H φ) s = derivWithin (frameA H φ) (Icc 0 1) s :=
    (derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)).symm
  have hχ : (S.P p (φ s) * Hphi H φ s).trace = ((deriv φ s * S.lam p (φ s) : ℝ) : ℂ) := by
    rw [proj_mul_of_decomp (fun c ↦ deriv φ s * S.lam c (φ s)) (fun c ↦ S.P c (φ s)) (Hphi_decomp h hs')
      (S.mul_proj _ hφs) p, Matrix.trace_smul, S.trace_proj _ hφs, smul_eq_mul, mul_one]
  have hDC := frameA_double_comm_H h hs' p
  have hΦ := trace_proj_PhiOn_two h hs' p
  unfold secondGen
  simp only
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, hDC, hχ, hdA,
    Complex.add_re, Complex.add_re, Complex.add_re, hΦ, Complex.re_sum, Complex.re_ofReal_mul]
  simp only [Complex.re_ofReal_mul, Complex.ofReal_re]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  simp only [sub_self, mul_zero, zero_mul, zero_add]
  have hterm : ∀ q ∈ Finset.univ.erase p,
      -(deriv φ s ^ 3 * (1 / 12 - frameMult (deriv φ s * (S.lam p (φ s) - S.lam q (φ s))) +
            (deriv φ s * (S.lam p (φ s) - S.lam q (φ s))) ^ 2 *
              frameMult (deriv φ s * (S.lam p (φ s) - S.lam q (φ s))) ^ 2) *
          (S.P p (φ s) * deriv H (φ s) * S.P q (φ s) * deriv H (φ s)).trace.re / (S.lam p (φ s) - S.lam q (φ s))) +
        deriv φ s ^ 5 * (S.lam p (φ s) - S.lam q (φ s)) *
          frameMult (deriv φ s * (S.lam p (φ s) - S.lam q (φ s))) ^ 2 *
          (S.P p (φ s) * deriv H (φ s) * S.P q (φ s) * deriv H (φ s)).trace.re =
      -(1 / 12) * (deriv φ s ^ 3 *
          ((S.P p (φ s) * deriv H (φ s) * S.P q (φ s) * deriv H (φ s)).trace.re / (S.lam p (φ s) - S.lam q (φ s)))) +
        deriv φ s ^ 3 * (frameMult (deriv φ s * (S.lam p (φ s) - S.lam q (φ s))) *
          (S.P p (φ s) * deriv H (φ s) * S.P q (φ s) * deriv H (φ s)).trace.re / (S.lam p (φ s) - S.lam q (φ s))) := by
    intro q hq
    have hqp : q ≠ p := Finset.ne_of_mem_erase hq
    have hgap : S.lam p (φ s) - S.lam q (φ s) ≠ 0 :=
      sub_ne_zero.mpr fun he ↦ hqp ((S.lam_strictMono (φ s) hφs).injective he).symm
    field_simp
    ring
  have hsum := Finset.sum_congr rfl hterm
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsum
  linear_combination hsum

theorem continuousOn_comm_sum (h : DriftHyp H S φ χ w) (p : Fin d) :
    ContinuousOn (fun s ↦ deriv φ s ^ 3 * ∑ q ∈ Finset.univ.erase p,
      (S.P p (φ s) * deriv H (φ s) * S.P q (φ s) * deriv H (φ s)).trace.re / (S.lam p (φ s) - S.lam q (φ s)))
      (Icc 0 1) := by
  have hφ' := h.flat.continuous_deriv.continuousOn (s := Icc (0 : ℝ) 1)
  have hH' : Continuous (deriv H) := h.smooth.continuous_deriv (by simp)
  have hH'φ : ContinuousOn (fun s ↦ deriv H (φ s)) (Icc 0 1) :=
    (hH'.comp h.flat.smooth.continuous).continuousOn
  have hl := S.continuousOn_lam_comp h.flat
  have hP := S.continuousOn_P_comp h.flat
  refine (hφ'.pow 3).mul (continuousOn_finset_sum _ fun q hq ↦ ?_)
  have hpq : p ≠ q := (Finset.ne_of_mem_erase hq).symm
  refine ContinuousOn.div ?_ ((hl p).sub (hl q)) fun s hs ↦ ?_
  · exact Complex.continuous_re.comp_continuousOn
      (continuous_id.matrix_trace.comp_continuousOn ((((hP p).mul hH'φ).mul (hP q)).mul hH'φ))
  · rcases lt_or_gt_of_ne hpq with hlt | hlt
    · exact (sub_neg.mpr (S.lam_strictMono (φ s) (h.flat.mapsTo hs) hlt)).ne
    · exact (sub_pos.mpr (S.lam_strictMono (φ s) (h.flat.mapsTo hs) hlt)).ne'

/-- **Lemma `lem:diag`** (the draft statement). The diagonal entries of `Y` integrate to the drift numbers:
`∫₀¹ Re tr (P_p(φ) Y) = ω_p`. The four terms of `Y` contribute the functions `1/12` (`H_φ''`, via
`SimpleSpectrum.diag_first_term`), `−(1/12 − 𝒩 + x²𝒩²)` (the commutator of `u₁`, via `trace_proj_PhiOn_two`), `x²𝒩²`
(`frameA_double_comm_H`) and `−2𝒩` (`diag_frame_derivative_term`), summing to `−𝒩`. -/
theorem diag_integral_eq_drift (h : DriftHyp H S φ χ w) (p : Fin d) :
    ∫ s in (0 : ℝ)..1, (S.P p (φ s) * secondGen H φ χ s).trace.re = drift H S φ χ p := by
  haveI : NeZero d := ⟨fun hd ↦ by subst hd; exact p.elim0⟩
  set I01 := Icc (0 : ℝ) 1 with hI01
  have hui : Set.uIcc (0 : ℝ) 1 = I01 := Set.uIcc_of_le zero_le_one
  have hmap := h.flat.mapsTo
  have hφc : ContinuousOn φ I01 := h.flat.smooth.continuous.continuousOn
  set T1 : ℝ → ℝ := fun s ↦ (S.P p (φ s) * deriv (deriv (Hphi H φ)) s).trace.re with hT1
  set C : ℝ → ℝ := fun s ↦ deriv φ s ^ 3 * ∑ q ∈ Finset.univ.erase p,
    (S.P p (φ s) * deriv H (φ s) * S.P q (φ s) * deriv H (φ s)).trace.re / (S.lam p (φ s) - S.lam q (φ s)) with hC
  set N : ℝ → ℝ := fun s ↦ deriv φ s ^ 3 * ∑ q ∈ Finset.univ.erase p,
    frameMult (deriv φ s * (S.lam p (φ s) - S.lam q (φ s))) *
      (S.P p (φ s) * deriv H (φ s) * S.P q (φ s) * deriv H (φ s)).trace.re / (S.lam p (φ s) - S.lam q (φ s)) with hN
  set Ad : ℝ → ℝ := fun s ↦ (S.P p (φ s) * derivWithin (frameA H φ) I01 s).trace.re with hAd
  set X : ℝ → ℝ := fun s ↦ χ s * (deriv φ s * S.lam p (φ s)) with hX
  have hNX : ∀ s, N s = X s - driftIntegrand H S φ χ p s := fun s ↦ by
    simp only [hN, hX, driftIntegrand]; ring
  -- integrability
  have hHφ2 : Continuous (deriv (deriv (Hphi H φ))) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp (contDiff_Hphi h)).2).2.continuous
  have iT1 : IntervalIntegrable T1 volume 0 1 := ContinuousOn.intervalIntegrable (by
    rw [hui]; exact (trRe d).continuous.comp_continuousOn
      (((S.P_contDiff p).continuousOn.comp hφc hmap).mul hHφ2.continuousOn))
  have iC : IntervalIntegrable C volume 0 1 :=
    ContinuousOn.intervalIntegrable (by rw [hui]; exact continuousOn_comm_sum h p)
  have hXc : ContinuousOn X I01 :=
    h.chi_smooth.continuous.continuousOn.mul (h.flat.continuous_deriv.continuousOn.mul
      (S.continuousOn_lam_comp h.flat p))
  have iX : IntervalIntegrable X volume 0 1 := ContinuousOn.intervalIntegrable (by rw [hui]; exact hXc)
  have iN : IntervalIntegrable N volume 0 1 := by
    have : N = fun s ↦ X s - driftIntegrand H S φ χ p s := funext hNX
    rw [this]; exact iX.sub (drift_integrand_intervalIntegrable h p)
  have hA := frameA_contDiffOn h
  have iAd : IntervalIntegrable Ad volume 0 1 := ContinuousOn.intervalIntegrable (by
    rw [hui]; exact (trRe d).continuous.comp_continuousOn (((S.P_contDiff p).continuousOn.comp hφc hmap).mul
      (hA.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)))
  -- pointwise, off `{0, 1}`
  have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc (0 : ℝ) 1 →
      (S.P p (φ s) * secondGen H φ χ s).trace.re = -(1 / 24) * T1 s - 1 / 12 * C s + N s + Ad s + X s := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_singleton (1 : ℝ))] with s hs1 hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, lt_of_le_of_ne hs.2 (fun he ↦ hs1 (by simp [he]))⟩
    exact trace_proj_secondGen h hs' p
  rw [intervalIntegral.integral_congr_ae hae]
  have h1 := S.diag_first_term h.smooth h.flat p
  have h2 := diag_frame_derivative_term h p
  have h3 : drift H S φ χ p = (∫ s in (0 : ℝ)..1, X s) - ∫ s in (0 : ℝ)..1, N s := by
    rw [← intervalIntegral.integral_sub iX iN, drift]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [hNX]; ring
  change -(1 / 24) * (∫ s in (0 : ℝ)..1, T1 s) = 1 / 12 * ∫ s in (0 : ℝ)..1, C s at h1
  change (∫ s in (0 : ℝ)..1, Ad s) = -2 * ∫ s in (0 : ℝ)..1, N s at h2
  rw [intervalIntegral.integral_add ((((iT1.const_mul _).sub (iC.const_mul _)).add iN).add iAd) iX,
    intervalIntegral.integral_add (((iT1.const_mul _).sub (iC.const_mul _)).add iN) iAd,
    intervalIntegral.integral_add ((iT1.const_mul _).sub (iC.const_mul _)) iN,
    intervalIntegral.integral_sub (iT1.const_mul _) (iC.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h3]
  linarith

end Assembly

end RoundedClocksExt
