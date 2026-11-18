/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDiagComm
public import RoundedClocksExt.AllOrdersRegularity
public import RoundedClocksExt.AllOrdersLinearAll
public import Mathlib.Analysis.Analytic.OfScalars

/-!
# `lem:offdiag` of samples.tex (item (11))

Every off-diagonal block of the order-`T⁻²` generator `Y` of the proof of Theorem `thm:drift` is `φ'` times a smooth
function on `[0, 1]`, so `X = Σ_{p ≠ q} P_p Y P_q / x_{pq}` extends to a `C¹` function with `[H_φ, X] = Y − Σ_p P_p Y P_p`.
The proof follows samples.tex: `A = (1/12) φ'' H + φ'² M` with `M = 𝒩(ad_{H_φ}) H'` (eq:A), `Φ₁ = φ'³ C` with
`C = i[M, H]`, and `u₁(τ) = τ φ'' H + φ'² v(τ)`. Smoothness of `M` needs the multiplier `𝒩` to be `C^∞` on `(−2π, 2π)`,
which holds because it is the sum of the library's power series `frameCoeff` there (`contDiffAt_frameMult`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff NNReal
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}

/-! ## The multiplier `𝒩` is smooth on `(−2π, 2π)` -/

theorem frameMult_eq_ofScalarsSum {x : ℝ} (hx : |x| < 2 * π) :
    frameMult x = (FormalMultilinearSeries.ofScalars ℝ frameCoeff).sum x := by
  rw [← frameBound_abs_eq_frameMult hx, frameBound]
  show _ = FormalMultilinearSeries.ofScalarsSum frameCoeff x
  rw [FormalMultilinearSeries.ofScalars_sum_eq]
  refine tsum_congr fun n ↦ ?_
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [(even_two_mul k).pow_abs, smul_eq_mul]
  · simp [frameCoeff_odd]

theorem le_radius_frameSeries {r : ℝ≥0} (hr : (r : ℝ) < 2 * π) :
    (r : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℝ frameCoeff).radius := by
  refine FormalMultilinearSeries.le_radius_of_summable _ ?_
  refine (frame_nonnegativeSeries.converges r r.2 hr).congr fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_of_nonneg (frameCoeff_nonneg n)]

/-- `𝒩` is `C^∞` (indeed analytic) on `(−2π, 2π)`: it is the sum of the even power series `Σ frameCoeff n xⁿ`. -/
theorem contDiffAt_frameMult {x : ℝ} (hx : |x| < 2 * π) {n : WithTop ℕ∞} : ContDiffAt ℝ n frameMult x := by
  set p := FormalMultilinearSeries.ofScalars ℝ frameCoeff with hp
  set r : ℝ≥0 := ⟨(|x| + 2 * π) / 2, by positivity⟩ with hrdef
  have hr : (r : ℝ) < 2 * π := by show (|x| + 2 * π) / 2 < 2 * π; linarith
  have hxr : |x| < r := by show |x| < (|x| + 2 * π) / 2; linarith
  have hrad := le_radius_frameSeries hr
  have hlt : ∀ y : ℝ, |y| < r → (‖y‖₊ : ENNReal) < p.radius := fun y hy ↦
    lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr (by rw [← NNReal.coe_lt_coe, coe_nnnorm, Real.norm_eq_abs]; exact hy))
      hrad
  have hpos : 0 < p.radius := lt_of_le_of_lt (zero_le _) (hlt x hxr)
  have hmem : x ∈ Metric.eball (0 : ℝ) p.radius := by
    rw [Metric.mem_eball, edist_zero_right]; exact hlt x hxr
  have hev : frameMult =ᶠ[𝓝 x] p.sum := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hxr] with y hy
    exact frameMult_eq_ofScalarsSum (hy.trans hr)
  exact ((p.hasFPowerSeriesOnBall hpos).analyticAt_of_mem hmem).contDiffAt.congr_of_eventuallyEq hev

theorem contDiffOn_frameMult {n : WithTop ℕ∞} : ContDiffOn ℝ n frameMult (Ioo (-(2 * π)) (2 * π)) :=
  fun _ hx ↦ (contDiffAt_frameMult (abs_lt.mpr hx)).contDiffWithinAt

/-! ## The cell multipliers are smooth -/

theorem contDiff_cellTau : ContDiff ℝ ∞ cellTau := by
  have hE : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Complex.exp (I * p.2 * p.1)) :=
    (Complex.contDiff_exp (𝕜 := ℝ)).comp
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).mul
        (Complex.ofRealCLM.contDiff.comp contDiff_fst))
  exact contDiff_parametric_integral ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul hE) (-1 / 2) (1 / 2)

theorem contDiff_cellTau2 : ContDiff ℝ ∞ cellTau2 := by
  have hE : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Complex.exp (I * p.2 * p.1)) :=
    (Complex.contDiff_exp (𝕜 := ℝ)).comp
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).mul
        (Complex.ofRealCLM.contDiff.comp contDiff_fst))
  exact contDiff_parametric_integral (((Complex.ofRealCLM.contDiff.comp contDiff_snd).pow 2).mul hE)
    (-1 / 2) (1 / 2)

/-! ## eq:A: `A = (φ''/12) H + φ'² M` and `Φ₁ = φ'³ C` -/

/-- `M = 𝒩(ad_{H_φ}) H'` in blocks (all at `φ(s)`). -/
def frameM (H : ℝ → Matrix (Fin d) (Fin d) ℂ) (S : SimpleSpectrum H) (φ : ℝ → ℝ) (s : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ a, ∑ b, ((frameMult (deriv φ s * (S.lam a (φ s) - S.lam b (φ s))) : ℝ) : ℂ) •
    (S.P a (φ s) * deriv H (φ s) * S.P b (φ s))

/-- `C = i[M, H]` (at `φ(s)`), so that `Φ₁ = φ'³ C`. -/
def frameC (H : ℝ → Matrix (Fin d) (Fin d) ℂ) (S : SimpleSpectrum H) (φ : ℝ → ℝ) (s : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  I • (frameM H S φ s * H (φ s) - H (φ s) * frameM H S φ s)

section EqA

variable {H : ℝ → Matrix (Fin d) (Fin d) ℂ} {S : SimpleSpectrum H} {φ χ : ℝ → ℝ} {w : ℝ}

theorem deriv_Hphi_eq (h : DriftHyp H S φ χ w) (s : ℝ) :
    deriv (Hphi H φ) s = ((deriv (deriv φ) s : ℝ) : ℂ) • H (φ s) + ((deriv φ s ^ 2 : ℝ) : ℂ) • deriv H (φ s) := by
  have hd1 := contDiff_infty_iff_deriv.mp h.flat.smooth
  have hd2 := contDiff_infty_iff_deriv.mp hd1.2
  have hH1 : Differentiable ℝ H := (contDiff_infty_iff_deriv.mp h.smooth).1
  have hHphi : Hphi H φ = fun s ↦ deriv φ s • H (φ s) :=
    funext fun s ↦ (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm
  have hX : HasDerivAt (fun s ↦ deriv φ s • H (φ s))
      (deriv φ s • (deriv φ s • deriv H (φ s)) + deriv (deriv φ) s • H (φ s)) s :=
    (hd2.1 s).hasDerivAt.smul ((hH1 (φ s)).hasDerivAt.scomp s (hd1.1 s).hasDerivAt)
  rw [hHphi, hX.deriv]
  simp only [Complex.coe_smul]
  module

theorem deriv2_Hphi_eq (h : DriftHyp H S φ χ w) (s : ℝ) :
    deriv (deriv (Hphi H φ)) s = ((deriv (deriv (deriv φ)) s : ℝ) : ℂ) • H (φ s) +
      ((3 * deriv φ s * deriv (deriv φ) s : ℝ) : ℂ) • deriv H (φ s) +
      ((deriv φ s ^ 3 : ℝ) : ℂ) • deriv (deriv H) (φ s) := by
  have hd1 := contDiff_infty_iff_deriv.mp h.flat.smooth
  have hd2 := contDiff_infty_iff_deriv.mp hd1.2
  have hd3 := contDiff_infty_iff_deriv.mp hd2.2
  have hHd := contDiff_infty_iff_deriv.mp h.smooth
  have hHd2 := contDiff_infty_iff_deriv.mp hHd.2
  have hD : deriv (Hphi H φ) = fun s ↦ deriv (deriv φ) s • H (φ s) + (deriv φ s ^ 2) • deriv H (φ s) := by
    funext s
    rw [deriv_Hphi_eq h s]
    simp only [Complex.coe_smul]
  have hK0 : HasDerivAt (fun u ↦ H (φ u)) (deriv φ s • deriv H (φ s)) s :=
    (hHd.1 (φ s)).hasDerivAt.scomp s (hd1.1 s).hasDerivAt
  have hK1 : HasDerivAt (fun u ↦ deriv H (φ u)) (deriv φ s • deriv (deriv H) (φ s)) s :=
    (hHd2.1 (φ s)).hasDerivAt.scomp s (hd1.1 s).hasDerivAt
  have hsq : HasDerivAt (fun u ↦ deriv φ u ^ 2) (2 * deriv φ s * deriv (deriv φ) s) s := by
    have := ((hd2.1 s).hasDerivAt).pow 2
    convert this using 1; push_cast; ring
  have hX : HasDerivAt (fun s ↦ deriv (deriv φ) s • H (φ s) + (deriv φ s ^ 2) • deriv H (φ s))
      (deriv (deriv φ) s • (deriv φ s • deriv H (φ s)) + deriv (deriv (deriv φ)) s • H (φ s) +
        ((deriv φ s ^ 2) • (deriv φ s • deriv (deriv H) (φ s)) +
          (2 * deriv φ s * deriv (deriv φ) s) • deriv H (φ s))) s :=
    ((hd3.1 s).hasDerivAt.smul hK0).add (hsq.smul hK1)
  rw [hD, hX.deriv]
  simp only [Complex.coe_smul]
  module

/-- **eq:A.** `A = (φ''/12) H + φ'² M` on `[0, 1]` (all at `φ(s)`). -/
theorem frameA_eq (h : DriftHyp H S φ χ w) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    frameA H φ s = ((deriv (deriv φ) s / 12 : ℝ) : ℂ) • H (φ s) + ((deriv φ s ^ 2 : ℝ) : ℂ) • frameM H S φ s := by
  have hφs := h.flat.mapsTo hs
  have hc : ((S.res hφs).scale (deriv φ s)).H * H (φ s) = H (φ s) * ((S.res hφs).scale (deriv φ s)).H := by
    rw [S.res_scale_H, Hphi, Matrix.smul_mul, Matrix.mul_smul]
  have hN : frameMult 0 = 1 / 12 := by simp [frameMult]
  rw [frameA_eq_fAd h hs, deriv_Hphi_eq h s, Killing.Resolution.fAd_add, Killing.Resolution.fAd_smul,
    Killing.Resolution.fAd_smul, Killing.Resolution.fAd_of_commute _ _ hc, hN, smul_smul]
  congr 1
  · push_cast; ring_nf
  · simp [frameM, Killing.Resolution.fAd, Killing.Resolution.scale, mul_sub]

/-- `Φ₁ = φ'³ C` on `[0, 1]` (`Φ₁ = i[A, H_φ]` and eq:A). -/
theorem PhiOn_one_eq_frameC (h : DriftHyp H S φ χ w) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    PhiOn (Icc 0 1) (Hphi H φ) 1 s = ((deriv φ s ^ 3 : ℝ) : ℂ) • frameC H S φ s := by
  rw [PhiOn_one_eq_frame h s hs, frameA_eq h hs, frameC, Hphi]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul]
  push_cast
  module

end EqA

/-! ## Smoothness of `M`, `C` and of the double-integral piece -/

section Smooth

variable {H : ℝ → Matrix (Fin d) (Fin d) ℂ} {S : SimpleSpectrum H} {φ χ : ℝ → ℝ} {w : ℝ}

theorem contDiffOn_P_comp (h : DriftHyp H S φ χ w) (a : Fin d) :
    ContDiffOn ℝ ∞ (fun s ↦ S.P a (φ s)) (Icc 0 1) :=
  (S.P_contDiff a).comp h.flat.smooth.contDiffOn h.flat.mapsTo

theorem contDiffOn_lam_comp (h : DriftHyp H S φ χ w) (a : Fin d) :
    ContDiffOn ℝ ∞ (fun s ↦ S.lam a (φ s)) (Icc 0 1) :=
  (S.lam_contDiff a).comp h.flat.smooth.contDiffOn h.flat.mapsTo

theorem contDiff_derivH_comp (h : DriftHyp H S φ χ w) : ContDiff ℝ ∞ (fun s ↦ deriv H (φ s)) :=
  (contDiff_infty_iff_deriv.mp h.smooth).2.comp h.flat.smooth

theorem contDiff_deriv2H_comp (h : DriftHyp H S φ χ w) : ContDiff ℝ ∞ (fun s ↦ deriv (deriv H) (φ s)) :=
  (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp h.smooth).2).2.comp h.flat.smooth

theorem contDiff_H_comp (h : DriftHyp H S φ χ w) : ContDiff ℝ ∞ (fun s ↦ H (φ s)) :=
  h.smooth.comp h.flat.smooth

theorem contDiffOn_frameM (h : DriftHyp H S φ χ w) : ContDiffOn ℝ ∞ (frameM H S φ) (Icc 0 1) := by
  have hd1 : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp h.flat.smooth).2
  show ContDiffOn ℝ ∞ (fun s ↦ ∑ a, ∑ b, ((frameMult (deriv φ s * (S.lam a (φ s) - S.lam b (φ s))) : ℝ) : ℂ) •
    (S.P a (φ s) * deriv H (φ s) * S.P b (φ s))) (Icc 0 1)
  refine ContDiffOn.sum fun a _ ↦ ContDiffOn.sum fun b _ ↦ ?_
  have hf : ContDiffOn ℝ ∞ (fun s ↦ ((frameMult (deriv φ s * (S.lam a (φ s) - S.lam b (φ s))) : ℝ) : ℂ))
      (Icc 0 1) := by
    refine Complex.ofRealCLM.contDiff.comp_contDiffOn ?_
    refine contDiffOn_frameMult.comp (hd1.contDiffOn.mul ((contDiffOn_lam_comp h a).sub
      (contDiffOn_lam_comp h b))) fun s hs ↦ ?_
    exact abs_lt.mp (abs_deriv_mul_gap_lt h hs a b)
  exact hf.smul (((contDiffOn_P_comp h a).mul (contDiff_derivH_comp h).contDiffOn).mul (contDiffOn_P_comp h b))

theorem contDiffOn_frameC (h : DriftHyp H S φ χ w) : ContDiffOn ℝ ∞ (frameC H S φ) (Icc 0 1) := by
  show ContDiffOn ℝ ∞ (fun s ↦ I • (frameM H S φ s * H (φ s) - H (φ s) * frameM H S φ s)) (Icc 0 1)
  exact (((contDiffOn_frameM h).mul (contDiff_H_comp h).contDiffOn).sub
    ((contDiff_H_comp h).contDiffOn.mul (contDiffOn_frameM h))).const_smul I

end Smooth

/-- Parameters `(K, H', C, a)` of `v`. -/
abbrev VPar (d : ℕ) := Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ × ℝ

/-- Parameters `((K, H', C, φ'), φ'', H)` of `W`. -/
abbrev WPar (d : ℕ) := VPar d × ℝ × Matrix (Fin d) (Fin d) ℂ

/-- `v(τ) = e^{iτK}(τ H' + a C)e^{−iτK}` at the parameters `c = (K, H', C, a)`. -/
def vHat (c : VPar d) (τ : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  conjH c.1 ((τ : ℂ) • c.2.1 + ((c.2.2.2 : ℝ) : ℂ) • c.2.2.1) τ

/-- `V(τ) = ∫_{−1/2}^{τ} v`. -/
def VHat (c : VPar d) (τ : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∫ σ in (-1 / 2 : ℝ)..τ, vHat c σ

/-- The cofactor `W` of `φ'²` in the off-diagonal blocks of `∫ u₁(τ) ∫_{−1/2}^{τ} u₁`, at the parameters
`((K, H', C, φ'), φ'', H)`. -/
def WHat (c : WPar d) : Matrix (Fin d) (Fin d) ℂ :=
  ∫ τ in (-1 / 2 : ℝ)..(1 / 2), (((τ * c.2.1 : ℝ) : ℂ) • (c.2.2 * VHat c.1 τ) +
    (((τ ^ 2 - 1 / 4) / 2 * c.2.1 : ℝ) : ℂ) • (vHat c.1 τ * c.2.2) +
    ((c.1.2.2.2 ^ 2 : ℝ) : ℂ) • (vHat c.1 τ * VHat c.1 τ))

theorem contDiff_vHat : ContDiff ℝ ∞ (fun p : VPar d × ℝ ↦ vHat p.1 p.2) := by
  have he1 := contDiff_evol_param' (H := fun c : VPar d ↦ c.1) contDiff_fst (g := fun p ↦ -p.2) contDiff_snd.neg
  have he2 := contDiff_evol_param' (H := fun c : VPar d ↦ c.1) contDiff_fst (g := fun p ↦ p.2) contDiff_snd
  have hY : ContDiff ℝ ∞ (fun p : VPar d × ℝ ↦ (p.2 : ℂ) • p.1.2.1 + ((p.1.2.2.2 : ℝ) : ℂ) • p.1.2.2.1) :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).smul contDiff_fst.snd.fst).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst.snd.snd.snd).smul contDiff_fst.snd.snd.fst)
  exact (he1.mul hY).mul he2

theorem contDiff_VHat : ContDiff ℝ ∞ (fun p : VPar d × ℝ ↦ VHat p.1 p.2) :=
  contDiff_parametric_primitive contDiff_vHat (-1 / 2)

theorem contDiff_WHat : ContDiff ℝ ∞ (WHat (d := d)) := by
  have hf : ContDiff ℝ ∞ (fun p : WPar d × ℝ ↦ ((p.1.1, p.2) : VPar d × ℝ)) :=
    (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
  have hv0 := (contDiff_vHat (d := d)).comp hf
  have hv : ContDiff ℝ ∞ (fun p : WPar d × ℝ ↦ vHat p.1.1 p.2) := by convert hv0 using 1
  have hV0 := (contDiff_VHat (d := d)).comp hf
  have hV : ContDiff ℝ ∞ (fun p : WPar d × ℝ ↦ VHat p.1.1 p.2) := by convert hV0 using 1
  have hb : ContDiff ℝ ∞ (fun p : WPar d × ℝ ↦ p.1.2.1) := contDiff_fst.snd.fst
  have hh : ContDiff ℝ ∞ (fun p : WPar d × ℝ ↦ p.1.2.2) := contDiff_fst.snd.snd
  have ha : ContDiff ℝ ∞ (fun p : WPar d × ℝ ↦ p.1.1.2.2.2) := contDiff_fst.fst.snd.snd.snd
  have ht : ContDiff ℝ ∞ (fun p : WPar d × ℝ ↦ p.2) := contDiff_snd
  have c1 : ContDiff ℝ ∞ (fun p : WPar d × ℝ ↦ ((p.2 * p.1.2.1 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (ht.mul hb)
  have c2 : ContDiff ℝ ∞ (fun p : WPar d × ℝ ↦ (((p.2 ^ 2 - 1 / 4) / 2 * p.1.2.1 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((((ht.pow 2).sub contDiff_const).div_const 2).mul hb)
  have c3 : ContDiff ℝ ∞ (fun p : WPar d × ℝ ↦ ((p.1.1.2.2.2 ^ 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (ha.pow 2)
  have t1 : ContDiff ℝ ∞ (fun p : WPar d × ℝ ↦ ((p.2 * p.1.2.1 : ℝ) : ℂ) • (p.1.2.2 * VHat p.1.1 p.2)) :=
    c1.smul (hh.mul hV)
  have t2 : ContDiff ℝ ∞ (fun p : WPar d × ℝ ↦
      (((p.2 ^ 2 - 1 / 4) / 2 * p.1.2.1 : ℝ) : ℂ) • (vHat p.1.1 p.2 * p.1.2.2)) :=
    c2.smul (hv.mul hh)
  have t3 : ContDiff ℝ ∞ (fun p : WPar d × ℝ ↦ ((p.1.1.2.2.2 ^ 2 : ℝ) : ℂ) • (vHat p.1.1 p.2 * VHat p.1.1 p.2)) :=
    c3.smul (hv.mul hV)
  have hI := contDiff_parametric_integral ((t1.add t2).add t3) (-1 / 2 : ℝ) (1 / 2 : ℝ)
  convert hI using 1

/-! ## `u₁ = τ φ'' H + φ'² v` and the off-diagonal blocks of the ordered double integral -/

/-- `W(s)`: the cofactor of `φ'²` in the off-diagonal blocks of `∫ u₁ ∫ u₁`. -/
def offW (H : ℝ → Matrix (Fin d) (Fin d) ℂ) (S : SimpleSpectrum H) (φ : ℝ → ℝ) (s : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  WHat ((Hphi H φ s, deriv H (φ s), frameC H S φ s, deriv φ s), deriv (deriv φ) s, H (φ s))

section UPart

variable {H : ℝ → Matrix (Fin d) (Fin d) ℂ} {S : SimpleSpectrum H} {φ χ : ℝ → ℝ} {w : ℝ}

theorem contDiffOn_offW (h : DriftHyp H S φ χ w) : ContDiffOn ℝ ∞ (offW H S φ) (Icc 0 1) := by
  have hd1 := contDiff_infty_iff_deriv.mp h.flat.smooth
  have hd2 := contDiff_infty_iff_deriv.mp hd1.2
  have hc : ContDiffOn ℝ ∞ (fun s ↦ (((Hphi H φ s, deriv H (φ s), frameC H S φ s, deriv φ s) : VPar d),
      deriv (deriv φ) s, H (φ s))) (Icc 0 1) :=
    (((contDiff_Hphi h).contDiffOn.prodMk ((contDiff_derivH_comp h).contDiffOn.prodMk
      ((contDiffOn_frameC h).prodMk hd1.2.contDiffOn))).prodMk (hd2.2.contDiffOn.prodMk
        (contDiff_H_comp h).contDiffOn))
  have := contDiff_WHat.comp_contDiffOn hc
  convert this using 1

theorem uCoeffOn_one_eq (h : DriftHyp H S φ χ w) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (τ : ℝ) :
    uCoeffOn (Icc 0 1) (Hphi H φ) (truncPhiOn (Icc 0 1) (Hphi H φ) 2) 1 s τ =
      ((τ * deriv (deriv φ) s : ℝ) : ℂ) • H (φ s) +
        ((deriv φ s ^ 2 : ℝ) : ℂ) • vHat (Hphi H φ s, deriv H (φ s), frameC H S φ s, deriv φ s) τ := by
  have hcomm : evol (Hphi H φ s) (-τ) * H (φ s) * evol (Hphi H φ s) τ = H (φ s) :=
    conjH_of_commute ((Commute.refl (H (φ s))).smul_right _) τ
  rw [uCoeffOn, vCoeffOn_one_trunc2, derivWithin_Hphi h hs, deriv_Hphi_eq h s, PhiOn_one_eq_frameC h hs, vHat]
  unfold conjH
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hcomm]
  push_cast
  module

/-- **The off-diagonal blocks of `∫ u₁(τ) ∫_{−1/2}^{τ} u₁` carry `φ'²`:** for `p ≠ q`,
`P_p (∫ u₁ ∫ u₁) P_q = φ'² P_p W P_q`. -/
theorem proj_ordered_offdiag (h : DriftHyp H S φ χ w) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {p q : Fin d} (hpq : p ≠ q) :
    S.P p (φ s) * (∫ τ in (-1 / 2 : ℝ)..(1 / 2),
        uCoeffOn (Icc 0 1) (Hphi H φ) (truncPhiOn (Icc 0 1) (Hphi H φ) 2) 1 s τ *
          ∫ σ in (-1 / 2 : ℝ)..τ, uCoeffOn (Icc 0 1) (Hphi H φ) (truncPhiOn (Icc 0 1) (Hphi H φ) 2) 1 s σ) *
        S.P q (φ s) =
      ((deriv φ s ^ 2 : ℝ) : ℂ) • (S.P p (φ s) * offW H S φ s * S.P q (φ s)) := by
  have hφs := h.flat.mapsTo hs
  set u := uCoeffOn (Icc 0 1) (Hphi H φ) (truncPhiOn (Icc 0 1) (Hphi H φ) 2) 1 s with hu
  set c : VPar d := (Hphi H φ s, deriv H (φ s), frameC H S φ s, deriv φ s) with hc
  set f1 := deriv φ s
  set f2 := deriv (deriv φ) s
  set H0 := H (φ s)
  have hvc : Continuous (vHat c) := by
    have := (contDiff_vHat (d := d)).continuous.comp
      (Continuous.prodMk (continuous_const : Continuous fun _ : ℝ ↦ c) continuous_id)
    convert this using 1
  have huc : Continuous u := continuous_uCoeffOn _ _ _ 1 s
  have hUc : Continuous fun τ ↦ ∫ σ in (-1 / 2 : ℝ)..τ, u σ :=
    intervalIntegral.continuous_primitive (fun a b ↦ huc.intervalIntegrable a b) _
  have hVc : Continuous (VHat c) := intervalIntegral.continuous_primitive (fun a b ↦ hvc.intervalIntegrable a b) _
  have hu' : ∀ τ, u τ = ((τ * f2 : ℝ) : ℂ) • H0 + ((f1 ^ 2 : ℝ) : ℂ) • vHat c τ := fun τ ↦ uCoeffOn_one_eq h hs τ
  have hU : ∀ τ, ∫ σ in (-1 / 2 : ℝ)..τ, u σ =
      (((τ ^ 2 - 1 / 4) / 2 * f2 : ℝ) : ℂ) • H0 + ((f1 ^ 2 : ℝ) : ℂ) • VHat c τ := by
    intro τ
    have h1 : IntervalIntegrable (fun σ : ℝ ↦ ((σ * f2 : ℝ) : ℂ) • H0) volume (-1 / 2) τ :=
      ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).smul continuous_const).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun σ : ℝ ↦ ((f1 ^ 2 : ℝ) : ℂ) • vHat c σ) volume (-1 / 2) τ :=
      (continuous_const.smul hvc).intervalIntegrable _ _
    simp only [hu']
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_smul_const, intervalIntegral.integral_smul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_mul_const, integral_id, VHat]
    congr 3
    ring
  have hHP : H0 * S.P q (φ s) = ((S.lam q (φ s) : ℝ) : ℂ) • S.P q (φ s) := by
    rw [S.mul_proj_eq hφs q]; exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
  have h00 : S.P p (φ s) * (H0 * H0) * S.P q (φ s) = 0 := by
    simp only [Matrix.mul_assoc, hHP, Matrix.mul_smul, S.mul_proj _ hφs, if_neg hpq, smul_zero]
  set G : ℝ → Matrix (Fin d) (Fin d) ℂ := fun τ ↦ ((τ * f2 : ℝ) : ℂ) • (H0 * VHat c τ) +
    (((τ ^ 2 - 1 / 4) / 2 * f2 : ℝ) : ℂ) • (vHat c τ * H0) + ((f1 ^ 2 : ℝ) : ℂ) • (vHat c τ * VHat c τ) with hG
  have hGc : Continuous G := by
    simp only [hG]
    exact ((((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).smul
      (continuous_const.mul hVc)).add ((Complex.continuous_ofReal.comp
        ((((continuous_id.pow 2).sub continuous_const).div_const 2).mul continuous_const)).smul
          (hvc.mul continuous_const))).add (continuous_const.smul (hvc.mul hVc)))
  have hpt : ∀ τ, S.P p (φ s) * (u τ * ∫ σ in (-1 / 2 : ℝ)..τ, u σ) * S.P q (φ s) =
      ((f1 ^ 2 : ℝ) : ℂ) • (S.P p (φ s) * G τ * S.P q (φ s)) := by
    intro τ
    have e : u τ * (∫ σ in (-1 / 2 : ℝ)..τ, u σ) =
        ((τ * f2 * ((τ ^ 2 - 1 / 4) / 2 * f2) : ℝ) : ℂ) • (H0 * H0) + ((f1 ^ 2 : ℝ) : ℂ) • G τ := by
      rw [hu' τ, hU τ, hG]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul]
      push_cast
      module
    rw [e, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, h00, smul_zero, zero_add,
      Matrix.mul_smul, Matrix.smul_mul]
  have hi : IntervalIntegrable (fun τ ↦ u τ * ∫ σ in (-1 / 2 : ℝ)..τ, u σ) volume (-1 / 2 : ℝ) (1 / 2) :=
    (huc.mul hUc).intervalIntegrable _ _
  have hL := (ContinuousLinearMap.mulLeftRight ℂ (Matrix (Fin d) (Fin d) ℂ) (S.P p (φ s))
    (S.P q (φ s))).intervalIntegral_comp_comm (μ := volume) hi
  have hL' := (ContinuousLinearMap.mulLeftRight ℂ (Matrix (Fin d) (Fin d) ℂ) (S.P p (φ s))
    (S.P q (φ s))).intervalIntegral_comp_comm (μ := volume) (hGc.intervalIntegrable (-1 / 2 : ℝ) (1 / 2))
  simp only [ContinuousLinearMap.mulLeftRight_apply] at hL hL'
  rw [← hL]
  simp only [hpt]
  rw [intervalIntegral.integral_smul, hL']
  rfl

end UPart

/-! ## Off-diagonal blocks of the four terms of `Y` -/

section Blocks

variable {H : ℝ → Matrix (Fin d) (Fin d) ℂ} {S : SimpleSpectrum H} {φ χ : ℝ → ℝ} {w : ℝ}

theorem proj_H_proj (h : DriftHyp H S φ χ w) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {p q : Fin d} (hpq : p ≠ q) :
    S.P p (φ s) * H (φ s) * S.P q (φ s) = 0 := by
  have hφs := h.flat.mapsTo hs
  rw [Matrix.mul_assoc, S.mul_proj_eq hφs q, Matrix.mul_smul, S.mul_proj _ hφs, if_neg hpq, smul_zero]

/-- Blocks of `Φ₂[H_φ]`: `P_p Φ₂ P_q = κ̂(x)(½ S''(x) P_p H_φ'' P_q + i S'(x) P_p Φ₁' P_q + i P_p (∫u₁∫u₁) P_q)`,
`x = φ'(λ_p − λ_q)`. -/
theorem proj_PhiOn_two_proj (h : DriftHyp H S φ χ w) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (p q : Fin d) :
    S.P p (φ s) * PhiOn (Icc 0 1) (Hphi H φ) 2 s * S.P q (φ s) =
      (cellSinc (deriv φ s * (S.lam p (φ s) - S.lam q (φ s))))⁻¹ •
        ((1 / 2 * cellSinc'' (deriv φ s * (S.lam p (φ s) - S.lam q (φ s)))) •
            (S.P p (φ s) * deriv (deriv (Hphi H φ)) s * S.P q (φ s)) +
          (I * cellSinc' (deriv φ s * (S.lam p (φ s) - S.lam q (φ s)))) •
            (S.P p (φ s) * derivWithin (PhiOn (Icc 0 1) (Hphi H φ) 1) (Icc 0 1) s * S.P q (φ s)) +
          I • (S.P p (φ s) * (∫ τ in (-1 / 2 : ℝ)..(1 / 2),
            uCoeffOn (Icc 0 1) (Hphi H φ) (truncPhiOn (Icc 0 1) (Hphi H φ) 2) 1 s τ *
              ∫ σ in (-1 / 2 : ℝ)..τ, uCoeffOn (Icc 0 1) (Hphi H φ) (truncPhiOn (Icc 0 1) (Hphi H φ) 2) 1 s σ) *
            S.P q (φ s))) := by
  have hφs := h.flat.mapsTo hs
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
  have hK2 : iteratedDerivWithin 2 (Hphi H φ) (Icc 0 1) s = deriv (deriv (Hphi H φ)) s := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (contDiff_infty.mp (contDiff_Hphi h) 2).contDiffAt hs, iteratedDeriv_succ, iteratedDeriv_one]
  have hx : deriv φ s * (S.lam p (φ s) - S.lam q (φ s)) = μ p - μ q := by rw [← hμc, ← hμc]; ring
  rw [hx]
  simp only [hPc]
  rw [PhiOn_two_eq_ordered (Icc 0 1) (Hphi H φ) s (Unitary.coe_star_mul_self hh.eigenvectorUnitary)
    (Unitary.coe_mul_star_self hh.eigenvectorUnitary) (eigen_decomp_of_isHermitian hh) hwe,
    proj_cellAvgInv_proj' hh μ P hdec hmul hsum hw, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul,
    Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.smul_mul, proj_adFunC_proj' hh μ P hdec hmul hsum, proj_adFunC_proj' hh μ P hdec hmul hsum, hK2,
    smul_smul, smul_smul]

/-- `Φ₁' = 3φ'²φ'' C + φ'³ C'` (derivatives within `[0, 1]`). -/
theorem derivWithin_PhiOn_one (h : DriftHyp H S φ χ w) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    derivWithin (PhiOn (Icc 0 1) (Hphi H φ) 1) (Icc 0 1) s =
      ((3 * deriv φ s ^ 2 * deriv (deriv φ) s : ℝ) : ℂ) • frameC H S φ s +
        ((deriv φ s ^ 3 : ℝ) : ℂ) • derivWithin (frameC H S φ) (Icc 0 1) s := by
  have hd1 := contDiff_infty_iff_deriv.mp h.flat.smooth
  have hd2 := contDiff_infty_iff_deriv.mp hd1.2
  have hc : HasDerivAt (fun y ↦ ((deriv φ y ^ 3 : ℝ) : ℂ)) ((3 * deriv φ s ^ 2 * deriv (deriv φ) s : ℝ) : ℂ) s := by
    have := ((hd2.1 s).hasDerivAt.pow 3).ofReal_comp
    convert this using 1 <;> push_cast <;> ring
  have hC := ((contDiffOn_frameC h).differentiableOn (by simp) s hs).hasDerivWithinAt
  have hD : HasDerivWithinAt (fun y ↦ ((deriv φ y ^ 3 : ℝ) : ℂ) • frameC H S φ y)
      (((deriv φ s ^ 3 : ℝ) : ℂ) • derivWithin (frameC H S φ) (Icc 0 1) s +
        ((3 * deriv φ s ^ 2 * deriv (deriv φ) s : ℝ) : ℂ) • frameC H S φ s) (Icc 0 1) s :=
    hc.hasDerivWithinAt.smul hC
  rw [derivWithin_congr (fun y hy ↦ PhiOn_one_eq_frameC h hy) (PhiOn_one_eq_frameC h hs),
    hD.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
  abel

/-- `A' = (φ'''/12) H + (φ''φ'/12) H' + 2φ'φ'' M + φ'² M'` (derivatives within `[0, 1]`). -/
theorem derivWithin_frameA (h : DriftHyp H S φ χ w) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    derivWithin (frameA H φ) (Icc 0 1) s =
      ((deriv (deriv (deriv φ)) s / 12 : ℝ) : ℂ) • H (φ s) +
        ((deriv (deriv φ) s / 12 * deriv φ s : ℝ) : ℂ) • deriv H (φ s) +
        ((2 * deriv φ s * deriv (deriv φ) s : ℝ) : ℂ) • frameM H S φ s +
        ((deriv φ s ^ 2 : ℝ) : ℂ) • derivWithin (frameM H S φ) (Icc 0 1) s := by
  have hd1 := contDiff_infty_iff_deriv.mp h.flat.smooth
  have hd2 := contDiff_infty_iff_deriv.mp hd1.2
  have hd3 := contDiff_infty_iff_deriv.mp hd2.2
  have hHd := contDiff_infty_iff_deriv.mp h.smooth
  have h12 : HasDerivAt (fun y ↦ ((deriv (deriv φ) y / 12 : ℝ) : ℂ))
      ((deriv (deriv (deriv φ)) s / 12 : ℝ) : ℂ) s :=
    ((hd3.1 s).hasDerivAt.div_const 12).ofReal_comp
  have hsq : HasDerivAt (fun y ↦ ((deriv φ y ^ 2 : ℝ) : ℂ)) ((2 * deriv φ s * deriv (deriv φ) s : ℝ) : ℂ) s := by
    have := ((hd2.1 s).hasDerivAt.pow 2).ofReal_comp
    convert this using 1; push_cast; ring
  have hK0 : HasDerivAt (fun u ↦ H (φ u)) (deriv φ s • deriv H (φ s)) s :=
    (hHd.1 (φ s)).hasDerivAt.scomp s (hd1.1 s).hasDerivAt
  have hM := ((contDiffOn_frameM h).differentiableOn (by simp) s hs).hasDerivWithinAt
  have hD : HasDerivWithinAt
      (fun y ↦ ((deriv (deriv φ) y / 12 : ℝ) : ℂ) • H (φ y) + ((deriv φ y ^ 2 : ℝ) : ℂ) • frameM H S φ y)
      ((((deriv (deriv φ) s / 12 : ℝ) : ℂ) • (deriv φ s • deriv H (φ s)) +
          ((deriv (deriv (deriv φ)) s / 12 : ℝ) : ℂ) • H (φ s)) +
        (((deriv φ s ^ 2 : ℝ) : ℂ) • derivWithin (frameM H S φ) (Icc 0 1) s +
          ((2 * deriv φ s * deriv (deriv φ) s : ℝ) : ℂ) • frameM H S φ s)) (Icc 0 1) s :=
    (h12.hasDerivWithinAt.smul hK0.hasDerivWithinAt).add (hsq.hasDerivWithinAt.smul hM)
  rw [derivWithin_congr (fun y hy ↦ frameA_eq h hy) (frameA_eq h hs),
    hD.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
  simp only [Complex.coe_smul, smul_smul]
  module

end Blocks

/-! ## `lem:offdiag` -/

/-- The cofactor of `φ'` in the off-diagonal block `P_p Y P_q` (all at `φ(s)`, `x = φ'(λ_p − λ_q)`): from `Φ₂`
`κ̂(x)[½S''(x)(3φ''H' + φ'²H'') + iS'(x)(3φ'φ''C + φ'²C') + iφ'W]`, from `½[A,[A,H_φ]]`
`(φ'²/2)((φ''/12)[H,[M,H]] + φ'²[M,[M,H]])`, from `A'` `(φ''/12)H' + 2φ''M + φ'M'`. -/
def offZ (H : ℝ → Matrix (Fin d) (Fin d) ℂ) (S : SimpleSpectrum H) (φ : ℝ → ℝ) (p q : Fin d) (s : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  (cellSinc (deriv φ s * (S.lam p (φ s) - S.lam q (φ s))))⁻¹ •
      ((1 / 2 * cellSinc'' (deriv φ s * (S.lam p (φ s) - S.lam q (φ s)))) •
          (((3 * deriv (deriv φ) s : ℝ) : ℂ) • deriv H (φ s) +
            ((deriv φ s ^ 2 : ℝ) : ℂ) • deriv (deriv H) (φ s)) +
        (I * cellSinc' (deriv φ s * (S.lam p (φ s) - S.lam q (φ s)))) •
          (((3 * deriv φ s * deriv (deriv φ) s : ℝ) : ℂ) • frameC H S φ s +
            ((deriv φ s ^ 2 : ℝ) : ℂ) • derivWithin (frameC H S φ) (Icc 0 1) s) +
        (I * ((deriv φ s : ℝ) : ℂ)) • offW H S φ s) +
    ((deriv φ s ^ 2 / 2 : ℝ) : ℂ) • (((deriv (deriv φ) s / 12 : ℝ) : ℂ) •
        (H (φ s) * (frameM H S φ s * H (φ s) - H (φ s) * frameM H S φ s) -
          (frameM H S φ s * H (φ s) - H (φ s) * frameM H S φ s) * H (φ s)) +
      ((deriv φ s ^ 2 : ℝ) : ℂ) • (frameM H S φ s * (frameM H S φ s * H (φ s) - H (φ s) * frameM H S φ s) -
          (frameM H S φ s * H (φ s) - H (φ s) * frameM H S φ s) * frameM H S φ s)) +
    (((deriv (deriv φ) s / 12 : ℝ) : ℂ) • deriv H (φ s) + ((2 * deriv (deriv φ) s : ℝ) : ℂ) • frameM H S φ s +
      ((deriv φ s : ℝ) : ℂ) • derivWithin (frameM H S φ) (Icc 0 1) s)

/-- `X = Σ_{p ≠ q} P_p Y P_q / x_{pq} = Σ_{p ≠ q} P_p Z_{pq} P_q / (λ_p − λ_q)` (all at `φ(s)`). -/
def offX (H : ℝ → Matrix (Fin d) (Fin d) ℂ) (S : SimpleSpectrum H) (φ : ℝ → ℝ) (s : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ p, ∑ q ∈ Finset.univ.erase p, (((S.lam p (φ s) - S.lam q (φ s))⁻¹ : ℝ) : ℂ) •
    (S.P p (φ s) * offZ H S φ p q s * S.P q (φ s))

section OffDiag

variable {H : ℝ → Matrix (Fin d) (Fin d) ℂ} {S : SimpleSpectrum H} {φ χ : ℝ → ℝ} {w : ℝ}

theorem half_double_comm_eq (h : DriftHyp H S φ χ w) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 / 2 : ℂ) • (frameA H φ s * (frameA H φ s * Hphi H φ s - Hphi H φ s * frameA H φ s) -
        (frameA H φ s * Hphi H φ s - Hphi H φ s * frameA H φ s) * frameA H φ s) =
      ((deriv φ s : ℝ) : ℂ) • (((deriv φ s ^ 2 / 2 : ℝ) : ℂ) • (((deriv (deriv φ) s / 12 : ℝ) : ℂ) •
        (H (φ s) * (frameM H S φ s * H (φ s) - H (φ s) * frameM H S φ s) -
          (frameM H S φ s * H (φ s) - H (φ s) * frameM H S φ s) * H (φ s)) +
      ((deriv φ s ^ 2 : ℝ) : ℂ) • (frameM H S φ s * (frameM H S φ s * H (φ s) - H (φ s) * frameM H S φ s) -
          (frameM H S φ s * H (φ s) - H (φ s) * frameM H S φ s) * frameM H S φ s))) := by
  rw [frameA_eq h hs, Hphi]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_add, smul_sub, smul_smul, Matrix.mul_assoc]
  push_cast
  module

theorem proj_derivFrameA_proj [NeZero d] (h : DriftHyp H S φ χ w) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {p q : Fin d}
    (hpq : p ≠ q) :
    S.P p (φ s) * deriv (frameA H φ) s * S.P q (φ s) = ((deriv φ s : ℝ) : ℂ) •
      (S.P p (φ s) * (((deriv (deriv φ) s / 12 : ℝ) : ℂ) • deriv H (φ s) +
        ((2 * deriv (deriv φ) s : ℝ) : ℂ) • frameM H S φ s +
        ((deriv φ s : ℝ) : ℂ) • derivWithin (frameM H S φ) (Icc 0 1) s) * S.P q (φ s)) := by
  have key : S.P p (φ s) * derivWithin (frameA H φ) (Icc 0 1) s * S.P q (φ s) = ((deriv φ s : ℝ) : ℂ) •
      (S.P p (φ s) * (((deriv (deriv φ) s / 12 : ℝ) : ℂ) • deriv H (φ s) +
        ((2 * deriv (deriv φ) s : ℝ) : ℂ) • frameM H S φ s +
        ((deriv φ s : ℝ) : ℂ) • derivWithin (frameM H S φ) (Icc 0 1) s) * S.P q (φ s)) := by
    rw [derivWithin_frameA h hs]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, proj_H_proj h hs hpq,
      smul_zero, zero_add, smul_add, smul_smul]
    push_cast
    module
  by_cases hd : DifferentiableAt ℝ (frameA H φ) s
  · rw [← hd.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]; exact key
  · rw [deriv_zero_of_not_differentiableAt hd, Matrix.mul_zero, Matrix.zero_mul]
    have hend : s = 0 ∨ s = 1 := by
      by_contra hne
      push_neg at hne
      have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hs.1 (Ne.symm hne.1), lt_of_le_of_ne hs.2 hne.2⟩
      exact hd (((frameA_contDiffOn h).differentiableOn one_ne_zero s hs).differentiableAt
        (Icc_mem_nhds hs'.1 hs'.2))
    rcases hend with rfl | rfl
    · rw [h.flat.deriv_zero]; simp
    · rw [h.flat.deriv_one]; simp

/-- **The off-diagonal blocks of `Y` carry `φ'`:** `P_p Y P_q = φ' P_p Z_{pq} P_q` for `p ≠ q`, on `[0, 1]`. -/
theorem proj_secondGen_proj [NeZero d] (h : DriftHyp H S φ χ w) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {p q : Fin d}
    (hpq : p ≠ q) :
    S.P p (φ s) * secondGen H φ χ s * S.P q (φ s) =
      ((deriv φ s : ℝ) : ℂ) • (S.P p (φ s) * offZ H S φ p q s * S.P q (φ s)) := by
  have hK : Hphi H φ s = ((deriv φ s : ℝ) : ℂ) • H (φ s) := rfl
  unfold secondGen
  simp only
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
    half_double_comm_eq h hs, proj_derivFrameA_proj h hs hpq, proj_PhiOn_two_proj h hs p q, deriv2_Hphi_eq h s,
    derivWithin_PhiOn_one h hs, proj_ordered_offdiag h hs hpq, hK, offZ]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    proj_H_proj h hs hpq, smul_zero, add_zero, zero_add, smul_add, smul_sub, smul_smul]
  push_cast
  module

theorem contDiff_cellSinc'' : ContDiff ℝ ∞ cellSinc'' := contDiff_cellTau2.neg

theorem contDiff_cellSinc' : ContDiff ℝ ∞ cellSinc' := contDiff_const.mul contDiff_cellTau

theorem contDiffOn_offZ (h : DriftHyp H S φ χ w) (p q : Fin d) :
    ContDiffOn ℝ ∞ (offZ H S φ p q) (Icc 0 1) := by
  have hd1 := contDiff_infty_iff_deriv.mp h.flat.smooth
  have hd2 := contDiff_infty_iff_deriv.mp hd1.2
  have hu := uniqueDiffOn_Icc (zero_lt_one' ℝ)
  have hx : ContDiffOn ℝ ∞ (fun s ↦ deriv φ s * (S.lam p (φ s) - S.lam q (φ s))) (Icc 0 1) :=
    hd1.2.contDiffOn.mul ((contDiffOn_lam_comp h p).sub (contDiffOn_lam_comp h q))
  have hxw : ∀ s ∈ Icc (0 : ℝ) 1, |deriv φ s * (S.lam p (φ s) - S.lam q (φ s))| < 2 * π :=
    fun s hs ↦ abs_deriv_mul_gap_lt h hs p q
  have hk : ContDiffOn ℝ ∞ (fun s ↦ (cellSinc (deriv φ s * (S.lam p (φ s) - S.lam q (φ s))))⁻¹) (Icc 0 1) :=
    (contDiff_cellSinc.comp_contDiffOn hx).inv fun s hs ↦ cellSinc_ne_zero (hxw s hs)
  have h2 := contDiff_cellSinc''.comp_contDiffOn hx
  have h1 := contDiff_cellSinc'.comp_contDiffOn hx
  have r : ∀ (g : ℝ → ℝ), ContDiff ℝ ∞ g → ContDiffOn ℝ ∞ (fun s ↦ ((g s : ℝ) : ℂ)) (Icc (0 : ℝ) 1) :=
    fun g hg ↦ (Complex.ofRealCLM.contDiff.comp hg).contDiffOn
  have hf1 := r _ hd1.2
  have hf2 := r _ hd2.2
  have hM := contDiffOn_frameM h
  have hM' := hM.derivWithin hu (m := ∞) (by simp)
  have hC := contDiffOn_frameC h
  have hC' := hC.derivWithin hu (m := ∞) (by simp)
  have hW := contDiffOn_offW h
  have hH0 := (contDiff_H_comp h).contDiffOn (s := Icc (0 : ℝ) 1)
  have hH1 := (contDiff_derivH_comp h).contDiffOn (s := Icc (0 : ℝ) 1)
  have hH2 := (contDiff_deriv2H_comp h).contDiffOn (s := Icc (0 : ℝ) 1)
  have hB : ContDiffOn ℝ ∞ (fun s ↦ frameM H S φ s * H (φ s) - H (φ s) * frameM H S φ s) (Icc 0 1) :=
    (hM.mul hH0).sub (hH0.mul hM)
  have e1 : ContDiffOn ℝ ∞ (fun s ↦ ((3 * deriv (deriv φ) s : ℝ) : ℂ)) (Icc 0 1) :=
    r _ (contDiff_const.mul hd2.2)
  have e2 : ContDiffOn ℝ ∞ (fun s ↦ ((deriv φ s ^ 2 : ℝ) : ℂ)) (Icc 0 1) := r _ (hd1.2.pow 2)
  have e3 : ContDiffOn ℝ ∞ (fun s ↦ ((3 * deriv φ s * deriv (deriv φ) s : ℝ) : ℂ)) (Icc 0 1) :=
    r _ ((contDiff_const.mul hd1.2).mul hd2.2)
  have e4 : ContDiffOn ℝ ∞ (fun s ↦ ((deriv φ s ^ 2 / 2 : ℝ) : ℂ)) (Icc 0 1) := r _ ((hd1.2.pow 2).div_const 2)
  have e5 : ContDiffOn ℝ ∞ (fun s ↦ ((deriv (deriv φ) s / 12 : ℝ) : ℂ)) (Icc 0 1) := r _ (hd2.2.div_const 12)
  have e6 : ContDiffOn ℝ ∞ (fun s ↦ ((2 * deriv (deriv φ) s : ℝ) : ℂ)) (Icc 0 1) := r _ (contDiff_const.mul hd2.2)
  have t1 := ((contDiffOn_const (c := (1 / 2 : ℂ))).mul h2).smul ((e1.smul hH1).add (e2.smul hH2))
  have t2 := ((contDiffOn_const (c := I)).mul h1).smul ((e3.smul hC).add (e2.smul hC'))
  have t3 := ((contDiffOn_const (c := I)).mul hf1).smul hW
  have t4 := e4.smul ((e5.smul ((hH0.mul hB).sub (hB.mul hH0))).add (e2.smul ((hM.mul hB).sub (hB.mul hM))))
  have t5 := ((e5.smul hH1).add (e6.smul hM)).add (hf1.smul hM')
  have hall := ((hk.smul ((t1.add t2).add t3)).add t4).add t5
  convert hall using 1

/-- **Lemma `lem:offdiag`** (the draft statement): the off-diagonal part of `Y` is a commutator `[H_φ, X]` with
`X ∈ C¹[0, 1]`; `X = Σ_{p ≠ q} P_p Y P_q / x_{pq}` is `offX`, which is even `C^∞` on `[0, 1]`. -/
theorem averaging_offdiag (h : DriftHyp H S φ χ w) :
    ∃ X : ℝ → Matrix (Fin d) (Fin d) ℂ, ContDiffOn ℝ 1 X (Icc 0 1) ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      Hphi H φ s * X s - X s * Hphi H φ s =
        secondGen H φ χ s - ∑ p, S.P p (φ s) * secondGen H φ χ s * S.P p (φ s) := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    refine ⟨fun _ ↦ 0, contDiffOn_const, fun s _ ↦ ?_⟩
    exact Subsingleton.elim _ _
  haveI : NeZero d := ⟨hd.ne'⟩
  refine ⟨offX H S φ, ?_, fun s hs ↦ ?_⟩
  · have hsm : ContDiffOn ℝ ∞ (offX H S φ) (Icc 0 1) := by
      show ContDiffOn ℝ ∞ (fun s ↦ ∑ p, ∑ q ∈ Finset.univ.erase p, (((S.lam p (φ s) - S.lam q (φ s))⁻¹ : ℝ) : ℂ) •
        (S.P p (φ s) * offZ H S φ p q s * S.P q (φ s))) (Icc 0 1)
      refine ContDiffOn.sum fun p _ ↦ ContDiffOn.sum fun q hq ↦ ?_
      have hqp : q ≠ p := Finset.ne_of_mem_erase hq
      have hinv : ContDiffOn ℝ ∞ (fun s ↦ (S.lam p (φ s) - S.lam q (φ s))⁻¹) (Icc 0 1) :=
        ((contDiffOn_lam_comp h p).sub (contDiffOn_lam_comp h q)).inv fun s hs ↦
          sub_ne_zero.mpr fun he ↦ hqp ((S.lam_strictMono (φ s) (h.flat.mapsTo hs)).injective he).symm
      exact (Complex.ofRealCLM.contDiff.comp_contDiffOn hinv).smul
        (((contDiffOn_P_comp h p).mul (contDiffOn_offZ h p q)).mul (contDiffOn_P_comp h q))
    exact hsm.of_le (by simp)
  · have hφs := h.flat.mapsTo hs
    have hsplit : secondGen H φ χ s - ∑ p, S.P p (φ s) * secondGen H φ χ s * S.P p (φ s) =
        ∑ p, ∑ q ∈ Finset.univ.erase p, S.P p (φ s) * secondGen H φ χ s * S.P q (φ s) := by
      nth_rewrite 1 [← (S.res hφs).sum_block (secondGen H φ χ s)]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ (Finset.sum_erase_eq_sub (Finset.mem_univ p)).symm
    rw [hsplit, offX, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqp : q ≠ p := Finset.ne_of_mem_erase hq
    have hgap : (S.lam p (φ s) : ℂ) - S.lam q (φ s) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr fun he ↦ hqp ((S.lam_strictMono (φ s) hφs).injective he).symm
    rw [proj_secondGen_proj h hs (Ne.symm hqp), Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, ← S.res_scale_H hφs]
    erw [((S.res hφs).scale (deriv φ s)).ad_block (offZ H S φ p q s) p q, smul_smul]
    congr 1
    simp only [Killing.Resolution.scale, SimpleSpectrum.res_μ]
    push_cast
    field_simp

end OffDiag

end RoundedClocksExt
