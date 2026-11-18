/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersTunedDurations
public import RoundedClocksExt.AllOrdersDriftSigns
public import UnitaryProducts.PaperProof.CommutatorTelescope

/-!
# The block fact of samples.tex, Section 4 (item (11))

"A multiplier `g(ad_h)` acts by `g(ad_h) Z = Σ_{p,q} g(μ_p − μ_q) P_p Z P_q`" for any orthogonal resolution
`h = Σ_p μ_p P_p`, whatever eigenbasis is used to define it and even when the `μ_p` are not distinct (at the ends
of `[0, 1]`, `H_φ = 0`). `adFunC_eq_sum_blocks` proves it for the eigenbasis form `adFunC` of the project, and
`frameOp_eq_sum_blocks` for the library's frame operator `𝒩(ad_h)` (`frameOp`) in its window `|μ_p − μ_q| < 2π`.
`frameA_eq_fAd` reads it for the frame generator `A = 𝒩(ad_{H_φ}) H_φ'` of the proof of Theorem `thm:drift`.
All three are the framework's `Killing.Resolution.fAd` and its independence of the resolution (`fAd_eq`), once the
eigenbasis form is seen as `fAd` of the resolution `U E_pp U⋆` (`adFunC_eq_fAd`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}

/-- **`𝒩(ad_h)` by blocks:** for Hermitian `h = R.H` with roots in `(−2π, 2π)`,
`𝒩(ad_h) Z = Σ_{p,q} 𝒩(μ_p − μ_q) P_p Z P_q`. -/
theorem frameOp_eq_fAd {h : Matrix (Fin d) (Fin d) ℂ} (hh : h.IsHermitian)
    (R : Killing.Resolution (Fin d) (Fin d)) (hR : R.H = h) (hw : ∀ p q, |R.μ p - R.μ q| < 2 * π)
    (Z : Matrix (Fin d) (Fin d) ℂ) :
    frameOp h Z = R.fAd (fun x ↦ ((frameMult x : ℝ) : ℂ)) Z := by
  obtain ⟨w', hw'lt, hw'le⟩ := exists_width_of_decomp hh R.μ R.P hR.symm R.mul_P R.sum_P hw
  rw [frameOp_eq_eigenbasis hh hw'lt (eigen_interval hh hw'le) Z]
  exact (adFunC_eq_fAd (Unitary.coe_star_mul_self _) (Unitary.coe_mul_star_self _) hh.eigenvalues
    (fun x ↦ ((frameMult x : ℝ) : ℂ)) Z).trans (Killing.Resolution.fAd_eq _ R
      ((Killing.Resolution.ofUnitary_H _ _ _ (eigen_decomp_of_isHermitian hh)).trans hR.symm) _ Z)

theorem frameMult_mul_sub_comm (a b c : ℝ) : frameMult (a * (b - c)) = frameMult (a * (c - b)) := by
  rw [← frameMult_neg]; ring_nf

theorem trace_sandwich_mul_sandwich {P Q X Y : Matrix (Fin d) (Fin d) ℂ} (hP : P * P = P) (hQ : Q * Q = Q) :
    (P * X * Q * (Q * Y * P)).trace = (P * X * Q * Y).trace :=
  calc (P * X * Q * (Q * Y * P)).trace = (P * X * Q * Y * P).trace := by
        rw [show P * X * Q * (Q * Y * P) = P * X * (Q * Q) * Y * P by simp only [Matrix.mul_assoc], hQ]
    _ = (P * (P * X * Q * Y)).trace := Matrix.trace_mul_comm _ _
    _ = (P * X * Q * Y).trace := by
        rw [show P * (P * X * Q * Y) = P * P * X * Q * Y by simp only [Matrix.mul_assoc], hP]

/-- `H_φ(s) = φ'(s) H(φ(s))` is resolved by the weights `φ'(s) λ_p(φ(s))`. -/
theorem SimpleSpectrum.res_scale_H {H : ℝ → Matrix (Fin d) (Fin d) ℂ} (S : SimpleSpectrum H) {φ : ℝ → ℝ} {s : ℝ}
    (hs : φ s ∈ Icc (0 : ℝ) 1) : ((S.res hs).scale (deriv φ s)).H = Hphi H φ s := by
  rw [Killing.Resolution.scale_H, S.res_H]; rfl

/-! ## The block fact -/

/-- **The block fact.** For `h = U diag(e) U⋆` and an orthogonal resolution `h = Σ_p μ_p P_p`,
`f(ad_h) Z = Σ_{p,q} f(μ_p − μ_q) P_p Z P_q`. -/
theorem adFunC_eq_sum_blocks {h U : Matrix (Fin d) (Fin d) ℂ} {e : Fin d → ℝ} (hUU : star U * U = 1)
    (hUU' : U * star U = 1) (hHU : h = U * diagonal (fun i ↦ (e i : ℂ)) * star U) (μ : Fin d → ℝ)
    (P : Fin d → Matrix (Fin d) (Fin d) ℂ) (hdec : h = ∑ p, ((μ p : ℝ) : ℂ) • P p)
    (hmul : ∀ p q, P p * P q = if p = q then P p else 0) (hsum : ∑ p, P p = 1) (f : ℝ → ℂ)
    (Z : Matrix (Fin d) (Fin d) ℂ) :
    adFunC U e f Z = ∑ p, ∑ q, f (μ p - μ q) • (P p * Z * P q) :=
  (adFunC_eq_fAd hUU hUU' e f Z).trans
    (Killing.Resolution.fAd_eq _ ⟨μ, P, hmul, hsum⟩ ((Killing.Resolution.ofUnitary_H hUU hUU' e hHU).trans hdec) f Z)

/-- **The block fact for the frame operator.** For Hermitian `h = Σ_p μ_p P_p` (orthogonal resolution) with
`|μ_p − μ_q| < 2π`, `𝒩(ad_h) Z = Σ_{p,q} 𝒩(μ_p − μ_q) P_p Z P_q`. -/
theorem frameOp_eq_sum_blocks {h : Matrix (Fin d) (Fin d) ℂ} (hh : h.IsHermitian) (μ : Fin d → ℝ)
    (P : Fin d → Matrix (Fin d) (Fin d) ℂ) (hdec : h = ∑ p, ((μ p : ℝ) : ℂ) • P p)
    (hmul : ∀ p q, P p * P q = if p = q then P p else 0) (hsum : ∑ p, P p = 1)
    (hw : ∀ p q, |μ p - μ q| < 2 * π) (Z : Matrix (Fin d) (Fin d) ℂ) :
    frameOp h Z = ∑ p, ∑ q, ((frameMult (μ p - μ q) : ℝ) : ℂ) • (P p * Z * P q) :=
  frameOp_eq_fAd hh ⟨μ, P, hmul, hsum⟩ hdec.symm hw Z

/-- `A = 𝒩(ad_{H_φ}) H_φ'` for the resolution of `H_φ` by `φ' λ_p` and `P_p` (all at `φ(s)`). -/
theorem frameA_eq_fAd {H : ℝ → Matrix (Fin d) (Fin d) ℂ} {S : SimpleSpectrum H} {φ χ : ℝ → ℝ} {w : ℝ}
    (h : DriftHyp H S φ χ w) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    frameA H φ s = ((S.res (h.flat.mapsTo hs)).scale (deriv φ s)).fAd (fun x ↦ ((frameMult x : ℝ) : ℂ))
      (deriv (Hphi H φ) s) :=
  frameOp_eq_fAd (isHermitian_Hphi h.herm φ s) _ (S.res_scale_H _) (fun p q ↦ by
    simpa [Killing.Resolution.scale, ← mul_sub] using abs_deriv_mul_gap_lt h hs p q) _

/-- A block of the frame generator: `P_a A P_b = 𝒩(x_{ab}) P_a H_φ' P_b`. -/
theorem proj_frameA_proj {H : ℝ → Matrix (Fin d) (Fin d) ℂ} {S : SimpleSpectrum H} {φ χ : ℝ → ℝ} {w : ℝ}
    (h : DriftHyp H S φ χ w) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (a b : Fin d) :
    S.P a (φ s) * frameA H φ s * S.P b (φ s) =
      ((frameMult (deriv φ s * (S.lam a (φ s) - S.lam b (φ s))) : ℝ) : ℂ) •
        (S.P a (φ s) * deriv (Hphi H φ) s * S.P b (φ s)) := by
  rw [frameA_eq_fAd h hs]
  refine (((S.res (h.flat.mapsTo hs)).scale (deriv φ s)).block_fAd _ _ a b).trans ?_
  simp [Killing.Resolution.scale, mul_sub]

/-- Blocks of a block sum: `P_r (Σ_{p,q} f(μ_p − μ_q) P_p Z P_q) P_t = f(μ_r − μ_t) P_r Z P_t`. -/
theorem proj_sandwich_sum_blocks' (μ : Fin d → ℝ) (P : Fin d → Matrix (Fin d) (Fin d) ℂ)
    (hmul : ∀ p q, P p * P q = if p = q then P p else 0) (f : ℝ → ℂ) (Z : Matrix (Fin d) (Fin d) ℂ) (r t : Fin d) :
    P r * (∑ p, ∑ q, f (μ p - μ q) • (P p * Z * P q)) * P t = f (μ r - μ t) • (P r * Z * P t) := by
  have e : ∀ p q, P r * (P p * Z * P q) * P t = if q = t then (if r = p then P r * Z * P t else 0) else 0 :=
    fun p q ↦ by
      rw [show P r * (P p * Z * P q) * P t = P r * P p * Z * (P q * P t) by simp only [Matrix.mul_assoc], hmul,
        hmul]
      split_ifs <;> simp_all
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- **The double commutator on a diagonal block** (`lem:diag`): for `K = Σ μ_q P_q` with an orthogonal resolution,
`tr (P_p [A, [A, K]]) = 2 Σ_q (μ_p − μ_q) tr (P_p A P_q A)`. -/
theorem trace_proj_double_comm {K : Matrix (Fin d) (Fin d) ℂ} (μ : Fin d → ℝ) (P : Fin d → Matrix (Fin d) (Fin d) ℂ)
    (hdec : K = ∑ p, ((μ p : ℝ) : ℂ) • P p) (hmul : ∀ p q, P p * P q = if p = q then P p else 0)
    (hsum : ∑ p, P p = 1) (A : Matrix (Fin d) (Fin d) ℂ) (p : Fin d) :
    (P p * (A * (A * K - K * A) - (A * K - K * A) * A)).trace =
      2 * ∑ q, ((μ p - μ q : ℝ) : ℂ) * (P p * A * P q * A).trace := by
  set R : Killing.Resolution (Fin d) (Fin d) := ⟨μ, P, hmul, hsum⟩
  have hKP : K * P p = ((μ p : ℝ) : ℂ) • P p := by rw [hdec]; exact R.H_mul_P p
  have hPK : P p * K = ((μ p : ℝ) : ℂ) • P p := by rw [hdec]; exact R.P_mul_H p
  have hPAKA : (P p * A * K * A).trace = ∑ q, ((μ q : ℝ) : ℂ) * (P p * A * P q * A).trace := by
    rw [hdec, Matrix.mul_sum, Finset.sum_mul, Matrix.trace_sum]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hPAA : (P p * A * A).trace = ∑ q, (P p * A * P q * A).trace := by
    rw [show P p * A * A = P p * A * (∑ q, P q) * A by rw [hsum, Matrix.mul_one], Matrix.mul_sum, Finset.sum_mul,
      Matrix.trace_sum]
  have t1 : (P p * A * A * K).trace = ((μ p : ℝ) : ℂ) * (P p * A * A).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hKP, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul]
  have t3 : (P p * K * A * A).trace = ((μ p : ℝ) : ℂ) * (P p * A * A).trace := by
    rw [hPK, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have e : P p * (A * (A * K - K * A) - (A * K - K * A) * A) =
      P p * A * A * K - 2 • (P p * A * K * A) + P p * K * A * A := by noncomm_ring
  rw [e, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, t1, t3, hPAKA, hPAA, nsmul_eq_mul]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  push_cast
  ring

/-- **The double commutator of `lem:diag` for the frame:** with `x_{pq} = φ'(λ_p − λ_q)` (at `φ(s)`),
`tr (P_p [A, [A, H_φ]]) = 2 Σ_q x_{pq} 𝒩(x_{pq})² tr (P_p H_φ' P_q H_φ')`; the function is `x² 𝒩(x)²`. -/
theorem frameA_double_comm {H : ℝ → Matrix (Fin d) (Fin d) ℂ} {S : SimpleSpectrum H} {φ χ : ℝ → ℝ} {w : ℝ}
    (h : DriftHyp H S φ χ w) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (p : Fin d) :
    (S.P p (φ s) * (frameA H φ s * (frameA H φ s * Hphi H φ s - Hphi H φ s * frameA H φ s) -
        (frameA H φ s * Hphi H φ s - Hphi H φ s * frameA H φ s) * frameA H φ s)).trace =
      2 * ∑ q, ((deriv φ s * (S.lam p (φ s) - S.lam q (φ s)) : ℝ) : ℂ) *
        ((frameMult (deriv φ s * (S.lam p (φ s) - S.lam q (φ s))) ^ 2 : ℝ) : ℂ) *
        (S.P p (φ s) * deriv (Hphi H φ) s * S.P q (φ s) * deriv (Hphi H φ) s).trace := by
  have hφs := h.flat.mapsTo hs
  have hP : ∀ a, S.P a (φ s) * S.P a (φ s) = S.P a (φ s) := fun a ↦ by rw [S.mul_proj _ hφs, if_pos rfl]
  rw [trace_proj_double_comm (fun a ↦ deriv φ s * S.lam a (φ s)) (fun a ↦ S.P a (φ s)) (S.res_scale_H hφs).symm
    (S.mul_proj _ hφs) (S.sum_proj _ hφs)]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← trace_sandwich_mul_sandwich (hP p) (hP q), proj_frameA_proj h hs, proj_frameA_proj h hs, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, trace_sandwich_mul_sandwich (hP p) (hP q), smul_eq_mul,
    smul_eq_mul, frameMult_mul_sub_comm _ (S.lam q (φ s))]
  push_cast
  ring

/-- **The frame-derivative term of `lem:diag`, algebraic part:** for `q ≠ p` (all at `φ(s)`, `x_{pq} = φ'(λ_p − λ_q)`),
`tr ((P_q H' P_p + P_p H' P_q) A) = 2 φ'² 𝒩(x_{pq}) tr (P_p H' P_q H')`; with `SimpleSpectrum.trace_derivP_mul` this
gives the function `−2𝒩`. -/
theorem frameA_trace_offdiag {H : ℝ → Matrix (Fin d) (Fin d) ℂ} {S : SimpleSpectrum H} {φ χ : ℝ → ℝ} {w : ℝ}
    (h : DriftHyp H S φ χ w) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {p q : Fin d} (hqp : q ≠ p) :
    ((S.P q (φ s) * deriv H (φ s) * S.P p (φ s) + S.P p (φ s) * deriv H (φ s) * S.P q (φ s)) * frameA H φ s).trace =
      2 * ((deriv φ s ^ 2 * frameMult (deriv φ s * (S.lam p (φ s) - S.lam q (φ s))) : ℝ) : ℂ) *
        (S.P p (φ s) * deriv H (φ s) * S.P q (φ s) * deriv H (φ s)).trace := by
  have hφs := h.flat.mapsTo hs
  have hd1 := contDiff_infty_iff_deriv.mp h.flat.smooth
  have hd2 := contDiff_infty_iff_deriv.mp hd1.2
  have hH1 : Differentiable ℝ H := (contDiff_infty_iff_deriv.mp h.smooth).1
  have hP : ∀ a, S.P a (φ s) * S.P a (φ s) = S.P a (φ s) := fun a ↦ by rw [S.mul_proj _ hφs, if_pos rfl]
  rw [Matrix.add_mul, Matrix.trace_add, ← trace_sandwich_mul_sandwich (hP q) (hP p),
    ← trace_sandwich_mul_sandwich (hP p) (hP q), proj_frameA_proj h hs, proj_frameA_proj h hs,
    S.proj_derivHphi_proj hH1 hd1.1 hd2.1 hφs hqp.symm, S.proj_derivHphi_proj hH1 hd1.1 hd2.1 hφs hqp]
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [Matrix.trace_mul_comm (S.P q (φ s) * deriv H (φ s) * S.P p (φ s)), trace_sandwich_mul_sandwich (hP p) (hP q),
    frameMult_mul_sub_comm _ (S.lam q (φ s))]
  push_cast
  ring

/-- **The double-commutator term of `lem:diag` in the paper's form:**
`½ tr (P_p [A, [A, H_φ]]) = Σ_q φ'⁵ (λ_p − λ_q) 𝒩(x_{pq})² tr (P_p H' P_q H')` (all at `φ(s)`); the function of
`x_{pq}` is `x² 𝒩(x)²`. -/
theorem frameA_double_comm_H {H : ℝ → Matrix (Fin d) (Fin d) ℂ} {S : SimpleSpectrum H} {φ χ : ℝ → ℝ} {w : ℝ}
    (h : DriftHyp H S φ χ w) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (p : Fin d) :
    1 / 2 * (S.P p (φ s) * (frameA H φ s * (frameA H φ s * Hphi H φ s - Hphi H φ s * frameA H φ s) -
        (frameA H φ s * Hphi H φ s - Hphi H φ s * frameA H φ s) * frameA H φ s)).trace =
      ∑ q, ((deriv φ s ^ 5 * (S.lam p (φ s) - S.lam q (φ s)) *
          frameMult (deriv φ s * (S.lam p (φ s) - S.lam q (φ s))) ^ 2 : ℝ) : ℂ) *
        (S.P p (φ s) * deriv H (φ s) * S.P q (φ s) * deriv H (φ s)).trace := by
  have hφs := h.flat.mapsTo hs
  have hd1 := contDiff_infty_iff_deriv.mp h.flat.smooth
  have hd2 := contDiff_infty_iff_deriv.mp hd1.2
  have hH1 : Differentiable ℝ H := (contDiff_infty_iff_deriv.mp h.smooth).1
  have hP : ∀ a, S.P a (φ s) * S.P a (φ s) = S.P a (φ s) := fun a ↦ by rw [S.mul_proj _ hφs, if_pos rfl]
  rw [frameA_double_comm h hs p, ← mul_assoc, one_div, inv_mul_cancel₀ two_ne_zero, one_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hqp : q = p
  · subst hqp; simp
  rw [← trace_sandwich_mul_sandwich (hP p) (hP q), S.proj_derivHphi_proj hH1 hd1.1 hd2.1 hφs (Ne.symm hqp),
    S.proj_derivHphi_proj hH1 hd1.1 hd2.1 hφs hqp, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_smul, trace_sandwich_mul_sandwich (hP p) (hP q), smul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- The frame generator `A = 𝒩(ad_{H_φ}) H_φ'` is `C¹` on `[0, 1]` (the library's `contDiffOn_frameOp`, with the
uniform width `w · max φ' < 2π`). -/
theorem frameA_contDiffOn [NeZero d] {H : ℝ → Matrix (Fin d) (Fin d) ℂ} {S : SimpleSpectrum H} {φ χ : ℝ → ℝ} {w : ℝ}
    (h : DriftHyp H S φ χ w) : ContDiffOn ℝ 1 (frameA H φ) (Icc 0 1) := by
  have hd1 := contDiff_infty_iff_deriv.mp h.flat.smooth
  have hHφ : ContDiff ℝ ∞ (Hphi H φ) := by
    have : Hphi H φ = fun s ↦ ((deriv φ s : ℝ) : ℂ) • H (φ s) := rfl
    rw [this]; exact (Complex.ofRealCLM.contDiff.comp hd1.2).smul (h.smooth.comp h.flat.smooth)
  have hHφ' : ContDiff ℝ ∞ (deriv (Hphi H φ)) := (contDiff_infty_iff_deriv.mp hHφ).2
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le_one' ℝ))
    h.flat.continuous_deriv.continuousOn
  have hwM : w * deriv φ s₀ < 2 * π := h.flat.width s₀ hs₀
  have hw0 : 0 ≤ w := le_trans (abs_nonneg _) (h.width 0 ⟨le_rfl, zero_le_one⟩ 0 0)
  refine UnitaryProducts.PaperProof.contDiffOn_frameOp (w := w * deriv φ s₀) hwM (fun s _ ↦ isHermitian_Hphi h.herm φ s) ?_
    (hHφ.of_le (by simp)).contDiffOn (hHφ'.of_le (by simp)).contDiffOn
  intro s hs i j
  have hφs := h.flat.mapsTo hs
  have hev := exists_eigenvalue_eq_of_decomp (isHermitian_Hphi h.herm φ s) (fun p ↦ deriv φ s * S.lam p (φ s)) _
    (S.res_scale_H hφs).symm (S.mul_proj _ hφs) (S.sum_proj _ hφs)
  obtain ⟨p, hp⟩ := hev i
  obtain ⟨q, hq⟩ := hev j
  have h0 := h.flat.deriv_nonneg s hs
  have hsm : deriv φ s ≤ deriv φ s₀ := hmax hs
  rw [hp, hq, ← mul_sub, abs_mul, abs_of_nonneg h0]
  calc deriv φ s * |S.lam p (φ s) - S.lam q (φ s)| ≤ deriv φ s * w :=
        mul_le_mul_of_nonneg_left (h.width _ hφs p q) h0
    _ ≤ deriv φ s₀ * w := mul_le_mul_of_nonneg_right hsm hw0
    _ = w * deriv φ s₀ := mul_comm _ _

/-- `A` vanishes at both ends (`H_φ' = φ'' H∘φ + φ'² H'∘φ = 0` there). -/
theorem frameA_eq_zero_of_flat {H : ℝ → Matrix (Fin d) (Fin d) ℂ} {S : SimpleSpectrum H} {φ χ : ℝ → ℝ} {w : ℝ}
    (h : DriftHyp H S φ χ w) {s : ℝ} (hφ1 : deriv φ s = 0) (hφ2 : deriv (deriv φ) s = 0) : frameA H φ s = 0 := by
  have hd1 := contDiff_infty_iff_deriv.mp h.flat.smooth
  have hd2 := contDiff_infty_iff_deriv.mp hd1.2
  have hH1 : Differentiable ℝ H := (contDiff_infty_iff_deriv.mp h.smooth).1
  have hHphi : Hphi H φ = fun s ↦ deriv φ s • H (φ s) :=
    funext fun s ↦ (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm
  have hD : HasDerivAt (fun s ↦ deriv φ s • H (φ s))
      (deriv φ s • (deriv φ s • deriv H (φ s)) + deriv (deriv φ) s • H (φ s)) s :=
    (hd2.1 s).hasDerivAt.smul ((hH1 (φ s)).hasDerivAt.scomp s (hd1.1 s).hasDerivAt)
  have hd : deriv (Hphi H φ) s = 0 := by
    rw [hHphi, hD.deriv, hφ1, hφ2]
    simp
  have h0 := frameOp_sub (Hphi H φ s) 0 0
  rw [sub_self, sub_self] at h0
  rw [frameA, hd, h0]

/-- **The frame-derivative term of `lem:diag`, integration by parts:** as `A = 0` at both ends,
`∫ tr (P_p(φ) A') = −∫ φ' tr (P_p'(φ) A)` (derivatives within `[0, 1]`). -/
theorem integral_trace_proj_derivFrameA [NeZero d] {H : ℝ → Matrix (Fin d) (Fin d) ℂ} {S : SimpleSpectrum H}
    {φ χ : ℝ → ℝ} {w : ℝ} (h : DriftHyp H S φ χ w) (p : Fin d) :
    ∫ s in (0 : ℝ)..1, (S.P p (φ s) * derivWithin (frameA H φ) (Icc 0 1) s).trace.re =
      -∫ s in (0 : ℝ)..1, (deriv φ s • derivWithin (S.P p) (Icc 0 1) (φ s) * frameA H φ s).trace.re := by
  set I := Icc (0 : ℝ) 1 with hI
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc zero_lt_one
  have hmap := h.flat.mapsTo
  have hd1 := contDiff_infty_iff_deriv.mp h.flat.smooth
  have hA := frameA_contDiffOn h
  have hAd : DifferentiableOn ℝ (frameA H φ) I := hA.differentiableOn one_ne_zero
  have hAc : ContinuousOn (derivWithin (frameA H φ) I) I := hA.continuousOn_derivWithin hu le_rfl
  obtain ⟨hP0, hP1'⟩ := (contDiffOn_infty_iff_derivWithin hu).1 (S.P_contDiff p)
  have hφc : ContinuousOn φ I := hd1.1.continuous.continuousOn
  set a : ℝ → ℝ := fun s ↦ (deriv φ s • derivWithin (S.P p) I (φ s) * frameA H φ s).trace.re with ha
  set b : ℝ → ℝ := fun s ↦ (S.P p (φ s) * derivWithin (frameA H φ) I s).trace.re with hb
  set G : ℝ → ℝ := fun s ↦ trRe d (S.P p (φ s) * frameA H φ s) with hG
  have hGd : ∀ t ∈ I, HasDerivWithinAt G (a t + b t) I t := by
    intro t ht
    have hPφ : HasDerivWithinAt (fun s ↦ S.P p (φ s)) (deriv φ t • derivWithin (S.P p) I (φ t)) I t :=
      (hP0 _ (hmap ht)).hasDerivWithinAt.scomp t (hd1.1 t).hasDerivAt.hasDerivWithinAt hmap
    have hM := hPφ.mul (hAd t ht).hasDerivWithinAt
    have := (trRe d).hasFDerivAt.comp_hasDerivWithinAt t hM
    simpa [ha, hb, hG, trRe_apply, Matrix.trace_add] using this
  have hca : ContinuousOn a I :=
    (trRe d).continuous.comp_continuousOn
      (((hd1.2.continuous.continuousOn).smul (hP1'.continuousOn.comp hφc hmap)).mul hA.continuousOn)
  have hcb : ContinuousOn b I :=
    (trRe d).continuous.comp_continuousOn ((hP0.continuousOn.comp hφc hmap).mul hAc)
  have hui : Set.uIcc (0 : ℝ) 1 = I := Set.uIcc_of_le zero_le_one
  have ia : IntervalIntegrable a MeasureTheory.volume 0 1 := ContinuousOn.intervalIntegrable (by rw [hui]; exact hca)
  have ib : IntervalIntegrable b MeasureTheory.volume 0 1 := ContinuousOn.intervalIntegrable (by rw [hui]; exact hcb)
  have hFTC : ∫ s in (0 : ℝ)..1, (a s + b s) = G 1 - G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (fun t ht ↦ (hGd t ht).continuousWithinAt)
      (fun t ht ↦ (hGd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)) (ia.add ib)
  have hG0 : G 1 - G 0 = 0 := by
    simp [hG, frameA_eq_zero_of_flat h h.flat.deriv_one h.flat.deriv2_one,
      frameA_eq_zero_of_flat h h.flat.deriv_zero h.flat.deriv2_zero]
  rw [intervalIntegral.integral_add ia ib, hG0] at hFTC
  change ∫ s in (0 : ℝ)..1, b s = -∫ s in (0 : ℝ)..1, a s
  linarith

/-- **`lem:diag`, the frame-derivative term:** `∫ (A')_{pp} = −2 ∫ φ'³ Σ_{q ≠ p} 𝒩(x_{pq}) |H'_{pq}|²/(λ_p − λ_q)` (all at
`φ(s)`); the function of `x_{pq}` contributed by this term is `−2𝒩(x)`. -/
theorem diag_frame_derivative_term [NeZero d] {H : ℝ → Matrix (Fin d) (Fin d) ℂ} {S : SimpleSpectrum H}
    {φ χ : ℝ → ℝ} {w : ℝ} (h : DriftHyp H S φ χ w) (p : Fin d) :
    ∫ s in (0 : ℝ)..1, (S.P p (φ s) * derivWithin (frameA H φ) (Icc 0 1) s).trace.re =
      -2 * ∫ s in (0 : ℝ)..1, deriv φ s ^ 3 * ∑ q ∈ Finset.univ.erase p,
        frameMult (deriv φ s * (S.lam p (φ s) - S.lam q (φ s))) *
          (S.P p (φ s) * deriv H (φ s) * S.P q (φ s) * deriv H (φ s)).trace.re / (S.lam p (φ s) - S.lam q (φ s)) := by
  have hH1 : Differentiable ℝ H := (contDiff_infty_iff_deriv.mp h.smooth).1
  rw [integral_trace_proj_derivFrameA h p, neg_mul, neg_inj, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hs' : s ∈ Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one] at hs
  rw [Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul,
    S.trace_derivP_mul hH1 p (h.flat.mapsTo hs') (frameA H φ s), Complex.re_sum, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [Complex.smul_re, smul_eq_mul, frameA_trace_offdiag h hs' (Finset.ne_of_mem_erase hq)]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, sub_zero, mul_zero, add_zero]
  ring

end RoundedClocksExt
