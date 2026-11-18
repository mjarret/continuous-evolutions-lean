/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersGevrey
public import RoundedClocksExt.AllOrdersSchwarz
public import RoundedClocksExt.AllOrdersIntervalAnalytic
public import RoundedClocksExt.AllOrdersSchrodinger
public import RoundedClocksExt.AllOrdersReparam

/-!
# Optimal truncation of the corrected Hamiltonian: the one-cell estimate

For `H` analytic near `[0,1]` (hypotheses of Theorem `exp` of `analysis/higher-order/allorders.tex`), the
truncated corrected Hamiltonian `H_K = H + Σ_{n ≤ K} εⁿ Φₙ` (`Φ = PhiOn (Icc 0 1) H`, Definition 1) has the
one-cell error

  `‖P(½) - e^{-iH(s)}‖ ≤ C (Kε/c)^{K+1}`   for `ε ≤ c/K`        (`opt_cell`),

with `c, C` depending only on `ρ, h, w'`; at the optimal order `K = ⌊c/(eε)⌋` this is `≤ C e^{-c/(eε)}`
(`opt_cell_exp`): the truncated series `Σ T^{-n}Φₙ` itself (not only the resummation `H_*` of Theorem `exp`)
has an exponentially small cell error at optimal truncation.

Proof. At fixed `s`, the interaction-picture cell defect `f(ε) = U_ε(½) - 1` of the generator
`e^{iτH(s)}(H(s+ετ) - H(s) + Σ_{n≤K} εⁿ Φₙ(s+ετ))e^{-iτH(s)}` (`optGen`) is holomorphic in complex `ε`,
`|ε| < R = cst/K`, where the Gevrey bound `‖Φₙ(z)‖ ≤ n! Y (2/(xρ))ⁿ` (`PhiC_gevrey`, `gevNu_geom`) makes
`Σ_{n ≤ K} |ε|ⁿ ‖Φₙ‖ ≤ Y`; so `‖f‖ ≤ e^V - 1` there. Theorem `all` (Lemma `cell`, `one_cell_interaction_on'`)
gives `‖f(ε)‖ = O(ε^{K+1})` for small real `ε > 0`, and the Schwarz lemma for vanishing to order `K + 1`
(`norm_le_of_vanishing_order`) gives `‖f(ε)‖ ≤ (e^V - 1)(ε/r)^{K+1}`, `r = R/2`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix Filter Metric
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}

/-- The interaction-picture generator of the truncated corrected Hamiltonian at the sample `s`, for complex
`ε`: `e^{iτH(s)} (H(s+ετ) - H(s) + Σ_{n=1}^{K} εⁿ Φₙ(s+ετ)) e^{-iτH(s)}`. -/
def optGen (H : ℂ → Matrix (Fin d) (Fin d) ℂ) (K : ℕ) (s : ℝ) (ε : ℂ) (τ : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  conjH (H s) (H ((s : ℂ) + ε * τ) - H s +
    ∑ n ∈ Finset.Icc 1 K, ε ^ n • PhiC H n ((s : ℂ) + ε * τ)) τ

section Cell

variable {ρ h w' : ℝ} {H : ℂ → Matrix (Fin d) (Fin d) ℂ}

theorem isHermitian_of_sym (hHsym : ∀ z ∈ stripDom ρ, star (H (starRingEnd ℂ z)) = H z) {t : ℝ}
    (ht : (t : ℂ) ∈ stripDom ρ) : (H t).IsHermitian := by
  have := hHsym _ ht
  rw [Complex.conj_ofReal] at this
  exact this

/-- The path `s + ετ` stays in `D(ρ)` (with margin) for `s ∈ [0,1]`, `|ε| < R`, `|τ| ≤ ½`. -/
theorem add_mul_mem_stripDom' {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {ε : ℂ} {R : ℝ} (hε : ‖ε‖ < R)
    {τ : ℝ} (hτ : τ ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    infDist ((s : ℂ) + ε * τ) unitSegment < R / 2 + 0 ∧ ‖ε * τ‖ ≤ ‖ε‖ / 2 := by
  have hτ' : |τ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hτ.1], hτ.2⟩
  have h1 : ‖ε * τ‖ ≤ ‖ε‖ / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [norm_nonneg ε]
  refine ⟨?_, h1⟩
  have h2 : infDist ((s : ℂ) + ε * τ) unitSegment ≤ infDist (s : ℂ) unitSegment +
      dist ((s : ℂ) + ε * τ) s := infDist_le_infDist_add_dist
  rw [infDist_zero_of_mem (show (s : ℂ) ∈ unitSegment from mem_image_of_mem _ hs), zero_add,
    dist_eq_norm, add_sub_cancel_left] at h2
  have : ‖ε‖ / 2 < R / 2 := by linarith
  linarith

/-- On real `ε` with the cell in `[0,1]`, `optGen` is the interaction generator `interGen` of the
truncated corrected Hamiltonian `corrGen` with the corrections `PhiOn (Icc 0 1)`. -/
theorem optGen_eq_interGen [NeZero d] (hρ : 0 < ρ) (hh : 0 ≤ h) (hw'0 : 0 ≤ w') (hw' : w' < 2 * π)
    (hHan : DifferentiableOn ℂ H (stripDom ρ))
    (hHsym : ∀ z ∈ stripDom ρ, star (H (starRingEnd ℂ z)) = H z)
    (hH' : ∀ z ∈ stripDom ρ, ‖deriv H z‖ ≤ h) (hwidth : ∀ z ∈ stripDom ρ, ‖adL (H z)‖ ≤ w')
    (K : ℕ) {s e τ : ℝ} (hcell : s + e * τ ∈ Icc (0 : ℝ) 1) :
    optGen H K s e τ =
      interGen (fun t : ℝ ↦ H t) (PhiOn (Icc 0 1) (fun t : ℝ ↦ H t)) K e s τ := by
  have hid := PhiOn_eq_PhiC hρ hh hw'0 hw' hHan hHsym hH' hwidth
  unfold optGen interGen corrGen
  congr 1
  have hpt : ((s : ℂ) + (e : ℂ) * (τ : ℂ)) = ((s + e * τ : ℝ) : ℂ) := by push_cast; ring
  rw [hpt]
  have hsum : ∑ n ∈ Finset.Icc 1 K, (e : ℂ) ^ n • PhiC H n ((s + e * τ : ℝ) : ℂ) =
      ∑ n ∈ Finset.Icc 1 K, (e ^ n) • PhiOn (Icc 0 1) (fun t : ℝ ↦ H t) n (s + e * τ) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have h0 := hid n 0 (s + e * τ) hcell
    rw [iteratedDerivWithin_zero, iteratedDeriv_zero] at h0
    rw [h0, ← Complex.ofReal_pow, Complex.coe_smul]
  rw [hsum]
  abel

/-- `optGen` is continuous in `τ` on the cell for `|ε| < R ≤ ρ`. -/
theorem continuousOn_optGen [NeZero d] (hρ : 0 < ρ) (hh : 0 ≤ h) (hw'0 : 0 ≤ w') (hw' : w' < 2 * π)
    (hHan : DifferentiableOn ℂ H (stripDom ρ))
    (hHsym : ∀ z ∈ stripDom ρ, star (H (starRingEnd ℂ z)) = H z)
    (hH' : ∀ z ∈ stripDom ρ, ‖deriv H z‖ ≤ h) (hwidth : ∀ z ∈ stripDom ρ, ‖adL (H z)‖ ≤ w')
    (K : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {R : ℝ} (hR : R ≤ ρ) {ε : ℂ} (hε : ‖ε‖ < R) :
    ContinuousOn (optGen H K s ε) (Icc (-1 / 2 : ℝ) (1 / 2)) := by
  have hG := PhiC_gevrey hρ hh hw'0 hw' hHan hHsym hH' hwidth
  have hpath : Continuous fun τ : ℝ ↦ (s : ℂ) + ε * τ := by fun_prop
  have hmaps : MapsTo (fun τ : ℝ ↦ (s : ℂ) + ε * τ) (Icc (-1 / 2 : ℝ) (1 / 2)) (stripDom ρ) :=
    fun τ hτ ↦ by
      have := (add_mul_mem_stripDom' hs hε hτ).1
      rw [mem_stripDom]; linarith
  have hY : ContinuousOn (fun τ : ℝ ↦ H ((s : ℂ) + ε * τ) - H s +
      ∑ n ∈ Finset.Icc 1 K, ε ^ n • PhiC H n ((s : ℂ) + ε * τ)) (Icc (-1 / 2 : ℝ) (1 / 2)) := by
    refine ((hHan.continuousOn.comp hpath.continuousOn hmaps).sub continuousOn_const).add ?_
    exact continuousOn_finset_sum _ fun n _ ↦
      ((hG n).1.continuousOn.comp hpath.continuousOn hmaps).const_smul _
  unfold optGen conjH
  exact (((continuous_evol' _).comp continuous_neg).continuousOn.mul hY).mul
    (continuous_evol' _).continuousOn

/-- `optGen` is holomorphic in `ε` on `|ε| < R ≤ ρ`. -/
theorem differentiableOn_optGen [NeZero d] (hρ : 0 < ρ) (hh : 0 ≤ h) (hw'0 : 0 ≤ w')
    (hw' : w' < 2 * π) (hHan : DifferentiableOn ℂ H (stripDom ρ))
    (hHsym : ∀ z ∈ stripDom ρ, star (H (starRingEnd ℂ z)) = H z)
    (hH' : ∀ z ∈ stripDom ρ, ‖deriv H z‖ ≤ h) (hwidth : ∀ z ∈ stripDom ρ, ‖adL (H z)‖ ≤ w')
    (K : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {R : ℝ} (hR : R ≤ ρ) {τ : ℝ}
    (hτ : τ ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    DifferentiableOn ℂ (fun ε ↦ optGen H K s ε τ) (ball 0 R) := by
  have hG := PhiC_gevrey hρ hh hw'0 hw' hHan hHsym hH' hwidth
  have hpath : Differentiable ℂ fun ε : ℂ ↦ (s : ℂ) + ε * τ := by fun_prop
  have hmaps : MapsTo (fun ε : ℂ ↦ (s : ℂ) + ε * τ) (ball 0 R) (stripDom ρ) := fun ε hε ↦ by
    have := (add_mul_mem_stripDom' hs (mem_ball_zero_iff.mp hε) hτ).1
    rw [mem_stripDom]; linarith
  have hY : DifferentiableOn ℂ (fun ε : ℂ ↦ H ((s : ℂ) + ε * τ) - H s +
      ∑ n ∈ Finset.Icc 1 K, ε ^ n • PhiC H n ((s : ℂ) + ε * τ)) (ball 0 R) := by
    refine ((hHan.comp hpath.differentiableOn hmaps).sub (differentiableOn_const _)).add ?_
    exact DifferentiableOn.fun_sum fun n _ ↦
      ((differentiableOn_id.pow n).smul ((hG n).1.comp hpath.differentiableOn hmaps))
  unfold optGen conjH
  exact ((differentiableOn_const _).mul hY).mul (differentiableOn_const _)

/-- **Real samples:** every Schrödinger cell propagator `P` of `τ ↦ H_K(s + eτ)` (`corrGen`, `Φ = PhiOn`) has
`‖P(½) - e^{-iH(s)}‖ = ‖U_e(½) - 1‖` with `U_e = cellProp (optGen H K s e)`. -/
theorem norm_cellProp_sub_evol_eq_optGen [NeZero d] (hρ : 0 < ρ) (hh : 0 ≤ h) (hw'0 : 0 ≤ w')
    (hw' : w' < 2 * π) (hHan : DifferentiableOn ℂ H (stripDom ρ))
    (hHsym : ∀ z ∈ stripDom ρ, star (H (starRingEnd ℂ z)) = H z)
    (hH' : ∀ z ∈ stripDom ρ, ‖deriv H z‖ ≤ h) (hwidth : ∀ z ∈ stripDom ρ, ‖adL (H z)‖ ≤ w')
    (K : ℕ) {s e : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (he0 : 0 ≤ e) (he : e < ρ)
    (hcell : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), s + e * τ ∈ Icc (0 : ℝ) 1)
    {P : ℝ → Matrix (Fin d) (Fin d) ℂ} (hPc : ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2)))
    (hP0 : P (-1 / 2) = 1)
    (hP : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt P (-I • (corrGen (fun t : ℝ ↦ H t)
      (PhiOn (Icc 0 1) (fun t : ℝ ↦ H t)) K e (s + e * τ) * P τ)) τ) :
    ‖P (1 / 2) - evol (H s) 1‖ = ‖cellProp (optGen H K s e) (1 / 2) - 1‖ := by
  have hHs : (H s).IsHermitian := isHermitian_of_sym hHsym (ofReal_mem_stripDom hρ hs)
  have heR : ‖(e : ℂ)‖ < ρ := by rw [Complex.norm_real, Real.norm_of_nonneg he0]; exact he
  have hKc := continuousOn_optGen hρ hh hw'0 hw' hHan hHsym hH' hwidth K hs le_rfl heR
  have hU := cellProp_unique hKc (continuousOn_interPict _ hPc) (interPict_start _ hP0)
    (fun τ hτ ↦ by
      have h1 := hasDerivAt_interPict (G := H s)
        (K := fun τ ↦ corrGen (fun t : ℝ ↦ H t) (PhiOn (Icc 0 1) (fun t : ℝ ↦ H t)) K e (s + e * τ))
        (hP τ hτ)
      have h2 := optGen_eq_interGen hρ hh hw'0 hw' hHan hHsym hH' hwidth K
        (hcell τ (Ioo_subset_Icc_self hτ))
      rw [h2]
      exact h1) (1 / 2) (by norm_num)
  rw [cellProp_sub_evol, norm_evol_mul_mul_evol hHs hHs, hU]

/-- **Lemma `cell` for `optGen`:** for fixed `H` and `K`, `‖U_e(½) - 1‖ = O(e^{K+1})` on real samples. -/
theorem optGen_real_bigO [NeZero d] (hρ : 0 < ρ) (hh : 0 ≤ h) (hw'0 : 0 ≤ w') (hw' : w' < 2 * π)
    (hHan : DifferentiableOn ℂ H (stripDom ρ))
    (hHsym : ∀ z ∈ stripDom ρ, star (H (starRingEnd ℂ z)) = H z)
    (hH' : ∀ z ∈ stripDom ρ, ‖deriv H z‖ ≤ h) (hwidth : ∀ z ∈ stripDom ρ, ‖adL (H z)‖ ≤ w')
    (K : ℕ) : ∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ e : ℝ, 0 ≤ e → e ≤ 1 / 2 → e < ρ →
      (∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), s + e * τ ∈ Icc (0 : ℝ) 1) →
      ‖cellProp (optGen H K s e) (1 / 2) - 1‖ ≤ C * e ^ (K + 1) := by
  set Hr : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t ↦ H t with hHrdef
  have hHr : ∀ t ∈ Icc (0 : ℝ) 1, (Hr t).IsHermitian := fun t ht ↦
    isHermitian_of_sym hHsym (ofReal_mem_stripDom hρ ht)
  have hwr : ∀ t (ht : t ∈ Icc (0 : ℝ) 1) p q,
      |(hHr t ht).eigenvalues p - (hHr t ht).eigenvalues q| ≤ w' := fun t ht p q ↦
    (abs_eigenvalues_sub_le_norm_adL (hHr t ht) p q).trans (hwidth _ (ofReal_mem_stripDom hρ ht))
  have hsm : ContDiffOn ℝ ∞ Hr (Icc 0 1) := by
    have h1 : ContDiffOn ℂ ∞ H (stripDom ρ) := hHan.contDiffOn (isOpen_stripDom ρ)
    exact (h1.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff.contDiffOn
      (fun t ht ↦ ofReal_mem_stripDom hρ ht)
  obtain ⟨C, hC⟩ := one_cell_uniform_on Hr hHr hw' hwr hsm K
  refine ⟨C, fun s hs e he0 he1 heρ hcell ↦ ?_⟩
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hΦsm := contDiffOn_PhiOn hD Hr hHr hw' hwr hsm
  have hgc : ContinuousOn (fun τ ↦ corrGen Hr (PhiOn (Icc 0 1) Hr) K e (s + e * τ))
      (Icc (-1 / 2 : ℝ) (1 / 2)) :=
    (continuousOn_corrGen hsm hΦsm K e).comp (by fun_prop) (fun τ hτ ↦ hcell τ hτ)
  have h := hC s hs e he0 he1 hcell _ (continuousOn_cellProp hgc) (cellProp_start _)
    (fun τ hτ ↦ hasDerivAt_cellProp hgc hτ)
  rwa [norm_cellProp_sub_evol_eq_optGen hρ hh hw'0 hw' hHan hHsym hH' hwidth K hs he0 heρ hcell
    (continuousOn_cellProp hgc) (cellProp_start _) (fun τ hτ ↦ hasDerivAt_cellProp hgc hτ)] at h

/-- **The generator bound on the complex `ε`-disk** `|ε| < xρ/(4K)`: `‖optGen‖ ≤ hρ + Y`, from the Gevrey
bound `‖Φₙ(z)‖ δ(z)ⁿ ≤ n! νₙ`, `νₙ xⁿ ≤ Y`. -/
theorem norm_optGen_le [NeZero d] (hρ : 0 < ρ) (hh : 0 ≤ h) (hw'0 : 0 ≤ w') (hw' : w' < 2 * π)
    (hHan : DifferentiableOn ℂ H (stripDom ρ))
    (hHsym : ∀ z ∈ stripDom ρ, star (H (starRingEnd ℂ z)) = H z)
    (hH' : ∀ z ∈ stripDom ρ, ‖deriv H z‖ ≤ h) (hwidth : ∀ z ∈ stripDom ρ, ‖adL (H z)‖ ≤ w')
    {Y x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1)
    (hνx : ∀ n, gevNu (Real.exp (ρ * h)) (ρ * h) (khatScalar w') n * x ^ n ≤ Y)
    {K : ℕ} (hK : 1 ≤ K) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {ε : ℂ}
    (hε : ‖ε‖ < x * ρ / (4 * K)) {σ : ℝ} (hσ : σ ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    ‖optGen H K s ε σ‖ ≤ h * ρ + Y := by
  have hG := PhiC_gevrey hρ hh hw'0 hw' hHan hHsym hH' hwidth
  have hHs : (H s).IsHermitian := isHermitian_of_sym hHsym (ofReal_mem_stripDom hρ hs)
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  set R := x * ρ / (4 * K) with hRdef
  have hR0 : 0 < R := by positivity
  have hRρ : R ≤ ρ / 4 := by
    rw [hRdef, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  set z : ℂ := (s : ℂ) + ε * σ with hzdef
  have hpath := add_mul_mem_stripDom' hs hε hσ
  have hzs : ‖z - s‖ ≤ ‖ε‖ / 2 := by rw [hzdef, add_sub_cancel_left]; exact hpath.2
  have hz : z ∈ stripDom ρ := by rw [mem_stripDom]; linarith [hpath.1]
  have hδ : ρ / 2 ≤ nagDist ρ z := by
    have : nagDist ρ z = ρ - infDist z unitSegment := rfl
    linarith [hpath.1]
  have hY0 : 0 ≤ Y := (mul_nonneg (gevNu_nonneg (Real.exp_pos _).le (mul_nonneg hρ.le hh)
    (zero_le_one.trans (one_le_khatScalar hw'0 hw')) 0) (pow_nonneg hx.le 0)).trans (hνx 0)
  unfold optGen
  rw [norm_conjH hHs]
  -- the `H` part, by the mean value inequality on the ball `B(s, ρ) ⊆ D(ρ)`
  have hball : ball (s : ℂ) ρ ⊆ stripDom ρ := by
    intro w hw
    rw [mem_stripDom]
    have h1 : infDist w unitSegment ≤ infDist (s : ℂ) unitSegment + dist w s :=
      infDist_le_infDist_add_dist
    rw [infDist_zero_of_mem (show (s : ℂ) ∈ unitSegment from mem_image_of_mem _ hs)] at h1
    linarith [mem_ball.mp hw]
  have hzb : z ∈ ball (s : ℂ) ρ := by
    rw [mem_ball, dist_eq_norm]; linarith
  have hHpart : ‖H z - H s‖ ≤ h * ρ := by
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := H)
      (fun w hw ↦ (hHan w (hball hw)).differentiableAt ((isOpen_stripDom ρ).mem_nhds (hball hw)))
      (fun w hw ↦ hH' w (hball hw)) (convex_ball _ _) (mem_ball_self hρ) hzb
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hh)
    linarith
  -- the `Φ` part
  have hterm : ∀ n ∈ Finset.Icc 1 K, ‖ε ^ n • PhiC H n z‖ ≤ (1 / 2) ^ n * Y := by
    intro n hn
    have hnK := (Finset.mem_Icc.mp hn).2
    have hX := (hG n).2 z hz
    set ν := gevNu (Real.exp (ρ * h)) (ρ * h) (khatScalar w') n
    have hX' : ‖PhiC H n z‖ * (ρ / 2) ^ n ≤ n.factorial * ν :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hδ n) (norm_nonneg _)) hX
    have hfac : (n.factorial : ℝ) ≤ (K : ℝ) ^ n := by
      exact_mod_cast (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left hnK n)
    have hν0 : 0 ≤ ν := gevNu_nonneg (Real.exp_pos _).le (mul_nonneg hρ.le hh)
      (zero_le_one.trans (one_le_khatScalar hw'0 hw')) n
    rw [norm_smul, norm_pow]
    have hRn : R ^ n = (x / (2 * K)) ^ n * (ρ / 2) ^ n := by
      rw [← mul_pow]; congr 1; rw [hRdef]; field_simp; ring
    calc ‖ε‖ ^ n * ‖PhiC H n z‖ ≤ R ^ n * ‖PhiC H n z‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hε.le n) (norm_nonneg _)
      _ = (x / (2 * K)) ^ n * (‖PhiC H n z‖ * (ρ / 2) ^ n) := by rw [hRn]; ring
      _ ≤ (x / (2 * K)) ^ n * (n.factorial * ν) :=
          mul_le_mul_of_nonneg_left hX' (by positivity)
      _ ≤ (x / (2 * K)) ^ n * ((K : ℝ) ^ n * ν) := by gcongr
      _ = (1 / 2) ^ n * (ν * x ^ n) := by
          rw [div_pow, mul_pow, div_pow, one_pow]; field_simp
      _ ≤ (1 / 2) ^ n * Y := mul_le_mul_of_nonneg_left (hνx n) (by positivity)
  have hgeom : ∑ n ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ n ≤ 1 := by
    have h1 : Finset.Icc 1 K = Finset.Ico 1 (K + 1) := by ext m; simp [Finset.mem_Icc, Finset.mem_Ico]
    rw [h1]
    refine (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans ?_
    norm_num
  calc ‖H z - H s + ∑ n ∈ Finset.Icc 1 K, ε ^ n • PhiC H n z‖
      ≤ ‖H z - H s‖ + ∑ n ∈ Finset.Icc 1 K, ‖ε ^ n • PhiC H n z‖ :=
        (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
    _ ≤ h * ρ + ∑ n ∈ Finset.Icc 1 K, (1 / 2) ^ n * Y :=
        add_le_add hHpart (Finset.sum_le_sum hterm)
    _ ≤ h * ρ + Y := by
        rw [← Finset.sum_mul]
        nlinarith

/-- **Optimal truncation, one cell.** There are `c > 0` and `C ≥ 0`, depending only on `ρ, h, w'`, such
that for every `H` (hypotheses of Theorem `exp`), every order `K ≥ 1`, every sample `s` and `0 < e ≤ c/K`
with the cell `s + e[-½, ½] ⊆ [0,1]`, and every cell propagator `P` of `τ ↦ H_K(s + eτ)`
(`H_K = H + Σ_{n ≤ K} eⁿ Φₙ`, `Φ = PhiOn (Icc 0 1)`): `‖P(½) - e^{-iH(s)}‖ ≤ C (Ke/c)^{K+1}`. -/
theorem opt_cell (hρ : 0 < ρ) (hh : 0 ≤ h) (hw'0 : 0 ≤ w') (hw' : w' < 2 * π) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {d : ℕ} [NeZero d] (H : ℂ → Matrix (Fin d) (Fin d) ℂ),
      DifferentiableOn ℂ H (stripDom ρ) →
      (∀ z ∈ stripDom ρ, star (H (starRingEnd ℂ z)) = H z) →
      (∀ z ∈ stripDom ρ, ‖deriv H z‖ ≤ h) → (∀ z ∈ stripDom ρ, ‖adL (H z)‖ ≤ w') →
      ∀ K : ℕ, 1 ≤ K → ∀ s e : ℝ, 0 < e → e ≤ c / K →
      (∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), s + e * τ ∈ Icc (0 : ℝ) 1) →
      ∀ P : ℝ → Matrix (Fin d) (Fin d) ℂ, ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2)) →
      P (-1 / 2) = 1 →
      (∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt P (-I • (corrGen (fun t : ℝ ↦ H t)
        (PhiOn (Icc 0 1) (fun t : ℝ ↦ H t)) K e (s + e * τ) * P τ)) τ) →
      ‖P (1 / 2) - evol (H s) 1‖ ≤ C * (K * e / c) ^ (K + 1) := by
  have hγ : 1 ≤ Real.exp (ρ * h) := Real.one_le_exp (mul_nonneg hρ.le hh)
  have hκ := one_le_khatScalar hw'0 hw'
  obtain ⟨Y, x₀, hY, hx₀, hνx₀⟩ := gevNu_geom hγ (mul_nonneg hρ.le hh) hκ
  set x := min x₀ 1 with hxdef
  have hx : 0 < x := lt_min hx₀ one_pos
  have hx1 : x ≤ 1 := min_le_right _ _
  have hνx : ∀ n, gevNu (Real.exp (ρ * h)) (ρ * h) (khatScalar w') n * x ^ n ≤ Y := fun n ↦
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le (min_le_left _ _) n)
      (gevNu_nonneg (zero_le_one.trans hγ) (mul_nonneg hρ.le hh) (zero_le_one.trans hκ) n))
      (hνx₀ n)
  set V := h * ρ + Y with hVdef
  have hV0 : 0 ≤ V := by positivity
  refine ⟨x * ρ / 8, Real.exp V - 1, by positivity, by linarith [Real.one_le_exp hV0], ?_⟩
  intro d _ H hHan hHsym hH' hwidth K hK s e he0 heK hcell P hPc hP0 hP
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hs : s ∈ Icc (0 : ℝ) 1 := by
    have := hcell 0 (by norm_num); simpa using this
  set R := x * ρ / (4 * K) with hRdef
  have hR0 : 0 < R := by positivity
  have hRρ : R ≤ ρ := by
    rw [hRdef, div_le_iff₀ (by positivity)]; nlinarith
  set r := R / 2 with hrdef
  have hr0 : 0 < r := by positivity
  have hrc : r = x * ρ / 8 / K := by rw [hrdef, hRdef]; field_simp; ring
  have her : e ≤ r := by rw [hrc]; exact heK
  have heρ : e < ρ := by linarith
  -- the defect as a holomorphic function of `ε`
  set f : ℂ → Matrix (Fin d) (Fin d) ℂ := fun ε ↦ cellProp (optGen H K s ε) (1 / 2) - 1 with hfdef
  have hhalf : (1 / 2 : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by norm_num
  have hbd : ∀ ε ∈ ball (0 : ℂ) R, ∀ σ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖optGen H K s ε σ‖ ≤ V :=
    fun ε hε σ hσ ↦ norm_optGen_le hρ hh hw'0 hw' hHan hHsym hH' hwidth hx hx1 hνx hK hs
      (mem_ball_zero_iff.mp hε) hσ
  have hf : DifferentiableOn ℂ f (ball 0 R) :=
    (differentiableOn_cellProp_param (K := fun ε ↦ optGen H K s ε) isOpen_ball
      (fun ε hε ↦ continuousOn_optGen hρ hh hw'0 hw' hHan hHsym hH' hwidth K hs hRρ
        (mem_ball_zero_iff.mp hε))
      (fun σ hσ ↦ differentiableOn_optGen hρ hh hw'0 hw' hHan hHsym hH' hwidth K hs hRρ hσ)
      hV0 hbd hhalf).sub (differentiableOn_const _)
  have hM : ∀ ε ∈ ball (0 : ℂ) R, ‖f ε‖ ≤ Real.exp V - 1 := by
    intro ε hε
    have := norm_cellProp_sub_one_le (continuousOn_optGen hρ hh hw'0 hw' hHan hHsym hH' hwidth K hs
      hRρ (mem_ball_zero_iff.mp hε)) hV0 (fun σ hσ ↦ hbd ε hε σ hσ) (1 / 2) hhalf
    rwa [show V * (1 / 2 + 1 / 2) = V by ring] at this
  -- vanishing to order `K + 1` along the reals (Lemma `cell`)
  obtain ⟨C₁, hC₁⟩ := optGen_real_bigO hρ hh hw'0 hw' hHan hHsym hH' hwidth K
  have hs' : 0 < s ∧ s < 1 := by
    have h1 := hcell (-1 / 2) (by norm_num)
    have h2 := hcell (1 / 2) (by norm_num)
    constructor <;> nlinarith [h1.1, h2.2]
  set ε₀ := min (min (1 / 2) ρ) (2 * min s (1 - s)) with hε₀def
  have hε₀ : 0 < ε₀ := lt_min (lt_min (by norm_num) hρ) (by
    have := lt_min hs'.1 (sub_pos.mpr hs'.2); linarith)
  have hvan : ∀ ε : ℝ, 0 < ε → ε < ε₀ → ‖f ε‖ ≤ C₁ * ε ^ (K + 1) := by
    intro ε hε hεε₀
    have hε1 : ε ≤ 1 / 2 := le_trans hεε₀.le ((min_le_left _ _).trans (min_le_left _ _))
    have hερ : ε < ρ := lt_of_lt_of_le hεε₀ ((min_le_left _ _).trans (min_le_right _ _))
    have hε2 : ε < 2 * min s (1 - s) := lt_of_lt_of_le hεε₀ (min_le_right _ _)
    have hms1 := min_le_left s (1 - s)
    have hms2 := min_le_right s (1 - s)
    refine hC₁ s hs ε hε.le hε1 hερ (fun τ hτ ↦ ⟨?_, ?_⟩)
    · nlinarith [hτ.1, hτ.2]
    · nlinarith [hτ.1, hτ.2]
  -- the Schwarz lemma
  have he_norm : ‖(e : ℂ)‖ = e := by rw [Complex.norm_real, Real.norm_of_nonneg he0.le]
  have hS := norm_le_of_vanishing_order hR0 hf hM hε₀ hvan hr0 (by linarith)
    (show ‖(e : ℂ)‖ ≤ r by rw [he_norm]; exact her)
  rw [norm_cellProp_sub_evol_eq_optGen hρ hh hw'0 hw' hHan hHsym hH' hwidth K hs he0.le heρ hcell
    hPc hP0 hP]
  refine hS.trans (le_of_eq ?_)
  rw [he_norm, hrc]
  congr 2
  field_simp

end Cell

end RoundedClocksExt
