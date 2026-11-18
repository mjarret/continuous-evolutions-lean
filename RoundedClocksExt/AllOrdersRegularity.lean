/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersHermitian

/-!
# All orders: regularity of the corrections

`analysis/higher-order/allorders.tex`, Lemma `reg`, in the smooth setting: if `H` is `C^∞`, every
correction `Φₙ` is `C^∞` (`contDiff_Phi`). Consequently the iterated derivatives in Definition 1 are
the genuine derivatives, and the formal expansion is the Taylor expansion of the corrected generator.

The ingredients are differentiation under the integral sign (`contDiff_parametric_integral`, proved
here from Mathlib's dominated-derivative theorem since the sphere-eversion lemma is not in this
Mathlib), the substitution `σ = -1/2 + (τ + 1/2) r` for the variable upper limit
(`contDiff_parametric_primitive`), smoothness of `(s, τ) ↦ e^{-iτH(s)}` (analyticity of `exp`), and
smoothness of the inverse of `S(ad_{H(s)})` (`contDiffAt_ringInverse`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

/-! ## Smoothness of parametric interval integrals -/

section Parametric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Differentiation under the integral sign for a smooth integrand. -/
theorem hasFDerivAt_parametric_integral {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : E × ℝ → F} (hG : ContDiff ℝ ∞ G) (a b : ℝ) (x₀ : E) :
    HasFDerivAt (fun x ↦ ∫ t in a..b, G (x, t))
      (∫ t in a..b, (fderiv ℝ G (x₀, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x₀ := by
  have hd : ∀ x t, HasFDerivAt (fun x ↦ G (x, t))
      ((fderiv ℝ G (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x := fun x t ↦
    ((hG.differentiable (by simp)) (x, t)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t)
  have hF' : Continuous (fun p : E × ℝ ↦ (fderiv ℝ G p).comp (ContinuousLinearMap.inl ℝ E ℝ)) :=
    (hG.continuous_fderiv (by simp)).clm_comp continuous_const
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x₀ 1).prod isCompact_uIcc).exists_bound_of_continuousOn
    hF'.continuousOn
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (F := fun x t ↦ G (x, t))
    (F' := fun x t ↦ (fderiv ℝ G (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ))
    (bound := fun _ ↦ C) (s := Metric.ball x₀ 1) (Metric.ball_mem_nhds x₀ one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun x ↦
      (hG.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (hG.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  · exact (hF'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t ht x hx ↦
      hC (x, t) (Set.mk_mem_prod (Metric.ball_subset_closedBall hx) (Set.uIoc_subset_uIcc ht))
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall fun t _ x _ ↦ hd x t

theorem contDiff_parametric_integral_nat :
    ∀ (n : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {G : E × ℝ → F}, ContDiff ℝ ∞ G → ∀ a b : ℝ, ContDiff ℝ n (fun x ↦ ∫ t in a..b, G (x, t)) := by
  intro n
  induction n with
  | zero =>
    intro F _ _ _ G hG a b
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun x ↦
      (hasFDerivAt_parametric_integral hG a b x).continuousAt)
  | succ n ih =>
    intro F _ _ _ G hG a b
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x ↦ (hasFDerivAt_parametric_integral hG a b x).differentiableAt, ?_, ?_⟩
    · intro h; exact absurd h (by simp)
    · have hfd : fderiv ℝ (fun x ↦ ∫ t in a..b, G (x, t)) =
          fun x ↦ ∫ t in a..b, (fderiv ℝ G (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ) :=
        funext fun x ↦ (hasFDerivAt_parametric_integral hG a b x).fderiv
      rw [hfd]
      exact ih (G := fun p ↦ (fderiv ℝ G p).comp (ContinuousLinearMap.inl ℝ E ℝ))
        ((contDiff_infty_iff_fderiv.1 hG).2.clm_comp contDiff_const) a b

/-- **Smoothness of parametric integrals.** A `C^∞` integrand on `E × ℝ` integrated over a fixed
interval gives a `C^∞` function of the parameter. -/
theorem contDiff_parametric_integral {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {G : E × ℝ → F} (hG : ContDiff ℝ ∞ G) (a b : ℝ) :
    ContDiff ℝ ∞ (fun x ↦ ∫ t in a..b, G (x, t)) :=
  contDiff_infty.2 fun n ↦ contDiff_parametric_integral_nat n hG a b

/-- The same with the upper limit as a second parameter, by the substitution
`t = (p.2 - a) r + a`. -/
theorem contDiff_parametric_primitive {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {G : E × ℝ → F} (hG : ContDiff ℝ ∞ G) (a : ℝ) :
    ContDiff ℝ ∞ (fun p : E × ℝ ↦ ∫ t in a..p.2, G (p.1, t)) := by
  have key : ∀ p : E × ℝ, (∫ t in a..p.2, G (p.1, t)) =
      ∫ r in (0 : ℝ)..1, (p.2 - a) • G (p.1, (p.2 - a) * r + a) := by
    intro p
    have h := intervalIntegral.smul_integral_comp_mul_add (f := fun t ↦ G (p.1, t)) (a := (0 : ℝ))
      (b := 1) (p.2 - a) a
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel] at h
    rw [intervalIntegral.integral_smul, h]
  simp_rw [key]
  refine contDiff_parametric_integral
    (G := fun q : (E × ℝ) × ℝ ↦ (q.1.2 - a) • G (q.1.1, (q.1.2 - a) * q.2 + a)) ?_ 0 1
  refine ContDiff.smul ((contDiff_snd.comp contDiff_fst).sub contDiff_const) ?_
  exact hG.comp ((contDiff_fst.comp contDiff_fst).prodMk
    ((((contDiff_snd.comp contDiff_fst).sub contDiff_const).mul contDiff_snd).add contDiff_const))

end Parametric

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## Joint smoothness of the generators and the Dyson coefficients -/

theorem contDiff_iteratedDeriv {f : ℝ → 𝕄} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k f) := by
  rw [iteratedDeriv_eq_iterate]
  exact hf.iterate_deriv k

/-- `(s, τ) ↦ e^{-i g(s,τ) H(s)}` is smooth. -/
theorem contDiff_evol_param {H : ℝ → 𝕄} (hH : ContDiff ℝ ∞ H) {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ evol (H p.1) (g p)) := by
  have hexp : ContDiff ℝ ∞ (NormedSpace.exp : 𝕄 → 𝕄) :=
    (contDiff_iff_contDiffAt.2 fun x ↦
      (NormedSpace.exp_analytic (𝕂 := ℂ) x).contDiffAt).restrict_scalars ℝ
  have : (fun p : ℝ × ℝ ↦ evol (H p.1) (g p)) =
      fun p ↦ NormedSpace.exp ((g p) • (-I • H p.1)) := rfl
  rw [this]
  exact hexp.comp (hg.smul ((hH.comp contDiff_fst).const_smul (-I)))

theorem contDiff_vCoeff {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} (hH : ContDiff ℝ ∞ H)
    (hΦ : ∀ l, ContDiff ℝ ∞ (Φ l)) (m : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ vCoeff H Φ m p.1 p.2) := by
  unfold vCoeff
  refine ContDiff.add ?_ (ContDiff.sum fun l _ ↦ ?_)
  · have hf : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ ((p.2 ^ m / m.factorial : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp ((contDiff_snd.pow m).div_const _)
    exact hf.smul ((contDiff_iteratedDeriv hH m).comp contDiff_fst)
  · have hf : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ ((p.2 ^ (m - l) / (m - l).factorial : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp ((contDiff_snd.pow (m - l)).div_const _)
    exact hf.smul ((contDiff_iteratedDeriv (hΦ l) (m - l)).comp contDiff_fst)

theorem contDiff_uCoeff {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} (hH : ContDiff ℝ ∞ H)
    (hΦ : ∀ l, ContDiff ℝ ∞ (Φ l)) (m : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ uCoeff H Φ m p.1 p.2) := by
  unfold uCoeff conjH
  exact ((contDiff_evol_param hH contDiff_snd.neg).mul (contDiff_vCoeff hH hΦ m)).mul
    (contDiff_evol_param hH contDiff_snd)

theorem contDiff_dyson {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} (hH : ContDiff ℝ ∞ H)
    (hΦ : ∀ l, ContDiff ℝ ∞ (Φ l)) :
    ∀ q, ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ dyson H Φ p.1 q p.2) := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    cases q with
    | zero => simp only [dyson_zero]; exact contDiff_const
    | succ q =>
      simp only [dyson_succ]
      refine ContDiff.const_smul (-I) ?_
      exact contDiff_parametric_primitive
        (G := fun r : ℝ × ℝ ↦ ∑ m ∈ Finset.range (q + 1),
          uCoeff H Φ (m + 1) r.1 r.2 * dyson H Φ r.1 (q - m) r.2)
        (ContDiff.sum fun m hm ↦ (contDiff_uCoeff hH hΦ (m + 1)).mul
          (ih (q - m) (by have := Finset.mem_range.mp hm; omega))) (-1 / 2)

theorem contDiff_cellCoeff {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} (hH : ContDiff ℝ ∞ H)
    (hΦ : ∀ l, ContDiff ℝ ∞ (Φ l)) (q : ℕ) : ContDiff ℝ ∞ (cellCoeff H Φ q) := by
  have h1 : ContDiff ℝ ∞ (fun s : ℝ ↦ ((s, (1 / 2 : ℝ)) : ℝ × ℝ)) :=
    contDiff_id.prodMk contDiff_const
  have h2 := (contDiff_dyson hH hΦ q).comp h1
  show ContDiff ℝ ∞ (fun s ↦ dyson H Φ s q (1 / 2))
  exact h2

/-! ## Smoothness of the inverse cell average -/

theorem contDiff_cellAvg {H : ℝ → 𝕄} (hH : ContDiff ℝ ∞ H) (Y : 𝕄) :
    ContDiff ℝ ∞ (fun s ↦ cellAvg (H s) Y) := by
  have hG : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ conjH (H p.1) Y p.2) := by
    unfold conjH
    exact ((contDiff_evol_param hH contDiff_snd.neg).mul contDiff_const).mul
      (contDiff_evol_param hH contDiff_snd)
  exact contDiff_parametric_integral hG (-1 / 2) (1 / 2)

theorem contDiff_cellAvgL {H : ℝ → 𝕄} (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (fun s ↦ cellAvgL (H s)) :=
  contDiff_clm_apply_iff.2 fun Y ↦ contDiff_cellAvg hH Y

theorem contDiffAt_cellAvgInv {H : ℝ → 𝕄} (hH : ContDiff ℝ ∞ H) {s : ℝ}
    (hunit : IsUnit (cellAvgL (H s))) : ContDiffAt ℝ ∞ (fun s ↦ cellAvgInv (H s)) s := by
  have h1 := contDiffAt_ringInverse (𝕜 := ℝ) (R := 𝕄 →L[ℝ] 𝕄) (n := ∞) hunit.unit
  exact h1.comp s (contDiff_cellAvgL hH).contDiffAt

/-! ## Regularity of the corrections -/

/-- **Lemma `reg` (smooth case).** For `C^∞` Hermitian `H` of width `w < 2π`, every correction
`Φₙ` is `C^∞`. -/
theorem contDiff_Phi (H : ℝ → 𝕄) (hH : ∀ s, (H s).IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s p q, |(hH s).eigenvalues p - (hH s).eigenvalues q| ≤ w)
    (hsm : ContDiff ℝ ∞ H) : ∀ n, ContDiff ℝ ∞ (Phi H n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      have : Phi H 0 = fun _ ↦ 0 := funext fun s ↦ Phi_zero H s
      rw [this]; exact contDiff_const
    | succ n =>
      have hΦ : ∀ l, ContDiff ℝ ∞ (truncPhi H (n + 1) l) := fun l ↦ by
        unfold truncPhi
        split_ifs with h
        · exact ih l h
        · exact contDiff_const
      have hc : ContDiff ℝ ∞ (cellCoeff H (truncPhi H (n + 1)) (n + 1)) :=
        contDiff_cellCoeff hsm hΦ (n + 1)
      have : Phi H (n + 1) =
          fun s ↦ (-I) • cellAvgInv (H s) (cellCoeff H (truncPhi H (n + 1)) (n + 1) s) :=
        funext fun s ↦ Phi_succ H n s
      rw [this]
      refine contDiff_iff_contDiffAt.2 fun s ↦ ?_
      exact ((contDiffAt_cellAvgInv hsm
        (isUnit_cellAvgL_of_hermitian (hH s) hw (hwidth s))).clm_apply hc.contDiffAt).const_smul
        (-I)

/-! ## The all-orders statement, assembled -/

/-- **Theorem 1 of `allorders.tex`, formal part, at all orders.** Let `H : ℝ → 𝕄` be `C^∞` and
Hermitian with eigenvalue differences at most `w < 2π`. Then the corrections `Φₙ = Phi H n` of
Definition 1 (`Φₙ = -i κ̂(ad_H) cₙ|_{Φₙ=0}`, i.e. `-κ̂(ad_H) Ωₙ|_{Φₙ=0}`) are well defined, `C^∞`, and
Hermitian; every `ε`-coefficient `c_q(s)` of the interaction-picture cell propagator of
`H + Σ εⁿ Φₙ` vanishes (so the cell condition holds to every order `K`); and any family `Ψ` whose
cell coefficients vanish through order `K` agrees with `Φ` through order `K`. -/
theorem all_orders_formal (H : ℝ → 𝕄) (hH : ∀ s, (H s).IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s p q, |(hH s).eigenvalues p - (hH s).eigenvalues q| ≤ w)
    (hsm : ContDiff ℝ ∞ H) :
    (∀ n, ContDiff ℝ ∞ (Phi H n)) ∧ (∀ n s, (Phi H n s).IsHermitian) ∧
      (∀ q, 1 ≤ q → ∀ s, cellCoeff H (Phi H) q s = 0) ∧
      (∀ (Ψ : ℕ → ℝ → 𝕄) (K : ℕ), (∀ n, 1 ≤ n → n ≤ K → ∀ s, cellCoeff H Ψ n s = 0) →
        ∀ n, 1 ≤ n → n ≤ K → Ψ n = Phi H n) :=
  ⟨contDiff_Phi H hH hw hwidth hsm, Phi_isHermitian H hH hw hwidth,
    cellCoeff_Phi_eq_zero H hH hw hwidth, fun Ψ K hc ↦ Phi_unique_all H hH hw hwidth Ψ K hc⟩

end RoundedClocksExt
