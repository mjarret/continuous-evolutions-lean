/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersRegularity

/-!
# Iterated derivatives of parametric interval integrals

Fourth brick of the dimension-free constants (FORKS F17). For a `C^∞` integrand `G : E × ℝ → F`
(`E` finite-dimensional, `F` complete), the `k`-th Fréchet derivative in the parameter of
`x ↦ ∫_a^b G(x, t) dt` is the integral of the `k`-th partial derivative
(`iteratedFDeriv_parametric_integral`), hence `‖D^k_x ∫_a^b G(x, t) dt‖ ≤ C |b - a|` whenever
`‖D^k_x G(x, t)‖ ≤ C` on the interval (`norm_iteratedFDeriv_parametric_integral_le`). The partial
derivatives `(x, t) ↦ D^k_x G(x, t)` are themselves jointly `C^∞` (`contDiff_paramIteratedFDeriv`),
which is what the induction needs to differentiate under the integral sign once more
(`hasFDerivAt_parametric_integral` of `AllOrdersRegularity`).
-/

@[expose] public section

open scoped BigOperators Topology ContDiff Interval
open Set Filter

noncomputable section

namespace RoundedClocksExt

section Parametric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The `k`-th derivative of `G` in the parameter `x`, as a function of the pair `(x, t)`. -/
def paramIteratedFDeriv (G : E × ℝ → F) (k : ℕ) (p : E × ℝ) : E [×k]→L[ℝ] F :=
  iteratedFDeriv ℝ k (fun x ↦ G (x, p.2)) p.1

omit [FiniteDimensional ℝ E] in
/-- The partial derivative `fderiv_x (x ↦ Ψ(x, t))` of a jointly smooth `Ψ` is
`(fderiv Ψ (x, t)) ∘ inl`. -/
theorem fderiv_param_eq {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {Ψ : E × ℝ → W}
    (hΨ : ContDiff ℝ ∞ Ψ) (p : E × ℝ) :
    fderiv ℝ (fun x ↦ Ψ (x, p.2)) p.1 =
      (fderiv ℝ Ψ p).comp (ContinuousLinearMap.inl ℝ E ℝ) :=
  (((hΨ.differentiable (by simp)) p).hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)).fderiv

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
/-- The partial derivatives in the parameter of a jointly `C^∞` integrand are jointly `C^∞`. -/
theorem contDiff_paramIteratedFDeriv {G : E × ℝ → F} (hG : ContDiff ℝ ∞ G) :
    ∀ k, ContDiff ℝ ∞ (paramIteratedFDeriv G k) := by
  intro k
  induction k with
  | zero =>
    have h : paramIteratedFDeriv G 0 =
        fun p ↦ (continuousMultilinearCurryFin0 ℝ E F).symm (G p) := by
      funext p
      simp only [paramIteratedFDeriv, iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    rw [h]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.contDiff.comp hG
  | succ k ih =>
    have h : paramIteratedFDeriv G (k + 1) = fun p ↦
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) F).symm
          ((fderiv ℝ (paramIteratedFDeriv G k) p).comp (ContinuousLinearMap.inl ℝ E ℝ)) := by
      funext p
      rw [← fderiv_param_eq ih p]
      rfl
    rw [h]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) F).symm.contDiff.comp
      ((contDiff_infty_iff_fderiv.1 ih).2.clm_comp contDiff_const)

/-- **Differentiation under the integral sign to all orders:**
`D^k_x ∫_a^b G(x, t) dt = ∫_a^b D^k_x G(x, t) dt` for a jointly `C^∞` integrand. -/
theorem iteratedFDeriv_parametric_integral {G : E × ℝ → F} (hG : ContDiff ℝ ∞ G) (a b : ℝ) :
    ∀ k (x : E), iteratedFDeriv ℝ k (fun x ↦ ∫ t in a..b, G (x, t)) x =
      ∫ t in a..b, paramIteratedFDeriv G k (x, t) := by
  intro k
  induction k with
  | zero =>
    intro x
    have hint : IntervalIntegrable (fun t ↦ G (x, t)) MeasureTheory.volume a b :=
      (hG.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hcomm : (continuousMultilinearCurryFin0 ℝ E F).symm (∫ t in a..b, G (x, t)) =
        ∫ t in a..b, (continuousMultilinearCurryFin0 ℝ E F).symm (G (x, t)) :=
      (((continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv :
        F →L[ℝ] (E [×0]→L[ℝ] F)).intervalIntegral_comp_comm hint).symm
    rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, hcomm]
    rfl
  | succ k ih =>
    intro x
    have hΨ := contDiff_paramIteratedFDeriv hG k
    have hfun : iteratedFDeriv ℝ k (fun x ↦ ∫ t in a..b, G (x, t)) =
        fun x ↦ ∫ t in a..b, paramIteratedFDeriv G k (x, t) := funext ih
    have hcomm : (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) F).symm
          (∫ t in a..b, (fderiv ℝ (paramIteratedFDeriv G k) (x, t)).comp
            (ContinuousLinearMap.inl ℝ E ℝ)) =
        ∫ t in a..b, (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) F).symm
          ((fderiv ℝ (paramIteratedFDeriv G k) (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) := by
      refine (ContinuousLinearMap.intervalIntegral_comp_comm (𝕜 := ℝ)
        (E := E →L[ℝ] (E [×k]→L[ℝ] F)) (F := E [×(k + 1)]→L[ℝ] F)
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) F).symm.toContinuousLinearEquiv :
          (E →L[ℝ] (E [×k]→L[ℝ] F)) →L[ℝ] (E [×(k + 1)]→L[ℝ] F)) ?_).symm
      exact (((hΨ.continuous_fderiv (by simp)).clm_comp continuous_const).comp
        (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hfun,
      (hasFDerivAt_parametric_integral hΨ a b x).fderiv, hcomm]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    show _ = paramIteratedFDeriv G (k + 1) (x, t)
    rw [← fderiv_param_eq hΨ (x, t)]
    rfl

/-- **Norm bound for the derivatives of a parametric integral:** `‖D^k_x ∫_a^b G(x, t) dt‖ ≤ C |b - a|`
if `‖D^k_x G(x, t)‖ ≤ C` for `t` between `a` and `b`. -/
theorem norm_iteratedFDeriv_parametric_integral_le {G : E × ℝ → F} (hG : ContDiff ℝ ∞ G)
    {a b : ℝ} (k : ℕ) (x : E) {C : ℝ}
    (hC : ∀ t ∈ Ι a b, ‖iteratedFDeriv ℝ k (fun x ↦ G (x, t)) x‖ ≤ C) :
    ‖iteratedFDeriv ℝ k (fun x ↦ ∫ t in a..b, G (x, t)) x‖ ≤ C * |b - a| := by
  rw [iteratedFDeriv_parametric_integral hG a b k x]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ hC t ht

end Parametric

/-! ## Linear maps -/

section LinearMaps

variable {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F']

/-- A continuous linear map `f` satisfies `‖D^i f(x)‖ ≤ ‖f‖ⁱ` for `i ≥ 1` (`D^1 f = f` and
`D^i f = 0` for `i ≥ 2`), the derivative hypothesis of the chain-rule bounds with `D = ‖f‖`. -/
theorem norm_iteratedFDeriv_clm_le (f : E' →L[ℝ] F') (x : E') {i : ℕ} (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i f x‖ ≤ ‖f‖ ^ i := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map]
  have hfd : (fun y ↦ fderiv ℝ (f : E' → F') y) = fun _ ↦ f := funext fun y ↦ f.fderiv
  rw [hfd]
  cases j with
  | zero => rw [norm_iteratedFDeriv_zero, pow_one]
  | succ j =>
    rw [iteratedFDeriv_succ_const, Pi.zero_apply]
    rw [ContinuousMultilinearMap.opNorm_zero]
    positivity

end LinearMaps

end RoundedClocksExt
