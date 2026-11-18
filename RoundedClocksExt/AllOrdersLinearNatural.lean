/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersLinearParam
public import RoundedClocksExt.AllOrdersLinearExplicit

/-!
# Target G2: the local antiderivative on natural functionals

`linear-identity.tex`, sec:semantic. A *natural functional* is a map `F` from families `H : ℝ → 𝕄` to matrices
(the value "at time `0`"; the value at time `s` is `F[H(· + s)]`) that vanishes off admissible families (smooth and
non-aliased at every point) and depends smoothly on parameters. On the space of natural functionals the derivatives
along translation (`natD`), dilation (`natW`) and the quadratic reparametrization `x ↦ x − t x²/2` (`natF`) are
linear maps satisfying `[D, f] = W` and `[W, f] = −f` (chain rule plus symmetric mixed partials). A natural
functional of weight `−1` vanishes (scaling). Hence every natural functional of weight `m ≥ 1` is recovered from its
derivative by the explicit finite formula `F = −Σ_{r ≤ m} β_r D^r f^{r+1}(D F)`; this applies to the canonical
corrections (`PhiN_local_antideriv`, `PhiOn_local_antideriv`), with no flat point, no integral and no jet
polynomiality.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- An admissible family: smooth on `ℝ` and non-aliased at every point. -/
def Adm (H : ℝ → 𝕄) : Prop := ContDiff ℝ ∞ H ∧ ∀ s, IsUnit (cellAvgL (H s))

theorem Adm.comp {H : ℝ → 𝕄} (hH : Adm H) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : Adm (fun x ↦ H (g x)) :=
  ⟨hH.1.comp hg, fun s ↦ hH.2 (g s)⟩

/-- A natural functional: zero off admissible families, smooth along smooth admissible parameter families. -/
def IsNatural (F : (ℝ → 𝕄) → 𝕄) : Prop :=
  (∀ H, ¬ Adm H → F H = 0) ∧
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (H : E × ℝ → 𝕄), ContDiff ℝ ∞ H →
    (∀ p, IsUnit (cellAvgL (H p))) → ContDiff ℝ ∞ (fun e : E ↦ F (fun x ↦ H (e, x)))

/-- The space of natural functionals. -/
def natSub : Submodule ℝ ((ℝ → 𝕄) → 𝕄) where
  carrier := {F | IsNatural F}
  add_mem' := by
    rintro F G ⟨hF0, hF⟩ ⟨hG0, hG⟩
    refine ⟨fun H hH ↦ by simp [hF0 H hH, hG0 H hH], ?_⟩
    intro E _ _ H hsm hu
    exact (hF E H hsm hu).add (hG E H hsm hu)
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ contDiff_const⟩
  smul_mem' := by
    rintro c F ⟨hF0, hF⟩
    refine ⟨fun H hH ↦ by simp [hF0 H hH], ?_⟩
    intro E _ _ H hsm hu
    exact ContDiff.const_smul c (hF E H hsm hu)

theorem natSub_isNatural (F : natSub (d := d)) : IsNatural F.1 := F.2

/-- Smoothness along a one-parameter family of reparametrizations. -/
theorem IsNatural.contDiff_param {F : (ℝ → 𝕄) → 𝕄} (hF : IsNatural F) {H : ℝ → 𝕄} (hH : Adm H)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (fun τ : ℝ ↦ F (fun x ↦ H (ψ (τ, x)))) :=
  hF.2 ℝ (fun p : ℝ × ℝ ↦ H (ψ p)) (hH.1.comp hψ) (fun _ ↦ hH.2 _)

/-- The functional along all quadratic reparametrizations `x ↦ a + b x + q x²`. -/
def quadFam (F : (ℝ → 𝕄) → 𝕄) (H : ℝ → 𝕄) (q : ℝ × ℝ × ℝ) : 𝕄 :=
  F (fun x ↦ H (q.1 + q.2.1 * x + q.2.2 * x ^ 2))

theorem IsNatural.contDiff_quad {F : (ℝ → 𝕄) → 𝕄} (hF : IsNatural F) {H : ℝ → 𝕄} (hH : Adm H) :
    ContDiff ℝ ∞ (quadFam F H) :=
  hF.2 (ℝ × ℝ × ℝ) (fun r ↦ H (r.1.1 + r.1.2.1 * r.2 + r.1.2.2 * r.2 ^ 2)) (hH.1.comp (by fun_prop))
    (fun _ ↦ hH.2 _)

open Classical in
/-- The derivative of a functional along the reparametrizations `x ↦ ψ(τ, x)` at `τ₀` (zero off admissible). -/
def natOp (ψ : ℝ × ℝ → ℝ) (τ₀ : ℝ) (F : (ℝ → 𝕄) → 𝕄) (H : ℝ → 𝕄) : 𝕄 :=
  if Adm H then deriv (fun τ ↦ F (fun x ↦ H (ψ (τ, x)))) τ₀ else 0

theorem natOp_of_adm (ψ : ℝ × ℝ → ℝ) (τ₀ : ℝ) (F : (ℝ → 𝕄) → 𝕄) {H : ℝ → 𝕄} (hH : Adm H) :
    natOp ψ τ₀ F H = deriv (fun τ ↦ F (fun x ↦ H (ψ (τ, x)))) τ₀ := if_pos hH

theorem natOp_of_not_adm (ψ : ℝ × ℝ → ℝ) (τ₀ : ℝ) (F : (ℝ → 𝕄) → 𝕄) {H : ℝ → 𝕄} (hH : ¬ Adm H) :
    natOp ψ τ₀ F H = 0 := if_neg hH

theorem isNatural_natOp {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (τ₀ : ℝ) {F : (ℝ → 𝕄) → 𝕄}
    (hF : IsNatural F) : IsNatural (natOp ψ τ₀ F) := by
  refine ⟨fun H hH ↦ if_neg hH, ?_⟩
  intro E _ _ H hsm hu
  have hadm : ∀ e : E, Adm (fun x ↦ H (e, x)) :=
    fun e ↦ ⟨hsm.comp (contDiff_const.prodMk contDiff_id), fun _ ↦ hu _⟩
  have hΦ : ContDiff ℝ ∞ (fun q : E × ℝ ↦ F (fun x ↦ H (q.1, ψ (q.2, x)))) :=
    hF.2 (E × ℝ) (fun r : (E × ℝ) × ℝ ↦ H (r.1.1, ψ (r.1.2, r.2)))
      (hsm.comp (contDiff_fst.fst.prodMk (hψ.comp (contDiff_fst.snd.prodMk contDiff_snd)))) (fun _ ↦ hu _)
  have h1 := (contDiff_iteratedDeriv_param (F := fun q : E × ℝ ↦ F (fun x ↦ H (q.1, ψ (q.2, x)))) hΦ 1).comp
    (contDiff_id.prodMk (contDiff_const (c := τ₀)))
  convert h1 using 1
  funext e
  simp only [Function.comp_apply, id, natOp_of_adm ψ τ₀ F (hadm e), iteratedDeriv_one]

/-- `natOp` as a linear map on natural functionals. -/
def natL (ψ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (τ₀ : ℝ) : natSub (d := d) →ₗ[ℝ] natSub (d := d) where
  toFun F := ⟨natOp ψ τ₀ F.1, isNatural_natOp hψ τ₀ (natSub_isNatural F)⟩
  map_add' F G := by
    apply Subtype.ext; funext H
    simp only [Submodule.coe_add, Pi.add_apply]
    by_cases hH : Adm H
    · simp only [natOp_of_adm ψ τ₀ _ hH, Pi.add_apply]
      exact deriv_add
        (((natSub_isNatural F).contDiff_param hH hψ).differentiable (by simp) τ₀)
        (((natSub_isNatural G).contDiff_param hH hψ).differentiable (by simp) τ₀)
    · simp only [natOp_of_not_adm ψ τ₀ _ hH, add_zero]
  map_smul' c F := by
    apply Subtype.ext; funext H
    simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply]
    by_cases hH : Adm H
    · simp only [natOp_of_adm ψ τ₀ _ hH, Pi.smul_apply]
      exact deriv_const_smul c
        (((natSub_isNatural F).contDiff_param hH hψ).differentiable (by simp) τ₀)
    · simp only [natOp_of_not_adm ψ τ₀ _ hH, smul_zero]

theorem natL_val (ψ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (τ₀ : ℝ) (F : natSub (d := d)) :
    (natL ψ hψ τ₀ F).1 = natOp ψ τ₀ F.1 := rfl

/-- `D`: the derivative along translation. -/
def natD : natSub (d := d) →ₗ[ℝ] natSub (d := d) := natL (fun p ↦ p.2 + p.1) (by fun_prop) 0
/-- `W`: the derivative along dilation about the base point. -/
def natW : natSub (d := d) →ₗ[ℝ] natSub (d := d) := natL (fun p ↦ p.1 * p.2) (by fun_prop) 1
/-- `f`: the derivative along `x ↦ x − t x²/2`, which fixes the base point to second order. -/
def natF : natSub (d := d) →ₗ[ℝ] natSub (d := d) := natL (fun p ↦ p.2 - p.1 * (p.2 ^ 2 / 2)) (by fun_prop) 0

theorem natD_apply (v : natSub (d := d)) {H : ℝ → 𝕄} (hH : Adm H) :
    (natD v).1 H = deriv (fun τ ↦ v.1 (fun x ↦ H (x + τ))) 0 := if_pos hH
theorem natW_apply (v : natSub (d := d)) {H : ℝ → 𝕄} (hH : Adm H) :
    (natW v).1 H = deriv (fun c ↦ v.1 (fun x ↦ H (c * x))) 1 := if_pos hH
theorem natF_apply (v : natSub (d := d)) {H : ℝ → 𝕄} (hH : Adm H) :
    (natF v).1 H = deriv (fun t ↦ v.1 (fun x ↦ H (x - t * (x ^ 2 / 2)))) 0 := if_pos hH

theorem natD_not (v : natSub (d := d)) {H : ℝ → 𝕄} (hH : ¬ Adm H) : (natD v).1 H = 0 := if_neg hH
theorem natW_not (v : natSub (d := d)) {H : ℝ → 𝕄} (hH : ¬ Adm H) : (natW v).1 H = 0 := if_neg hH
theorem natF_not (v : natSub (d := d)) {H : ℝ → 𝕄} (hH : ¬ Adm H) : (natF v).1 H = 0 := if_neg hH

/-- Chain rule along a curve in the space of quadratic reparametrizations. -/
theorem hasDerivAt_comp_curve {Q : ℝ × ℝ × ℝ → 𝕄} (hQ : ContDiff ℝ ∞ Q) {γ : ℝ → ℝ × ℝ × ℝ}
    {γ' : ℝ × ℝ × ℝ} {t : ℝ} {p : ℝ × ℝ × ℝ} (hγ : HasDerivAt γ γ' t) (hp : γ t = p) :
    HasDerivAt (fun u ↦ Q (γ u)) (fderiv ℝ Q p γ') t := by
  subst hp
  exact ((hQ.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t hγ

/-- The derivative of `s ↦ fderiv Q (a(s))` along a straight line, as a `HasDerivAt`. -/
theorem hasDerivAt_fderiv_line {Q : ℝ × ℝ × ℝ → 𝕄} (hQ : ContDiff ℝ ∞ Q) (p v : ℝ × ℝ × ℝ) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ Q (p + s • v)) (fderiv ℝ (fderiv ℝ Q) (p + s₀ • v) v) s₀ := by
  have hdQ : ContDiff ℝ ∞ (fderiv ℝ Q) := hQ.fderiv_right (by simp)
  have hc : HasDerivAt (fun s : ℝ ↦ p + s • v) v s₀ := by
    simpa using ((hasDerivAt_id s₀).smul_const v).const_add p
  exact ((hdQ.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s₀ hc

/-- **`[D, f] = W`** on natural functionals. -/
theorem natD_natF_sub (v : natSub (d := d)) : natD (natF v) - natF (natD v) = natW v := by
  apply Subtype.ext; funext H
  simp only [Submodule.coe_sub, Pi.sub_apply]
  by_cases hH : Adm H
  swap
  · rw [natD_not _ hH, natF_not _ hH, natW_not _ hH, sub_zero]
  set F := v.1 with hFdef
  have hF : IsNatural F := natSub_isNatural v
  have hQ := hF.contDiff_quad hH
  set Q := quadFam F H with hQdef
  -- the three sides as derivatives of `Q`
  have eK : (fun τ ↦ (natF v).1 (fun x ↦ H (x + τ))) = fun τ ↦ deriv (fun t ↦ Q (τ, 1, -t / 2)) 0 := by
    funext τ
    rw [natF_apply v (H := fun x ↦ H (x + τ)) (hH.comp (by fun_prop))]
    congr 1; funext t; rw [hQdef, quadFam]; exact congrArg v.1 (funext fun x ↦ congrArg H (by dsimp only; ring))
  have eG : (fun t ↦ (natD v).1 (fun x ↦ H (x - t * (x ^ 2 / 2)))) =
      fun t ↦ deriv (fun τ ↦ Q (τ - t * (τ ^ 2 / 2), 1 - t * τ, -t / 2)) 0 := by
    funext t
    rw [natD_apply v (H := fun x ↦ H (x - t * (x ^ 2 / 2))) (hH.comp (by fun_prop))]
    congr 1; funext τ; rw [hQdef, quadFam]; exact congrArg v.1 (funext fun x ↦ congrArg H (by dsimp only; ring))
  have eW : (natW v).1 H = deriv (fun c ↦ Q (0, c, 0)) 1 := by
    rw [natW_apply v hH]
    congr 1; funext c; rw [hQdef, quadFam]; exact congrArg v.1 (funext fun x ↦ congrArg H (by dsimp only; ring))
  rw [natD_apply _ hH, natF_apply _ hH, eK, eG, eW]
  have hG2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Q (p.2 - p.1 * (p.2 ^ 2 / 2), 1 - p.1 * p.2, -p.1 / 2)) :=
    hQ.comp (by fun_prop)
  have hs := deriv_fst_deriv_snd_comm hG2 0 0
  dsimp only at hs
  rw [hs]
  -- inner derivatives in `t`
  set L : ℝ → (ℝ × ℝ × ℝ →L[ℝ] 𝕄) := fun s ↦ fderiv ℝ Q ((0, 1, 0) + s • ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
    with hLdef
  have hLs : ∀ s : ℝ, ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + s • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = (s, 1, 0) := by
    intro s; ext <;> simp
  have iK : (fun τ ↦ deriv (fun t ↦ Q (τ, 1, -t / 2)) 0) = fun τ ↦ L τ (0, 0, -1 / 2) := by
    funext τ
    simp only [hLdef, hLs]
    refine (hasDerivAt_comp_curve hQ ?_ (by simp)).deriv
    exact (hasDerivAt_const (0 : ℝ) τ).prodMk ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).prodMk
      ((hasDerivAt_id' (0 : ℝ)).neg.div_const 2))
  have iG : (fun τ ↦ deriv (fun t ↦ Q (τ - t * (τ ^ 2 / 2), 1 - t * τ, -t / 2)) 0) =
      fun τ ↦ L τ (-(τ ^ 2 / 2), -τ, -1 / 2) := by
    funext τ
    simp only [hLdef, hLs]
    refine (hasDerivAt_comp_curve hQ ?_ (by simp)).deriv
    refine ((((hasDerivAt_id' (0 : ℝ)).mul_const (τ ^ 2 / 2)).const_sub τ).prodMk
      ((((hasDerivAt_id' (0 : ℝ)).mul_const τ).const_sub 1).prodMk
      ((hasDerivAt_id' (0 : ℝ)).neg.div_const 2))).congr_deriv ?_
    simp
  rw [iK, iG]
  have hL := hasDerivAt_fderiv_line hQ ((0 : ℝ), (1 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) 0
  have hu : HasDerivAt (fun τ : ℝ ↦ ((-(τ ^ 2 / 2) : ℝ), -τ, (-1 / 2 : ℝ))) ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) 0 := by
    refine (((hasDerivAt_pow 2 (0 : ℝ)).div_const 2).neg.prodMk ((hasDerivAt_id' (0 : ℝ)).neg.prodMk
      (hasDerivAt_const _ _))).congr_deriv ?_
    simp
  have dK := (hL.clm_apply (hasDerivAt_const (0 : ℝ) ((0 : ℝ), (0 : ℝ), (-1 / 2 : ℝ)))).deriv
  have dG := (hL.clm_apply hu).deriv
  have dW : deriv (fun c ↦ Q (0, c, 0)) 1 = L 0 (0, 1, 0) := by
    simp only [hLdef, hLs]
    refine (hasDerivAt_comp_curve hQ ?_ (by simp)).deriv
    exact (hasDerivAt_const (1 : ℝ) (0 : ℝ)).prodMk ((hasDerivAt_id' (1 : ℝ)).prodMk
      (hasDerivAt_const (1 : ℝ) (0 : ℝ)))
  rw [dW]
  erw [dK, dG]
  have e0 : ((-((0 : ℝ) ^ 2 / 2) : ℝ), -(0 : ℝ), (-1 / 2 : ℝ)) = ((0 : ℝ), (0 : ℝ), (-1 / 2 : ℝ)) := by simp
  have e1 : ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) = -((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by simp
  rw [e0, e1, map_neg, map_zero]
  abel

/-- **`[W, f] = −f`** on natural functionals. -/
theorem natW_natF (v : natSub (d := d)) : natW (natF v) = natF (natW v) - natF v := by
  apply Subtype.ext; funext H
  simp only [Submodule.coe_sub, Pi.sub_apply]
  by_cases hH : Adm H
  swap
  · rw [natW_not _ hH, natF_not _ hH, natF_not _ hH, sub_zero]
  set F := v.1 with hFdef
  have hF : IsNatural F := natSub_isNatural v
  have hQ := hF.contDiff_quad hH
  set Q := quadFam F H with hQdef
  have e1 : (fun c ↦ (natF v).1 (fun x ↦ H (c * x))) = fun c ↦ deriv (fun t ↦ Q (0, c, -(c * t) / 2)) 0 := by
    funext c
    rw [natF_apply v (H := fun x ↦ H (c * x)) (hH.comp (by fun_prop))]
    congr 1; funext t; rw [hQdef, quadFam]; exact congrArg v.1 (funext fun x ↦ congrArg H (by dsimp only; ring))
  have e2 : (fun t ↦ (natW v).1 (fun x ↦ H (x - t * (x ^ 2 / 2)))) =
      fun t ↦ deriv (fun c ↦ Q (0, c, -(t * c ^ 2) / 2)) 1 := by
    funext t
    rw [natW_apply v (H := fun x ↦ H (x - t * (x ^ 2 / 2))) (hH.comp (by fun_prop))]
    congr 1; funext c; rw [hQdef, quadFam]; exact congrArg v.1 (funext fun x ↦ congrArg H (by dsimp only; ring))
  have e3 : (natF v).1 H = deriv (fun t ↦ Q (0, 1, -t / 2)) 0 := by
    rw [natF_apply v hH]
    congr 1; funext t; rw [hQdef, quadFam]; exact congrArg v.1 (funext fun x ↦ congrArg H (by dsimp only; ring))
  rw [natW_apply _ hH, natF_apply _ hH, e1, e2, e3]
  have hR : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Q (0, p.2, -(p.1 * p.2 ^ 2) / 2)) := hQ.comp (by fun_prop)
  have hs := deriv_fst_deriv_snd_comm hR 0 1
  dsimp only at hs
  rw [hs]
  set M : ℝ → (ℝ × ℝ × ℝ →L[ℝ] 𝕄) := fun s ↦ fderiv ℝ Q ((0, 0, 0) + s • ((0 : ℝ), (1 : ℝ), (0 : ℝ)))
    with hMdef
  have hMs : ∀ s : ℝ, ((0 : ℝ), (0 : ℝ), (0 : ℝ)) + s • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) = (0, s, 0) := by
    intro s; ext <;> simp
  have i1 : (fun c ↦ deriv (fun t ↦ Q (0, c, -(c * t) / 2)) 0) = fun c ↦ M c (0, 0, -c / 2) := by
    funext c
    simp only [hMdef, hMs]
    refine (hasDerivAt_comp_curve hQ ?_ (by simp)).deriv
    refine ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk ((hasDerivAt_const (0 : ℝ) c).prodMk
      (((hasDerivAt_id' (0 : ℝ)).const_mul c).neg.div_const 2))).congr_deriv ?_
    simp
  have i2 : (fun c ↦ deriv (fun t ↦ Q (0, c, -(t * c ^ 2) / 2)) 0) = fun c ↦ M c (0, 0, -(c ^ 2) / 2) := by
    funext c
    simp only [hMdef, hMs]
    refine (hasDerivAt_comp_curve hQ ?_ (by simp)).deriv
    refine ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk ((hasDerivAt_const (0 : ℝ) c).prodMk
      (((hasDerivAt_id' (0 : ℝ)).mul_const (c ^ 2)).neg.div_const 2))).congr_deriv ?_
    simp
  have i3 : deriv (fun t ↦ Q (0, 1, -t / 2)) 0 = M 1 (0, 0, -1 / 2) := by
    simp only [hMdef, hMs]
    refine (hasDerivAt_comp_curve hQ ?_ (by simp)).deriv
    exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).prodMk
      ((hasDerivAt_id' (0 : ℝ)).neg.div_const 2))
  rw [i1, i2, i3]
  have hM := hasDerivAt_fderiv_line hQ ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) 1
  have hu1 : HasDerivAt (fun c : ℝ ↦ ((0 : ℝ), (0 : ℝ), -c / 2)) ((0 : ℝ), (0 : ℝ), (-1 / 2 : ℝ)) 1 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk ((hasDerivAt_id' (1 : ℝ)).neg.div_const 2))
  have hu2 : HasDerivAt (fun c : ℝ ↦ ((0 : ℝ), (0 : ℝ), -(c ^ 2) / 2)) ((0 : ℝ), (0 : ℝ), (-1 : ℝ)) 1 := by
    refine ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
      ((hasDerivAt_pow 2 (1 : ℝ)).neg.div_const 2))).congr_deriv ?_
    simp
  erw [(hM.clm_apply hu1).deriv, (hM.clm_apply hu2).deriv]
  have ev : ((0 : ℝ), (0 : ℝ), (-1 : ℝ)) =
      ((0 : ℝ), (0 : ℝ), (-1 / 2 : ℝ)) + ((0 : ℝ), (0 : ℝ), (-1 / 2 : ℝ)) := by ext <;> norm_num
  have ec : ((0 : ℝ), (0 : ℝ), (-(1 : ℝ) / 2)) = ((0 : ℝ), (0 : ℝ), (-1 / 2 : ℝ)) := by norm_num
  have ec2 : ((0 : ℝ), (0 : ℝ), (-((1 : ℝ) ^ 2) / 2)) = ((0 : ℝ), (0 : ℝ), (-1 / 2 : ℝ)) := by norm_num
  rw [ec, ec2, ev, map_add]
  abel

/-- **Weight `−1` forces zero** on natural functionals (scaling). -/
theorem natW_eq_neg (v : natSub (d := d)) (hv : natW v = -v) : v = 0 := by
  apply Subtype.ext; funext H
  simp only [Submodule.coe_zero, Pi.zero_apply]
  by_cases hH : Adm H
  swap
  · exact (natSub_isNatural v).1 H hH
  set g : ℝ → 𝕄 := fun c ↦ v.1 (fun x ↦ H (c * x)) with hgdef
  have hg : ContDiff ℝ ∞ g := (natSub_isNatural v).contDiff_param hH (ψ := fun p ↦ p.1 * p.2) (by fun_prop)
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hw : ∀ c, c • deriv g c = -g c := by
    intro c
    have h1 := congrArg (fun w : natSub (d := d) ↦ w.1 (fun x ↦ H (c * x))) hv
    simp only [Submodule.coe_neg, Pi.neg_apply] at h1
    rw [natW_apply v (H := fun x ↦ H (c * x)) (hH.comp (by fun_prop))] at h1
    have h2 : HasDerivAt (fun c' ↦ g (c * c')) ((c * 1) • deriv g (c * 1)) 1 :=
      (hgd (c * 1)).hasDerivAt.scomp (1 : ℝ) ((hasDerivAt_id' (1 : ℝ)).const_mul c)
    rw [mul_one] at h2
    have e : (fun c' ↦ v.1 (fun x ↦ H (c * (c' * x)))) = fun c' ↦ g (c * c') := by
      funext c'; rw [hgdef]; dsimp only; congr 1; funext x; congr 1; ring
    rw [e, h2.deriv] at h1
    exact h1
  have := eq_zero_of_weight_neg_one hgd hw
  simpa [hgdef] using this

/-- Iterating `f` lowers the weight one step at a time. -/
theorem natW_natF_iter {v : natSub (d := d)} {μ : ℝ} (hv : natW v = μ • v) :
    ∀ j : ℕ, natW (natF^[j] v) = (μ - j) • natF^[j] v := by
  intro j
  induction j with
  | zero => simpa using hv
  | succ j ih =>
    rw [Function.iterate_succ_apply', natW_natF, ih, map_smul]
    push_cast
    rw [show μ - ((j : ℝ) + 1) = (μ - j) - 1 by ring]
    module

/-- **Nilpotency.** A natural functional of weight `m` is killed by `f^{m+1}`. -/
theorem natF_iter_eq_zero {v : natSub (d := d)} {m : ℕ} (hv : natW v = (m : ℝ) • v) :
    natF^[m + 1] v = 0 := by
  apply natW_eq_neg
  rw [natW_natF_iter hv (m + 1)]
  rw [show ((m : ℝ) - ((m + 1 : ℕ) : ℝ)) = -1 by push_cast; ring]
  exact neg_one_smul ℝ ((⇑(natF (d := d)))^[m] (natF v))

/-! ## The canonical corrections as natural functionals -/

open Classical in
/-- `Φ_n` at time `0`, as a functional of the family (zero off admissible families). -/
def PhiF (n : ℕ) (H : ℝ → 𝕄) : 𝕄 := if Adm H then PhiOn univ H n 0 else 0

theorem isNatural_PhiF (n : ℕ) : IsNatural (PhiF (d := d) n) := by
  refine ⟨fun H hH ↦ if_neg hH, ?_⟩
  intro E _ _ H hsm hu
  have hadm : ∀ e : E, Adm (fun x ↦ H (e, x)) :=
    fun e ↦ ⟨hsm.comp (contDiff_const.prodMk contDiff_id), fun _ ↦ hu _⟩
  have h := (contDiff_PhiOn_param H hsm hu n).comp (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ))))
  convert h using 1
  funext e
  simp only [Function.comp_apply, id, PhiF, if_pos (hadm e)]

/-- `Φ_n` as an element of the space of natural functionals. -/
def PhiN (n : ℕ) : natSub (d := d) := ⟨PhiF n, isNatural_PhiF n⟩

theorem PhiN_apply (n : ℕ) {H : ℝ → 𝕄} (hH : Adm H) : (PhiN n).1 H = PhiOn univ H n 0 := if_pos hH

/-- `W Φ_n = n Φ_n`. -/
theorem natW_PhiN (n : ℕ) : natW (PhiN (d := d) n) = (n : ℝ) • PhiN n := by
  apply Subtype.ext; funext H
  simp only [Submodule.coe_smul, Pi.smul_apply]
  by_cases hH : Adm H
  · rw [natW_apply _ hH, PhiN_apply n hH]
    have e : (fun c ↦ (PhiN (d := d) n).1 (fun x ↦ H (c * x))) =
        fun c ↦ PhiOn univ (fun x ↦ H (0 + c * (x - 0))) n 0 := by
      funext c
      rw [PhiN_apply n (H := fun x ↦ H (c * x)) (hH.comp (by fun_prop))]
      congr 1; funext x; congr 1; ring
    rw [e, (hasDerivAt_PhiOn_dilate H hH.1 hH.2 0 n).deriv]
  · rw [natW_not _ hH, show (PhiN (d := d) n).1 H = 0 from if_neg hH, smul_zero]

/-- `D Φ_n` is the derivative of `Φ_n` in time. -/
theorem natD_PhiN_apply (n : ℕ) {H : ℝ → 𝕄} (hH : Adm H) :
    (natD (PhiN (d := d) n)).1 H = deriv (PhiOn univ H n) 0 := by
  rw [natD_apply _ hH]
  have e : (fun τ ↦ (PhiN (d := d) n).1 (fun x ↦ H (x + τ))) = PhiOn univ H n := by
    funext τ
    rw [PhiN_apply n (H := fun x ↦ H (x + τ)) (hH.comp (by fun_prop)), PhiOn_comp_add H τ n 0, zero_add]
  rw [e]

/-- **The local antiderivative for the canonical corrections** (`linear-identity.tex`, thm:antideriv with
sec:semantic). For every `m ≥ 1`, on the space of natural functionals,
`Φ_m = −Σ_{r ≤ m} β_r D^r f^{r+1}(D Φ_m)` with `β_r = 2^{r+1}(2m − r − 1)!/((r+1)!(2m)!)`: the correction is recovered
from its time derivative by a finite explicit linear formula, with no flat point and no integral. -/
theorem PhiN_local_antideriv {m : ℕ} (hm : 1 ≤ m) :
    PhiN (d := d) m = -∑ r ∈ Finset.range (m + 1),
      ((2 : ℝ) ^ (r + 1) * ((2 * m - r - 1).factorial : ℝ) / (((r + 1).factorial : ℝ) * ((2 * m).factorial : ℝ)))
        • natD^[r] (natF^[r + 1] (natD (PhiN m))) := by
  have hb := beta_closed (𝕜 := ℝ) hm
  exact sl2_antideriv_of_nilpotent natD natF natW natD_natF_sub natW_natF (natW_PhiN m)
    (fun r ↦ (2 : ℝ) ^ (r + 1) * ((2 * m - r - 1).factorial : ℝ) /
      (((r + 1).factorial : ℝ) * ((2 * m).factorial : ℝ))) hb.1 m
    (fun r hr ↦ hb.2 r (by omega)) (natF_iter_eq_zero (natW_PhiN m))

/-- The same at an admissible family, at time `0` (other times by translation, `PhiOn_comp_add`). -/
theorem PhiOn_local_antideriv {m : ℕ} (hm : 1 ≤ m) {H : ℝ → 𝕄} (hH : Adm H) :
    PhiOn univ H m 0 = -(∑ r ∈ Finset.range (m + 1),
      ((2 : ℝ) ^ (r + 1) * ((2 * m - r - 1).factorial : ℝ) / (((r + 1).factorial : ℝ) * ((2 * m).factorial : ℝ)))
        • natD^[r] (natF^[r + 1] (natD (PhiN (d := d) m)))).1 H := by
  have h := congrArg (fun w : natSub (d := d) ↦ w.1 H) (PhiN_local_antideriv (d := d) hm)
  simp only at h
  rw [PhiN_apply m hH] at h
  simpa only [Submodule.coe_neg, Pi.neg_apply] using h

end RoundedClocksExt
