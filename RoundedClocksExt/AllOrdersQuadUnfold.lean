/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersQuadResponse

/-!
# Target G2, second order in the coupling: the coupling derivative of the cell generators

`hasDerivAt_linG_succ_zero` left the term `∂_δ ũ_{n+1}` (the coupling derivative of the generator of the cell
step) unexpanded. This file expands it. The generator is `ũ_m(σ) = e^{iσ(H₀+δh(s))} v_m(δ, σ) e^{-iσ(H₀+δh(s))}`
with `v_m(δ, σ) = σᵐ/m! h⁽ᵐ⁾(s) + Σ_{l=1}^{m} σ^{m-l}/(m-l)! ∂_s^{m-l} Ψ_l(δ, s)`. Its `δ`-derivative at `0`
is the product rule applied to the three factors. The `δ`-derivative of the middle factor is the same expression
with every `Ψ_l` replaced by `∂_δ Ψ_l(0, ·)`: the coupling derivative and the `s`-derivatives commute
(`hasDerivAt_iteratedDeriv_param`, symmetry of second derivatives). For the recursion this means: the
second-order coefficients `q_l = ∂_δ G_l(0, ·)` of the earlier corrections enter the step for `q_{n+1}` through
their `s`-derivatives, linearly, exactly like the first-order coefficients enter the first-order step.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- For jointly smooth `F`, the coupling derivative of `∂_s^k F(δ, s)` is `∂_s^k` of the coupling
derivative (written with the partial derivative `fderiv F (δ₀, s) (1, 0)`). -/
theorem hasDerivAt_iteratedDeriv_param_fderiv (k : ℕ) :
    ∀ {F : ℝ × ℝ → 𝕄}, ContDiff ℝ ∞ F → ∀ δ₀ s₀,
      HasDerivAt (fun δ ↦ iteratedDeriv k (fun s ↦ F (δ, s)) s₀)
        (iteratedDeriv k (fun s ↦ fderiv ℝ F (δ₀, s) (1, 0)) s₀) δ₀ := by
  induction k with
  | zero =>
    intro F hF δ₀ s₀
    simp only [iteratedDeriv_zero]
    exact ((hF.differentiable (by simp)) (δ₀, s₀)).hasFDerivAt.comp_hasDerivAt δ₀
      ((hasDerivAt_id δ₀).prodMk (hasDerivAt_const δ₀ s₀))
  | succ k ih =>
    intro F hF δ₀ s₀
    have hdd : ∀ p v, HasFDerivAt (fun p ↦ fderiv ℝ F p v) ((fderiv ℝ (fderiv ℝ F) p).flip v) p := by
      intro p v
      have h2 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) p) p :=
        ((hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p).hasFDerivAt
      simpa using h2.clm_apply (hasFDerivAt_const v p)
    have hsymm : ∀ p v w, fderiv ℝ (fderiv ℝ F) p v w = fderiv ℝ (fderiv ℝ F) p w v :=
      fun p ↦ (hF.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.2 le_top))
    have hd : ∀ δ s, HasDerivAt (fun s ↦ F (δ, s)) (fderiv ℝ F (δ, s) (0, 1)) s := fun δ s ↦
      ((hF.differentiable (by simp)) (δ, s)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_const s δ).prodMk (hasDerivAt_id s))
    have hderiv : ∀ δ, deriv (fun s ↦ F (δ, s)) = fun s ↦ fderiv ℝ F (δ, s) (0, 1) :=
      fun δ ↦ funext fun s ↦ (hd δ s).deriv
    have hF1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ fderiv ℝ F p (0, 1)) :=
      (contDiff_infty_iff_fderiv.1 hF).2.clm_apply contDiff_const
    have hswap : deriv (fun s ↦ fderiv ℝ F (δ₀, s) (1, 0)) =
        fun s ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ F p (0, 1)) (δ₀, s) (1, 0) := by
      funext s
      have h1 : HasDerivAt (fun s ↦ fderiv ℝ F (δ₀, s) (1, 0))
          ((fderiv ℝ (fderiv ℝ F) (δ₀, s)).flip (1, 0) (0, 1)) s :=
        (hdd (δ₀, s) (1, 0)).comp_hasDerivAt s ((hasDerivAt_const s δ₀).prodMk (hasDerivAt_id s))
      rw [h1.deriv, (hdd (δ₀, s) (0, 1)).fderiv]
      simp only [ContinuousLinearMap.flip_apply]
      exact hsymm _ _ _
    simp_rw [iteratedDeriv_succ', hderiv, hswap]
    exact ih hF1 δ₀ s₀

/-- The same in `deriv` form: `∂_δ ∂_s^k F(δ₀, s₀) = ∂_s^k (∂_δ F(δ₀, ·))(s₀)`. -/
theorem hasDerivAt_iteratedDeriv_param (k : ℕ) {F : ℝ × ℝ → 𝕄} (hF : ContDiff ℝ ∞ F) (δ₀ s₀ : ℝ) :
    HasDerivAt (fun δ ↦ iteratedDeriv k (fun s ↦ F (δ, s)) s₀)
      (iteratedDeriv k (fun s ↦ deriv (fun δ ↦ F (δ, s)) δ₀) s₀) δ₀ := by
  have he : (fun s ↦ deriv (fun δ ↦ F (δ, s)) δ₀) = fun s ↦ fderiv ℝ F (δ₀, s) (1, 0) := by
    funext s
    exact (((hF.differentiable (by simp)) (δ₀, s)).hasFDerivAt.comp_hasDerivAt δ₀
      ((hasDerivAt_id δ₀).prodMk (hasDerivAt_const δ₀ s))).deriv
  rw [he]
  exact hasDerivAt_iteratedDeriv_param_fderiv k hF δ₀ s₀

/-- **The coupling derivative of the cell generator, unfolded.** For a jointly smooth family `Ψ_l(δ, s)`,
at `δ = 0` the derivative of `ũ_m(σ) = e^{iσ(H₀+δh(s))} v_m(δ, σ) e^{-iσ(H₀+δh(s))}` is
`(E'(-σ) v_m(0, σ) + e^{iσH₀} v'_m(σ)) e^{-iσH₀} + e^{iσH₀} v_m(0, σ) E'(σ)`, where
`E'(τ) = ∂_δ e^{-iτ(H₀+δh(s))}|₀` and `v'_m(σ) = Σ_{l=1}^{m} σ^{m-l}/(m-l)! ∂_s^{m-l}(∂_δ Ψ_l(0, ·))(s)`:
the second-order coefficients of the earlier corrections enter linearly through their `s`-derivatives. -/
theorem hasDerivAt_linU_zero {h : ℝ → 𝕄} (H₀ : 𝕄) {Ψ : ℕ → ℝ × ℝ → 𝕄}
    (hΨ : ∀ l, ContDiff ℝ ∞ (Ψ l)) (m : ℕ) (s σ : ℝ) :
    HasDerivAt (fun δ ↦ linU H₀ h (fun l s' ↦ Ψ l (δ, s')) δ s m σ)
      ((deriv (fun δ : ℝ ↦ evol (H₀ + δ • h s) (-σ)) 0 * vCoeff h (fun l s' ↦ Ψ l (0, s')) m s σ +
          evol H₀ (-σ) * ∑ l ∈ Finset.Icc 1 m, ((σ ^ (m - l) / (m - l).factorial : ℝ) : ℂ) •
            iteratedDeriv (m - l) (fun s' ↦ deriv (fun δ ↦ Ψ l (δ, s')) 0) s) * evol H₀ σ +
        evol H₀ (-σ) * vCoeff h (fun l s' ↦ Ψ l (0, s')) m s σ *
          deriv (fun δ : ℝ ↦ evol (H₀ + δ • h s) σ) 0) 0 := by
  have hE : ∀ τ : ℝ, HasDerivAt (fun δ : ℝ ↦ evol (H₀ + δ • h s) τ)
      (deriv (fun δ : ℝ ↦ evol (H₀ + δ • h s) τ) 0) 0 := by
    intro τ
    have hc := contDiff_evol_param' (E := ℝ) (H := fun δ : ℝ ↦ H₀ + δ • h s)
      (contDiff_const.add (contDiff_id.smul contDiff_const)) (g := fun _ ↦ τ) contDiff_const
    exact ((hc.comp (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ))))).differentiable (by simp) 0).hasDerivAt
  have hv : HasDerivAt (fun δ ↦ vCoeff h (fun l s' ↦ Ψ l (δ, s')) m s σ)
      (∑ l ∈ Finset.Icc 1 m, ((σ ^ (m - l) / (m - l).factorial : ℝ) : ℂ) •
        iteratedDeriv (m - l) (fun s' ↦ deriv (fun δ ↦ Ψ l (δ, s')) 0) s) 0 := by
    unfold vCoeff
    have hs := HasDerivAt.fun_sum (u := Finset.Icc 1 m) fun l _ ↦
      (hasDerivAt_iteratedDeriv_param (m - l) (hΨ l) 0 s).const_smul
        (((σ ^ (m - l) / (m - l).factorial : ℝ) : ℂ))
    simpa using hs.const_add (((σ ^ m / m.factorial : ℝ) : ℂ) • iteratedDeriv m h s)
  have hp := ((hE (-σ)).mul hv).mul (hE σ)
  unfold linU conjH
  convert hp using 1
  simp only [Pi.mul_apply, zero_smul, add_zero]

/-- **One step of the second-order recursion, fully unfolded.** Under the hypotheses of
`hasDerivAt_linG_succ_zero`, the coupling derivative at `0` of the generator `ũ_{n+1}` in that step is
given by `hasDerivAt_linU_zero` with `∂_δ Ψ_l(0, ·) = q_l` for `l ≤ n` (the second-order coefficients of
the earlier corrections, `q_l = ∂_δ G_l(0, ·)`) and `0` for `l = n + 1`. Together with
`hasDerivAt_linG_succ_zero` this is a linear recursion for `q_{n+1}` whose only inverse is `S(ad_{H₀})⁻¹`. -/
theorem deriv_linU_trunc_zero {h : ℝ → 𝕄} (hh : ContDiff ℝ ∞ h) (H₀ : 𝕄)
    {ι : (𝕄 →L[ℝ] 𝕄) → (𝕄 →L[ℝ] 𝕄)} (hι : ContDiff ℝ ∞ ι) (n m : ℕ) (s σ : ℝ) :
    deriv (fun δ ↦ linU H₀ h (truncLinG H₀ h ι (n + 1) δ) δ s m σ) 0 =
      (deriv (fun δ : ℝ ↦ evol (H₀ + δ • h s) (-σ)) 0 *
            vCoeff h (truncLinG H₀ h ι (n + 1) 0) m s σ +
          evol H₀ (-σ) * ∑ l ∈ Finset.Icc 1 m, ((σ ^ (m - l) / (m - l).factorial : ℝ) : ℂ) •
            iteratedDeriv (m - l)
              (fun s' ↦ if l < n + 1 then deriv (fun δ ↦ linG H₀ h ι l δ s') 0 else 0) s) *
          evol H₀ σ +
        evol H₀ (-σ) * vCoeff h (truncLinG H₀ h ι (n + 1) 0) m s σ *
          deriv (fun δ : ℝ ↦ evol (H₀ + δ • h s) σ) 0 := by
  have hΨ : ∀ l, ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ truncLinG H₀ h ι (n + 1) p.1 l p.2) := by
    intro l
    unfold truncLinG
    split_ifs with hl
    · exact contDiff_linG hh H₀ hι l
    · exact contDiff_const
  have hd := (hasDerivAt_linU_zero (h := h) H₀ hΨ m s σ).deriv
  refine hd.trans ?_
  congr 4
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  congr 2
  funext s'
  unfold truncLinG
  split_ifs <;> simp

end RoundedClocksExt
