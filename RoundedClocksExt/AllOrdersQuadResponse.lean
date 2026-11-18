/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersLinearGapDeriv

/-!
# Target G2, second order in the coupling: the two factors of the recursion step

Along `H = H₀ + δ h`, the corrections are `Φₙ = δ G_n(δ, ·)` (`Phi_linFam_eq_linG`). The second-order part of
`Φₙ` is `∂_δ G_n(0, ·)`. One step of the recursion for `G_{n+1}` multiplies the inverse cell average at
`H₀ + δ h(s)` with the cell integral of the generators times the Dyson factors of `δ ũ`. This file
differentiates the two `δ`-dependent factors at `δ = 0`:

* the Dyson factor (`hasDerivAt_dysonG_smul_succ`): `d/dδ|₀ U_{q+1}[δ g](τ) = -i ∫_{-1/2}^{τ} g_{q+1}(0, σ) dσ`
  (only the one-generator word survives; all higher words carry `δ²`);
* the inverse cell average (`hasDerivAt_cellAvgInv_line`): `d/dδ|₀ S(ad_{H₀+δX})⁻¹ = -S⁻¹ (DS·X) S⁻¹`
  at `H₀`, under invertibility of `S(ad_{H₀})` only (non-aliasing at `H₀`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **The Dyson factor to first order in `δ`.** For a jointly smooth generator family `g m (δ, σ)`,
`d/dδ|₀ U_{q+1}[δ g(δ, ·)](τ) = -i ∫_{-1/2}^{τ} g_{q+1}(0, σ) dσ`. -/
theorem hasDerivAt_dysonG_smul_succ {g : ℕ → ℝ × ℝ → 𝕄} (hg : ∀ m, ContDiff ℝ ∞ (g m)) (q : ℕ)
    (τ : ℝ) :
    HasDerivAt (fun δ : ℝ ↦ dysonG (fun m σ ↦ δ • g m (δ, σ)) (q + 1) τ)
      ((-I) • ∫ σ in (-1 / 2 : ℝ)..τ, g (q + 1) (0, σ)) 0 := by
  set F : ℝ → 𝕄 := fun δ ↦ (-I) • ∫ σ in (-1 / 2 : ℝ)..τ, ∑ m ∈ Finset.range (q + 1),
    g (m + 1) (δ, σ) * dysonG (fun m σ ↦ δ • g m (δ, σ)) (q - m) σ with hFdef
  have hrw : (fun δ : ℝ ↦ dysonG (fun m σ ↦ δ • g m (δ, σ)) (q + 1) τ) = fun δ ↦ δ • F δ := by
    funext δ
    exact dysonG_smul_succ (fun m σ ↦ g m (δ, σ)) δ q τ
  have hD : ∀ j, ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ dysonG (fun m σ ↦ p.1 • g m (p.1, σ)) j p.2) :=
    contDiff_dysonG_param (E := ℝ) (g := fun m p ↦ p.1 • g m p) fun m ↦ contDiff_fst.smul (hg m)
  have hG : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ ∑ m ∈ Finset.range (q + 1),
      g (m + 1) p * dysonG (fun m σ ↦ p.1 • g m (p.1, σ)) (q - m) p.2) :=
    ContDiff.sum fun m _ ↦ (hg (m + 1)).mul (hD (q - m))
  have hF : ContDiff ℝ ∞ F :=
    (contDiff_parametric_integral (E := ℝ) hG (-1 / 2) τ).const_smul (-I)
  have hd := (hasDerivAt_id (0 : ℝ)).smul ((hF.differentiable (by simp)) 0).hasDerivAt
  rw [hrw]
  convert hd using 1
  simp only [id, zero_smul, zero_add, one_smul, hFdef]
  congr 1
  refine intervalIntegral.integral_congr fun σ _ ↦ ?_
  simp only [dysonG_zero_gen]
  rw [Finset.sum_eq_single q]
  · simp
  · intro m hm hne
    have := Finset.mem_range.mp hm
    rw [if_neg (by omega), mul_zero]
  · intro hn
    exact absurd (Finset.mem_range.mpr (by omega)) hn

/-- **The inverse cell average to first order along a line.** If `S(ad_{H₀})` is invertible (non-aliasing
at `H₀`), then `d/dδ|₀ S(ad_{H₀+δX})⁻¹ = -S(ad_{H₀})⁻¹ (d/dδ|₀ S(ad_{H₀+δX})) S(ad_{H₀})⁻¹`. -/
theorem hasDerivAt_cellAvgInv_line {H₀ : 𝕄} (hu : IsUnit (cellAvgL H₀)) (X : 𝕄) :
    HasDerivAt (fun δ : ℝ ↦ cellAvgInv (H₀ + δ • X))
      (-(cellAvgInv H₀ * deriv (fun δ : ℝ ↦ cellAvgL (H₀ + δ • X)) 0 * cellAvgInv H₀)) 0 := by
  have hcd : ContDiff ℝ ∞ (fun δ : ℝ ↦ cellAvgL (H₀ + δ • X)) :=
    (contDiff_cellAvgL_mat (d := d)).comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  set A : ℝ → 𝕄 →L[ℝ] 𝕄 := fun δ ↦ cellAvgL (H₀ + δ • X) with hAdef
  set A' := deriv A 0
  have hc : HasDerivAt A A' 0 := ((hcd.differentiable (by simp)) (0 : ℝ)).hasDerivAt
  have hA0 : A 0 = cellAvgL H₀ := by simp [hAdef]
  have hu0 : IsUnit (A 0) := by rw [hA0]; exact hu
  have hdB :=
    DifferentiableAt.inverse (𝕜 := ℝ) (h := A) ((hcd.differentiable (by simp)) (0 : ℝ)) hu0
  have hB := hdB.hasDerivAt
  set B' := deriv (fun δ ↦ Ring.inverse (A δ)) 0
  have hU : ∀ᶠ y in 𝓝 (A 0), IsUnit y := by
    have h := (Units.isOpen (R := 𝕄 →L[ℝ] 𝕄)).mem_nhds (x := A 0) (by exact hu0)
    exact h
  have hunit : ∀ᶠ δ in 𝓝 (0 : ℝ), IsUnit (A δ) := hcd.continuous.continuousAt.eventually hU
  have hmul := hc.mul hB
  have hone : (fun δ ↦ A δ * Ring.inverse (A δ)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ 1 := by
    filter_upwards [hunit] with δ hδ
    exact Ring.mul_inverse_cancel _ hδ
  have hz : A' * Ring.inverse (A 0) + A 0 * B' = 0 :=
    hmul.unique ((hasDerivAt_const (0 : ℝ) (1 : 𝕄 →L[ℝ] 𝕄)).congr_of_eventuallyEq hone)
  have hinv0 : Ring.inverse (A 0) * A 0 = 1 := Ring.inverse_mul_cancel _ hu0
  have hB'eq : B' = -(Ring.inverse (A 0) * A' * Ring.inverse (A 0)) := by
    have h3 : Ring.inverse (A 0) * (A' * Ring.inverse (A 0) + A 0 * B') = 0 := by rw [hz, mul_zero]
    rw [mul_add, ← mul_assoc, ← mul_assoc, hinv0, one_mul] at h3
    exact eq_neg_of_add_eq_zero_right h3
  have hfin : HasDerivAt (fun δ ↦ Ring.inverse (A δ)) (-(Ring.inverse (A 0) * A' * Ring.inverse (A 0))) 0 :=
    hB'eq ▸ hB
  rw [hA0] at hfin
  exact hfin

/-- Differentiation under the integral sign in a real parameter, with the pointwise derivative supplied. -/
theorem hasDerivAt_integral_param {G : ℝ × ℝ → 𝕄} (hG : ContDiff ℝ ∞ G) {G' : ℝ → 𝕄} (a b δ₀ : ℝ)
    (hG' : ∀ σ, HasDerivAt (fun δ ↦ G (δ, σ)) (G' σ) δ₀) :
    HasDerivAt (fun δ ↦ ∫ σ in a..b, G (δ, σ)) (∫ σ in a..b, G' σ) δ₀ := by
  have hF := (hasFDerivAt_parametric_integral (E := ℝ) hG a b δ₀).hasDerivAt
  have hL : Continuous (fun σ : ℝ ↦ (fderiv ℝ G (δ₀, σ)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) :=
    ((hG.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)).clm_comp
      continuous_const
  rw [ContinuousLinearMap.intervalIntegral_apply (hL.intervalIntegrable a b)] at hF
  convert hF using 1
  refine intervalIntegral.integral_congr fun σ _ ↦ ?_
  have hd : HasDerivAt (fun δ ↦ G (δ, σ))
      (((fderiv ℝ G (δ₀, σ)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) 1) δ₀ :=
    (((hG.differentiable (by simp)) (δ₀, σ)).hasFDerivAt.comp δ₀
      (hasFDerivAt_prodMk_left δ₀ σ)).hasDerivAt
  exact (hG' σ).unique hd

/-- **One step of the second-order recursion.** Along `H₀ + δh` with `S(ad_{H₀})` invertible, and `ι`
smooth and equal to the inverse cell average near `δ = 0` at the sample `s`, the `δ`-derivative at `0` of
`G_{n+1}(δ, s)` (the coefficient of `δ²` in `Φ_{n+1}`) is
`-i (d/dδ|₀ S⁻¹) (-i ∫ ũ_{n+1}) - i S⁻¹(-i ∫ (∂_δ ũ_{n+1} + Σ_{m<n} ũ_{m+1} · (-i ∫_{-1/2}^{σ} ũ_{n-m})))`,
all at `δ = 0`, with `S = S(ad_{H₀})` and `ũ_m(σ)` the generators of the step (`linU`). The only inverse
used is `S(ad_{H₀})⁻¹`: the step is the explicit division of the homological equation. -/
theorem hasDerivAt_linG_succ_zero {h : ℝ → 𝕄} (hh : ContDiff ℝ ∞ h) (H₀ : 𝕄)
    (hu : IsUnit (cellAvgL H₀)) {ι : (𝕄 →L[ℝ] 𝕄) → (𝕄 →L[ℝ] 𝕄)} (hι : ContDiff ℝ ∞ ι) (s : ℝ)
    (hιA : ∀ᶠ δ in 𝓝 (0 : ℝ), ι (cellAvgL (H₀ + δ • h s)) = cellAvgInv (H₀ + δ • h s)) (n : ℕ) :
    HasDerivAt (fun δ ↦ linG H₀ h ι (n + 1) δ s)
      ((-I) • (-(cellAvgInv H₀ * deriv (fun δ : ℝ ↦ cellAvgL (H₀ + δ • h s)) 0 * cellAvgInv H₀))
          ((-I) • ∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            linU H₀ h (truncLinG H₀ h ι (n + 1) 0) 0 s (n + 1) σ) +
        (-I) • cellAvgInv H₀ ((-I) • ∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          (deriv (fun δ ↦ linU H₀ h (truncLinG H₀ h ι (n + 1) δ) δ s (n + 1) σ) 0 +
            ∑ m ∈ Finset.range n, linU H₀ h (truncLinG H₀ h ι (n + 1) 0) 0 s (m + 1) σ *
              ((-I) • ∫ ρ in (-1 / 2 : ℝ)..σ,
                linU H₀ h (truncLinG H₀ h ι (n + 1) 0) 0 s (n - m) ρ)))) 0 := by
  -- the generators as jointly smooth functions of `(δ, σ)`
  obtain ⟨u, hudef⟩ : ∃ u : ℕ → ℝ × ℝ → 𝕄,
      u = fun m p ↦ linU H₀ h (truncLinG H₀ h ι (n + 1) p.1) p.1 s m p.2 := ⟨_, rfl⟩
  have hΨ : ∀ l, ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ truncLinG H₀ h ι (n + 1) p.1 l p.2) := by
    intro l
    unfold truncLinG
    split_ifs with hl
    · exact contDiff_linG hh H₀ hι l
    · exact contDiff_const
  have hu' : ∀ m, ContDiff ℝ ∞ (u m) := by
    intro m
    have hL := contDiff_linU hh H₀ hΨ m
    have hg : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (((p.1, s) : ℝ × ℝ), p.2)) :=
      (contDiff_fst.prodMk (contDiff_const (c := s))).prodMk contDiff_snd
    have hc := hL.comp hg
    rw [hudef]
    exact hc
  have hD : ∀ j, ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ dysonG (fun m σ ↦ p.1 • u m (p.1, σ)) j p.2) :=
    contDiff_dysonG_param (E := ℝ) (g := fun m p ↦ p.1 • u m p) fun m ↦ contDiff_fst.smul (hu' m)
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ × ℝ → 𝕄, G = fun p ↦ ∑ m ∈ Finset.range (n + 1),
      u (m + 1) p * dysonG (fun m σ ↦ p.1 • u m (p.1, σ)) (n - m) p.2 := ⟨_, rfl⟩
  have hG : ContDiff ℝ ∞ G := hGdef ▸ ContDiff.sum fun m _ ↦ (hu' (m + 1)).mul (hD (n - m))
  -- pointwise derivative of the integrand
  have hD0 : ∀ j σ, dysonG (fun m σ ↦ (0 : ℝ) • u m (0, σ)) j σ = if j = 0 then 1 else 0 := by
    intro j σ
    simp only [zero_smul]
    exact dysonG_zero_gen j σ
  have hdD : ∀ j σ, HasDerivAt (fun δ : ℝ ↦ dysonG (fun m σ ↦ δ • u m (δ, σ)) j σ)
      (if j = 0 then 0 else (-I) • ∫ ρ in (-1 / 2 : ℝ)..σ, u j (0, ρ)) 0 := by
    intro j σ
    cases j with
    | zero => simp only [dysonG_zero, if_true]; exact hasDerivAt_const _ _
    | succ q => simpa using hasDerivAt_dysonG_smul_succ hu' q σ
  have hdu : ∀ m σ, HasDerivAt (fun δ : ℝ ↦ u m (δ, σ)) (deriv (fun δ : ℝ ↦ u m (δ, σ)) 0) 0 :=
    fun m σ ↦ (((hu' m).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
      0).hasDerivAt
  have hdG : ∀ σ, HasDerivAt (fun δ ↦ G (δ, σ))
      (deriv (fun δ : ℝ ↦ u (n + 1) (δ, σ)) 0 + ∑ m ∈ Finset.range n, u (m + 1) (0, σ) *
        ((-I) • ∫ ρ in (-1 / 2 : ℝ)..σ, u (n - m) (0, ρ))) 0 := by
    intro σ
    rw [hGdef]
    have hs := HasDerivAt.fun_sum (u := Finset.range (n + 1)) fun m _ ↦ (hdu (m + 1) σ).mul (hdD (n - m) σ)
    convert hs using 1
    rw [Finset.sum_range_succ, Nat.sub_self]
    simp only [hD0, if_true, mul_one, mul_zero, add_zero]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have := Finset.mem_range.mp hm
      rw [if_neg (by omega), if_neg (by omega), mul_zero, zero_add]
  have hJ := hasDerivAt_integral_param hG (-1 / 2) (1 / 2) 0 hdG
  -- the inverse factor
  have hB := hasDerivAt_cellAvgInv_line hu (h s)
  have hmain := (hB.clm_apply (hJ.const_smul (-I))).const_smul (-I)
  have hEq : (fun δ ↦ linG H₀ h ι (n + 1) δ s) =ᶠ[𝓝 0]
      fun δ ↦ (-I) • cellAvgInv (H₀ + δ • h s) ((-I) • ∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), G (δ, σ)) := by
    filter_upwards [hιA] with δ hδ
    rw [linG_succ, hδ, hGdef, hudef]
  have hG0 : ∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), G (0, σ) =
      ∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), u (n + 1) (0, σ) := by
    refine intervalIntegral.integral_congr fun σ _ ↦ ?_
    simp only [hGdef, hD0]
    rw [Finset.sum_eq_single n]
    · simp
    · intro m hm hne
      have := Finset.mem_range.mp hm
      rw [if_neg (by omega), mul_zero]
    · intro hn
      exact absurd (Finset.mem_range.mpr (by omega)) hn
  rw [hEq.hasDerivAt_iff]
  refine hmain.congr_deriv ?_
  rw [smul_add, zero_smul, add_zero, Pi.smul_apply, hG0, hudef]

/-- **Second-order response.** For `S(ad_{H₀})` invertible and `h` smooth, at every sample `s` there is a
smooth `ι`, equal to the inverse cell average along `H₀ + δh(s)` near `δ = 0`, such that
`Φₙ[H₀ + δh](s) = δ gₙ(s) + δ² qₙ(s) + o(δ²)` with `gₙ = linRec` (first order) and `qₙ = ∂_δ G_n(0, s)`,
whose recursion step is `hasDerivAt_linG_succ_zero`. -/
theorem quad_response (H₀ : 𝕄) (hunit : IsUnit (cellAvgL H₀)) {h : ℝ → 𝕄} (hh : ContDiff ℝ ∞ h)
    (s : ℝ) : ∃ ι : (𝕄 →L[ℝ] 𝕄) → (𝕄 →L[ℝ] 𝕄), ContDiff ℝ ∞ ι ∧
      (∀ᶠ δ in 𝓝 (0 : ℝ), ι (cellAvgL (H₀ + δ • h s)) = cellAvgInv (H₀ + δ • h s)) ∧
      ∀ n, (fun δ : ℝ ↦ Phi (linFam H₀ h δ) n s - δ • linRec H₀ h n s -
          (δ ^ 2) • deriv (fun δ ↦ linG H₀ h ι n δ s) 0) =o[𝓝 0] fun δ ↦ δ ^ 2 := by
  obtain ⟨ι, hι, r, hr, hιA⟩ := exists_smooth_inverse_near (cellAvgL H₀) hunit
  have hF : Continuous (fun p : ℝ × ℝ ↦ cellAvgL (H₀ + p.1 • h p.2)) :=
    (contDiff_cellAvgL_mat (d := d)).continuous.comp
      (continuous_const.add (continuous_fst.smul (hh.continuous.comp continuous_snd)))
  have hnhds : (fun p : ℝ × ℝ ↦ cellAvgL (H₀ + p.1 • h p.2)) ⁻¹' Metric.ball (cellAvgL H₀) r ∈
      𝓝 ((0 : ℝ), s) := by
    refine hF.continuousAt.preimage_mem_nhds ?_
    simp only [zero_smul, add_zero]
    exact Metric.ball_mem_nhds (α := 𝕄 →L[ℝ] 𝕄) (cellAvgL H₀) hr
  obtain ⟨ε, hε, hball⟩ := (Metric.mem_nhds_iff (α := ℝ × ℝ) (x := ((0 : ℝ), s))).1 hnhds
  have hιΩ : ∀ p ∈ Metric.ball ((0 : ℝ), s) ε,
      ι (cellAvgL (H₀ + p.1 • h p.2)) = cellAvgInv (H₀ + p.1 • h p.2) :=
    fun p hp ↦ hιA _ (Metric.mem_ball.1 (hball hp))
  have hmem : ∀ δ ∈ Metric.ball (0 : ℝ) ε, (δ, s) ∈ Metric.ball ((0 : ℝ), s) ε := by
    intro δ hδ
    refine Metric.mem_ball.2 ?_
    rw [Prod.dist_eq, dist_self]
    exact max_lt (Metric.mem_ball.1 hδ) hε
  refine ⟨ι, hι, ?_, fun n ↦ ?_⟩
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with δ hδ
    exact hιΩ (δ, s) (hmem δ hδ)
  have hEq : (fun δ : ℝ ↦ Phi (linFam H₀ h δ) n s) =ᶠ[𝓝 0] fun δ ↦ δ • linG H₀ h ι n δ s := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with δ hδ
    exact Phi_linFam_eq_linG hh H₀ ι Metric.isOpen_ball hιΩ n δ s (hmem δ hδ)
  have h0 : ι (cellAvgL H₀) = cellAvgInv H₀ := hιA _ (by rw [dist_self]; exact hr)
  have hG : HasDerivAt (fun δ : ℝ ↦ linG H₀ h ι n δ s) (deriv (fun δ : ℝ ↦ linG H₀ h ι n δ s) 0) 0 :=
    (((contDiff_linG hh H₀ hι n).comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by simp) 0).hasDerivAt
  have hlo := hG.isLittleO
  have hprod := (Asymptotics.isBigO_refl (fun δ : ℝ ↦ δ) (𝓝 (0 : ℝ))).smul_isLittleO hlo
  have hG0 : linG H₀ h ι n 0 s = linRec H₀ h n s := by rw [linG_zero_eq_linRec H₀ h h0 n]
  refine (hprod.congr' ?_ ?_)
  · filter_upwards [hEq] with δ hδ
    rw [hδ, ← hG0]
    simp only [sub_zero, smul_sub, ContinuousLinearMap.toSpanSingleton_apply, smul_smul, pow_two]
  · exact Filter.Eventually.of_forall fun δ ↦ by simp [pow_two]

end RoundedClocksExt
