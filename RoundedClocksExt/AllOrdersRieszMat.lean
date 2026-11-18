/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersRiesz

/-!
# Target H2: eigenprojections are smooth functions of the matrix (several parameters)

`AllOrdersRiesz` proves that the eigenprojections of a smooth Hermitian family of one real parameter are smooth
where the spectrum is simple. The diagonal step of the linear recursion needs the same for families with an
arbitrary normed parameter space. This file proves the statement on matrix space itself and composes.

* `contDiffAt_riesz_mat`: `M ↦ ∮_{|z−c|=r} (z − M)⁻¹ dz` is `C^n` at every `M₀` whose spectrum avoids the circle
  (same bump retraction as `contDiffAt_riesz`, now on the finite-dimensional space of matrices).
* `exists_smooth_eigProj`: at a Hermitian `M₀` with simple spectrum there is a `C^∞` function `g` on matrix space
  with `g M = P_i(M)` for every Hermitian `M` near `M₀`.
* `eigProjF`: `P_i(M)` for Hermitian `M` (zero otherwise); `contDiff_eigProjF_comp`: for every smooth family
  `G : E → 𝕄` of Hermitian matrices with simple spectrum (any normed space `E`), `e ↦ P_i(G e)` is `C^∞`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix Metric MeasureTheory Filter
open UnitaryProducts

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **The Riesz integral is a smooth function of the matrix.** If `z − M₀` is invertible on the circle
`|z − c| = r`, then `M ↦ ∮_{|z−c|=r} (z − M)⁻¹ dz` is `C^n` at `M₀`. -/
theorem contDiffAt_riesz_mat {n : ℕ} {M0 : 𝕄} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hunit : ∀ z ∈ sphere c r, IsUnit (z • (1 : 𝕄) - M0)) :
    ContDiffAt ℝ n (fun M : 𝕄 ↦ ∮ z in C(c, r), Ring.inverse (z • (1 : 𝕄) - M)) M0 := by
  have hev : ∀ᶠ M in 𝓝 M0, ∀ z ∈ sphere c r, IsUnit (z • (1 : 𝕄) - M) := by
    refine (isCompact_sphere c r).eventually_forall_of_forall_eventually fun z hz ↦ ?_
    have hcont : Continuous fun p : 𝕄 × ℂ ↦ p.2 • (1 : 𝕄) - p.1 :=
      (continuous_snd.smul continuous_const).sub continuous_fst
    exact (hcont.continuousAt (x := (M0, z))).eventually_mem (Units.isOpen.mem_nhds
      (show (M0, z).2 • (1 : 𝕄) - (M0, z).1 ∈ {x : 𝕄 | IsUnit x} from hunit z hz))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨χ, hχi, hχo⟩ : ∃ χ : ContDiffBump (0 : 𝕄), χ.rIn = δ / 2 ∧ χ.rOut = δ :=
    ⟨⟨δ / 2, δ, by positivity, by linarith⟩, rfl, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : 𝕄 → 𝕄, ρ = fun M ↦ M0 + χ (M - M0) • (M - M0) := ⟨_, rfl⟩
  have hρsm : ContDiff ℝ n ρ := by
    rw [hρ]
    exact contDiff_const.add ((χ.contDiff.comp (contDiff_id.sub contDiff_const)).smul
      (contDiff_id.sub contDiff_const))
  have hρin : ∀ M, dist (ρ M) M0 < δ := by
    intro M
    rw [hρ, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
    by_cases hs : ‖M - M0‖ < δ
    · calc χ (M - M0) * ‖M - M0‖ ≤ 1 * ‖M - M0‖ := mul_le_mul_of_nonneg_right χ.le_one (norm_nonneg _)
        _ < δ := by linarith
    · rw [χ.zero_of_le_dist (by rw [hχo, dist_zero_right]; exact not_lt.mp hs), zero_mul]
      exact hδ
  have hρeq : ∀ᶠ M in 𝓝 M0, ρ M = M := by
    filter_upwards [Metric.ball_mem_nhds M0 (by positivity : (0 : ℝ) < δ / 2)] with M hs
    have hmem : M - M0 ∈ closedBall (0 : 𝕄) χ.rIn := by
      rw [hχi, mem_closedBall, dist_zero_right]
      rw [mem_ball, dist_eq_norm] at hs
      exact hs.le
    rw [hρ]
    simp only
    rw [χ.one_of_mem_closedBall hmem, one_smul]
    abel
  have hunitρ : ∀ p : 𝕄 × ℝ, IsUnit (circleMap c r p.2 • (1 : 𝕄) - ρ p.1) := fun p ↦
    hball (hρin p.1) _ (circleMap_mem_sphere c hr.le p.2)
  have hM : ContDiff ℝ n (fun p : 𝕄 × ℝ ↦ circleMap c r p.2 • (1 : 𝕄) - ρ p.1) :=
    (((contDiff_circleMap c r).comp contDiff_snd).smul contDiff_const).sub (hρsm.comp contDiff_fst)
  have hinv : ContDiff ℝ n (fun p : 𝕄 × ℝ ↦ Ring.inverse (circleMap c r p.2 • (1 : 𝕄) - ρ p.1)) :=
    contDiff_iff_contDiffAt.mpr fun p ↦
      ContDiffAt.comp (g := (Ring.inverse : 𝕄 → 𝕄)) p
        (contDiffAt_ringInverse (𝕜 := ℝ) (R := 𝕄) (n := n) (hunitρ p).unit) hM.contDiffAt
  have hd : ContDiff ℝ n (fun p : 𝕄 × ℝ ↦ deriv (circleMap c r) p.2) := by
    simp only [deriv_circleMap]
    exact ((contDiff_circleMap 0 r).comp contDiff_snd).mul contDiff_const
  have hint := contDiff_parametric_integral_of_contDiff (E := 𝕄) n (hd.smul hinv) 0 (2 * π)
  refine hint.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hρeq] with M hs
  show (∮ z in C(c, r), Ring.inverse (z • (1 : 𝕄) - M)) = ∫ θ in (0:ℝ)..2 * π,
    deriv (circleMap c r) θ • Ring.inverse (circleMap c r θ • (1 : 𝕄) - ρ M)
  rw [hs]
  rfl

/-- **Eigenprojections are smooth on matrix space near a simple Hermitian matrix.** At a Hermitian `M₀` with simple
spectrum, for every index `i` there are a `C^∞` function `g` on matrices and `ε > 0` with `g M = P_i(M)` for every
Hermitian `M` with `‖M − M₀‖ < ε`. -/
theorem exists_smooth_eigProj {M0 : 𝕄} (hM0 : M0.IsHermitian)
    (hsimple : ∀ p q, p ≠ q → hM0.eigenvalues p ≠ hM0.eigenvalues q) (i : Fin d) :
    ∃ g : 𝕄 → 𝕄, ContDiffAt ℝ ∞ g M0 ∧ ∃ ε > 0, ∀ M (hM : M.IsHermitian), ‖M - M0‖ < ε →
      eigProj hM i = g M := by
  set lam := hM0.eigenvalues with hlam
  obtain ⟨r, hr, hgap⟩ : ∃ r : ℝ, 0 < r ∧ ∀ q, q ≠ i → 2 * r ≤ |lam q - lam i| := by
    by_cases hne : (Finset.univ.filter (· ≠ i)).Nonempty
    · obtain ⟨q0, hq0, hmin⟩ := Finset.exists_min_image _ (fun q ↦ |lam q - lam i|) hne
      have hq0i : q0 ≠ i := (Finset.mem_filter.mp hq0).2
      refine ⟨|lam q0 - lam i| / 2, by
        have := abs_pos.mpr (sub_ne_zero.mpr (hsimple q0 i hq0i)); positivity, fun q hq ↦ ?_⟩
      have := hmin q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩)
      linarith
    · refine ⟨1, one_pos, fun q hq ↦ absurd ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩⟩ hne⟩
  have hdist : ∀ (x y : ℝ), dist (x : ℂ) (y : ℂ) = |x - y| := fun x y ↦ by
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  -- for Hermitian `M` within `r/2` of `M₀`, only `λ_i(M)` lies inside the circle `|z − λ_i(M₀)| = r`
  have hloc : ∀ M (hM : M.IsHermitian), ‖M - M0‖ < r / 2 →
      (∀ q, dist ((hM.eigenvalues q : ℝ) : ℂ) ((lam i : ℝ) : ℂ) ≠ r) ∧
      ∀ q, (dist ((hM.eigenvalues q : ℝ) : ℂ) ((lam i : ℝ) : ℂ) < r ↔ q = i) := by
    intro M hM hs
    have hW : ∀ q, |hM.eigenvalues q - lam q| < r / 2 := fun q ↦
      (abs_eigenvalues_sub_le hM hM0 q).trans_lt hs
    have key : ∀ q, q ≠ i → r < |hM.eigenvalues q - lam i| := by
      intro q hq
      have h1 := hW q
      have h2 := hgap q hq
      have h3 : |lam q - lam i| ≤ |hM.eigenvalues q - lam i| + |hM.eigenvalues q - lam q| := by
        calc |lam q - lam i| = |(hM.eigenvalues q - lam i) - (hM.eigenvalues q - lam q)| := by ring_nf
          _ ≤ _ := abs_sub _ _
      linarith
    refine ⟨fun q h ↦ ?_, fun q ↦ ?_⟩
    · rw [hdist] at h
      by_cases hq : q = i
      · subst hq; have := hW q; linarith
      · have := key q hq; linarith
    · rw [hdist]
      constructor
      · intro h; by_contra hq; have := key q hq; linarith
      · rintro rfl; have := hW q; linarith
  have hunit : ∀ z ∈ sphere ((lam i : ℝ) : ℂ) r, IsUnit (z • (1 : 𝕄) - M0) := fun z hz ↦
    (isUnit_smul_one_sub_iff hM0 z).mpr fun p hp ↦ by
      rw [mem_sphere, hp] at hz
      exact (hloc M0 hM0 (by rw [sub_self, norm_zero]; positivity)).1 p hz
  refine ⟨fun M ↦ (2 * π * I : ℂ)⁻¹ • ∮ z in C(((lam i : ℝ) : ℂ), r), Ring.inverse (z • (1 : 𝕄) - M),
    contDiffAt_infty.mpr fun n ↦ (contDiffAt_riesz_mat (n := n) hr hunit).const_smul _, r / 2, by positivity,
    fun M hM hs ↦ ?_⟩
  obtain ⟨hoff, hin⟩ := hloc M hM hs
  change eigProj hM i = (2 * π * I : ℂ)⁻¹ • ∮ z in C(((lam i : ℝ) : ℂ), r), Ring.inverse (z • (1 : 𝕄) - M)
  rw [circleIntegral_resolvent hM _ hr hoff, Finset.smul_sum, Finset.sum_eq_single i]
  · rw [if_pos ((hin i).mpr rfl), smul_smul, inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]),
      one_smul]
  · intro q _ hq
    rw [if_neg (fun h ↦ hq ((hin q).mp h)), zero_smul, smul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

open Classical in
/-- The `i`-th eigenprojection of a Hermitian matrix (zero for non-Hermitian input). -/
def eigProjF (M : 𝕄) (i : Fin d) : 𝕄 := if h : M.IsHermitian then eigProj h i else 0

theorem eigProjF_of_herm {M : 𝕄} (h : M.IsHermitian) (i : Fin d) : eigProjF M i = eigProj h i := dif_pos h

/-- Hermitian with simple spectrum. -/
def SimpleHerm (M : 𝕄) : Prop :=
  ∃ h : M.IsHermitian, ∀ p q, p ≠ q → h.eigenvalues p ≠ h.eigenvalues q

/-- **Eigenprojections along smooth families with several parameters.** For every normed space `E` and every `C^∞`
family `G : E → 𝕄` of Hermitian matrices with simple spectrum, `e ↦ P_i(G e)` is `C^∞`. -/
theorem contDiff_eigProjF_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → 𝕄}
    (hG : ContDiff ℝ ∞ G) (hs : ∀ e, SimpleHerm (G e)) (i : Fin d) :
    ContDiff ℝ ∞ (fun e ↦ eigProjF (G e) i) := by
  refine contDiff_iff_contDiffAt.mpr fun e0 ↦ ?_
  obtain ⟨h0, hsim⟩ := hs e0
  obtain ⟨g, hg, ε, hε, hgeq⟩ := exists_smooth_eigProj h0 hsim i
  refine (hg.comp e0 hG.contDiffAt).congr_of_eventuallyEq ?_
  have hc := (hG.continuous.tendsto e0).eventually (Metric.ball_mem_nhds (G e0) hε)
  filter_upwards [hc] with e he
  obtain ⟨he', _⟩ := hs e
  rw [dist_eq_norm] at he
  change eigProjF (G e) i = g (G e)
  rw [eigProjF_of_herm he', hgeq _ he' he]

end RoundedClocksExt
