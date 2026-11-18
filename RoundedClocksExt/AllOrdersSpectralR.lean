/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersRiesz

/-!
# Assumption (R) of resonance.tex gives the spectral data of Theorem `res`

resonance.tex states: "Under (R) the spectral projections are `C²`". `thm_res` takes the projections as data: `P_p`,
`P_p'`, `P_p''` on all of `ℝ`, with the projector relations, `P_p(0) = E_pp`, and `H = Σ λ_p P_p` with `C¹` eigenvalues.
Here the data are constructed from (R): `H ∈ C²(ℝ)` Hermitian with simple spectrum on `[0, 1]`.

* `eigProj_isHermitian`, `eigProj_mul`, `sum_eigProj`, `eq_sum_eigProj`: the algebra of the eigenprojections.
* **`spectral_data_R`**. Simple spectrum is open (Weyl), so it holds on a neighbourhood of `[0, 1]`. A bump
  reparametrization `φ`, equal to the identity on `[0, 1]`, maps `ℝ` into that neighbourhood. Then `H ∘ φ` has simple
  spectrum everywhere, and its eigenprojections and eigenvalues are `C²` (`contDiffAt_eigProj`,
  `contDiffAt_eigenvalue`). Conjugating by the eigenbasis `W` of `H(0)` normalizes `P_p(0) = E_pp`. On `[0, 1]` the data
  are `W*` times the eigenprojections of `H` itself, times `W`.

What remains to feed `thm_res` from (R) alone: move its conclusion for `W* (H ∘ φ) W` back to `H` (unitary conjugation of
the product and of the evolution, and `H ∘ φ = H` on `[0, 1]`), and build the fold data from the eigenvalue shifts `n`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real Matrix Metric Filter
open UnitaryProducts

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem isHermitian_single_one (p : Fin d) : (single p p (1 : ℂ) : 𝕄).IsHermitian := by
  rw [IsHermitian, conjTranspose_single, star_one]

theorem eigProj_isHermitian {A : 𝕄} (hA : A.IsHermitian) (p : Fin d) : (eigProj hA p).IsHermitian :=
  isHermitian_mul_mul_conjTranspose _ (isHermitian_single_one p)

/-- `eigProj hA` is the framework's canonical resolution `Killing.Resolution.ofHermitian hA`. -/
theorem eigProj_mul {A : 𝕄} (hA : A.IsHermitian) (p q : Fin d) :
    eigProj hA p * eigProj hA q = if p = q then eigProj hA p else 0 :=
  (Killing.Resolution.ofHermitian hA).mul_P p q

theorem sum_eigProj {A : 𝕄} (hA : A.IsHermitian) : ∑ p, eigProj hA p = 1 :=
  (Killing.Resolution.ofHermitian hA).sum_P

theorem eq_sum_eigProj {A : 𝕄} (hA : A.IsHermitian) :
    A = ∑ p, ((hA.eigenvalues p : ℝ) : ℂ) • eigProj hA p :=
  (Killing.Resolution.ofHermitian_H hA).symm

/-- **Assumption (R) gives the spectral data of Theorem `res`.** Let `H ∈ C²(ℝ)` be Hermitian with simple spectrum on
`[0, 1]`. There are a `C²` reparametrization `φ` equal to the identity on `[0, 1]`, a unitary `W`, and data
`P, P', P'', λ, λ'` on all of `ℝ` with: the projector relations; `P_p' = (P_p)'` and `P_p'' = (P_p')'` everywhere,
`P_p''` continuous; `P_p(0) = E_pp`; `W* H(φ(s)) W = Σ_p λ_p(s) P_p(s)` for every `s`; `λ_p' = (λ_p)'` everywhere and
continuous. On `[0, 1]`, `W P_p W*` is the eigenprojection of `H(s)` and `λ_p(s)` its eigenvalue. These are the
spectral hypotheses of `thm_res` for `W* (H ∘ φ) W`. -/
theorem spectral_data_R {H : ℝ → 𝕄} (hH : ContDiff ℝ 2 H) (hHh : ∀ s, (H s).IsHermitian)
    (hsimple : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → (hHh s).eigenvalues p ≠ (hHh s).eigenvalues q) :
    ∃ (φ : ℝ → ℝ) (W : 𝕄) (P P' P'' : Fin d → ℝ → 𝕄) (lam lam' : ℝ → Fin d → ℝ),
      ContDiff ℝ 2 φ ∧ (∀ s ∈ Icc (0 : ℝ) 1, φ s = s) ∧ star W * W = 1 ∧ W * star W = 1 ∧
      (∀ p s, (P p s).IsHermitian) ∧ (∀ p q s, P p s * P q s = if p = q then P p s else 0) ∧
      (∀ s, ∑ p, P p s = 1) ∧ (∀ p s, HasDerivAt (P p) (P' p s) s) ∧
      (∀ p s, HasDerivAt (P' p) (P'' p s) s) ∧ (∀ p, Continuous (P'' p)) ∧
      (∀ p, P p 0 = single p p 1) ∧
      (∀ s, star W * H (φ s) * W = ∑ p, ((lam s p : ℝ) : ℂ) • P p s) ∧
      (∀ p s, HasDerivAt (fun s ↦ lam s p) (lam' s p) s) ∧ (∀ p, Continuous (fun s ↦ lam' s p)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ p, W * P p s * star W = eigProj (hHh s) p ∧
        lam s p = (hHh s).eigenvalues p) := by
  -- (1) simple spectrum holds on a neighbourhood of `[0, 1]`
  set O : Set ℝ := {s | ∀ p q, p ≠ q → (hHh s).eigenvalues p ≠ (hHh s).eigenvalues q} with hO
  have hlamc : ∀ p, Continuous fun s ↦ (hHh s).eigenvalues p := by
    intro p
    rw [Metric.continuous_iff]
    intro s ε hε
    obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.mp hH.continuous s ε hε
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := h t ht
    rw [dist_eq_norm] at h1
    exact (abs_eigenvalues_sub_le (hHh t) (hHh s) p).trans_lt h1
  have hOopen : IsOpen O := by
    have e : O = ⋂ p, ⋂ q, {s | p ≠ q → (hHh s).eigenvalues p ≠ (hHh s).eigenvalues q} := by
      ext s
      simp [hO]
    rw [e]
    refine isOpen_iInter_of_finite fun p ↦ isOpen_iInter_of_finite fun q ↦ ?_
    by_cases hpq : p = q
    · simp [hpq]
    · simp only [ne_eq, hpq, not_false_eq_true, forall_const]
      exact isOpen_ne_fun (hlamc p) (hlamc q)
  obtain ⟨δ, hδ, hthick⟩ := isCompact_Icc.exists_thickening_subset_open hOopen fun s hs ↦ hsimple s hs
  -- (2) a reparametrization, the identity on `[0, 1]`, into that neighbourhood
  obtain ⟨χ, hχi, hχo⟩ : ∃ χ : ContDiffBump (1 / 2 : ℝ), χ.rIn = 1 / 2 ∧ χ.rOut = 1 / 2 + δ / 2 :=
    ⟨⟨1 / 2, 1 / 2 + δ / 2, by norm_num, by linarith⟩, rfl, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun s ↦ 1 / 2 + χ s * (s - 1 / 2) := ⟨_, rfl⟩
  have hφsm : ContDiff ℝ 2 φ := by
    rw [hφ]
    exact contDiff_const.add (χ.contDiff.mul (contDiff_id.sub contDiff_const))
  have hφid : ∀ s ∈ Icc (0 : ℝ) 1, φ s = s := by
    intro s hs
    have hmem : s ∈ closedBall (1 / 2 : ℝ) χ.rIn := by
      rw [hχi, mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> linarith [hs.1, hs.2]
    rw [hφ]
    simp only
    rw [χ.one_of_mem_closedBall hmem]
    ring
  have hφO : ∀ s, φ s ∈ O := by
    intro s
    apply hthick
    rw [mem_thickening_iff]
    have hb : |φ s - 1 / 2| < 1 / 2 + δ / 2 := by
      rw [hφ]
      simp only [add_sub_cancel_left]
      by_cases hs : |s - 1 / 2| < 1 / 2 + δ / 2
      · rw [abs_mul, abs_of_nonneg χ.nonneg]
        calc χ s * |s - 1 / 2| ≤ 1 * |s - 1 / 2| := mul_le_mul_of_nonneg_right χ.le_one (abs_nonneg _)
          _ < _ := by linarith
      · rw [χ.zero_of_le_dist (by rw [hχo, Real.dist_eq]; exact not_lt.mp hs), zero_mul, abs_zero]
        positivity
    rw [abs_lt] at hb
    refine ⟨max 0 (min 1 (φ s)), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    rcases le_total (φ s) 1 with h1 | h1
    · rw [min_eq_right h1]
      rcases le_total 0 (φ s) with h0 | h0
      · rw [max_eq_right h0]; constructor <;> linarith
      · rw [max_eq_left h0]; constructor <;> linarith
    · rw [min_eq_left h1, max_eq_right zero_le_one]; constructor <;> linarith
  -- (3) the reparametrized family and its spectral data
  obtain ⟨G, hG⟩ : ∃ G : ℝ → 𝕄, G = fun s ↦ H (φ s) := ⟨_, rfl⟩
  have hGsm : ContDiff ℝ 2 G := by rw [hG]; exact hH.comp hφsm
  have hGh : ∀ s, (G s).IsHermitian := fun s ↦ by rw [hG]; exact hHh (φ s)
  have hGe : ∀ s, G s = H (φ s) := fun s ↦ by rw [hG]
  have hGsimple : ∀ s, ∀ p q, p ≠ q → (hGh s).eigenvalues p ≠ (hGh s).eigenvalues q := by
    intro s p q hpq
    have h := hφO s p q hpq
    have e : ∀ r, (hGh s).eigenvalues r = (hHh (φ s)).eigenvalues r := fun r ↦ by
      have := hGe s
      revert this
      generalize hGh s = hg
      intro this
      subst hG
      rfl
    rw [e p, e q]
    exact h
  have hGsm2 : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) G := by exact_mod_cast hGsm
  have hder : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}, ContDiff ℝ 2 f →
      Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧ Continuous (deriv (deriv f)) := by
    intro F _ _ f hf
    rw [← one_add_one_eq_two, contDiff_succ_iff_deriv] at hf
    obtain ⟨hd1, -, h1⟩ := hf
    rw [← zero_add (1 : WithTop ℕ∞), contDiff_succ_iff_deriv] at h1
    obtain ⟨hd2, -, h0⟩ := h1
    exact ⟨hd1, hd2, h0.continuous⟩
  set W : 𝕄 := ((hGh 0).eigenvectorUnitary : 𝕄) with hW
  have hWW : star W * W = 1 := Unitary.coe_star_mul_self _
  have hWW' : W * star W = 1 := Unitary.coe_mul_star_self _
  obtain ⟨P, hP⟩ : ∃ P : Fin d → ℝ → 𝕄, P = fun p s ↦ star W * eigProj (hGh s) p * W := ⟨_, rfl⟩
  have hPsm : ∀ p, ContDiff ℝ 2 (P p) := fun p ↦ by
    have h : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) (P p) := by
      rw [hP]
      exact (contDiff_const.mul (contDiff_iff_contDiffAt.mpr fun s ↦
        contDiffAt_eigProj hGsm2 hGh (hGsimple s) p)).mul contDiff_const
    exact_mod_cast h
  have hlamsm : ∀ p, ContDiff ℝ 2 (fun s ↦ (hGh s).eigenvalues p) := fun p ↦ by
    have h : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) (fun s ↦ (hGh s).eigenvalues p) :=
      contDiff_iff_contDiffAt.mpr fun s ↦ contDiffAt_eigenvalue hGsm2 hGh (hGsimple s) p
    exact_mod_cast h
  have eG : ∀ s p, eigProj (hGh s) p = eigProj (hHh (φ s)) p ∧
      (hGh s).eigenvalues p = (hHh (φ s)).eigenvalues p := by
    intro s p
    have := hGe s
    revert this
    generalize hGh s = hg
    intro this
    subst hG
    exact ⟨rfl, rfl⟩
  refine ⟨φ, W, P, fun p s ↦ deriv (P p) s, fun p s ↦ deriv (deriv (P p)) s,
    fun s p ↦ (hGh s).eigenvalues p, fun s p ↦ deriv (fun s ↦ (hGh s).eigenvalues p) s,
    hφsm, hφid, hWW, hWW', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p s
    rw [hP]
    exact isHermitian_conjTranspose_mul_mul W (eigProj_isHermitian _ p)
  · intro p q s
    subst hP
    show star W * eigProj (hGh s) p * W * (star W * eigProj (hGh s) q * W) =
      if p = q then star W * eigProj (hGh s) p * W else 0
    calc star W * eigProj (hGh s) p * W * (star W * eigProj (hGh s) q * W)
        = star W * (eigProj (hGh s) p * (W * star W) * eigProj (hGh s) q) * W := by
          simp only [Matrix.mul_assoc]
      _ = star W * (eigProj (hGh s) p * eigProj (hGh s) q) * W := by rw [hWW', Matrix.mul_one]
      _ = _ := by rw [eigProj_mul]; split_ifs <;> simp
  · intro s
    subst hP
    show ∑ p, star W * eigProj (hGh s) p * W = 1
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_eigProj, Matrix.mul_one, hWW]
  · intro p s
    exact ((hder (hPsm p)).1 s).hasDerivAt
  · intro p s
    exact ((hder (hPsm p)).2.1 s).hasDerivAt
  · intro p
    exact (hder (hPsm p)).2.2
  · intro p
    subst hP
    show star W * eigProj (hGh 0) p * W = single p p 1
    have e : eigProj (hGh 0) p = W * single p p 1 * star W := rfl
    rw [e]
    calc star W * (W * single p p 1 * star W) * W = (star W * W) * single p p 1 * (star W * W) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hWW, Matrix.one_mul, Matrix.mul_one]
  · intro s
    rw [← hGe s]
    subst hP
    conv_lhs => rw [eq_sum_eigProj (hGh s)]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
  · intro p s
    exact ((hder (hlamsm p)).1 s).hasDerivAt
  · intro p
    exact (hder (hlamsm p)).2.1.continuous
  · intro s hs p
    have hφs := hφid s hs
    refine ⟨?_, ?_⟩
    · subst hP
      show W * (star W * eigProj (hGh s) p * W) * star W = eigProj (hHh s) p
      calc W * (star W * eigProj (hGh s) p * W) * star W
          = (W * star W) * eigProj (hGh s) p * (W * star W) := by simp only [Matrix.mul_assoc]
        _ = eigProj (hHh (φ s)) p := by rw [hWW', Matrix.one_mul, Matrix.mul_one, (eG s p).1]
        _ = eigProj (hHh s) p := congrArg (fun t ↦ eigProj (hHh t) p) hφs
    · show (hGh s).eigenvalues p = (hHh s).eigenvalues p
      rw [(eG s p).2]
      exact congrArg (fun t ↦ (hHh t).eigenvalues p) hφs

end RoundedClocksExt
