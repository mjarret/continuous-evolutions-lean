/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersFoldShift

/-!
# Corollary `rates` from a cut (resonance.tex, Assumption (R); VERIFY-27 (9) gap 3)

Assumption (R) of resonance.tex: `H ∈ C²[0, 1]` Hermitian with simple spectrum and a cut `(a, w)`. Here every input of
Theorem `res` / Corollary `rates` that `thm_res_rates_R_coupling` still takes as data is DERIVED from the cut:
the integer vector `n` (`fold_shift_const`: `λ − λ̃ ∈ 2πℤ` constant), the fold `F = Σ(λ − 2πn)P` (which is the fold of
the cut, `thm_fold_of_cut`, in the frame `W`), the primitives `Λ = ∫₀ˢ λ`, the derivative `F'` and its Lipschitz
constant (`F ∈ C²[0, 1]`), and the width `≤ w` at every sample (the window of the cut).

* `eigenvalues_mem_Icc_of_norm`: `‖X − c‖ ≤ r` puts the spectrum of a Hermitian `X` in `[c − r, c + r]`.
* `res_inputs_of_cut`: the inputs of Theorem `res` from a cut.
* `thm_res_rates_cut`, `thm_res_cut`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

attribute [local instance] UnitaryProducts.matrixCStarAlgebra in
theorem eigenvalues_mem_Icc_of_norm [NeZero d] {X : 𝕄} (hX : X.IsHermitian) {c r : ℝ}
    (hn : ‖X - ((c : ℝ) : ℂ) • 1‖ ≤ r) : ∀ i, hX.eigenvalues i ∈ Icc (c - r) (c + r) := by
  intro i
  have hm : (hX.eigenvalues i : ℂ) ∈ spectrum ℂ X := by
    rw [hX.spectrum_eq_image_range]
    exact ⟨hX.eigenvalues i, ⟨i, rfl⟩, rfl⟩
  have hmem : (hX.eigenvalues i : ℂ) - ((c : ℝ) : ℂ) ∈ spectrum ℂ (X - algebraMap ℂ 𝕄 ((c : ℝ) : ℂ)) := by
    rw [← spectrum.sub_singleton_eq]
    exact Set.sub_mem_sub hm rfl
  have hb := spectrum.norm_le_norm_of_mem hmem
  rw [Algebra.algebraMap_eq_smul_one] at hb
  have he : ‖(hX.eigenvalues i : ℂ) - ((c : ℝ) : ℂ)‖ = |hX.eigenvalues i - c| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [he] at hb
  have hh := abs_le.mp (hb.trans hn)
  constructor <;> linarith [hh.1, hh.2]

/-- **The inputs of Theorem `res` from a cut.** Spectral data in a frame `W` (`W P_p W^† = ψ_pψ_p^†`, `λ_p` the simple
eigenvalues of `H` on `[0, 1]`), `H ∈ C²[0, 1]` and a cut `(a, w)`: one `n ∈ ℤ^d` (`fold_shift_const`), the primitives
`Λ = ∫₀ˢ λ`, the derivative `F'` of `F = Σ(λ − 2πn)P` within `[0, 1]` with a Lipschitz constant `L`, the spectrum of `F` in
`[a, a + w]`, and the fold `F̃ = W F W^†` of the cut. -/
theorem res_inputs_of_cut [NeZero d] {H : ℝ → 𝕄} (hsm : ContDiffOn ℝ 2 H (Icc 0 1))
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (a : ℝ → ℝ) (ha : ContinuousOn a (Icc (0 : ℝ) 1)) {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hcut : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ spectrum ℂ (evol (H s) 1),
      ∃ θ ∈ Icc (a s) (a s + w), z = Complex.exp (-I * (θ : ℂ)))
    {W : 𝕄} {P P' : Fin d → ℝ → 𝕄} {lam lam' : ℝ → Fin d → ℝ} (hWW : star W * W = 1) (hWW' : W * star W = 1)
    (hid : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ p, W * P p s * star W = eigProj (hH s hs) p ∧
      lam s p = (hH s hs).eigenvalues p)
    (hsimple : ∀ s ∈ Icc (0:ℝ) 1, ∀ r r', r ≠ r' → lam s r ≠ lam s r')
    (hP' : ∀ p s, HasDerivAt (P p) (P' p s) s) (hlam : ∀ p s, HasDerivAt (fun s ↦ lam s p) (lam' s p) s) :
    ∃ (n : Fin d → ℤ) (Λ : ℝ → Fin d → ℝ) (Fd : ℝ → 𝕄) (L : ℝ) (Ff : ℝ → 𝕄)
      (hFf : ∀ s ∈ Icc (0 : ℝ) 1, (Ff s).IsHermitian)
      (hF : ∀ s ∈ Icc (0 : ℝ) 1, (∑ p, ((lam s p - 2 * π * n p : ℝ) : ℂ) • P p s).IsHermitian),
      (∀ p, ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun s ↦ Λ s p) (lam s p) s) ∧ (∀ p, Λ 0 p = 0) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s ↦ ∑ p, ((lam s p - 2 * π * n p : ℝ) : ℂ) • P p s) (Fd s)
        (Icc 0 1) s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖Fd t - Fd s‖ ≤ L * |t - s|) ∧
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1) i, (hF s hs).eigenvalues i ∈ Icc (a s) (a s + w)) ∧
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1) i, (hFf s hs).eigenvalues i ∈ Icc (a s) (a s + w)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, evol (Ff s) 1 = evol (H s) 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, Ff s = W * (∑ p, ((lam s p - 2 * π * n p : ℝ) : ℂ) • P p s) * star W) := by
  letI : NormedAlgebra ℚ 𝕄 := NormedAlgebra.restrictScalars ℚ ℂ 𝕄
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hsm2 : ContDiffOn ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1) := by simpa using hsm
  obtain ⟨Ff, Q, hFf, hFw, hFe, -, hFsm, hQ, -⟩ := thm_fold_of_cut 1 le_rfl H hH hsm2 a ha hw0 hw hcut
  -- the frame `W`
  have hPW : ∀ s (hs : s ∈ Icc (0:ℝ) 1) p, P p s = star W * eigProj (hH s hs) p * W := by
    intro s hs p
    rw [← (hid s hs p).1]
    simp only [← mul_assoc, hWW, one_mul]
    rw [mul_assoc, hWW, mul_one]
  have hHsum : ∀ s ∈ Icc (0:ℝ) 1, star W * H s * W = ∑ r, ((lam s r : ℝ) : ℂ) • P r s := by
    intro s hs
    conv_lhs => rw [eq_sum_eigProj (hH s hs)]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, hPW s hs r, (hid s hs r).2]
  set A0 : ℝ → 𝕄 := fun s ↦ if hs : s ∈ Icc (0:ℝ) 1 then star W * ((hH s hs).eigenvectorUnitary : 𝕄) else 1
    with hA0def
  have hA0u : ∀ s ∈ Icc (0:ℝ) 1, star (A0 s) * A0 s = 1 := by
    intro s hs
    simp only [hA0def, dif_pos hs, StarMul.star_mul, star_star]
    rw [mul_assoc, ← mul_assoc W, hWW', one_mul, Unitary.coe_star_mul_self]
  have hA0P : ∀ s ∈ Icc (0:ℝ) 1, ∀ r, P r s * A0 s = A0 s * single r r 1 := by
    intro s hs r
    simp only [hA0def, dif_pos hs]
    rw [hPW s hs r, eigProj]
    simp only [mul_assoc]
    rw [← mul_assoc W (star W), hWW', one_mul, Unitary.coe_star_mul_self, mul_one]
  have hPc : ∀ r, ContinuousOn (P r) (Icc 0 1) := fun r s _ ↦ (hP' r s).continuousAt.continuousWithinAt
  have hHF' : ∀ s ∈ Icc (0:ℝ) 1, star W * H s * W = star W * Ff s * W + ((2 * π : ℝ) : ℂ) • (star W * Q s * W) := by
    intro s hs
    rw [(hQ s hs).1, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hFQ' : ∀ s ∈ Icc (0:ℝ) 1, Commute (star W * Ff s * W) (star W * Q s * W) := by
    intro s hs
    show star W * Ff s * W * (star W * Q s * W) = star W * Q s * W * (star W * Ff s * W)
    simp only [mul_assoc]
    rw [← mul_assoc W (star W), hWW', one_mul, ← mul_assoc W (star W), hWW', one_mul, ← mul_assoc (Ff s),
      (hQ s hs).2.2.1.eq, mul_assoc]
  have hQ' : ∀ s ∈ Icc (0:ℝ) 1, NormedSpace.exp ((2 * π * I : ℂ) • (star W * Q s * W)) = 1 := by
    intro s hs
    let u : 𝕄ˣ := ⟨W, star W, hWW', hWW⟩
    have h := NormedSpace.exp_units_conj' u ((2 * π * I : ℂ) • Q s)
    have e : (2 * π * I : ℂ) • (star W * Q s * W) = (↑u⁻¹ : 𝕄) * ((2 * π * I : ℂ) • Q s) * (u : 𝕄) := by
      show _ = star W * _ * W
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [e, h]
    show star W * _ * W = 1
    rw [(hQ s hs).2.2.2, mul_one, hWW]
  have hHc : ContinuousOn (fun s ↦ star W * H s * W) (Icc 0 1) :=
    (continuousOn_const.mul hsm.continuousOn).mul continuousOn_const
  have hFc : ContinuousOn (fun s ↦ star W * Ff s * W) (Icc 0 1) :=
    (continuousOn_const.mul hFsm.continuousOn).mul continuousOn_const
  obtain ⟨n, hn⟩ := fold_shift_const (A := A0) (H := fun s ↦ star W * H s * W) (F := fun s ↦ star W * Ff s * W)
    (Q := fun s ↦ star W * Q s * W) hA0u hA0P hPc hHsum hsimple hHF' hFQ' hQ' hHc hFc
  -- the inputs of Theorem `res`
  set F : ℝ → 𝕄 := fun s ↦ ∑ p, ((lam s p - 2 * π * n p : ℝ) : ℂ) • P p s with hFdef
  have hFeq : ∀ s ∈ Icc (0:ℝ) 1, F s = star W * Ff s * W := fun s hs ↦ (hn s hs).2.symm
  have hlamc : ∀ p, Continuous (fun s ↦ lam s p) := fun p ↦
    continuous_iff_continuousAt.mpr fun s ↦ (hlam p s).continuousAt
  set Λ : ℝ → Fin d → ℝ := fun s p ↦ ∫ u in (0:ℝ)..s, lam u p with hΛdef
  have hΛ : ∀ p, ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun s ↦ Λ s p) (lam s p) s := fun p s _ ↦
    ((hlamc p).integral_hasStrictDerivAt 0 s).hasDerivAt
  have hΛ0 : ∀ p, Λ 0 p = 0 := fun p ↦ intervalIntegral.integral_same
  have hF : ∀ s ∈ Icc (0:ℝ) 1, (F s).IsHermitian := by
    intro s hs
    rw [hFeq s hs]
    exact isHermitian_conjTranspose_mul_mul W (hFf s hs)
  set Fd : ℝ → 𝕄 := fun s ↦ star W * derivWithin Ff (Icc 0 1) s * W with hFddef
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F (Fd s) (Icc 0 1) s := by
    intro s hs
    have h := (((hFsm.differentiableOn (by simp) s hs).hasDerivWithinAt).const_mul (star W)).mul_const W
    exact h.congr (fun y hy ↦ hFeq y hy) (hFeq s hs)
  have hD1 : ContDiffOn ℝ 1 (derivWithin Ff (Icc 0 1)) (Icc 0 1) := hFsm.derivWithin hD (by norm_num)
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn (hD1.continuousOn_derivWithin hD (le_refl (1 : WithTop ℕ∞)))
  have hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖Fd t - Fd s‖ ≤ L * |t - s| := by
    intro s hs t ht
    have e : Fd t - Fd s = star W * (derivWithin Ff (Icc 0 1) t - derivWithin Ff (Icc 0 1) s) * W := by
      simp only [hFddef, mul_sub, sub_mul]
    rw [e, norm_star_mul_mul_eq hWW hWW', ← Real.norm_eq_abs]
    exact (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_derivWithin_le
      (hD1.differentiableOn (by simp)) hL hs ht
  have hwin : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) i, (hF s hs).eigenvalues i ∈ Icc (a s) (a s + w) := by
    intro s hs i
    have hn0 := norm_sub_smul_one_le_of_eigenvalues (hFf s hs) hw0 (hFw s hs)
    have e : F s - ((a s + w / 2 : ℝ) : ℂ) • 1 = star W * (Ff s - ((a s + w / 2 : ℝ) : ℂ) • 1) * W := by
      rw [hFeq s hs, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, hWW]
    have hn1 : ‖F s - ((a s + w / 2 : ℝ) : ℂ) • 1‖ ≤ w / 2 := by
      rw [e, norm_star_mul_mul_eq hWW hWW']; exact hn0
    have h := eigenvalues_mem_Icc_of_norm (hF s hs) hn1 i
    constructor <;> linarith [h.1, h.2]
  refine ⟨n, Λ, Fd, L, Ff, hFf, hF, hΛ, hΛ0, hd, hlip, hwin, hFw, hFe, fun s hs ↦ ?_⟩
  rw [show (∑ p, ((lam s p - 2 * π * n p : ℝ) : ℂ) • P p s) = F s from rfl, hFeq s hs]
  simp only [← mul_assoc]
  rw [hWW', one_mul, mul_assoc, hWW', mul_one]

/-- **Corollary `rates` of resonance.tex from a cut.** Assumption (R): `H ∈ C^N[0, 1]` (`N ≥ 2`) Hermitian with simple
spectrum and a cut `(a, w)`, `w < 2π`. Then, in the eigenframe `W` of `H(0)` (`W P_p W^† = ψ_pψ_p^†`, `λ_p` the
eigenvalues), there is ONE `n ∈ ℤ^d` such that the fold `F̃` of the cut (spectrum in `[a, a + w]`, `e^{-iF̃} = e^{-iH}`)
is `W (Σ_p (λ_p − 2πn_p) P_p) W^†` (so `λ̃ = λ − 2πn`), and Kato's frame `A` with: for every `β ≤ 1` such that the pair
gaps of `λ` and of `λ̃` satisfy `PairZeros N β` with the coupling `H'_{pq}` in the transported eigenbasis,
`‖V_H(T+1) − U_H(T+1)‖ ≤ C (T+1)^{-β}` for large `T` and every evolution `U_H`. No integer vector, primitive, fold,
Lipschitz constant or sample width is supplied. -/
theorem thm_res_rates_cut [NeZero d] {N : ℕ} (hN : 2 ≤ N) {H : ℝ → 𝕄}
    (hsm : ContDiffOn ℝ N H (Icc 0 1)) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hsimple : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ p q, p ≠ q →
      (hH s hs).eigenvalues p ≠ (hH s hs).eigenvalues q)
    (a : ℝ → ℝ) (ha : ContinuousOn a (Icc (0 : ℝ) 1)) {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hcut : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ spectrum ℂ (evol (H s) 1),
      ∃ θ ∈ Icc (a s) (a s + w), z = Complex.exp (-I * (θ : ℂ))) :
    ∃ (W : 𝕄) (P P' P'' : Fin d → ℝ → 𝕄) (lam lam' : ℝ → Fin d → ℝ) (n : Fin d → ℤ)
      (Ff : ℝ → 𝕄) (hFf : ∀ s ∈ Icc (0 : ℝ) 1, (Ff s).IsHermitian) (A : ℝ → 𝕄),
      star W * W = 1 ∧ W * star W = 1 ∧
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ p, W * P p s * star W = eigProj (hH s hs) p ∧
        lam s p = (hH s hs).eigenvalues p) ∧
      (∀ p s, HasDerivAt (P p) (P' p s) s) ∧ (∀ p s, HasDerivAt (P' p) (P'' p s) s) ∧
      (∀ p s, HasDerivAt (fun s ↦ lam s p) (lam' s p) s) ∧
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1) i, (hFf s hs).eigenvalues i ∈ Icc (a s) (a s + w)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, evol (Ff s) 1 = evol (H s) 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, Ff s = W * (∑ p, ((lam s p - 2 * π * n p : ℝ) : ℂ) • P p s) * star W) ∧
      A 0 = 1 ∧ (∀ s ∈ Icc (0:ℝ) 1, star (A s) * A s = 1) ∧
      (∀ s ∈ Icc (0:ℝ) 1, ∀ p, P p s * A s = A s * single p p 1) ∧
      ∀ β : ℝ, β ≤ 1 →
        (∀ p q, p ≠ q → PairZeros N β (fun s ↦ lam s p - lam s q)
          (fun s ↦ (star (A s) * (star W * derivWithin H (Icc 0 1) s * W) * A s : 𝕄) p q)) →
        (∀ p q, p ≠ q → PairZeros N β (fun s ↦ (lam s p - 2 * π * n p) - (lam s q - 2 * π * n q))
          (fun s ↦ (star (A s) * (star W * derivWithin H (Icc 0 1) s * W) * A s : 𝕄) p q)) →
        ∃ C T0 : ℝ, ∀ T : ℕ, T0 ≤ ((T + 1 : ℕ) : ℝ) →
          ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ H (t / (T + 1 : ℕ))) U 0 (T + 1 : ℕ) →
            ‖evol (H 1) (1 / 2) * (unitProduct H (T + 1)).1 * evol (H 0) (-(1 / 2)) -
              U ((T + 1 : ℕ) : ℝ)‖ ≤ C * ((T + 1 : ℕ) : ℝ) ^ (-β) := by
  obtain ⟨W, P, P', P'', lam, lam', hWW, hWW', hid, hP', hP'', hlam, hmain⟩ :=
    thm_res_rates_R_coupling hN hsm hH hsimple
  have hsimple' : ∀ s ∈ Icc (0:ℝ) 1, ∀ r r', r ≠ r' → lam s r ≠ lam s r' := by
    intro s hs r r' h
    rw [(hid s hs r).2, (hid s hs r').2]
    exact hsimple s hs r r' h
  obtain ⟨n, Λ, Fd, L, Ff, hFf, hF, hΛ, hΛ0, hd, hlip, hwin, hFw, hFe, hFfW⟩ :=
    res_inputs_of_cut (hsm.of_le (by exact_mod_cast hN)) hH a ha hw0 hw hcut hWW hWW' hid hsimple' hP' hlam
  have hwidth : ∀ T : ℕ, ∀ j : ℕ, ∀ hj : j ≤ T + 1, ∀ p q,
      |(hF _ (walkCubic_sample hj)).eigenvalues p - (hF _ (walkCubic_sample hj)).eigenvalues q| ≤ w := by
    intro T j hj p q
    have hp := hwin _ (walkCubic_sample hj) p
    have hq := hwin _ (walkCubic_sample hj) q
    rw [abs_le]
    constructor <;> linarith [hp.1, hp.2, hq.1, hq.2]
  obtain ⟨A, hA0, hAu, hPA, hfin⟩ := hmain n Λ _ Fd (fun s ↦ rfl) hΛ hΛ0 hF hd hlip hw hwidth
  exact ⟨W, P, P', P'', lam, lam', n, Ff, hFf, A, hWW, hWW', hid, hP', hP'', hlam, hFw, hFe, hFfW,
    hA0, hAu, hPA, hfin⟩

/-- **Theorem `res` of resonance.tex from a cut.** Assumption (R) (`H ∈ C²[0, 1]` Hermitian, simple spectrum, a cut
`(a, w)`): in the eigenframe `W` of `H(0)`, one `n ∈ ℤ^d` makes the fold of the cut `W(Σ(λ − 2πn)P)W^†`, and there is
`L` (a Lipschitz constant of `F'`, `F = Σ(λ − 2πn)P`) such that for every integer `T + 1` Kato's frame `A` and coupling
bounds `Aα` give, for all partitions of the pair gaps of `λ` and of `λ̃ = λ − 2πn` (Lemma `osc`) and every evolution
`U_H`, `‖V_H(T+1) − U_H(T+1)‖ ≤ E_w(F)/(T+1) + (Lemma osc for λ) + (Lemma osc for λ̃)`, with `Λ = ∫₀ˢ λ`,
`Λ̃ = Λ − 2πn s`. -/
theorem thm_res_cut [NeZero d] {H : ℝ → 𝕄} (hsm : ContDiffOn ℝ 2 H (Icc 0 1))
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hsimple : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ p q, p ≠ q →
      (hH s hs).eigenvalues p ≠ (hH s hs).eigenvalues q)
    (a : ℝ → ℝ) (ha : ContinuousOn a (Icc (0 : ℝ) 1)) {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hcut : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ spectrum ℂ (evol (H s) 1),
      ∃ θ ∈ Icc (a s) (a s + w), z = Complex.exp (-I * (θ : ℂ))) :
    ∃ (W : 𝕄) (P P' P'' : Fin d → ℝ → 𝕄) (lam lam' : ℝ → Fin d → ℝ) (n : Fin d → ℤ) (L : ℝ) (Fd : ℝ → 𝕄)
      (Ff : ℝ → 𝕄) (hFf : ∀ s ∈ Icc (0 : ℝ) 1, (Ff s).IsHermitian),
      star W * W = 1 ∧ W * star W = 1 ∧
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ p, W * P p s * star W = eigProj (hH s hs) p ∧
        lam s p = (hH s hs).eigenvalues p) ∧
      (∀ p s, HasDerivAt (P p) (P' p s) s) ∧ (∀ p s, HasDerivAt (P' p) (P'' p s) s) ∧
      (∀ p s, HasDerivAt (fun s ↦ lam s p) (lam' s p) s) ∧
      (∀ p, Continuous (fun s ↦ lam' s p)) ∧
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1) i, (hFf s hs).eigenvalues i ∈ Icc (a s) (a s + w)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, evol (Ff s) 1 = evol (H s) 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, Ff s = W * (∑ p, ((lam s p - 2 * π * n p : ℝ) : ℂ) • P p s) * star W) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s ↦ ∑ p, ((lam s p - 2 * π * n p : ℝ) : ℂ) • P p s) (Fd s)
        (Icc 0 1) s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖Fd t - Fd s‖ ≤ L * |t - s|) ∧
      ∃ A : ℝ → 𝕄, A 0 = 1 ∧ (∀ s ∈ Icc (0:ℝ) 1, HasDerivAt A (katoGen P P' s * A s) s) ∧
        (∀ s, star (katoGen P P' s) = -katoGen P P' s) ∧ (∀ s ∈ Icc (0:ℝ) 1, star (A s) * A s = 1) ∧
        (∀ s ∈ Icc (0:ℝ) 1, ∀ p, P p s * A s = A s * single p p 1) ∧
        ContinuousOn (fun s ↦ (star (A s) * katoGen P P' s * A s : 𝕄)) (Icc 0 1) ∧
        ∀ Aα : Fin d → Fin d → ℝ,
          (∀ p q, ∀ s ∈ Icc (0:ℝ) 1, ‖(star (A s) * katoGen P P' s * A s : 𝕄) p q‖ ≤ Aα p q) →
          ∀ T : ℕ, ∀ δ M x good, OscPartition lam δ M x good →
          ∀ δt Mt xt goodt, OscPartition (fun s p ↦ lam s p - 2 * π * n p) δt Mt xt goodt →
          ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ H (t / (T + 1 : ℕ))) U 0 (T + 1 : ℕ) →
            ‖evol (H 1) (1 / 2) * (unitProduct H (T + 1)).1 * evol (H 0) (-(1 / 2)) - U ((T + 1 : ℕ) : ℝ)‖ ≤
              hamiltonianEnergy w L (fun s ↦ ∑ p, ((lam s p - 2 * π * n p : ℝ) : ℂ) • P p s) / (T + 1 : ℕ) +
                oscBound P P' P'' A Aα δ M x good (T + 1 : ℕ) lam lam' (fun s p ↦ ∫ u in (0:ℝ)..s, lam u p) +
                oscBound P P' P'' A Aα δt Mt xt goodt (T + 1 : ℕ) (fun s p ↦ lam s p - 2 * π * n p) lam'
                  (fun s p ↦ (∫ u in (0:ℝ)..s, lam u p) - 2 * π * n p * s) := by
  obtain ⟨W, P, P', P'', lam, lam', hWW, hWW', hid, hP', hP'', hlam, hlam'c, hmain⟩ := thm_res_R_Icc hsm hH hsimple
  have hsimple' : ∀ s ∈ Icc (0:ℝ) 1, ∀ r r', r ≠ r' → lam s r ≠ lam s r' := by
    intro s hs r r' h
    rw [(hid s hs r).2, (hid s hs r').2]
    exact hsimple s hs r r' h
  obtain ⟨n, Λ, Fd, L, Ff, hFf, hF, hΛ, hΛ0, hd, hlip, hwin, hFw, hFe, hFfW⟩ :=
    res_inputs_of_cut hsm hH a ha hw0 hw hcut hWW hWW' hid hsimple' hP' hlam
  have hlamc : ∀ p, Continuous (fun s ↦ lam s p) := fun p ↦
    continuous_iff_continuousAt.mpr fun s ↦ (hlam p s).continuousAt
  have hΛint : ∀ p, ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun s ↦ ∫ u in (0:ℝ)..s, lam u p) (lam s p) s := fun p s _ ↦
    ((hlamc p).integral_hasStrictDerivAt 0 s).hasDerivAt
  have hwidth : ∀ T : ℕ, ∀ j : ℕ, ∀ hj : j ≤ T + 1, ∀ p q,
      |(hF _ (walkCubic_sample hj)).eigenvalues p - (hF _ (walkCubic_sample hj)).eigenvalues q| ≤ w := by
    intro T j hj p q
    have hp := hwin _ (walkCubic_sample hj) p
    have hq := hwin _ (walkCubic_sample hj) q
    rw [abs_le]
    constructor <;> linarith [hp.1, hp.2, hq.1, hq.2]
  obtain ⟨A, hA0, hAd, hsk, hAu, hPA, hαC, hfin⟩ := hmain n (fun s p ↦ ∫ u in (0:ℝ)..s, lam u p) _ Fd
    (fun s ↦ rfl) hΛint (fun p ↦ intervalIntegral.integral_same) hF hd hlip hw
  exact ⟨W, P, P', P'', lam, lam', n, L, Fd, Ff, hFf, hWW, hWW', hid, hP', hP'', hlam, hlam'c, hFw, hFe, hFfW,
    hd, hlip, A, hA0, hAd, hsk, hAu, hPA, hαC, fun Aα hAα T ↦ hfin Aα hAα T (hwidth T)⟩

end RoundedClocksExt
