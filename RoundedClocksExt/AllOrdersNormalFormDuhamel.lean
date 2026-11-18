/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersNormalFormRemainder

/-!
# Item (15a): Duhamel through a non-unitary gauge

The truncated normal form uses the non-unitary gauge `G = 1 + Σ_{n≤K} εⁿ X_n` and a possibly non-Hermitian
diagonal family `N = D + Σ_{n≤K} εⁿ Γ_n`. Only the evolution `Z` of `T·L` needs to be unitary: if `Ψ` solves
`iΨ' = T N Ψ` and the remainder `E = L G − (i/T) G' − G N` satisfies `‖E‖ ≤ c T^{-(K+1)}`, then
`d/ds (Z⋆ G Ψ) = i T Z⋆ E Ψ`, hence `‖G(1)Ψ(1) − Z(1)G(0)‖ ≤ c B T^{-K}` with `B = sup ‖Ψ‖`
(`nonunitary_duhamel`). With the uniform remainder `nf_remainder_le` this gives the evolution estimate of the
normal form (`nf_evolution_le`); the diagonal evolution `Ψ` exists with `‖Ψ‖` bounded uniformly in `T ≥ 1`, because
the imaginary parts of the `Γ_n` enter at orders `T^{1−n}`, `n ≥ 1` (`exists_diag_evolution`), so
`‖G(1)Ψ(1) − Z(1)G(0)‖ ≤ M T^{-K}` (`nf_evolution_diag`).
-/

set_option linter.style.longLine false

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **Duhamel through a non-unitary gauge** (normalform.tex, proof of thm:nf ⇒ cor:exact). Let `Z` evolve `T·L` on
`[0, 1]` (slow time, `L` Hermitian), let `G` be `C¹` on `[0, 1]` and let `Ψ` solve `iΨ' = T N Ψ`, `Ψ(0) = 1`, with
`‖Ψ‖ ≤ B`. If the gauge remainder `E = L G − (i/T) G' − G N` is continuous with `‖E‖ ≤ c T^{-(K+1)}`, then
`‖G(1) Ψ(1) − Z(1) G(0)‖ ≤ c B T^{-K}`. Neither `G` nor `Ψ` need be unitary. -/
theorem nonunitary_duhamel {L N G G' Ψ Z : ℝ → 𝕄} {T c B : ℝ} {K : ℕ} (hT : 0 < T)
    (hL : ∀ s ∈ Icc (0 : ℝ) 1, (L s).IsHermitian)
    (hZ : IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • L s) Z 0 1)
    (hG : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt G (G' s) (Icc 0 1) s)
    (hΨ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Ψ (-I • (((T : ℝ) : ℂ) • (N s * Ψ s))) (Icc 0 1) s)
    (hΨ0 : Ψ 0 = 1) (hB : ∀ s ∈ Icc (0 : ℝ) 1, ‖Ψ s‖ ≤ B)
    (hEc : ContinuousOn (fun s ↦ L s * G s - ((1 / T : ℝ) : ℂ) • (I • G' s) - G s * N s) (Icc 0 1))
    (hE : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖L s * G s - ((1 / T : ℝ) : ℂ) • (I • G' s) - G s * N s‖ ≤ c / T ^ (K + 1)) :
    ‖G 1 * Ψ 1 - Z 1 * G 0‖ ≤ c * B / T ^ K := by
  obtain ⟨hZc, hZ0, hZu, S, hS, hZd⟩ := hZ
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  set E : ℝ → 𝕄 := fun s ↦ L s * G s - ((1 / T : ℝ) : ℂ) • (I • G' s) - G s * N s with hEdef
  have hGc : ContinuousOn G (Icc 0 1) := fun s hs ↦ (hG s hs).continuousWithinAt
  have hΨc : ContinuousOn Ψ (Icc 0 1) := fun s hs ↦ (hΨ s hs).continuousWithinAt
  set f : ℝ → 𝕄 := fun s ↦ star (Z s) * (G s * Ψ s) with hf
  set f' : ℝ → 𝕄 := fun s ↦ I • (((T : ℝ) : ℂ) • (star (Z s) * E s * Ψ s)) with hf'
  have hfc : ContinuousOn f (Icc 0 1) := hZc.star.mul (hGc.mul hΨc)
  have hf'c : ContinuousOn f' (Icc 0 1) := (((hZc.star.mul hEc).mul hΨc).const_smul _).const_smul _
  have hTne : ((T : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1 \ S, HasDerivAt f (f' x) x := by
    intro x hx
    have hxI : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx.1
    have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hx.1.1 hx.1.2
    have hZx := (hZd x hxI hx.2).star
    have hd := hZx.mul ((hG x hxI).mul (hΨ x hxI))
    refine (hd.hasDerivAt hnhds).congr_deriv ?_
    have hLs : star (L x) = L x := (hL x hxI).eq
    have hstar : star (-I • (((T : ℝ) : ℂ) • L x * Z x)) = I • (((T : ℝ) : ℂ) • (star (Z x) * L x)) := by
      rw [star_smul, StarMul.star_mul, star_smul, hLs]
      simp [Complex.conj_ofReal]
    rw [hstar, hf', hEdef]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
      Matrix.mul_assoc, smul_sub, smul_smul]
    have hc1 : I * (((T : ℝ) : ℂ) * (((1 / T : ℝ) : ℂ) * I)) = -1 := by
      have hinv : ((1 / T : ℝ) : ℂ) = ((T : ℝ) : ℂ)⁻¹ := by push_cast; ring
      rw [hinv, mul_comm (((T : ℝ) : ℂ)⁻¹) I, ← mul_assoc ((T : ℝ) : ℂ), mul_comm ((T : ℝ) : ℂ) I,
        mul_assoc I, mul_inv_cancel₀ hTne, mul_one, I_mul_I]
    rw [hc1]
    simp only [neg_smul, one_smul]
    module
  have hint := integral_eq_of_hasDerivAt_off_countable_of_le f f' zero_le_one hS hfc hderiv
    (hf'c.intervalIntegrable_of_Icc zero_le_one)
  have hf0 : f 0 = G 0 := by simp [hf, hZ0, hΨ0]
  have hZ1 : Z 1 * star (Z 1) = 1 := mul_eq_one_comm.mp (hZu 1 h1)
  have hZn : ∀ s ∈ Icc (0 : ℝ) 1, ‖star (Z s)‖ ≤ 1 := fun s hs ↦ by
    rw [norm_star]; exact norm_le_one_of_star_mul_self (hZu s hs)
  have hkey : G 1 * Ψ 1 - Z 1 * G 0 = Z 1 * (f 1 - f 0) := by
    rw [hf0, Matrix.mul_sub, hf]
    simp only [← Matrix.mul_assoc, hZ1, Matrix.one_mul]
  have hpt : ∀ s ∈ Icc (0 : ℝ) 1, ‖f' s‖ ≤ T * (c / T ^ (K + 1) * B) := fun s hs ↦ by
    rw [hf', norm_smul, Complex.norm_I, one_mul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
    refine mul_le_mul_of_nonneg_left ?_ hT.le
    calc ‖star (Z s) * E s * Ψ s‖ ≤ ‖star (Z s)‖ * ‖E s‖ * ‖Ψ s‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * (c / T ^ (K + 1)) * B :=
          mul_le_mul (mul_le_mul (hZn s hs) (hE s hs) (norm_nonneg _) zero_le_one) (hB s hs) (norm_nonneg _)
            (mul_nonneg zero_le_one ((norm_nonneg _).trans (hE s hs)))
      _ = c / T ^ (K + 1) * B := by ring
  have hbound : ‖f 1 - f 0‖ ≤ c * B / T ^ K := by
    rw [← hint]
    calc ‖∫ x in (0 : ℝ)..1, f' x‖ ≤ ∫ _ in (0 : ℝ)..1, T * (c / T ^ (K + 1) * B) :=
          intervalIntegral.norm_integral_le_of_norm_le zero_le_one
            (Eventually.of_forall fun s hs ↦ hpt s (Ioc_subset_Icc_self hs)) intervalIntegrable_const
      _ = c * B / T ^ K := by
          rw [intervalIntegral.integral_const, sub_zero, one_smul, pow_succ]
          field_simp
  rw [hkey]
  calc ‖Z 1 * (f 1 - f 0)‖ ≤ ‖Z 1‖ * ‖f 1 - f 0‖ := norm_mul_le _ _
    _ ≤ 1 * (c * B / T ^ K) :=
        mul_le_mul (norm_le_one_of_star_mul_self (hZu 1 h1)) hbound (norm_nonneg _) zero_le_one
    _ = c * B / T ^ K := one_mul _

/-- `nf_evolution_le` with the constant explicit: the normal-form remainder constant `M` itself. -/
theorem nf_evolution_le_of_rem {lam : Fin d → ℝ → ℝ} {L : ℕ → ℝ → 𝕄} (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1))
    (hL : ∀ n, ContDiffOn ℝ ∞ (L n) (Icc 0 1))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s) (K : ℕ) 
    {M : ℝ} (hM : ∀ s ∈ Icc (0 : ℝ) 1, ∀ ε ∈ Icc (0 : ℝ) 1,
      ‖(diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, ε ^ n • L n s) *
          (1 + ∑ k ∈ Finset.Ioc 0 K, ε ^ k • nfX lam L k s) -
          I • (ε • ∑ n ∈ Finset.Ioc 0 K, ε ^ n • derivWithin (nfX lam L n) (Icc 0 1) s) -
          (1 + ∑ k ∈ Finset.Ioc 0 K, ε ^ k • nfX lam L k s) *
            (diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, ε ^ n • nfΓ lam L n s)‖ ≤
        M * ε ^ (K + 1)) :
    ∀ T : ℝ, 1 ≤ T → ∀ (Z Ψ : ℝ → 𝕄) (B : ℝ),
      (∀ s ∈ Icc (0 : ℝ) 1,
        (diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • L n s).IsHermitian) →
      IsEvolution (fun s ↦ ((T : ℝ) : ℂ) •
        (diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • L n s)) Z 0 1 →
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Ψ (-I • (((T : ℝ) : ℂ) •
        ((diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • nfΓ lam L n s) * Ψ s)))
        (Icc 0 1) s) →
      Ψ 0 = 1 → (∀ s ∈ Icc (0 : ℝ) 1, ‖Ψ s‖ ≤ B) →
      ‖(1 + ∑ k ∈ Finset.Ioc 0 K, T⁻¹ ^ k • nfX lam L k 1) * Ψ 1 -
          Z 1 * (1 + ∑ k ∈ Finset.Ioc 0 K, T⁻¹ ^ k • nfX lam L k 0)‖ ≤ M * B / T ^ K := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hnf := contDiffOn_nfRes hlam hL hsep
  intro T hT Z Ψ B hLh hZ hΨ hΨ0 hB
  have hT0 : 0 < T := one_pos.trans_le hT
  set ε : ℝ := T⁻¹ with hε
  have hεI : ε ∈ Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr hT0.le, inv_le_one_of_one_le₀ hT⟩
  have hXd : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (nfX lam L k) (derivWithin (nfX lam L k) (Icc 0 1) s) (Icc 0 1) s := fun k s hs ↦
    (((hnf k).2.1.differentiableOn (by simp)) s hs).hasDerivWithinAt
  have hX'c : ∀ k, ContinuousOn (derivWithin (nfX lam L k) (Icc 0 1)) (Icc 0 1) := fun k ↦
    (hnf k).2.1.continuousOn_derivWithin hD (by exact_mod_cast le_top)
  set G : ℝ → 𝕄 := fun s ↦ 1 + ∑ k ∈ Finset.Ioc 0 K, ε ^ k • nfX lam L k s with hG
  set G' : ℝ → 𝕄 := fun s ↦ ∑ k ∈ Finset.Ioc 0 K, ε ^ k • derivWithin (nfX lam L k) (Icc 0 1) s with hG'
  have hGd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt G (G' s) (Icc 0 1) s := fun s hs ↦ by
    have := (hasDerivWithinAt_const s (Icc (0 : ℝ) 1) (1 : 𝕄)).add
      (HasDerivWithinAt.sum (u := Finset.Ioc 0 K) fun k _ ↦ (hXd k s hs).const_smul (ε ^ k))
    have e : G = (fun _ ↦ (1 : 𝕄)) + ∑ k ∈ Finset.Ioc 0 K, ε ^ k • nfX lam L k := by
      funext t; simp [hG, Finset.sum_apply]
    rw [e]
    simpa only [zero_add, hG'] using this
  have hlamc : ContinuousOn (fun s ↦ diagonal (fun p ↦ ((lam p s : ℝ) : ℂ))) (Icc 0 1) := by
    refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    by_cases hij : i = j
    · subst hij; simpa [diagonal_apply_eq] using (Complex.continuous_ofReal.comp_continuousOn (hlam i).continuousOn)
    · simpa [diagonal_apply_ne _ hij] using continuousOn_const
  have hEc : ContinuousOn (fun s ↦ (diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) +
      ∑ n ∈ Finset.Ioc 0 K, ε ^ n • L n s) * G s - ((1 / T : ℝ) : ℂ) • (I • G' s) -
      G s * (diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, ε ^ n • nfΓ lam L n s))
      (Icc 0 1) := by
    have hGc : ContinuousOn G (Icc 0 1) :=
      continuousOn_const.add (continuousOn_finset_sum _ fun k _ ↦ (hnf k).2.1.continuousOn.const_smul _)
    have hG'c : ContinuousOn G' (Icc 0 1) := continuousOn_finset_sum _ fun k _ ↦ (hX'c k).const_smul _
    refine (((hlamc.add (continuousOn_finset_sum _ fun n _ ↦ (hL n).continuousOn.const_smul _)).mul hGc).sub
      ((hG'c.const_smul I).const_smul _)).sub
      (hGc.mul (hlamc.add (continuousOn_finset_sum _ fun n _ ↦ (hnf n).2.2.continuousOn.const_smul _)))
  have hsmul : ∀ s, ((1 / T : ℝ) : ℂ) • (I • G' s) =
      I • (ε • ∑ n ∈ Finset.Ioc 0 K, ε ^ n • derivWithin (nfX lam L n) (Icc 0 1) s) := fun s ↦ by
    rw [hε, one_div, ← Complex.coe_smul, smul_comm]
  have hE : ∀ s ∈ Icc (0 : ℝ) 1, ‖(diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) +
      ∑ n ∈ Finset.Ioc 0 K, ε ^ n • L n s) * G s - ((1 / T : ℝ) : ℂ) • (I • G' s) -
      G s * (diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, ε ^ n • nfΓ lam L n s)‖ ≤
      M / T ^ (K + 1) := fun s hs ↦ by
    rw [hsmul s]
    refine (hM s hs ε hεI).trans_eq ?_
    rw [hε, inv_pow, div_eq_mul_inv]
  have := nonunitary_duhamel (K := K) hT0 hLh hZ hGd hΨ hΨ0 hB hEc hE
  exact this

/-- **The truncated normal form controls the evolution** (thm:nf ⇒ evolution estimate, non-unitary gauge). Let `λ_p`,
`L_n` be `C^∞` on `[0, 1]` with pointwise distinct `λ_p`, `X_n = nfX`, `Γ_n = nfΓ`. There is `M` such that for every
`T ≥ 1`: if `Z` evolves `T·L` with `L = diag λ + Σ_{n≤K} T^{-n} L_n` Hermitian on `[0, 1]`, and `Ψ` solves
`iΨ' = T(diag λ + Σ_{n≤K} T^{-n} Γ_n)Ψ`, `Ψ(0) = 1`, `‖Ψ‖ ≤ B`, then with `G = 1 + Σ_{k≤K} T^{-k} X_k`,
`‖G(1) Ψ(1) − Z(1) G(0)‖ ≤ M B T^{-K}`. -/
theorem nf_evolution_le {lam : Fin d → ℝ → ℝ} {L : ℕ → ℝ → 𝕄} (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1))
    (hL : ∀ n, ContDiffOn ℝ ∞ (L n) (Icc 0 1))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s) (K : ℕ) :
    ∃ M : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ (Z Ψ : ℝ → 𝕄) (B : ℝ),
      (∀ s ∈ Icc (0 : ℝ) 1,
        (diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • L n s).IsHermitian) →
      IsEvolution (fun s ↦ ((T : ℝ) : ℂ) •
        (diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • L n s)) Z 0 1 →
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Ψ (-I • (((T : ℝ) : ℂ) •
        ((diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • nfΓ lam L n s) * Ψ s)))
        (Icc 0 1) s) →
      Ψ 0 = 1 → (∀ s ∈ Icc (0 : ℝ) 1, ‖Ψ s‖ ≤ B) →
      ‖(1 + ∑ k ∈ Finset.Ioc 0 K, T⁻¹ ^ k • nfX lam L k 1) * Ψ 1 -
          Z 1 * (1 + ∑ k ∈ Finset.Ioc 0 K, T⁻¹ ^ k • nfX lam L k 0)‖ ≤ M * B / T ^ K := by
  obtain ⟨M, hM⟩ := nf_remainder_le hlam hL hsep K
  exact ⟨M, nf_evolution_le_of_rem hlam hL hsep K hM⟩

/-- A `C⁰` function on `[0, 1]` has an antiderivative within `[0, 1]` vanishing at `0`. -/
theorem exists_antideriv_Icc {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) :
    ∃ F : ℝ → ℂ, F 0 = 0 ∧ ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F (f s) (Icc 0 1) s := by
  set g : ℝ → ℂ := fun t ↦ f (max 0 (min 1 t)) with hg
  have hgc : Continuous g := hf.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
    fun t ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  refine ⟨fun s ↦ ∫ t in (0 : ℝ)..s, g t, by simp, fun s hs ↦ ?_⟩
  have h := (hgc.integral_hasStrictDerivAt 0 s).hasDerivAt.hasDerivWithinAt (s := Icc (0 : ℝ) 1)
  have hgs : g s = f s := by simp [hg, max_eq_right hs.1, min_eq_right hs.2]
  rwa [hgs] at h

/-- An antiderivative within `[0, 1]` vanishing at `0` is bounded by the sup of the integrand. -/
theorem norm_antideriv_le {f F : ℝ → ℂ} {b : ℝ} (hF0 : F 0 = 0)
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F (f s) (Icc 0 1) s) (hb : ∀ s ∈ Icc (0 : ℝ) 1, ‖f s‖ ≤ b) :
    ∀ s ∈ Icc (0 : ℝ) 1, ‖F s‖ ≤ b := by
  intro s hs
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hF hb
    (left_mem_Icc.mpr zero_le_one) hs
  rw [hF0, sub_zero, sub_zero, Real.norm_of_nonneg hs.1] at h
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0 (left_mem_Icc.mpr zero_le_one))
  exact h.trans (mul_le_of_le_one_right hb0 hs.2)

/-- `exists_diag_evolution` with the constant explicit, `exp(Σ_{n≤K} Σ_p b_{n,p})`, from bounds `b_{n,p}` on the
`r_{n,p}`. -/
theorem exists_diag_evolution_of_bound {lam : Fin d → ℝ → ℝ} {r : ℕ → Fin d → ℝ → ℂ}
    (hlam : ∀ p, ContinuousOn (lam p) (Icc 0 1)) (hr : ∀ n p, ContinuousOn (r n p) (Icc 0 1)) (K : ℕ)
    {b : ℕ → Fin d → ℝ} (hb : ∀ n p, ∀ s ∈ Icc (0 : ℝ) 1, ‖r n p s‖ ≤ b n p) :
    ∀ T : ℝ, 1 ≤ T → ∃ Ψ : ℝ → 𝕄, (∀ s, ∃ v : Fin d → ℂ, Ψ s = diagonal v) ∧ Ψ 0 = 1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Ψ (-I • (((T : ℝ) : ℂ) •
        (diagonal (fun p ↦ ((lam p s : ℝ) : ℂ) + ∑ n ∈ Finset.Ioc 0 K, ((T⁻¹ ^ n : ℝ) : ℂ) * r n p s) * Ψ s)))
        (Icc 0 1) s) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ‖Ψ s‖ ≤ Real.exp (∑ n ∈ Finset.Ioc 0 K, ∑ p, b n p) := by
  choose Λ hΛ0 hΛ using fun p ↦ exists_antideriv_Icc (Complex.continuous_ofReal.comp_continuousOn (hlam p))
  choose R hR0 hR using fun n p ↦ exists_antideriv_Icc (hr n p)
  have hRb : ∀ n p, ∀ s ∈ Icc (0 : ℝ) 1, ‖R n p s‖ ≤ b n p := fun n p ↦ norm_antideriv_le (hR0 n p) (hR n p) (hb n p)
  -- `Λ_p` is real
  have hΛre : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, (Λ p s).im = 0 := by
    intro p s hs
    have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t ↦ (Λ p t).im) 0 (Icc 0 1) t := fun t ht ↦ by
      have := (Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t (hΛ p t ht))
      simpa using this
    have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd (C := 0) (fun _ _ ↦ by simp)
      (left_mem_Icc.mpr zero_le_one) hs
    simpa [hΛ0 p] using this
  intro T hT
  have hT0 : 0 < T := one_pos.trans_le hT
  set e : Fin d → ℝ → ℂ := fun p s ↦ Complex.exp (-I * (T : ℂ) *
    (Λ p s + ∑ n ∈ Finset.Ioc 0 K, ((T⁻¹ ^ n : ℝ) : ℂ) * R n p s)) with he
  set Dg : (Fin d → ℂ) →L[ℝ] 𝕄 := LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap (Fin d) ℝ ℂ) with hDg
  refine ⟨fun s ↦ diagonal (fun p ↦ e p s), fun s ↦ ⟨_, rfl⟩, ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · simp [he, hΛ0, hR0, diagonal_one]
  · have hep : ∀ p, HasDerivWithinAt (e p) (Complex.exp (-I * (T : ℂ) *
        (Λ p s + ∑ n ∈ Finset.Ioc 0 K, ((T⁻¹ ^ n : ℝ) : ℂ) * R n p s)) * (-I * (T : ℂ) *
        (((lam p s : ℝ) : ℂ) + ∑ n ∈ Finset.Ioc 0 K, ((T⁻¹ ^ n : ℝ) : ℂ) * r n p s))) (Icc 0 1) s := fun p ↦ by
      have hin : HasDerivWithinAt (fun t ↦ Λ p t + ∑ n ∈ Finset.Ioc 0 K, ((T⁻¹ ^ n : ℝ) : ℂ) * R n p t)
          (((lam p s : ℝ) : ℂ) + ∑ n ∈ Finset.Ioc 0 K, ((T⁻¹ ^ n : ℝ) : ℂ) * r n p s) (Icc 0 1) s :=
        (hΛ p s hs).add (by
          have h := HasDerivWithinAt.sum (u := Finset.Ioc 0 K)
            fun n _ ↦ (hR n p s hs).const_mul (((T⁻¹ ^ n : ℝ) : ℂ))
          rwa [Finset.sum_fn] at h)
      exact (hin.const_mul (-I * (T : ℂ))).cexp
    have hv := hasDerivWithinAt_pi.2 hep
    have hm := Dg.hasFDerivAt.comp_hasDerivWithinAt s hv
    refine hm.congr_deriv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [hDg, he, Matrix.diagonalLinearMap]
      ring
    · simp [hDg, Matrix.diagonalLinearMap, diagonal_apply_ne _ hij]
  · rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2 fun p ↦ ?_
    rw [he, Complex.norm_exp]
    refine Real.exp_le_exp.2 ?_
    have hre : (-I * (T : ℂ) * (Λ p s + ∑ n ∈ Finset.Ioc 0 K, ((T⁻¹ ^ n : ℝ) : ℂ) * R n p s)).re =
        T * ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n * (R n p s).im := by
      have hz : ∀ z : ℂ, (-I * (T : ℂ) * z).re = T * z.im := fun z ↦ by simp [Complex.mul_re, Complex.mul_im]
      rw [hz, Complex.add_im, hΛre p s hs, zero_add, Complex.im_sum]
      simp only [Complex.im_ofReal_mul]
    rw [hre, Finset.mul_sum]
    calc ∑ n ∈ Finset.Ioc 0 K, T * (T⁻¹ ^ n * (R n p s).im) ≤ ∑ n ∈ Finset.Ioc 0 K, b n p := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hn1 : 1 ≤ n := (Finset.mem_Ioc.1 hn).1
          have hTn : T * T⁻¹ ^ n ≤ 1 := by
            rw [show n = (n - 1) + 1 by omega, pow_succ, ← mul_assoc, mul_comm T, mul_assoc,
              mul_inv_cancel₀ hT0.ne', mul_one]
            exact pow_le_one₀ (inv_nonneg.2 hT0.le) (inv_le_one_of_one_le₀ hT)
          have hb0 : 0 ≤ b n p := (norm_nonneg _).trans (hb n p 0 (left_mem_Icc.mpr zero_le_one))
          calc T * (T⁻¹ ^ n * (R n p s).im) = (T * T⁻¹ ^ n) * (R n p s).im := by ring
            _ ≤ (T * T⁻¹ ^ n) * b n p := mul_le_mul_of_nonneg_left
                ((Complex.im_le_norm _).trans (hRb n p s hs)) (by positivity)
            _ ≤ 1 * b n p := mul_le_mul_of_nonneg_right hTn hb0
            _ = b n p := one_mul _
      _ ≤ ∑ n ∈ Finset.Ioc 0 K, ∑ p, b n p := Finset.sum_le_sum fun n _ ↦
          Finset.single_le_sum (f := fun q ↦ b n q)
            (fun q _ ↦ (norm_nonneg _).trans (hb n q 0 (left_mem_Icc.mpr zero_le_one))) (Finset.mem_univ p)

/-- **The diagonal evolution of the truncated normal form.** For real `λ_p` and complex `r_{n,p}` continuous on
`[0, 1]` there is `B` such that for every `T ≥ 1` the diagonal family
`N_T = diag(λ_p + Σ_{n≤K} T^{-n} r_{n,p})` has an evolution `Ψ_T` (`iΨ' = T N_T Ψ`, `Ψ(0) = 1`, not necessarily
unitary) with `‖Ψ_T‖ ≤ B` on `[0, 1]`: the imaginary parts enter only at orders `T^{1−n}`, `n ≥ 1`. -/
theorem exists_diag_evolution {lam : Fin d → ℝ → ℝ} {r : ℕ → Fin d → ℝ → ℂ}
    (hlam : ∀ p, ContinuousOn (lam p) (Icc 0 1)) (hr : ∀ n p, ContinuousOn (r n p) (Icc 0 1)) (K : ℕ) :
    ∃ B : ℝ, ∀ T : ℝ, 1 ≤ T → ∃ Ψ : ℝ → 𝕄, (∀ s, ∃ v : Fin d → ℂ, Ψ s = diagonal v) ∧ Ψ 0 = 1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Ψ (-I • (((T : ℝ) : ℂ) •
        (diagonal (fun p ↦ ((lam p s : ℝ) : ℂ) + ∑ n ∈ Finset.Ioc 0 K, ((T⁻¹ ^ n : ℝ) : ℂ) * r n p s) * Ψ s)))
        (Icc 0 1) s) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ‖Ψ s‖ ≤ B := by
  choose b hb using fun n p ↦ isCompact_Icc.exists_bound_of_continuousOn (hr n p)
  exact ⟨_, exists_diag_evolution_of_bound hlam hr K hb⟩

/-- `nf_evolution_diag` with the constant explicit: `M · exp(Σ_{n≤K} Σ_p b_{n,p})`, from the remainder constant `M`
and bounds `b_{n,p}` on the diagonal entries of the normal-form residues `nfRes`. -/
theorem nf_evolution_diag_of_bound {lam : Fin d → ℝ → ℝ} {L : ℕ → ℝ → 𝕄} (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1))
    (hL : ∀ n, ContDiffOn ℝ ∞ (L n) (Icc 0 1))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s) (K : ℕ)
    {M : ℝ} (hM : ∀ s ∈ Icc (0 : ℝ) 1, ∀ ε ∈ Icc (0 : ℝ) 1,
      ‖(diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, ε ^ n • L n s) *
          (1 + ∑ k ∈ Finset.Ioc 0 K, ε ^ k • nfX lam L k s) -
          I • (ε • ∑ n ∈ Finset.Ioc 0 K, ε ^ n • derivWithin (nfX lam L n) (Icc 0 1) s) -
          (1 + ∑ k ∈ Finset.Ioc 0 K, ε ^ k • nfX lam L k s) *
            (diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, ε ^ n • nfΓ lam L n s)‖ ≤
        M * ε ^ (K + 1))
    {b : ℕ → Fin d → ℝ} (hb : ∀ n p, ∀ s ∈ Icc (0 : ℝ) 1, ‖nfRes lam L n s p p‖ ≤ b n p) :
    ∀ T : ℝ, 1 ≤ T → ∃ Ψ : ℝ → 𝕄, (∀ s, ∃ v : Fin d → ℂ, Ψ s = diagonal v) ∧ Ψ 0 = 1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Ψ (-I • (((T : ℝ) : ℂ) •
        ((diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • nfΓ lam L n s) * Ψ s)))
        (Icc 0 1) s) ∧
      ∀ Z : ℝ → 𝕄,
      (∀ s ∈ Icc (0 : ℝ) 1,
        (diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • L n s).IsHermitian) →
      IsEvolution (fun s ↦ ((T : ℝ) : ℂ) •
        (diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • L n s)) Z 0 1 →
      ‖(1 + ∑ k ∈ Finset.Ioc 0 K, T⁻¹ ^ k • nfX lam L k 1) * Ψ 1 -
          Z 1 * (1 + ∑ k ∈ Finset.Ioc 0 K, T⁻¹ ^ k • nfX lam L k 0)‖ ≤ M * Real.exp (∑ n ∈ Finset.Ioc 0 K, ∑ p, b n p) / T ^ K := by
  have hnf := contDiffOn_nfRes hlam hL hsep
  have hrc : ∀ n p, ContinuousOn (fun s ↦ nfRes lam L n s p p) (Icc 0 1) := fun n p ↦
    (continuous_apply p).comp_continuousOn ((continuous_apply p).comp_continuousOn (hnf n).1.continuousOn)
  intro T hT
  obtain ⟨Ψ, hΨd, hΨ0, hΨ, hΨB⟩ :=
    exists_diag_evolution_of_bound (fun p ↦ (hlam p).continuousOn) hrc K hb T hT
  have hM' := nf_evolution_le_of_rem hlam hL hsep K hM
  have hdiag : ∀ s, diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • nfΓ lam L n s =
      diagonal (fun p ↦ ((lam p s : ℝ) : ℂ) + ∑ n ∈ Finset.Ioc 0 K, ((T⁻¹ ^ n : ℝ) : ℂ) * nfRes lam L n s p p) := by
    intro s
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [nfΓ, Matrix.sum_apply, Complex.real_smul]
    · simp [nfΓ, Matrix.sum_apply, diagonal_apply_ne _ hij]
  have hΨ' : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Ψ (-I • (((T : ℝ) : ℂ) •
      ((diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • nfΓ lam L n s) * Ψ s)))
      (Icc 0 1) s := fun s hs ↦ by rw [hdiag s]; exact hΨ s hs
  refine ⟨Ψ, hΨd, hΨ0, hΨ', fun Z hLh hZ ↦ ?_⟩
  exact (hM' T hT Z Ψ _ hLh hZ hΨ' hΨ0 hΨB).trans_eq (by ring)

/-- **Item (15a), evolution form of the normal form.** Let `λ_p`, `L_n` be `C^∞` on `[0, 1]` with pointwise distinct
`λ_p`, `X_n = nfX`, `Γ_n = nfΓ` (diagonal), `G_T = 1 + Σ_{k≤K} T^{-k} X_k`. There is `M` such that for every
`T ≥ 1` there is a diagonal family `Ψ_T` solving `iΨ' = T(diag λ + Σ_{n≤K} T^{-n} Γ_n)Ψ`, `Ψ(0) = 1`, with
`‖G_T(1) Ψ_T(1) − Z(1) G_T(0)‖ ≤ M T^{-K}` for every evolution `Z` of `T(diag λ + Σ_{n≤K} T^{-n} L_n)` (assumed
Hermitian on `[0, 1]`). -/
theorem nf_evolution_diag {lam : Fin d → ℝ → ℝ} {L : ℕ → ℝ → 𝕄} (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1))
    (hL : ∀ n, ContDiffOn ℝ ∞ (L n) (Icc 0 1))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s) (K : ℕ) :
    ∃ M : ℝ, ∀ T : ℝ, 1 ≤ T → ∃ Ψ : ℝ → 𝕄, (∀ s, ∃ v : Fin d → ℂ, Ψ s = diagonal v) ∧ Ψ 0 = 1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Ψ (-I • (((T : ℝ) : ℂ) •
        ((diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • nfΓ lam L n s) * Ψ s)))
        (Icc 0 1) s) ∧
      ∀ Z : ℝ → 𝕄,
      (∀ s ∈ Icc (0 : ℝ) 1,
        (diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • L n s).IsHermitian) →
      IsEvolution (fun s ↦ ((T : ℝ) : ℂ) •
        (diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • L n s)) Z 0 1 →
      ‖(1 + ∑ k ∈ Finset.Ioc 0 K, T⁻¹ ^ k • nfX lam L k 1) * Ψ 1 -
          Z 1 * (1 + ∑ k ∈ Finset.Ioc 0 K, T⁻¹ ^ k • nfX lam L k 0)‖ ≤ M / T ^ K := by
  have hnf := contDiffOn_nfRes hlam hL hsep
  have hrc : ∀ n p, ContinuousOn (fun s ↦ nfRes lam L n s p p) (Icc 0 1) := fun n p ↦
    (continuous_apply p).comp_continuousOn ((continuous_apply p).comp_continuousOn (hnf n).1.continuousOn)
  obtain ⟨M, hM⟩ := nf_remainder_le hlam hL hsep K
  choose b hb using fun n p ↦ isCompact_Icc.exists_bound_of_continuousOn (hrc n p)
  exact ⟨_, nf_evolution_diag_of_bound hlam hL hsep K hM hb⟩

end RoundedClocksExt
