/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersNormalFormFlat

/-!
# Item (15a): the normal form of `H_K` in a diagonalizing frame

normalform.tex, Theorem `thm:nf`, the frame step. Let `A` be a smooth unitary frame on `[0, 1]` with
`H A = A diag λ` (Kato's transport, `kato_frame`), and `H_K = H + Σ_{n=1}^K T^{-n} Φ_n`. In slow time the frame turns
the generator `T H_K` into `T(D + Σ_{n=1}^K T^{-n} L_n)` (`gaugedGen`), with
`L_1 = A⋆Φ₁A − i A⋆A'` and `L_n = A⋆Φ_nA` for `n ≥ 2` (`frameL`, `gaugedGen_eq_frameL`). Feeding these `L_n` to the
normal-form recursion (`nfRes`, `nfX`, `nfΓ`):

* `nf_frame_evolution_flat`: if `Φ_n` (`n ≥ 1`) and `A'` are flat at `0` and `1`, then every evolution `Y` of
  `T H_K` satisfies `‖Y(1) − A(1) Ψ_T(1) A(0)⋆‖ ≤ M T^{-K}`, `Ψ_T` the diagonal evolution of
  `T(D + Σ T^{-n} Γ_n)`.

This is the normal-form hypothesis of `cor_fixed_of_normalForm` in its evolution form, with `W = A`, proved for
smooth `λ`, `Φ_n`, `A` (the `C^∞` of `A` from `contDiffOn_of_hasDerivWithinAt_mul`). Not derived here: flatness of
`A'` from flatness of `H` (it needs flatness of the spectral projections).
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The corrections of the frame generator: `L_n = A⋆Φ_nA − [n = 1] i A⋆A'`. -/
def frameL (A : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (n : ℕ) (s : ℝ) : 𝕄 :=
  star (A s) * Φ n s * A s - (if n = 1 then I • (star (A s) * derivWithin A (Icc 0 1) s) else 0)

/-- **The frame generator.** For `H A = A diag λ` and `A⋆A = 1`:
`A⋆ H_K A − (i/T) A⋆A' = D + Σ_{n=1}^K T^{-n} L_n` (`K ≥ 1`). -/
theorem gaugedGen_eq_frameL {lam : Fin d → ℝ → ℝ} {H A : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} {K : ℕ} (hK : 1 ≤ K)
    {T s : ℝ} (hAu : star (A s) * A s = 1)
    (hHA : H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ))) :
    gaugedGen (fun t ↦ H t + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • Φ n t) A (derivWithin A (Icc 0 1)) T s =
      diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • frameL A Φ n s := by
  have hdiag : star (A s) * H s * A s = diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) := by
    rw [Matrix.mul_assoc, hHA, ← Matrix.mul_assoc, hAu, Matrix.one_mul]
  have h1 : (1 : ℕ) ∈ Finset.Ioc 0 K := Finset.mem_Ioc.mpr ⟨zero_lt_one, hK⟩
  have hite : ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n •
      (if n = 1 then I • (star (A s) * derivWithin A (Icc 0 1) s) else (0 : 𝕄)) =
      T⁻¹ • (I • (star (A s) * derivWithin A (Icc 0 1) s)) := by
    simp only [smul_ite, smul_zero]
    rw [Finset.sum_ite_eq' _ 1, if_pos h1, pow_one]
  simp only [gaugedGen, frameL, smul_sub, Finset.sum_sub_distrib, hite]
  rw [Matrix.mul_add, Matrix.add_mul, hdiag, Finset.mul_sum, Finset.sum_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  rw [← Complex.coe_smul, one_div]
  abel

theorem contDiffOn_star' {A : ℝ → 𝕄} {D : Set ℝ} (h : ContDiffOn ℝ ∞ A D) :
    ContDiffOn ℝ ∞ (fun s ↦ star (A s)) D :=
  ((starL' ℝ : 𝕄 ≃L[ℝ] 𝕄) : 𝕄 →L[ℝ] 𝕄).contDiff.comp_contDiffOn h

/-- `A⋆A'` is anti-Hermitian for a `C¹` unitary family (derivatives within `[0, 1]`). -/
theorem star_mul_deriv_skew {A : ℝ → 𝕄} (hA : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ A (Icc 0 1) s)
    (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    star (star (A t) * derivWithin A (Icc 0 1) t) = -(star (A t) * derivWithin A (Icc 0 1) t) := by
  have hW := (hA t ht).hasDerivWithinAt
  have h1 : HasDerivWithinAt (fun s ↦ star (A s) * A s)
      (star (derivWithin A (Icc 0 1) t) * A t + star (A t) * derivWithin A (Icc 0 1) t) (Icc 0 1) t :=
    hW.star.mul hW
  have h2 : HasDerivWithinAt (fun s ↦ star (A s) * A s) 0 (Icc 0 1) t :=
    (hasDerivWithinAt_const t _ (1 : 𝕄)).congr (fun s hs ↦ hAu s hs) (hAu t ht)
  have h := (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ h1 h2
  rw [StarMul.star_mul, star_star]
  exact eq_neg_of_add_eq_zero_left h

/-- `frameL` is flat where `Φ_n` (`n ≥ 1`) and `A'` are. -/
theorem frameL_flat {A : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} (hA : ContDiffOn ℝ ∞ A (Icc 0 1))
    (hΦ : ∀ n, ContDiffOn ℝ ∞ (Φ n) (Icc 0 1)) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (hΦf : ∀ n, 1 ≤ n → FlatAt (Icc 0 1) (Φ n) s₀) (hA'f : FlatAt (Icc 0 1) (derivWithin A (Icc 0 1)) s₀)
    (n : ℕ) (hn : 1 ≤ n) : FlatAt (Icc 0 1) (frameL A Φ n) s₀ := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hA' : ContDiffOn ℝ ∞ (derivWithin A (Icc 0 1)) (Icc 0 1) := hA.derivWithin hD (by simp)
  have hm : FlatAt (Icc 0 1) (fun s ↦ star (A s) * Φ n s * A s) s₀ :=
    flatAt_mul_right hD hs₀ ((contDiffOn_star' hA).mul (hΦ n)) hA (flatAt_mul_left hD hs₀ (contDiffOn_star' hA) (hΦ n) (hΦf n hn))
  by_cases h1 : n = 1
  · subst h1
    have e : frameL A Φ 1 = fun s ↦ star (A s) * Φ 1 s * A s - I • (star (A s) * derivWithin A (Icc 0 1) s) := by
      funext s; simp [frameL]
    rw [e]
    exact flatAt_sub hD hs₀ (((contDiffOn_star' hA).mul (hΦ 1)).mul hA) (((contDiffOn_star' hA).mul hA').const_smul I) hm
      (flatAt_const_smul I (flatAt_mul_left hD hs₀ (contDiffOn_star' hA) hA' hA'f))
  · have e : frameL A Φ n = fun s ↦ star (A s) * Φ n s * A s := by
      funext s; simp [frameL, h1]
    rw [e]; exact hm

/-- The conclusion of `nf_frame_evolution_flat` with a fixed constant `M`. -/
def NfFrameEvolBound (lam : Fin d → ℝ → ℝ) (H A : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (K : ℕ) (M : ℝ) : Prop :=
  ∀ T : ℝ, 1 ≤ T → ∃ Ψ : ℝ → 𝕄, (∀ s, ∃ v : Fin d → ℂ, Ψ s = diagonal v) ∧ Ψ 0 = 1 ∧
    (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Ψ (-I • (((T : ℝ) : ℂ) •
      ((diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • nfΓ lam (frameL A Φ) n s) *
        Ψ s))) (Icc 0 1) s) ∧
    ∀ Y : ℝ → 𝕄, IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • (H s + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • Φ n s)) Y 0 1 →
      ‖Y 1 - A 1 * Ψ 1 * star (A 0)‖ ≤ M / T ^ K

/-- `nf_frame_evolution_flat` with the constant of `nf_evolution_flat` (for `L = frameL A Φ`) passed through. -/
theorem nf_frame_evolution_flat_of_const {lam : Fin d → ℝ → ℝ} {H A : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} {K : ℕ} (hK : 1 ≤ K)
    (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (hHc : ContinuousOn H (Icc 0 1)) (hHh : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hA : ContDiffOn ℝ ∞ A (Icc 0 1)) (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    (hΦ : ∀ n, ContDiffOn ℝ ∞ (Φ n) (Icc 0 1)) (hΦh : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (Φ n s).IsHermitian)
    (hΦ0 : ∀ n, 1 ≤ n → FlatAt (Icc 0 1) (Φ n) 0) (hΦ1 : ∀ n, 1 ≤ n → FlatAt (Icc 0 1) (Φ n) 1)
    (hA'0 : FlatAt (Icc 0 1) (derivWithin A (Icc 0 1)) 0) (hA'1 : FlatAt (Icc 0 1) (derivWithin A (Icc 0 1)) 1)
    {M : ℝ} (hM : NfFlatEvolBound lam (frameL A Φ) K M) : NfFrameEvolBound lam H A Φ K M := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hA' : ContDiffOn ℝ ∞ (derivWithin A (Icc 0 1)) (Icc 0 1) := hA.derivWithin hD (by simp)
  have hAd : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ A (Icc 0 1) s :=
    fun s hs ↦ hA.differentiableOn (by simp) s hs
  have hL : ∀ n, ContDiffOn ℝ ∞ (frameL A Φ n) (Icc 0 1) := by
    intro n
    by_cases hn : n = 1
    · have e : frameL A Φ n = fun s ↦ star (A s) * Φ n s * A s - I • (star (A s) * derivWithin A (Icc 0 1) s) := by
        funext s; simp [frameL, hn]
      rw [e]; exact (((contDiffOn_star' hA).mul (hΦ n)).mul hA).sub (((contDiffOn_star' hA).mul hA').const_smul I)
    · have e : frameL A Φ n = fun s ↦ star (A s) * Φ n s * A s := by
        funext s; simp [frameL, hn]
      rw [e]; exact ((contDiffOn_star' hA).mul (hΦ n)).mul hA
  intro T hT
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  obtain ⟨Ψ, hΨd, hΨ0, hΨ, hZ⟩ := hM T hT
  refine ⟨Ψ, hΨd, hΨ0, hΨ, fun Y hY ↦ ?_⟩
  have hHKc : ContinuousOn (fun t ↦ H t + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • Φ n t) (Icc 0 1) :=
    hHc.add (continuousOn_finset_sum _ fun n _ ↦ (hΦ n).continuousOn.const_smul _)
  have hgen : ∀ s ∈ Icc (0 : ℝ) 1,
      gaugedGen (fun t ↦ H t + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • Φ n t) A (derivWithin A (Icc 0 1)) T s =
        diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • frameL A Φ n s :=
    fun s hs ↦ gaugedGen_eq_frameL hK (hAu s hs) (hHA s hs)
  have hLh : ∀ s ∈ Icc (0 : ℝ) 1,
      (diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • frameL A Φ n s).IsHermitian := by
    intro s hs
    rw [← hgen s hs]
    have hK' : (H s + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • Φ n s).IsHermitian :=
      (hHh s hs).add (by
        unfold Matrix.IsHermitian
        rw [Matrix.conjTranspose_sum]
        exact Finset.sum_congr rfl fun n _ ↦ by rw [Matrix.conjTranspose_smul, star_trivial, (hΦh n s hs).eq])
    unfold gaugedGen Matrix.IsHermitian
    rw [Matrix.conjTranspose_sub]
    congr 1
    · rw [← Matrix.star_eq_conjTranspose, StarMul.star_mul, StarMul.star_mul, star_star,
        Matrix.star_eq_conjTranspose (H s + _), hK'.eq, Matrix.mul_assoc]
    · rw [← Matrix.star_eq_conjTranspose, star_smul, star_smul, star_mul_deriv_skew hAd hAu hs]
      simp only [Complex.star_def, Complex.conj_I, Complex.conj_ofReal, smul_neg, neg_smul, neg_neg]
  refine gauge_transfer (HK := fun t ↦ H t + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • Φ n t) (W := A)
    (W' := derivWithin A (Icc 0 1)) hT0 hY hHKc (fun s hs ↦ (hAd s hs).hasDerivWithinAt) hA'.continuousOn hAu hAu'
    (fun _ hZev ↦ ?_)
  obtain ⟨hc, hz0, hu, S, hS, hd⟩ := hZev
  have hZev' : IsEvolution (fun s ↦ ((T : ℝ) : ℂ) •
      (diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • frameL A Φ n s))
      (fun s ↦ star (A s) * Y s * A 0) 0 1 :=
    ⟨hc, hz0, hu, S, hS, fun t ht hts ↦ by
      have h := hd t ht hts
      simp only [] at h ⊢
      rwa [hgen t ht] at h⟩
  have hb := hZ (fun s ↦ star (A s) * Y s * A 0) hLh hZev'
  rw [norm_sub_rev]
  exact hb

/-- **Item (15a): the normal form of `H_K` at flat ends.** Let `λ_p` be smooth and pointwise distinct on `[0, 1]`,
`A` a smooth unitary family with `H A = A diag λ` (Kato's transport), `Φ_n` smooth Hermitian, `H` continuous
Hermitian, `H_K = H + Σ_{n=1}^K T^{-n} Φ_n`, `K ≥ 1`. If `Φ_n` (`n ≥ 1`) and `A'` are flat at `0` and `1`, there is
`M` such that for every `T ≥ 1` the diagonal evolution `Ψ_T` of `T(D + Σ_{n≤K} T^{-n} Γ_n)` (`Γ_n = nfΓ` for the
frame corrections `frameL`) satisfies `‖Y(1) − A(1) Ψ_T(1) A(0)⋆‖ ≤ M T^{-K}` for every evolution `Y` of `T H_K`
(slow time). -/
theorem nf_frame_evolution_flat {lam : Fin d → ℝ → ℝ} {H A : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} {K : ℕ} (hK : 1 ≤ K)
    (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (hHc : ContinuousOn H (Icc 0 1)) (hHh : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hA : ContDiffOn ℝ ∞ A (Icc 0 1)) (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    (hΦ : ∀ n, ContDiffOn ℝ ∞ (Φ n) (Icc 0 1)) (hΦh : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (Φ n s).IsHermitian)
    (hΦ0 : ∀ n, 1 ≤ n → FlatAt (Icc 0 1) (Φ n) 0) (hΦ1 : ∀ n, 1 ≤ n → FlatAt (Icc 0 1) (Φ n) 1)
    (hA'0 : FlatAt (Icc 0 1) (derivWithin A (Icc 0 1)) 0) (hA'1 : FlatAt (Icc 0 1) (derivWithin A (Icc 0 1)) 1) :
    ∃ M : ℝ, ∀ T : ℝ, 1 ≤ T → ∃ Ψ : ℝ → 𝕄, (∀ s, ∃ v : Fin d → ℂ, Ψ s = diagonal v) ∧ Ψ 0 = 1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Ψ (-I • (((T : ℝ) : ℂ) •
        ((diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • nfΓ lam (frameL A Φ) n s) *
          Ψ s))) (Icc 0 1) s) ∧
      ∀ Y : ℝ → 𝕄, IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • (H s + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • Φ n s)) Y 0 1 →
        ‖Y 1 - A 1 * Ψ 1 * star (A 0)‖ ≤ M / T ^ K := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hA' : ContDiffOn ℝ ∞ (derivWithin A (Icc 0 1)) (Icc 0 1) := hA.derivWithin hD (by simp)
  have hAd : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ A (Icc 0 1) s :=
    fun s hs ↦ hA.differentiableOn (by simp) s hs
  have hL : ∀ n, ContDiffOn ℝ ∞ (frameL A Φ n) (Icc 0 1) := by
    intro n
    by_cases hn : n = 1
    · have e : frameL A Φ n = fun s ↦ star (A s) * Φ n s * A s - I • (star (A s) * derivWithin A (Icc 0 1) s) := by
        funext s; simp [frameL, hn]
      rw [e]; exact (((contDiffOn_star' hA).mul (hΦ n)).mul hA).sub (((contDiffOn_star' hA).mul hA').const_smul I)
    · have e : frameL A Φ n = fun s ↦ star (A s) * Φ n s * A s := by
        funext s; simp [frameL, hn]
      rw [e]; exact ((contDiffOn_star' hA).mul (hΦ n)).mul hA
  obtain ⟨M, hM⟩ := nf_evolution_flat hlam hL hsep (frameL_flat hA hΦ h0 hΦ0 hA'0)
    (frameL_flat hA hΦ h1 hΦ1 hA'1) K
  exact ⟨M, nf_frame_evolution_flat_of_const hK hlam hsep hHc hHh hA hAu hAu' hHA hΦ hΦh hΦ0 hΦ1 hA'0 hA'1 hM⟩

end RoundedClocksExt
