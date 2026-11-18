/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersOneCell

/-!
# All orders: the cell propagator and Lemma `cell`

The Schrödinger-picture cell propagator `P` of `τ ↦ K̃_K(s + ετ)` on `[-1/2, 1/2]` (from `P(-1/2) = 1`)
is carried to the interaction picture by `U(τ) = e^{iτH(s)} P(τ) e^{-iH(s)/2}` (`interPict`): `U(-1/2) = 1`,
`U' = -i u U` with `u = interGen` (`hasDerivAt_interPict`), and
`P(1/2) - e^{-iH(s)} = e^{-iH(s)/2} (U(1/2) - 1) e^{-iH(s)/2}` (`cellProp_sub_evol`). Combined with
`one_cell_interaction'` this is Lemma `cell`: `‖P(1/2) - e^{-iH(s)}‖ ≤ C ε^{K+1}` (`one_cell`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The interaction picture of a cell propagator `P`: `U(τ) = e^{iτH} P(τ) e^{-iH/2}`. -/
def interPict (G : 𝕄) (P : ℝ → 𝕄) (τ : ℝ) : 𝕄 := evol G (-τ) * P τ * evol G (-(1 / 2))

theorem interPict_start (G : 𝕄) {P : ℝ → 𝕄} (hP : P (-1 / 2) = 1) : interPict G P (-1 / 2) = 1 := by
  rw [interPict, hP, mul_one, ← evol_add]
  norm_num [evol_zero]

theorem continuousOn_interPict (G : 𝕄) {P : ℝ → 𝕄} {S : Set ℝ} (hP : ContinuousOn P S) :
    ContinuousOn (interPict G P) S :=
  (((continuous_evol' G).comp continuous_neg).continuousOn.mul hP).mul continuousOn_const

/-- `d/dτ e^{iτG} = e^{iτG} (iG)`. -/
theorem hasDerivAt_evol_neg (G : 𝕄) (τ : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ evol G (-τ)) ((I • G) * evol G (-τ)) τ := by
  have h := (hasDerivAt_evol G (-τ)).scomp τ (hasDerivAt_neg τ)
  simpa [neg_smul, smul_neg, neg_mul] using h

/-- The interaction picture of a propagator of `K` is a propagator of
`u(τ) = e^{iτG} (K(τ) - G) e^{-iτG}`. -/
theorem hasDerivAt_interPict {G : 𝕄} {K P : ℝ → 𝕄} {τ : ℝ}
    (hP : HasDerivAt P (-I • (K τ * P τ)) τ) :
    HasDerivAt (interPict G P) (-I • (conjH G (K τ - G) τ * interPict G P τ)) τ := by
  have h := ((hasDerivAt_evol_neg G τ).mul hP).mul_const (evol G (-(1 / 2)))
  convert h using 1
  have hcancel : ∀ X : 𝕄, evol G τ * (evol G (-τ) * X) = X := fun X ↦ by
    rw [← mul_assoc, ← evol_add, add_neg_cancel, evol_zero, one_mul]
  have hc : ∀ Y : 𝕄, evol G (-τ) * (G * Y) = G * (evol G (-τ) * Y) := by
    intro Y
    have := (commute_evol G (-τ)).eq
    rw [smul_mul_assoc, mul_smul_comm] at this
    have hI : (-I : ℂ) ≠ 0 := neg_ne_zero.mpr I_ne_zero
    have h2 := smul_right_injective 𝕄 hI this
    rw [← mul_assoc, ← h2, mul_assoc]
  simp only [interPict, conjH, add_mul, sub_mul, mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm,
    mul_assoc, hcancel, hc, neg_smul, neg_mul, mul_neg]
  abel

/-- `P(1/2) - e^{-iG} = e^{-iG/2} (U(1/2) - 1) e^{-iG/2}`. -/
theorem cellProp_sub_evol (G : 𝕄) (P : ℝ → 𝕄) :
    P (1 / 2) - evol G 1 = evol G (1 / 2) * (interPict G P (1 / 2) - 1) * evol G (1 / 2) := by
  have h1 : evol G (1 / 2) * evol G (-(1 / 2)) = 1 := by
    rw [← evol_add, add_neg_cancel, evol_zero]
  have h2 : evol G (-(1 / 2)) * evol G (1 / 2) = 1 := by
    rw [← evol_add, neg_add_cancel, evol_zero]
  have h3 : evol G (1 / 2) * evol G (1 / 2) = evol G 1 := by
    rw [← evol_add]; norm_num
  rw [interPict, mul_sub, sub_mul, mul_one, h3]
  congr 1
  symm
  calc evol G (1 / 2) * (evol G (-(1 / 2)) * P (1 / 2) * evol G (-(1 / 2))) * evol G (1 / 2)
      = (evol G (1 / 2) * evol G (-(1 / 2))) * P (1 / 2) * (evol G (-(1 / 2)) * evol G (1 / 2)) := by
        simp only [mul_assoc]
    _ = P (1 / 2) := by rw [h1, h2, one_mul, mul_one]

/-- **Lemma `cell`.** Let `P` be the propagator of `τ ↦ K̃_K(s + ετ)` on the cell (from
`P(-1/2) = 1`, continuous on the closed cell, differentiable in the open cell). Under the hypotheses of
`one_cell_interaction'`,
`‖P(1/2) - e^{-iH(s)}‖ ≤ (C_H + Σ C_n) ε^{K+1} + (e^B - 1) ε^{K+1}/(1 - ε)`. -/
theorem one_cell {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} {s : ℝ}
    (hH : ∀ t, (H t).IsHermitian) (hΦ : ∀ l t, (Φ l t).IsHermitian) (hsm : ContDiff ℝ ∞ H)
    (hΦsm : ∀ n, ContDiff ℝ ∞ (Φ n)) {K : ℕ}
    (hc : ∀ q, 1 ≤ q → q ≤ K → cellCoeff H Φ q s = 0)
    {M : ℕ → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hM : ∀ m, 1 ≤ m → m ≤ K → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖uCoeff H Φ m s τ‖ ≤ M m)
    (hMB : ∑ m ∈ Finset.range K, M (m + 1) ≤ B) {CH : ℝ} {CΦ : ℕ → ℝ}
    (hCH : ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv (K + 1) H y‖ ≤ CH)
    (hCΦ : ∀ n ∈ Finset.Icc 1 K, ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv (K - n + 1) (Φ n) y‖ ≤ CΦ n)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (hcell : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), s + ε * τ ∈ Icc (0 : ℝ) 1)
    {P : ℝ → 𝕄} (hPc : ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2))) (hP0 : P (-1 / 2) = 1)
    (hP : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt P (-I • (corrGen H Φ K ε (s + ε * τ) * P τ)) τ) :
    ‖P (1 / 2) - evol (H s) 1‖ ≤ (CH + ∑ n ∈ Finset.Icc 1 K, CΦ n) * ε ^ (K + 1) +
      (Real.exp B - 1) * ε ^ (K + 1) / (1 - ε) := by
  have hU := one_cell_interaction' (U := interPict (H s) P) hH hΦ hsm hΦsm hc hB0 hM hMB hCH hCΦ
    hε0 hε1 hs hcell (continuousOn_interPict _ hPc) (interPict_start _ hP0)
    (fun τ hτ ↦ hasDerivAt_interPict (G := H s) (K := fun τ ↦ corrGen H Φ K ε (s + ε * τ))
      (hP τ hτ))
  rw [cellProp_sub_evol, norm_evol_mul_mul_evol (hH s) (hH s)]
  exact hU

/-- **Lemma `cell`, uniform form.** For `C^∞` Hermitian `H` of width `w < 2π` and the corrections
`Φ = Phi H`, there is a constant `C` (depending on `K` and `H` only) such that for every sample
`s ∈ [0,1]`, every `0 ≤ ε ≤ 1/2` with the cell `s + ε[-1/2, 1/2]` inside `[0,1]`, and every propagator
`P` of `τ ↦ K̃_K(s + ετ)` on the cell, `‖P(1/2) - e^{-iH(s)}‖ ≤ C ε^{K+1}`. -/
theorem one_cell_uniform (H : ℝ → 𝕄) (hH : ∀ t, (H t).IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s p q, |(hH s).eigenvalues p - (hH s).eigenvalues q| ≤ w)
    (hsm : ContDiff ℝ ∞ H) (K : ℕ) :
    ∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 2 →
      (∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), s + ε * τ ∈ Icc (0 : ℝ) 1) →
      ∀ P : ℝ → 𝕄, ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2)) → P (-1 / 2) = 1 →
        (∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
          HasDerivAt P (-I • (corrGen H (Phi H) K ε (s + ε * τ) * P τ)) τ) →
        ‖P (1 / 2) - evol (H s) 1‖ ≤ C * ε ^ (K + 1) := by
  have hΦsm : ∀ n, ContDiff ℝ ∞ (Phi H n) := contDiff_Phi H hH hw hwidth hsm
  have hΦ : ∀ l t, (Phi H l t).IsHermitian := Phi_isHermitian H hH hw hwidth
  -- derivative bounds by compactness
  obtain ⟨CH, hCH⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (contDiff_iteratedDeriv hsm (K + 1)).continuous.continuousOn (s := Icc (0 : ℝ) 1)
  have hΦb : ∀ n, ∃ C : ℝ, ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv (K - n + 1) (Phi H n) y‖ ≤ C :=
    fun n ↦ isCompact_Icc.exists_bound_of_continuousOn
      (contDiff_iteratedDeriv (hΦsm n) _).continuous.continuousOn
  choose CΦ hCΦ using hΦb
  -- bounds on the generators by compactness
  have hMb : ∀ m, ∃ Mm : ℝ, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2),
      ‖uCoeff H (Phi H) m p.1 p.2‖ ≤ Mm := fun m ↦
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (contDiff_uCoeff hsm hΦsm m).continuous.continuousOn
  choose M hM using hMb
  have hM0 : ∀ m, 0 ≤ M m := fun m ↦
    (norm_nonneg _).trans (hM m (0, 0) (Set.mk_mem_prod (by norm_num) (by norm_num)))
  set B := ∑ m ∈ Finset.range K, M (m + 1) with hBdef
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun m _ ↦ hM0 (m + 1)
  refine ⟨(CH + ∑ n ∈ Finset.Icc 1 K, CΦ n) + 2 * (Real.exp B - 1), ?_⟩
  intro s hs ε hε0 hε1 hcell P hPc hP0 hP
  have h := one_cell hH hΦ hsm hΦsm (K := K)
    (fun q hq _ ↦ cellCoeff_Phi_eq_zero H hH hw hwidth q hq s) hB0
    (fun m _ _ τ hτ ↦ hM m (s, τ) (Set.mk_mem_prod hs hτ)) le_rfl hCH
    (fun n _ ↦ hCΦ n) hε0 (by linarith) hs hcell hPc hP0 hP
  refine h.trans ?_
  have hexp : 0 ≤ Real.exp B - 1 := by linarith [Real.one_le_exp hB0]
  have hεK : 0 ≤ ε ^ (K + 1) := pow_nonneg hε0 _
  have htail : (Real.exp B - 1) * ε ^ (K + 1) / (1 - ε) ≤ 2 * (Real.exp B - 1) * ε ^ (K + 1) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hexp hεK]
  nlinarith [htail]

end RoundedClocksExt
