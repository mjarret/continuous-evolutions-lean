/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersCellHub
public import RoundedClocksExt.AllOrdersSamples

/-!
# The cell lemmas as instances of the cell expansion (driver 12, target S2)

* `cell_expansion_on`: the forward cell. The generator is `H + Σ_{n ≤ K} ε^n Φ_n` on the cell
  `s + ε[-1/2, 1/2]`; its interaction-picture `z`-coefficients are `uCoeffOn`, the remainder constant is
  `C_H + Σ_n C_{Φ_n}` (sup bounds of the top derivatives). The Dyson coefficients are `cellCoeffOn`.
* `one_cell_of_cell_expansion`: lem:cell. If the cell coefficients `c_1, …, c_K` vanish at `s` the cell evolution
  is `e^{-iH(s)}` up to `cellHubC · ε^{K+1}`; with `Φ = PhiOn` the vanishing is
  `cellCoeffOn_PhiOn_eq_zero_of_isUnit`, so only invertibility of the cell average is used (`one_cell_PhiOn`).
* `sample_cell_expansion`: the sample. A constant generator `G + Σ_{n ≤ K} ε^n γ_n` is a polynomial in `ε` with no
  remainder (`R = 0`); its Dyson coefficients are `sampCoeff G γ`. Theorem `vals` (1) is the triangle inequality
  between this and `cell_expansion_on` with `Φ = 0`, the coefficients being matched by `sampCoeff_truncGammaOn`
  (this is the proof of `samples_one_cell_of_inv`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **The forward cell as an instance of the cell expansion.** -/
theorem cell_expansion_on {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} {s : ℝ}
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, (H t).IsHermitian)
    {K : ℕ} (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1))
    (hΦsm : ∀ n ∈ Finset.Icc 1 K, ContDiffOn ℝ ((K - n + 1 : ℕ) : WithTop ℕ∞) (Φ n) (Icc 0 1))
    {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ m, 1 ≤ m → m ≤ K → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖uCoeffOn (Icc 0 1) H Φ m s τ‖ ≤ A)
    {CH : ℝ} {CΦ : ℕ → ℝ}
    (hCH : ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin (K + 1) H (Icc 0 1) y‖ ≤ CH)
    (hCΦ : ∀ n ∈ Finset.Icc 1 K, ∀ y ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (K - n + 1) (Φ n) (Icc 0 1) y‖ ≤ CΦ n)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hs : s ∈ Icc (0 : ℝ) 1)
    (hcell : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), s + ε * τ ∈ Icc (0 : ℝ) 1)
    {P : ℝ → 𝕄} (hPc : ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2))) (hP0 : P (-1 / 2) = 1)
    (hP : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt P (-I • (corrGen H Φ K ε (s + ε * τ) * P τ)) τ) :
    ‖interPict (H s) P (1 / 2) -
        ∑ q ∈ Finset.range (K + 1), (ε ^ q) • cellCoeffOn (Icc 0 1) H Φ q s‖ ≤
      cellHubC K A (CH + ∑ n ∈ Finset.Icc 1 K, CΦ n) * ε ^ (K + 1) := by
  have hCH0 : 0 ≤ CH := (norm_nonneg _).trans (hCH 0 (by norm_num))
  have hC₀0 : 0 ≤ CH + ∑ n ∈ Finset.Icc 1 K, CΦ n := add_nonneg hCH0 (Finset.sum_nonneg fun n hn ↦
    (norm_nonneg _).trans (hCΦ n hn 0 (by norm_num)))
  have hX : ContinuousOn (fun τ ↦ corrGen H Φ K ε (s + ε * τ) - H s)
      (Icc (-1 / 2 : ℝ) (1 / 2)) :=
    ((continuousOn_corrGen_finite hsm.continuousOn K
      (fun n hn ↦ (hΦsm n hn).continuousOn) ε).comp
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      fun τ hτ ↦ hcell τ hτ).sub continuousOn_const
  have hu : ContinuousOn (fun τ ↦ interGen H Φ K ε s τ) (Icc (-1 / 2 : ℝ) (1 / 2)) :=
    ((((continuous_evol' (H s)).comp continuous_neg).continuousOn.mul hX).mul
      (continuous_evol' (H s)).continuousOn)
  exact cell_expansion K (g := fun m τ ↦ uCoeffOn (Icc 0 1) H Φ m s τ)
    (fun m ↦ continuous_uCoeffOn _ H Φ m s) hA0 hC₀0 hA hε0 hε hu
    (fun τ hτ ↦ by
      change ‖interGen H Φ K ε s τ -
        ∑ m ∈ Finset.range K, (ε ^ (m + 1)) • uCoeffOn (Icc 0 1) H Φ (m + 1) s τ‖ ≤ _
      rw [norm_interGen_sub_eq_on (Icc 0 1) H Φ K ε s τ (hH s hs)]
      exact (norm_corrGen_remainder_within_le_finite K hsm hΦsm hCH hCΦ hε0
        (abs_le.mpr ⟨by linarith [hτ.1], hτ.2⟩) hs (hcell τ hτ)))
    (continuousOn_interPict _ hPc) (interPict_start _ hP0)
    (fun τ hτ ↦ hasDerivAt_interPict (G := H s) (K := fun τ ↦ corrGen H Φ K ε (s + ε * τ)) (hP τ hτ))

/-- **Lemma `cell` from the cell expansion.** If the cell coefficients `c_1(s), …, c_K(s)` vanish, the cell
evolution is `e^{-iH(s)}` up to `cellHubC K A (C_H + Σ C_Φ) ε^{K+1}`. -/
theorem one_cell_of_cell_expansion {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} {s : ℝ}
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, (H t).IsHermitian)
    {K : ℕ} (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1))
    (hΦsm : ∀ n ∈ Finset.Icc 1 K, ContDiffOn ℝ ((K - n + 1 : ℕ) : WithTop ℕ∞) (Φ n) (Icc 0 1))
    {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ m, 1 ≤ m → m ≤ K → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖uCoeffOn (Icc 0 1) H Φ m s τ‖ ≤ A)
    {CH : ℝ} {CΦ : ℕ → ℝ}
    (hCH : ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin (K + 1) H (Icc 0 1) y‖ ≤ CH)
    (hCΦ : ∀ n ∈ Finset.Icc 1 K, ∀ y ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (K - n + 1) (Φ n) (Icc 0 1) y‖ ≤ CΦ n)
    (hvan : ∀ q, 1 ≤ q → q ≤ K → cellCoeffOn (Icc 0 1) H Φ q s = 0)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hs : s ∈ Icc (0 : ℝ) 1)
    (hcell : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), s + ε * τ ∈ Icc (0 : ℝ) 1)
    {P : ℝ → 𝕄} (hPc : ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2))) (hP0 : P (-1 / 2) = 1)
    (hP : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt P (-I • (corrGen H Φ K ε (s + ε * τ) * P τ)) τ) :
    ‖P (1 / 2) - evol (H s) 1‖ ≤ cellHubC K A (CH + ∑ n ∈ Finset.Icc 1 K, CΦ n) * ε ^ (K + 1) := by
  have h := cell_expansion_on hH hsm hΦsm hA0 hA hCH hCΦ hε0 hε hs hcell hPc hP0 hP
  have hsum : ∑ q ∈ Finset.range (K + 1), (ε ^ q) • cellCoeffOn (Icc 0 1) H Φ q s = 1 := by
    rw [Finset.sum_range_succ', Finset.sum_eq_zero fun q hq ↦ by
      rw [hvan (q + 1) (by omega) (by have := Finset.mem_range.mp hq; omega), smul_zero]]
    simp [cellCoeffOn, dysonOn_zero]
  rw [hsum] at h
  rw [cellProp_sub_evol, norm_evol_mul_mul_evol (hH s hs) (hH s hs)]
  exact h

/-- **Lemma `cell` for the corrections `Φ_n` from the cell expansion, under invertibility of the cell average
alone** (no width): with `Φ = PhiOn`, the vanishing of the cell coefficients is
`cellCoeffOn_PhiOn_eq_zero_of_isUnit`. -/
theorem one_cell_PhiOn {H : ℝ → 𝕄} {s : ℝ} (hH : ∀ t ∈ Icc (0 : ℝ) 1, (H t).IsHermitian)
    (hunit : ∀ t ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H t)))
    {K : ℕ} (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1))
    (hΦsm : ∀ n ∈ Finset.Icc 1 K,
      ContDiffOn ℝ ((K - n + 1 : ℕ) : WithTop ℕ∞) (PhiOn (Icc 0 1) H n) (Icc 0 1))
    {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ m, 1 ≤ m → m ≤ K → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      ‖uCoeffOn (Icc 0 1) H (PhiOn (Icc 0 1) H) m s τ‖ ≤ A)
    {CH : ℝ} {CΦ : ℕ → ℝ}
    (hCH : ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin (K + 1) H (Icc 0 1) y‖ ≤ CH)
    (hCΦ : ∀ n ∈ Finset.Icc 1 K, ∀ y ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (K - n + 1) (PhiOn (Icc 0 1) H n) (Icc 0 1) y‖ ≤ CΦ n)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hs : s ∈ Icc (0 : ℝ) 1)
    (hcell : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), s + ε * τ ∈ Icc (0 : ℝ) 1)
    {P : ℝ → 𝕄} (hPc : ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2))) (hP0 : P (-1 / 2) = 1)
    (hP : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt P (-I • (corrGen H (PhiOn (Icc 0 1) H) K ε (s + ε * τ) * P τ)) τ) :
    ‖P (1 / 2) - evol (H s) 1‖ ≤ cellHubC K A (CH + ∑ n ∈ Finset.Icc 1 K, CΦ n) * ε ^ (K + 1) :=
  one_cell_of_cell_expansion hH hsm hΦsm hA0 hA hCH hCΦ
    (fun q hq1 _ ↦ cellCoeffOn_PhiOn_eq_zero_of_isUnit H hunit q hq1 s hs) hε0 hε hs hcell hPc hP0 hP

/-- **The sample as an instance of the cell expansion** (remainder `R = 0`). For `G` Hermitian and
`‖γ_m‖ ≤ A` (`1 ≤ m ≤ K`), the interaction-picture evolution of the constant generator
`G + Σ_{n ≤ K} ε^n γ_n` over one unit step is `Σ_{q ≤ K} ε^q sampCoeff G γ q` up to `cellHubC K A 0 · ε^{K+1}`. -/
theorem sample_cell_expansion {G : 𝕄} (hG : G.IsHermitian) {K : ℕ} {γ : ℕ → 𝕄} {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ m, 1 ≤ m → m ≤ K → ‖γ m‖ ≤ A) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) :
    ‖interPict G (fun τ ↦ evol (G + ∑ n ∈ Finset.Icc 1 K, (ε ^ n) • γ n) (τ + 1 / 2)) (1 / 2) -
        ∑ q ∈ Finset.range (K + 1), (ε ^ q) • sampCoeff G γ q‖ ≤ cellHubC K A 0 * ε ^ (K + 1) := by
  set Xs : 𝕄 := ∑ n ∈ Finset.Icc 1 K, (ε ^ n) • γ n with hXs
  set Q : ℝ → 𝕄 := fun τ ↦ evol (G + Xs) (τ + 1 / 2) with hQ
  have hQc : ContinuousOn Q (Icc (-1 / 2 : ℝ) (1 / 2)) :=
    ((continuous_evol' _).comp (continuous_id.add continuous_const)).continuousOn
  have hQ0 : Q (-1 / 2) = 1 := by simp only [hQ]; norm_num [evol_zero]
  have hQ' : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt Q (-I • ((fun _ : ℝ ↦ G + Xs) τ * Q τ)) τ := by
    intro τ _
    have h := HasDerivAt.comp_add_const τ (1 / 2) (hasDerivAt_evol (G + Xs) (τ + 1 / 2))
    convert h using 1
    rw [smul_mul_assoc]
  have hu : ContinuousOn (fun τ ↦ conjH G ((G + Xs) - G) τ) (Icc (-1 / 2 : ℝ) (1 / 2)) :=
    (continuous_conjH _ _).continuousOn
  have hsum : ∀ τ : ℝ, ∑ k ∈ Finset.range K, conjH G (ε ^ (k + 1) • γ (k + 1)) τ =
      ∑ m ∈ Finset.range K, (ε ^ (m + 1)) • sampG G γ (m + 1) τ := fun τ ↦
    Finset.sum_congr rfl fun m _ ↦ by rw [conjH_real_smul, sampG]
  have hrem : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖conjH G ((G + Xs) - G) τ -
      ∑ m ∈ Finset.range K, (ε ^ (m + 1)) • sampG G γ (m + 1) τ‖ ≤ 0 * ε ^ (K + 1) := by
    intro τ _
    rw [add_sub_cancel_left, hXs, conjH_sum, sum_Icc_one, hsum τ, sub_self, norm_zero, zero_mul]
  have hUd : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt (interPict G Q)
      (-I • (conjH G ((G + Xs) - G) τ * interPict G Q τ)) τ :=
    fun τ hτ ↦ hasDerivAt_interPict (G := G) (K := fun _ ↦ G + Xs) (P := Q) (τ := τ) (hQ' τ hτ)
  exact cell_expansion K (continuous_sampG G γ) hA0 le_rfl
    (fun m hm1 hmK τ _ ↦ by rw [sampG, norm_conjH hG]; exact hA m hm1 hmK) hε0 hε hu hrem
    (continuousOn_interPict _ hQc) (interPict_start _ hQ0) hUd

end RoundedClocksExt
