/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDriftUntunedProof

/-!
# The drift theorem in the adjoint representation

Theorem `thm:drift` writes the tuned clock as `V = U(T)(1 − (i/T)Ω) + O(T⁻²)` with the drift `Ω = Σ ω_p P_p(0)`, which
commutes with `H(0)`: the `1/T` error lies in the commutant, where `ad_{H(0)}` vanishes. Acting on states by
conjugation, the error is `ad_Ω/T` (`conj_sub_le`), so

* `‖V ρ V⋆ − U ρ U⋆‖ ≤ ‖[Ω, ρ]‖/T + C‖ρ‖/T²` for every `ρ` (`tunedClock_conj_le`);
* for every `ρ` commuting with the eigenprojections of `H(0)` — eigenstates and their mixtures — the error is
  `O(T⁻²)` with no tuning (`tunedClock_conj_eigen_le`), although `cor:bulk` shows `V` itself is `Θ(1/T)` from every
  `e^{iθ}U(T)` when `χ = 0`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator
open Complex Set Matrix
open UnitaryProducts UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem norm_le_one_of_star_mul_self {U : 𝕄} (hU : star U * U = 1) : ‖U‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := U)
  rw [hU] at h
  nlinarith [norm_nonneg U, norm_one_le' (d := d)]

/-- **Conjugation by a near-identity commutant correction.** If `‖U‖ ≤ 1`, `Ω` is Hermitian and
`‖V − U(1 − t·iΩ)‖ ≤ ε`, then `‖VρV⋆ − UρU⋆‖ ≤ |t| ‖Ωρ − ρΩ‖ + (t²‖Ω‖² + 2ε(1 + |t|‖Ω‖) + ε²)‖ρ‖`. -/
theorem conj_sub_le {U V Ω ρ : 𝕄} {t ε : ℝ} (hU : ‖U‖ ≤ 1) (hΩ : star Ω = Ω)
    (hV : ‖V - U * (1 - (t : ℂ) • (I • Ω))‖ ≤ ε) :
    ‖V * ρ * star V - U * ρ * star U‖ ≤
      |t| * ‖Ω * ρ - ρ * Ω‖ + (t ^ 2 * ‖Ω‖ ^ 2 + 2 * ε * (1 + |t| * ‖Ω‖) + ε ^ 2) * ‖ρ‖ := by
  set D : 𝕄 := 1 - (t : ℂ) • (I • Ω) with hD
  set E : 𝕄 := V - U * D with hE
  have hVE : V = U * D + E := by rw [hE]; abel
  have hsD : star D = 1 + (t : ℂ) • (I • Ω) := by
    rw [hD, star_sub, star_one, star_smul, star_smul, hΩ]
    simp only [Complex.star_def, Complex.conj_ofReal, Complex.conj_I, neg_smul, smul_neg, sub_neg_eq_add]
  have hDρ : D * ρ * star D - ρ = (t : ℂ) • (I • (ρ * Ω - Ω * ρ)) + ((t : ℂ) ^ 2) • (Ω * ρ * Ω) := by
    rw [hsD, hD]
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_sub, smul_smul, Matrix.mul_assoc]
    rw [show (t : ℂ) * I * ((t : ℂ) * I) = -((t : ℂ) ^ 2) by ring_nf; rw [I_sq]; ring]
    module
  have key : V * ρ * star V - U * ρ * star U =
      U * (D * ρ * star D - ρ) * star U + E * ρ * star (U * D) + U * D * ρ * star E + E * ρ * star E := by
    rw [hVE, star_add]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.star_mul, Matrix.mul_assoc]
    abel
  have hDn : ‖D‖ ≤ 1 + |t| * ‖Ω‖ := by
    rw [hD]
    refine (norm_sub_le _ _).trans (add_le_add norm_one_le' ?_)
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_I, one_mul, Real.norm_eq_abs]
  have hEn : ‖E‖ ≤ ε := hV
  have hε : 0 ≤ ε := (norm_nonneg _).trans hV
  have hsU : ‖star U‖ ≤ 1 := by rw [norm_star]; exact hU
  have h1 : ‖U * (D * ρ * star D - ρ) * star U‖ ≤ |t| * ‖Ω * ρ - ρ * Ω‖ + t ^ 2 * ‖Ω‖ ^ 2 * ‖ρ‖ := by
    refine (norm_mul_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_
    have hin : ‖D * ρ * star D - ρ‖ ≤ |t| * ‖Ω * ρ - ρ * Ω‖ + t ^ 2 * ‖Ω‖ ^ 2 * ‖ρ‖ := by
      rw [hDρ]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_I, one_mul, Real.norm_eq_abs, ← norm_neg,
          neg_sub]
      · rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        rw [show t ^ 2 * ‖Ω‖ ^ 2 * ‖ρ‖ = t ^ 2 * (‖Ω‖ ^ 2 * ‖ρ‖) by ring]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
        calc ‖Ω * ρ * Ω‖ ≤ ‖Ω‖ * ‖ρ‖ * ‖Ω‖ := (norm_mul_le _ _).trans
              (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ = ‖Ω‖ ^ 2 * ‖ρ‖ := by ring
    calc ‖U‖ * ‖D * ρ * star D - ρ‖ * ‖star U‖ ≤ 1 * ‖D * ρ * star D - ρ‖ * 1 := by gcongr
      _ ≤ _ := by rw [one_mul, mul_one]; exact hin
  have h2 : ‖E * ρ * star (U * D)‖ ≤ ε * (1 + |t| * ‖Ω‖) * ‖ρ‖ := by
    rw [Matrix.star_mul]
    calc ‖E * ρ * (star D * star U)‖ ≤ ‖E‖ * ‖ρ‖ * (‖star D‖ * ‖star U‖) :=
          (norm_mul_le _ _).trans (mul_le_mul (norm_mul_le _ _) (norm_mul_le _ _) (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      _ ≤ ε * ‖ρ‖ * ((1 + |t| * ‖Ω‖) * 1) := by
          rw [norm_star]; gcongr
      _ = _ := by ring
  have h3 : ‖U * D * ρ * star E‖ ≤ ε * (1 + |t| * ‖Ω‖) * ‖ρ‖ := by
    calc ‖U * D * ρ * star E‖ ≤ ‖U‖ * ‖D‖ * ‖ρ‖ * ‖star E‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) (norm_nonneg _))
      _ ≤ 1 * (1 + |t| * ‖Ω‖) * ‖ρ‖ * ε := by rw [norm_star]; gcongr
      _ = _ := by ring
  have h4 : ‖E * ρ * star E‖ ≤ ε ^ 2 * ‖ρ‖ := by
    calc ‖E * ρ * star E‖ ≤ ‖E‖ * ‖ρ‖ * ‖star E‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ ε * ‖ρ‖ * ε := by rw [norm_star]; gcongr
      _ = _ := by ring
  rw [key]
  calc _ ≤ ‖U * (D * ρ * star D - ρ) * star U‖ + ‖E * ρ * star (U * D)‖ + ‖U * D * ρ * star E‖ +
        ‖E * ρ * star E‖ := norm_add₄_le
    _ ≤ _ := by nlinarith [h1, h2, h3, h4]

variable {H : ℝ → Matrix (Fin d) (Fin d) ℂ} {S : SimpleSpectrum H} {φ χ : ℝ → ℝ} {w : ℝ}

/-- The drift operator `Ω = Σ_p ω_p P_p(0)`. -/
def driftOp (H : ℝ → Matrix (Fin d) (Fin d) ℂ) (S : SimpleSpectrum H) (φ χ : ℝ → ℝ) : 𝕄 :=
  ∑ p, ((drift H S φ χ p : ℝ) : ℂ) • S.P p 0

theorem star_driftOp : star (driftOp H S φ χ) = driftOp H S φ χ := by
  simp only [driftOp, star_sum, star_smul, Complex.star_def, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [show star (S.P p 0) = S.P p 0 from S.proj_herm 0 (left_mem_Icc.mpr zero_le_one) p]

/-- **Theorem `thm:drift` acting on states.** The tuned clock moves every state as the evolution does, up to the
drift commutator `[Ω, ρ]/T` and `O(T⁻²)`. -/
theorem tunedClock_conj_le (h : DriftHyp H S φ χ w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ H (t / T)) U 0 T → ∀ ρ : 𝕄,
      ‖tunedClock H φ χ T * ρ * star (tunedClock H φ χ T) - U T * ρ * star (U T)‖ ≤
        ‖driftOp H S φ χ * ρ - ρ * driftOp H S φ χ‖ / T + C * ‖ρ‖ / (T : ℝ) ^ 2 := by
  obtain ⟨C₀, hC₀, hdr⟩ := tunedClock_drift h
  set Ω := driftOp H S φ χ
  refine ⟨‖Ω‖ ^ 2 + 2 * C₀ * (1 + ‖Ω‖) + C₀ ^ 2, by positivity, fun T hT U hU ρ ↦ ?_⟩
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  have hUu : star (U T) * U T = 1 := hU.2.2.1 T ⟨hT0.le, le_rfl⟩
  have hV : ‖tunedClock H φ χ T - U T * (1 - (((1 / (T : ℝ)) : ℝ) : ℂ) • (I • Ω))‖ ≤ C₀ / (T : ℝ) ^ 2 := by
    have := hdr T hT U hU
    simpa [Ω, driftOp, Finset.smul_sum] using this
  have hc := conj_sub_le (ρ := ρ) (norm_le_one_of_star_mul_self hUu) star_driftOp hV
  refine hc.trans ?_
  have habs : |1 / (T : ℝ)| = 1 / T := abs_of_pos (by positivity)
  rw [habs]
  have hinv : 1 / (T : ℝ) ≤ 1 := by rw [div_le_one hT0]; exact hT1
  have hT2 : (T : ℝ) ^ 2 ≤ (T : ℝ) ^ 4 := pow_le_pow_right₀ hT1 (by norm_num)
  have hρ := norm_nonneg ρ
  have hΩ := norm_nonneg Ω
  have e1 : 1 / (T : ℝ) * ‖Ω * ρ - ρ * Ω‖ = ‖Ω * ρ - ρ * Ω‖ / T := by ring
  rw [e1, add_le_add_iff_left]
  have hcoef : (1 / (T : ℝ)) ^ 2 * ‖Ω‖ ^ 2 + 2 * (C₀ / (T : ℝ) ^ 2) * (1 + 1 / T * ‖Ω‖) +
      (C₀ / (T : ℝ) ^ 2) ^ 2 ≤ (‖Ω‖ ^ 2 + 2 * C₀ * (1 + ‖Ω‖) + C₀ ^ 2) / (T : ℝ) ^ 2 := by
    have hT2' : (0 : ℝ) < (T : ℝ) ^ 2 := by positivity
    rw [div_pow, one_pow, div_pow]
    have a1 : 1 / (T : ℝ) * ‖Ω‖ ≤ ‖Ω‖ := by nlinarith
    have a2 : C₀ ^ 2 / ((T : ℝ) ^ 2) ^ 2 ≤ C₀ ^ 2 / (T : ℝ) ^ 2 := by
      apply div_le_div_of_nonneg_left (sq_nonneg _) hT2'; nlinarith
    have a3 : 2 * (C₀ / (T : ℝ) ^ 2) * (1 + 1 / T * ‖Ω‖) ≤ 2 * (C₀ / (T : ℝ) ^ 2) * (1 + ‖Ω‖) := by
      gcongr
    calc _ ≤ 1 / (T : ℝ) ^ 2 * ‖Ω‖ ^ 2 + 2 * (C₀ / (T : ℝ) ^ 2) * (1 + ‖Ω‖) + C₀ ^ 2 / (T : ℝ) ^ 2 := by
            gcongr
      _ = _ := by ring
  calc _ ≤ (‖Ω‖ ^ 2 + 2 * C₀ * (1 + ‖Ω‖) + C₀ ^ 2) / (T : ℝ) ^ 2 * ‖ρ‖ := by gcongr
    _ = _ := by ring

/-- **No tuning is needed for eigenstates.** For every `ρ` commuting with the eigenprojections of `H(0)`
(eigenstates and their mixtures), `‖V ρ V⋆ − U ρ U⋆‖ = O(T⁻²)` — for the plain endpoint-flat clock too (`χ = 0`). -/
theorem tunedClock_conj_eigen_le (h : DriftHyp H S φ χ w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ H (t / T)) U 0 T → ∀ ρ : 𝕄,
      (∀ p, S.P p 0 * ρ = ρ * S.P p 0) →
      ‖tunedClock H φ χ T * ρ * star (tunedClock H φ χ T) - U T * ρ * star (U T)‖ ≤ C * ‖ρ‖ / (T : ℝ) ^ 2 := by
  obtain ⟨C, hC, hb⟩ := tunedClock_conj_le h
  refine ⟨C, hC, fun T hT U hU ρ hρ ↦ ?_⟩
  have hcomm : driftOp H S φ χ * ρ - ρ * driftOp H S φ χ = 0 := by
    simp only [driftOp, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, hρ, sub_self]
  simpa [hcomm] using hb T hT U hU ρ

end RoundedClocksExt
