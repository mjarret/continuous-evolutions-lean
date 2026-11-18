/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersTunedExact
public import RoundedClocksExt.AllOrdersEndFactors

/-!
# Item (15b): the expansion of `thm:drift` fails at `φ = id`

normalform.tex §15b identified `ω^{(2)}` with the drift numbers of Theorem `thm:drift` by applying that theorem
to the clock at `φ = id`, `χ = 0`. That clock is outside the theorem's hypotheses (`φ = id` is not endpoint-flat),
and its conclusion (`DriftExpansion`) is false there: for the constant `1 × 1` Hamiltonian `H = 1`, which has
simple spectrum, is non-aliased and flat, the tuned clock with unit durations at the ticks `j/T`, `1 ≤ j ≤ T − 1`,
is `e^{-i(T−1)}` while `U(T) = e^{-iT}`, and the drift numbers vanish; the two differ by `|1 − e^{-i}|` for every
`T` (`not_driftExpansion_id`). So `drift_eq_of_expansions` at `φ = id` has an unsatisfiable hypothesis: the
missing end half-steps (the rounded clock's `e^{∓iH/2}`) are an `O(1)` phase, not an `O(1/T)` drift.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

local notation "𝕄₁" => Matrix (Fin 1) (Fin 1) ℂ

/-- The (trivially simple) spectrum of the constant `1 × 1` Hamiltonian `H = 1`. -/
def oneSpec : SimpleSpectrum (fun _ : ℝ ↦ (1 : 𝕄₁)) where
  lam := fun _ _ ↦ 1
  P := fun _ _ ↦ 1
  lam_strictMono := fun _ _ a b hab ↦ absurd hab (by rw [Subsingleton.elim a b]; exact lt_irrefl b)
  decomp := fun _ _ ↦ by simp
  mul_proj := fun _ _ p q ↦ by simp [Subsingleton.elim p q]
  proj_herm := fun _ _ _ ↦ isHermitian_one
  trace_proj := fun _ _ _ ↦ by simp
  sum_proj := fun _ _ ↦ by simp
  lam_contDiff := fun _ ↦ contDiffOn_const
  P_contDiff := fun _ ↦ contDiffOn_const

theorem drift_oneSpec (p : Fin 1) : drift (fun _ : ℝ ↦ (1 : 𝕄₁)) oneSpec id (fun _ ↦ 0) p = 0 := by
  have he : Finset.univ.erase p = ∅ := by
    ext q
    simp [Subsingleton.elim q p]
  simp [drift, driftIntegrand, he]

theorem orderedProd_const {R : Type*} [NormedRing R] (c : R) (n : ℕ) : orderedProd n (fun _ ↦ c) = c ^ n := by
  induction n with
  | zero => simp [orderedProd]
  | succ n ih => rw [orderedProd, ih, pow_succ']

theorem evol_pow (G : 𝕄₁) (n : ℕ) : evol G 1 ^ n = evol G n := by
  induction n with
  | zero => simp [evol_zero]
  | succ n ih => rw [pow_succ, ih, ← evol_add]; push_cast; ring_nf

theorem tunedClock_one (T : ℕ) :
    tunedClock (fun _ : ℝ ↦ (1 : 𝕄₁)) id (fun _ ↦ 0) T = evol (1 : 𝕄₁) ((T - 1 : ℕ) : ℝ) := by
  have h : ∀ s : ℝ, (((1 + (0 : ℝ) / (T : ℝ) ^ 2 : ℝ) : ℂ)) • Hphi (fun _ : ℝ ↦ (1 : 𝕄₁)) id s = 1 := by
    intro s
    simp [Hphi]
  simp only [tunedClock, h, orderedProd_const, evol_pow]

theorem evol_one_ne_one : evol (1 : 𝕄₁) 1 ≠ 1 := by
  intro h
  have hd : ((1 : ℝ) • (-I • (1 : 𝕄₁))) = diagonal (fun _ ↦ -I) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Matrix.one_apply_ne hij]
  have h00 := congrFun (congrFun h 0) 0
  rw [evol, hd, Matrix.exp_diagonal, Pi.exp_def, diagonal_apply_eq, Matrix.one_apply_eq,
    ← Complex.exp_eq_exp_ℂ, Complex.exp_eq_one_iff] at h00
  obtain ⟨n, hn⟩ := h00
  have him := congrArg Complex.im hn
  simp at him
  rcases lt_trichotomy n 0 with hn0 | hn0 | hn0
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn0
    nlinarith [pi_gt_three]
  · subst hn0; simp at him
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    nlinarith [pi_gt_three]

/-- **The expansion of `thm:drift` is false at `φ = id`.** -/
theorem not_driftExpansion_id : ¬ DriftExpansion (fun _ : ℝ ↦ (1 : 𝕄₁)) oneSpec id (fun _ ↦ 0) := by
  rintro ⟨C, hC0, hC⟩
  set e := evol (1 : 𝕄₁) 1 with he
  have hc : 0 < ‖1 - e‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm evol_one_ne_one))
  obtain ⟨T, hT⟩ : ∃ T : ℕ, C / ‖1 - e‖ + 2 ≤ T := exists_nat_ge _
  have hCc : 0 ≤ C / ‖1 - e‖ := div_nonneg hC0 hc.le
  have hT2 : 2 ≤ T := by exact_mod_cast (show (2 : ℝ) ≤ T by linarith)
  have h := hC T hT2 (fun t ↦ evol 1 (t - 0)) (isEvolution_evol_sub isHermitian_one 0 T)
  simp only [tunedClock_one, drift_oneSpec, ofReal_zero, zero_smul, Finset.sum_const_zero, smul_zero,
    sub_zero, mul_one] at h
  set u := evol (1 : 𝕄₁) ((T - 1 : ℕ) : ℝ) with hu
  have hsplit : evol (1 : 𝕄₁) (T : ℝ) = u * e := by
    rw [hu, he, ← evol_add]
    congr 1
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hsplit, ← mul_one u, mul_assoc, one_mul, ← mul_sub] at h
  have hstar : star u * u = 1 := star_evol_mul_self isHermitian_one _
  have hsu : ‖star u‖ ≤ 1 := by
    rw [star_eq_conjTranspose, Matrix.l2_opNorm_conjTranspose]
    exact norm_evol_le isHermitian_one _
  have hlow : ‖1 - e‖ ≤ ‖u * (1 - e)‖ := by
    calc ‖1 - e‖ = ‖star u * (u * (1 - e))‖ := by rw [← mul_assoc, hstar, one_mul]
      _ ≤ ‖star u‖ * ‖u * (1 - e)‖ := norm_mul_le _ _
      _ ≤ 1 * ‖u * (1 - e)‖ := mul_le_mul_of_nonneg_right hsu (norm_nonneg _)
      _ = ‖u * (1 - e)‖ := one_mul _
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hCT : C < ‖1 - e‖ * (T : ℝ) ^ 2 := by
    have h1 : C / ‖1 - e‖ < T := by linarith
    rw [div_lt_iff₀ hc] at h1
    have hT1 : (1 : ℝ) ≤ T := by linarith
    nlinarith
  have h2 : C / (T : ℝ) ^ 2 < ‖1 - e‖ := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  linarith

end RoundedClocksExt
