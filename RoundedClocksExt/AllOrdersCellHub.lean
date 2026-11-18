/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersUniquenessGeneral
public import RoundedClocksExt.AllOrdersUniquenessBridgeNat

/-!
# The cell expansion (driver 12, target S2)

One cell, in the interaction picture, with cell variable `τ ∈ [-1/2, 1/2]` and small parameter `z = 1/T`.
The generator is a polynomial in `z` with coefficients `g_1, …, g_K` plus a remainder:
`u(τ) = Σ_{m=1}^{K} z^m g_m(τ) + O(z^{K+1})`. The Dyson coefficients `D_q = dysonG g q (1/2)` depend only on the
`g_m`, not on `z`.

* `cell_expansion` (the hub): the cell evolution `U(1/2)` equals the Dyson polynomial `Σ_{q ≤ K} z^q D_q` up to
  `C z^{K+1}`, with `C = cellHubC K A R` depending only on `K`, a sup bound `A` on the `g_m` and the remainder
  constant `R` (no dimension, no Hermiticity, no width).
* `dysonG_eq_of_cells_close` (the converse): two such cells whose evolutions agree to `O(z^{n+1})` along
  `z = 1/T`, `T → ∞`, have the same Dyson coefficients through order `n`.

The forward cell lemma, the samples' one-cell estimate and the local cell lemma are instances: each specifies
`g_m` (the Taylor coefficients in `z` of the interaction-picture generator) and `R` (its Taylor remainder).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The constant of the cell expansion: `e^{2(KA + R)} R + 2(e^{KA} - 1)`. -/
def cellHubC (K : ℕ) (A R : ℝ) : ℝ := Real.exp (2 * (K * A + R)) * R + 2 * (Real.exp (K * A) - 1)

theorem cellHubC_nonneg (K : ℕ) {A R : ℝ} (hA0 : 0 ≤ A) (hR0 : 0 ≤ R) : 0 ≤ cellHubC K A R := by
  have : 0 ≤ Real.exp (K * A) - 1 := by
    linarith [Real.one_le_exp (mul_nonneg (Nat.cast_nonneg K) hA0)]
  unfold cellHubC
  positivity

/-- **The cell expansion.** Let `g_1, …, g_K` be continuous with `‖g_m(τ)‖ ≤ A` on the cell, `0 ≤ z ≤ 1/2`, and let
`U` solve `U' = -i u U`, `U(-1/2) = 1` on the cell, with `‖u(τ) - Σ_{m=1}^{K} z^m g_m(τ)‖ ≤ R z^{K+1}`. Then
`‖U(1/2) - Σ_{q=0}^{K} z^q D_q‖ ≤ cellHubC K A R · z^{K+1}`, `D_q = dysonG g q (1/2)`. -/
theorem cell_expansion (K : ℕ) {g : ℕ → ℝ → 𝕄} (hg : ∀ m, Continuous (g m)) {A R : ℝ} (hA0 : 0 ≤ A)
    (hR0 : 0 ≤ R) (hgA : ∀ m, 1 ≤ m → m ≤ K → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖g m τ‖ ≤ A)
    {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 1 / 2) {u : ℝ → 𝕄} (hu : ContinuousOn u (Icc (-1 / 2 : ℝ) (1 / 2)))
    (hrem : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      ‖u τ - ∑ m ∈ Finset.range K, (z ^ (m + 1)) • g (m + 1) τ‖ ≤ R * z ^ (K + 1))
    {U : ℝ → 𝕄} (hUc : ContinuousOn U (Icc (-1 / 2 : ℝ) (1 / 2))) (hU0 : U (-1 / 2) = 1)
    (hU : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt U (-I • (u τ * U τ)) τ) :
    ‖U (1 / 2) - ∑ q ∈ Finset.range (K + 1), (z ^ q) • dysonG g q (1 / 2)‖ ≤
      cellHubC K A R * z ^ (K + 1) := by
  have hKA : 0 ≤ (K : ℝ) * A := mul_nonneg (Nat.cast_nonneg K) hA0
  have hMB : ∑ m ∈ Finset.range K, (fun _ : ℕ ↦ A) (m + 1) ≤ K * A := by simp
  have h := one_cell_interaction_gen_expansion_general hg (M := fun _ ↦ A) hKA hgA hMB hz0
    (by linarith) hu hrem hUc hU0 hU
  have hzK0 : 0 ≤ z ^ (K + 1) := pow_nonneg hz0 _
  have hzK : z ^ (K + 1) ≤ 1 := pow_le_one₀ hz0 (by linarith)
  have he0 : 0 ≤ Real.exp (K * A) - 1 := by linarith [Real.one_le_exp hKA]
  have e1 : Real.exp (2 * (K * A + R * z ^ (K + 1))) ≤ Real.exp (2 * (K * A + R)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have e2 : (Real.exp (K * A) - 1) * z ^ (K + 1) / (1 - z) ≤ 2 * (Real.exp (K * A) - 1) * z ^ (K + 1) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg he0 hzK0]
  calc _ ≤ _ := h
    _ ≤ Real.exp (2 * (K * A + R)) * (R * z ^ (K + 1)) + 2 * (Real.exp (K * A) - 1) * z ^ (K + 1) :=
        add_le_add (mul_le_mul_of_nonneg_right e1 (mul_nonneg hR0 hzK0)) e2
    _ = cellHubC K A R * z ^ (K + 1) := by unfold cellHubC; ring

/-- **The converse of the cell expansion.** Two families of cells, indexed by integers `T ≥ T₀`, with
`z = 1/T`, generators `u_T = Σ_{m ≤ n} z^m g_m + O(z^{n+1})` and `u'_T = Σ_{m ≤ n} z^m g'_m + O(z^{n+1})` (sup
bounds `A` on the coefficients, remainder constant `R`), whose evolutions satisfy
`‖U_T(1/2) - U'_T(1/2)‖ ≤ A' z^{n+1}`, have equal Dyson coefficients `D_q = D'_q` for `q ≤ n`. -/
theorem dysonG_eq_of_cells_close (n : ℕ) {g g' : ℕ → ℝ → 𝕄} (hg : ∀ m, Continuous (g m))
    (hg' : ∀ m, Continuous (g' m)) {A R A' : ℝ} (hA0 : 0 ≤ A) (hR0 : 0 ≤ R)
    (hgA : ∀ m, 1 ≤ m → m ≤ n → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖g m τ‖ ≤ A)
    (hgA' : ∀ m, 1 ≤ m → m ≤ n → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖g' m τ‖ ≤ A) (T₀ : ℕ)
    (u U u' U' : ℕ → ℝ → 𝕄)
    (hu : ∀ T, T₀ ≤ T → ContinuousOn (u T) (Icc (-1 / 2 : ℝ) (1 / 2)))
    (hrem : ∀ T, T₀ ≤ T → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      ‖u T τ - ∑ m ∈ Finset.range n, ((1 / (T : ℝ)) ^ (m + 1)) • g (m + 1) τ‖ ≤ R * (1 / (T : ℝ)) ^ (n + 1))
    (hUc : ∀ T, T₀ ≤ T → ContinuousOn (U T) (Icc (-1 / 2 : ℝ) (1 / 2)))
    (hU0 : ∀ T, T₀ ≤ T → U T (-1 / 2) = 1)
    (hU : ∀ T, T₀ ≤ T → ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt (U T) (-I • (u T τ * U T τ)) τ)
    (hu' : ∀ T, T₀ ≤ T → ContinuousOn (u' T) (Icc (-1 / 2 : ℝ) (1 / 2)))
    (hrem' : ∀ T, T₀ ≤ T → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      ‖u' T τ - ∑ m ∈ Finset.range n, ((1 / (T : ℝ)) ^ (m + 1)) • g' (m + 1) τ‖ ≤
        R * (1 / (T : ℝ)) ^ (n + 1))
    (hUc' : ∀ T, T₀ ≤ T → ContinuousOn (U' T) (Icc (-1 / 2 : ℝ) (1 / 2)))
    (hU0' : ∀ T, T₀ ≤ T → U' T (-1 / 2) = 1)
    (hU' : ∀ T, T₀ ≤ T → ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt (U' T) (-I • (u' T τ * U' T τ)) τ)
    (hclose : ∀ T, T₀ ≤ T → ‖U T (1 / 2) - U' T (1 / 2)‖ ≤ A' * (1 / (T : ℝ)) ^ (n + 1)) :
    ∀ q, q ≤ n → dysonG g q (1 / 2) = dysonG g' q (1 / 2) := by
  intro q hq
  rcases Nat.eq_zero_or_pos q with rfl | hq0
  · rw [dysonG_zero, dysonG_zero]
  set c : ℕ → 𝕄 := fun q ↦ dysonG g q (1 / 2) - dysonG g' q (1 / 2) with hc
  suffices h : c q = 0 from sub_eq_zero.mp h
  refine coeff_eq_zero_of_norm_sum_le_nat c n (A := 2 * cellHubC n A R + A') (max T₀ 2) ?_ q hq0 hq
  intro T hT
  have hT0 : T₀ ≤ T := (le_max_left _ _).trans hT
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast (le_max_right _ _).trans hT
  have hTpos : (0 : ℝ) < T := by linarith
  set z : ℝ := 1 / (T : ℝ) with hz
  have hz0 : 0 ≤ z := by positivity
  have hzh : z ≤ 1 / 2 := by rw [hz, div_le_div_iff₀ hTpos (by norm_num)]; linarith
  have h1 := cell_expansion n hg hA0 hR0 hgA hz0 hzh (hu T hT0) (hrem T hT0) (hUc T hT0) (hU0 T hT0)
    (hU T hT0)
  have h2 := cell_expansion n hg' hA0 hR0 hgA' hz0 hzh (hu' T hT0) (hrem' T hT0) (hUc' T hT0)
    (hU0' T hT0) (hU' T hT0)
  set P := ∑ q ∈ Finset.range (n + 1), (z ^ q) • dysonG g q (1 / 2)
  set P' := ∑ q ∈ Finset.range (n + 1), (z ^ q) • dysonG g' q (1 / 2)
  have hsum : ∑ q ∈ Finset.Icc 1 n, (z ^ q) • c q = P - P' := by
    have e : P - P' = ∑ q ∈ Finset.range (n + 1), (z ^ q) • c q := by
      simp only [P, P', hc, smul_sub, Finset.sum_sub_distrib]
    rw [e, sum_Icc_one, Finset.sum_range_succ']
    simp [hc, dysonG_zero]
  rw [hsum]
  calc ‖P - P'‖ = ‖(U' T (1 / 2) - P') - (U T (1 / 2) - P) + (U T (1 / 2) - U' T (1 / 2))‖ := by
        congr 1; abel
    _ ≤ ‖U' T (1 / 2) - P'‖ + ‖U T (1 / 2) - P‖ + ‖U T (1 / 2) - U' T (1 / 2)‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ cellHubC n A R * z ^ (n + 1) + cellHubC n A R * z ^ (n + 1) + A' * z ^ (n + 1) :=
        add_le_add (add_le_add h2 h1) (hclose T hT0)
    _ = (2 * cellHubC n A R + A') * z ^ (n + 1) := by ring

end RoundedClocksExt
