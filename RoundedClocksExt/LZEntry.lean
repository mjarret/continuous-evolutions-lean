/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Instances.Matrix

/-!
# From entrywise bounds to the matrix norm of `J` (Lemma `first` of lz.tex)

Lemma `first` (`RoundedClocksExt.LZFirst`) needs `‖J‖`, `J = ∫₀¹ E Y Z`, where `E(s) = ∫₀ˢ Y`. Lemma `bil` bounds
scalar integrals `∫₀¹ e y m` with `e(s) = ∫₀ˢ y'` a primitive. This file supplies the passage: the entries of an
interval integral of matrices are the interval integrals of the entries (`intervalIntegral_matrix_apply`), so
`E(s)_{ik} = ∫₀ˢ Y_{ik}`, and `J_{ij} = ∑_{k,l} ∫₀¹ E_{ik} Y_{kl} Z_{lj}`. If each of these `n³` scalar integrals
is at most `β`, then `‖J‖ ≤ n³ β` in the `ℓ∞`-operator norm of matrices (max row sum; `Matrix.linftyOpNormedRing`,
the algebra norm used with Lemma `first`). Any other norm on `n × n` matrices differs by a factor depending on `n`.
-/

@[expose] public section

open MeasureTheory intervalIntegral

noncomputable section

namespace RoundedClocksExt.LZ

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace

variable {n : ℕ}

/-- The `(i, j)` entry of an interval integral of continuous matrices is the interval integral of the entry. -/
theorem intervalIntegral_matrix_apply {F : ℝ → Matrix (Fin n) (Fin n) ℂ} (hF : Continuous F) (a b : ℝ)
    (i j : Fin n) : (∫ u in a..b, F u) i j = ∫ u in a..b, F u i j := by
  let L : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
  exact (L.intervalIntegral_comp_comm (hF.intervalIntegrable a b)).symm

/-- **Entrywise passage for Lemma `first` of lz.tex.** Let `E, Y, Z` be continuous `n × n` matrix functions and
suppose each scalar bilinear integral `∫₀¹ E_{ik} Y_{kl} Z_{lj}` has modulus at most `β`. Then
`‖∫₀¹ E Y Z‖ ≤ n³ β` in the `ℓ∞`-operator norm. -/
theorem norm_integral_mul_mul_le {E Y Z : ℝ → Matrix (Fin n) (Fin n) ℂ} (hE : Continuous E)
    (hY : Continuous Y) (hZ : Continuous Z) {β : ℝ}
    (hβ : ∀ i k l j, ‖∫ u in (0 : ℝ)..1, E u i k * (Y u k l * Z u l j)‖ ≤ β) :
    ‖∫ u in (0 : ℝ)..1, E u * (Y u * Z u)‖ ≤ (n : ℝ) ^ 3 * β := by
  have hc : ∀ (M : ℝ → Matrix (Fin n) (Fin n) ℂ), Continuous M → ∀ i j, Continuous fun u => M u i j :=
    fun M hM i j => hM.matrix_elem i j
  have hprod : Continuous fun u => E u * (Y u * Z u) := hE.mul (hY.mul hZ)
  have hentry : ∀ i j, (∫ u in (0 : ℝ)..1, E u * (Y u * Z u)) i j =
      ∑ k, ∑ l, ∫ u in (0 : ℝ)..1, E u i k * (Y u k l * Z u l j) := by
    intro i j
    rw [intervalIntegral_matrix_apply hprod]
    simp only [Matrix.mul_apply, Finset.mul_sum]
    rw [intervalIntegral.integral_finset_sum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_finset_sum]
      intro l _
      exact ((hc E hE i k).mul ((hc Y hY k l).mul (hc Z hZ l j))).intervalIntegrable _ _
    · intro k _
      refine (continuous_finset_sum _ fun l _ => ?_).intervalIntegrable _ _
      exact (hc E hE i k).mul ((hc Y hY k l).mul (hc Z hZ l j))
  have hent : ∀ i j, ‖(∫ u in (0 : ℝ)..1, E u * (Y u * Z u)) i j‖ ≤ (n : ℝ) ^ 2 * β := by
    intro i j
    rw [hentry]
    calc ‖∑ k, ∑ l, ∫ u in (0 : ℝ)..1, E u i k * (Y u k l * Z u l j)‖
        ≤ ∑ k : Fin n, ∑ l : Fin n, β := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => hβ i k l j)
      _ = (n : ℝ) ^ 2 * β := by simp [Finset.sum_const]; ring
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim (∫ u in (0 : ℝ)..1, E u * (Y u * Z u)) 0]
    simp
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans (hβ ⟨0, hn⟩ ⟨0, hn⟩ ⟨0, hn⟩ ⟨0, hn⟩)
  have hpos : 0 ≤ (n : ℝ) ^ 3 * β := by positivity
  rw [Matrix.linfty_opNorm_def]
  have hsup : (Finset.univ.sup fun i : Fin n =>
      ∑ j : Fin n, ‖(∫ u in (0 : ℝ)..1, E u * (Y u * Z u)) i j‖₊) ≤ Real.toNNReal ((n : ℝ) ^ 3 * β) := by
    refine Finset.sup_le fun i _ => ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_sum, Real.coe_toNNReal _ hpos]
    simp only [coe_nnnorm]
    calc ∑ j : Fin n, ‖(∫ u in (0 : ℝ)..1, E u * (Y u * Z u)) i j‖
        ≤ ∑ _j : Fin n, (n : ℝ) ^ 2 * β := Finset.sum_le_sum fun j _ => hent i j
      _ = (n : ℝ) ^ 3 * β := by simp [Finset.sum_const]; ring
  exact (NNReal.coe_le_coe.2 hsup).trans (le_of_eq (Real.coe_toNNReal _ hpos))
