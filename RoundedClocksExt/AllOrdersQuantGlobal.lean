/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersQuantCell

/-!
# Theorem `all`, first inequality, with dimension-free constants

Thirteenth brick of the dimension-free constants (FORKS F17). The telescoping of Lemma `cell` into the
global bound (`global_of_cells_on`, `all_orders_global_on` of `AllOrdersIntervalAnalytic`) uses the
dimension only through the one-cell constant; with `one_cell_uniform_dimfree` the constant `C_K` of
`‖∏_{j=1}^{T-1} e^{-iH(j/T)} - Ũ_K(T - 1/2) Ũ_K(1/2)⁻¹‖ ≤ C_K / T^K` depends only on `K`, `w` and the
bound `b` on `‖H^{(m)}‖`, `1 ≤ m ≤ K+1`: it is quantified before the dimension and the Hamiltonian
(`global_of_cells_dimfree`, `all_orders_global_dimfree`). The proofs are those of the two theorems cited,
with the constant abstracted.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

/-- **Theorem `all`, global bound given the cell propagators, dimension-free constant.** -/
theorem global_of_cells_dimfree (K : ℕ) {w : ℝ} (hw : w < 2 * π) (hw0 : 0 ≤ w) {b : ℝ}
    (hb0 : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero d] (H : ℝ → Matrix (Fin d) (Fin d) ℂ)
      (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian),
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w) →
      ContDiffOn ℝ ∞ H (Icc 0 1) →
      (∀ j, 1 ≤ j → j ≤ K + 1 → ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin j H (Icc 0 1) y‖ ≤ b) →
      ∀ T : ℕ, 2 ≤ T → ∀ P : Fin (T - 1) → ℝ → Matrix (Fin d) (Fin d) ℂ,
      (∀ j, ContinuousOn (P j) (Icc (-1 / 2 : ℝ) (1 / 2))) → (∀ j, P j (-1 / 2) = 1) →
      (∀ j, ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt (P j)
        (-I • (corrGen H (PhiOn (Icc 0 1) H) K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T + (1 / T) * τ) *
          P j τ)) τ) →
      ‖orderedProd (T - 1) (fun j ↦ P j (1 / 2)) -
        orderedProd (T - 1) (fun j ↦ evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1)‖ ≤ C / T ^ K := by
  obtain ⟨C, hC⟩ := one_cell_uniform_dimfree K hw hw0 hb0
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro d _ H hH hwidth hsm hb T hT P hPc hP0 hP
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by linarith
  have hε0 : (0 : ℝ) ≤ 1 / T := by positivity
  have hε1 : (1 : ℝ) / T ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hTpos (by norm_num)]; linarith
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hcellin : ∀ j : Fin (T - 1), ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      (((j : ℕ) + 1 : ℕ) : ℝ) / T + (1 / T) * τ ∈ Icc (0 : ℝ) 1 := by
    intro j τ hτ
    have hj : ((j : ℕ) : ℝ) + 1 ≤ (T : ℝ) - 1 := by
      have h2 : ((j : ℕ) : ℝ) + 1 ≤ ((T - 1 : ℕ) : ℝ) := by exact_mod_cast j.isLt
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at h2
    push_cast
    have e : (((j : ℕ) : ℝ) + 1) / T + 1 / T * τ = (((j : ℕ) : ℝ) + 1 + τ) / T := by
      field_simp
    rw [e]
    constructor
    · apply div_nonneg _ hTpos.le; linarith [hτ.1]
    · rw [div_le_one hTpos]; linarith [hτ.2]
  -- each cell
  have hcell : ∀ j : Fin (T - 1), ‖P j (1 / 2) - evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1‖ ≤
      max C 0 * (1 / T) ^ (K + 1) := by
    intro j
    have hs : ((((j : ℕ) + 1 : ℕ) : ℝ) / T) ∈ Icc (0 : ℝ) 1 := by
      have := hcellin j 0 (by norm_num)
      simpa using this
    have := hC d H hH hwidth hsm hb _ hs (1 / T) hε0 hε1 (hcellin j) (P j) (hPc j) (hP0 j) (hP j)
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hε0 _))
  have hΦ : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, (PhiOn (Icc 0 1) H l t).IsHermitian :=
    PhiOn_isHermitian H hH hw hwidth
  have hA : ∀ j : Fin (T - 1), ‖P j (1 / 2)‖ ≤ 1 := fun j ↦
    norm_cellProp_le_one'
      (fun τ hτ ↦ corrGen_isHermitian_on hH hΦ K _ (hcellin j τ hτ)) (hPc j) (hP0 j) (hP j)
  have hB : ∀ j : Fin (T - 1), ‖evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1‖ ≤ 1 := fun j ↦
    norm_evol_le (hH _ (by simpa using hcellin j 0 (by norm_num))) 1
  have h := norm_orderedProd_sub_le_mul norm_one_le' (T - 1) _ _ hA hB hcell
  refine h.trans ?_
  rw [Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one]
  have hfac : ((T : ℝ) - 1) * (1 / T) ≤ 1 := by
    rw [← div_eq_mul_one_div, div_le_one hTpos]; linarith
  calc ((T : ℝ) - 1) * (max C 0 * (1 / T) ^ (K + 1))
      = max C 0 * (1 / T) ^ K * (((T : ℝ) - 1) * (1 / T)) := by ring
    _ ≤ max C 0 * (1 / T) ^ K * 1 :=
        mul_le_mul_of_nonneg_left hfac (mul_nonneg hC0 (pow_nonneg hε0 _))
    _ = max C 0 / T ^ K := by rw [mul_one, _root_.one_div_pow, ← div_eq_mul_one_div]

/-- **Theorem `all`, first inequality, with a dimension-free constant:** for every `K`, every width
`0 ≤ w < 2π` and every `b ≥ 0` there is `C_K` such that for EVERY dimension `d`, every
`H ∈ C^∞([0, 1])` Hermitian of width `≤ w` with `‖H^{(m)}‖ ≤ b` on `[0, 1]` for `1 ≤ m ≤ K+1`, every
`T ≥ 2` and every evolution `Ũ_K` of `t ↦ K̃_K(t/T)` on `[0, T]`:
`‖∏_{j=1}^{T-1} e^{-iH(j/T)} - Ũ_K(T - 1/2) Ũ_K(1/2)⁻¹‖ ≤ C_K / T^K`. -/
theorem all_orders_global_dimfree (K : ℕ) {w : ℝ} (hw : w < 2 * π) (hw0 : 0 ≤ w) {b : ℝ}
    (hb0 : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero d] (H : ℝ → Matrix (Fin d) (Fin d) ℂ)
      (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian),
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w) →
      ContDiffOn ℝ ∞ H (Icc 0 1) →
      (∀ j, 1 ≤ j → j ≤ K + 1 → ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin j H (Icc 0 1) y‖ ≤ b) →
      ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → Matrix (Fin d) (Fin d) ℂ,
      IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T →
      ‖orderedProd (T - 1) (fun j ↦ evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) -
        U ((T : ℝ) - 1 / 2) * star (U (1 / 2))‖ ≤ C / T ^ K := by
  obtain ⟨C, hC0, hC⟩ := global_of_cells_dimfree K hw hw0 hb0
  refine ⟨C, hC0, ?_⟩
  intro d _ H hH hwidth hsm hb T hT U hU
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by linarith
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  set G : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)
    with hGdef
  have hmaps : MapsTo (fun t : ℝ ↦ t / T) (Icc 0 T) (Icc 0 1) := fun t ht ↦
    ⟨div_nonneg ht.1 hTpos.le, (div_le_one hTpos).mpr ht.2⟩
  have hGherm : ∀ t ∈ Icc (0 : ℝ) T, (G t).IsHermitian := fun t ht ↦
    corrGen_isHermitian_on hH (PhiOn_isHermitian H hH hw hwidth) K _ (hmaps ht)
  have hGc : ContinuousOn G (Icc 0 T) :=
    (continuousOn_corrGen hsm (contDiffOn_PhiOn hD H hH hw hwidth hsm) K _).comp
      (continuous_id.div_const _).continuousOn hmaps
  -- the cell propagators
  have hcell : ∀ j : Fin (T - 1), ((j : ℕ) : ℝ) + 3 / 2 ≤ T := by
    intro j
    have h2 : ((j : ℕ) : ℝ) + 1 ≤ ((T - 1 : ℕ) : ℝ) := by exact_mod_cast j.isLt
    rw [Nat.cast_sub (by omega), Nat.cast_one] at h2
    linarith
  have h := hC d H hH hwidth hsm hb T hT (fun j : Fin (T - 1) ↦ cellOf U j)
    (fun j ↦ continuousOn_cellOf hU (hcell j))
    (fun j ↦ cellOf_start hU ⟨by positivity, by linarith [hcell j]⟩)
    (fun j τ hτ ↦ by
      have := cellOf_hasDerivAt hTpos hGherm hGc hU (hcell j) τ hτ
      convert this using 3
      simp only [hGdef]
      congr 1
      push_cast
      ring)
  rw [orderedProd_cellOf hU (T - 1) (by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith), Nat.cast_sub (by omega),
    Nat.cast_one, norm_sub_rev, show (T : ℝ) - 1 + 1 / 2 = T - 1 / 2 by ring] at h
  exact h

end RoundedClocksExt
