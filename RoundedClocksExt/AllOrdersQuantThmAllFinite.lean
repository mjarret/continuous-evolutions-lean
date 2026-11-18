/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersQuantRegFinite
public import RoundedClocksExt.AllOrdersQuantThmAll
public import RoundedClocksExt.AllOrdersFiniteAnalytic

/-!
# Theorem `all` with dimension-free constants, in the note's class `H ∈ C^{K+1}([0, 1])`

`thm_all_dimfree` (AllOrdersQuantThmAll) proves Theorem `all` of `allorders.tex` with a constant
`C_K = C_K(K, w, b)` independent of the dimension, for `H ∈ C^∞([0, 1])`. The note states the
theorem for `H ∈ C^{K+1}([0, 1])`. This file is the same chain under that regularity: Lemma `cell`
(`one_cell_uniform_dimfree_finite`, from `one_cell_on_finite` and the finite quantitative
Lemma `reg` `exists_bound_PhiOn_finite`), the telescoping (`global_of_cells_dimfree_finite`,
`all_orders_global_dimfree_finite`), the half-step form, the end factors and the bundle
`thm_all_dimfree_finite`: for every `K`, `0 ≤ w < 2π`, `b ≥ 0` there is `C_K` such that for EVERY
dimension and every `H ∈ C^{K+1}([0, 1])` Hermitian of width `≤ w` with `‖H^{(m)}‖ ≤ b` on `[0, 1]`
for `1 ≤ m ≤ K + 1`, both global bounds are `≤ C_K/T^K` and the end factors are within `C_K/T`
of `1`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

/-- **Lemma `cell` with dimension-free constants (finite class):** for every `K`, every width
`0 ≤ w < 2π` and every `b ≥ 0` there is `C` such that for EVERY dimension `d` and every
`H ∈ C^{K+1}([0, 1])` Hermitian of width `≤ w` with `‖H^{(m)}‖ ≤ b` on `[0, 1]` for `1 ≤ m ≤ K + 1`,
every cell propagator of `K̃_K` satisfies `‖P(1/2) - e^{-iH(s)}‖ ≤ C ε^{K+1}`. -/
theorem one_cell_uniform_dimfree_finite (K : ℕ) {w : ℝ} (hw : w < 2 * π) (hw0 : 0 ≤ w) {b : ℝ}
    (hb0 : 0 ≤ b) :
    ∃ C : ℝ, ∀ (d : ℕ) [NeZero d] (H : ℝ → Matrix (Fin d) (Fin d) ℂ)
      (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian),
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w) →
      ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1) →
      (∀ j, 1 ≤ j → j ≤ K + 1 → ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin j H (Icc 0 1) y‖ ≤ b) →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 2 →
        (∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), s + ε * τ ∈ Icc (0 : ℝ) 1) →
        ∀ P : ℝ → Matrix (Fin d) (Fin d) ℂ, ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2)) →
          P (-1 / 2) = 1 →
          (∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
            HasDerivAt P (-I • (corrGen H (PhiOn (Icc 0 1) H) K ε (s + ε * τ) * P τ)) τ) →
          ‖P (1 / 2) - evol (H s) 1‖ ≤ C * ε ^ (K + 1) := by
  -- the dimension-free constants of Lemma `reg`
  have hC := fun n k ↦ exists_bound_PhiOn_finite n k w b hw hb0
  choose Cφ hCφ0 hCφ using hC
  set CΦ : ℕ → ℝ := fun n ↦ Cφ n (K - n + 1) with hCΦdef
  set M : ℕ → ℝ := fun m ↦ (1 / 2) ^ m / m.factorial * b +
    ∑ l ∈ Finset.Icc 1 m, (1 / 2) ^ (m - l) / (m - l).factorial * Cφ l (m - l) with hMdef
  have hM0 : ∀ m, 0 ≤ M m := fun m ↦ by
    rw [hMdef]
    have : 0 ≤ ∑ l ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ (m - l) / (m - l).factorial * Cφ l (m - l) :=
      Finset.sum_nonneg fun l _ ↦ by have := hCφ0 l (m - l); positivity
    positivity
  set B : ℝ := ∑ m ∈ Finset.range K, M (m + 1) with hBdef
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun m _ ↦ hM0 (m + 1)
  refine ⟨(b + ∑ n ∈ Finset.Icc 1 K, CΦ n) + 2 * (Real.exp B - 1), ?_⟩
  intro d _ H hH hwidth hsm hb s hs ε hε0 hε1 hcell P hPc hP0 hP
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hwD : ∀ x ∈ Icc (0 : ℝ) 1, ‖adL (H x)‖ ≤ w := fun x hx ↦
    norm_adL_le_of_eigenvalues (hH x hx) hw0 (hwidth x hx)
  have hΦsm := contDiffOn_PhiOn_Icc_finite H hH hw hwidth K hsm
  have hΦ : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, (PhiOn (Icc 0 1) H l t).IsHermitian :=
    PhiOn_isHermitian H hH hw hwidth
  -- the derivative bounds of the corrections, from Lemma `reg`
  have hΦb : ∀ n k, ∀ y ∈ Icc (0 : ℝ) 1, n + k ≤ K + 1 →
      ‖iteratedDerivWithin k (PhiOn (Icc 0 1) H n) (Icc 0 1) y‖ ≤ Cφ n k := fun n k y hy hnk ↦
    hCφ n k d (Icc 0 1) hD H (hsm.of_le (natCast_le_natCast (by omega))) hwD y hy
      fun j hj1 hj ↦ hb j hj1 (by omega) y hy
  -- the generator bounds
  have hM : ∀ m, 1 ≤ m → m ≤ K → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      ‖uCoeffOn (Icc 0 1) H (PhiOn (Icc 0 1) H) m s τ‖ ≤ M m := by
    intro m hm1 hmK τ hτ
    unfold uCoeffOn
    rw [norm_conjH (hH s hs)]
    exact norm_vCoeffOn_le H _ m s (abs_le.mpr ⟨by linarith [hτ.1], hτ.2⟩)
      (hb m hm1 (by omega) s hs)
      (fun l hl ↦ hΦb l (m - l) s hs (by have := Finset.mem_Icc.mp hl; omega))
  have h := one_cell_on_finite hH hΦ hsm hΦsm (K := K)
    (fun q hq _ ↦ cellCoeffOn_PhiOn_eq_zero H hH hw hwidth q hq s hs) hB0 hM le_rfl
    (CH := b) (fun y hy ↦ hb (K + 1) (by omega) le_rfl y hy)
    (CΦ := CΦ) (fun n hn y hy ↦ hΦb n (K - n + 1) y hy (by have := Finset.mem_Icc.mp hn; omega))
    hε0 (by linarith) hs hcell hPc hP0 hP
  refine h.trans ?_
  have hexp : 0 ≤ Real.exp B - 1 := by linarith [Real.one_le_exp hB0]
  have hεK : 0 ≤ ε ^ (K + 1) := pow_nonneg hε0 _
  have htail : (Real.exp B - 1) * ε ^ (K + 1) / (1 - ε) ≤ 2 * (Real.exp B - 1) * ε ^ (K + 1) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hexp hεK]
  nlinarith [htail]

/-- **Theorem `all`, global bound given the cell propagators, dimension-free constant.** -/
theorem global_of_cells_dimfree_finite (K : ℕ) {w : ℝ} (hw : w < 2 * π) (hw0 : 0 ≤ w) {b : ℝ}
    (hb0 : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero d] (H : ℝ → Matrix (Fin d) (Fin d) ℂ)
      (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian),
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w) →
      ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1) →
      (∀ j, 1 ≤ j → j ≤ K + 1 → ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin j H (Icc 0 1) y‖ ≤ b) →
      ∀ T : ℕ, 2 ≤ T → ∀ P : Fin (T - 1) → ℝ → Matrix (Fin d) (Fin d) ℂ,
      (∀ j, ContinuousOn (P j) (Icc (-1 / 2 : ℝ) (1 / 2))) → (∀ j, P j (-1 / 2) = 1) →
      (∀ j, ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt (P j)
        (-I • (corrGen H (PhiOn (Icc 0 1) H) K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T + (1 / T) * τ) *
          P j τ)) τ) →
      ‖orderedProd (T - 1) (fun j ↦ P j (1 / 2)) -
        orderedProd (T - 1) (fun j ↦ evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1)‖ ≤ C / T ^ K := by
  obtain ⟨C, hC⟩ := one_cell_uniform_dimfree_finite K hw hw0 hb0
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
`H ∈ C^{K+1}([0, 1])` Hermitian of width `≤ w` with `‖H^{(m)}‖ ≤ b` on `[0, 1]` for `1 ≤ m ≤ K+1`,
every `T ≥ 2` and every evolution `Ũ_K` of `t ↦ K̃_K(t/T)` on `[0, T]`:
`‖∏_{j=1}^{T-1} e^{-iH(j/T)} - Ũ_K(T - 1/2) Ũ_K(1/2)⁻¹‖ ≤ C_K / T^K`. -/
theorem all_orders_global_dimfree_finite (K : ℕ) {w : ℝ} (hw : w < 2 * π) (hw0 : 0 ≤ w) {b : ℝ}
    (hb0 : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero d] (H : ℝ → Matrix (Fin d) (Fin d) ℂ)
      (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian),
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w) →
      ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1) →
      (∀ j, 1 ≤ j → j ≤ K + 1 → ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin j H (Icc 0 1) y‖ ≤ b) →
      ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → Matrix (Fin d) (Fin d) ℂ,
      IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T →
      ‖orderedProd (T - 1) (fun j ↦ evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) -
        U ((T : ℝ) - 1 / 2) * star (U (1 / 2))‖ ≤ C / T ^ K := by
  obtain ⟨C, hC0, hC⟩ := global_of_cells_dimfree_finite K hw hw0 hb0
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
    (continuousOn_corrGen_finite hsm.continuousOn K
      (fun n hn ↦ (contDiffOn_PhiOn_Icc_finite H hH hw hwidth K hsm n hn).continuousOn) _).comp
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

/-- **Theorem `all`, half-step form, dimension-free constant.** -/
theorem all_orders_global_halfstep_dimfree_finite (K : ℕ) {w : ℝ} (hw : w < 2 * π) (hw0 : 0 ≤ w)
    {b : ℝ} (hb0 : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero d] (H : ℝ → Matrix (Fin d) (Fin d) ℂ)
      (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian),
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w) →
      ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1) →
      (∀ j, 1 ≤ j → j ≤ K + 1 → ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin j H (Icc 0 1) y‖ ≤ b) →
      ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → Matrix (Fin d) (Fin d) ℂ,
      IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T →
      ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) -
        (evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T))) * U T *
          (star (U (1 / 2)) * evol (H 0) (1 / 2))‖ ≤ C / T ^ K := by
  obtain ⟨C, hC0, hC⟩ := all_orders_global_dimfree_finite K hw hw0 hb0
  refine ⟨C, hC0, ?_⟩
  intro d _ H hH hwidth hsm hb T hT U hU
  have h := hC d H hH hwidth hsm hb T hT U hU
  have hH1 : (H 1).IsHermitian := hH 1 (by norm_num)
  have hH0 : (H 0).IsHermitian := hH 0 (by norm_num)
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  rw [unitProduct_eq_orderedProd, Nat.add_sub_cancel] at *
  have hUT : star (U ((T' + 1 : ℕ) : ℝ)) * U ((T' + 1 : ℕ) : ℝ) = 1 :=
    hU.2.2.1 _ ⟨by positivity, le_rfl⟩
  have e0 : evol (H 0) 1 * evol (H 0) (-(1 / 2)) = evol (H 0) (1 / 2) := by
    rw [← evol_add]; norm_num
  have hexpr : evol (H 1) (1 / 2) *
        (orderedProd T' (fun j ↦ evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / (T' + 1 : ℕ))) 1) *
          evol (H 0) 1) * evol (H 0) (-(1 / 2)) -
      (evol (H 1) (1 / 2) * (U (((T' + 1 : ℕ) : ℝ) - 1 / 2) * star (U ((T' + 1 : ℕ) : ℝ)))) *
        U ((T' + 1 : ℕ) : ℝ) * (star (U (1 / 2)) * evol (H 0) (1 / 2)) =
      evol (H 1) (1 / 2) *
        (orderedProd T' (fun j ↦ evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / (T' + 1 : ℕ))) 1) -
          U (((T' + 1 : ℕ) : ℝ) - 1 / 2) * star (U (1 / 2))) * evol (H 0) (1 / 2) := by
    rw [mul_sub, sub_mul]
    congr 1
    · simp only [mul_assoc, e0]
    · simp only [mul_assoc]
      congr 2
      rw [← mul_assoc (star (U _)), hUT, one_mul]
  rw [hexpr, norm_evol_mul_mul_evol hH1 hH0]
  exact h

/-- **The end factors are `1 + O(1/T)` with a dimension-free constant.** -/
theorem end_factors_sub_one_le_dimfree_finite (K : ℕ) {w : ℝ} (hw : w < 2 * π) (hw0 : 0 ≤ w) {b : ℝ}
    (hb0 : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero d] (H : ℝ → Matrix (Fin d) (Fin d) ℂ)
      (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian),
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w) →
      ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1) →
      (∀ j, 1 ≤ j → j ≤ K + 1 → ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin j H (Icc 0 1) y‖ ≤ b) →
      ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → Matrix (Fin d) (Fin d) ℂ,
      IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T →
      ‖star (U (1 / 2)) * evol (H 0) (1 / 2) - 1‖ ≤ C / T ∧
      ‖evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T)) - 1‖ ≤ C / T := by
  -- the dimension-free bounds on the corrections (`k = 0`)
  have hC := fun n ↦ exists_bound_PhiOn_finite n 0 w b hw hb0
  choose M hM0 hMall using hC
  set Mtot : ℝ := ∑ n ∈ Finset.Icc 1 K, M n with hMtot
  have hMtot0 : 0 ≤ Mtot := Finset.sum_nonneg fun n _ ↦ hM0 n
  set B : ℝ := b / 2 + Mtot with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨B / 2, by positivity, ?_⟩
  intro d _ H hH hwidth hsm hb T hT U hU
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hwD : ∀ x ∈ Icc (0 : ℝ) 1, ‖adL (H x)‖ ≤ w := fun x hx ↦
    norm_adL_le_of_eigenvalues (hH x hx) hw0 (hwidth x hx)
  -- the Lipschitz constant `b` of `H` on `[0, 1]`
  have hdiff : DifferentiableOn ℝ H (Icc 0 1) := hsm.differentiableOn (by simp)
  have hL : ∀ x ∈ Icc (0 : ℝ) 1, ‖derivWithin H (Icc 0 1) x‖ ≤ b := by
    intro x hx
    have := hb 1 le_rfl (by omega) x hx
    rwa [iteratedDerivWithin_one] at this
  have hLip : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ‖H y - H x‖ ≤ b * ‖y - x‖ :=
    fun x hx y hy ↦ (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_derivWithin_le hdiff hL hx hy
  -- bounds on the corrections
  have hM : ∀ n, n ≤ K → ∀ s ∈ Icc (0 : ℝ) 1, ‖PhiOn (Icc 0 1) H n s‖ ≤ M n := by
    intro n hn s hs
    have := hMall n d (Icc 0 1) hD H (hsm.of_le (natCast_le_natCast (by omega))) hwD s hs
      fun j hj1 hj ↦ hb j hj1 (by omega) s hs
    rwa [iteratedDerivWithin_zero] at this
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  set G : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)
    with hGdef
  have hmaps : MapsTo (fun t : ℝ ↦ t / T) (Icc 0 T) (Icc 0 1) := fun t ht ↦
    ⟨div_nonneg ht.1 hTpos.le, (div_le_one hTpos).mpr ht.2⟩
  have hGc : ContinuousOn G (Icc 0 T) :=
    (continuousOn_corrGen_finite hsm.continuousOn K
      (fun n hn ↦ (contDiffOn_PhiOn_Icc_finite H hH hw hwidth K hsm n hn).continuousOn) _).comp
      (continuous_id.div_const _).continuousOn hmaps
  -- the generator is within `B/T` of `H(s₀)` on a half cell around `s₀`
  have hgen : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s₀ ∈ Icc (0 : ℝ) 1, ‖s - s₀‖ ≤ 1 / (2 * T) →
      ‖corrGen H (PhiOn (Icc 0 1) H) K (1 / T) s - H s₀‖ ≤ B / T := by
    intro s hs s₀ hs₀ hd
    unfold corrGen
    rw [add_sub_right_comm]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖H s - H s₀‖ ≤ b * (1 / (2 * T)) :=
      (hLip s₀ hs₀ s hs).trans (mul_le_mul_of_nonneg_left hd hb0)
    have h2 : ‖∑ n ∈ Finset.Icc 1 K, (1 / (T : ℝ)) ^ n • PhiOn (Icc 0 1) H n s‖ ≤ Mtot / T := by
      refine (norm_sum_le _ _).trans ?_
      rw [hMtot, Finset.sum_div]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hpow : (1 / (T : ℝ)) ^ n ≤ (1 / (T : ℝ)) ^ 1 :=
        pow_le_pow_of_le_one (by positivity) ((div_le_one hTpos).mpr hT1) hn1
      calc (1 / (T : ℝ)) ^ n * ‖PhiOn (Icc 0 1) H n s‖ ≤ (1 / (T : ℝ)) ^ 1 * M n :=
            mul_le_mul hpow (hM n (Finset.mem_Icc.mp hn).2 s hs) (norm_nonneg _) (by positivity)
        _ = M n / T := by rw [pow_one]; ring
    calc ‖H s - H s₀‖ + ‖∑ n ∈ Finset.Icc 1 K, (1 / (T : ℝ)) ^ n • PhiOn (Icc 0 1) H n s‖
        ≤ b * (1 / (2 * T)) + Mtot / T := add_le_add h1 h2
      _ = B / T := by rw [hB]; field_simp
  -- the Duhamel bound on a half cell `[a, a + 1/2]`
  have hhalf : ∀ (a : ℝ) (s₀ : ℝ), 0 ≤ a → a + 1 / 2 ≤ T → s₀ ∈ Icc (0 : ℝ) 1 →
      (∀ t ∈ Icc a (a + 1 / 2), ‖t / T - s₀‖ ≤ 1 / (2 * T)) →
      ‖U (a + 1 / 2) * star (U a) - evol (H s₀) (1 / 2)‖ ≤ B / 2 / T := by
    intro a s₀ ha haT hs₀ hclose
    have hV : IsEvolution G (fun t ↦ U t * star (U a)) a (a + 1 / 2) :=
      IsEvolution.restart hU ha (by linarith) haT
    have hW : IsEvolution (fun _ ↦ H s₀) (fun t ↦ evol (H s₀) (t - a)) a (a + 1 / 2) :=
      isEvolution_evol_sub (hH s₀ hs₀) a (a + 1 / 2)
    have hsub : Icc a (a + 1 / 2) ⊆ Icc 0 T := Icc_subset_Icc ha haT
    have hdu := UnitaryProducts.Paper.duhamel (by linarith : a ≤ a + 1 / 2)
      (UnitaryProducts.Prose.regulated_of_continuousOn (hGc.mono hsub))
      (UnitaryProducts.Prose.regulated_of_continuousOn (continuousOn_const (c := H s₀))) hV hW
    simp only [add_sub_cancel_left] at hdu
    refine hdu.trans ?_
    have hint : (∫ t in a..a + 1 / 2, ‖G t - H s₀‖) ≤ B / T * |a + 1 / 2 - a| := by
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
      rw [uIoc_of_le (by linarith)] at ht
      rw [norm_norm]
      exact hgen (t / T) (hmaps (hsub ⟨ht.1.le, ht.2⟩)) s₀ hs₀ (hclose t ⟨ht.1.le, ht.2⟩)
    refine hint.trans (le_of_eq ?_)
    rw [show a + 1 / 2 - a = (1 / 2 : ℝ) by ring, abs_of_pos (by norm_num)]
    ring
  constructor
  · -- `F₀`
    have hU0 : U 0 = 1 := hU.2.1
    have h := hhalf 0 0 le_rfl (by linarith) ⟨le_rfl, zero_le_one⟩ (fun t ht ↦ by
      rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ht.1 hTpos.le)]
      rw [div_le_div_iff₀ hTpos (by positivity)]
      have := mul_le_mul_of_nonneg_right ht.2 hTpos.le
      linarith)
    rw [hU0, star_one, mul_one, zero_add] at h
    have hUhalf : star (U (1 / 2)) * U (1 / 2) = 1 := hU.2.2.1 _ ⟨by norm_num, by linarith⟩
    have hF0 : star (U (1 / 2)) * evol (H 0) (1 / 2) - 1 =
        star (U (1 / 2)) * (evol (H 0) (1 / 2) - U (1 / 2)) := by
      rw [mul_sub, hUhalf]
    rw [hF0]
    calc ‖star (U (1 / 2)) * (evol (H 0) (1 / 2) - U (1 / 2))‖
        ≤ ‖star (U (1 / 2))‖ * ‖evol (H 0) (1 / 2) - U (1 / 2)‖ := norm_mul_le _ _
      _ ≤ 1 * ‖evol (H 0) (1 / 2) - U (1 / 2)‖ := by
          gcongr
          exact norm_le_one_of_star_mul_self (by rw [star_star]; exact mul_eq_one_comm.mp hUhalf)
      _ ≤ B / 2 / T := by rw [one_mul, norm_sub_rev]; exact h
  · -- `F₁`
    have h := hhalf ((T : ℝ) - 1 / 2) 1 (by linarith) (by linarith) ⟨zero_le_one, le_rfl⟩
      (fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_sub_comm,
          abs_of_nonneg (by rw [sub_nonneg, div_le_one hTpos]; linarith [ht.2])]
        rw [show (1 : ℝ) - t / T = (T - t) / T by field_simp, div_le_div_iff₀ hTpos (by positivity)]
        have := mul_le_mul_of_nonneg_right (show (T : ℝ) - t ≤ 1 / 2 by linarith [ht.1]) hTpos.le
        linarith)
    rw [show (T : ℝ) - 1 / 2 + 1 / 2 = T by ring] at h
    set Z : Matrix (Fin d) (Fin d) ℂ := U T * star (U ((T : ℝ) - 1 / 2)) with hZ
    have hZZ : star Z * Z = 1 :=
      (IsEvolution.restart hU (a := (T : ℝ) - 1 / 2) (b := T) (by linarith) (by linarith)
        le_rfl).2.2.1 T
        ⟨by linarith, le_rfl⟩
    have hZZ' : Z * star Z = 1 := mul_eq_one_comm.mp hZZ
    have hstarZ : U ((T : ℝ) - 1 / 2) * star (U T) = star Z := by
      rw [hZ, StarMul.star_mul, star_star]
    have hF1 : evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T)) - 1 =
        (evol (H 1) (1 / 2) - Z) * star Z := by
      rw [hstarZ, sub_mul, hZZ']
    rw [hF1]
    calc ‖(evol (H 1) (1 / 2) - Z) * star Z‖
        ≤ ‖evol (H 1) (1 / 2) - Z‖ * ‖star Z‖ := norm_mul_le _ _
      _ ≤ ‖evol (H 1) (1 / 2) - Z‖ * 1 := by
          gcongr
          exact norm_le_one_of_star_mul_self (by rw [star_star]; exact hZZ')
      _ ≤ B / 2 / T := by rw [mul_one, norm_sub_rev]; exact h

/-- **Theorem `all` of `allorders.tex` with dimension-free constants, in the note's class
`H ∈ C^{K+1}([0, 1])`:** for every `K`, every width `0 ≤ w < 2π` and every `b ≥ 0` there is
`C_K ≥ 0` such that for EVERY dimension `d`, every `H ∈ C^{K+1}([0, 1])` Hermitian on `[0, 1]` with
eigenvalue width `≤ w` and `‖H^{(m)}‖ ≤ b` on `[0, 1]` for `1 ≤ m ≤ K + 1`, every `T ≥ 2` and every
evolution `Ũ_K` of `t ↦ K̃_K(t/T)` on `[0, T]`:
`‖∏_{j=1}^{T-1} e^{-iH(j/T)} - Ũ_K(T - 1/2) Ũ_K(1/2)⁻¹‖ ≤ C_K/T^K`,
`‖V(T) - F₁ Ũ_K(T) F₀‖ ≤ C_K/T^K`,
`‖F₀ - 1‖ ≤ C_K/T`, `‖F₁ - 1‖ ≤ C_K/T`. The constant depends only on `K`, `w` and `b` — "not on the
dimension". The algebraic clauses of Theorem `all` are `thm_all`/`thm_all_full`. -/
theorem thm_all_dimfree_finite (K : ℕ) {w : ℝ} (hw : w < 2 * π) (hw0 : 0 ≤ w) {b : ℝ}
    (hb0 : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero d] (H : ℝ → Matrix (Fin d) (Fin d) ℂ)
      (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian),
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w) →
      ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1) →
      (∀ j, 1 ≤ j → j ≤ K + 1 → ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin j H (Icc 0 1) y‖ ≤ b) →
      ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → Matrix (Fin d) (Fin d) ℂ,
      IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T →
      ‖orderedProd (T - 1) (fun j ↦ evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) -
        U ((T : ℝ) - 1 / 2) * star (U (1 / 2))‖ ≤ C / T ^ K ∧
      ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) -
        (evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T))) * U T *
          (star (U (1 / 2)) * evol (H 0) (1 / 2))‖ ≤ C / T ^ K ∧
      ‖star (U (1 / 2)) * evol (H 0) (1 / 2) - 1‖ ≤ C / T ∧
      ‖evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T)) - 1‖ ≤ C / T := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := all_orders_global_dimfree_finite K hw hw0 hb0
  obtain ⟨C₂, hC₂0, hC₂⟩ := all_orders_global_halfstep_dimfree_finite K hw hw0 hb0
  obtain ⟨C₃, hC₃0, hC₃⟩ := end_factors_sub_one_le_dimfree_finite K hw hw0 hb0
  refine ⟨C₁ + C₂ + C₃, by positivity, ?_⟩
  intro d _ H hH hwidth hsm hb T hT U hU
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  obtain ⟨hF0, hF1⟩ := hC₃ d H hH hwidth hsm hb T hT U hU
  refine ⟨(hC₁ d H hH hwidth hsm hb T hT U hU).trans ?_,
    (hC₂ d H hH hwidth hsm hb T hT U hU).trans ?_, hF0.trans ?_, hF1.trans ?_⟩
  · gcongr; linarith
  · gcongr; linarith
  · gcongr; linarith
  · gcongr; linarith


/-- **Theorem `all` of `allorders.tex`, complete, in one statement:** for every `K`, every width
`0 ≤ w < 2π` and every `b ≥ 0` there is `C_K ≥ 0` (depending only on `K`, `w`, `b`) such that for
EVERY dimension `d` and every `H ∈ C^{K+1}([0, 1])` Hermitian on `[0, 1]` with eigenvalue width
`≤ w`, with the corrections `Φ = PhiOn (Icc 0 1) H` of Definition 1: (i) `Φₙ ∈ C^{K+1-n}([0, 1])`
for `n ≤ K`; (ii) every `Φₙ` is Hermitian on `[0, 1]`; (iii) every cell coefficient `c_q`, `q ≥ 1`,
vanishes on `[0, 1]`; (iv) formal uniqueness: any `Ψ` with `c_1 = ⋯ = c_{K'} = 0` on `[0, 1]` agrees
with `Φ` through order `K'` on `[0, 1]`; (v) if moreover `‖H^{(m)}‖ ≤ b` on `[0, 1]` for
`1 ≤ m ≤ K + 1`, then for every `T ≥ 2` and every evolution `Ũ_K` of `t ↦ K̃_K(t/T)` on `[0, T]`:
`‖∏_{j=1}^{T-1} e^{-iH(j/T)} - Ũ_K(T - 1/2) Ũ_K(1/2)⁻¹‖ ≤ C_K/T^K`,
`‖V(T) - F₁ Ũ_K(T) F₀‖ ≤ C_K/T^K`, and `‖F₀ - 1‖, ‖F₁ - 1‖ ≤ C_K/T` (`F₀ = Ũ_K(1/2)⁻¹ e^{-iH(0)/2}`,
`F₁ = e^{-iH(1)/2} Ũ_K(T ← T - 1/2)⁻¹`). Clauses (i)–(iv) are `thm_all_finite`; clause (v) is
`thm_all_dimfree_finite`. -/
theorem thm_all_complete (K : ℕ) {w : ℝ} (hw : w < 2 * π) (hw0 : 0 ≤ w) {b : ℝ} (hb0 : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero d] (H : ℝ → Matrix (Fin d) (Fin d) ℂ)
      (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian),
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w) →
      ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1) →
      (∀ n, n ≤ K → ContDiffOn ℝ ((K + 1 - n : ℕ) : WithTop ℕ∞) (PhiOn (Icc 0 1) H n) (Icc 0 1)) ∧
      (∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (PhiOn (Icc 0 1) H n s).IsHermitian) ∧
      (∀ q, 1 ≤ q → ∀ s ∈ Icc (0 : ℝ) 1, cellCoeffOn (Icc 0 1) H (PhiOn (Icc 0 1) H) q s = 0) ∧
      (∀ (Ψ : ℕ → ℝ → Matrix (Fin d) (Fin d) ℂ) (K' : ℕ),
        (∀ n, 1 ≤ n → n ≤ K' → ∀ s ∈ Icc (0 : ℝ) 1, cellCoeffOn (Icc 0 1) H Ψ n s = 0) →
        ∀ n, 1 ≤ n → n ≤ K' → EqOn (Ψ n) (PhiOn (Icc 0 1) H n) (Icc 0 1)) ∧
      ((∀ j, 1 ≤ j → j ≤ K + 1 → ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin j H (Icc 0 1) y‖ ≤ b) →
        ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → Matrix (Fin d) (Fin d) ℂ,
        IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T →
        ‖orderedProd (T - 1) (fun j ↦ evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) -
          U ((T : ℝ) - 1 / 2) * star (U (1 / 2))‖ ≤ C / T ^ K ∧
        ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) -
          (evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T))) * U T *
            (star (U (1 / 2)) * evol (H 0) (1 / 2))‖ ≤ C / T ^ K ∧
        ‖star (U (1 / 2)) * evol (H 0) (1 / 2) - 1‖ ≤ C / T ∧
        ‖evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T)) - 1‖ ≤ C / T) := by
  obtain ⟨C, hC0, hC⟩ := thm_all_dimfree_finite K hw hw0 hb0
  refine ⟨C, hC0, ?_⟩
  intro d _ H hH hwidth hsm
  obtain ⟨h1, h2, h3, h4, _⟩ := thm_all_finite K H hH hw hwidth hsm
  exact ⟨h1, h2, h3, h4, fun hb T hT U hU ↦ hC d H hH hwidth hsm hb T hT U hU⟩

end RoundedClocksExt
