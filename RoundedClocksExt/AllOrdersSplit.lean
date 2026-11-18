/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersSwitchEvol

/-!
# Cell-dependent order (resonance.tex, Theorem `split`, first display)

* `halfstep_bound_of_cells`: for any evolution `U` on `[0, T]`, per-cell bounds
  `‖P_j(1/2) - e^{-iH(j/T)}‖ ≤ δ_j` on its cell propagators give
  `‖V(T) - e^{-iH(1)/2} U(T-1/2) U(1/2)⁻¹ e^{-iH(0)/2}‖ ≤ Σ_j δ_j` (telescoping for unitaries and the
  rounded-clock end factors).
* `thm_split_evol`: **Theorem `split`, first display.** Orders `K_j ∈ {0, …}` per cell; on a cell with
  `K_j ≥ 1` a fold `F_j` with the hypotheses of Proposition `switch` (at order `K_j`), on a cell with
  `K_j = 0` no hypothesis. `Ucell` is an evolution of `Hcell(t) = (F_j)_{K_j}(t/T)` (`K_j ≥ 1`),
  `H(t/T)` (`K_j = 0`) on the cell. Then
  `‖V(T) - e^{-iH(1)/2} Ucell(T-1/2 ← 1/2) e^{-iH(0)/2}‖
     ≤ Σ_{K_j ≥ 1} C_{K_j}(w_j, b_j) T^{-K_j-1} + Σ_{K_j = 0} (1/4) ‖H'‖_{I_j} T^{-1}`.
  The order-`0` cells use the earlier paper's Duhamel bound (`crude_cell`, cited).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem cellSample_mem_Icc {T : ℕ} (hT : 2 ≤ T) (j : Fin (T - 1)) :
    cellSample T j ∈ Icc (0 : ℝ) 1 := by
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by linarith
  have hh : (0 : ℝ) < 1 / (2 * T) := by positivity
  exact Ioo_subset_Icc_self (cellInt_subset_Ioo hT j.isLt ⟨by linarith, by linarith⟩)

/-- Per-cell bounds on the cell propagators of an evolution give the rounded-clock bound. -/
theorem halfstep_bound_of_cells (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    {G U : ℝ → 𝕄} {T : ℕ} (hT : 2 ≤ T) (hU : IsEvolution G U 0 T) (δ : Fin (T - 1) → ℝ)
    (hδ : ∀ j : Fin (T - 1), ‖cellOf U j (1 / 2) - evol (H (cellSample T j)) 1‖ ≤ δ j) :
    ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) -
        evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U (1 / 2))) * evol (H 0) (1 / 2)‖ ≤
      ∑ j, δ j := by
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hcellT : ∀ j : Fin (T - 1), ((j : ℕ) : ℝ) + 3 / 2 ≤ T := by
    intro j
    have h2 : ((j : ℕ) : ℝ) + 1 ≤ ((T - 1 : ℕ) : ℝ) := by exact_mod_cast j.isLt
    rw [Nat.cast_sub (by omega), Nat.cast_one] at h2
    linarith
  have hA : ∀ j : Fin (T - 1), ‖cellOf U j (1 / 2)‖ ≤ 1 := by
    intro j
    refine UnitaryProducts.norm_le_one_of_star_mul_self ?_
    have h1 := hU.2.2.1 (((j : ℕ) : ℝ) + 1 + 1 / 2) ⟨by positivity, by linarith [hcellT j]⟩
    have h2 := IsEvolution.mul_star hU (((j : ℕ) : ℝ) + 1 / 2)
      ⟨by positivity, by linarith [hcellT j]⟩
    rw [cellOf, StarMul.star_mul, star_star]
    calc U (((j : ℕ) : ℝ) + 1 / 2) * star (U (((j : ℕ) : ℝ) + 1 + 1 / 2)) *
          (U (((j : ℕ) : ℝ) + 1 + 1 / 2) * star (U (((j : ℕ) : ℝ) + 1 / 2)))
        = U (((j : ℕ) : ℝ) + 1 / 2) * (star (U (((j : ℕ) : ℝ) + 1 + 1 / 2)) *
          U (((j : ℕ) : ℝ) + 1 + 1 / 2)) * star (U (((j : ℕ) : ℝ) + 1 / 2)) := by
          simp only [mul_assoc]
      _ = 1 := by rw [h1, mul_one, h2]
  have hB : ∀ j : Fin (T - 1), ‖evol (H (cellSample T j)) 1‖ ≤ 1 := fun j ↦
    norm_evol_le (hH _ (cellSample_mem_Icc hT j)) 1
  have h := orderedProd_sub_le_sum (T - 1) _ _ hA hB δ hδ
  rw [orderedProd_cellOf hU (T - 1) (by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith), Nat.cast_sub (by omega),
    Nat.cast_one, norm_sub_rev, show (T : ℝ) - 1 + 1 / 2 = T - 1 / 2 by ring] at h
  exact halfstep_of_orderedProd_le H (hH 0 (by norm_num)) (hH 1 (by norm_num)) (by omega) _ h

/-- **Theorem `split` of resonance.tex, first display.** -/
theorem thm_split_evol [NeZero d] (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hsm1 : ContDiffOn ℝ 1 H (Icc 0 1)) (T : ℕ) (hT : 2 ≤ T) (Kj : Fin (T - 1) → ℕ)
    (L : Fin (T - 1) → ℝ)
    (hL : ∀ j : Fin (T - 1), ∀ y ∈ cellInt T j, ‖derivWithin H (Icc 0 1) y‖ ≤ L j)
    (F Q : Fin (T - 1) → ℝ → 𝕄) (w b : Fin (T - 1) → ℝ)
    (hw : ∀ j, 1 ≤ Kj j → w j < 2 * π) (hw0 : ∀ j, 1 ≤ Kj j → 0 ≤ w j)
    (hb0 : ∀ j, 1 ≤ Kj j → 0 ≤ b j)
    (hF : ∀ j : Fin (T - 1), 1 ≤ Kj j → ∀ s ∈ cellInt T j, (F j s).IsHermitian)
    (hwidth : ∀ (j : Fin (T - 1)) (hj : 1 ≤ Kj j) s (hs : s ∈ cellInt T j) p q,
      |(hF j hj s hs).eigenvalues p - (hF j hj s hs).eigenvalues q| ≤ w j)
    (hsm : ∀ j : Fin (T - 1), 1 ≤ Kj j →
      ContDiffOn ℝ ((Kj j + 1 : ℕ) : WithTop ℕ∞) (F j) (cellInt T j))
    (hb : ∀ j : Fin (T - 1), 1 ≤ Kj j → ∀ m, 1 ≤ m → m ≤ Kj j + 1 → ∀ y ∈ cellInt T j,
      ‖iteratedDerivWithin m (F j) (cellInt T j) y‖ ≤ b j)
    (hfold : ∀ j : Fin (T - 1), 1 ≤ Kj j → H (cellSample T j) =
      F j (cellSample T j) + ((2 * π : ℝ) : ℂ) • Q j (cellSample T j))
    (hFQ : ∀ j : Fin (T - 1), 1 ≤ Kj j → Commute (F j (cellSample T j)) (Q j (cellSample T j)))
    (hQ : ∀ j : Fin (T - 1), 1 ≤ Kj j →
      NormedSpace.exp ((2 * π * I : ℂ) • Q j (cellSample T j)) = 1)
    (Hc U : ℝ → 𝕄)
    (hHc : ∀ j : Fin (T - 1), ∀ t ∈ Ico (((j : ℕ) : ℝ) + 1 / 2) (((j : ℕ) : ℝ) + 3 / 2),
      Hc t = if 1 ≤ Kj j then corrGen (F j) (PhiOn (cellInt T j) (F j)) (Kj j) (1 / T) (t / T)
        else H (t / T))
    (hU : IsEvolution Hc U 0 T) :
    ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) -
        evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U (1 / 2))) * evol (H 0) (1 / 2)‖ ≤
      ∑ j, (if 1 ≤ Kj j then locConst (Kj j) (w j) (b j) * (1 / (T : ℝ)) ^ (Kj j + 1)
        else L j / 4 * (1 / (T : ℝ))) := by
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by linarith
  have hε0 : (0 : ℝ) ≤ 1 / T := by positivity
  have hε1 : (1 : ℝ) / T ≤ 1 / 2 := by rw [div_le_div_iff₀ hTpos (by norm_num)]; linarith
  have hh : (0 : ℝ) < 1 / (2 * T) := by positivity
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hcellT : ∀ j : Fin (T - 1), ((j : ℕ) : ℝ) + 3 / 2 ≤ T := by
    intro j
    have h2 : ((j : ℕ) : ℝ) + 1 ≤ ((T - 1 : ℕ) : ℝ) := by exact_mod_cast j.isLt
    rw [Nat.cast_sub (by omega), Nat.cast_one] at h2
    linarith
  have hsub : ∀ j : Fin (T - 1), cellInt T j ⊆ Icc (0 : ℝ) 1 := fun j ↦
    (cellInt_subset_Ioo hT j.isLt).trans Ioo_subset_Icc_self
  have hcell : ∀ j : ℕ, ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      cellSample T j + (1 / T) * τ ∈ cellInt T j := by
    intro j τ hτ
    have e : (1 : ℝ) / T * (1 / 2) = 1 / (2 * T) := by field_simp
    constructor
    · nlinarith [hτ.1]
    · nlinarith [hτ.2]
  have hs : ∀ j : ℕ, cellSample T j ∈ cellInt T j := fun j ↦ ⟨by linarith, by linarith⟩
  have hmaps : ∀ j : Fin (T - 1), MapsTo (fun t : ℝ ↦ t / T)
      (Icc (((j : ℕ) : ℝ) + 1 / 2) (((j : ℕ) : ℝ) + 3 / 2)) (cellInt T j) :=
    fun j t ht ↦ mem_cellInt_of_mem hTpos ht
  have harg : ∀ j : Fin (T - 1), ∀ τ : ℝ,
      (((j : ℕ) : ℝ) + 1 + τ) / T = cellSample T j + (1 / T) * τ := by
    intro j τ
    simp only [cellSample]
    push_cast
    field_simp
  refine halfstep_bound_of_cells H hH hT hU _ fun j ↦ ?_
  by_cases hK : 1 ≤ Kj j
  · rw [if_pos hK]
    have hlh : cellSample T j - 1 / (2 * T) < cellSample T j + 1 / (2 * T) := by linarith
    set G' : ℝ → 𝕄 := fun t ↦ corrGen (F j) (PhiOn (cellInt T j) (F j)) (Kj j) (1 / T) (t / T)
      with hG'
    have hG'h : ∀ t ∈ Icc (((j : ℕ) : ℝ) + 1 / 2) (((j : ℕ) : ℝ) + 3 / 2), (G' t).IsHermitian :=
      fun t ht ↦ corrGen_isHermitian_on (hF j hK)
        (fun l x hx ↦ PhiOn_isHermitian (F j) (hF j hK) (hw j hK) (hwidth j hK) l x hx) (Kj j)
        (1 / T) (hmaps j ht)
    have hG'c : ContinuousOn G' (Icc (((j : ℕ) : ℝ) + 1 / 2) (((j : ℕ) : ℝ) + 3 / 2)) :=
      (continuousOn_corrGen_finite (hsm j hK).continuousOn (Kj j)
        (fun n hn ↦ (contDiffOn_PhiOn_Icc_finite_I hlh (F j) (hF j hK) (hw j hK) (hwidth j hK)
          (Kj j) (hsm j hK) n hn).continuousOn) (1 / T)).comp
        (continuous_id.div_const _).continuousOn (hmaps j)
    have hP : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt (cellOf U j)
        (-I • (corrGen (F j) (PhiOn (cellInt T j) (F j)) (Kj j) (1 / T)
          (cellSample T j + (1 / T) * τ) * cellOf U j τ)) τ := by
      intro τ hτ
      have h := cellOf_hasDerivAt_local hU (hcellT j) (G' := G')
        (fun t ht ↦ by rw [hHc j t ht, if_pos hK]) hG'h hG'c τ hτ
      rw [← harg j τ]
      exact h
    have hspec := Classical.choose_spec
      (one_cell_uniform_dimfree_finite_I (Kj j) (hw j hK) (hw0 j hK) (hb0 j hK))
    have h := hspec _ _ hlh d (F j) (hF j hK) (hwidth j hK) (hsm j hK) (hb j hK) _ (hs j) (1 / T)
      hε0 hε1 (hcell j) (cellOf U j) (continuousOn_cellOf hU (hcellT j))
      (cellOf_start hU ⟨by positivity, by linarith [hcellT j]⟩) hP
    rw [hfold j hK, evol_fold_one _ _ (hFQ j hK) (hQ j hK)]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hε0 _))
    unfold locConst
    rw [dif_pos ⟨hw j hK, hw0 j hK, hb0 j hK⟩]
    exact le_max_left _ _
  · rw [if_neg hK]
    set G' : ℝ → 𝕄 := fun t ↦ H (t / T) with hG'
    have hG'h : ∀ t ∈ Icc (((j : ℕ) : ℝ) + 1 / 2) (((j : ℕ) : ℝ) + 3 / 2), (G' t).IsHermitian :=
      fun t ht ↦ hH _ (hsub j (hmaps j ht))
    have hG'c : ContinuousOn G' (Icc (((j : ℕ) : ℝ) + 1 / 2) (((j : ℕ) : ℝ) + 3 / 2)) :=
      (hsm1.continuousOn.mono (hsub j)).comp (continuous_id.div_const _).continuousOn (hmaps j)
    have hP : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt (cellOf U j)
        (-I • (H (cellSample T j + (1 / T) * τ) * cellOf U j τ)) τ := by
      intro τ hτ
      have h := cellOf_hasDerivAt_local hU (hcellT j) (G' := G')
        (fun t ht ↦ by rw [hHc j t ht, if_neg hK]) hG'h hG'c τ hτ
      rw [← harg j τ]
      exact h
    have hcellc : ContinuousOn (fun τ ↦ H (cellSample T j + (1 / T) * τ)) (Icc (-1 / 2 : ℝ) (1 / 2)) :=
      (hsm1.continuousOn.mono (hsub j)).comp
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn (hcell j)
    have hderiv : ∀ x ∈ cellInt T j, ‖derivWithin H (cellInt T j) x‖ ≤ L j := by
      intro x hx
      have e := iteratedDerivWithin_eq_of_subset_interior (k := 1) (uniqueDiffOn_cellInt hT j) hD
        (cellInt_subset_interior hT j.isLt) (by exact_mod_cast hsm1) hx
      rw [iteratedDerivWithin_one, iteratedDerivWithin_one] at e
      rw [e]
      exact hL j x hx
    have hLc : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
        ‖H (cellSample T j + (1 / T) * τ) - H (cellSample T j)‖ ≤ L j * (1 / T) * |τ| := by
      intro τ hτ
      have hmv := Convex.norm_image_sub_le_of_norm_derivWithin_le
        ((hsm1.differentiableOn (by norm_num)).mono (hsub j)) hderiv (convex_Icc _ _) (hs j)
        (hcell j τ hτ)
      refine hmv.trans (le_of_eq ?_)
      rw [add_sub_cancel_left, Real.norm_eq_abs, abs_mul, abs_of_nonneg hε0]
      ring
    exact crude_cell hcellc (fun τ hτ ↦ hH _ (hsub j (hcell j τ hτ)))
      (hH _ (hsub j (hs j))) hLc (continuousOn_cellOf hU (hcellT j))
      (cellOf_start hU ⟨by positivity, by linarith [hcellT j]⟩) hP

end RoundedClocksExt
