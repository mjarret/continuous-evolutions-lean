/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersL1Mono
public import RoundedClocksExt.AllOrdersSplit
public import RoundedClocksExt.AllOrdersSplitTwo

/-!
# Theorem `split`, the integral comparison on a set of cells (resonance.tex)

`cellIoc T j = (a_j, a_{j+1}]`, `a_k = (k + 1/2)/T`, is the cell `I_j` up to an endpoint, and `cellUnion T S` is the
union of the cells `j ∈ S`. `cell_sum_le_integral`: if `c_j ≤ M` on `I_j` for `j ∈ S`, then
`T⁻¹ Σ_{j∈S} c_j ≤ ∫_{cellUnion T S} M`. `split_integral_comparison`: the step of the proof of Theorem `split` that
applies the integral comparison of Theorem `L1` on `I` and on `I^c` separately:
`Σ_j (j ∈ S ? c'_j T^{-K'-1} : c_j T^{-K-1}) ≤ T^{-K} ∫_{I^c} M + T^{-K'} ∫_I M'`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The half-open cell `(a_j, a_{j+1}]`, `a_k = (k + 1/2)/T`. -/
def cellIoc (T : ℕ) (j : ℕ) : Set ℝ := Ioc (((j : ℝ) + 1 / 2) / T) (((j : ℝ) + 3 / 2) / T)

/-- The union of the cells `j ∈ S`. -/
def cellUnion (T : ℕ) (S : Finset (Fin (T - 1))) : Set ℝ := ⋃ j ∈ S, cellIoc T j

theorem cellInt_eq_Icc {T : ℕ} (hT : 0 < (T : ℝ)) (j : ℕ) :
    cellInt T j = Icc (((j : ℝ) + 1 / 2) / T) (((j : ℝ) + 3 / 2) / T) := by
  simp only [cellInt, cellSample]
  congr 1 <;> (push_cast; field_simp; try ring)

/-- **A cell sum against the integral over the union of the cells.** -/
theorem cell_sum_le_integral {T : ℕ} (hT : 2 ≤ T) (S : Finset (Fin (T - 1))) (c : Fin (T - 1) → ℝ)
    (M : ℝ → ℝ) (hMi : IntegrableOn M (Icc 0 1))
    (hc : ∀ j ∈ S, ∀ s ∈ cellInt T j, c j ≤ M s) :
    (1 / (T : ℝ)) * ∑ j ∈ S, c j ≤ ∫ s in cellUnion T S, M s := by
  have hTpos : (0 : ℝ) < T := lt_of_lt_of_le (by norm_num) (by exact_mod_cast hT : (2:ℝ) ≤ T)
  have hle : ∀ k : ℕ, ((k : ℝ) + 1 / 2) / T ≤ ((k : ℝ) + 3 / 2) / T := fun k ↦
    div_le_div_of_nonneg_right (by linarith) hTpos.le
  have hsubI : ∀ j : Fin (T - 1), Icc (((j : ℝ) + 1 / 2) / T) (((j : ℝ) + 3 / 2) / T) ⊆ Icc (0 : ℝ) 1 := by
    intro j
    rw [← cellInt_eq_Icc hTpos]
    exact (cellInt_subset_Ioo hT j.isLt).trans Ioo_subset_Icc_self
  have hdisj : Set.Pairwise (↑S) (Function.onFun Disjoint fun j : Fin (T - 1) ↦ cellIoc T j) := by
    intro i _ j _ hij
    refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
    simp only [cellIoc, mem_Ioc] at hxi hxj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · have h1 : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h
      have : (((i : ℕ) : ℝ) + 3 / 2) / T ≤ (((j : ℕ) : ℝ) + 1 / 2) / T :=
        div_le_div_of_nonneg_right (by linarith) hTpos.le
      linarith [hxi.2, hxj.1]
    · have h1 : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast h
      have : (((j : ℕ) : ℝ) + 3 / 2) / T ≤ (((i : ℕ) : ℝ) + 1 / 2) / T :=
        div_le_div_of_nonneg_right (by linarith) hTpos.le
      linarith [hxj.2, hxi.1]
  rw [cellUnion, integral_biUnion_finset S (s := fun j : Fin (T - 1) ↦ cellIoc T j) (fun j _ ↦ measurableSet_Ioc) hdisj
    (fun j _ ↦ hMi.mono_set (Ioc_subset_Icc_self.trans (hsubI j)))]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [cellIoc, ← intervalIntegral.integral_of_le (hle j)]
  have hint : IntervalIntegrable M volume (((j : ℝ) + 1 / 2) / T) (((j : ℝ) + 3 / 2) / T) :=
    (hMi.mono_set (by rw [uIcc_of_le (hle j)]; exact hsubI j)).intervalIntegrable
  have hm := intervalIntegral.integral_mono_on (hle j) intervalIntegrable_const hint
    (f := fun _ ↦ c j) (fun s hs ↦ hc j hj s (by rw [cellInt_eq_Icc hTpos]; exact hs))
  have hlen : ((j : ℝ) + 3 / 2) / T - ((j : ℝ) + 1 / 2) / T = 1 / T := by field_simp; ring
  rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at hm
  exact hm

/-- **Theorem `split`, the integral comparison** on `I = cellUnion T S` (order `K'`) and `I^c` (order `K`). -/
theorem split_integral_comparison {T : ℕ} (hT : 2 ≤ T) (S : Finset (Fin (T - 1))) (K K' : ℕ)
    (c c' : Fin (T - 1) → ℝ) (M M' : ℝ → ℝ) (hMi : IntegrableOn M (Icc 0 1))
    (hM'i : IntegrableOn M' (Icc 0 1))
    (hc : ∀ j ∉ S, ∀ s ∈ cellInt T j, c j ≤ M s) (hc' : ∀ j ∈ S, ∀ s ∈ cellInt T j, c' j ≤ M' s) :
    ∑ j, (if j ∈ S then c' j * (1 / (T : ℝ)) ^ (K' + 1) else c j * (1 / (T : ℝ)) ^ (K + 1)) ≤
      (1 / (T : ℝ)) ^ K * (∫ s in cellUnion T Sᶜ, M s) + (1 / (T : ℝ)) ^ K' * ∫ s in cellUnion T S, M' s := by
  have hTpos : (0 : ℝ) < T := lt_of_lt_of_le (by norm_num) (by exact_mod_cast hT : (2:ℝ) ≤ T)
  rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hfc : Finset.filter (fun j ↦ j ∉ S) Finset.univ = Sᶜ := by
    ext j; simp
  rw [hfc, ← Finset.sum_mul, ← Finset.sum_mul]
  have h1 := cell_sum_le_integral hT Sᶜ c M hMi (fun j hj ↦ hc j (Finset.mem_compl.mp hj))
  have h2 := cell_sum_le_integral hT S c' M' hM'i hc'
  have e1 : (∑ j ∈ Sᶜ, c j) * (1 / (T : ℝ)) ^ (K + 1) =
      (1 / (T : ℝ)) ^ K * ((1 / (T : ℝ)) * ∑ j ∈ Sᶜ, c j) := by ring
  have e2 : (∑ j ∈ S, c' j) * (1 / (T : ℝ)) ^ (K' + 1) =
      (1 / (T : ℝ)) ^ K' * ((1 / (T : ℝ)) * ∑ j ∈ S, c' j) := by ring
  rw [e1, e2, add_comm]
  have hp : ∀ k : ℕ, 0 ≤ (1 / (T : ℝ)) ^ k := fun k ↦ pow_nonneg (by positivity) k
  exact add_le_add (mul_le_mul_of_nonneg_left h1 (hp K)) (mul_le_mul_of_nonneg_left h2 (hp K'))

/-- **Theorem `split`, first display, with the monotone constant** `C_K = locConstMono K` (from `thm_split_evol` on
the grid values, `w_j ≤ widthGrid (widthIdx w_j)`, `b_j ≤ ⌈b_j⌉`). -/
theorem thm_split_evol_mono [NeZero d] (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hsm1 : ContDiffOn ℝ 1 H (Icc 0 1)) (T : ℕ) (hT : 2 ≤ T) (Kj : Fin (T - 1) → ℕ)
    (L : Fin (T - 1) → ℝ)
    (hL : ∀ j : Fin (T - 1), ∀ y ∈ cellInt T j, ‖derivWithin H (Icc 0 1) y‖ ≤ L j)
    (F Q : Fin (T - 1) → ℝ → 𝕄) (w b : Fin (T - 1) → ℝ)
    (hw : ∀ j, 1 ≤ Kj j → w j < 2 * π)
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
      ∑ j, (if 1 ≤ Kj j then locConstMono (Kj j) (w j) (b j) * (1 / (T : ℝ)) ^ (Kj j + 1)
        else L j / 4 * (1 / (T : ℝ))) := by
  have h := thm_split_evol H hH hsm1 T hT Kj L hL F Q (fun j ↦ widthGrid (widthIdx (w j)))
    (fun j ↦ (⌈b j⌉₊ : ℝ)) (fun j _ ↦ widthGrid_lt _) (fun j _ ↦ widthGrid_nonneg _)
    (fun j _ ↦ Nat.cast_nonneg _) hF
    (fun j hj s hs p q ↦ (hwidth j hj s hs p q).trans (le_widthGrid_widthIdx (hw j hj)))
    hsm (fun j hj m h1 h2 y hy ↦ (hb j hj m h1 h2 y hy).trans (Nat.le_ceil _)) hfold hFQ hQ Hc U hHc hU
  refine h.trans (Finset.sum_le_sum fun j _ ↦ ?_)
  split_ifs
  · exact mul_le_mul_of_nonneg_right (locConst_le_locConstMono _ _ _) (by positivity)
  · exact le_rfl

/-- **Theorem `split`, second display, integral form** (`K' ≥ 1`): `H` has a cut with fold `F` (`H = F + 2πQ`), the
cells `j ∈ S` (their union is `I = cellUnion T S`) use order `K'` and the others order `K ≥ K'`. If `W(s)` and `B(s)`
bound the width of `F` and `‖F^{(m)}‖`, `1 ≤ m ≤ K+1`, on `I(s) = [s - 1/T, s + 1/T] ∩ [0, 1]`, and `Bₙ` bounds
`‖Φₙ[F]‖` on the cells of `I` for `K' < n ≤ K`, then the product is within
`T^{-K} ∫_{I^c} C_K(W, B) + T^{-K'} ∫_I C_{K'}(W, B) + Σ_{j∈S} Σ_{n=K'+1}^K T^{-n} Bₙ` of the order-`K` evolution
(`|I| Σ_n T^{1-n} ‖Φₙ‖_I` in the draft, with `|I| = |S|/T`). -/
theorem thm_split_integral [NeZero d] (H F Q : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hsm1 : ContDiffOn ℝ 1 H (Icc 0 1)) (T : ℕ) (hT : 2 ≤ T) (S : Finset (Fin (T - 1)))
    (K K' : ℕ) (hK' : 1 ≤ K') (hKK : K' ≤ K)
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, (F s).IsHermitian)
    (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) F (Icc 0 1))
    (hcut : ∀ s ∈ Icc (0 : ℝ) 1, H s = F s + ((2 * π : ℝ) : ℂ) • Q s)
    (hFQ : ∀ s ∈ Icc (0 : ℝ) 1, Commute (F s) (Q s))
    (hQ : ∀ s ∈ Icc (0 : ℝ) 1, NormedSpace.exp ((2 * π * I : ℂ) • Q s) = 1)
    (W B : ℝ → ℝ) (hW : ∀ s ∈ Icc (0 : ℝ) 1, W s < 2 * π) (hW0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ W s)
    (hWw : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y (hy : y ∈ Icc (0 : ℝ) 1), |y - s| ≤ 1 / T → ∀ p q,
      |(hF y hy).eigenvalues p - (hF y hy).eigenvalues q| ≤ W s)
    (hBb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |y - s| ≤ 1 / T → ∀ m, 1 ≤ m → m ≤ K + 1 →
      ‖iteratedDerivWithin m F (Icc 0 1) y‖ ≤ B s)
    (hint : IntegrableOn (fun s ↦ locConstMono K (W s) (B s)) (Icc 0 1))
    (hint' : IntegrableOn (fun s ↦ locConstMono K' (W s) (B s)) (Icc 0 1))
    (Bn : ℕ → ℝ)
    (hBn : ∀ j ∈ S, ∀ n, K' < n → n ≤ K → ∀ s ∈ cellInt T j, ‖PhiOn (cellInt T j) F n s‖ ≤ Bn n)
    (Hc U GK V : ℝ → 𝕄)
    (hHc : ∀ j : Fin (T - 1), ∀ t ∈ Ico (((j : ℕ) : ℝ) + 1 / 2) (((j : ℕ) : ℝ) + 3 / 2),
      Hc t = corrGen F (PhiOn (cellInt T j) F) (if j ∈ S then K' else K) (1 / T) (t / T))
    (hGK : ∀ j : Fin (T - 1), ∀ t ∈ Ico (((j : ℕ) : ℝ) + 1 / 2) (((j : ℕ) : ℝ) + 3 / 2),
      GK t = corrGen F (PhiOn (cellInt T j) F) K (1 / T) (t / T))
    (hU : IsEvolution Hc U 0 T) (hV : IsEvolution GK V 0 T) :
    ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) -
        evol (H 1) (1 / 2) * (V ((T : ℝ) - 1 / 2) * star (V (1 / 2))) * evol (H 0) (1 / 2)‖ ≤
      (1 / (T : ℝ)) ^ K * (∫ s in cellUnion T Sᶜ, locConstMono K (W s) (B s)) +
        (1 / (T : ℝ)) ^ K' * (∫ s in cellUnion T S, locConstMono K' (W s) (B s)) +
        ∑ j ∈ S, ∑ n ∈ Finset.Ioc K' K, (1 / (T : ℝ)) ^ n * Bn n := by
  have hTpos : (0 : ℝ) < T := lt_of_lt_of_le (by norm_num) (by exact_mod_cast hT : (2:ℝ) ≤ T)
  set Kj : Fin (T - 1) → ℕ := fun j ↦ if j ∈ S then K' else K with hKjdef
  have hKj1 : ∀ j, 1 ≤ Kj j := fun j ↦ by simp only [hKjdef]; split_ifs <;> omega
  have hKjle : ∀ j, Kj j ≤ K := fun j ↦ by simp only [hKjdef]; split_ifs <;> omega
  have hsub : ∀ j : Fin (T - 1), cellInt T j ⊆ Icc (0 : ℝ) 1 := fun j ↦
    (cellInt_subset_Ioo hT j.isLt).trans Ioo_subset_Icc_self
  have hcellU : ∀ j : Fin (T - 1), UniqueDiffOn ℝ (cellInt T j) := fun j ↦ by
    rw [cellInt_eq_Icc hTpos]
    exact uniqueDiffOn_Icc (div_lt_div_of_pos_right (by linarith) hTpos)
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  obtain ⟨L0, hL0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hsm1.continuousOn_derivWithin hD le_rfl)
  -- cell infima of `W` and `B`
  have hmemc : ∀ j : Fin (T - 1), ∀ y ∈ cellInt T j, ∀ s ∈ cellInt T j, |y - s| ≤ 1 / T := by
    intro j y hy s hs
    rw [cellInt_eq_Icc hTpos] at hy hs
    have e : (((j : ℕ) : ℝ) + 3 / 2) / T - (((j : ℕ) : ℝ) + 1 / 2) / T = 1 / T := by field_simp; ring
    rw [abs_sub_le_iff]
    constructor <;> linarith [hy.1, hy.2, hs.1, hs.2]
  have hne : ∀ j : Fin (T - 1), (cellInt T j).Nonempty := fun j ↦
    ⟨_, by rw [cellInt_eq_Icc hTpos]; exact left_mem_Icc.mpr (div_le_div_of_nonneg_right (by linarith) hTpos.le)⟩
  have hB0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ B s := fun s hs ↦
    (norm_nonneg _).trans (hBb s hs s hs (by rw [sub_self, abs_zero]; positivity) 1 le_rfl (by omega))
  have hbddW : ∀ j : Fin (T - 1), BddBelow (W '' cellInt T j) := fun j ↦
    ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact hW0 s (hsub j hs)⟩
  have hbddB : ∀ j : Fin (T - 1), BddBelow (B '' cellInt T j) := fun j ↦
    ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact hB0 s (hsub j hs)⟩
  set wc : Fin (T - 1) → ℝ := fun j ↦ sInf (W '' cellInt T j) with hwcdef
  set bc : Fin (T - 1) → ℝ := fun j ↦ sInf (B '' cellInt T j) with hbcdef
  have hwc_le : ∀ j : Fin (T - 1), ∀ s ∈ cellInt T j, wc j ≤ W s := fun j s hs ↦
    csInf_le (hbddW j) ⟨s, hs, rfl⟩
  have hbc_le : ∀ j : Fin (T - 1), ∀ s ∈ cellInt T j, bc j ≤ B s := fun j s hs ↦
    csInf_le (hbddB j) ⟨s, hs, rfl⟩
  have hwc : ∀ j, wc j < 2 * π := fun j ↦ by
    obtain ⟨c, hc⟩ := hne j
    exact (hwc_le j c hc).trans_lt (hW c (hsub j hc))
  have hwidthc : ∀ (j : Fin (T - 1)) y (hy : y ∈ cellInt T j) p q,
      |(hF y (hsub j hy)).eigenvalues p - (hF y (hsub j hy)).eigenvalues q| ≤ wc j :=
    fun j y hy p q ↦ le_csInf ((hne j).image W) (by
      rintro _ ⟨s, hs, rfl⟩
      exact hWw s (hsub j hs) y (hsub j hy) (hmemc j y hy s hs) p q)
  have hb : ∀ j : Fin (T - 1), 1 ≤ Kj j → ∀ m, 1 ≤ m → m ≤ Kj j + 1 → ∀ y ∈ cellInt T j,
      ‖iteratedDerivWithin m F (cellInt T j) y‖ ≤ bc j := by
    intro j _ m h1 h2 y hy
    have hmK : m ≤ K + 1 := h2.trans (by have := hKjle j; omega)
    rw [iteratedDerivWithin_eq_of_subset_interior (hcellU j) hD (cellInt_subset_interior hT j.isLt)
      (hsm.of_le (by exact_mod_cast hmK)) hy]
    exact le_csInf ((hne j).image B) (by
      rintro _ ⟨s, hs, rfl⟩
      exact hBb s (hsub j hs) y (hsub j hy) (hmemc j y hy s hs) m h1 hmK)
  have hsmc : ∀ j : Fin (T - 1), 1 ≤ Kj j →
      ContDiffOn ℝ ((Kj j + 1 : ℕ) : WithTop ℕ∞) F (cellInt T j) := fun j _ ↦
    (hsm.of_le (by exact_mod_cast (show Kj j + 1 ≤ K + 1 by have := hKjle j; omega))).mono (hsub j)
  -- the first display with the monotone constant
  have hR := thm_split_evol_mono H hH hsm1 T hT Kj (fun _ ↦ L0)
    (fun j y hy ↦ by simpa using hL0 y (hsub j hy)) (fun _ ↦ F) (fun _ ↦ Q) wc bc
    (fun j _ ↦ hwc j) (fun j _ s hs ↦ hF s (hsub j hs))
    (fun j _ s hs p q ↦ hwidthc j s hs p q) hsmc hb
    (fun j _ ↦ hcut _ (cellSample_mem_Icc hT j)) (fun j _ ↦ hFQ _ (cellSample_mem_Icc hT j))
    (fun j _ ↦ hQ _ (cellSample_mem_Icc hT j)) Hc U
    (fun j t ht ↦ by rw [if_pos (hKj1 j)]; exact hHc j t ht) hU
  have hRe : ∑ j, (if 1 ≤ Kj j then locConstMono (Kj j) (wc j) (bc j) * (1 / (T : ℝ)) ^ (Kj j + 1)
        else L0 / 4 * (1 / (T : ℝ))) =
      ∑ j, (if j ∈ S then locConstMono K' (wc j) (bc j) * (1 / (T : ℝ)) ^ (K' + 1)
        else locConstMono K (wc j) (bc j) * (1 / (T : ℝ)) ^ (K + 1)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [if_pos (hKj1 j)]
    by_cases h : j ∈ S <;> simp [hKjdef, h]
  have hI := split_integral_comparison hT S K K' (fun j ↦ locConstMono K (wc j) (bc j))
    (fun j ↦ locConstMono K' (wc j) (bc j)) _ _ hint hint'
    (fun j _ s hs ↦ locConstMono_mono K (hwc_le j s hs) (hW s (hsub j hs)) (hbc_le j s hs))
    (fun j _ s hs ↦ locConstMono_mono K' (hwc_le j s hs) (hW s (hsub j hs)) (hbc_le j s hs))
  -- the order-lowering cost
  have hu : ∀ j : Fin (T - 1), ∀ s ∈ cellInt T j, IsUnit (cellAvgL (F s)) := fun j s hs ↦
    isUnit_cellAvgL_of_hermitian (hF s (hsub j hs)) (hW s (hsub j hs))
      (hWw s (hsub j hs) s (hsub j hs) (by rw [sub_self, abs_zero]; positivity))
  have hS := split_compare_orders hT K Kj hKjle (fun _ ↦ F) (fun j ↦ PhiOn (cellInt T j) F) (fun _ n ↦ Bn n)
    (fun j ↦ hsm.continuousOn.mono (hsub j))
    (fun j n _ hn ↦ (contDiffOn_PhiOn_finite_of_isUnit (hcellU j) F (hu j) (K + 1) (hsm.mono (hsub j)) n
      (by omega)).continuousOn)
    (fun j n hn1 hn2 s hs ↦ by
      by_cases h : j ∈ S
      · exact hBn j h n (by simpa [hKjdef, h] using hn1) hn2 s hs
      · exfalso; simp [hKjdef, h] at hn1; omega)
    hHc hGK hU hV
  have hSe : ∑ j, ∑ n ∈ Finset.Ioc (Kj j) K, (1 / (T : ℝ)) ^ n * Bn n =
      ∑ j ∈ S, ∑ n ∈ Finset.Ioc K' K, (1 / (T : ℝ)) ^ n * Bn n := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ S), ∑ n ∈ Finset.Ioc (Kj j) K,
        (1 / (T : ℝ)) ^ n * Bn n = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have h : j ∉ S := (Finset.mem_filter.mp hj).2
        simp [hKjdef, h]
    rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [hKjdef, hj]
  have h2 := thm_split_second H hH U V _ _ (hR.trans (le_of_eq hRe)) (hS.trans (le_of_eq hSe))
  exact h2.trans (by linarith [hI])

end RoundedClocksExt
