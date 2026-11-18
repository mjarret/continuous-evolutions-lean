/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersLocalCell
public import RoundedClocksExt.AllOrdersQuantThmAllFinite

/-!
# Localized constants (resonance.tex, Theorem `L1`, sum form)

* `iteratedDerivWithin_eq_of_subset_interior`: for `f ∈ C^k(J)` and `I ⊆ interior J` (both with unique
  differentiability), the `k`-th derivatives of `f` within `I` and within `J` agree on `I`.
* `PhiOn_eqOn_of_subset_interior`: jet locality of the corrections in the finite class. For
  `H ∈ C^N(J)` with `S(ad_H)` invertible on `J` and `I ⊆ interior J`, the corrections built from `H`
  on `I` agree on `I` with those built on `J`, `Φₙ[H; I] = Φₙ[H; J]` for `n ≤ N`. This is the first
  step of the proof of Theorem `L1` ("`Φₙ` built on `[0,1]` agrees on `I_j` with `Φₙ` built on `I_j`").
* `cellInt_subset_Ioo`: every cell `I_j = [(j+1)/T ∓ 1/(2T)]`, `j < T - 1`, lies in `(0, 1)`.
* `thm_L1_sum`, `thm_L1_sum_halfstep`: **Theorem `L1`, first inequality.** For `H ∈ C^{K+1}([0,1])`
  Hermitian of width `≤ w < 2π`, with cell-wise bounds `w_j < 2π` on the width and `b_j` on
  `‖H^{(m)}‖`, `1 ≤ m ≤ K+1`, on the cell `I_j`, and every evolution `Ũ_K` of `t ↦ K̃_K(t/T)`:
  `‖∏ e^{-iH(j/T)} - Ũ_K(T-1/2) Ũ_K(1/2)⁻¹‖ ≤ T^{-K-1} Σ_j C_K(w_j, b_j)` with `C_K = locConst K`
  the constant of Lemma `loc`; and the same with the end factors of the rounded clock.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- Derivatives within a smaller set at points of the interior of the larger one agree. -/
theorem iteratedDerivWithin_eq_of_subset_interior {I J : Set ℝ} (hI : UniqueDiffOn ℝ I)
    (hJ : UniqueDiffOn ℝ J) (hIJ : I ⊆ interior J) {f : ℝ → 𝕄} {k : ℕ}
    (hf : ContDiffOn ℝ (k : WithTop ℕ∞) f J) {x : ℝ} (hx : x ∈ I) :
    iteratedDerivWithin k f I x = iteratedDerivWithin k f J x := by
  have hfx : ContDiffAt ℝ (k : WithTop ℕ∞) f x :=
    hf.contDiffAt (mem_interior_iff_mem_nhds.mp (hIJ hx))
  rw [iteratedDerivWithin_eq_iteratedDeriv hI hfx hx,
    iteratedDerivWithin_eq_iteratedDeriv hJ hfx (interior_subset (hIJ hx))]

/-- **Jet locality of the corrections, finite class.** For `H ∈ C^N(J)` with `S(ad_H)` invertible on
`J`, and `I ⊆ interior J`, the corrections built from `H` on `I` are those built on `J`, on `I`,
for `n ≤ N`. -/
theorem PhiOn_eqOn_of_subset_interior {I J : Set ℝ} (hI : UniqueDiffOn ℝ I) (hJ : UniqueDiffOn ℝ J)
    (hIJ : I ⊆ interior J) (H : ℝ → 𝕄) (hu : ∀ s ∈ J, IsUnit (cellAvgL (H s))) (N : ℕ)
    (hsm : ContDiffOn ℝ (N : WithTop ℕ∞) H J) :
    ∀ n, n ≤ N → EqOn (PhiOn I H n) (PhiOn J H n) I := by
  have hreg := contDiffOn_PhiOn_finite_of_isUnit hJ H hu N hsm
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hnN x hx
    cases n with
    | zero => rw [PhiOn_zero, PhiOn_zero]
    | succ n =>
      have hjet : jetOn I H (truncPhiOn I H (n + 1)) (n + 2) x =
          jetOn J H (truncPhiOn J H (n + 1)) (n + 2) x := by
        funext l k
        unfold jetOn
        by_cases hlk : (l : ℕ) + (k : ℕ) < n + 2
        · rw [if_pos hlk, if_pos hlk]
          by_cases hl0 : (l : ℕ) = 0
          · rw [if_pos hl0, if_pos hl0]
            exact iteratedDerivWithin_eq_of_subset_interior hI hJ hIJ
              (hsm.of_le (natCast_le_natCast (by omega))) hx
          · rw [if_neg hl0, if_neg hl0]
            by_cases hln : (l : ℕ) < n + 1
            · simp only [truncPhiOn, if_pos hln]
              rw [iteratedDerivWithin_congr (n := (k : ℕ)) (ih l (by omega) (by omega)) hx]
              exact iteratedDerivWithin_eq_of_subset_interior hI hJ hIJ
                ((hreg l (by omega)).of_le (natCast_le_natCast (by omega))) hx
            · simp only [truncPhiOn, if_neg hln]
              show iteratedDerivWithin (k : ℕ) (fun _ ↦ (0 : 𝕄)) I x =
                iteratedDerivWithin (k : ℕ) (fun _ ↦ (0 : 𝕄)) J x
              rw [iteratedDerivWithin_const, iteratedDerivWithin_const]
        · rw [if_neg hlk, if_neg hlk]
      rw [PhiOn_succ, PhiOn_succ, cellCoeffOn, cellCoeffOn,
        dysonOn_eq_jet H _ (N := n + 2) (by omega) x (1 / 2),
        dysonOn_eq_jet H _ (N := n + 2) (by omega) x (1 / 2), hjet]

/-- The corrected generators built on `I` and on `J` agree on `I`. -/
theorem corrGen_eqOn_of_subset_interior {I J : Set ℝ} (hI : UniqueDiffOn ℝ I)
    (hJ : UniqueDiffOn ℝ J) (hIJ : I ⊆ interior J) (H : ℝ → 𝕄)
    (hu : ∀ s ∈ J, IsUnit (cellAvgL (H s))) (K : ℕ)
    (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H J) (ε : ℝ) :
    EqOn (corrGen H (PhiOn I H) K ε) (corrGen H (PhiOn J H) K ε) I := by
  intro x hx
  unfold corrGen
  congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Finset.mem_Icc] at hn
  rw [PhiOn_eqOn_of_subset_interior hI hJ hIJ H hu (K + 1) hsm n (by omega) hx]

theorem cellInt_subset_Ioo {T : ℕ} (hT : 2 ≤ T) {j : ℕ} (hj : j < T - 1) :
    cellInt T j ⊆ Ioo 0 1 := by
  intro x hx
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by linarith
  have hj' : (j : ℝ) + 1 ≤ (T : ℝ) - 1 := by
    have h2 : ((j + 1 : ℕ) : ℝ) ≤ ((T - 1 : ℕ) : ℝ) := by exact_mod_cast hj
    rw [Nat.cast_sub (by omega), Nat.cast_one] at h2
    push_cast at h2
    linarith
  unfold cellInt cellSample at hx
  push_cast at hx
  have e1 : ((j : ℝ) + 1) / T - 1 / (2 * T) = (2 * j + 1) / (2 * T) := by field_simp; ring
  have e2 : ((j : ℝ) + 1) / T + 1 / (2 * T) = (2 * j + 3) / (2 * T) := by field_simp; ring
  rw [e1, e2] at hx
  have h2T : (0 : ℝ) < 2 * T := by positivity
  constructor
  · exact lt_of_lt_of_le (div_pos (by positivity) h2T) hx.1
  · refine lt_of_le_of_lt hx.2 ?_
    rw [div_lt_one h2T]
    linarith

theorem uniqueDiffOn_cellInt {T : ℕ} (hT : 2 ≤ T) (j : ℕ) : UniqueDiffOn ℝ (cellInt T j) := by
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by linarith
  unfold cellInt
  exact uniqueDiffOn_Icc (by have : (0 : ℝ) < 1 / (2 * T) := by positivity
                             linarith)

theorem cellInt_subset_interior {T : ℕ} (hT : 2 ≤ T) {j : ℕ} (hj : j < T - 1) :
    cellInt T j ⊆ interior (Icc (0 : ℝ) 1) := by
  rw [interior_Icc]; exact cellInt_subset_Ioo hT hj

/-- **Theorem `L1` of resonance.tex, first inequality.** Let `H ∈ C^{K+1}([0,1])` be Hermitian of width
`≤ w < 2π`, and on each cell `I_j` let `w_j < 2π` bound the width and `b_j` bound `‖H^{(m)}‖`,
`1 ≤ m ≤ K+1`. Then for every `T ≥ 2` and every evolution `Ũ_K` of `t ↦ K̃_K(t/T)` (corrections built
on `[0,1]`):
`‖∏_{j=1}^{T-1} e^{-iH(j/T)} - Ũ_K(T-1/2) Ũ_K(1/2)⁻¹‖ ≤ T^{-K-1} Σ_j C_K(w_j, b_j)`,
where `C_K = locConst K` is the constant of Lemma `loc`, which depends only on `K`, `w_j` and `b_j`
(not on `d`, `H`, `T`, `j`). -/
theorem thm_L1_sum [NeZero d] (K : ℕ) (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1)) (T : ℕ) (hT : 2 ≤ T)
    (wc bc : Fin (T - 1) → ℝ) (hwc : ∀ j, wc j < 2 * π) (hwc0 : ∀ j, 0 ≤ wc j) (hbc0 : ∀ j, 0 ≤ bc j)
    (hwidthc : ∀ (j : Fin (T - 1)) s (hs : s ∈ cellInt T j) p q,
      |(hH s (Ioo_subset_Icc_self (cellInt_subset_Ioo hT j.isLt hs))).eigenvalues p -
        (hH s (Ioo_subset_Icc_self (cellInt_subset_Ioo hT j.isLt hs))).eigenvalues q| ≤ wc j)
    (hbc : ∀ (j : Fin (T - 1)) m, 1 ≤ m → m ≤ K + 1 → ∀ y ∈ cellInt T j,
      ‖iteratedDerivWithin m H (Icc 0 1) y‖ ≤ bc j)
    (U : ℝ → 𝕄) (hU : IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T) :
    ‖orderedProd (T - 1) (fun j ↦ evol (H (cellSample T j)) 1) -
        U ((T : ℝ) - 1 / 2) * star (U (1 / 2))‖ ≤
      (1 / (T : ℝ)) ^ (K + 1) * ∑ j, locConst K (wc j) (bc j) := by
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by linarith
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s)) := fun s hs ↦
    isUnit_cellAvgL_of_hermitian (hH s hs) hw (hwidth s hs)
  have hsub : ∀ j : Fin (T - 1), cellInt T j ⊆ Icc (0 : ℝ) 1 := fun j ↦
    (cellInt_subset_Ioo hT j.isLt).trans Ioo_subset_Icc_self
  set G : ℝ → 𝕄 := fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T) with hGdef
  have hmaps : MapsTo (fun t : ℝ ↦ t / T) (Icc 0 T) (Icc 0 1) := fun t ht ↦
    ⟨div_nonneg ht.1 hTpos.le, (div_le_one hTpos).mpr ht.2⟩
  have hGherm : ∀ t ∈ Icc (0 : ℝ) T, (G t).IsHermitian := fun t ht ↦
    corrGen_isHermitian_on hH (PhiOn_isHermitian H hH hw hwidth) K _ (hmaps ht)
  have hGc : ContinuousOn G (Icc 0 T) :=
    (continuousOn_corrGen_finite hsm.continuousOn K
      (fun n hn ↦ (contDiffOn_PhiOn_Icc_finite H hH hw hwidth K hsm n hn).continuousOn) _).comp
      (continuous_id.div_const _).continuousOn hmaps
  have hcell : ∀ j : Fin (T - 1), ((j : ℕ) : ℝ) + 3 / 2 ≤ T := by
    intro j
    have h2 : ((j : ℕ) : ℝ) + 1 ≤ ((T - 1 : ℕ) : ℝ) := by exact_mod_cast j.isLt
    rw [Nat.cast_sub (by omega), Nat.cast_one] at h2
    linarith
  have hcellin : ∀ j : Fin (T - 1), ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      cellSample T j + (1 / T) * τ ∈ cellInt T j := by
    intro j τ hτ
    unfold cellInt
    have e : (1 / (T : ℝ)) * τ = τ / T := by ring
    have e2 : (1 : ℝ) / (2 * T) = (1 / 2) / T := by field_simp
    rw [e, e2]
    constructor
    · have : (-1 / 2) / (T : ℝ) ≤ τ / T := div_le_div_of_nonneg_right hτ.1.le hTpos.le
      have e3 : (-1 / 2) / (T : ℝ) = -((1 / 2) / T) := by ring
      linarith
    · have : τ / (T : ℝ) ≤ (1 / 2) / T := div_le_div_of_nonneg_right hτ.2.le hTpos.le
      linarith
  have h := prop_switch K H T hT (fun _ ↦ H) (fun _ _ ↦ 0) wc bc hwc hwc0 hbc0
    (fun j s hs ↦ hH s (hsub j hs)) hwidthc (fun j ↦ hsm.mono (hsub j))
    (fun j m hm1 hm2 y hy ↦ by
      rw [iteratedDerivWithin_eq_of_subset_interior (uniqueDiffOn_cellInt hT j) hD
        (cellInt_subset_interior hT j.isLt) (hsm.of_le (natCast_le_natCast hm2)) hy]
      exact hbc j m hm1 hm2 y hy)
    (fun j ↦ by simp) (fun j ↦ Commute.zero_right _) (fun j ↦ by simp)
    (fun j : Fin (T - 1) ↦ cellOf U j) (fun j ↦ continuousOn_cellOf hU (hcell j))
    (fun j ↦ cellOf_start hU ⟨by positivity, by linarith [hcell j]⟩)
    (fun j τ hτ ↦ by
      have := cellOf_hasDerivAt hTpos hGherm hGc hU (hcell j) τ hτ
      rw [corrGen_eqOn_of_subset_interior (uniqueDiffOn_cellInt hT j) hD
        (cellInt_subset_interior hT j.isLt) H hu K hsm (1 / T) (hcellin j τ hτ)]
      convert this using 3
      simp only [hGdef, cellSample]
      congr 1
      push_cast
      field_simp)
  rw [orderedProd_cellOf hU (T - 1) (by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith), Nat.cast_sub (by omega),
    Nat.cast_one, norm_sub_rev, show (T : ℝ) - 1 + 1 / 2 = T - 1 / 2 by ring] at h
  exact h

/-- **Theorem `L1` of resonance.tex, first inequality, rounded-clock form:**
`‖V(T) - e^{-iH(1)/2} Ũ_K(T-1/2 ← 1/2) e^{-iH(0)/2}‖ ≤ T^{-K-1} Σ_j C_K(w_j, b_j)` with
`V(T) = e^{-iH(1)/2} e^{-iH((T-1)/T)} ⋯ e^{-iH(0)} e^{iH(0)/2}`. -/
theorem thm_L1_sum_halfstep [NeZero d] (K : ℕ) (H : ℝ → 𝕄)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1)) (T : ℕ) (hT : 2 ≤ T)
    (wc bc : Fin (T - 1) → ℝ) (hwc : ∀ j, wc j < 2 * π) (hwc0 : ∀ j, 0 ≤ wc j) (hbc0 : ∀ j, 0 ≤ bc j)
    (hwidthc : ∀ (j : Fin (T - 1)) s (hs : s ∈ cellInt T j) p q,
      |(hH s (Ioo_subset_Icc_self (cellInt_subset_Ioo hT j.isLt hs))).eigenvalues p -
        (hH s (Ioo_subset_Icc_self (cellInt_subset_Ioo hT j.isLt hs))).eigenvalues q| ≤ wc j)
    (hbc : ∀ (j : Fin (T - 1)) m, 1 ≤ m → m ≤ K + 1 → ∀ y ∈ cellInt T j,
      ‖iteratedDerivWithin m H (Icc 0 1) y‖ ≤ bc j)
    (U : ℝ → 𝕄) (hU : IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T) :
    ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) -
        evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U (1 / 2))) * evol (H 0) (1 / 2)‖ ≤
      (1 / (T : ℝ)) ^ (K + 1) * ∑ j, locConst K (wc j) (bc j) := by
  have h := thm_L1_sum K H hH hw hwidth hsm T hT wc bc hwc hwc0 hbc0 hwidthc hbc U hU
  have hH1 : (H 1).IsHermitian := hH 1 (by norm_num)
  have hH0 : (H 0).IsHermitian := hH 0 (by norm_num)
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  rw [unitProduct_eq_orderedProd]
  have e0 : evol (H 0) 1 * evol (H 0) (-(1 / 2)) = evol (H 0) (1 / 2) := by
    rw [← evol_add]; norm_num
  have hexpr : evol (H 1) (1 / 2) *
        (orderedProd T' (fun j ↦ evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / (T' + 1 : ℕ))) 1) *
          evol (H 0) 1) * evol (H 0) (-(1 / 2)) -
      evol (H 1) (1 / 2) * (U (((T' + 1 : ℕ) : ℝ) - 1 / 2) * star (U (1 / 2))) *
        evol (H 0) (1 / 2) =
      evol (H 1) (1 / 2) *
        (orderedProd T' (fun j ↦ evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / (T' + 1 : ℕ))) 1) -
          U (((T' + 1 : ℕ) : ℝ) - 1 / 2) * star (U (1 / 2))) * evol (H 0) (1 / 2) := by
    rw [mul_sub, sub_mul]
    congr 1
    simp only [mul_assoc, e0]
  rw [hexpr, norm_evol_mul_mul_evol hH1 hH0]
  exact h

end RoundedClocksExt
