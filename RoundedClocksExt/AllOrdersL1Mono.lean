/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersL1

/-!
# A monotone constant for Theorem `L1` (resonance.tex)

`locConst K w b` is a choice function, not monotone. `locConstMono K w b` sums `locConst` over the grid
`w_i = 2π(1 - 1/(i+1)) ∈ [0, 2π)`, `i ≤ widthIdx w` (the first grid point `≥ w`), and `k ≤ ⌈b⌉`. It is monotone in both
arguments (`locConstMono_mono`), and it is a valid constant of Lemma `loc`, since the class of width `≤ w` and
derivatives `≤ b` lies in that of `(w_{widthIdx w}, ⌈b⌉)` (`thm_L1_sum_mono`, `thm_L1_sum_halfstep_mono`). The proof of
the integral form of Theorem `L1` uses this monotonicity.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The width grid `w_i = 2π(1 - 1/(i+1))`. -/
def widthGrid (i : ℕ) : ℝ := 2 * π * (1 - 1 / ((i : ℝ) + 1))

/-- The index of the first grid point `≥ w`, for `w ∈ [0, 2π)`. -/
def widthIdx (w : ℝ) : ℕ := ⌈1 / (1 - w / (2 * π))⌉₊ - 1

theorem widthGrid_lt (i : ℕ) : widthGrid i < 2 * π := by
  have : 0 < 1 / ((i : ℝ) + 1) := by positivity
  unfold widthGrid
  nlinarith [Real.pi_pos]

theorem widthGrid_nonneg (i : ℕ) : 0 ≤ widthGrid i := by
  have h1 : 1 / ((i : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
  unfold widthGrid
  have := Real.pi_pos
  have : 0 ≤ 1 - 1 / ((i : ℝ) + 1) := by linarith
  positivity

theorem le_widthGrid_widthIdx {w : ℝ} (hw : w < 2 * π) : w ≤ widthGrid (widthIdx w) := by
  have hπ := Real.pi_pos
  have ha : 0 < 1 - w / (2 * π) := by
    have : w / (2 * π) < 1 := (div_lt_one (by positivity)).mpr hw
    linarith
  have ht : 0 < 1 / (1 - w / (2 * π)) := by positivity
  have hceil : 1 ≤ ⌈1 / (1 - w / (2 * π))⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr ht).ne'
  have hidx : ((widthIdx w : ℕ) : ℝ) + 1 = (⌈1 / (1 - w / (2 * π))⌉₊ : ℝ) := by
    unfold widthIdx
    rw [Nat.cast_sub hceil, Nat.cast_one]; ring
  have hle : 1 / (1 - w / (2 * π)) ≤ ((widthIdx w : ℕ) : ℝ) + 1 := by rw [hidx]; exact Nat.le_ceil _
  have hinv : 1 / (((widthIdx w : ℕ) : ℝ) + 1) ≤ 1 - w / (2 * π) := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ ha] at hle
    linarith
  have h2 : 2 * π * (1 - w / (2 * π)) = 2 * π - w := by field_simp
  have h3 := mul_le_mul_of_nonneg_left hinv (by positivity : (0:ℝ) ≤ 2 * π)
  unfold widthGrid
  rw [h2] at h3
  linarith [show 2 * π * (1 - 1 / (((widthIdx w : ℕ) : ℝ) + 1)) =
    2 * π - 2 * π * (1 / (((widthIdx w : ℕ) : ℝ) + 1)) by ring]

theorem widthIdx_mono {w w' : ℝ} (h : w ≤ w') (hw' : w' < 2 * π) : widthIdx w ≤ widthIdx w' := by
  have hπ := Real.pi_pos
  have ha' : 0 < 1 - w' / (2 * π) := by
    have : w' / (2 * π) < 1 := (div_lt_one (by positivity)).mpr hw'
    linarith
  have hle : 1 - w' / (2 * π) ≤ 1 - w / (2 * π) := by
    have : w / (2 * π) ≤ w' / (2 * π) := div_le_div_of_nonneg_right h (by positivity)
    linarith
  unfold widthIdx
  exact Nat.sub_le_sub_right (Nat.ceil_mono (one_div_le_one_div_of_le ha' hle)) 1

/-- **The monotone constant of Lemma `loc`.** -/
def locConstMono (K : ℕ) (w b : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (widthIdx w + 1), ∑ k ∈ Finset.range (⌈b⌉₊ + 1), locConst K (widthGrid i) (k : ℝ)

theorem locConstMono_nonneg (K : ℕ) (w b : ℝ) : 0 ≤ locConstMono K w b :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ locConst_nonneg _ _ _

theorem locConstMono_mono (K : ℕ) {w w' b b' : ℝ} (hw : w ≤ w') (hw' : w' < 2 * π)
    (hb : b ≤ b') : locConstMono K w b ≤ locConstMono K w' b' := by
  unfold locConstMono
  calc ∑ i ∈ Finset.range (widthIdx w + 1), ∑ k ∈ Finset.range (⌈b⌉₊ + 1), locConst K (widthGrid i) (k : ℝ)
      ≤ ∑ i ∈ Finset.range (widthIdx w' + 1), ∑ k ∈ Finset.range (⌈b⌉₊ + 1),
          locConst K (widthGrid i) (k : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.mpr (Nat.add_le_add_right (widthIdx_mono hw hw') 1))
          fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ locConst_nonneg _ _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.mpr (Nat.add_le_add_right (Nat.ceil_mono hb) 1))
          fun _ _ _ ↦ locConst_nonneg _ _ _

theorem locConst_le_locConstMono (K : ℕ) (w b : ℝ) :
    locConst K (widthGrid (widthIdx w)) (⌈b⌉₊ : ℝ) ≤ locConstMono K w b := by
  unfold locConstMono
  refine le_trans ?_ (Finset.single_le_sum (f := fun i ↦ ∑ k ∈ Finset.range (⌈b⌉₊ + 1),
    locConst K (widthGrid i) (k : ℝ)) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ locConst_nonneg _ _ _)
    (Finset.self_mem_range_succ (widthIdx w)))
  exact Finset.single_le_sum (f := fun k : ℕ ↦ locConst K (widthGrid (widthIdx w)) (k : ℝ))
    (fun _ _ ↦ locConst_nonneg _ _ _) (Finset.self_mem_range_succ _)

/-- **Theorem `L1`, first inequality, with the monotone constant** `C_K = locConstMono K`. -/
theorem thm_L1_sum_mono [NeZero d] (K : ℕ) (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1)) (T : ℕ) (hT : 2 ≤ T)
    (wc bc : Fin (T - 1) → ℝ) (hwc : ∀ j, wc j < 2 * π)
    (hwidthc : ∀ (j : Fin (T - 1)) s (hs : s ∈ cellInt T j) p q,
      |(hH s (Ioo_subset_Icc_self (cellInt_subset_Ioo hT j.isLt hs))).eigenvalues p -
        (hH s (Ioo_subset_Icc_self (cellInt_subset_Ioo hT j.isLt hs))).eigenvalues q| ≤ wc j)
    (hbc : ∀ (j : Fin (T - 1)) m, 1 ≤ m → m ≤ K + 1 → ∀ y ∈ cellInt T j,
      ‖iteratedDerivWithin m H (Icc 0 1) y‖ ≤ bc j)
    (U : ℝ → 𝕄) (hU : IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T) :
    ‖orderedProd (T - 1) (fun j ↦ evol (H (cellSample T j)) 1) -
        U ((T : ℝ) - 1 / 2) * star (U (1 / 2))‖ ≤
      (1 / (T : ℝ)) ^ (K + 1) * ∑ j, locConstMono K (wc j) (bc j) := by
  have h := thm_L1_sum K H hH hw hwidth hsm T hT (fun j ↦ widthGrid (widthIdx (wc j)))
    (fun j ↦ (⌈bc j⌉₊ : ℝ)) (fun j ↦ widthGrid_lt _) (fun j ↦ widthGrid_nonneg _) (fun j ↦ Nat.cast_nonneg _)
    (fun j s hs p q ↦ (hwidthc j s hs p q).trans (le_widthGrid_widthIdx (hwc j)))
    (fun j m h1 h2 y hy ↦ (hbc j m h1 h2 y hy).trans (Nat.le_ceil _)) U hU
  exact h.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ ↦ locConst_le_locConstMono K (wc j) (bc j)) (by positivity))

/-- **Theorem `L1`, first inequality, rounded-clock form, with the monotone constant.** -/
theorem thm_L1_sum_halfstep_mono [NeZero d] (K : ℕ) (H : ℝ → 𝕄)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1)) (T : ℕ) (hT : 2 ≤ T)
    (wc bc : Fin (T - 1) → ℝ) (hwc : ∀ j, wc j < 2 * π)
    (hwidthc : ∀ (j : Fin (T - 1)) s (hs : s ∈ cellInt T j) p q,
      |(hH s (Ioo_subset_Icc_self (cellInt_subset_Ioo hT j.isLt hs))).eigenvalues p -
        (hH s (Ioo_subset_Icc_self (cellInt_subset_Ioo hT j.isLt hs))).eigenvalues q| ≤ wc j)
    (hbc : ∀ (j : Fin (T - 1)) m, 1 ≤ m → m ≤ K + 1 → ∀ y ∈ cellInt T j,
      ‖iteratedDerivWithin m H (Icc 0 1) y‖ ≤ bc j)
    (U : ℝ → 𝕄) (hU : IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T) :
    ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) -
        evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U (1 / 2))) * evol (H 0) (1 / 2)‖ ≤
      (1 / (T : ℝ)) ^ (K + 1) * ∑ j, locConstMono K (wc j) (bc j) := by
  have h := thm_L1_sum_halfstep K H hH hw hwidth hsm T hT (fun j ↦ widthGrid (widthIdx (wc j)))
    (fun j ↦ (⌈bc j⌉₊ : ℝ)) (fun j ↦ widthGrid_lt _) (fun j ↦ widthGrid_nonneg _) (fun j ↦ Nat.cast_nonneg _)
    (fun j s hs p q ↦ (hwidthc j s hs p q).trans (le_widthGrid_widthIdx (hwc j)))
    (fun j m h1 h2 y hy ↦ (hbc j m h1 h2 y hy).trans (Nat.le_ceil _)) U hU
  exact h.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ ↦ locConst_le_locConstMono K (wc j) (bc j)) (by positivity))

/-- **Theorem `L1`, the integral form** (second inequality of resonance.tex): if `W(s)` bounds the width and `B(s)` the
derivatives `‖H^{(m)}‖`, `1 ≤ m ≤ K+1`, on `I(s) = [s - 1/T, s + 1/T] ∩ [0, 1]` (for instance the suprema there), with
`0 ≤ W < 2π` and `s ↦ C_K(W(s), B(s))` integrable, then
`‖∏_j e^{-iH(j/T)} - Ũ_K(T-1/2) Ũ_K(1/2)⁻¹‖ ≤ T^{-K} ∫₀¹ C_K(W(s), B(s)) ds` with `C_K = locConstMono K`. -/
theorem thm_L1_integral [NeZero d] (K : ℕ) (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1)) (T : ℕ) (hT : 2 ≤ T) (W B : ℝ → ℝ)
    (hW : ∀ s ∈ Icc (0 : ℝ) 1, W s < 2 * π) (hW0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ W s)
    (hWw : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y (hy : y ∈ Icc (0 : ℝ) 1), |y - s| ≤ 1 / T → ∀ p q,
      |(hH y hy).eigenvalues p - (hH y hy).eigenvalues q| ≤ W s)
    (hBb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |y - s| ≤ 1 / T → ∀ m, 1 ≤ m → m ≤ K + 1 →
      ‖iteratedDerivWithin m H (Icc 0 1) y‖ ≤ B s)
    (hint : IntervalIntegrable (fun s ↦ locConstMono K (W s) (B s)) volume 0 1)
    (U : ℝ → 𝕄) (hU : IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T) :
    ‖orderedProd (T - 1) (fun j ↦ evol (H (cellSample T j)) 1) -
        U ((T : ℝ) - 1 / 2) * star (U (1 / 2))‖ ≤
      (1 / (T : ℝ)) ^ K * ∫ s in (0:ℝ)..1, locConstMono K (W s) (B s) := by
  have hTpos : (0 : ℝ) < T := lt_of_lt_of_le (by norm_num) (by exact_mod_cast hT : (2:ℝ) ≤ T)
  have hsub : ∀ j : Fin (T - 1), cellInt T j ⊆ Icc (0 : ℝ) 1 := fun j ↦
    (cellInt_subset_Ioo hT j.isLt).trans Ioo_subset_Icc_self
  -- the cell `I_j = [a_j, a_{j+1}]`, `a_k = (k + 1/2)/T`
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, a = fun k : ℕ ↦ ((k : ℝ) + 1 / 2) / T := ⟨_, rfl⟩
  have hcell : ∀ j : ℕ, cellInt T j = Icc (a j) (a (j + 1)) := by
    intro j
    rw [ha]
    simp only [cellInt, cellSample]
    congr 1 <;> (push_cast; field_simp; try ring)
  have ha_le : ∀ k, a k ≤ a (k + 1) := fun k ↦ by
    rw [ha]; push_cast; exact div_le_div_of_nonneg_right (by linarith) hTpos.le
  have hmemc : ∀ j : Fin (T - 1), ∀ y ∈ cellInt T j, ∀ s ∈ cellInt T j, |y - s| ≤ 1 / T := by
    intro j y hy s hs
    rw [hcell] at hy hs
    have e : a ((j : ℕ) + 1) - a j = 1 / T := by rw [ha]; push_cast; field_simp; ring
    rw [abs_sub_le_iff]
    constructor <;> linarith [hy.1, hy.2, hs.1, hs.2]
  have hne : ∀ j : Fin (T - 1), (cellInt T j).Nonempty := fun j ↦
    ⟨a j, by rw [hcell]; exact ⟨le_rfl, ha_le j⟩⟩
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
      |(hH y (Ioo_subset_Icc_self (cellInt_subset_Ioo hT j.isLt hy))).eigenvalues p -
        (hH y (Ioo_subset_Icc_self (cellInt_subset_Ioo hT j.isLt hy))).eigenvalues q| ≤ wc j :=
    fun j y hy p q ↦ le_csInf ((hne j).image W) (by
      rintro _ ⟨s, hs, rfl⟩
      exact hWw s (hsub j hs) y (hsub j hy) (hmemc j y hy s hs) p q)
  have hbc : ∀ (j : Fin (T - 1)) m, 1 ≤ m → m ≤ K + 1 → ∀ y ∈ cellInt T j,
      ‖iteratedDerivWithin m H (Icc 0 1) y‖ ≤ bc j :=
    fun j m h1 h2 y hy ↦ le_csInf ((hne j).image B) (by
      rintro _ ⟨s, hs, rfl⟩
      exact hBb s (hsub j hs) y (hsub j hy) (hmemc j y hy s hs) m h1 h2)
  have h := thm_L1_sum_mono K H hH hw hwidth hsm T hT wc bc hwc hwidthc hbc U hU
  refine h.trans ?_
  -- the sum against the integral
  set M : ℝ → ℝ := fun s ↦ locConstMono K (W s) (B s) with hMdef
  have hsubI : ∀ k, k < T - 1 → Icc (a k) (a (k + 1)) ⊆ Icc (0 : ℝ) 1 := fun k hk ↦ by
    rw [← hcell k]; exact hsub ⟨k, hk⟩
  have hintk : ∀ k < T - 1, IntervalIntegrable M volume (a k) (a (k + 1)) := fun k hk ↦
    hint.mono_set (by
      rw [uIcc_of_le (ha_le k), uIcc_of_le zero_le_one]
      exact hsubI k hk)
  have hpiece : ∀ j : Fin (T - 1), (1 / (T : ℝ)) * locConstMono K (wc j) (bc j) ≤
      ∫ s in a j..a ((j : ℕ) + 1), M s := by
    intro j
    have hlen : a ((j : ℕ) + 1) - a j = 1 / T := by rw [ha]; push_cast; field_simp; ring
    have hc := intervalIntegral.integral_mono_on (ha_le j) intervalIntegrable_const (hintk j j.isLt)
      (f := fun _ ↦ locConstMono K (wc j) (bc j)) (fun s hs ↦ by
        rw [← hcell j] at hs
        exact locConstMono_mono K (hwc_le j s hs) (hW s (hsub j hs)) (hbc_le j s hs))
    rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at hc
    exact hc
  have hsum : ∑ j : Fin (T - 1), ∫ s in a j..a ((j : ℕ) + 1), M s = ∫ s in a 0..a (T - 1), M s := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ∫ s in a k..a (k + 1), M s) (T - 1)]
    exact intervalIntegral.sum_integral_adjacent_intervals hintk
  have ha0 : 0 ≤ a 0 := by rw [ha]; positivity
  have haT : a (T - 1) ≤ 1 := by
    rw [ha, div_le_one hTpos, Nat.cast_sub (by omega)]; push_cast; linarith
  have hmono : ∫ s in a 0..a (T - 1), M s ≤ ∫ s in (0:ℝ)..1, M s := by
    refine intervalIntegral.integral_mono_interval ha0 ?_ haT ?_ hint
    · have : ∀ k, a 0 ≤ a k := fun k ↦ by
        rw [ha]; exact div_le_div_of_nonneg_right (by push_cast; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]) hTpos.le
      exact this _
    · exact Filter.Eventually.of_forall fun s ↦ locConstMono_nonneg _ _ _
  have hS : (1 / (T : ℝ)) * ∑ j, locConstMono K (wc j) (bc j) ≤ ∫ s in (0:ℝ)..1, M s := by
    rw [Finset.mul_sum]
    exact ((Finset.sum_le_sum fun j _ ↦ hpiece j).trans hsum.le).trans hmono
  rw [pow_succ, mul_assoc]
  exact mul_le_mul_of_nonneg_left hS (by positivity)

end RoundedClocksExt
