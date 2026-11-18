/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersL1Mono

/-!
# Theorem `L1`, the limsup clause (resonance.tex)

`locConstU K w b` sums `locConst` over the grid points `w_i`, `i ≤ widthIdxU w = ⌊1/(1 - w/2π)⌋`, and over integer
`k ≤ ⌊b⌋ + 1`. It is monotone and valid like `locConstMono`, and it is also locally constant to the upper right
(`locConstU_eventually`), hence upper semicontinuous along limits from above. `thm_L1_integral_U` is the integral form
with this constant. **`thm_L1_limsup`**: if the localized bounds `W_T, B_T` (admissible in `thm_L1_integral_U` for each
`T`, uniformly bounded with `W_T ≤ w_max < 2π`) converge from above to `W∞, B∞`, then for every `ε > 0` and all large
`T`, `T^K ‖∏ - Ũ_K(T-1/2) Ũ_K(1/2)⁻¹‖ ≤ ∫₀¹ C_K(W∞, B∞) + ε` (dominated convergence). This is the limsup inequality.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The index of a grid point `> w` that is locally constant to the right of `w`. -/
def widthIdxU (w : ℝ) : ℕ := ⌊1 / (1 - w / (2 * π))⌋₊

theorem le_widthGrid_widthIdxU {w : ℝ} (hw : w < 2 * π) : w ≤ widthGrid (widthIdxU w) := by
  have hπ := Real.pi_pos
  have ha : 0 < 1 - w / (2 * π) := by
    have : w / (2 * π) < 1 := (div_lt_one (by positivity)).mpr hw
    linarith
  have hle : 1 / (1 - w / (2 * π)) ≤ ((widthIdxU w : ℕ) : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hinv : 1 / (((widthIdxU w : ℕ) : ℝ) + 1) ≤ 1 - w / (2 * π) := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ ha] at hle
    linarith
  have h2 : 2 * π * (1 - w / (2 * π)) = 2 * π - w := by field_simp
  have h3 := mul_le_mul_of_nonneg_left hinv (by positivity : (0:ℝ) ≤ 2 * π)
  unfold widthGrid
  rw [h2] at h3
  linarith [show 2 * π * (1 - 1 / (((widthIdxU w : ℕ) : ℝ) + 1)) =
    2 * π - 2 * π * (1 / (((widthIdxU w : ℕ) : ℝ) + 1)) by ring]

theorem widthIdxU_mono {w w' : ℝ} (h : w ≤ w') (hw' : w' < 2 * π) : widthIdxU w ≤ widthIdxU w' := by
  have hπ := Real.pi_pos
  have ha' : 0 < 1 - w' / (2 * π) := by
    have : w' / (2 * π) < 1 := (div_lt_one (by positivity)).mpr hw'
    linarith
  have hle : 1 - w' / (2 * π) ≤ 1 - w / (2 * π) := by
    have : w / (2 * π) ≤ w' / (2 * π) := div_le_div_of_nonneg_right h (by positivity)
    linarith
  exact Nat.floor_mono (one_div_le_one_div_of_le ha' hle)

/-- `widthIdxU` is locally constant to the right. -/
theorem widthIdxU_eventually {w : ℝ} (hw : w < 2 * π) :
    ∃ δ > 0, ∀ w', w ≤ w' → w' < w + δ → widthIdxU w' = widthIdxU w := by
  have hπ := Real.pi_pos
  have ha : 0 < 1 - w / (2 * π) := by
    have : w / (2 * π) < 1 := (div_lt_one (by positivity)).mpr hw
    linarith
  have ht0 : 0 ≤ 1 / (1 - w / (2 * π)) := by positivity
  have hc : ContinuousAt (fun x : ℝ ↦ 1 / (1 - x / (2 * π))) w :=
    continuousAt_const.div (continuousAt_const.sub (continuousAt_id.div_const _)) ha.ne'
  have hgap : 0 < (⌊1 / (1 - w / (2 * π))⌋₊ : ℝ) + 1 - 1 / (1 - w / (2 * π)) := by
    linarith [Nat.lt_floor_add_one (1 / (1 - w / (2 * π)))]
  obtain ⟨δ1, hδ1, hball⟩ := Metric.continuousAt_iff.mp hc _ hgap
  refine ⟨min δ1 (2 * π - w), lt_min hδ1 (by linarith), fun w' h1 h2 ↦ ?_⟩
  have hw' : w' < 2 * π := by linarith [min_le_right δ1 (2 * π - w)]
  have hd : dist w' w < δ1 := by
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith [min_le_left δ1 (2 * π - w)]
  have hb := hball hd
  rw [Real.dist_eq] at hb
  have hmono : 1 / (1 - w / (2 * π)) ≤ 1 / (1 - w' / (2 * π)) := by
    have ha' : 0 < 1 - w' / (2 * π) := by
      have : w' / (2 * π) < 1 := (div_lt_one (by positivity)).mpr hw'
      linarith
    refine one_div_le_one_div_of_le ha' ?_
    have : w / (2 * π) ≤ w' / (2 * π) := div_le_div_of_nonneg_right h1 (by positivity)
    linarith
  unfold widthIdxU
  rw [Nat.floor_eq_iff (ht0.trans hmono)]
  constructor
  · exact (Nat.floor_le ht0).trans hmono
  · have := (abs_lt.mp hb).2
    linarith

/-- **The upper-semicontinuous constant of Lemma `loc`.** -/
def locConstU (K : ℕ) (w b : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (widthIdxU w + 1), ∑ k ∈ Finset.range (⌊b⌋₊ + 2), locConst K (widthGrid i) (k : ℝ)

theorem locConstU_nonneg (K : ℕ) (w b : ℝ) : 0 ≤ locConstU K w b :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ locConst_nonneg _ _ _

theorem locConstU_mono (K : ℕ) {w w' b b' : ℝ} (hw : w ≤ w') (hw' : w' < 2 * π)
    (hb : b ≤ b') : locConstU K w b ≤ locConstU K w' b' := by
  unfold locConstU
  calc ∑ i ∈ Finset.range (widthIdxU w + 1), ∑ k ∈ Finset.range (⌊b⌋₊ + 2), locConst K (widthGrid i) (k : ℝ)
      ≤ ∑ i ∈ Finset.range (widthIdxU w' + 1), ∑ k ∈ Finset.range (⌊b⌋₊ + 2),
          locConst K (widthGrid i) (k : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.mpr (Nat.add_le_add_right (widthIdxU_mono hw hw') 1))
          fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ locConst_nonneg _ _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.mpr (Nat.add_le_add_right (Nat.floor_mono hb) 2))
          fun _ _ _ ↦ locConst_nonneg _ _ _

theorem locConst_le_locConstU (K : ℕ) (w b : ℝ) :
    locConst K (widthGrid (widthIdxU w)) ((⌊b⌋₊ + 1 : ℕ) : ℝ) ≤ locConstU K w b := by
  unfold locConstU
  refine le_trans ?_ (Finset.single_le_sum (f := fun i ↦ ∑ k ∈ Finset.range (⌊b⌋₊ + 2),
    locConst K (widthGrid i) (k : ℝ)) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ locConst_nonneg _ _ _)
    (Finset.self_mem_range_succ (widthIdxU w)))
  exact Finset.single_le_sum (f := fun k : ℕ ↦ locConst K (widthGrid (widthIdxU w)) (k : ℝ))
    (fun _ _ ↦ locConst_nonneg _ _ _) (Finset.self_mem_range_succ _)

/-- `locConstU` is locally constant to the upper right of `(w, b)`. -/
theorem locConstU_eventually (K : ℕ) {w b : ℝ} (hw : w < 2 * π) (hb0 : 0 ≤ b) :
    ∃ δ > 0, ∀ w' b', w ≤ w' → w' < w + δ → b ≤ b' → b' < b + δ → locConstU K w' b' = locConstU K w b := by
  obtain ⟨δ1, hδ1, h1⟩ := widthIdxU_eventually hw
  have hgap : 0 < (⌊b⌋₊ : ℝ) + 1 - b := by linarith [Nat.lt_floor_add_one b]
  refine ⟨min δ1 ((⌊b⌋₊ : ℝ) + 1 - b), lt_min hδ1 hgap, fun w' b' hw1 hw2 hb1 hb2 ↦ ?_⟩
  have hidx := h1 w' hw1 (by linarith [min_le_left δ1 ((⌊b⌋₊ : ℝ) + 1 - b)])
  have hfl : ⌊b'⌋₊ = ⌊b⌋₊ := by
    rw [Nat.floor_eq_iff (hb0.trans hb1)]
    exact ⟨(Nat.floor_le hb0).trans hb1, by linarith [min_le_right δ1 ((⌊b⌋₊ : ℝ) + 1 - b)]⟩
  unfold locConstU
  rw [hidx, hfl]

/-- **Theorem `L1`, first inequality, with the upper-semicontinuous constant** `C_K = locConstU K`. -/
theorem thm_L1_sum_U [NeZero d] (K : ℕ) (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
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
      (1 / (T : ℝ)) ^ (K + 1) * ∑ j, locConstU K (wc j) (bc j) := by
  have h := thm_L1_sum K H hH hw hwidth hsm T hT (fun j ↦ widthGrid (widthIdxU (wc j)))
    (fun j ↦ ((⌊bc j⌋₊ + 1 : ℕ) : ℝ)) (fun j ↦ widthGrid_lt _) (fun j ↦ widthGrid_nonneg _) (fun j ↦ Nat.cast_nonneg _)
    (fun j s hs p q ↦ (hwidthc j s hs p q).trans (le_widthGrid_widthIdxU (hwc j)))
    (fun j m h1 h2 y hy ↦ (hbc j m h1 h2 y hy).trans (by push_cast; exact (Nat.lt_floor_add_one _).le)) U hU
  exact h.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ ↦ locConst_le_locConstU K (wc j) (bc j)) (by positivity))

/-- **Theorem `L1`, the integral form** (second inequality of resonance.tex): if `W(s)` bounds the width and `B(s)` the
derivatives `‖H^{(m)}‖`, `1 ≤ m ≤ K+1`, on `I(s) = [s - 1/T, s + 1/T] ∩ [0, 1]` (for instance the suprema there), with
`0 ≤ W < 2π` and `s ↦ C_K(W(s), B(s))` integrable, then
`‖∏_j e^{-iH(j/T)} - Ũ_K(T-1/2) Ũ_K(1/2)⁻¹‖ ≤ T^{-K} ∫₀¹ C_K(W(s), B(s)) ds` with `C_K = locConstU K`. -/
theorem thm_L1_integral_U [NeZero d] (K : ℕ) (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1)) (T : ℕ) (hT : 2 ≤ T) (W B : ℝ → ℝ)
    (hW : ∀ s ∈ Icc (0 : ℝ) 1, W s < 2 * π) (hW0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ W s)
    (hWw : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y (hy : y ∈ Icc (0 : ℝ) 1), |y - s| ≤ 1 / T → ∀ p q,
      |(hH y hy).eigenvalues p - (hH y hy).eigenvalues q| ≤ W s)
    (hBb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |y - s| ≤ 1 / T → ∀ m, 1 ≤ m → m ≤ K + 1 →
      ‖iteratedDerivWithin m H (Icc 0 1) y‖ ≤ B s)
    (hint : IntervalIntegrable (fun s ↦ locConstU K (W s) (B s)) volume 0 1)
    (U : ℝ → 𝕄) (hU : IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T) :
    ‖orderedProd (T - 1) (fun j ↦ evol (H (cellSample T j)) 1) -
        U ((T : ℝ) - 1 / 2) * star (U (1 / 2))‖ ≤
      (1 / (T : ℝ)) ^ K * ∫ s in (0:ℝ)..1, locConstU K (W s) (B s) := by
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
  have h := thm_L1_sum_U K H hH hw hwidth hsm T hT wc bc hwc hwidthc hbc U hU
  refine h.trans ?_
  -- the sum against the integral
  set M : ℝ → ℝ := fun s ↦ locConstU K (W s) (B s) with hMdef
  have hsubI : ∀ k, k < T - 1 → Icc (a k) (a (k + 1)) ⊆ Icc (0 : ℝ) 1 := fun k hk ↦ by
    rw [← hcell k]; exact hsub ⟨k, hk⟩
  have hintk : ∀ k < T - 1, IntervalIntegrable M volume (a k) (a (k + 1)) := fun k hk ↦
    hint.mono_set (by
      rw [uIcc_of_le (ha_le k), uIcc_of_le zero_le_one]
      exact hsubI k hk)
  have hpiece : ∀ j : Fin (T - 1), (1 / (T : ℝ)) * locConstU K (wc j) (bc j) ≤
      ∫ s in a j..a ((j : ℕ) + 1), M s := by
    intro j
    have hlen : a ((j : ℕ) + 1) - a j = 1 / T := by rw [ha]; push_cast; field_simp; ring
    have hc := intervalIntegral.integral_mono_on (ha_le j) intervalIntegrable_const (hintk j j.isLt)
      (f := fun _ ↦ locConstU K (wc j) (bc j)) (fun s hs ↦ by
        rw [← hcell j] at hs
        exact locConstU_mono K (hwc_le j s hs) (hW s (hsub j hs)) (hbc_le j s hs))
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
    · exact Filter.Eventually.of_forall fun s ↦ locConstU_nonneg _ _ _
  have hS : (1 / (T : ℝ)) * ∑ j, locConstU K (wc j) (bc j) ≤ ∫ s in (0:ℝ)..1, M s := by
    rw [Finset.mul_sum]
    exact ((Finset.sum_le_sum fun j _ ↦ hpiece j).trans hsum.le).trans hmono
  rw [pow_succ, mul_assoc]
  exact mul_le_mul_of_nonneg_left hS (by positivity)

/-- **Theorem `L1`, the limsup clause**: `limsup_T T^K ‖∏ - Ũ_K(T-1/2) Ũ_K(1/2)⁻¹‖ ≤ ∫₀¹ C_K(W∞(s), B∞(s)) ds`, in the
form `∀ ε > 0, eventually T^K ‖…‖ ≤ ∫ C_K(W∞, B∞) + ε`, for localized bounds `W_T, B_T` on `I(s)` (as in
`thm_L1_integral_U`), uniformly bounded (`W_T ≤ w_max < 2π`, `B_T ≤ b_max`), converging from above to `W∞, B∞`. -/
theorem thm_L1_limsup [NeZero d] (K : ℕ) (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1)) (W B : ℕ → ℝ → ℝ) (Wl Bl : ℝ → ℝ)
    {wmax bmax : ℝ} (hwmax : wmax < 2 * π)
    (hWmax : ∀ T, 2 ≤ T → ∀ s ∈ Icc (0 : ℝ) 1, W T s ≤ wmax)
    (hBmax : ∀ T, 2 ≤ T → ∀ s ∈ Icc (0 : ℝ) 1, B T s ≤ bmax)
    (hWl0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ Wl s) (hBl0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ Bl s)
    (hWl : ∀ T, 2 ≤ T → ∀ s ∈ Icc (0 : ℝ) 1, Wl s ≤ W T s)
    (hBl : ∀ T, 2 ≤ T → ∀ s ∈ Icc (0 : ℝ) 1, Bl s ≤ B T s)
    (hWlim : ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (fun T ↦ W T s) atTop (𝓝 (Wl s)))
    (hBlim : ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (fun T ↦ B T s) atTop (𝓝 (Bl s)))
    (hWw : ∀ T : ℕ, 2 ≤ T → ∀ s ∈ Icc (0 : ℝ) 1, ∀ y (hy : y ∈ Icc (0 : ℝ) 1), |y - s| ≤ 1 / (T : ℝ) →
      ∀ p q, |(hH y hy).eigenvalues p - (hH y hy).eigenvalues q| ≤ W T s)
    (hBb : ∀ T : ℕ, 2 ≤ T → ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |y - s| ≤ 1 / (T : ℝ) → ∀ m, 1 ≤ m →
      m ≤ K + 1 → ‖iteratedDerivWithin m H (Icc 0 1) y‖ ≤ B T s)
    (hint : ∀ T, 2 ≤ T → IntervalIntegrable (fun s ↦ locConstU K (W T s) (B T s)) volume 0 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ U : ℝ → 𝕄,
      IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T →
      (T : ℝ) ^ K * ‖orderedProd (T - 1) (fun j ↦ evol (H (cellSample T j)) 1) -
          U ((T : ℝ) - 1 / 2) * star (U (1 / 2))‖ ≤
        (∫ s in (0:ℝ)..1, locConstU K (Wl s) (Bl s)) + ε := by
  have hWl2 : ∀ s ∈ Icc (0 : ℝ) 1, Wl s < 2 * π := fun s hs ↦
    ((hWl 2 le_rfl s hs).trans (hWmax 2 le_rfl s hs)).trans_lt hwmax
  have hconv : Tendsto (fun T : ℕ ↦ ∫ s in (0:ℝ)..1, locConstU K (W T s) (B T s)) atTop
      (𝓝 (∫ s in (0:ℝ)..1, locConstU K (Wl s) (Bl s))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ locConstU K wmax bmax)
      ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [eventually_ge_atTop 2] with T hT
      rw [uIoc_of_le zero_le_one]
      exact (hint T hT).1.aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 2] with T hT
      refine Filter.Eventually.of_forall fun s hs ↦ ?_
      have hs' : s ∈ Icc (0 : ℝ) 1 := by
        rw [uIoc_of_le zero_le_one] at hs; exact Ioc_subset_Icc_self hs
      rw [Real.norm_of_nonneg (locConstU_nonneg _ _ _)]
      exact locConstU_mono K (hWmax T hT s hs') hwmax
        (hBmax T hT s hs')
    · refine Filter.Eventually.of_forall fun s hs ↦ ?_
      have hs' : s ∈ Icc (0 : ℝ) 1 := by
        rw [uIoc_of_le zero_le_one] at hs; exact Ioc_subset_Icc_self hs
      obtain ⟨δ, hδ, hloc⟩ := locConstU_eventually K (hWl2 s hs') (hBl0 s hs')
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 2, (hWlim s hs').eventually (Iio_mem_nhds (by linarith : Wl s < Wl s + δ)),
        (hBlim s hs').eventually (Iio_mem_nhds (by linarith : Bl s < Bl s + δ))] with T hT hW hB
      exact (hloc _ _ (hWl T hT s hs') hW (hBl T hT s hs') hB).symm
  have hev := hconv.eventually (Iio_mem_nhds (by linarith :
    (∫ s in (0:ℝ)..1, locConstU K (Wl s) (Bl s)) < (∫ s in (0:ℝ)..1, locConstU K (Wl s) (Bl s)) + ε))
  filter_upwards [eventually_ge_atTop 2, hev] with T hT hlt U hU
  have hTpos : (0 : ℝ) < T := lt_of_lt_of_le (by norm_num) (by exact_mod_cast hT : (2:ℝ) ≤ T)
  have h := thm_L1_integral_U K H hH hw hwidth hsm T hT (W T) (B T)
    (fun s hs ↦ (hWmax T hT s hs).trans_lt hwmax) (fun s hs ↦ (hWl0 s hs).trans (hWl T hT s hs))
    (hWw T hT) (hBb T hT) (hint T hT) U hU
  have hTK : (T : ℝ) ^ K * (1 / (T : ℝ)) ^ K = 1 := by
    rw [← mul_pow, mul_one_div_cancel hTpos.ne', one_pow]
  calc (T : ℝ) ^ K * ‖orderedProd (T - 1) (fun j ↦ evol (H (cellSample T j)) 1) -
          U ((T : ℝ) - 1 / 2) * star (U (1 / 2))‖
      ≤ (T : ℝ) ^ K * ((1 / (T : ℝ)) ^ K * ∫ s in (0:ℝ)..1, locConstU K (W T s) (B T s)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = ∫ s in (0:ℝ)..1, locConstU K (W T s) (B T s) := by rw [← mul_assoc, hTK, one_mul]
    _ ≤ _ := (Set.mem_Iio.mp hlt).le

end RoundedClocksExt
