/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Matching
public import ContinuousEvolutions.Corrections.TimeScale
import ContinuousEvolutions.Corrections.UniformJet

/-!
# The contribution of one sample

The root equation bounds the Dyson contribution by a weighted sum of the αₘ.
Integrating the Taylor coefficients gives the diagonals n + j < K. The Taylor
remainder supplies the last diagonal n + j = K.
-/

noncomputable section
namespace ContinuousEvolutions
open Set Real Finset Comparison
local notation "I₀" => Icc (0 : ℝ) 1
namespace GevreyBounds
variable {A : Type*} [CStarAlgebra A] {H : ℝ → A}
variable {κ T₀ x : ℝ} {K : ℕ}

/-- Integrating the triangle inequality bounds αₘ by the diagonal n + j = m. -/
public theorem alpha_order (H : ℝ → A) (x : ℝ) (m : ℕ) :
    alpha (corrections H) x m ≤ ∑ n ∈ range (m + 1),
      1 / ((2 : ℝ) ^ (m - n) * (m - n + 1).factorial) *
        ‖iteratedDerivWithin (m - n) (corrections H n) I₀ x‖ := by
  let f (n : ℕ) (t : ℝ) := (t ^ (m - n) / (m - n).factorial : ℝ) •
    iteratedDerivWithin (m - n) (corrections H n) I₀ x
  have cf (n) : Continuous (f n) := by unfold f; fun_prop
  have cs := continuous_finset_sum (range (m + 1)) (fun n _ ↦ cf n)
  have cn := continuous_finset_sum (range (m + 1)) (fun n _ ↦ (cf n).norm)
  have triangle := intervalIntegral.integral_mono_on (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
    (cs.norm.intervalIntegrable _ _) (cn.intervalIntegrable (μ := MeasureTheory.volume) _ _)
    (fun t _ ↦ norm_sum_le ..)
  rw [intervalIntegral.integral_finset_sum
    (fun n _ ↦ (cf n).norm.intervalIntegrable _ _)] at triangle
  unfold alpha
  simp_rw [taylorCoeff_eq_sum]
  refine triangle.trans_eq (sum_congr rfl fun n _ ↦ ?_)
  simp only [f, norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast,
    intervalIntegral.integral_mul_const, integral_taylor_weight, derivativeWeight]

/-- Multiplying the root equation by L^K and using L ≤ T₀ bounds L^K by the weighted sum. -/
private theorem root_pow_le {Y : ℕ → ℝ → A} (hK : 1 ≤ K) (ht : 0 < T₀) (upper : root Y K x ≤ T₀) :
    root Y K x ^ K ≤ (∑ m ∈ Finset.Icc 1 (K - 1), alpha Y x m * T₀⁻¹ ^ m) * T₀ ^ K := by
  let L := root Y K x
  obtain ⟨zero, pos⟩ := root_spec Y hK x
  by_cases h : ∀ m ∈ Finset.Icc 1 (K - 1), alpha Y x m = 0
  · rw [zero.mpr h, zero_pow (Nat.ne_of_gt hK)]
    rw [sum_eq_zero fun m hm ↦ by rw [h m hm, zero_mul], zero_mul]
  obtain ⟨hl, eq, _⟩ := pos h
  change (∑ m ∈ Finset.Icc 1 (K - 1), alpha Y x m * L⁻¹ ^ m) = 1 at eq
  have expand (t : ℝ) (hp : 0 < t) :
      (∑ m ∈ Finset.Icc 1 (K - 1), alpha Y x m * t⁻¹ ^ m) * t ^ K =
        ∑ m ∈ Finset.Icc 1 (K - 1), alpha Y x m * t ^ (K - m) := by
    rw [sum_mul]
    refine sum_congr rfl fun m hm ↦ ?_
    rw [pow_sub₀ _ hp.ne' ((Finset.mem_Icc.mp hm).2.trans (Nat.sub_le ..)), inv_pow]
    ac_rfl
  calc
    L ^ K = ∑ m ∈ Finset.Icc 1 (K - 1), alpha Y x m * L ^ (K - m) := by
      rw [← expand L hl, eq, one_mul]
    _ ≤ ∑ m ∈ Finset.Icc 1 (K - 1), alpha Y x m * T₀ ^ (K - m) :=
      sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le upper _)
        (cellL1_nonneg _)
    _ = _ := (expand T₀ ht).symm

/-- The two sums run over precisely the terms with 1 ≤ n + j ≤ K + 1 and n ≤ K. -/
private lemma collect_diagonals (K : ℕ) (b : ℕ → ℕ → ℝ) :
    (∑ m ∈ Finset.Icc 1 K, ∑ n ∈ range (m + 1), b n (m - n)) +
        ∑ n ∈ range (K + 1), b n (K + 1 - n) =
      (∑ n ∈ Finset.Icc 1 K, ∑ j ∈ range (K + 1 - n + 1), b n j) +
        ∑ j ∈ Finset.Icc 1 (K + 1), b 0 j := by
  have flip := sum_range_diag_flip (K + 1) b
  rw [sum_range_succ', sum_range_succ' (fun n ↦ ∑ j ∈ range (K + 1 - n), b n j),
    Nat.sub_zero, sum_range_succ' (b 0), ← add_assoc] at flip
  simp only [Nat.zero_add, sum_range_one, Nat.sub_zero, Nat.succ_sub_succ_eq_sub] at flip
  simp only [UnitaryProducts.PaperProof.sum_Icc_one_eq_sum_range, Nat.succ_sub_succ_eq_sub]
  rw [add_right_cancel flip, sum_range_succ' (fun n ↦ b n (K + 1 - n)),
    add_add_add_comm, ← sum_add_distrib, sum_range_succ (fun j ↦ b 0 (j + 1))]
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, sum_range_succ]

/-- Each sample interval lies in [0,1], so the global suprema bound its Taylor error. -/
private lemma taylorError_le {Y : ℕ → ℝ → A} {i T : ℕ} (hK : 1 ≤ K)
    (sm : ContDiffOn ℝ K H I₀) (hy : IsCorrections H Y K) (hi : i ∈ Finset.Icc 1 (T - 1)) :
    (i : ℝ) / T ∈ I₀ ∧ taylorError Y K T (i / T) ≤ taylorSum Y K I₀ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hK)
  obtain ⟨lo, top⟩ := Finset.mem_Icc.mp hi
  have center := sample_center lo (show i < T by omega)
  have sub : unitIntervalAt T (i / T) ⊆ I₀ :=
    Icc_subset_Icc (sub_nonneg.mpr center.1) (le_sub_iff_add_le.mp center.2)
  have mid : (i : ℝ) / T ∈ unitIntervalAt T (i / T) :=
    ⟨sub_le_self _ (by positivity), le_add_of_nonneg_right (by positivity)⟩
  exact ⟨sub mid, taylorSum_le sm hy (Set.nonempty_of_mem mid) sub⟩

/-- For 1 ≤ n < K the suprema over [0,1] of Yₙ and its derivatives through order K − n are zero. -/
private abbrev HasZeroCorrections (H : ℝ → A) (K : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n < K → ∀ j : ℕ, n + j ≤ K → derivativeNorm (corrections H n) j = 0

/-- For a constant family, the retained derivatives of positive total order vanish. -/
private lemma derivativeNorm_eq_zero (hc : IsConstantFamily H)
    (zero : HasZeroCorrections H K) (n j : ℕ) (hn : n < K) (lo : 1 ≤ n + j)
    (hi : n + j ≤ K) : derivativeNorm (corrections H n) j = 0 := by
  cases n with
  | zero => rw [corrections_zero, derivativeNorm_const hc, if_neg (by omega), norm_zero]
  | succ n => exact zero _ (Nat.succ_pos _) hn j hi

/-- For a constant family every αₘ vanishes, and so does L. -/
private lemma root_eq_zero (hK : 1 ≤ K) (sm : ContDiffOn ℝ K H I₀)
    (hy : IsCorrections H (corrections H) K) (hc : IsConstantFamily H)
    (zero : HasZeroCorrections H K) (hx : x ∈ I₀) :
    root (corrections H) K x = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hK)
  apply (root_spec _ hK x).1.mpr
  intro m hm
  obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hm
  refine le_antisymm ((alpha_order H x m).trans_eq (sum_eq_zero fun n hn ↦ ?_))
    (cellL1_nonneg _)
  have nm := mem_range_succ_iff.mp hn
  have reg := (hy.regular sm n (by omega)).of_le (Nat.cast_le.mpr
    (show m - n ≤ k + 1 - n by omega))
  have le := le_derivativeNorm reg hx
  rw [derivativeNorm_eq_zero hc zero n (m - n) (by omega) (by omega) (by omega)] at le
  rw [le.antisymm (norm_nonneg _), mul_zero]

/-- For a constant family the Taylor remainder vanishes. -/
private lemma taylorSum_eq_zero (hc : IsConstantFamily H)
    (zero : HasZeroCorrections H K) : taylorSum (corrections H) K I₀ = 0 :=
  sum_eq_zero fun n hn ↦ div_eq_zero_iff.mpr (Or.inl
    (derivativeNorm_eq_zero hc zero n (K - n) (mem_range.mp hn)
      (by have := mem_range.mp hn; omega) (by have := mem_range.mp hn; omega)))

/-- The coefficients of X at (1/T)ⁿxʲ with n < K and 1 ≤ n + j ≤ K are those of the Taylor
polynomial of H_T. -/
abbrev HasCorrectedCoefficients {S : JetScale} (X : TaylorPolynomial S A) (H : ℝ → A) (K : ℕ) :
    Prop :=
  ∀ (n j : ℕ) (s : I₀), n < K → n + j ≤ K → 1 ≤ n + j →
    X.coeff (n, j) s = (j.factorial : ℝ)⁻¹ • derivOrder j (corrections H n) s

open JetSeries Jet TaylorNorm in
/-- The coefficients of H_T − H(s) bound the weighted sum of the αₘ and the Taylor remainder
together. This inserts the definition of αₘ and integrates |τ|ʲ. -/
lemma alpha_sum_add_taylorSum_le {S : JetScale} {X : TaylorPolynomial S A} (order : S.k + 1 = K)
    (coeff : HasCorrectedCoefficients X H K) (hx : x ∈ I₀) :
    (∑ m ∈ Finset.Icc 1 (K - 1), alpha (corrections H) x m * S.T₀⁻¹ ^ m) +
        taylorSum (corrections H) K I₀ / S.T₀ ^ K ≤
      ∑ n ∈ range K, ∑ j ∈ range (K - n + 1),
        ‖X.coeff (n, j)‖ / (2 ^ j * (j + 1) * S.T₀ ^ (n + j)) := by
  subst K
  have ht := S.ht
  let b (n j : ℕ) := ‖X.coeff (n, j)‖ / (2 ^ j * ((j : ℝ) + 1) * S.T₀ ^ (n + j))
  have nonneg (n j : ℕ) : 0 ≤ b n j := div_nonneg (norm_nonneg _) (by positivity)
  rw [Nat.add_sub_cancel]
  calc
    _ ≤ (∑ m ∈ Finset.Icc 1 S.k, ∑ n ∈ range (m + 1), b n (m - n)) +
          ∑ n ∈ range (S.k + 1), b n (S.k + 1 - n) := by
      refine add_le_add (sum_le_sum fun m hm ↦ ?_) ?_
      · refine (mul_le_mul_of_nonneg_right (alpha_order H x m)
          (by positivity : 0 ≤ S.T₀⁻¹ ^ m)).trans ?_
        rw [sum_mul]
        refine sum_le_sum fun n hn ↦ ?_
        have nm := mem_range_succ_iff.mp hn
        obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hm
        have h := ContinuousMap.norm_coe_le_norm (X.coeff (n, m - n)) ⟨x, hx⟩
        rw [coeff _ _ _ (by omega) (by omega) (by omega), norm_smul, norm_inv,
          Real.norm_natCast, derivOrder] at h
        unfold b
        rw [Nat.add_sub_of_le nm]
        calc
          _ = ((m - n).factorial : ℝ)⁻¹ * ‖iteratedDerivWithin (m - n) (corrections H n) I₀ x‖ /
              (2 ^ (m - n) * (((m - n : ℕ) : ℝ) + 1) * S.T₀ ^ m) := by
            rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, inv_pow]
            field_simp
          _ ≤ _ := div_le_div_of_nonneg_right h (by positivity)
      · rw [taylorSum, sum_div]
        refine (sum_congr rfl fun n hn ↦ ?_).le
        have nk := mem_range_succ_iff.mp hn
        have h := norm_derivative fun s ↦
          coeff n (S.k + 1 - n) s (by omega) (by omega) (by omega)
        rw [derivativeNorm, supNorm] at h
        rw [h, show S.k + 1 + 1 - n = S.k + 1 - n + 1 by omega, Nat.factorial_succ,
          Nat.cast_mul, Nat.cast_add_one]
        unfold b
        rw [Nat.add_sub_of_le (nk.trans S.k.le_succ)]
        field_simp
    _ = _ := collect_diagonals S.k b
    _ ≤ _ := by
      rw [sum_range_succ', UnitaryProducts.PaperProof.sum_Icc_one_eq_sum_range,
        UnitaryProducts.PaperProof.sum_Icc_one_eq_sum_range]
      refine add_le_add le_rfl ?_
      rw [Nat.sub_zero, sum_range_succ' _ (S.k + 1)]
      exact le_add_of_nonneg_right (nonneg 0 0)

end GevreyBounds
end ContinuousEvolutions
end
