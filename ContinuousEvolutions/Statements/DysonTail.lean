/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module

public import ContinuousEvolutions.Matching.Generator
public import ContinuousEvolutions.Matching.WeightedRemainders
public import ContinuousEvolutions.Statements.CorrectionsCancelDyson

/-!
# The tail of the Dyson series
-/

public section
namespace ContinuousEvolutions
open Finset
open Complex (I)
open scoped ContDiff
local notation "I₀" => Set.Icc (0 : ℝ) 1
local notation "𝕁" => Set.Icc (-1 / 2 : ℝ) (1 / 2)
local notation "rightEnd" => (⟨1 / 2, by norm_num⟩ : 𝕁)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "Op" => E →L[ℂ] E

/-- **Lemma 3.7**. For the recursive corrections only the Dyson tail remains at the
right endpoint. The bound holds for every positive real time. -/
theorem norm_one_sub_approximateEvolution [Nontrivial E] {K : ℕ} (hk : 2 ≤ K)
    {H : ℝ → Op} (herm : IsTimeDependentHamiltonian H) (sm : ContDiffOn ℝ K H I₀)
    (spec : IsNonAliasedFamily H) {s : ℝ} (hs : s ∈ I₀) {T : ℝ} (ht : 0 < T) :
    ‖1 - approximateEvolution (corrections H) K T s (1 / 2)‖ ≤
      (root (corrections H) K s / T) ^ K := by
  let Y := corrections H
  let L := root Y K s
  let G (m : ℕ) := generatorCoeff Y m s
  let Q := approximateEvolution Y K T s
  obtain ⟨mass, hQ, integral, _⟩ :=
    generator_properties T herm (isCorrections_corrections herm sm spec) hs
  have hc (m : ℕ) : Continuous (G m) := entry_continuous Y m s
  -- On the centered unit Vtilde is Ṽ, the restriction of Q with the supremum norm.
  let 𝒜 (m : ℕ) : C(𝕁, Op) := ⟨fun t ↦ G m t, (hc m).continuousOn.restrict⟩
  let Vtilde : C(𝕁, Op) := ⟨fun t ↦ Q t, hQ.1.restrict⟩
  -- Equation (3.9) on the space of continuous paths.
  have vol :
      Vtilde = 1 + (-I) • primitive ((∑ m ∈ Finset.Icc 1 (K - 1), (1 / T) ^ m • 𝒜 m) * Vtilde) := by
    let B := truncatedGenerator Y K T s
    have gen (t : 𝕁) :
        ((∑ m ∈ Finset.Icc 1 (K - 1), (1 / T) ^ m • 𝒜 m) * Vtilde) t = B t * Q t := by
      simp only [B, truncatedGenerator, ContinuousMap.mul_apply, ContinuousMap.sum_apply]
      rfl
    refine ContinuousMap.ext fun t ↦ ?_
    rw [ContinuousMap.add_apply, ContinuousMap.one_apply, ContinuousMap.smul_apply,
      primitive_eval (g := fun u ↦ B u * Q u) _ gen, neg_smul, ← sub_eq_add_neg]
    exact integral _ t.2
  obtain ⟨zero, pos⟩ := root_spec Y (by omega : 1 ≤ K) s
  -- For L = 0 all retained coefficients vanish and Ṽ = 1.
  by_cases vanish : L = 0
  · have coeff (m : ℕ) (hm : m ∈ Finset.Icc 1 (K - 1)) : 𝒜 m = 0 := by
      refine ContinuousMap.ext fun t ↦ ?_
      change G m t = 0
      by_contra ne
      have positive : 0 < cellL1 (G m) := intervalIntegral.integral_pos (by norm_num)
        (hc m).norm.continuousOn (fun _ _ ↦ norm_nonneg _) ⟨t, t.2, norm_pos_iff.mpr ne⟩
      exact positive.ne' ((mass m).trans (zero.mp vanish m hm))
    have constant : Vtilde = 1 := by
      have zeroGen : (∑ m ∈ Finset.Icc 1 (K - 1), (1 / T) ^ m • 𝒜 m) = 0 := by
        refine sum_eq_zero fun m hm ↦ ContinuousMap.ext fun t ↦ ?_
        rw [ContinuousMap.smul_apply, coeff m hm, ContinuousMap.zero_apply, smul_zero]
      rw [zeroGen, zero_mul, map_zero] at vol
      refine ContinuousMap.ext fun t ↦ ?_
      rw [vol, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.zero_apply,
        smul_zero, add_zero]
    have endpt : Q (1 / 2) = 1 := congrArg (fun f : C(𝕁, Op) ↦ f rightEnd) constant
    change ‖1 - Q (1 / 2)‖ ≤ (L / T) ^ K
    rw [endpt, sub_self, norm_zero, vanish, zero_div]
    exact pow_nonneg le_rfl _
  obtain ⟨hL, total, _⟩ := pos (mt zero.mpr vanish)
  change 0 < L at hL
  let r := L / T
  let w (m : ℕ) := alpha Y s m * L⁻¹ ^ m
  have hr : 0 < r := div_pos hL ht
  have nonneg (m : ℕ) : 0 ≤ w m := mul_nonneg (cellL1_nonneg _) (by positivity)
  change (∑ m ∈ Finset.Icc 1 (K - 1), w m) = 1 at total
  let 𝒟 (q : ℕ) : C(𝕁, Op) :=
    ⟨fun t ↦ dysonCoeff G q t, (dyson_continuous hc q).continuousOn.restrict⟩
  -- The weighted remainder Ṽⱼ has an empty sum for j ≥ K.
  let Vtail (j : ℕ) := r ^ j • (Vtilde - ∑ q ∈ Finset.range (K - j), (1 / T) ^ q • 𝒟 q)
  obtain ⟨start, step⟩ := dysonCoeff_recursion Y s
  have base : 𝒟 0 = 1 := ContinuousMap.ext fun t ↦ start t
  have recD (q : ℕ) (hq : 1 ≤ q) :
      𝒟 q = (-I) • ∑ m ∈ Finset.Icc 1 q, primitive (𝒜 m * 𝒟 (q - m)) := by
    refine ContinuousMap.ext fun t ↦ ?_
    rw [ContinuousMap.smul_apply, ContinuousMap.sum_apply]
    refine (step q hq t).trans (congrArg ((-I) • ·) (sum_congr rfl fun m _ ↦ ?_))
    exact (primitive_eval _ (g := fun u ↦ G m u * dysonCoeff G (q - m) u)
      (fun _ ↦ rfl) t).symm
  -- Subtract (3.11) with weights T^(−q) from (3.9).
  have remainder (j : ℕ) (hj : j < K) :
      Vtail j = (-I) • ∑ m ∈ Finset.Icc 1 (K - 1), L⁻¹ ^ m • primitive (𝒜 m * Vtail (j + m)) := by
    have split : 1 / T = L⁻¹ * r := by
      unfold r
      rw [← mul_div_assoc, inv_mul_cancel₀ hL.ne']
    exact dyson_remainder 𝒜 𝒟 Vtilde (1 / T) vol base recD split hj
  -- Take supremum norms and use the integral of ‖𝒜ₘ‖.
  let f (j : ℕ) := ‖Vtail j‖
  have norm_le (j : ℕ) (hj : j < K) :
      f j ≤ ∑ m ∈ Finset.Icc 1 (K - 1), w m * f (j + m) := by
    unfold f
    rw [remainder j hj, norm_smul, norm_neg, Complex.norm_I, one_mul]
    refine (norm_sum_le ..).trans (sum_le_sum fun m _ ↦ ?_)
    unfold w
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_comm (alpha Y s m), mul_assoc,
      ← mass]
    exact mul_le_mul_of_nonneg_left (norm_primitive_mul_le (G m) (hc m) _) (by positivity)
  let err := ‖1 - Q (1 / 2)‖
  -- Unitarity gives the high orders, Lemma 3.6(i) the low orders at τ = ½.
  have high (j : ℕ) : f (K + j) = r ^ (K + j) := by
    have unit : ‖Vtilde‖ = 1 := le_antisymm
      ((ContinuousMap.norm_le _ zero_le_one).mpr fun t ↦
        (CStarRing.norm_of_mem_unitary (hQ.2.2.1 t t.2)).le)
      ((CStarRing.norm_of_mem_unitary (hQ.2.2.1 rightEnd rightEnd.2)).symm.le.trans
        (Vtilde.norm_coe_le_norm rightEnd))
    simp [f, Vtail, norm_smul, Real.norm_of_nonneg (pow_nonneg hr.le _), unit]
  have low (j : ℕ) (hj : j < K) : r ^ j * err ≤ f j := by
    have cancel (q : ℕ) (hq : 1 ≤ q) (lt : q < K) : 𝒟 q rightEnd = 0 := by
      obtain ⟨_, _, corr⟩ := corrections_cancel_dyson (E := E) q hq
      exact (corr lt H herm sm spec s hs).1
    have endpt : Vtail j rightEnd = r ^ j • (Q (1 / 2) - 1) :=
      weighted_endpoint Vtilde 𝒟 base hj rightEnd cancel r (1 / T)
    refine le_trans ?_ ((Vtail j).norm_coe_le_norm rightEnd)
    rw [endpt, norm_smul, Real.norm_of_nonneg (pow_nonneg hr.le _), norm_sub_rev]
  let factor := ∑ m ∈ Finset.Icc 1 (K - 1), w m * ∑ j ∈ Finset.range m, r ^ j
  have bound : 0 ≤ (r ^ K - err) * factor := by
    calc
      -- Sum over j < K using that the weights add to one.
      0 ≤ ∑ m ∈ Finset.Icc 1 (K - 1), w m * ∑ j ∈ Finset.range K, (f (j + m) - f j) := by
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_nonneg fun j hj ↦ ?_
        simp_rw [mul_sub]
        rw [sum_sub_distrib, ← sum_mul, total, one_mul]
        exact sub_nonneg.mpr (norm_le j (mem_range.mp hj))
      -- Cancel the overlapping ranges.
      _ = ∑ m ∈ Finset.Icc 1 (K - 1), w m * ∑ j ∈ Finset.range m, (f (K + j) - f j) := by
        exact sum_congr rfl fun m _ ↦ by rw [sum_sub_distrib, sum_sub_distrib, cancel_shift]
      -- Insert the two endpoint bounds and factor out rᴷ − ‖1 − Ṽ(½)‖.
      _ ≤ _ := by
        unfold factor
        rw [mul_sum]
        refine sum_le_sum fun m hm ↦ ?_
        rw [mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ (nonneg m)
        rw [mul_sum]
        refine sum_le_sum fun j hj ↦ ?_
        rw [sub_mul, ← pow_add, mul_comm err, high]
        have := (mem_range.mp hj).trans_le (mem_Icc.mp hm).2
        exact sub_le_sub le_rfl (low j (by omega))
  have positive : 0 < factor := by
    refine zero_lt_one.trans_le (total.ge.trans (sum_le_sum fun m hm ↦ ?_))
    refine le_mul_of_one_le_right (nonneg m) ?_
    simpa using single_le_sum (f := fun j ↦ r ^ j) (fun _ _ ↦ by positivity)
      (mem_range.mpr (mem_Icc.mp hm).1)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left bound positive)

end ContinuousEvolutions
