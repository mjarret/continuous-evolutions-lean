/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module

public import ContinuousEvolutions.Adiabatic.Eigenvalues
public import ContinuousEvolutions.Adiabatic.Evolution
public import ContinuousEvolutions.Adiabatic.Preparation

/-!
# Adiabatic transport by the product
-/

public section
namespace ContinuousEvolutions
open Set Filter Superadiabatic SpectralGroups
open scoped ContDiff Topology
local notation "I₀" => Icc (0 : ℝ) 1
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "Op" => E →L[ℂ] E

/-- **Theorem 6.1**. The interior product carries orthogonal projections between
the half-step endpoints with error O(T^(1−K)). Up to O(T^(1−K)), the first K − 2
derivatives of P, the jth weighted by T^(−j), bound the distance to P at each s
and, at the endpoints, the leakage of the full product.
If the first m − 1 derivatives vanish at both ends, the leakage is O(T⁻ᵐ). -/
theorem adiabatic_transport {W P : ℝ → Op} (smooth : ContDiffOn ℝ ∞ W I₀)
    (unit : IsUnitaryFamily W) {δ : ℝ} (pos : 0 < δ)
    (split : IsSplit InnerProductGeometry.angle W δ P) :
    (∀ K : ℕ, 2 ≤ K → ∃ Q : ℕ → ℝ → Op,
      (∀ T : ℕ, 1 ≤ T → ∀ s ∈ I₀, IsStarProjection (Q T s)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ T : ℕ, 1 ≤ T →
        transportError (interiorProduct W T) (Q T (1 / (2 * T))) (Q T (1 - 1 / (2 * T))) ≤
          C / (T : ℝ) ^ (K - 1) ∧
        (∀ s ∈ I₀, ‖Q T s - P s‖ ≤ C * (1 / (T : ℝ) ^ (K - 1) +
          ∑ j ∈ Finset.Icc 1 (K - 2), 1 / (T : ℝ) ^ j * ‖derivOrder j P s‖)) ∧
        leakage (product W T) (P 0) (P 1) ≤ C * (1 / (T : ℝ) ^ (K - 1) +
          ∑ j ∈ Finset.Icc 1 (K - 2), 1 / (T : ℝ) ^ j *
            (‖derivOrder j P 0‖ + ‖derivOrder j P 1‖))) ∧
    ∀ m : ℕ, 1 ≤ m → HasVanishingEndDerivatives m P →
      IsBigOInvPow (fun T ↦ leakage (product W T) (P 0) (P 1)) m := by
  refine (and_iff_left_of_imp ?decay).mpr ?bounds
  case bounds =>
    obtain ⟨H, reg, herm, eq, width, gap⟩ := (split_iff_logarithm pos unit).mp ⟨smooth, split⟩
    letI := nontrivial_of_split gap
    have spec : IsNonAliasedFamily H := fun s hs ↦ isNonAliased_of_width pos (width s hs)
    obtain ⟨_, compare⟩ := interiorProduct_sub_evolution (E := E)
    obtain ⟨sp, proj⟩ := spectral_projection_regular pos gap reg herm
    intro K hk
    obtain ⟨k, rfl⟩ : ∃ k, K = k + 2 := ⟨K - 2, by omega⟩
    have sm := contDiffOn_infty.mp reg
    obtain ⟨hy, _, transfer, ⟨M, hm, run⟩, _⟩ := compare hk H herm (sm _) spec
    -- (i) The corrections are smooth at every order, independently of T.
    have regY (n : ℕ) : ContDiffOn ℝ ∞ (corrections H n) I₀ := by
      rcases n with _ | n
      · rwa [corrections_zero]
      obtain ⟨_, _, data⟩ := corrections_cancel_dyson (E := E) (n + 1) (Nat.succ_pos _)
      apply contDiffOn_infty.mpr
      intro j
      have d := (data (K := n + 1 + j + 1) (by omega) H herm (sm _) spec 0 (by simp)).2.1
      exact d.of_le (by exact_mod_cast (show j ≤ n + 1 + j + 1 - (n + 1) by omega))
    obtain ⟨sg, hg⟩ := perturbed_regular herm hy regY
    obtain ⟨a, ha, R, regular, base⟩ :=
      regular_of_split pos gap sg hg (fun s _ ↦ perturbed_zero H (k + 1) s)
    obtain ⟨b, hb, Q, dq, sq, start, C, hc, defect⟩ :=
      exists_superadiabatic_projection regular (k + 1)
    let pT (T : ℕ) (s : ℝ) := Q (1 / (T : ℝ), s)
    have carry (T : ℕ) (ht : 1 ≤ T) (hz : 1 / (T : ℝ) ∈ Icc 0 b) :
        transportError (interiorProduct W T) (pT T (1 / (2 * T))) (pT T (1 - 1 / (2 * T))) ≤
          (M + C) / (T : ℝ) ^ (k + 1) := by
      obtain ⟨cg, hermG⟩ := corrected_regular herm reg.continuousOn hy T
      have u := correctedEvolution_path herm reg.continuousOn hy ht
      have evol := transportError_of_defect (k := k + 1) ht cg hermG u (smooth_slice dq hz) hc
        (fun s hs ↦ defect (1 / (T : ℝ), s) ⟨hz, hs⟩)
      have samples : interiorProduct W T = interiorProduct (sample H) T :=
        congrArg (orderedProd (T - 1)) (funext fun i ↦ eq (interior_mem ht i))
      have diff := (transfer T ht).2 _ _ (sq (1 / T, _) ⟨hz, (half_mem ht).1⟩).proj
        (sq (1 / T, _) ⟨hz, (half_mem ht).2⟩).proj
      rw [samples, add_div]
      exact (sub_le_iff_le_add.mp ((le_abs_self _).trans diff)).trans
        (add_le_add (run T ht) evol)
    -- (ii) Compare with the Hamiltonian commuting with P(s) and differentiate [H,P] = 0.
    have h : IsDressing H P (k + 1) R Q b :=
      ⟨has_inverse herm spec, reg, sp.continuousOn, hb.2.trans ha.2, regular.mono hb, base, dq, sq,
        fun s hs ↦ (start s hs).trans (base s hs)⟩
    obtain ⟨D, hd, close⟩ := pointwise_estimate h sp
    obtain ⟨N, large⟩ := eventually_atTop.mp
      (((inverse_time hb.1).eventually self_mem_nhdsWithin).and close)
    -- For the finitely many other T take Π_T = P.
    let L (T : ℕ) := if N ≤ T then pT T else P
    have orth (T : ℕ) (_ : 1 ≤ T) (s : ℝ) (hs : s ∈ I₀) : IsStarProjection (L T s) := by
      unfold L
      split
      · next hn => exact (sq (1 / T, s) ⟨(large T hn).1, hs⟩).proj
      exact proj s hs
    let B := max (M + C) (2 * (N : ℝ) ^ (k + 1))
    have hb' : 0 < B := by unfold B; positivity
    have bound (T : ℕ) (ht : 1 ≤ T) :
        transportError (interiorProduct W T) (L T (1 / (2 * T))) (L T (1 - 1 / (2 * T))) ≤
          B / (T : ℝ) ^ (k + 1) ∧ ∀ s ∈ I₀, ‖L T s - P s‖ ≤ D * errorBound P k T s := by
      unfold L
      split
      · next hn =>
        exact ⟨(carry T ht (large T hn).1).trans
          (div_le_div_of_nonneg_right (le_max_left ..) (by positivity)), (large T hn).2⟩
      next hn =>
        refine ⟨(transportError_le_two (interior_unitary unit ht) (proj _ (half_mem ht).1)
          (proj _ (half_mem ht).2)).trans ?_, fun s _ ↦ ?_⟩
        · have tp : (0 : ℝ) < T := Nat.cast_pos.mpr ht
          apply (le_div_iff₀ (by positivity)).mpr
          exact (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ tp.le (Nat.cast_le.mpr (le_of_not_ge hn)) _) (by norm_num)).trans
            (le_max_right ..)
        rw [sub_self, norm_zero]
        unfold errorBound
        positivity
    -- (iii) Remove the first sample and insert the carried projections.
    have comm : Commute (W 0) (P 0) := by
      obtain ⟨S, _, _, _, _, value⟩ := split
      rw [← value 0 (by simp)]
      exact commute_spectralProjection _ _
    obtain ⟨F, hf, endpoint⟩ := endpoint_estimate sp k hd
    let A := max D (B + F + F)
    refine ⟨L, orth, A, lt_max_of_lt_left hd, fun T ht ↦ ?_⟩
    obtain ⟨move, near⟩ := bound T ht
    have le : B ≤ A := (le_add_of_nonneg_right hf.le).trans
      ((le_add_of_nonneg_right hf.le).trans (le_max_right ..))
    refine ⟨move.trans (div_le_div_of_nonneg_right le (by positivity)),
      fun s hs ↦ (near s hs).trans (mul_le_mul_of_nonneg_right (le_max_left ..)
        (by unfold errorBound; positivity)), ?_⟩
    let x := 1 / (2 * (T : ℝ))
    obtain ⟨hx, hy⟩ := half_mem ht
    apply (leakage_le unit ht (proj 1 (by simp)) comm (L T x) (L T (1 - x))).trans
    have dist : x ≤ 1 / T :=
      div_le_div_of_nonneg_left zero_le_one (Nat.cast_pos.mpr ht) (by linarith)
    have left := endpoint T 0 (by simp) x hx
      (by rw [sub_zero, abs_of_nonneg hx.1]; exact dist) _ (near _ hx)
    have right := endpoint T 1 (by simp) (1 - x) hy
      (by rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg hx.1]; exact dist)
      _ (near _ hy)
    apply (add_le_add (add_le_add move left) right).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
    rw [add_mul, add_mul, ← mul_one_div]
    simp only [errorBound, Nat.add_sub_cancel, Nat.succ_sub_one]
    gcongr
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (norm_nonneg _)
  case decay =>
    intro bound m hm flat
    obtain ⟨_, _, C, hC, large⟩ := bound (m + 1) (Nat.succ_le_succ hm)
    refine ⟨C, hC, fun T ht ↦ (large T ht).2.2.trans_eq ?_⟩
    rw [Finset.sum_eq_zero, add_zero, mul_one_div, Nat.succ_sub_one]
    intro j hj
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hj
    obtain ⟨z, o⟩ := flat j lo (Nat.cast_lt.mpr (by omega))
    simp [z, o]

end ContinuousEvolutions
