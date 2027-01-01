/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module

public import ContinuousEvolutions.Adiabatic.Eigenvalues
public import ContinuousEvolutions.Adiabatic.Expansion
public import ContinuousEvolutions.Statements.CoefficientBound

/-!
# Adiabatic transport by the product
-/

public section
namespace ContinuousEvolutions
open Set Filter Superadiabatic
open scoped ContDiff Topology
local notation "I₀" => Icc (0 : ℝ) 1
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "Op" => E →L[ℂ] E

/-- **Theorem 6.2**. The interior product carries orthogonal projections between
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
    let V (T : ℕ) := correctedEvolution (corrections H) (k + 2) T
    have evol {T : ℕ} (ht : 1 ≤ T) (hz : 1 / (T : ℝ) ∈ Icc 0 b) {t₀ t₁ : ℝ}
        (h₀ : t₀ ∈ Icc (0 : ℝ) T) (h₁ : t₁ ∈ Icc (0 : ℝ) T) (le : t₀ ≤ t₁) :
        transportError (evolutionBetween (V T) t₁ t₀) (pT T (t₀ / T)) (pT T (t₁ / T)) ≤
          (t₁ - t₀) * (C * (1 / (T : ℝ)) ^ (k + 2)) := by
      obtain ⟨cg, hermG⟩ := corrected_regular herm reg.continuousOn hy T
      have path := correctedEvolution_path herm reg.continuousOn hy ht
      exact transportError_of_defect ht cg hermG path (smooth_slice dq hz)
        (fun s hs ↦ defect (1 / (T : ℝ), s) ⟨hz, hs⟩) h₀ h₁ le
    have carry (T : ℕ) (ht : 1 ≤ T) (hz : 1 / (T : ℝ) ∈ Icc 0 b) :
        transportError (interiorProduct W T) (pT T (1 / (2 * T))) (pT T (1 - 1 / (2 * T))) ≤
          (M + C) / (T : ℝ) ^ (k + 1) := by
      have tp : (0 : ℝ) < T := Nat.cast_pos.mpr ht
      have one : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr ht
      have full := evol ht hz (t₀ := 1 / 2) (t₁ := T - 1 / 2) ⟨by norm_num, by linarith⟩
        ⟨by linarith, by linarith⟩ (by linarith)
      rw [show (1 / 2 : ℝ) / T = 1 / (2 * T) by rw [div_div],
        show ((T : ℝ) - 1 / 2) / T = 1 - 1 / (2 * T) by field_simp] at full
      have size : ((T : ℝ) - 1 / 2 - 1 / 2) * (C * (1 / (T : ℝ)) ^ (k + 2)) ≤
          C / (T : ℝ) ^ (k + 1) := by
        refine (mul_le_mul_of_nonneg_right (by linarith : (T : ℝ) - 1 / 2 - 1 / 2 ≤ T)
          (by positivity)).trans_eq ?_
        rw [pow_succ, one_div_pow]
        field_simp
      have samples : interiorProduct W T = interiorProduct (sample H) T :=
        congrArg (orderedProd (T - 1)) (funext fun i ↦ eq (interior_mem ht i))
      have diff := (transfer T ht).2 _ _ (sq (1 / T, _) ⟨hz, (half_mem ht).1⟩).proj
        (sq (1 / T, _) ⟨hz, (half_mem ht).2⟩).proj
      rw [samples, add_div]
      exact (sub_le_iff_le_add.mp ((le_abs_self _).trans diff)).trans
        (add_le_add (run T ht) (full.trans size))
    -- (ii) One factor W(s) also carries the projection. Compare the coefficients of T⁻ⁿ.
    have unitCarry (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : CarriesUnit W Q (k + 2) s := by
      obtain ⟨B, hB, each⟩ := Comparison.exists_uniform_bound (K := k + 1) (sm _) hy
      refine ⟨B + C, by positivity, ?_⟩
      have zero := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
      have half : Tendsto (fun T : ℕ ↦ 1 / (2 * (T : ℝ))) atTop (𝓝 0) := by
        simpa [mul_comm] using zero.div_const 2
      filter_upwards [(inverse_time hb.1).eventually self_mem_nhdsWithin, eventually_ge_atTop 1,
        half.eventually (ge_mem_nhds hs.1), half.eventually (ge_mem_nhds (sub_pos.mpr hs.2))]
        with T hz ht lo hi
      have tp : (0 : ℝ) < T := Nat.cast_pos.mpr ht
      have cen : s ∈ Icc (1 / (2 * (T : ℝ))) (1 - 1 / (2 * (T : ℝ))) := ⟨lo, by linarith⟩
      have mem : s ∈ I₀ := Ioo_subset_Icc_self hs
      have e₀ : ((T : ℝ) * s - 1 / 2) / T = s + -1 / 2 * (1 / (T : ℝ)) := by field_simp; ring
      have e₁ : ((T : ℝ) * s + 1 / 2) / T = s + 1 / 2 * (1 / (T : ℝ)) := by field_simp
      have h : 1 / 2 * (1 / (T : ℝ)) = 1 / (2 * (T : ℝ)) := by rw [one_div_mul_one_div]
      have m₀ : s + -1 / 2 * (1 / (T : ℝ)) ∈ I₀ := ⟨by linarith, by linarith [hs.2, hz.1]⟩
      have m₁ : s + 1 / 2 * (1 / (T : ℝ)) ∈ I₀ := ⟨by linarith [hs.1, hz.1], by linarith⟩
      have r₀ := (div_le_one tp).mp (e₀.trans_le m₀.2)
      have r₁ := (div_le_one tp).mp (e₁.trans_le m₁.2)
      have l₀ : 0 ≤ (T : ℝ) * s - 1 / 2 := by
        linarith [(div_le_iff₀ (by positivity)).mp lo]
      have unitary := evol ht hz ⟨l₀, r₀⟩ ⟨by linarith, r₁⟩ (by linarith)
      rw [e₀, e₁, show (T : ℝ) * s + 1 / 2 - (T * s - 1 / 2) = 1 by ring, one_mul] at unitary
      have near := (norm_sample_sub_unitEvolution hk herm (sm _) spec ht cen).trans
        (mul_le_mul_of_nonneg_left (each T s cen) (by positivity))
      rw [← one_div_pow, mul_comm] at near
      have diff := transfer_of_comparison (X := sample H s)
        (Y := unitEvolution (corrections H) (k + 2) T s) (sq (1 / T, _) ⟨hz, m₀⟩).proj
        (sq (1 / T, _) ⟨hz, m₁⟩).proj
      rw [eq mem, add_mul]
      exact (sub_le_iff_le_add.mp ((le_abs_self _).trans diff)).trans (add_le_add near unitary)
    have idem (x) (hx : x ∈ rectangle b) : Q x * Q x = Q x := (sq x hx).proj.1
    let p (n : ℕ) : ℝ → Op := if n = 0 then P else parameterCoeff b Q n
    have coeff (n : ℕ) {s : ℝ} (hs : s ∈ I₀) : parameterCoeff b Q n s = p n s := by
      rcases n with _ | n
      · rw [parameterCoeff_zero]
        exact (start s hs).trans (base s hs)
      rfl
    have jets (j n : ℕ) {s : ℝ} (hs : s ∈ I₀) :
        derivOrder j (parameterCoeff b Q n) s = derivOrder j (p n) s :=
      iteratedDerivWithin_congr (fun _ ht ↦ coeff n ht) hs
    have equations {n : ℕ} (hn : 1 ≤ n) (hK : n < k + 2) {s : ℝ} (hs : s ∈ I₀) :=
      coefficient_equations hb.1 smooth dq idem unitCarry hn hK s hs
    obtain ⟨G, hG, size⟩ := coefficient_bound (P := p) (K := k + 2) smooth unit pos split
      (fun n _ _ ↦ (smooth_parameterCoeff hb.1 dq n).congr fun s hs ↦ (coeff n hs).symm)
      (fun n hn hK s hs ↦ by simpa only [coeff _ hs, jets _ _ hs] using (equations hn hK hs).1)
      (fun n hn hK s hs ↦ by simpa only [coeff _ hs] using (equations hn hK hs).2)
    obtain ⟨D, hd, close⟩ := distance_of_coefficients hb.1 dq
      (fun s hs ↦ (start s hs).trans (base s hs)) hG fun n hn hK s hs ↦
        (congrArg norm (coeff n hs)).trans_le (by simpa [p] using size n hn hK s hs)
    obtain ⟨N, large⟩ := eventually_atTop.mp
      ((inverse_time hb.1).eventually self_mem_nhdsWithin)
    -- For the finitely many other T take Π_T = P.
    let L (T : ℕ) := if N ≤ T then pT T else P
    have orth (T : ℕ) (_ : 1 ≤ T) (s : ℝ) (hs : s ∈ I₀) : IsStarProjection (L T s) := by
      unfold L
      split
      · next hn => exact (sq (1 / T, s) ⟨(large T hn), hs⟩).proj
      exact proj s hs
    let B := max (M + C) (2 * (N : ℝ) ^ (k + 1))
    have hb' : 0 < B := by unfold B; positivity
    have bound (T : ℕ) (ht : 1 ≤ T) :
        transportError (interiorProduct W T) (L T (1 / (2 * T))) (L T (1 - 1 / (2 * T))) ≤
          B / (T : ℝ) ^ (k + 1) ∧ ∀ s ∈ I₀, ‖L T s - P s‖ ≤ D * errorBound P k T s := by
      unfold L
      split
      · next hn =>
        exact ⟨(carry T ht (large T hn)).trans
          (div_le_div_of_nonneg_right (le_max_left ..) (by positivity)), close T ht (large T hn)⟩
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
