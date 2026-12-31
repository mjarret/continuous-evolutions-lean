/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module

public import ContinuousEvolutions.Corrections.Exponential
public import ContinuousEvolutions.Statements.TimeScaleBound

/-!
# Exponentially small errors for Gevrey Hamiltonians
-/

public section
namespace ContinuousEvolutions
open Set Filter Real
open scoped ContDiff
local notation "I₀" => Set.Icc (0 : ℝ) 1
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "Op" => E →L[ℂ] E

open Exponential in
/-- **Corollary 4.8**. For Gevrey Hamiltonians the power in the comparison bound
has minimum exp(−ax) at x = exp(−1)(T/c)^(1/a). Either nearest integer gives
exponential decay with prefactor T^(1−1/a). The constant c is positive whenever
the Hilbert space is nonzero. -/
theorem gevrey_comparison {H : ℝ → Op} {κ a C D : ℝ} (herm : IsTimeDependentHamiltonian H)
    (gev : IsGevreyWith a C D H) (spec : IsNonAliasedFamily H)
    (inv : IsInverseSincBound H κ) :
    let c := 2 * κ * D * (1 + 5 * κ * C)
    let x (T : ℕ) := exp (-1) * ((T : ℝ) / c) ^ (1 / a)
    (∀ K : ℕ, 2 ≤ K → ∀ T : ℕ, 1 ≤ T →
      ‖interiorProduct (sample H) T - interiorEvolution (corrections H) K T‖ ≤
        3 * T / (40 * κ * K) * (c * (K : ℝ) ^ a / T) ^ K) ∧
    (0 < c → ∀ T : ℕ, 1 ≤ T →
      IsMinOn (fun k : ℝ ↦ (c * k ^ a / T) ^ k) (Ioi 0) (x T) ∧
      (c * x T ^ a / T) ^ x T = exp (-a * x T)) ∧
    ∀ K : ℕ → ℕ, IsNearestInteger K x →
      ∃ M : ℝ, 0 < M ∧ ∀ T : ℕ, 1 ≤ T →
        ‖interiorProduct (sample H) T - interiorEvolution (corrections H) (K T) T‖ ≤
          M * ((T : ℝ) ^ (1 - 1 / a) * exp (-(a / exp 1) * ((T : ℝ) / c) ^ (1 / a))) := by
  intro c x
  obtain ⟨ha, smooth, hC, hD, bound⟩ := gev
  have sm := contDiffOn_infty.mp smooth
  have hp : 0 ≤ κ := (norm_nonneg _).trans (inv 0 (by simp))
  have kappa_pos [Nontrivial E] : 0 < κ :=
    zero_lt_one.trans_le (GevreyBounds.one_le (has_inverse herm spec) inv)
  have ap := zero_lt_one.trans_le ha
  have comparison (K : ℕ) (hK : 2 ≤ K) (T : ℕ) (ht : 1 ≤ T) :
      ‖interiorProduct (sample H) T - interiorEvolution (corrections H) K T‖ ≤
        3 * T / (40 * κ * K) * (c * (K : ℝ) ^ a / T) ^ K := by
    let T₀ := timeScale H K κ
    have scale : IsTimeScale H K κ T₀ := (timeScale_spec hK herm (sm K) spec inv).1
    have hn : 0 ≤ T₀ := scale.elim (fun h ↦ h.2.ge) (fun h ↦ h.2.1.le)
    let b := 2 * κ * D * (K : ℝ) ^ a
    have bp : 0 ≤ b := by unfold b; positivity
    have upper : T₀ ≤ c * (K : ℝ) ^ a := by
      rw [show c * (K : ℝ) ^ a = b + 5 * κ * (C * b) by unfold c b; ring]
      rcases le_or_gt T₀ b with small | big
      · exact small.trans (le_add_of_nonneg_right (by positivity))
      have pos := bp.trans_lt big
      obtain ⟨nc, _, eq⟩ := scale.resolve_left fun h ↦ pos.ne' h.2
      haveI : Nontrivial E := not_subsingleton_iff_nontrivial.mp fun h ↦
        nc fun _ _ ↦ Subsingleton.elim ..
      have hk : 0 < κ := kappa_pos
      have kp : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
      let r := b / T₀
      have geom : HasSum (fun j : ℕ ↦ r ^ (j + 1)) (r / (1 - r)) := by
        simp only [pow_succ', div_eq_mul_inv]
        exact (hasSum_geometric_of_lt_one (div_nonneg bp pos.le)
          ((div_lt_one pos).mpr big)).mul_left r
      have chain : 1 / (5 * κ) ≤ C * b / (T₀ - b) := by
        calc
          _ = scaleSum H K κ T₀ := eq.symm
          _ ≤ C * ∑ j ∈ Finset.Icc 1 K, r ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [show 2 * κ * K / T₀ = 2 * κ / T₀ * K by ring,
              show r = 2 * κ / T₀ * D * (K : ℝ) ^ a by unfold r b; ring]
            exact scale_term_le ha hC hD kp (by positivity)
              (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2) (bound j)
          _ ≤ C * ∑' j : ℕ, r ^ (j + 1) := by
            rw [UnitaryProducts.PaperProof.sum_Icc_one_eq_sum_range]
            exact mul_le_mul_of_nonneg_left (geom.summable.sum_le_tsum _
              (fun _ _ ↦ pow_nonneg (div_nonneg bp pos.le) _)) hC.le
          _ = _ := by
            rw [geom.tsum_eq, show r = b / T₀ from rfl, one_sub_div pos.ne',
              div_div_div_cancel_right₀ pos.ne', ← mul_div_assoc]
      rw [div_le_div_iff₀ (by positivity) (sub_pos.mpr big)] at chain
      linarith only [chain]
    calc
      _ ≤ 3 * T / (40 * κ * K) * (T₀ / T) ^ K :=
        interiorProduct_sub_evolution_le_timeScale hK herm (sm K) spec inv T ht
      _ ≤ _ := by gcongr
  refine ⟨comparison, fun pos T ht ↦ ?_, fun K near ↦ ?_⟩
  · have min := power_min_and_rounding ap pos (Nat.cast_pos.mpr ht)
    exact ⟨min.1, min.2.1⟩
  rcases subsingleton_or_nontrivial E with sub | inst
  · refine ⟨1, one_pos, fun T ht ↦ ?_⟩
    rw [Subsingleton.elim (_ - interiorEvolution _ _ _) 0, norm_zero]
    positivity
  have hk : 0 < κ := kappa_pos
  have hc : 0 < c := by unfold c; positivity
  have rate := isBigO_nearest (err := fun T ↦ interiorProduct (sample H) T -
      interiorEvolution (corrections H) (K T) T) ap hc hk near
    ((eventually_ge_atTop 1).mono fun T ht hK ↦ comparison _ hK T ht)
  obtain ⟨M, hM, le⟩ := Asymptotics.bound_of_isBigO_nat_atTop rate
  refine ⟨M, hM, fun T ht ↦ ?_⟩
  have tp : (0 : ℝ) < T := Nat.cast_pos.mpr ht
  have h := le (x := T) (by positivity)
  rwa [Real.norm_of_nonneg (by positivity)] at h

end ContinuousEvolutions
