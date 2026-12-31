/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module

public import ContinuousEvolutions.Corrections.GevreyBounds
public import ContinuousEvolutions.Statements.CorrectionBound
import all ContinuousEvolutions.Corrections.GevreyBounds

/-!
# The error in terms of the time scale
-/

public section
namespace ContinuousEvolutions
open Set
open scoped ContDiff
local notation "I₀" => Set.Icc (0 : ℝ) 1
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "Op" => E →L[ℂ] E

open GevreyBounds Comparison in
/-- **Theorem 4.5**. At each order K the time scale controls the comparison error
for every positive integer T, including the constant case. -/
theorem interiorProduct_sub_evolution_le_timeScale {K : ℕ} {H : ℝ → Op} {κ : ℝ}
    (hK : 2 ≤ K)
    (herm : IsTimeDependentHamiltonian H) (sm : ContDiffOn ℝ K H I₀)
    (spec : IsNonAliasedFamily H) (inv : IsInverseSincBound H κ)
    (T : ℕ) (ht : 1 ≤ T) :
    ‖interiorProduct (sample H) T - interiorEvolution (corrections H) K T‖ ≤
      3 * T / (40 * κ * K) * (timeScale H K κ / T) ^ K := by
  let T₀ := timeScale H K κ
  have scale : IsTimeScale H K κ T₀ := (timeScale_spec hK herm sm spec inv).1
  have hn : 0 ≤ T₀ := scale.elim (fun h ↦ h.2.ge) (fun h ↦ h.2.1.le)
  rcases subsingleton_or_nontrivial E with sub | inst
  · have kp : 0 ≤ κ := (norm_nonneg _).trans (inv 0 (by simp))
    rw [Subsingleton.elim (_ - interiorEvolution _ _ _) 0, norm_zero]
    change 0 ≤ 3 * T / (40 * κ * K) * (T₀ / T) ^ K
    positivity
  have hk := GevreyBounds.one_le (has_inverse herm spec) inv
  have kp : 1 ≤ K := by omega
  have kr : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr kp
  let Y := corrections H
  let R := taylorSum Y K I₀
  let c := 3 / (40 * κ * K)
  obtain ⟨_, comparison⟩ := interiorProduct_sub_evolution (E := E)
  obtain ⟨hy, _, estimate, _⟩ := comparison hK H herm sm spec
  obtain ⟨constant, series⟩ := norm_corrections_le hK herm sm spec inv
  have unit (s : ℝ) (hs : s ∈ I₀) : root Y K s ^ K + R ≤ c * T₀ ^ K := by
    rcases scale with ⟨hc, zero⟩ | ⟨hc, pos, eq⟩
    · have vanish n hn lt := (constant hc n hn lt).2
      have remainder : R = 0 := taylorSum_eq_zero hc vanish
      rw [root_eq_zero kp sm hy hc vanish hs, zero, remainder,
        zero_pow (Nat.ne_of_gt kp), mul_zero, add_zero]
    let A := ∑ m ∈ Finset.Icc 1 (K - 1), alpha Y s m * T₀⁻¹ ^ m
    have order : K - 1 + 1 = K := Nat.sub_add_cancel kp
    let S : JetScale := ⟨K - 1, T₀, 2 * κ * K / T₀, pos, by positivity⟩
    have weight : Jet.HasMatchedWeight S κ :=
      congrArg (fun n : ℕ ↦ 2 * κ * n / T₀) order.symm
    -- X is the Taylor polynomial of H_T − H, and ΔH is the Taylor polynomial of H − H(s).
    obtain ⟨Ĥ, ĤT, taylor, taylorT, normX⟩ := series hc S ⟨order, rfl, rfl⟩
    let X := ĤT - Ĥ
    have coeffX := (TaylorSeries.coeff_correctedTaylor_sub (X := X) taylor
      (add_sub_cancel Ĥ ĤT).symm).mp taylorT
    obtain ⟨ΔH, coeffΔ, normΔ⟩ := TaylorSeries.exists_taylorPolynomial_sub_base S
      (by rwa [order]) weight
    unfold TaylorSeries.IsCorrectionPart at coeffX
    unfold TaylorSeries.IsNonconstantPart at coeffΔ
    rw [order] at coeffX coeffΔ normΔ
    have bound : A + R / T₀ ^ K ≤ c := by
      calc
        _ ≤ _ := alpha_sum_add_taylorSum_le (X := X + ΔH) order
          (fun n j t hn hj lo ↦ by
            rw [Jet.coeff_add, ContinuousMap.add_apply, coeffX n j t hn hj, coeffΔ n j t hn hj]
            by_cases h : n = 0
            · subst n
              rw [if_pos rfl, if_pos ⟨rfl, by omega⟩, zero_add, corrections_zero]
            · rw [if_neg h, if_neg (fun h' ↦ h h'.1), add_zero]) hs
        _ ≤ ‖X‖ / K + ‖ΔH‖ / (8 * κ * K) := by
          have first := (Jet.integrated_le hk weight X).1
          have last := (Jet.integrated_le hk weight ΔH).2 fun n ↦ by
            ext t : 1
            by_cases lt : n < K
            · rw [coeffΔ n 0 t lt (by omega), if_neg (fun h ↦ h.2 rfl), ContinuousMap.zero_apply]
            · rw [Jet.coeff, dif_neg (fun h ↦ lt (by
                have := (TaylorNorm.mem_tri.mp h).1
                have : S.k + 1 = K := order
                omega))]
          rw [order] at first last
          refine le_trans ?_ (add_le_add first last)
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [← add_div, Jet.coeff_add]
          exact div_le_div_of_nonneg_right (norm_add_le _ _) (by positivity)
        _ ≤ 1 / (20 * κ) / K + 1 / (5 * κ) / (8 * κ * K) := by
          rw [normΔ.trans eq]
          exact add_le_add (div_le_div_of_nonneg_right normX (by positivity)) le_rfl
        _ ≤ c := by
          unfold c
          field_simp
          linarith only [hk]
    have small : A ≤ 1 := by
      refine (le_add_of_nonneg_right ?_).trans (bound.trans ?_)
      · exact div_nonneg (taylorSum_nonneg _ _ _) (by positivity)
      · have base : 1 ≤ κ * K := one_le_mul_of_one_le_of_one_le hk kr
        unfold c
        rw [mul_assoc]
        exact (div_le_one (by positivity)).mpr (by linarith only [base])
    have root_le : root Y K s ≤ T₀ := by
      simpa only [order] using (root_succ_spec Y (K - 1) s).2.2 _ pos small
    calc
      _ ≤ A * T₀ ^ K + R := add_le_add (root_pow_le kp pos root_le) le_rfl
      _ = (A + R / T₀ ^ K) * T₀ ^ K := by rw [add_mul, div_mul_cancel₀ _ (by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_right bound (by positivity)
  have count : (Finset.Icc 1 (T - 1)).card ≤ T := by rw [Nat.card_Icc]; omega
  apply (estimate T ht).1.trans
  calc
    _ ≤ 1 / (T : ℝ) ^ K * (T • (c * T₀ ^ K)) := by
      refine mul_le_mul_of_nonneg_left
        ((Finset.sum_le_card_nsmul _ _ (c * T₀ ^ K) ?_).trans
          (nsmul_le_nsmul_left (by unfold c; positivity) count)) (by positivity)
      intro i hi
      obtain ⟨hs, le⟩ := taylorError_le kp sm hy hi
      exact (add_le_add le_rfl le).trans (unit _ hs)
    _ = _ := by
      rw [nsmul_eq_mul, div_pow]
      unfold c T₀
      ring

end ContinuousEvolutions
