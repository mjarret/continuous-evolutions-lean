/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Matching.Smoothness
public import ContinuousEvolutions.Preliminaries

/-!
# The corrected Hamiltonian and the truncated generator
-/

@[expose] public noncomputable section
namespace ContinuousEvolutions
open Set

variable {A : Type*} [CStarAlgebra A]

/-- The corrected Hamiltonian is continuous and Hermitian. -/
theorem corrected_regular {H : ℝ → A} {Y : ℕ → ℝ → A} {K : ℕ}
    (herm : IsTimeDependentHamiltonian H)
    (hc : ContinuousOn H (Icc 0 1)) (hy : IsCorrections H Y K) (T : ℕ) :
    ContinuousOn (correctedHamiltonian Y K T) (Icc 0 1) ∧
      IsTimeDependentHamiltonian (correctedHamiltonian Y K T) := by
  have term (n : ℕ) (hn : n ∈ Finset.range K) :
      ContinuousOn (Y n) (Icc 0 1) ∧ IsTimeDependentHamiltonian (Y n) := by
    rcases n with _ | n
    · rw [hy.1]
      exact ⟨hc, herm⟩
    have mem : n + 1 ∈ Finset.Icc 1 (K - 1) := by
      rw [Finset.mem_range] at hn
      exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, by omega⟩
    exact ⟨(hy.2.2 _ mem).continuousOn, hy.2.1 _ mem⟩
  exact ⟨continuousOn_finset_sum _ fun n hn ↦ (term n hn).1.const_smul _,
    fun s hs ↦ isSelfAdjoint_sum _ fun n hn ↦
      (IsSelfAdjoint.all _).smul ((term n hn).2 s hs)⟩

/-- The order n correction has K + 1 − n derivatives when K corrections are retained. -/
theorem corrections_iff (H : ℝ → A) (Y : ℕ → ℝ → A) (K : ℕ) :
    IsCorrections H Y (K + 1) ↔ Y 0 = H ∧ ∀ l, 1 ≤ l → l ≤ K →
      IsTimeDependentHamiltonian (Y l) ∧ ContDiffOn ℝ (K + 1 - l : ℕ) (Y l) (Icc 0 1) := by
  simp only [IsCorrections, Nat.add_sub_cancel, Finset.mem_Icc, and_imp, forall_and]

/-- The same derivative count applies to every term in the Taylor sum, including Y₀. -/
theorem IsCorrections.regular {H : ℝ → A} {Y : ℕ → ℝ → A} {K : ℕ}
    (h : IsCorrections H Y (K + 1)) (sm : ContDiffOn ℝ (K + 1 : ℕ) H (Icc 0 1))
    (l : ℕ) (hl : l ≤ K) : ContDiffOn ℝ (K + 1 - l : ℕ) (Y l) (Icc 0 1) := by
  rcases l with _ | l
  · rwa [Nat.sub_zero, h.1]
  exact (((corrections_iff H Y K).mp h).2 _ (Nat.succ_pos l) hl).2

local notation "I₀" => Icc (0 : ℝ) 1

/-- The corrected Hamiltonian generates the chosen evolution on the physical interval. -/
theorem correctedEvolution_path {H : ℝ → A} {Y : ℕ → ℝ → A} {K T : ℕ}
    (herm : IsTimeDependentHamiltonian H) (hc : ContinuousOn H I₀) (hy : IsCorrections H Y K)
    (ht : 1 ≤ T) :
    IsScaledPath (correctedHamiltonian Y K T) T (correctedEvolution Y K T) := by
  obtain ⟨cg, hg⟩ := corrected_regular herm hc hy T
  have pos : (0 : ℝ) < T := Nat.cast_pos.mpr ht
  have maps : MapsTo (fun t : ℝ ↦ t / T) (Icc 0 (T : ℝ)) I₀ :=
    fun _ h ↦ ⟨div_nonneg h.1 pos.le, (div_le_one pos).mpr h.2⟩
  exact (isEvolution_evolution (cg.comp (continuousOn_id.div_const _) maps)).unitary_path
    (fun t h ↦ hg _ (maps h))

/-- **Definition 3.1**. Restarting the evolution at the left endpoint gives the
evolution on each centered unit and on the entire interior interval. -/
theorem IsScaledPath.centered_units {G U : ℝ → A} {T : ℕ} (path : IsScaledPath G T U)
    (ht : 1 ≤ T) :
    (∀ s ∈ Icc (1 / (2 * (T : ℝ))) (1 - 1 / (2 * (T : ℝ))),
      IsUnitaryPath (fun t ↦ G (t / T)) (fun t ↦ evolutionBetween U t (T * s - 1 / 2))
        (T * s - 1 / 2) (T * s + 1 / 2)) ∧
    IsUnitaryPath (fun t ↦ G (t / T)) (fun t ↦ evolutionBetween U t (1 / 2))
      (1 / 2) (T - 1 / 2) := by
  have one : (1 : ℝ) ≤ T := by exact_mod_cast ht
  have pos : (0 : ℝ) < T := zero_lt_one.trans_le one
  refine ⟨fun s hs ↦ ?_, path.segment (by norm_num) (by linarith) (by linarith)⟩
  have lo := (div_le_iff₀ (by positivity : 0 < 2 * (T : ℝ))).mp hs.1
  have hi := (div_le_iff₀ (by positivity : 0 < 2 * (T : ℝ))).mp (le_sub_comm.mp hs.2)
  exact path.segment (by linarith) (by linarith) (by linarith)

/-- The truncated generator is continuous in time. -/
theorem continuous_truncatedGenerator (Y : ℕ → ℝ → A) (K : ℕ) (T s : ℝ) :
    Continuous (truncatedGenerator Y K T s) :=
  continuous_finset_sum _ fun m _ ↦ (entry_continuous Y m s).const_smul _

/-- The real coefficients of the truncated generator preserve Hermiticity. -/
theorem isHamiltonian_truncatedGenerator {H : ℝ → A} {Y : ℕ → ℝ → A} {K : ℕ} {s : ℝ}
    (herm : IsTimeDependentHamiltonian H) (hy : IsCorrections H Y K) (hs : s ∈ I₀) (T τ : ℝ) :
    IsHamiltonian (truncatedGenerator Y K T s τ) := by
  refine isSelfAdjoint_sum _ fun m hm ↦ (IsSelfAdjoint.all _).smul ?_
  exact entry_herm (Y := Y) (by rw [hy.1]; exact herm) hs m (fun l hl ↦ hy.2.1 l
    (Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hm).2 hl)) τ

/-- **Definition 3.4**. The approximate evolution is unitary and solves the equation
for the truncated generator. -/
theorem approximateEvolution_path {H : ℝ → A} {Y : ℕ → ℝ → A} {K : ℕ} {s : ℝ}
    (herm : IsTimeDependentHamiltonian H) (hy : IsCorrections H Y K) (hs : s ∈ I₀) (T : ℝ) :
    IsUnitaryPath (truncatedGenerator Y K T s) (approximateEvolution Y K T s)
      (-1 / 2) (1 / 2) :=
  (isEvolution_evolution (continuous_truncatedGenerator Y K T s).continuousOn).unitary_path
    fun τ _ ↦ isHamiltonian_truncatedGenerator herm hy hs T τ

end ContinuousEvolutions
end
