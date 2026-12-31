/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module

public import ContinuousEvolutions.Matching.Cancellation

/-!
# The corrections cancel the Dyson coefficients
-/

public section
namespace ContinuousEvolutions
open Set
open scoped ContDiff
local notation "I₀" => Icc (0 : ℝ) 1
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "Op" => E →L[ℂ] E

/-- **Lemma 3.6**. (i) The recursion cancels the nth Dyson coefficient.
(ii) The nth correction has K − n derivatives and depends smoothly on H through H⁽ⁿ⁾
wherever the inverse exists. The same F serves every K and every family H.
(iii) The correction is Hermitian. -/
theorem corrections_cancel_dyson (n : ℕ) (hn : 1 ≤ n) :
    ∃ F : (Fin (n + 1) → Op) → Op,
      (∀ x, IsUnit (sincAd (x 0)) → ContDiffAt ℝ ∞ F x) ∧
      ∀ {K : ℕ}, n < K → ∀ H : ℝ → Op, IsTimeDependentHamiltonian H →
        ContDiffOn ℝ K H I₀ → IsNonAliasedFamily H → ∀ s ∈ I₀,
        dysonEndpoint (corrections H) n s = 0 ∧
        ContDiffOn ℝ (K - n : ℕ) (corrections H n) I₀ ∧
        corrections H n s = F (fun i ↦ derivOrder i H s) ∧ IsHermitian (corrections H n s) := by
  -- For (ii), the paper cites Dieudonné (8.11.2) on integrals that depend on a parameter.
  -- `reads_dyson` in `Matching.Derivatives` proves the case needed.
  obtain ⟨jets, adj⟩ := corrections_jet_and_hermitian (A := Op) n
  refine ⟨jets.choose, jets.choose_spec.1, ?_⟩
  intro K hk H herm sm spec s hs
  have na : HasInverseAverage H := ⟨herm, (isNonAliasedFamily_iff herm).mp spec⟩
  exact ⟨dysonEndpoint_corrections_eq_zero na n hn s hs, jets.regular na sm hk.le,
    jets.choose_spec.2 H na (sm.of_le (Nat.cast_le.mpr hk.le)) s hs, adj H na s hs⟩

/-- Lemma 3.6(ii) and (iii) give the regularity and Hermiticity of the corrections. -/
theorem isCorrections_corrections {K : ℕ} {H : ℝ → Op} (herm : IsTimeDependentHamiltonian H)
    (sm : ContDiffOn ℝ K H I₀) (spec : IsNonAliasedFamily H) :
    IsCorrections H (corrections H) K := by
  cases K with
  | zero => simp [IsCorrections, corrections_zero]
  | succ k =>
    refine (corrections_iff ..).mpr ⟨corrections_zero H, fun n hn le ↦ ?_⟩
    obtain ⟨_, _, corr⟩ := corrections_cancel_dyson (E := E) n hn
    have data := corr (Nat.lt_succ_of_le le) H herm sm spec
    exact ⟨fun s hs ↦ (data s hs).2.2.2, (data 0 (by norm_num)).2.1⟩

end ContinuousEvolutions
