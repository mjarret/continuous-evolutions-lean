/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module

public import ContinuousEvolutions.Corrections.Matching
public import ContinuousEvolutions.Corrections.Substitution

/-!
# The size of the corrections
-/

public section
namespace ContinuousEvolutions
open Set
open scoped ContDiff
local notation "I₀" => Set.Icc (0 : ℝ) 1
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "Op" => E →L[ℂ] E

open JetSeries in
/-- **Lemma 4.4**. For constant H the corrections and their retained derivatives vanish.
Otherwise the Taylor polynomials of H and H_T differ by at most 1/(20κ) in norm. -/
theorem norm_corrections_le {K : ℕ} {H : ℝ → Op} {κ : ℝ}
    (hK : 2 ≤ K) (herm : IsTimeDependentHamiltonian H)
    (sm : ContDiffOn ℝ K H I₀) (spec : IsNonAliasedFamily H)
    (inv : IsInverseSincBound H κ) :
    (IsConstantFamily H → ∀ n : ℕ, 1 ≤ n → n < K →
      EqOn (corrections H n) 0 I₀ ∧
      ∀ j : ℕ, n + j ≤ K → ‖derivOrder j (corrections H n)‖∞ = 0) ∧
    (¬ IsConstantFamily H → ∀ S : JetScale, IsScaleOf S H K κ →
      ∃ Ĥ ĤT : TaylorPolynomial S Op, IsTaylorPolynomial Ĥ (Pi.single 0 H) ∧
        IsTaylorPolynomial ĤT (corrections H) ∧ ‖ĤT - Ĥ‖ ≤ 1 / (20 * κ)) := by
  constructor
  · intro hc n hn _
    obtain ⟨zero, deriv⟩ := corrections_eq_zero_of_constant hc n hn
    exact ⟨zero, fun j _ ↦ deriv j⟩
  rintro hc S ⟨order, time, hr⟩
  subst K
  have na := has_inverse herm spec
  haveI : Nontrivial Op := not_subsingleton_iff_nontrivial.mp fun h ↦ hc fun _ _ ↦ h.elim ..
  have hk := GevreyBounds.one_le na inv
  have scale := (timeScale_spec hK herm sm spec inv).1
  rw [← time] at scale hr
  have size := (scale.resolve_left fun h ↦ hc h.1).2.2
  let G : C(I₀, Op) := ⟨fun s ↦ H s, continuousOn_iff_continuous_restrict.mp sm.continuousOn⟩
  have hg : IsHamiltonian G := ContinuousMap.ext fun s ↦ herm s s.property
  have sinc : HasSincInverse G κ :=
    ⟨fun s ↦ na.nonAliased s s.property, fun s ↦ inv _ s.property⟩
  -- Lemma 3.6(i) gives equality of the two evolutions at every displaced center.
  have cancel : TaylorSeries.CancelDyson H (S.k + 1) := by
    intro n hn lt s hs
    obtain ⟨_, _, corr⟩ := corrections_cancel_dyson (E := E) n hn
    exact (corr lt H herm sm spec s hs).1
  -- ΔH is the Taylor polynomial of H − H(s), and X is the Taylor polynomial of H_T − H.
  obtain ⟨ΔH, X, coeff, posΔ, _, input, matchH⟩ :=
    TaylorSeries.exists_matched_taylorPolynomials S na sm hr (G := G) (fun _ ↦ rfl) cancel
  obtain ⟨Ĥ, taylor⟩ := TaylorSeries.exists_isTaylorPolynomial S sm hr
  refine ⟨Ĥ, Ĥ + X, taylor, (TaylorSeries.coeff_correctedTaylor_sub taylor rfl).mpr coeff, ?_⟩
  rw [add_sub_cancel_left]
  have posX : HasOrderAtLeast (S.k + 2) X := by
    rintro ⟨_ | n, j⟩ hp lt
    · have le := (TaylorNorm.mem_tri.mp hp).2
      exact ContinuousMap.ext fun s ↦ (coeff 0 j s (Nat.succ_pos _) le).trans (if_pos rfl)
    · simp only [Nat.mul_succ] at lt
      omega
  exact norm_correction_of_match sinc hg hk
    (fun Z ↦ (Jet.norm_d Z).trans_eq (by rw [Jet.d_factor hr]))
    ⟨posΔ, posX, matchH⟩ (input.trans size).le

end ContinuousEvolutions
