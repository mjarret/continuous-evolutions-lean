/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module

public import ContinuousEvolutions.Corrections.Matching
public import ContinuousEvolutions.Corrections.JetSinc

/-!
# Norm bounds for Taylor polynomials
-/

public section
namespace ContinuousEvolutions
open Set Jet JetSeries
open Complex (I)
open scoped ContDiff
local notation "I₀" => Set.Icc (0 : ℝ) 1
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "Op" => E →L[ℂ] E

/-- **Lemma 4.3**. The truncated norms bound products, the scaled derivative, multiplication
by the exponential of iτĤ on either side, and the inverse of sinc(ad Ĥ/2). -/
theorem norm_taylorPolynomial_properties {K : ℕ} {H : ℝ → Op} {κ : ℝ}
    (hK : 2 ≤ K) (herm : IsTimeDependentHamiltonian H)
    (sm : ContDiffOn ℝ K H I₀) (spec : IsNonAliasedFamily H)
    (inv : IsInverseSincBound H κ)
    (hc : ¬ IsConstantFamily H) {S : JetScale} (hS : IsScaleOf S H K κ)
    {Ĥ : TaylorPolynomial S Op} (taylor : IsTaylorPolynomial Ĥ (Pi.single 0 H)) :
    (∀ (A B : TaylorPolynomial S Op) (n : ℕ), n < K →
      normUpTo n (A * B) ≤ normUpTo n A * normUpTo n B) ∧
    (∀ (A B : TaylorPolynomial S Op) (n : ℕ), n < K - 1 → normUpTo 0 A = 0 → normUpTo 0 B = 0 →
      normUpTo (n + 1) (A * B) ≤ normUpTo n A * normUpTo n B) ∧
    (∀ (A : TaylorPolynomial S Op) (n : ℕ), n < K - 1 →
      normUpTo (n + 1) (Jet.d (A := C(I₀, Op)) S A) ≤ 1 / (2 * κ) * normUpTo n A) ∧
    (∀ (τ : ℝ) (A : TaylorPolynomial S Op) (n : ℕ), n < K →
      normUpTo n (NormedSpace.exp ((I * τ) • Ĥ) * A) ≤ Real.exp (|τ| / (5 * κ)) * normUpTo n A ∧
      normUpTo n (A * NormedSpace.exp ((I * τ) • Ĥ)) ≤ Real.exp (|τ| / (5 * κ)) * normUpTo n A) ∧
    IsUnit (sincAd Ĥ) ∧ ∀ (A : TaylorPolynomial S Op) (n : ℕ), n < K →
      normUpTo n (Ring.inverse (sincAd Ĥ) A) ≤ 9 / 8 * κ * normUpTo n A := by
  obtain ⟨order, time, hr⟩ := hS
  subst K
  rw [← time] at hr
  refine ⟨fun A B n _ ↦ normUpTo_mul_le n A B, fun A B n _ ha hb ↦
    normUpTo_mul_succ_le (norm_eq_zero.mp ha) (norm_eq_zero.mp hb) n, fun A n _ ↦ ?_, ?_⟩
  · exact (congrArg norm (trunc_d n A)).le.trans
      ((norm_d _).trans_eq (by rw [d_factor hr]))
  let G : C(I₀, Op) := ⟨fun s ↦ H s, continuousOn_iff_continuous_restrict.mp sm.continuousOn⟩
  have hg : IsHamiltonian G := ContinuousMap.ext fun s ↦ herm s s.property
  have na := has_inverse herm spec
  haveI : Nontrivial Op := not_subsingleton_iff_nontrivial.mp fun h ↦ hc fun _ _ ↦ h.elim ..
  have hk := GevreyBounds.one_le na inv
  have size := TaylorSeries.norm_taylorPolynomial_sub_base sm hr (G := G) (fun _ ↦ rfl) taylor
  have scale := (timeScale_spec hK herm sm spec inv).1
  rw [← time] at scale
  have hΔ := (size.trans (scale.resolve_left fun h ↦ hc h.1).2.2).le
  obtain ⟨unit, bound⟩ := sinc_jet_bound (G := G)
    ⟨fun s ↦ na.nonAliased s s.property, fun s ↦ inv _ s.property⟩ hg hk hΔ
  rw [show Ĥ = mon S 0 G + (Ĥ - mon S 0 G) by abel]
  refine ⟨fun τ A n _ ↦ ?_, unit, fun A n _ ↦ bound n A⟩
  have e (Z : TaylorPolynomial S Op) : NormedSpace.exp ((I * τ) • Z) = evol Z (-τ) := by
    rw [evol, ← Complex.coe_smul, smul_smul, Complex.ofReal_neg, neg_mul_neg, mul_comm]
  rw [e, show |τ| / (5 * κ) = 1 / (5 * κ) * |-τ| by rw [abs_neg]; ring]
  exact ⟨normUpTo_evol_mul_le hg hΔ n (-τ) A, normUpTo_mul_evol_le hg hΔ n (-τ) A⟩

end ContinuousEvolutions
