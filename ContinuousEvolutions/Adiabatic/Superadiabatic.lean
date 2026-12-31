/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Adiabatic.Riesz
public import ContinuousEvolutions.Preliminaries.Propagator

/-!
# Fixed contours in Nenciu’s recursion

The Riesz projection and the integral in (2.3) use the same circles.
Both are smooth near an isolated spectral group.
-/

@[expose] public noncomputable section
namespace ContinuousEvolutions.Superadiabatic
open Set Filter
open scoped Topology ContDiff
variable {A : Type*} [CStarAlgebra A]

/-- The indicator gives an orthogonal projection commuting with the operator. -/
theorem spectralProjection_properties {F : A} (hn : IsStarNormal F) (U : Set ℂ)
    (hc : ContinuousOn (U.indicator fun _ => (1 : ℂ)) (spectrum ℂ F)) :
    IsStarProjection (spectralProjection F U) ∧ Commute F (spectralProjection F U) := by
  let f := U.indicator fun _ => (1 : ℂ)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change cfc f F * cfc f F = cfc f F
    rw [← cfc_mul f f F hc hc]
    refine cfc_congr fun z _ ↦ ?_
    by_cases h : z ∈ U <;> simp [f, h]
  · change star (cfc f F) = cfc f F
    rw [← cfc_star]
    refine cfc_congr fun z _ ↦ ?_
    by_cases h : z ∈ U <;> simp [f, h]
  · simpa only [cfc_id ℂ F hn] using (cfc_commute_cfc (id : ℂ → ℂ) f F)

/-- P is the spectral projection of H for an isolated part of its spectrum. -/
structure IsSpectral (H P : A) : Prop where
  /-- P is an orthogonal projection. -/
  proj : IsStarProjection P
  /-- H preserves the two subspaces of P. -/
  comm : Commute H P
  /-- The Hamiltonian is Hermitian. -/
  herm : IsHamiltonian H
  /-- P is the spectral projection for a compact set S at a positive distance from a set R, and
  S ∪ R contains the spectra of all nearby Hamiltonians. -/
  isolated : ∃ S R : Set ℝ, IsCompact S ∧ (∃ d > 0, ∀ x ∈ S, ∀ y ∈ R, d ≤ |x - y|) ∧
    P = spectralProjection H (Complex.re ⁻¹' S) ∧
    ∀ᶠ V in 𝓝 H, IsHamiltonian V → ∀ z ∈ spectrum ℂ V, z.re ∈ S ∪ R

/-- Γ avoids the spectrum and selects the spectral projection within 1/2 of P. -/
structure IsRieszContour (H P : A) (Γ : List WeightedContour) : Prop where
  /-- No contour meets the spectrum of H. -/
  off : ∀ γ ∈ Γ, ∀ t, γ.path t ∉ spectrum ℂ H
  /-- The Riesz integral is an orthogonal projection. -/
  proj : IsStarProjection (riesz Γ H)
  /-- The Riesz projection commutes with everything that commutes with H. -/
  central : ∀ X, Commute H X → Commute (riesz Γ H) X
  /-- The Riesz projection is within 1/2 of P. -/
  close : dist (riesz Γ H) P < 1 / 2

/-- Two commuting orthogonal projections at distance less than one are equal. -/
private lemma eq_of_close {P Q : A} (p : IsStarProjection P) (q : IsStarProjection Q)
    (comm : Commute P Q) (close : dist P Q < 1) : P = Q := by
  have cancel {X Y : A} (hx : IsStarProjection X) (hy : IsStarProjection Y)
      (c : Commute Y X) (d : dist X Y < 1) : X = X * Y := by
    rw [dist_eq_norm] at d
    apply (Units.oneSub _ d).isUnit.mul_left_cancel
    rw [Units.val_oneSub, ← mul_assoc, sub_mul, one_mul, sub_mul, hx.1.eq, c.eq,
      sub_sub_cancel, mul_assoc, hy.1.eq]
  rw [cancel p q comm.symm close, comm.eq, ← cancel q p comm (by rwa [dist_comm])]

/-- The circles that isolate P stay fixed for all nearby Hamiltonians. -/
theorem IsSpectral.fixed {H P : A} (spec : IsSpectral H P) :
    ∃ Γ, ContDiffAt ℝ ∞ (riesz Γ) H ∧ riesz Γ H = P ∧
      ∀ᶠ x : A × A in 𝓝 (H, P), IsHamiltonian x.1 → IsRieszContour x.1 x.2 Γ := by
  obtain ⟨S, R, compact, ⟨d, pos, gap⟩, val, near⟩ := spec.isolated
  obtain ⟨Γ, formula⟩ := exists_riesz_formula (A := A) compact pos gap
  obtain ⟨_, an, _, base⟩ := formula H spec.herm (near.self_of_nhds spec.herm)
  have init := base.trans val.symm
  refine ⟨Γ, an.contDiffAt, init, ?_⟩
  have c : ContinuousAt (fun x : A × A ↦ dist (riesz Γ x.1) x.2) (H, P) :=
    (show ContinuousAt (riesz Γ ∘ Prod.fst) (H, P) from
      an.continuousAt.comp continuousAt_fst).dist continuousAt_snd
  have lt : dist (riesz Γ H) P < 1 / 2 := by rw [init, dist_self]; norm_num
  filter_upwards [continuousAt_fst.eventually near, c.eventually (gt_mem_nhds lt)]
    with x hx close herm
  obtain ⟨off, _, cg, eq⟩ := formula _ herm (hx herm)
  refine ⟨off, ?_, fun X comm ↦ ?_, close⟩
  · rw [eq]
    exact (spectralProjection_properties herm.isStarNormal _ cg).1
  rw [eq]
  exact comm.cfc (by rw [herm.star_eq]; exact comm) _

/-- The fixed circles give the unique nearby commuting projection. -/
theorem IsSpectral.branch {H P : A} (spec : IsSpectral H P) :
    ∃ f : A → A, ContDiffAt ℝ ∞ f H ∧ f H = P ∧ ∀ᶠ x : A × A in 𝓝 (H, P),
      IsHamiltonian x.1 → IsStarProjection x.2 → Commute x.1 x.2 → f x.1 = x.2 := by
  obtain ⟨Γ, smooth, eq, near⟩ := spec.fixed
  refine ⟨riesz Γ, smooth, eq, ?_⟩
  filter_upwards [near] with x hx herm proj comm
  have h := hx herm
  exact eq_of_close h.proj proj (h.central _ comm) (h.close.trans (by norm_num))

/-- In Nenciu’s (2.3) the resolvent is (H − z)⁻¹. With (z − H)⁻¹ and positive
circles the middle factor is [P,B] = P B (1−P) − (1−P) B P. The recursion
multiplies this normalized integral by i, giving the factor 1/(2π).
The Hermitian part extends this formula to an open set of operator pairs.
The contour is any one whose Riesz projection is close to P. The value does not depend
on it (`IsRieszContour.nenciuIntegral_eq`), and it is zero if there is no such contour. -/
def nenciuIntegral (H P : A) : A →L[ℂ] A := by
  classical
  let V : A := selfAdjointPart ℝ H
  exact if h : ∃ Γ, IsRieszContour V P Γ then
    insertion h.choose V ∘L adjointMap (riesz h.choose V) else 0

/-- Every contour for the selected group gives the same integral in (2.3). -/
lemma IsRieszContour.nenciuIntegral_eq {H P : A} {Γ : List WeightedContour}
    (cut : IsRieszContour H P Γ) (herm : IsHamiltonian H) :
    nenciuIntegral H P = adjointMap (riesz Γ H) ∘L insertion Γ H := by
  classical
  have ex : ∃ Δ, IsRieszContour H P Δ := ⟨Γ, cut⟩
  have other := ex.choose_spec
  have same : riesz ex.choose H = riesz Γ H :=
    eq_of_close other.proj cut.proj (other.central _ (cut.central H (Commute.refl H)).symm)
      ((dist_triangle_right _ _ P).trans_lt (by linarith [other.close, cut.close]))
  have move : Commute (insertion ex.choose H) (adjointMap (riesz Γ H)) := by
    apply Commute.list_sum_left
    intro L hL
    obtain ⟨γ, mem, rfl⟩ := List.mem_map.mp hL
    exact ContinuousLinearMap.ext (γ.doubleIntegral_adjoint (other.off γ mem)
      (cut.central H (Commute.refl H)).symm)
  simp only [nenciuIntegral, herm.coe_selfAdjointPart_apply ℝ, dif_pos ex, same]
  rw [← ContinuousLinearMap.mul_def, move.eq, ContinuousLinearMap.mul_def]
  ext B
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← sub_eq_zero, ← map_sub]
  apply sub_eq_zero.mpr
  apply cut.central
  apply sub_eq_zero.mp
  rw [← adjointMap_apply, map_sub, (insertion_spec other.off).2, (insertion_spec cut.off).2,
    same, sub_self]

/-- Fixing Γ makes Nenciu’s integral a smooth function of the Hamiltonian and projection. -/
lemma IsSpectral.smooth_nenciuIntegral {H P : A} (spec : IsSpectral H P) :
    ContDiffAt ℝ ∞ (fun x : A × A ↦ nenciuIntegral x.1 x.2) (H, P) := by
  obtain ⟨Γ, df, _, near⟩ := spec.fixed
  let V (x : A × A) : A := selfAdjointPart ℝ x.1
  have base : V (H, P) = H := spec.herm.coe_selfAdjointPart_apply ℝ
  have dv : ContDiffAt ℝ ∞ V (H, P) := by
    simp only [V, selfAdjointPart_apply_coe, ← starL'_apply ℝ]
    fun_prop
  have dm := (insertion_spec (near.self_of_nhds spec.herm).off).1
  have d : ContDiffAt ℝ ∞ (fun X ↦ adjointMap (riesz Γ X) ∘L insertion Γ X) H := by
    change ContDiffAt ℝ ∞ (fun X ↦ adjointMap (riesz Γ X) * insertion Γ X) H
    let L := ContinuousLinearMap.mul ℂ A
    exact (((L - L.flip).restrictScalars ℝ).contDiff.contDiffAt.comp H df).mul dm
  have tend : Tendsto (fun x ↦ (V x, x.2)) (𝓝 (H, P)) (𝓝 (H, P)) := by
    simpa only [base] using (dv.continuousAt.prodMk_nhds continuousAt_snd)
  rw [← base] at d
  apply (d.comp (H, P) dv).congr_of_eventuallyEq
  filter_upwards [tend.eventually near] with x hx
  have herm : IsHamiltonian (V x) := (selfAdjointPart ℝ x.1).property
  have eq : nenciuIntegral (V x) x.2 = adjointMap (riesz Γ (V x)) ∘L insertion Γ (V x) :=
    (hx herm).nenciuIntegral_eq herm
  unfold nenciuIntegral at eq
  dsimp only at eq
  rw [herm.coe_selfAdjointPart_apply ℝ] at eq
  exact eq

/-- Every operator commuting with H commutes with its spectral projection. -/
lemma IsSpectral.central {H P X : A} (spec : IsSpectral H P) (eq : adjointMap H X = 0) :
    adjointMap P X = 0 := by
  obtain ⟨Γ, _, val, near⟩ := spec.fixed
  rw [← val, adjointMap_apply]
  exact sub_eq_zero.mpr ((near.self_of_nhds spec.herm).central X (sub_eq_zero.mp eq)).eq

/-- The integral of R B R solves [H,X] = [P,B]. Nenciu’s off-diagonal term is i[P,X]. -/
lemma IsSpectral.nenciuIntegral_spec {H P : A} (spec : IsSpectral H P) (B : A) :
    ∃ X, adjointMap H X = adjointMap P B ∧ nenciuIntegral H P B = adjointMap P X := by
  obtain ⟨Γ, _, eq, near⟩ := spec.fixed
  have cut := near.self_of_nhds spec.herm
  rw [cut.nenciuIntegral_eq spec.herm, eq]
  exact ⟨insertion Γ H B, ((insertion_spec cut.off).2 B).trans (by rw [eq]), rfl⟩

end ContinuousEvolutions.Superadiabatic
end
