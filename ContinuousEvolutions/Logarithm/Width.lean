/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Logarithm.MovingCut

/-!
# Width and arc distance

The cut leaves half the gap at each end of the interval of phases.
Conversely, a logarithm of width at most 2π − δ determines such a cut.
-/

public section
namespace ContinuousEvolutions
open Set Complex SpectralGap
open UnitaryProducts (argBranch continuousOn_argBranch)
variable {A : Type*} [CStarAlgebra A] {δ θ : ℝ} {X W : A}

/-- With clearance δ/2 at both ends the width is at most 2π − δ. -/
lemma spectralWidth_le_of_subset (ne : (spectrum ℂ X).Nonempty) (sa : IsHermitian X)
    (sub : spectrum ℝ X ⊆ Icc (θ + δ / 2) (θ + 2 * Real.pi - δ / 2)) :
    spectralWidth X ≤ 2 * Real.pi - δ := by
  rw [← sa.spectrumRestricts.algebraMap_image, image_nonempty] at ne
  calc
    spectralWidth X = Metric.diam (spectrum ℝ X) :=
      (Real.diam_eq (spectrum.isCompact X).isBounded).symm
    _ ≤ Metric.diam (Icc (θ + δ / 2) (θ + 2 * Real.pi - δ / 2)) :=
      Metric.diam_mono sub (Metric.isBounded_Icc _ _)
    _ = 2 * Real.pi - δ := by
      rw [Real.diam_Icc (nonempty_Icc.mp (ne.mono sub))]
      ring

/-- The width of X is at most 2π − δ. -/
abbrev HasWidthMargin (X : A) (δ : ℝ) : Prop := spectralWidth X ≤ 2 * Real.pi - δ

/-- A cut δ/2 below the least point leaves at least δ/2 above the greatest point. -/
lemma spectrum_subset_cut_interval (width : HasWidthMargin X δ) :
    let θ := sInf (spectrum ℝ X) - δ / 2
    spectrum ℝ X ⊆ Icc (θ + δ / 2) (θ + 2 * Real.pi - δ / 2) := by
  intro θ
  unfold HasWidthMargin spectralWidth at width
  exact (spectrum.isCompact X).isBounded.subset_Icc_sInf_sSup.trans
    (Icc_subset_Icc (by unfold θ; linarith) (by unfold θ; linarith))

/-- Functional calculus takes the exponential of −i times a Hamiltonian. -/
lemma exp_neg_I_smul_eq_cfc (sa : IsHermitian X) :
    NormedSpace.exp ((-I) • X) = cfc (fun z : ℂ ↦ exp (-I * z)) X := by
  haveI := sa.isStarNormal
  rw [← CFC.complex_exp_eq_normedSpace_exp,
    ← cfc_comp_const_mul (-I) Complex.exp X continuous_exp.continuousOn]

/-- On the real spectrum in the open turn above θ the branch recovers each phase. -/
lemma leftInvOn_branch_exp (sa : IsHermitian X)
    (inside : spectrum ℝ X ⊆ Ioo θ (θ + 2 * Real.pi)) :
    LeftInvOn (argBranch (-(θ + Real.pi))) (fun z : ℂ ↦ exp (-I * z)) (spectrum ℂ X) := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := sa.spectrumRestricts.algebraMap_image ▸ hz
  change argBranch _ (exp (-I * (x : ℂ))) = (x : ℂ)
  rw [neg_mul, mul_comm I]
  exact (branch_phase (inside hx)).2

/-- If the scalar branch recovers the spectrum, the contour integral recovers X. -/
lemma integral_eq_of_leftInvOn {α : ℝ} {K : Set ℂ} (Γ : CutContour.Contour α K)
    (sa : IsHermitian X) (unit : W ∈ unitary A) (sub : spectrum ℂ W ⊆ K)
    (eq : W = NormedSpace.exp ((-I) • X))
    (inv : LeftInvOn (argBranch α) (fun z : ℂ ↦ exp (-I * z)) (spectrum ℂ X)) :
    Γ.integral W = X := by
  rw [exp_neg_I_smul_eq_cfc sa] at eq
  let f := fun z : ℂ ↦ exp (-I * z)
  have cf : Continuous f := by unfold f; fun_prop
  have cφ := (continuousOn_argBranch α).mono (sub.trans Γ.slit)
  rw [eq, cfc_map_spectrum f _ sa.isStarNormal cf.continuousOn] at cφ
  calc
    Γ.integral W = cfc (argBranch α) W := Γ.integral_eq_cfc unit sub
    _ = cfc (argBranch α) (cfc f X) := by rw [eq]
    _ = cfc (argBranch α ∘ f) X := (cfc_comp _ _ X sa.isStarNormal cφ cf.continuousOn).symm
    _ = cfc (id : ℂ → ℂ) X := cfc_congr inv
    _ = X := cfc_id' ℂ X sa.isStarNormal

/-- For two spectral points at distance at most 2π − δ the other arc has
length at least δ. Thus arc and real distance give the same separation. -/
lemma le_angle_exp_iff (pos : 0 < δ) (sa : IsHermitian X)
    (width : HasWidthMargin X δ)
    {u v : ℂ} (hu : u ∈ spectrum ℂ X) (hv : v ∈ spectrum ℂ X) :
    δ ≤ InnerProductGeometry.angle (exp (-I * u)) (exp (-I * v)) ↔ δ ≤ dist u v := by
  obtain ⟨x, hx, rfl⟩ := sa.spectrumRestricts.algebraMap_image ▸ hu
  obtain ⟨y, hy, rfl⟩ := sa.spectrumRestricts.algebraMap_image ▸ hv
  have bounded := (spectrum.isCompact (𝕜 := ℝ) X).isBounded
  have h : |x - y| ≤ 2 * Real.pi - δ := by
    rw [← Real.dist_eq]
    exact (Metric.dist_le_diam_of_mem bounded hx hy).trans ((Real.diam_eq bounded).trans_le width)
  change δ ≤ InnerProductGeometry.angle (exp (-I * (x : ℂ))) (exp (-I * (y : ℂ))) ↔
    δ ≤ dist (x : ℂ) (y : ℂ)
  rw [neg_mul, neg_mul, mul_comm I, mul_comm I, isometry_ofReal.dist_eq, Real.dist_eq]
  change δ ≤ InnerProductGeometry.angle (phase x) (phase y) ↔ _
  rw [angle_phase_eq_min (by linarith), le_min_iff, and_iff_left (by linarith)]

end ContinuousEvolutions
