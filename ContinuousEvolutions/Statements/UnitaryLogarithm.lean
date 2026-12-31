/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module

public import ContinuousEvolutions.Preliminaries
public import ContinuousEvolutions.Logarithm.Width

/-!
# Logarithms of split unitary families
-/

public section
namespace ContinuousEvolutions
open Set Complex SpectralGap Filter
open UnitaryProducts (argBranch continuousOn_argBranch)
open scoped ContDiff
local notation "I₀" => Icc (0 : ℝ) 1
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "Op" => E →L[ℂ] E

/-- **Theorem 5.2**. A smooth unitary family is δ-split with projection P precisely when
it is the sample of a smooth Hamiltonian of width at most 2π − δ with the same split
and projection. The unitary gap is angular and the Hamiltonian gap is real. -/
theorem split_iff_logarithm {δ : ℝ} (pos : 0 < δ) {W P : ℝ → Op} (unit : IsUnitaryFamily W) :
    ContDiffOn ℝ ∞ W I₀ ∧ IsSplit InnerProductGeometry.angle W δ P ↔
      ∃ H : ℝ → Op, ContDiffOn ℝ ∞ H I₀ ∧ IsTimeDependentHamiltonian H ∧ EqOn W (sample H) I₀ ∧
        HasWidthAtMost H (2 * Real.pi - δ) ∧ IsSplit dist H δ P := by
  -- On the unit circle φ θ agrees with the branch of i log in (5.1).
  -- CutContour.phi gives that holomorphic branch in the contour parameter.
  let φ := fun θ : ℝ ↦ argBranch (-(θ + Real.pi))
  let f := fun z : ℂ ↦ exp (-I * z)
  have inside (θ : ℝ) :
      Icc (θ + δ / 2) (θ + 2 * Real.pi - δ / 2) ⊆ Ioo θ (θ + 2 * Real.pi) :=
    Icc_subset_Ioo (lt_add_of_pos_right _ (half_pos pos)) (sub_lt_self _ (half_pos pos))
  constructor
  case' mp =>
    rintro ⟨reg, S, R, split, ne, gap, proj⟩
    have h₀ : (0 : ℝ) ∈ I₀ := left_mem_Icc.mpr zero_le_one
    obtain ⟨p, start, -⟩ := exists_shortest_gap (split.compactInner 0 h₀)
      (split.compactOuter 0 h₀) (ne 0 h₀).1 (ne 0 h₀).2
      (fun _ hz ↦ spectrum.norm_eq_one_of_unitary (unit 0 h₀) (by rwa [split.cover 0 h₀]))
      (gap 0 h₀)
    obtain ⟨ends, -, cont, free⟩ := exists_continuous_gap unit split pos gap start
    let θ := fun s ↦ ((ends s).1 + (ends s).2) / 2
    have ct : ContinuousOn θ I₀ := (cont.fst.add cont.snd).div_const 2
    have clear : HasCutClearance W θ δ := midpoint_clearance unit split free
    let Γ := fun s ↦ cutContour (θ s) pos
    let H := fun s ↦ (Γ s).integral (W s)
    have sub := clear.subset_arc pos
    have log (s : ℝ) (hs : s ∈ I₀) : H s = logarithmAtCut (θ s) (W s) :=
      (Γ s).integral_eq_cfc (unit s hs) (sub s hs)
    have point (s : ℝ) (hs : s ∈ I₀) : IsNonAliasedLog (H s) (W s) ∧
        spectrum ℝ (H s) ⊆ Icc (θ s + δ / 2) (θ s + 2 * Real.pi - δ / 2) := by
      rw [log s hs]
      exact logarithmAtCut_spec (unit s hs) (inside _) (clear s hs)
    have eq : EqOn W (sample H) I₀ := fun s hs ↦
      ((sample_eq_exp H s).trans (point s hs).1.2.1).symm
    have herm : IsTimeDependentHamiltonian H := fun s hs ↦ (point s hs).1.1
    have avoid s hs := (sub s hs).trans (Γ s).slit
    have spec (s : ℝ) (hs : s ∈ I₀) : spectrum ℂ (H s) = φ (θ s) '' spectrum ℂ (W s) := by
      rw [log s hs, logarithmAtCut]
      exact cfc_map_spectrum _ _ (isStarNormal_of_mem_unitary (unit s hs))
        ((continuousOn_argBranch _).mono (avoid s hs))
    have inv (s : ℝ) (hs : s ∈ I₀) : LeftInvOn f (φ (θ s)) (spectrum ℂ (W s)) :=
      leftInvOn_exp_branch (unit s hs) _
    have groups := split.image (fun s ↦ φ (θ s)) spec (continuousOn_branch ct avoid)
      (fun s hs ↦ (inv s hs).injOn)
    have projection (s : ℝ) (hs : s ∈ I₀) :
        spectralProjection (H s) (φ (θ s) '' S s) = P s :=
      (split.spectralProjection_integral groups hs (unit s hs) (Γ s) (sub s hs) rfl rfl).trans
        (proj s hs)
    have width (s : ℝ) (hs : s ∈ I₀) : spectralWidth (H s) ≤ 2 * Real.pi - δ :=
      spectralWidth_le_of_subset (((ne s hs).1.image _).mono (groups.inner_subset s hs))
        (herm s hs) (point s hs).2
    refine ⟨H, ?smoothLog, herm, eq, width, _, _, groups,
      fun s hs ↦ ⟨(ne s hs).1.image _, (ne s hs).2.image _⟩, ?realGap, projection⟩
  case' mpr =>
    rintro ⟨H, smooth, herm, eq, width, S, R, split, ne, gap, proj⟩
    have expEq (s : ℝ) (hs : s ∈ I₀) := (eq hs).trans (sample_eq_exp H s)
    have reg : ContDiffOn ℝ ∞ W I₀ := by
      refine ContDiffOn.congr (f := fun s ↦ NormedSpace.exp ((-I) • H s)) ?_
        (fun s hs ↦ expEq s hs)
      intro s hs
      exact (NormedSpace.exp_analytic (𝕂 := ℝ) _).contDiffAt.comp_contDiffWithinAt s
        ((smooth.const_smul (-I)) s hs)
    let θ := fun s ↦ sInf (spectrum ℝ (H s)) - δ / 2
    have bounds s hs := spectrum_subset_cut_interval (width s hs)
    have inv (s : ℝ) (hs : s ∈ I₀) : LeftInvOn (φ (θ s)) f (spectrum ℂ (H s)) :=
      leftInvOn_branch_exp (herm s hs) ((bounds s hs).trans (inside _))
    have cf : Continuous f := by unfold f; fun_prop
    have cfcEq (s : ℝ) (hs : s ∈ I₀) : W s = cfc f (H s) :=
      (expEq s hs).trans (exp_neg_I_smul_eq_cfc (herm s hs))
    have spec (s : ℝ) (hs : s ∈ I₀) : spectrum ℂ (W s) = f '' spectrum ℂ (H s) := by
      rw [cfcEq s hs, cfc_map_spectrum _ _ (herm s hs).isStarNormal cf.continuousOn]
    have clear : HasCutClearance W θ δ := by
      intro s hs z hz
      obtain ⟨x, hx, rfl⟩ := spec s hs ▸ hz
      obtain ⟨y, hy, rfl⟩ := (herm s hs).spectrumRestricts.algebraMap_image ▸ hx
      refine ⟨y, bounds s hs hy, ?_⟩
      change exp (-I * (y : ℂ)) = _
      rw [neg_mul, mul_comm I]
    let Γ := fun s ↦ cutContour (θ s) pos
    have sub := clear.subset_arc pos
    have recover (s : ℝ) (hs : s ∈ I₀) : (Γ s).integral (W s) = H s :=
      integral_eq_of_leftInvOn (Γ s) (herm s hs) (unit s hs) (sub s hs) (expEq s hs) (inv s hs)
    have groups := split.image (fun _ ↦ f) spec (cf.comp continuous_snd).continuousOn
      (fun s hs ↦ (inv s hs).injOn)
    have projection (s : ℝ) (hs : s ∈ I₀) : spectralProjection (W s) (f '' S s) = P s := by
      have first := (inv s hs).image_image' (split.inner_subset s hs)
      exact (groups.spectralProjection_integral split hs (unit s hs) (Γ s) (sub s hs)
        (recover s hs).symm first.symm).symm.trans (proj s hs)
    refine ⟨reg, _, _, groups, fun s hs ↦ ⟨(ne s hs).1.image _, (ne s hs).2.image _⟩,
      ?_, projection⟩
  -- On either spectrum the same comparison gives the separation of the image groups.
  case realGap =>
    rintro s hs x hx y hy
    apply (le_angle_exp_iff pos (herm s hs) (width s hs)
      (groups.inner_subset s hs hx) (groups.outer_subset s hs hy)).mp
    change δ ≤ InnerProductGeometry.angle (f x) (f y)
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    rw [inv s hs (split.inner_subset s hs hu), inv s hs (split.outer_subset s hs hv)]
    exact gap s hs u hu v hv
  case mpr =>
    rintro s hs _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (le_angle_exp_iff pos (herm s hs) (width s hs)
      (split.inner_subset s hs hx) (split.outer_subset s hs hy)).mpr (gap s hs x hx y hy)
  case smoothLog =>
    -- Fix the cut and the contour near s. Only the resolvent varies.
    intro s hs
    have analytic := (Γ s).analyticAt_integral (sub s hs)
    refine (analytic.contDiffAt.comp_contDiffWithinAt s (reg s hs)).congr_of_eventuallyEq_of_mem
      ?_ hs
    filter_upwards [clear.locally_fixed pos ct s hs, self_mem_nhdsWithin] with t ht htJ
    exact (log t htJ).trans (ht.2.trans ((Γ s).integral_eq_cfc (unit t htJ) ht.1).symm)

end ContinuousEvolutions
