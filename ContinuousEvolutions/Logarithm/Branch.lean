/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Matching.Spectrum
public import ContinuousEvolutions.Preliminaries.Propagator
public import ContinuousEvolutions.Logarithm.CutContour
import all ContinuousEvolutions.Preliminaries.Propagator

/-!
# The logarithm on a moving branch
-/

@[expose] public noncomputable section
namespace ContinuousEvolutions
open Set Complex Filter
open UnitaryProducts (argBranch argDomain continuousOn_argBranch)
open scoped Topology
local notation "I₀" => Icc (0 : ℝ) 1

/-- An angular clearance of δ/2, expressed by representatives in the closed turn. -/
def HasCutClearance {A : Type*} [CStarAlgebra A] (W : ℝ → A) (a : ℝ → ℝ) (δ : ℝ) : Prop :=
  ∀ s ∈ I₀, ∀ z ∈ spectrum ℂ (W s),
    ∃ x ∈ Icc (a s + δ / 2) (a s + 2 * Real.pi - δ / 2), z = exp (-(x * I))

/-- The chosen branch recovers phases in its open interval. -/
lemma branch_phase {x a : ℝ} (hx : x ∈ Ioo a (a + 2 * Real.pi)) :
    exp (-(x * I)) ∈ argDomain (-(a + Real.pi)) ∧
    argBranch (-(a + Real.pi)) (exp (-(x * I))) = (x : ℂ) := by
  have h : |-x - -(a + Real.pi)| < Real.pi :=
    abs_lt.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
  simpa only [ofReal_neg, neg_mul, neg_neg] using
    And.intro (UnitaryProducts.exp_mul_I_mem_argDomain h) (UnitaryProducts.argBranch_exp_mul_I h)

/-- The indicator of a separated spectral group is continuous on the spectrum. -/
theorem indicator_on_split {S R : Set ℂ} (cs : IsCompact S) (cr : IsCompact R)
    (dis : Disjoint S R) : ContinuousOn (S.indicator fun _ ↦ (1 : ℂ)) (S ∪ R) :=
  (continuousOn_const.congr (fun _ h ↦ indicator_of_mem h _)).union_of_isClosed
    (continuousOn_const.congr (fun _ h ↦ indicator_of_notMem (disjoint_left.mp dis.symm h) _))
    cs.isClosed cr.isClosed

open CutContour

/-- The closed arc subtended by the phases at least δ/4 from the cut at θ. -/
def spectralArc (θ δ : ℝ) : Set ℂ :=
  (fun x : ℝ ↦ exp (-((x : ℂ) * I))) '' Icc (θ + δ / 4) (θ + 2 * Real.pi - δ / 4)

/-- A positively oriented contour in the branch domain enclosing the closed arc. -/
def cutContour (θ : ℝ) {δ : ℝ} (pos : 0 < δ) :
    Contour (-(θ + Real.pi)) (spectralArc θ δ) := by
  refine Classical.choice (enclose (isCompact_Icc.image (by fun_prop)) ?_)
  rintro _ ⟨x, ⟨lo, hi⟩, rfl⟩
  exact (branch_phase (a := θ) (x := x) ⟨by linarith, by linarith⟩).1

namespace HasCutClearance
variable {A : Type*} [CStarAlgebra A] {W : ℝ → A} {a : ℝ → ℝ} {δ : ℝ}

/-- With the cut fixed near s, the same contour still encloses the spectrum
and the two branches agree there. -/
lemma locally_fixed (clear : HasCutClearance W a δ) (pos : 0 < δ)
    (ca : ContinuousOn a I₀) (s : ℝ) (hs : s ∈ I₀) :
    ∀ᶠ t in 𝓝[I₀] s, spectrum ℂ (W t) ⊆ spectralArc (a s) δ ∧
      logarithmAtCut (a t) (W t) = logarithmAtCut (a s) (W t) := by
  have near : ∀ᶠ t in 𝓝[I₀] s, |a s - a t| < δ / 4 :=
    (continuousWithinAt_const.sub (ca s hs)).abs.eventually_lt continuousWithinAt_const
      (by simpa using (show 0 < δ / 4 by positivity))
  filter_upwards [near, self_mem_nhdsWithin] with t ht htJ
  obtain ⟨l, r⟩ := abs_lt.mp ht
  constructor
  · intro z hz
    obtain ⟨x, ⟨lo, hi⟩, eq⟩ := clear t htJ z hz
    exact ⟨x, ⟨by linarith, by linarith⟩, eq.symm⟩
  refine cfc_congr fun z hz ↦ ?_
  obtain ⟨x, ⟨lo, hi⟩, rfl⟩ := clear t htJ z hz
  exact (branch_phase (x := x) (a := a t) ⟨by linarith, by linarith⟩).2.trans
    (branch_phase (x := x) (a := a s) ⟨by linarith, by linarith⟩).2.symm

/-- The contour at the cut encloses the spectrum. -/
lemma subset_arc (clear : HasCutClearance W a δ) (pos : 0 < δ) (s : ℝ) (hs : s ∈ I₀) :
    spectrum ℂ (W s) ⊆ spectralArc (a s) δ := by
  intro z hz
  obtain ⟨x, ⟨lo, hi⟩, eq⟩ := clear s hs z hz
  exact ⟨x, ⟨by linarith, by linarith⟩, eq.symm⟩

end HasCutClearance

variable {A : Type*} [CStarAlgebra A] {W H : ℝ → A} {S R U V : ℝ → Set ℂ}

/-- At every s in [0,1] the spectrum of W(s) avoids the cut at the angle a(s). -/
abbrev AvoidsCut (W : ℝ → A) (a : ℝ → ℝ) : Prop :=
  ∀ s ∈ I₀, spectrum ℂ (W s) ⊆ argDomain (-(a s + Real.pi))

/-- The branch varies continuously on the graph of the spectrum. -/
lemma continuousOn_branch {a : ℝ → ℝ} (ca : ContinuousOn a I₀)
    (avoid : AvoidsCut W a) :
    ContinuousOn (fun p : unitInterval × ℂ ↦ argBranch (-(a p.1 + Real.pi)) p.2)
      {p | p.2 ∈ spectrum ℂ (W p.1)} := by
  let c (p : unitInterval × ℂ) := -(a p.1 + Real.pi)
  have cc : Continuous c := ((ca.restrict.comp continuous_fst).add continuous_const).neg
  have rot : Continuous (fun q : unitInterval × ℂ ↦ q.2 * exp (-(c q : ℂ) * I)) :=
    continuous_snd.mul (continuous_exp.comp ((continuous_ofReal.comp cc).neg.mul continuous_const))
  exact ((continuous_ofReal.comp cc).continuousOn.add
    (continuous_ofReal.comp_continuousOn (continuousOn_arg.comp rot.continuousOn
      (fun p hp ↦ avoid _ p.1.2 hp)))).neg

/-- If compact sets S(s) vary continuously in the Hausdorff sense on [0,1] and f is continuous
on their graph, then the images of S(s) under f(s,·) also vary continuously in this sense. -/
private lemma IsHausdorffContinuousOn.image {f : ℝ → ℂ → ℂ}
    (hc : IsHausdorffContinuousOn S) (hs : ∀ s ∈ I₀, IsCompact (S s))
    (cf : ContinuousOn (fun p : unitInterval × ℂ ↦ f p.1 p.2) (sheetGraph S)) :
    IsHausdorffContinuousOn (fun s ↦ f s '' S s) := by
  intro s h ε he
  obtain ⟨r, hr, near⟩ := Metric.uniformContinuousOn_iff.mp
    ((compact_graph hc hs).uniformContinuousOn_of_continuous cf) ε he
  filter_upwards [hc s h r hr, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s hr)] with t ht htime hd
  have d : dist t s < r := hd
  constructor
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨v, hv, dv⟩ := ht.1 z hz
    exact ⟨_, ⟨v, hv, rfl⟩, near (⟨t, htime⟩, z) hz (⟨s, h⟩, v) hv (max_lt d dv)⟩
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨z, hz, dz⟩ := ht.2 v hv
    exact ⟨_, ⟨z, hz, rfl⟩, near (⟨s, h⟩, v) hv (⟨t, htime⟩, z) hz
      (max_lt ((dist_comm t s) ▸ d : dist s t < r) dz)⟩

/-- Exponentiation inverts the branch on the unitary spectrum. -/
lemma leftInvOn_exp_branch {X : A} (unit : X ∈ unitary A) (α : ℝ) :
    LeftInvOn (fun z : ℂ ↦ exp (-I * z)) (argBranch α) (spectrum ℂ X) :=
  fun _ hz ↦ UnitaryProducts.exp_neg_I_mul_argBranch (spectrum.norm_eq_one_of_unitary unit hz)

namespace IsSpectralPartition

/-- The first spectral group lies in the spectrum. -/
lemma inner_subset (h : IsSpectralPartition W S R) (s : ℝ) (hs : s ∈ I₀) :
    S s ⊆ spectrum ℂ (W s) := (h.cover s hs).symm ▸ subset_union_left

/-- The second spectral group lies in the spectrum. -/
lemma outer_subset (h : IsSpectralPartition W S R) (s : ℝ) (hs : s ∈ I₀) :
    R s ⊆ spectrum ℂ (W s) := (h.cover s hs).symm ▸ subset_union_right

/-- At every s in [0,1] the spectrum of H(s) is the image of the spectrum of W(s) under f(s). -/
abbrev HasImageSpectrum (H W : ℝ → A) (f : ℝ → ℂ → ℂ) : Prop :=
  ∀ s ∈ I₀, spectrum ℂ (H s) = f s '' spectrum ℂ (W s)

/-- A continuous map on the spectral graph that is injective on each spectrum
takes the two groups to a partition of the image spectrum. -/
lemma image (h : IsSpectralPartition W S R) (f : ℝ → ℂ → ℂ)
    (spec : HasImageSpectrum H W f)
    (cf : ContinuousOn (fun p : unitInterval × ℂ ↦ f p.1 p.2)
      {p | p.2 ∈ spectrum ℂ (W p.1)})
    (inj : ∀ s ∈ I₀, InjOn (f s) (spectrum ℂ (W s))) :
    IsSpectralPartition H (fun s ↦ f s '' S s) (fun s ↦ f s '' R s) := by
  have cont (s : ℝ) (hs : s ∈ I₀) : ContinuousOn (f s) (spectrum ℂ (W s)) :=
    cf.comp (s := spectrum ℂ (W s)) (f := fun z ↦ ((⟨s, hs⟩ : unitInterval), z))
      (by fun_prop) (fun _ hz ↦ hz)
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_, ?_, ?_, fun s hs ↦ ?_⟩
  · rw [spec s hs, h.cover s hs, image_union]
  · exact (h.compactInner s hs).image_of_continuousOn ((cont s hs).mono (h.inner_subset s hs))
  · exact (h.compactOuter s hs).image_of_continuousOn ((cont s hs).mono (h.outer_subset s hs))
  · exact h.continuousInner.image h.compactInner (cf.mono fun p hp ↦ h.inner_subset _ p.1.2 hp)
  · exact h.continuousOuter.image h.compactOuter (cf.mono fun p hp ↦ h.outer_subset _ p.1.2 hp)
  · exact (h.disjoint s hs).image (inj s hs) (h.inner_subset s hs) (h.outer_subset s hs)

/-- Functional calculus preserves the projection for the image of the first group
under the branch of the logarithm. -/
lemma spectralProjection_integral (h : IsSpectralPartition W S R)
    (lift : IsSpectralPartition H U V) {s : ℝ} (hs : s ∈ I₀) (unit : W s ∈ unitary A)
    {α : ℝ} {K : Set ℂ} (Γ : Contour α K) (sub : spectrum ℂ (W s) ⊆ K)
    (eq : H s = Γ.integral (W s)) (first : U s = argBranch α '' S s) :
    spectralProjection (H s) (U s) = spectralProjection (W s) (S s) := by
  classical
  have normal := isStarNormal_of_mem_unitary unit
  have cf := (continuousOn_argBranch α).mono (sub.trans Γ.slit)
  have log := eq.trans (Γ.integral_eq_cfc unit sub)
  have ci : ContinuousOn ((U s).indicator fun _ ↦ (1 : ℂ)) (argBranch α '' spectrum ℂ (W s)) := by
    rw [← cfc_map_spectrum _ _ normal cf, ← log, lift.cover s hs]
    exact indicator_on_split (lift.compactInner s hs) (lift.compactOuter s hs) (lift.disjoint s hs)
  have inv := leftInvOn_exp_branch unit α
  rw [log, spectralProjection, spectralProjection, ← cfc_comp _ _ _ normal ci cf, first]
  refine cfc_congr fun z hz ↦ ?_
  simp only [Function.comp_apply, indicator_apply, inv.injOn.mem_image_iff (h.inner_subset s hs) hz]

end IsSpectralPartition

end ContinuousEvolutions
end
