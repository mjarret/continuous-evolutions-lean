/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Adiabatic.Nenciu
public import ContinuousEvolutions.Logarithm

/-!
# The split for the corrected Hamiltonian

The smooth corrections are independent of the inverse run time. Their polynomial
therefore varies smoothly on a compact rectangle, and at zero it is H. The spectral
group of H continues over a common interval of parameters.
-/

@[expose] public noncomputable section
namespace ContinuousEvolutions.Superadiabatic
open Set
open scoped ContDiff
local notation "I₀" => Icc (0 : ℝ) 1
variable {A : Type*} [CStarAlgebra A] {δ b : ℝ} {H P : ℝ → A}

/-- The corrected Hamiltonian with z in place of 1/T and K = k + 1. -/
def perturbed (H : ℝ → A) (k : ℕ) (x : ℝ × ℝ) :=
  ∑ n ∈ Finset.range (k + 1), x.1 ^ n • corrections H n x.2

/-- At z = 0 only the uncorrected Hamiltonian remains. -/
lemma perturbed_zero (H : ℝ → A) (k : ℕ) (s : ℝ) : perturbed H k (0, s) = H s := by
  simp [perturbed, Finset.sum_range_succ', corrections_zero]

/-- A split into nonempty spectral groups excludes the zero Hilbert space. -/
lemma nontrivial_of_split {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {H P : ℝ → E →L[ℂ] E} (gap : IsSplit dist H δ P) : Nontrivial E := by
  rcases subsingleton_or_nontrivial E with sub | inst
  · obtain ⟨S, R, part, ne, _⟩ := gap
    have h := (ne 0 (by simp)).1.mono (subset_union_left (t := R 0))
    rw [← part.cover 0 (by simp), spectrum.of_subsingleton] at h
    exact h.elim fun _ hz ↦ False.elim hz
  exact inst

/-- Spectral width strictly below 2π excludes aliasing. -/
lemma isNonAliased_of_width {X : A} (pos : 0 < δ) (hw : HasWidthMargin X δ) :
    IsNonAliased X := by
  intro x hx y hy k hk eq
  have cs : IsCompact (spectrum ℝ X) := spectrum.isCompact X
  have h : |x - y| ≤ spectralWidth X := by
    unfold spectralWidth
    exact abs_sub_le_iff.mpr ⟨sub_le_sub (le_csSup cs.bddAbove hx) (csInf_le cs.bddBelow hy),
      sub_le_sub (le_csSup cs.bddAbove hy) (csInf_le cs.bddBelow hx)⟩
  have big : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  rw [eq, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h
  linarith [le_mul_of_one_le_right (by positivity : 0 ≤ 2 * Real.pi) big]

/-- At parameter zero the family G is H. -/
abbrev StartsAt (G : ℝ × ℝ → A) (H : ℝ → A) : Prop := ∀ s ∈ I₀, G (0, s) = H s

/-- The split at zero yields a regular family on a common parameter interval. -/
theorem regular_of_split [Nontrivial A] (pos : 0 < δ) (gap : IsSplit dist H δ P)
    {G : ℝ × ℝ → A} (sm : ContDiffOn ℝ ∞ G (rectangle 1))
    (herm : IsHamiltonianOn G (rectangle 1)) (base : StartsAt G H) :
    ∃ b ∈ Ioc (0 : ℝ) 1, ∃ R, IsRegular G R b ∧ ∀ s ∈ I₀, R (0, s) = P s := by
  obtain ⟨S, V, part, _, sep, value⟩ := gap
  obtain ⟨a, ha, R, sr, spec, init⟩ := spectral_family one_pos sm herm pos part.continuousInner
    (by
      rintro s hs z ⟨hz, out⟩ w hw
      rw [base s hs, part.cover s hs] at hz
      rw [dist_comm]
      exact sep s hs w hw z (hz.resolve_left out))
  have sub : rectangle a ⊆ rectangle 1 := prod_mono (Icc_subset_Icc_right ha.2) Subset.rfl
  refine ⟨a, ha, R, ⟨ha.1, sm.mono sub, sr, spec⟩, fun s hs ↦ ?_⟩
  rw [init s hs, base s hs, value s hs]

/-- The spectral projection of the split Hamiltonian is smooth and orthogonal. -/
theorem spectral_projection_regular [Nontrivial A] (pos : 0 < δ) (gap : IsSplit dist H δ P)
    (sm : ContDiffOn ℝ ∞ H I₀) (herm : IsTimeDependentHamiltonian H) :
    ContDiffOn ℝ ∞ P I₀ ∧ ∀ s ∈ I₀, IsStarProjection (P s) := by
  obtain ⟨a, ha, R, h, base⟩ := regular_of_split pos gap (G := fun x ↦ H x.2)
    (sm.comp contDiffOn_snd fun _ hx ↦ hx.2) (fun _ hx ↦ herm _ hx.2) (fun _ _ ↦ rfl)
  have hz : (0 : ℝ) ∈ Icc 0 a := ⟨le_rfl, ha.1.le⟩
  refine ⟨(smooth_slice h.projection hz).congr (fun s hs ↦ (base s hs).symm), fun s hs ↦ ?_⟩
  rw [← base s hs]
  exact (h.spec _ ⟨hz, hs⟩).proj

/-- The sum defining the corrected Hamiltonian is smooth and Hermitian on the rectangle. -/
theorem perturbed_regular {k : ℕ} (herm : IsTimeDependentHamiltonian H)
    (hy : IsCorrections H (corrections H) (k + 1))
    (sm : ∀ n, ContDiffOn ℝ ∞ (corrections H n) I₀) :
    ContDiffOn ℝ ∞ (perturbed H k) (rectangle 1) ∧
      ∀ x ∈ rectangle 1, IsHamiltonian (perturbed H k x) := by
  refine ⟨ContDiffOn.sum fun n _ ↦ (contDiffOn_fst.pow n).smul
    ((sm n).comp contDiffOn_snd fun _ hx ↦ hx.2), ?_⟩
  intro x hx
  refine isSelfAdjoint_sum _ fun n hn ↦ (IsSelfAdjoint.all _).smul ?_
  rcases n with _ | n
  · rw [hy.1]
    exact herm _ hx.2
  exact hy.2.1 _ (Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Finset.mem_range_succ_iff.mp hn⟩) _ hx.2

end ContinuousEvolutions.Superadiabatic
