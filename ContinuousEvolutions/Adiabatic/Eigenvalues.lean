/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Adiabatic.DerivativeBounds
public import ContinuousEvolutions.Adiabatic.Separation
public import ContinuousEvolutions.Adiabatic.Leakage

/-!
# Eigenvalue paths and vanishing derivatives of the spectral projection
-/

@[expose] public noncomputable section
namespace ContinuousEvolutions
open Set Filter Superadiabatic
open scoped ContDiff Topology
local notation "I₀" => Icc (0 : ℝ) 1

namespace SpectralGroups

/-- Finitely many continuous paths form a Hausdorff-continuous set. -/
private theorem paths_continuous {ι : Type*} [Finite ι] {l : ι → ℝ → ℂ}
    (cont : ∀ i, ContinuousOn (l i) I₀) (I : Set ι) :
    IsHausdorffContinuousOn (fun s ↦ (fun i ↦ l i s) '' I) := by
  intro s hs ε he
  have near : ∀ᶠ t in 𝓝[I₀] s, ∀ i, dist (l i t) (l i s) < ε :=
    eventually_all.mpr fun i ↦ Metric.tendsto_nhds.mp (cont i s hs) ε he
  filter_upwards [near] with t ht
  constructor
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨_, ⟨i, hi, rfl⟩, ht i⟩
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨_, ⟨i, hi, rfl⟩, (dist_comm _ _).trans_lt (ht i)⟩

/-- Two groups of eigenvalue paths that never meet split the spectrum. -/
theorem paths_split {A : Type*} [CStarAlgebra A] {W : ℝ → A}
    {ι : Type*} [Finite ι] {l : ι → ℝ → ℂ} {I : Set ι} (paths : HasSplitEigenvaluePaths W l I) :
    IsSpectralPartition W (fun s ↦ (fun i ↦ l i s) '' I) (fun s ↦ (fun i ↦ l i s) '' Iᶜ) where
  cover s hs := by rw [paths.spectrum_eq s hs, ← image_union, union_compl_self, image_univ]
  compactInner _ _ := (toFinite _).isCompact
  compactOuter _ _ := (toFinite _).isCompact
  continuousInner := paths_continuous paths.continuous I
  continuousOuter := paths_continuous paths.continuous Iᶜ
  disjoint s hs := disjoint_left.mpr (by
    rintro _ ⟨i, hi, rfl⟩ ⟨j, hj, eq⟩
    exact paths.separate s hs i hi j hj eq.symm)

variable {A : Type*} [CStarAlgebra A]

/-- At every s in [0,1] the operator P(s) is the spectral projection of W(s) for the group S(s). -/
abbrev IsProjectionFor (P W : ℝ → A) (S : ℝ → Set ℂ) : Prop :=
  ∀ s ∈ I₀, P s = spectralProjection (W s) (S s)

/-- If all derivatives of W vanish at an end, so do those of its spectral projection:
a derivative commutes with W and exchanges the ranges of P and 1 - P. -/
theorem projection_flat {W P : ℝ → A} {S : ℝ → Set ℂ} {e : ℝ} (he : e ∈ I₀)
    (unit : W e ∈ unitary A) (w : ContDiffOn ℝ ∞ W I₀) (p : ContDiffOn ℝ ∞ P I₀)
    (eq : IsProjectionFor P W S)
    (idem : ∀ s ∈ I₀, IsIdempotentElem (P s))
    (flat : VanishesFromOne fun j ↦ iteratedDerivWithin j W I₀ e) (j : ℕ) (hj : 1 ≤ j) :
    derivOrder j P e = 0 := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  have ud := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
  have pj : ContDiffWithinAt ℝ j P I₀ e := (contDiffOn_infty.mp p j) e he
  let X := derivOrder j P e
  have lower (i : ℕ) (hi : 1 ≤ i) (lt : i < j) : iteratedDerivWithin i P I₀ e = 0 := ih i lt hi
  have comW : Commute (W e) X := by
    have comm (s) (hs : s ∈ I₀) : Commute (P s) (W s) := by
      rw [eq s hs]
      exact (commute_spectralProjection _ _).symm
    apply Commute.symm
    change X * W e = W e * X
    rw [← sub_eq_zero, ← adjointMap_apply, commutator_derivative p w comm he]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have zero : iteratedDerivWithin i W I₀ e = 0 := flat i (Finset.mem_Icc.mp hi).1
    rw [derivOrder, zero, adjointMap_apply, zero_mul, mul_zero,
      sub_zero, smul_zero]
  have comS : Commute (star (W e)) X :=
    Commute.units_inv_left (u := Unitary.toUnits ⟨W e, unit⟩) comW
  have comP : P e * X = X * P e := by
    rw [eq e he]
    exact (comW.cfc comS _).eq
  have off : X = P e * X + X * P e := by
    have h : EqOn P (P * P) I₀ := fun s hs ↦ (idem s hs).symm
    have d := iteratedDerivWithin_congr (n := j) h he
    rw [iteratedDerivWithin_mul he ud pj pj, Finset.sum_range_succ, Finset.sum_eq_single_of_mem 0
      (Finset.mem_range.mpr hj)] at d
    · simpa [X] using d
    · intro i hi ne
      have := Finset.mem_range.mp hi
      rw [lower i (by omega) this, mul_zero, zero_mul]
  have zero : P e * X = 0 := by
    have h := congrArg (P e * ·) off
    simp only [mul_add] at h
    rw [← comP, ← mul_assoc, idem e he] at h
    exact left_eq_add.mp h
  change X = 0
  rw [off, ← comP, zero, add_zero]

end SpectralGroups

end ContinuousEvolutions
end
