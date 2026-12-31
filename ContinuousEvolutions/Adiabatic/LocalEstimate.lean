/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Adiabatic.Freezing
public import ContinuousEvolutions.Adiabatic.Nenciu

/-!
# Comparing the projections at a fixed center

The same local formula reads the rescaled derivatives of H and of its block diagonal
part. In the latter case it returns P(s). Local Lipschitz continuity bounds the
difference between the two projections by the difference between the two inputs.
-/

@[expose] public noncomputable section
namespace ContinuousEvolutions.Superadiabatic
open Set Filter
open scoped ContDiff Topology
local notation "I₀" => Icc (0 : ℝ) 1
variable {A : Type*} [CStarAlgebra A] {b s : ℝ} {k : ℕ}

/-- The corrected Hamiltonian with z in place of 1/T and K = k + 1. -/
def perturbed (H : ℝ → A) (k : ℕ) (x : ℝ × ℝ) :=
  ∑ n ∈ Finset.range (k + 1), x.1 ^ n • corrections H n x.2

/-- At z = 0 only the uncorrected Hamiltonian remains. -/
lemma perturbed_zero (H : ℝ → A) (k : ℕ) (s : ℝ) : perturbed H k (0, s) = H s := by
  simp [perturbed, Finset.sum_range_succ', corrections_zero]

/-- The corrections through order k of the Hamiltonian rescaled by z sum to the corrected
Hamiltonian with parameter z at the rescaled time. -/
private lemma corrected_rescaling {H : ℝ → A} (na : HasInverseAverage H)
    (sm : ContDiffOn ℝ ∞ H I₀) (k : ℕ) {x : ℝ × ℝ} (d : IsRescaling (shrink x) x.1) :
    EqOn (correctedSum k (H ∘ shrink x)) (fun t ↦ perturbed H k (x.1, shrink x t)) I₀ := by
  intro t ht
  exact Finset.sum_congr rfl fun j _ ↦ by
    simpa only [one_mul, mul_one] using
      corrections_scale na sm d (X := 1) (fun _ _ ↦ Commute.one_left _) j t ht

/-- For parameters z = 1/T in [0,b], R is the spectral projection of the corrected Hamiltonian of H
and Q is a spectral projection of Nenciu's partial sum. Both are P at z = 0. -/
structure IsDressing (H P : ℝ → A) (k : ℕ) (R Q : ℝ × ℝ → A) (b : ℝ) : Prop where
  /-- Each H(s) is a Hamiltonian for which sinc(ad H(s)/2) is invertible. -/
  inverse : HasInverseAverage H
  /-- The family H is smooth. -/
  hamiltonian : ContDiffOn ℝ ∞ H I₀
  /-- The projection P(s) depends continuously on s. -/
  continuous : ContinuousOn P I₀
  /-- The parameter z = 1/T ranges over [0,b] with b ≤ 1. -/
  le : b ≤ 1
  /-- The corrected Hamiltonian and its spectral projection R are smooth. -/
  regular : IsRegular (perturbed H k) R b
  /-- At z = 0 the projection R is P. -/
  base : ∀ s ∈ I₀, R (0, s) = P s
  /-- The projection Q is smooth. -/
  smooth : ContDiffOn ℝ ∞ Q (rectangle b)
  /-- Q is the spectral projection of Nenciu’s partial sum. -/
  spec : ∀ x ∈ rectangle b, IsSpectral (partialSum (perturbed H k) R k x) (Q x)
  /-- At z = 0 the projection Q is P. -/
  initial : ∀ s ∈ I₀, Q (0, s) = P s

section
variable {H P : ℝ → A} {R Q : ℝ × ℝ → A}

/-- The sum of Nenciu’s coefficients through order k for the rescaled Hamiltonian and projection is
the partial sum with parameter z at the rescaled time. -/
private lemma rescaled_sum (h : IsDressing H P k R Q b)
    {x : ℝ × ℝ} (hx : x ∈ rectangle b) {t : ℝ} (ht : t ∈ I₀) :
    (∑ j ∈ Finset.range (k + 1), coefficient (correctedSum k (H ∘ shrink x))
      (fun u ↦ R (x.1, shrink x u)) j t) =
        partialSum (perturbed H k) R k (x.1, shrink x t) := by
  have d := shrink_rescaling h.le hx
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact coefficient_scale (H := fun u ↦ perturbed H k (x.1, u)) (P := fun u ↦ R (x.1, u))
    d (corrected_rescaling h.inverse h.hamiltonian k d)
    (fun n ↦ smooth_slice (h.regular.smooth_entry n) hx.1) j ht

/-- At parameter zero P is the spectral projection of H. -/
lemma IsDressing.original (h : IsDressing H P k R Q b) (hs : s ∈ I₀) :
    IsSpectral (H s) (P s) := by
  have spec := h.regular.spec (0, s) ⟨⟨le_rfl, h.regular.pos.le⟩, hs⟩
  rwa [perturbed_zero, h.base s hs] at spec

/-- The projection P(s) is the spectral projection of P(s) itself for an isolated
part of its spectrum. -/
private lemma initial_spec (h : IsDressing H P k R Q b) (hs : s ∈ I₀) :
    IsSpectral (P s) (P s) := by
  have spec := h.spec (0, s) ⟨⟨le_rfl, h.regular.pos.le⟩, hs⟩
  rwa [partialSum_zero, h.initial s hs, h.base s hs] at spec

/-- For the rescaled Hamiltonian and for its diagonal part, the sum of the corrections and Nenciu’s
sum are Hermitian and commute with the orthogonal projections assigned to them. -/
private lemma projection_conditions (h : IsDressing H P k R Q b)
    {i : (ℝ × ℝ) × Bool} (hi : i.1 ∈ rectangle b)
    (inv : HasInverseAverage (comparisonCurve H P i))
    (reg : ContDiffOn ℝ ∞ (comparisonCurve H P i) I₀) :
    let G := correctedSum k (comparisonCurve H P i)
    let B := comparisonProjection R P i
    let V := comparisonProjection Q P i
    ∀ t ∈ I₀, (IsHamiltonian (G t) ∧ IsStarProjection (B t) ∧ Commute (G t) (B t)) ∧
      IsHamiltonian (∑ j ∈ Finset.range (k + 1), coefficient G B j t) ∧
      IsStarProjection (V t) ∧ Commute (∑ j ∈ Finset.range (k + 1), coefficient G B j t) (V t) := by
  intro G B V t ht
  have d := shrink_rescaling h.le hi
  have p := (h.original hi.2).proj
  by_cases c : i.2 = true
  · have mem : (i.1.1, shrink i.1 t) ∈ rectangle b := ⟨hi.1, d.maps ht⟩
    have r := h.regular.spec _ mem
    have q := h.spec _ mem
    simp only [G, B, V, comparisonProjection, comparisonCurve, c, if_true]
    rw [rescaled_sum h hi ht, corrected_rescaling h.inverse h.hamiltonian k d ht]
    exact ⟨⟨r.herm, r.proj, r.comm⟩, q.herm, q.proj, q.comm⟩
  have comm (u) (_ : u ∈ I₀) : Commute (P i.1.2) (comparisonCurve H P i u) := by
    rw [comparisonCurve, if_neg c]
    exact commute_diagonal p _
  simp only [B, V, comparisonProjection, if_neg c, sum_constant]
  refine ⟨⟨?_, p, commute_correctedSum inv reg comm k ht⟩, p.2, p, Commute.refl _⟩
  refine isSelfAdjoint_sum _ fun j _ ↦ ?_
  cases j with
  | zero => rw [corrections_zero]; exact inv.herm _ ht
  | succ j => exact (corrections_jet_and_hermitian _).2 _ inv t ht

end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Nontrivial E]
variable {H P : ℝ → E →L[ℂ] E} {R Q : ℝ × ℝ → E →L[ℂ] E}

/-- Near (0,s) one smooth function of the first 2k derivatives gives Q for the rescaled Hamiltonian
and the frozen projection P for its diagonal part. Its value at the constant Hamiltonian H(s)
is P(s). -/
private lemma local_formula (h : IsDressing H P k R Q b) (hs : s ∈ I₀) :
    HasFormula (comparisonFilter b s) (comparisonCurve H P) (H s) (k + k)
      (comparisonProjection Q P) (P s) := by
  have spec := h.original hs
  have lim := comparisonCurve_limit h.le hs h.hamiltonian h.continuous spec.comm
  have reg := regular_curves h.le h.inverse h.hamiltonian (fun _ ht ↦ (h.original ht).proj) hs lim
  have inv := reg.mono fun _ hi ↦ hi.1
  have smooth := reg.mono fun _ hi ↦ hi.2
  have gen := correctedSum_formula k (h.inverse.herm s hs) (h.inverse.nonAliased s hs) inv smooth
  have cond := ((comparison_mem b s).and reg).mono fun i hi ↦
    projection_conditions h hi.1 hi.2.1 hi.2.2
  have pr := gen.projection lim spec
    (comparisonProjection_limit h.regular.pos h.le hs h.regular.projection.continuousOn
      h.continuous (h.base s hs))
    (cond.mono fun _ h t ht ↦ (h t ht).1)
  exact (HasFormula.series ⟨lim, smooth, gen, pr, spec⟩).projection lim (initial_spec h hs)
    (comparisonProjection_limit h.regular.pos h.le hs h.smooth.continuousOn h.continuous
      (h.initial s hs))
    (cond.mono fun _ h t ht ↦ (h t ht).2)

/-- The weighted sum of the off-diagonal parts of the first 2k derivatives of H. -/
def offDiagonalSum (H P : ℝ → A) (k : ℕ) (x : ℝ × ℝ) :=
  ∑ j ∈ Finset.Icc 1 (k + k), x.1 ^ j * ‖adjointMap (derivOrder j H x.2) (P x.2)‖

/-- Near (0,s) the distance from Q to P is at most a constant times the weighted sum of the
commutators of P with the first 2k derivatives of H. -/
private lemma local_bound (h : IsDressing H P k R Q b) (hs : s ∈ I₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝[rectangle b] (0, s),
      ‖Q x - P x.2‖ ≤ C * offDiagonalSum H P k x := by
  obtain ⟨F, df, _, eq⟩ := local_formula h hs
  obtain ⟨L, U, hu, lip⟩ := (df.of_le (by simp : 1 ≤ ∞)).exists_lipschitzOnWith
  have lim := comparisonCurve_limit h.le hs h.hamiltonian h.continuous (h.original hs).comm
  have near := (lim (k + k)).eventually_mem hu
  have good := eventually_prod_principal_iff.mp (eq.and (eventually_prod_principal_iff.mp near))
  refine ⟨max 1 L, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, good] with x hx gx
  have d := shrink_rescaling h.le hx
  let v (u : Bool) := derivatives (k + k) (comparisonCurve H P (x, u)) x.2
  have value : Q x = F (v true) := by
    simpa only [comparisonProjection, if_true, shrink_self, Prod.mk.eta] using
      (gx true trivial).1 _ hx.2
  have frozen : P x.2 = F (v false) := (gx false trivial).1 _ hx.2
  have mem (u : Bool) : v u ∈ U := (gx u trivial).2 _ hx.2
  have pos := hx.1.1
  calc
    _ = ‖F (v true) - F (v false)‖ := congrArg norm (congrArg₂ (· - ·) value frozen)
    _ ≤ L * ‖v true - v false‖ := lip.norm_sub_le (mem true) (mem false)
    _ ≤ _ := by
      apply mul_le_mul (le_max_right ..) _ (norm_nonneg _) (by positivity)
      have nn : 0 ≤ offDiagonalSum H P k x := by unfold offDiagonalSum; positivity
      apply (pi_norm_le_iff_of_nonneg nn).mpr
      intro j
      rw [Pi.sub_apply]
      change ‖derivOrder j (H ∘ shrink x) x.2 -
        derivOrder j (diagonal (P x.2) ∘ H ∘ shrink x) x.2‖ ≤ _
      rw [derivOrder_map _ (h.hamiltonian.comp d.smooth d.maps) hx.2,
        d.derivOrder_comp h.hamiltonian j hx.2]
      beta_reduce
      rw [shrink_self, map_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity),
        norm_offDiagonal (h.original hx.2).proj]
      by_cases zero : j.val = 0
      · simp only [zero, derivOrder, iteratedDerivWithin_zero, adjointMap_apply,
          (h.original hx.2).comm.eq, sub_self, norm_zero, mul_zero]
        exact nn
      exact Finset.single_le_sum
        (f := fun j ↦ x.1 ^ j * ‖adjointMap (derivOrder j H x.2) (P x.2)‖)
        (fun _ _ ↦ by positivity) (Finset.mem_Icc.mpr
          ⟨Nat.one_le_iff_ne_zero.mpr zero, Nat.le_of_lt_succ j.isLt⟩)

/-- Compactness makes the local Lipschitz constants uniform in s. -/
theorem offDiagonal_estimate (h : IsDressing H P k R Q b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝[Icc 0 b] 0, ∀ s ∈ I₀,
      ‖Q (z, s) - P s‖ ≤ C * offDiagonalSum H P k (z, s) := by
  let prop (S : Set ℝ) := ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝[Icc 0 b] 0, ∀ s ∈ S,
    ‖Q (z, s) - P s‖ ≤ C * offDiagonalSum H P k (z, s)
  refine isCompact_Icc.induction_on (p := prop) ⟨1, one_pos, by simp⟩ ?_ ?_ ?_
  · rintro _ _ sub ⟨C, hc, bound⟩
    exact ⟨C, hc, bound.mono fun _ hz s hs ↦ hz s (sub hs)⟩
  · rintro _ _ ⟨C, hc, u⟩ ⟨D, _, v⟩
    refine ⟨max C D, lt_max_of_lt_left hc, ?_⟩
    filter_upwards [u, v, self_mem_nhdsWithin] with z hz gz mem s hs
    have pos : 0 ≤ z := mem.1
    have nn : 0 ≤ offDiagonalSum H P k (z, s) := by unfold offDiagonalSum; dsimp; positivity
    rcases hs with hs | hs
    · exact (hz s hs).trans (mul_le_mul_of_nonneg_right (le_max_left ..) nn)
    exact (gz s hs).trans (mul_le_mul_of_nonneg_right (le_max_right ..) nn)
  intro s hs
  obtain ⟨C, hc, bound⟩ := local_bound h hs
  rw [rectangle, nhdsWithin_prod_eq, eventually_prod_iff] at bound
  obtain ⟨a, ha, u, hu, bound⟩ := bound
  exact ⟨{t | u t}, hu, C, hc, ha.mono fun _ hz _ ht ↦ bound hz ht⟩

end
end ContinuousEvolutions.Superadiabatic
end
