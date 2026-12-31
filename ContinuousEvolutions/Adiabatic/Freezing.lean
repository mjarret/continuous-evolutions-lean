/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Adiabatic.JetFormula

/-!
# Freezing the spectral projection

At the center s the block diagonal part of H relative to P(s) agrees with H(s).
Its corrections commute with P(s), and all positive projection coefficients vanish.
-/

@[expose] public noncomputable section
namespace ContinuousEvolutions.Superadiabatic
open Set Filter
open scoped ContDiff Topology
local notation "I₀" => Icc (0 : ℝ) 1
variable {A : Type*} [CStarAlgebra A] {b s : ℝ} {H P : ℝ → A}

/-- Removing the off-diagonal blocks subtracts the double commutator. -/
def diagonal (p : A) : A →L[ℝ] A :=
  let D := (adjointMap p).restrictScalars ℝ
  1 - D * D

/-- The part of X commuting with p is X − [[X,p],p]. -/
lemma diagonal_apply (p X : A) :
    diagonal p X = X - adjointMap (adjointMap X p) p := by
  change X - adjointMap p (adjointMap p X) = _
  simp only [adjointMap_apply, mul_sub, sub_mul]
  abel

/-- At the center the diagonal part is the whole Hamiltonian. -/
lemma diagonal_eq {p X : A} (c : Commute X p) : diagonal p X = X := by
  rw [diagonal_apply, adjointMap_apply X p, c.eq, sub_self, adjointMap_apply, zero_mul,
    mul_zero, sub_self, sub_zero]

/-- The two diagonal blocks commute with the frozen projection. -/
lemma commute_diagonal {p : A} (hp : IsStarProjection p) (X : A) : Commute p (diagonal p X) := by
  rw [diagonal_apply, adjointMap_apply, adjointMap_apply]
  change p * _ = _ * p
  simp only [mul_sub, sub_mul, ← mul_assoc, hp.1.eq]
  simp only [mul_assoc, hp.1.eq]
  abel

/-- Removing the off-diagonal blocks preserves Hermiticity. -/
lemma hermitian_diagonal {p X : A} (hp : IsStarProjection p) (hx : IsHamiltonian X) :
    IsHamiltonian (diagonal p X) := by
  rw [diagonal_apply]
  apply IsSelfAdjoint.sub hx
  change star _ = _
  simp only [adjointMap_apply, star_sub, star_mul, hp.2.star_eq, hx.star_eq, mul_sub, sub_mul]
  abel

/-- The two commutators with an orthogonal projection have equal norms. -/
lemma norm_offDiagonal {p : A} (hp : IsStarProjection p) (X : A) :
    ‖X - diagonal p X‖ = ‖adjointMap X p‖ := by
  have eq : adjointMap (adjointMap X p) p = -((2 * p - 1) * adjointMap X p) := by
    simp only [adjointMap_apply, two_mul, sub_mul, mul_sub, add_mul, one_mul, ← mul_assoc, hp.1.eq]
    rw [mul_assoc X p p, hp.1.eq]
    abel
  rw [diagonal_apply, sub_sub_cancel, eq, norm_neg,
    CStarRing.norm_mem_unitary_mul _ hp.two_mul_sub_one_mem_unitary]

/-- All corrections of the block diagonal Hamiltonian commute with p. -/
lemma commute_correctedSum {p : A} (na : HasInverseAverage H) (sm : ContDiffOn ℝ ∞ H I₀)
    (com : ∀ t ∈ I₀, Commute p (H t)) (k : ℕ) (hs : s ∈ I₀) :
    Commute (correctedSum k H s) p := by
  symm
  apply Commute.sum_right
  intro n _
  have h : IsRescaling id 1 := ⟨mapsTo_id _, contDiffOn_id, fun _ _ ↦ hasDerivWithinAt_id ..⟩
  simpa only [Function.comp_id, id_eq, one_pow, one_smul] using
    corrections_scale na sm h com n s hs

/-- A constant initial projection makes every positive coefficient zero. -/
lemma sum_constant (H : ℝ → A) (p : A) (k : ℕ) (t : ℝ) :
    (∑ n ∈ Finset.range (k + 1), coefficient H (fun _ ↦ p) n t) = p := by
  have eq (n : ℕ) : coefficient H (fun _ ↦ p) n = fun _ ↦ if n = 0 then p else 0 := by
    induction n using Nat.caseStrongRecOn with
    | zero => simp [coefficient]
    | ind n ih =>
      rw [coefficient]
      funext x
      have zero (m : Fin n) : coefficient H (fun _ ↦ p) (m.val + 1) x = 0 := by
        rw [ih _ m.isLt, if_neg (Nat.succ_ne_zero _)]
      have d (v : A) : derivWithin (fun _ ↦ v) I₀ x = 0 := congrFun (derivWithin_const I₀ v) x
      simp [nenciuTerm, zero, ih n le_rfl, d]
  simp [eq]

/-- Rescale time around s by the factor z. -/
def shrink (x : ℝ × ℝ) (t : ℝ) := x.2 + x.1 * (t - x.2)

/-- The rescaling fixes the center. -/
lemma shrink_self (x : ℝ × ℝ) : shrink x x.2 = x.2 := by simp [shrink]

/-- For 0 ≤ z ≤ 1 the rescaled interval lies in the unit interval. -/
lemma shrink_rescaling (le : b ≤ 1) {x : ℝ × ℝ} (hx : x ∈ rectangle b) :
    IsRescaling (shrink x) x.1 := by
  refine ⟨?_, by unfold shrink; fun_prop, fun t _ ↦ ?_⟩
  · intro t ht
    rw [shrink, show x.2 + x.1 * (t - x.2) = (1 - x.1) • x.2 + x.1 • t by
      simp only [smul_eq_mul]; ring]
    exact convex_Icc 0 1 hx.2 ht (sub_nonneg.mpr (hx.1.2.trans le)) hx.1.1 (sub_add_cancel ..)
  simpa only [id_eq, mul_one] using
    (((hasDerivWithinAt_id t I₀).sub_const x.2).const_mul x.1).const_add x.2

/-- The two inputs to the local formula are the rescaled Hamiltonian and its
diagonal part with the projection held fixed at the center. -/
def comparisonCurve (H P : ℝ → A) (i : (ℝ × ℝ) × Bool) : ℝ → A :=
  if i.2 then H ∘ shrink i.1 else diagonal (P i.1.2) ∘ H ∘ shrink i.1

/-- Alongside a rescaled projection take the constant projection at the center. -/
def comparisonProjection (R : ℝ × ℝ → A) (P : ℝ → A) (i : (ℝ × ℝ) × Bool) : ℝ → A :=
  if i.2 then fun t ↦ R (i.1.1, shrink i.1 t) else fun _ ↦ P i.1.2

/-- Both comparisons take place near (0,s) in the parameter rectangle. -/
abbrev comparisonFilter (b s : ℝ) := 𝓝[rectangle b] ((0 : ℝ), s) ×ˢ 𝓟 (univ : Set Bool)

/-- For small parameters the center belongs to the unit interval. -/
lemma comparison_mem (b s : ℝ) : ∀ᶠ i in comparisonFilter b s, i.1 ∈ rectangle b :=
  tendsto_fst.eventually self_mem_nhdsWithin

/-- In the comparison limit the parameter and the center approach (0,s) within the rectangle,
uniformly in the time in [0,1]. -/
private lemma comparison_limit (b s : ℝ) :
    Tendsto (fun x : ((ℝ × ℝ) × Bool) × ℝ ↦ x.1.1) (comparisonFilter b s ×ˢ 𝓟 I₀)
      (𝓝[rectangle b] (0, s)) :=
  tendsto_fst.comp tendsto_fst

/-- For b ≤ 1 the parameter and the rescaled time approach (0,s) within the rectangle,
uniformly in the time in [0,1]. -/
private lemma shrink_limit (le : b ≤ 1) (s : ℝ) :
    Tendsto (fun x : ((ℝ × ℝ) × Bool) × ℝ ↦ (x.1.1.1, shrink x.1.1 x.2))
      (comparisonFilter b s ×ˢ 𝓟 I₀) (𝓝[rectangle b] (0, s)) := by
  have h := tendsto_nhdsWithin_iff.mp (comparison_limit b s)
  rw [tendsto_nhdsWithin_iff]
  have ht : ∀ᶠ x in comparisonFilter b s ×ˢ 𝓟 I₀, x.1.1 ∈ rectangle b ∧ x.2 ∈ I₀ := by
    rw [eventually_prod_principal_iff]
    exact (comparison_mem b s).mono fun _ hx _ h ↦ ⟨hx, h⟩
  refine ⟨h.1.fst_nhds.prodMk_nhds ?_, ht.mono fun _ hx ↦
    ⟨hx.1.1, (shrink_rescaling le hx.1).maps hx.2⟩⟩
  have zero : Tendsto (fun x : ((ℝ × ℝ) × Bool) × ℝ ↦ x.1.1.1 * (x.2 - x.1.1.2))
      (comparisonFilter b s ×ˢ 𝓟 I₀) (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h.1.fst_nhds
    filter_upwards [ht] with x hx
    rw [sub_zero, norm_mul, Real.norm_of_nonneg hx.1.1.1]
    apply mul_le_of_le_one_right hx.1.1.1
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith only [hx.1.2.1, hx.1.2.2, hx.2.1, hx.2.2]
  simpa only [add_zero] using h.1.snd_nhds.add zero

/-- In the comparison limit the center approaches s within the unit interval, uniformly in the
time in [0,1]. -/
private lemma center_limit (b s : ℝ) :
    Tendsto (fun x : ((ℝ × ℝ) × Bool) × ℝ ↦ x.1.1.2) (comparisonFilter b s ×ˢ 𝓟 I₀) (𝓝[I₀] s) :=
  tendsto_nhdsWithin_iff.mpr ⟨(tendsto_nhdsWithin_iff.mp (comparison_limit b s)).1.snd_nhds,
    (tendsto_nhdsWithin_iff.mp (comparison_limit b s)).2.mono fun _ hx ↦ hx.2⟩

/-- The rescaled and frozen projections approach the same value. -/
lemma comparisonProjection_limit {R : ℝ × ℝ → A} (hb : 0 < b) (le : b ≤ 1) (hs : s ∈ I₀)
    (cr : ContinuousOn R (rectangle b)) (cp : ContinuousOn P I₀) (eq : R (0, s) = P s) :
    Tendsto (fun x ↦ comparisonProjection R P x.1 x.2) (comparisonFilter b s ×ˢ 𝓟 I₀)
      (𝓝 (P s)) := by
  have h := (cr (0, s) ⟨⟨le_rfl, hb.le⟩, hs⟩).tendsto.comp (shrink_limit le s)
  rw [eq] at h
  simpa only [comparisonProjection, ite_apply, Function.comp_def] using
    h.if' (p := fun x ↦ x.1.2 = true) ((cp s hs).tendsto.comp (center_limit b s))

/-- The two lists of derivatives converge uniformly to the constant jet at H(s). -/
lemma comparisonCurve_limit (le : b ≤ 1) (hs : s ∈ I₀) (sm : ContDiffOn ℝ ∞ H I₀)
    (cp : ContinuousOn P I₀) (com : Commute (H s) (P s)) :
    HasConstantJetLimit (comparisonFilter b s) (comparisonCurve H P) (H s) := by
  intro n
  refine tendsto_pi_nhds.mpr fun j ↦ ?_
  have reg := (contDiffOn_infty.mp sm j).continuousOn_iteratedDerivWithin
    (m := j) le_rfl (uniqueDiffOn_Icc zero_lt_one)
  have r := tendsto_nhdsWithin_iff.mp (shrink_limit le s)
  have time : Tendsto (fun x ↦ shrink x.1.1 x.2) (comparisonFilter b s ×ˢ 𝓟 I₀) (𝓝[I₀] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨r.1.snd_nhds, r.2.mono fun _ hx ↦ hx.2⟩
  have lim : Tendsto (fun x ↦ x.1.1.1 ^ j.val • derivOrder j H (shrink x.1.1 x.2))
      (comparisonFilter b s ×ˢ 𝓟 I₀) (𝓝 (constantJet n (H s) j)) := by
    have h := (r.1.fst_nhds.pow j.val).smul ((reg s hs).tendsto.comp time)
    by_cases hj : j.val = 0
    · simpa [constantJet, hj, Function.comp_def] using h
    simpa only [constantJet, if_neg hj, zero_pow hj, zero_smul] using h
  have dp : Continuous (fun x : A × A ↦ diagonal x.1 x.2) := by
    simp only [diagonal_apply, adjointMap_apply]
    fun_prop
  have frozen := dp.continuousAt.tendsto.comp
    (((cp s hs).tendsto.comp (center_limit b s)).prodMk_nhds lim)
  have eq : diagonal (P s) (constantJet n (H s) j) = constantJet n (H s) j := by
    unfold constantJet
    split
    · exact diagonal_eq com
    exact map_zero _
  simp only [Function.comp_def, eq] at frozen
  apply (lim.if' (p := fun x ↦ x.1.2 = true) frozen).congr'
  rw [EventuallyEq, eventually_prod_principal_iff]
  filter_upwards [comparison_mem b s] with i hi t ht
  have d := shrink_rescaling le hi
  simp only [derivatives, comparisonCurve]
  split
  · exact (d.derivOrder_comp sm j ht).symm
  rw [derivOrder_map _ (sm.comp d.smooth d.maps) ht, d.derivOrder_comp sm j ht]

/-- The two rescaled Hamiltonians are smooth and non-aliased near the center. -/
theorem regular_curves [Nontrivial A] (le : b ≤ 1) (na : HasInverseAverage H)
    (sm : ContDiffOn ℝ ∞ H I₀) (proj : ∀ t ∈ I₀, IsStarProjection (P t)) (hs : s ∈ I₀)
    (lim : HasConstantJetLimit (comparisonFilter b s) (comparisonCurve H P) (H s)) :
    ∀ᶠ i in comparisonFilter b s, HasInverseAverage (comparisonCurve H P i) ∧
      ContDiffOn ℝ ∞ (comparisonCurve H P i) I₀ := by
  have u := na.nonAliased s hs
  have nz : Ring.inverse (sincAd (H s)) ≠ 0 := by
    rw [← u.unit_spec, Ring.inverse_unit]
    exact (u.unit⁻¹).ne_zero
  have near := ((inverse_average_at (n := ∞) u).continuousAt.eventually_ne nz)
  have conv : Tendsto (fun x ↦ comparisonCurve H P x.1 x.2)
      (comparisonFilter b s ×ˢ 𝓟 I₀) (𝓝 (H s)) := by
    simpa [derivatives, constantJet] using (tendsto_pi_nhds.mp (lim 0) 0)
  filter_upwards [comparison_mem b s, eventually_prod_principal_iff.mp (conv.eventually near)]
    with i hi h
  have d := shrink_rescaling le hi
  refine ⟨⟨?_, fun t ht ↦
    Classical.byContradiction fun hu ↦ h t ht (Ring.inverse_non_unit _ hu)⟩, ?_⟩
  · intro t ht
    have herm := na.herm _ (d.maps ht)
    unfold comparisonCurve
    split
    · exact herm
    exact hermitian_diagonal (proj _ hi.2) herm
  unfold comparisonCurve
  split
  · exact sm.comp d.smooth d.maps
  exact (diagonal _).contDiff.comp_contDiffOn (sm.comp d.smooth d.maps)

end ContinuousEvolutions.Superadiabatic
end
