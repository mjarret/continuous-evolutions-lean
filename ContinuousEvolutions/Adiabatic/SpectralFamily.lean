/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Adiabatic.Superadiabatic
public import ContinuousEvolutions.Logarithm

/-!
# Spectral projections of a family of Hamiltonians

The parameter z ranges from zero to a small positive number. Near each (z,s)
the same circles enclose the selected group. The resolvent integral on these
fixed circles gives smooth dependence on both z and s.
-/

@[expose] public noncomputable section
namespace ContinuousEvolutions.Superadiabatic
open Set Filter Metric
open scoped ContDiff Topology
local notation "I₀" => Icc (0 : ℝ) 1
variable {A : Type*} [CStarAlgebra A] {b δ : ℝ}

/-- The parameter and the scaled time vary over a compact rectangle. -/
abbrev rectangle (b : ℝ) := Icc 0 b ×ˢ I₀

/-- A smooth family differs from its value at zero by O(z), uniformly in s.
The same estimate applies to each smooth time derivative. -/
theorem parameter_bound {F : ℝ × ℝ → A} (sm : ContDiffOn ℝ ∞ F (rectangle b)) :
    ∃ L : ℝ, 0 < L ∧ ∀ x ∈ rectangle b, ‖F x - F (0, x.2)‖ ≤ L * x.1 := by
  obtain ⟨L, lip⟩ := sm.exists_lipschitzOnWith (by simp)
    ((convex_Icc ..).prod (convex_Icc ..)) (isCompact_Icc.prod isCompact_Icc)
  refine ⟨L + 1, by positivity, fun x hx ↦ ?_⟩
  have hz : (0, x.2) ∈ rectangle b := ⟨⟨le_rfl, hx.1.1.trans hx.1.2⟩, hx.2⟩
  have d := lip.norm_sub_le hx hz
  rw [← dist_eq_norm x, Prod.dist_eq, dist_self, max_eq_left dist_nonneg,
    Real.dist_eq, sub_zero, abs_of_nonneg hx.1.1] at d
  exact d.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le) hx.1.1)

variable {H G : A} {z : ℂ}

/-- Neumann's criterion for excluding a spectral point after perturbation. -/
private theorem resolvent_perturbation (hz : z ∈ resolventSet ℂ H)
    (small : ‖resolvent H z‖ * ‖G - H‖ < 1) : z ∈ resolventSet ℂ G := by
  have unit := spectrum.mem_resolventSet_iff.mp hz
  let h := Units.oneSub (resolvent H z * (G - H)) ((norm_mul_le _ _).trans_lt small)
  have hu : IsUnit (1 - resolvent H z * (G - H)) := h.isUnit
  have result := unit.mul hu
  unfold resolvent at result
  rw [mul_sub, mul_one, Ring.mul_inverse_cancel_left _ _ unit, sub_sub, add_sub_cancel] at result
  exact result

/-- A normal operator attains its resolvent norm at a point of the spectrum. -/
private theorem resolvent_norm_at [Nontrivial A] (normal : IsStarNormal H)
    (member : z ∉ spectrum ℂ H) :
    ∃ w ∈ spectrum ℂ H, (dist z w)⁻¹ = ‖resolvent H z‖ := by
  have nz : ∀ x ∈ spectrum ℂ H, z - x ≠ 0 :=
    fun _ hx ↦ sub_ne_zero.mpr (fun he ↦ member (he.symm ▸ hx))
  have cont : ContinuousOn (fun x ↦ (z - x)⁻¹) (spectrum ℂ H) :=
    (continuousOn_const.sub continuousOn_id).inv₀ nz
  obtain ⟨w, hw, eq⟩ :=
    (IsGreatest.norm_cfc (fun x ↦ (z - x)⁻¹) H cont normal).1
  dsimp only at eq
  rw [cfc_inv (fun x ↦ z - x) H nz (continuousOn_const.sub continuousOn_id) normal,
    cfc_sub (fun _ ↦ z) (fun x ↦ x), cfc_const z H normal, cfc_id' ℂ H normal, norm_inv] at eq
  exact ⟨w, hw, by rw [dist_eq_norm]; exact eq⟩

/-- If G is at distance less than ε from a Hamiltonian H, each point of the spectrum of G is at
distance less than ε from some point of the spectrum of H. -/
private lemma spectrum_near [Nontrivial A] (herm : IsHamiltonian H)
    {ε : ℝ} (small : ‖G - H‖ < ε) (hz : z ∈ spectrum ℂ G) :
    ∃ w ∈ spectrum ℂ H, dist z w < ε := by
  by_cases h : z ∈ spectrum ℂ H
  · exact ⟨z, h, by rw [dist_self]; exact (norm_nonneg _).trans_lt small⟩
  obtain ⟨w, hw, eq⟩ := resolvent_norm_at herm.isStarNormal h
  refine ⟨w, hw, ?_⟩
  by_contra! far
  apply hz
  apply resolvent_perturbation (spectrum.notMem_iff.mp h)
  rw [← eq, inv_mul_lt_iff₀ ((norm_nonneg _).trans_lt (small.trans_le far)), mul_one]
  exact small.trans_le far

/-- For small perturbations the part of the spectrum near S is isolated.
Its projection varies smoothly and equals the given projection at zero. -/
theorem spectral_family [Nontrivial A] {F : ℝ × ℝ → A} {S : ℝ → Set ℂ}
    (hb : 0 < b) (sm : ContDiffOn ℝ ∞ F (rectangle b))
    (herm : IsHamiltonianOn F (rectangle b))
    (pos : 0 < δ) (cont : IsHausdorffContinuousOn S)
    (sep : ∀ s ∈ I₀, AreApart dist (spectrum ℂ (F (0, s)) \ S s) (S s) δ) :
    ∃ a ∈ Ioc 0 b, ∃ P : ℝ × ℝ → A, ContDiffOn ℝ ∞ P (rectangle a) ∧
      (∀ x ∈ rectangle a, IsSpectral (F x) (P x)) ∧
      ∀ s ∈ I₀, P (0, s) = spectralProjection (F (0, s)) (S s) := by
  obtain ⟨L, hL, bound⟩ := parameter_bound sm
  let a := min b (δ / 16 / L)
  have ha : a ∈ Ioc 0 b := ⟨by unfold a; positivity, min_le_left ..⟩
  have sub : rectangle a ⊆ rectangle b := prod_mono (Icc_subset_Icc_right ha.2) Subset.rfl
  have small (x) (hx : x ∈ rectangle a) : ‖F x - F (0, x.2)‖ < δ / 8 := by
    apply (bound x (sub hx)).trans_lt
    rw [mul_comm]
    exact ((le_div_iff₀ hL).mp (hx.1.2.trans (min_le_right ..))).trans_lt (by linarith)
  let U (s : ℝ) := thickening (δ / 2) (S s)
  let P (x : ℝ × ℝ) := spectralProjection (F x) (U x.2)
  have local_cut (x) (hx : x ∈ rectangle a) :
      ContDiffWithinAt ℝ ∞ P (rectangle a) x ∧ IsSpectral (F x) (P x) := by
    let B := F (0, x.2)
    let D := cthickening (δ / 4) (S x.2)
    let L := (Complex.re '' cthickening (δ / 4) (spectrum ℂ B)) ∩ (Complex.ofReal ⁻¹' D)
    let R := {v : ℝ | (v : ℂ) ∉ thickening (3 * δ / 4) (S x.2)}
    have compact : IsCompact L :=
      ((spectrum.isCompact B).cthickening.image Complex.continuous_re).inter_right
        (isClosed_cthickening.preimage Complex.continuous_ofReal)
    have gap (u) (hu : u ∈ L) (v) (hv : v ∈ R) : δ / 4 ≤ |u - v| := by
      obtain ⟨w, hw, d⟩ := mem_thickening_iff.mp
        (cthickening_subset_thickening' (by positivity) (show δ / 4 < δ / 2 by linarith)
          _ (show (u : ℂ) ∈ D from hu.2))
      by_contra! h
      apply hv
      exact mem_thickening_iff.mpr ⟨w, hw, (dist_triangle _ (u : ℂ) _).trans_lt (by
        rw [dist_comm (v : ℂ), Complex.isometry_ofReal.dist_eq, Real.dist_eq]; linarith)⟩
    have near : ∀ᶠ V in 𝓝 (F x), ‖V - B‖ < δ / 4 :=
      (continuousAt_id.sub continuousAt_const).norm.eventually
        (gt_mem_nhds ((small x hx).trans (by linarith)))
    have groups := near.mono fun V hV (h : IsHamiltonian V) z (hz : z ∈ spectrum ℂ V) ↦
      show z.re ∈ L ∪ R from by
        obtain ⟨v, hv, close⟩ := spectrum_near (herm (0, x.2) ⟨⟨le_rfl, hb.le⟩, hx.2⟩) hV hz
        have real : (z.re : ℂ) = z :=
          Complex.ext rfl (h.im_eq_zero_of_mem_spectrum hz).symm
        by_cases first : v ∈ S x.2
        · left
          have mem {U : Set ℂ} (hv : v ∈ U) : z ∈ cthickening (δ / 4) U :=
            thickening_subset_cthickening _ _ (mem_thickening_iff.mpr ⟨v, hv, close⟩)
          exact ⟨mem_image_of_mem _ (mem hv), show (z.re : ℂ) ∈ D by rw [real]; exact mem first⟩
        right
        change (z.re : ℂ) ∉ thickening _ _
        rw [real]
        intro mem
        obtain ⟨w, hw, d⟩ := mem_thickening_iff.mp mem
        linarith [sep _ hx.2 v ⟨hv, first⟩ w hw, dist_triangle_left v w z, dist_comm v z]
    obtain ⟨Γ, formula⟩ := exists_riesz_formula (A := A) compact (by positivity) gap
    have h := herm x (sub hx)
    obtain ⟨_, an, cg, base⟩ := formula _ h (groups.self_of_nhds h)
    have sx := sm.mono sub x hx
    have snd : ContinuousWithinAt Prod.snd (rectangle a) x := continuous_snd.continuousWithinAt
    have move := snd.tendsto_nhdsWithin (show MapsTo Prod.snd (rectangle a) I₀ from fun _ h ↦ h.2)
    have eq : P =ᶠ[𝓝[rectangle a] x] riesz Γ ∘ F := by
      filter_upwards [move.eventually (cont x.2 hx.2 (δ / 8) (by positivity)),
        sx.continuousWithinAt.eventually groups, self_mem_nhdsWithin] with y hy g mem
      have hy' := herm y (sub mem)
      rw [Function.comp_apply, (formula _ hy' (g hy')).2.2.2]
      apply cfc_congr
      intro z hz
      have real : (z.re : ℂ) = z :=
          Complex.ext rfl (hy'.im_eq_zero_of_mem_spectrum hz).symm
      rcases g hy' z hz with l | r
      · have inD : z ∈ D := real ▸ (show (z.re : ℂ) ∈ D from l.2)
        obtain ⟨w, hw, d⟩ := mem_thickening_iff.mp
          (cthickening_subset_thickening' (by positivity) (show δ / 4 < 3 * δ / 8 by linarith)
            _ inD)
        obtain ⟨v, hv, e⟩ := hy.2 w hw
        have inside : z ∈ U y.2 := mem_thickening_iff.mpr
          ⟨v, hv, by linarith [dist_triangle z w v]⟩
        rw [indicator_of_mem inside, indicator_of_mem (show z ∈ Complex.re ⁻¹' L from l)]
      have out : z ∉ U y.2 := by
        intro mem
        obtain ⟨w, hw, d⟩ := mem_thickening_iff.mp mem
        obtain ⟨v, hv, e⟩ := hy.1 w hw
        apply r
        rw [real]
        exact mem_thickening_iff.mpr ⟨v, hv, by linarith [dist_triangle z w v]⟩
      have out' : z ∉ Complex.re ⁻¹' L := fun l ↦ by
        have d := gap _ l _ r
        simp at d; linarith
      rw [indicator_of_notMem out, indicator_of_notMem out']
    have value : P x = spectralProjection (F x) (Complex.re ⁻¹' L) :=
      (eq.self_of_nhdsWithin hx).trans base
    obtain ⟨p, c⟩ := spectralProjection_properties h.isStarNormal _ cg
    refine ⟨(an.contDiffAt.comp_contDiffWithinAt x sx).congr_of_eventuallyEq_of_mem eq hx, ?_⟩
    rw [value]
    exact ⟨p, c, h, L, R, compact, ⟨_, by positivity, gap⟩, rfl, groups⟩
  refine ⟨a, ha, P, fun x hx ↦ (local_cut x hx).1, fun x hx ↦ (local_cut x hx).2, ?_⟩
  intro s hs
  apply cfc_congr
  intro z hz
  by_cases h : z ∈ S s
  · have mem : z ∈ U s := self_subset_thickening (by positivity) _ h
    simp [h, mem]
  have out : z ∉ U s := by
    intro mem
    obtain ⟨w, hw, d⟩ := mem_thickening_iff.mp mem
    linarith [sep s hs z ⟨hz, h⟩ w hw]
  simp [h, out]

end ContinuousEvolutions.Superadiabatic
end
