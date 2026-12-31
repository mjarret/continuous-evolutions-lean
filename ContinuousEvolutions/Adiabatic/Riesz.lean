/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Logarithm.Resolvent
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Fixed contours for spectral projections

A gap separates the two groups on the real line. Whenever a point of the second
group lies between two points of the first, split the first group there. Each
remaining interval gives a circle whose resolvent integral selects that interval.
-/

@[expose] public noncomputable section
namespace ContinuousEvolutions.Superadiabatic
open Set Metric Complex MeasureTheory
open scoped Real ContDiff
variable {A : Type*} [CStarAlgebra A] {S R : Set ℝ} {δ : ℝ}

/-- The sum of normalized Riesz integrals over the circles of Γ. -/
def riesz (Γ : List WeightedContour) : A → A := fun H ↦ (Γ.map (·.integral H)).sum

/-- Inserting B between two resolvents gives a linear map on B. -/
def insertion (Γ : List WeightedContour) : A → A →L[ℂ] A :=
  fun H ↦ (Γ.map (·.doubleIntegral H)).sum

/-- On fixed circles the insertion is smooth and its commutator with H is [P,B]. -/
theorem insertion_spec {Γ : List WeightedContour} {H : A}
    (off : ∀ γ ∈ Γ, γ.Avoids H) :
    ContDiffAt ℝ ∞ (insertion Γ) H ∧
      ∀ B, adjointMap H (insertion Γ H B) = adjointMap (riesz Γ H) B := by
  induction Γ with
  | nil => unfold insertion; simp [riesz, contDiffAt_const, adjointMap]
  | cons γ Γ ih =>
    simp only [List.forall_mem_cons] at off
    obtain ⟨smooth, comm⟩ := ih off.2
    refine ⟨?_, fun B ↦ ?_⟩
    · simpa [insertion, Pi.add_def] using (γ.smooth_doubleIntegral off.1).add smooth
    change adjointMap H (γ.doubleIntegral H B + insertion Γ H B) =
      adjointMap (γ.integral H + riesz Γ H) B
    rw [map_add, γ.adjoint_doubleIntegral off.1, comm]
    change _ * B - B * _ + (_ * B - B * _) = (_ + _) * B - B * (_ + _)
    rw [add_mul, mul_add, sub_add_sub_comm]

/-- For every Hamiltonian with spectrum in S ∪ R the fixed contours avoid the spectrum, the
indicator of S is continuous on the spectrum, and the Riesz integral is analytic there and equals
the spectral projection for S. -/
def HasRieszFormula (A : Type*) [CStarAlgebra A] (S R : Set ℝ) (Γ : List WeightedContour) : Prop :=
  ∀ H : A, IsHamiltonian H → (∀ z ∈ spectrum ℂ H, z.re ∈ S ∪ R) →
    (∀ γ ∈ Γ, ∀ t, γ.path t ∉ spectrum ℂ H) ∧ AnalyticAt ℝ (riesz Γ) H ∧
      ContinuousOn ((re ⁻¹' S).indicator fun _ ↦ (1 : ℂ)) (spectrum ℂ H) ∧
      riesz Γ H = spectralProjection H (re ⁻¹' S)

/-- The weight in a Riesz integral is the derivative of the circle parametrization. -/
def rieszCircle (c : ℂ) (r : ℝ) : WeightedContour :=
  ⟨circleMap c r, fun t ↦ deriv (circleMap c r) t, continuous_circleMap _ _,
    by simp only [deriv_circleMap]; exact (continuous_circleMap _ _).mul continuous_const⟩

/-- Every point of S is closer to c than r. -/
abbrev IsInside (S : Set ℝ) (c r : ℝ) : Prop := ∀ x ∈ S, |x - c| < r

/-- Every point of R is farther from c than r. -/
abbrev IsOutside (R : Set ℝ) (c r : ℝ) : Prop := ∀ x ∈ R, r < |x - c|

/-- A circle centered on the real line with S inside and R outside selects S. -/
private lemma circle_formula {c : ℝ} {r : ℝ} (hr : 0 < r)
    (inside : IsInside S c r) (outside : IsOutside R c r) :
    HasRieszFormula A S R [rieszCircle c r] := by
  intro H herm sub
  have loc (z) (hz : z ∈ spectrum ℂ H) :
      (z ∈ ball (c : ℂ) r ∧ z ∈ re ⁻¹' S) ∨ (r < dist z (c : ℂ) ∧ z ∉ re ⁻¹' S) := by
    rw [mem_ball, dist_of_im_eq (herm.im_eq_zero_of_mem_spectrum hz), ofReal_re, Real.dist_eq]
    rcases sub z hz with h | h
    · exact Or.inl ⟨inside _ h, h⟩
    exact Or.inr ⟨outside _ h, fun hs ↦ (outside _ h).not_ge (inside _ hs).le⟩
  have off (z) (hz : z ∈ spectrum ℂ H) : z ∉ sphere (c : ℂ) r := by
    rcases loc z hz with h | h
    · exact fun e ↦ (mem_ball.mp h.1).ne (mem_sphere.mp e)
    exact fun e ↦ h.1.ne' (mem_sphere.mp e)
  have avoids (t) : (rieszCircle c r).path t ∉ spectrum ℂ H :=
    fun h ↦ off _ h (circleMap_mem_sphere _ hr.le t)
  have cg : ContinuousOn ((re ⁻¹' S).indicator fun _ ↦ (1 : ℂ)) (spectrum ℂ H) := by
    refine ContinuousOn.congr (f := (ball (c : ℂ) r).indicator fun _ ↦ (1 : ℂ)) ?_ ?_
    · exact fun z hz ↦ (continuousOn_const.continuousAt_indicator
        (fun h ↦ off z hz (frontier_ball_subset_sphere h))).continuousWithinAt
    intro z hz
    rcases loc z hz with h | h
    · rw [indicator_of_mem h.2, indicator_of_mem h.1]
    rw [indicator_of_notMem h.2, indicator_of_notMem (mt mem_ball.mp h.1.asymm)]
  refine ⟨by simpa using avoids, ?_, cg, ?_⟩
  · unfold riesz
    simpa using (rieszCircle c r).analyticAt_integral avoids
  simp only [riesz, List.map_singleton, List.sum_singleton]
  apply WeightedContour.integral_eq_cfc _ herm.isStarNormal avoids cg
  intro z hz
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  change (2 * π * I : ℂ)⁻¹ • (∮ w in C((c : ℂ), r), (w - z)⁻¹) = _
  rcases loc z hz with h | h
  · rw [circleIntegral.integral_sub_inv_of_mem_ball h.1, indicator_of_mem h.2, smul_eq_mul,
      inv_mul_cancel₀ (by simp [Real.pi_ne_zero])]
  have diff : DifferentiableOn ℂ (fun w ↦ (w - z)⁻¹) (closedBall (c : ℂ) r) :=
    (differentiableOn_id.sub_const z).inv fun _ hw ↦
      sub_ne_zero.mpr (fun e ↦ h.1.not_ge (mem_closedBall.mp (e ▸ hw)))
  rw [(diff.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hr.le,
    smul_zero, indicator_of_notMem h.2]

/-- Let L and U be disjoint. If the contours F select L from L ∪ U ∪ R and the contours G select U
from the same set, then F and G together select L ∪ U. -/
private lemma sum_formula {L U : Set ℝ} {F G : List WeightedContour} (dis : Disjoint L U)
    (left : HasRieszFormula A L (U ∪ R) F) (right : HasRieszFormula A U (L ∪ R) G) :
    HasRieszFormula A (L ∪ U) R (F ++ G) := by
  intro H herm sub
  obtain ⟨o, a, c, f⟩ := left H herm (by rwa [← union_assoc])
  obtain ⟨p, b, d, g⟩ := right H herm (by rwa [← union_assoc, union_comm U L])
  have eq : (riesz (F ++ G) : A → A) = riesz F + riesz G := by ext; simp [riesz]
  rw [eq, Pi.add_apply, f, g, spectralProjection, spectralProjection, spectralProjection,
    preimage_union, indicator_union_of_disjoint (dis.preimage re)]
  exact ⟨fun γ h ↦ (List.mem_append.mp h).elim (o γ) (p γ), a.add b, c.add d,
    (cfc_add H _ _ c d).symm⟩

/-- A finite sum of fixed Riesz integrals selects the first group.
Splitting at a point of the second group decreases each span by at least δ. -/
theorem exists_riesz_formula (compact : IsCompact S) (pos : 0 < δ)
    (gap : AreApart dist S R δ) :
    ∃ Γ, HasRieszFormula A S R Γ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (diam S / δ)
  have span (x) (hx : x ∈ S) (y) (hy : y ∈ S) : x - y < n * δ :=
    lt_of_le_of_lt ((le_abs_self _).trans (by
      rw [← Real.dist_eq]; exact dist_le_diam_of_mem compact.isBounded hx hy))
      ((div_lt_iff₀ pos).mp hn)
  clear hn
  induction n generalizing S R with
  | zero =>
    have empty : S = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      simpa using span x hx x hx
    subst S
    exact ⟨[], fun H _ _ ↦ by
      unfold riesz
      simp [spectralProjection, analyticAt_const, continuousOn_const]⟩
  | succ n ih =>
    rcases S.eq_empty_or_nonempty with rfl | ne
    · exact ih compact gap (by simp)
    obtain ⟨l, hl⟩ := compact.exists_isLeast ne
    obtain ⟨u, hu⟩ := compact.exists_isGreatest ne
    have width := span u hu.1 l hl.1
    rw [Nat.cast_succ, add_mul, one_mul] at width
    by_cases split : ∃ p ∈ R, p ∈ Icc l u
    · obtain ⟨p, hp, lo, hi⟩ := split
      let L := S ∩ Iic p
      let U := S ∩ Ici p
      have low (x) (hx : x ∈ L) : x + δ ≤ p := by
        have h : δ ≤ |x - p| := gap x hx.1 p hp
        rw [abs_of_nonpos (sub_nonpos.mpr hx.2)] at h
        linarith
      have high (x) (hx : x ∈ U) : p + δ ≤ x := by
        have h : δ ≤ |x - p| := gap x hx.1 p hp
        rw [abs_of_nonneg (sub_nonneg.mpr hx.2)] at h
        linarith
      have cross (x) (hx : x ∈ L) (y) (hy : y ∈ U) : δ ≤ |x - y| :=
        le_trans (by linarith [low x hx, high y hy]) (neg_le_abs _)
      obtain ⟨F, left⟩ := ih (R := U ∪ R) (compact.inter_right (isClosed_Iic (a := p)))
        (fun x hx y hy ↦ hy.elim (cross x hx y) (gap x hx.1 y))
        (fun x hx y hy ↦ by linarith [low x hx, hl.2 hy.1])
      obtain ⟨G, right⟩ := ih (R := L ∪ R) (compact.inter_right (isClosed_Ici (a := p)))
        (fun x hx y hy ↦ hy.elim (fun h ↦ dist_comm x y ▸ cross y h x hx)
          (gap x hx.1 y))
        (fun x hx y hy ↦ by linarith [high y hy, hu.2 hx.1])
      have dis : Disjoint L U := disjoint_left.mpr fun x hx hy ↦ by
        linarith [low x hx, high x hy]
      have cover : L ∪ U = S := by simp [L, U, ← inter_union_distrib_left]
      exact ⟨F ++ G, cover ▸ sum_formula dis left right⟩
    refine ⟨_, circle_formula (c := (l + u) / 2) (r := (u - l + δ) / 2)
      (by linarith [hl.2 hu.1]) ?_ ?_⟩
    · intro x hx
      exact abs_lt.mpr ⟨by linarith [hl.2 hx], by linarith [hu.2 hx]⟩
    intro y hy
    rcases not_and_or.mp (show ¬(l ≤ y ∧ y ≤ u) from fun h ↦ split ⟨y, hy, h⟩) with h | h
    · have d : δ ≤ |l - y| := gap l hl.1 y hy
      rw [abs_of_nonneg (by linarith : 0 ≤ l - y)] at d
      exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
    have d : δ ≤ |u - y| := gap u hu.1 y hy
    rw [abs_of_nonpos (by linarith : u - y ≤ 0)] at d
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)

end ContinuousEvolutions.Superadiabatic
end
