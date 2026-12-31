/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Logarithm.Branch

/-!
# Following a shortest arc between the spectral groups
-/

@[expose] public noncomputable section
namespace ContinuousEvolutions
open Set Complex Filter
open scoped Topology
local notation "I₀" => Icc (0 : ℝ) 1

namespace SpectralGap

/-- The point on the unit circle with angle −x. -/
def phase (x : ℝ) : ℂ := exp (-((x : ℂ) * I))

/-- The arc distance between the points with phases x and y is the absolute value of the
representative of |x − y| modulo 2π in (−π,π]. -/
private lemma angle_phase (x y : ℝ) :
    InnerProductGeometry.angle (phase x) (phase y) =
      |((|x - y| : ℝ) : Real.Angle).toReal| := by
  unfold phase
  rw [← neg_mul, ← neg_mul, ← ofReal_neg, ← ofReal_neg, Complex.angle_exp_exp, neg_sub_neg,
    ← Real.Angle.toReal_coe, abs_sub_comm x y]
  rcases le_total 0 (y - x) with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, Real.Angle.coe_neg, Real.Angle.abs_toReal_neg]

/-- When y lies in the turn (x − π, x + π], the arc distance between the points with
phases x and y is |x − y|. -/
private lemma angle_phase_of_mem {x y : ℝ}
    (hy : y ∈ Ioc (x - Real.pi) (x - Real.pi + 2 * Real.pi)) :
    InnerProductGeometry.angle (phase x) (phase y) = |x - y| := by
  rw [angle_phase, Real.Angle.abs_toReal_coe_eq_self_iff]
  exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩⟩

/-- The arc distance between two points of the unit circle is at most the
distance between their phases. -/
private lemma angle_phase_le (x y : ℝ) :
    InnerProductGeometry.angle (phase x) (phase y) ≤ |x - y| := by
  rcases le_total Real.pi |x - y| with h | h
  · exact (InnerProductGeometry.angle_le_pi _ _).trans h
  rw [angle_phase, Real.Angle.abs_toReal_coe_eq_self_iff.mpr ⟨abs_nonneg _, h⟩]

/-- In one turn the arc distance is the shorter of the two lengths. -/
lemma angle_phase_eq_min {x y : ℝ} (h : |x - y| ≤ 2 * Real.pi) :
    InnerProductGeometry.angle (phase x) (phase y) =
      min |x - y| (2 * Real.pi - |x - y|) := by
  rw [angle_phase]
  rcases le_or_gt |x - y| Real.pi with short | long
  · rw [min_eq_left (by linarith)]
    exact Real.Angle.abs_toReal_coe_eq_self_iff.mpr ⟨abs_nonneg _, short⟩
  · rw [min_eq_right (by linarith), Real.Angle.toReal_coe_eq_self_sub_two_pi_iff.mpr
      ⟨long, by linarith [Real.pi_pos]⟩, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]

/-- Every point of the unit circle has a phase in the turn (a, a + 2π]. -/
private lemma lift_turn {z : ℂ} (hz : ‖z‖ = 1) (a : ℝ) :
    ∃ x ∈ Ioc a (a + 2 * Real.pi), phase x = z := by
  obtain ⟨x, rfl⟩ := (Complex.norm_eq_one_iff z).mp hz
  have per : Function.Periodic phase (2 * Real.pi) := by
    intro y
    simp only [phase, ofReal_add, ofReal_mul, ofReal_ofNat, add_mul, neg_add, exp_add,
      exp_neg (2 * ↑Real.pi * I), exp_two_pi_mul_I, inv_one, mul_one]
  obtain ⟨y, hy, eq⟩ := per.exists_mem_Ioc Real.two_pi_pos (-x) a
  exact ⟨y, hy, by rw [← eq, phase, ofReal_neg, neg_mul, neg_neg]⟩

/-- Every point of U has absolute value one. -/
abbrev IsOnUnitCircle (U : Set ℂ) : Prop := ∀ z ∈ U, ‖z‖ = 1

/-- Each phase of U is within ε of a phase of V. -/
private def IsNear (U V : Set ℂ) (ε : ℝ) : Prop :=
  ∀ x, phase x ∈ U → ∃ y, phase y ∈ V ∧ |x - y| < ε

/-- For sets on the unit circle that vary continuously in the Hausdorff sense on [0,1], each ε > 0
has one d > 0 such that each phase of S(s) is within ε of a phase of S(t) when |s − t| < d. -/
private lemma uniform_near {S : ℝ → Set ℂ} (hc : IsHausdorffContinuousOn S)
    (hu : ∀ s ∈ I₀, IsOnUnitCircle (S s)) {ε : ℝ} (he : 0 < ε) :
    ∃ d > 0, ∀ s ∈ I₀, ∀ t ∈ I₀, dist s t < d → IsNear (S s) (S t) ε := by
  let r := 2 / Real.pi * ε
  have hr : 0 < r := by unfold r; positivity
  let U (s : ℝ) := {t | (∀ z ∈ S t, ∃ v ∈ S s, dist z v < r / 2) ∧
    (∀ v ∈ S s, ∃ z ∈ S t, dist v z < r / 2)}
  have hU : ∀ s ∈ I₀, U s ∈ 𝓝[I₀] s := fun s hs ↦ hc s hs (r / 2) (half_pos hr)
  obtain ⟨d, hd, h⟩ := (Metric.uniformity_basis_dist (α := ℝ)).lebesgue_number_lemma_nhdsWithin
    isCompact_Icc hU
  refine ⟨d, hd, fun s hs t ht hst x hx ↦ ?_⟩
  obtain ⟨u, sub⟩ := h s hs
  have hs' : s ∈ U u := sub ⟨show dist s s < d by simpa using hd, hs⟩
  have ht' : t ∈ U u := sub ⟨hst, ht⟩
  obtain ⟨w, hw, dw⟩ := hs'.1 _ hx
  obtain ⟨z, hz, dz⟩ := ht'.2 _ hw
  -- Lift z to the turn centered at x. Its arc distance is exactly the phase difference.
  obtain ⟨y, hy, rfl⟩ := lift_turn (hu t ht z hz) (x - Real.pi)
  have short : dist (phase x) (phase y) < r :=
    (dist_triangle _ w _).trans_lt ((add_lt_add dw dz).trans_eq (add_halves r))
  rw [dist_eq_norm] at short
  have arc := (Complex.mul_angle_le_norm_sub (hu s hs _ hx) (hu t ht _ hz)).trans_lt short
  rw [angle_phase_of_mem hy] at arc
  exact ⟨y, hz, lt_of_mul_lt_mul_left arc (by positivity)⟩

variable {S R : ℝ → Set ℂ} {δ : ℝ}

/-- The arc distance between the two groups is at least δ. -/
private def IsSeparated (U V : Set ℂ) (δ : ℝ) : Prop :=
  ∀ x y, phase x ∈ U → phase y ∈ V → δ ≤ |x - y|

/-- The two ends are spectral, in different groups, at least δ apart, with no phase between them. -/
structure IsGap (U V : Set ℂ) (δ : ℝ) (p : ℝ × ℝ) : Prop where
  /-- The two ends belong to different groups. -/
  ends : (phase p.1 ∈ U ∧ phase p.2 ∈ V) ∨ (phase p.1 ∈ V ∧ phase p.2 ∈ U)
  /-- The gap has length at least δ. -/
  length : p.1 + δ ≤ p.2
  /-- No phase of either group lies strictly between the ends. -/
  free : ∀ y, phase y ∈ U ∪ V → y ≤ p.1 ∨ p.2 ≤ y

variable {U V T : Set ℂ} {p q : ℝ × ℝ} {m ε : ℝ}
variable {A : Type*} [CStarAlgebra A] {W : ℝ → A}

/-- A shortest arc joining the two groups has no spectrum in its interior. -/
lemma exists_shortest_gap (cu : IsCompact U) (cv : IsCompact V)
    (nu : U.Nonempty) (nv : V.Nonempty) (norm : IsOnUnitCircle (U ∪ V))
    (sep : AreApart InnerProductGeometry.angle U V δ) :
    ∃ p, IsGap U V δ p ∧ ∀ u ∈ U, ∀ v ∈ V, p.2 - p.1 ≤ InnerProductGeometry.angle u v := by
  have nz (z : ℂ) (hz : z ∈ U ∪ V) : z ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm z hz]; exact one_ne_zero)
  obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, best⟩ := (cu.prod cv).exists_isMinOn (nu.prod nv)
    (f := fun z ↦ InnerProductGeometry.angle z.1 z.2) (fun _ h ↦
      (InnerProductGeometry.continuousAt_angle (nz _ (Or.inl h.1))
        (nz _ (Or.inr h.2))).continuousWithinAt)
  obtain ⟨x, -, rfl⟩ := lift_turn (norm u (Or.inl hu)) 0
  obtain ⟨y, hy, rfl⟩ := lift_turn (norm v (Or.inr hv)) (x - Real.pi)
  have eq := angle_phase_of_mem hy
  have len := (sep _ hu _ hv).trans_eq eq
  have shortest (u : ℂ) (hu : u ∈ U) (v : ℂ) (hv : v ∈ V) :
      |x - y| ≤ InnerProductGeometry.angle u v :=
    eq.ge.trans (isMinOn_iff.mp best (u, v) ⟨hu, hv⟩)
  have least (a b : ℝ) (ha : phase a ∈ U) (hb : phase b ∈ V) : |x - y| ≤ |a - b| :=
    (shortest _ ha _ hb).trans (angle_phase_le a b)
  have width := (max_sub_min_eq_abs x y).trans (abs_sub_comm y x)
  refine ⟨(min x y, max x y), ⟨?_, by dsimp; linarith only [width, len], ?_⟩,
    fun u hu v hv ↦ width.trans_le (shortest u hu v hv)⟩
  · rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_right h]
      exact Or.inl ⟨hu, hv⟩
    · rw [min_eq_right h, max_eq_left h]
      exact Or.inr ⟨hv, hu⟩
  · -- A phase strictly between x and y would give a shorter pair.
    intro z hz
    change z ≤ min x y ∨ max x y ≤ z
    by_contra! bad
    have closer {w : ℝ} (hw : w ∈ Icc (min x y) (max x y)) : |z - w| < |x - y| :=
      abs_lt.mpr ⟨by linarith [hw.2], by linarith [hw.1]⟩
    rcases hz with h | h
    · exact (least _ _ h hv).not_gt (closer ⟨min_le_right _ _, le_max_right _ _⟩)
    · have bound := least x z hu h
      rw [abs_sub_comm x z] at bound
      exact bound.not_gt (closer ⟨min_le_left _ _, le_max_left _ _⟩)

/-- The nearest phases on the two sides of the fixed midpoint. -/
private structure IsAround (T : Set ℂ) (m : ℝ) (p : ℝ × ℝ) : Prop where
  /-- The first number is the largest phase of T up to m. -/
  left : IsGreatest {x | phase x ∈ T ∧ x ≤ m} p.1
  /-- The second number is the smallest phase of T from m on. -/
  right : IsLeast {x | phase x ∈ T ∧ m ≤ x} p.2

/-- The ends of a gap of positive length are the nearest phases of the two groups on the two sides
of its midpoint. -/
private lemma IsGap.around (g : IsGap U V δ p) (pos : 0 < δ) :
    IsAround (U ∪ V) ((p.1 + p.2) / 2) p := by
  have a : p.1 < (p.1 + p.2) / 2 := by linarith [g.length]
  have b : (p.1 + p.2) / 2 < p.2 := by linarith [g.length]
  exact ⟨⟨⟨g.ends.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1), a.le⟩,
    fun _ h ↦ (g.free _ h.1).resolve_right (h.2.trans_lt b).not_ge⟩,
    ⟨⟨g.ends.elim (fun h ↦ Or.inr h.2) (fun h ↦ Or.inl h.2), b.le⟩,
    fun _ h ↦ (g.free _ h.1).resolve_left (a.trans_le h.2).not_ge⟩⟩

/-- No phase of T lies strictly between the nearest phases on the two sides of m. -/
private lemma IsAround.free (g : IsAround T m p) (x : ℝ) (hx : phase x ∈ T) :
    x ≤ p.1 ∨ p.2 ≤ x :=
  (le_total x m).imp (fun h ↦ g.left.2 ⟨hx, h⟩) (fun h ↦ g.right.2 ⟨hx, h⟩)

/-- The proposed midpoint stays at least ε from both edges of the gap. -/
private def HasRoom (p : ℝ × ℝ) (m ε : ℝ) := p.1 + ε ≤ m ∧ m + ε ≤ p.2

/-- Suppose m is at least ε from the nearest phases of U on its two sides. If each phase of U is
within ε of a phase of the compact set T, then T also has nearest phases on both sides of m. -/
private lemma surrounding (c : IsCompact T) (a : IsAround U m p)
    (room : HasRoom p m ε) (near : IsNear U T ε) :
    ∃ q, IsAround T m q := by
  have closed := c.isClosed.preimage (show Continuous phase by unfold phase; fun_prop)
  obtain ⟨x, hx, dx⟩ := near _ a.left.1.1
  obtain ⟨y, hy, dy⟩ := near _ a.right.1.1
  exact ⟨(_, _), (closed.inter isClosed_Iic).isGreatest_csSup
    ⟨x, hx, by change x ≤ m; linarith [(abs_lt.mp dx).1, room.1]⟩ ⟨m, fun _ h ↦ h.2⟩,
    (closed.inter isClosed_Ici).isLeast_csInf
    ⟨y, hy, by change m ≤ y; linarith [(abs_lt.mp dy).2, room.2]⟩ ⟨m, fun _ h ↦ h.2⟩⟩

/-- When each phase moves by less than δ/4 the old midpoint still has clearance δ/4. -/
private lemma IsGap.hasRoom (g : IsGap U V δ p) (a : IsAround T ((p.1 + p.2) / 2) q)
    (back : IsNear T (U ∪ V) (δ / 4)) :
    HasRoom q ((p.1 + p.2) / 2) (δ / 4) := by
  have far (x : ℝ) (hx : phase x ∈ T) : x < p.1 + δ / 4 ∨ p.2 - δ / 4 < x := by
    obtain ⟨y, hy, dy⟩ := back _ hx
    obtain ⟨l, r⟩ := abs_lt.mp dy
    exact (g.free _ hy).imp (fun _ ↦ by linarith) (fun _ ↦ by linarith)
  constructor
  · rcases far _ a.left.1.1 with h | h <;> linarith [a.left.1.2, g.length]
  · rcases far _ a.right.1.1 with h | h <;> linarith [a.right.1.2, g.length]

/-- Nearest phases move by at most the Hausdorff displacement as long as
their witnesses cannot cross the midpoint. -/
private lemma IsAround.close (a : IsAround U m p) (b : IsAround V m q)
    (rp : HasRoom p m ε) (rq : HasRoom q m ε) (f : IsNear U V ε) (g : IsNear V U ε) :
    dist p q < ε := by
  have bounds {X Y : Set ℂ} {u v : ℝ × ℝ} (i : IsAround X m u) (j : IsAround Y m v)
      (r : HasRoom u m ε) (n : IsNear X Y ε) : u.1 - v.1 < ε ∧ v.2 - u.2 < ε := by
    obtain ⟨x, hx, dx⟩ := n _ i.left.1.1
    obtain ⟨y, hy, dy⟩ := n _ i.right.1.1
    have l := j.left.2 ⟨hx, by linarith [(abs_lt.mp dx).1, r.1]⟩
    have h := j.right.2 ⟨hy, by linarith [(abs_lt.mp dy).2, r.2]⟩
    exact ⟨by linarith [(abs_lt.mp dx).2], by linarith [(abs_lt.mp dy).1]⟩
  obtain ⟨l, r⟩ := bounds a b rp f
  obtain ⟨l', r'⟩ := bounds b a rq g
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_lt (abs_sub_lt_iff.mpr ⟨l, l'⟩) (abs_sub_lt_iff.mpr ⟨r', r⟩)

/-- If each phase of U is within ε of a phase of X and each phase of V is within ε of a phase of Y,
then each phase of U ∪ V is within ε of a phase of X ∪ Y. -/
private lemma IsNear.union {X Y : Set ℂ} (f : IsNear U X ε) (g : IsNear V Y ε) :
    IsNear (U ∪ V) (X ∪ Y) ε := by
  rintro x (h | h)
  · obtain ⟨y, hy, d⟩ := f x h
    exact ⟨y, Or.inl hy, d⟩
  · obtain ⟨y, hy, d⟩ := g x h
    exact ⟨y, Or.inr hy, d⟩

/-- Each new end is within δ/2 of a phase in its original group. -/
private lemma same_groups {X Y : Set ℂ} (pos : 0 < δ) (g : IsGap U V δ p)
    (a : IsAround (X ∪ Y) m q) (d : dist p q < δ / 4)
    (f : IsNear U X (δ / 4)) (h : IsNear V Y (δ / 4)) (sep : IsSeparated X Y δ) :
    IsGap X Y δ q := by
  have keep {B C D : Set ℂ} {x y : ℝ} (hx : phase x ∈ B) (hy : phase y ∈ C ∪ D)
      (xy : dist x y < δ / 4) (n : IsNear B C (δ / 4)) (s : IsSeparated C D δ) : phase y ∈ C := by
    obtain ⟨z, hz, dz⟩ := n _ hx
    apply hy.resolve_right
    intro bad
    rw [← Real.dist_eq] at dz
    have close := (dist_triangle_left z y x).trans_lt (add_lt_add dz xy)
    rw [Real.dist_eq] at close
    exact (s _ _ hz bad).not_gt (close.trans (by linarith))
  have rev : IsSeparated Y X δ := fun x y hx hy ↦ (sep _ _ hy hx).trans_eq (abs_sub_comm y x)
  rw [Prod.dist_eq, max_lt_iff] at d
  have l := a.left.1.1
  have r := a.right.1.1
  have ends := g.ends.imp
    (fun e ↦ And.intro (keep e.1 l d.1 f sep) (keep e.2 (Or.symm r) d.2 h rev))
    (fun e ↦ And.intro (keep e.1 (Or.symm l) d.1 h rev) (keep e.2 r d.2 f sep))
  have len := ends.elim (fun e ↦ sep _ _ e.1 e.2) (fun e ↦ rev _ _ e.1 e.2)
  rw [abs_of_nonpos (sub_nonpos.mpr (a.left.1.2.trans a.right.1.2))] at len
  exact ⟨ends, by linarith, a.free⟩

/-- For t ≤ b in [0,1] with b − t < d, each point p with P(t, p) starts a continuous path that
satisfies P on [t, b]. -/
abbrev ExtendsOverShortIntervals (P : ℝ → ℝ × ℝ → Prop) (d : ℝ) : Prop :=
  ∀ t ∈ I₀, ∀ b ∈ I₀, t ≤ b → dist t b < d → ∀ p, P t p →
    ∃ f, ContinuousOn f (Icc t b) ∧ f t = p ∧ ∀ s ∈ Icc t b, P s (f s)

/-- Glue the two continuous ends across a finite subdivision of mesh < d. -/
private lemma subdivide {P : ℝ → ℝ × ℝ → Prop} {d : ℝ} (hd : 0 < d)
    {p₀ : ℝ × ℝ} (start : P 0 p₀)
    (step : ExtendsOverShortIntervals P d) :
    ∃ f, f 0 = p₀ ∧ ContinuousOn f I₀ ∧ ∀ t ∈ I₀, P t (f t) := by
  let t := Icc.addNSMul (zero_le_one : (0 : ℝ) ≤ 1) (d / 2)
  have reach (n : ℕ) : ∃ f, f 0 = p₀ ∧ ContinuousOn f (Icc 0 (t n : ℝ)) ∧
      ∀ s ∈ Icc 0 (t n : ℝ), P s (f s) := by
    induction n with
    | zero =>
      rw [show (t 0 : ℝ) = 0 from Icc.addNSMul_zero _]
      exact ⟨fun _ ↦ p₀, rfl, continuousOn_const, by simpa using start⟩
    | succ n ih =>
      obtain ⟨f, f₀, cf, hf⟩ := ih
      have le : t n ≤ t (n + 1) := Icc.monotone_addNSMul _ (half_pos hd).le n.le_succ
      have short : dist (t n : ℝ) (t (n + 1) : ℝ) < d := by
        rw [dist_comm, Real.dist_eq]
        exact (Icc.abs_sub_addNSMul_le _ (half_pos hd).le n
          (right_mem_Icc.mpr le)).trans_lt (half_lt_self hd)
      obtain ⟨g, cg, e, hg⟩ := step _ (t n).2 _ (t (n + 1)).2 le short _
        (hf _ (right_mem_Icc.mpr (t n).2.1))
      let F (s : ℝ) := if s ≤ t n then f s else g s
      have left : EqOn F f (Icc 0 (t n : ℝ)) := fun _ h ↦ if_pos h.2
      have right : EqOn F g (Icc (t n : ℝ) (t (n + 1) : ℝ)) := by
        intro s hs
        by_cases h : s ≤ t n
        · obtain rfl := le_antisymm h hs.1
          exact (if_pos le_rfl).trans e.symm
        · exact if_neg h
      rw [← Icc_union_Icc_eq_Icc (t n).2.1 (show (t n : ℝ) ≤ t (n + 1) from le)]
      refine ⟨F, (if_pos (t n).2.1).trans f₀,
        (cf.congr left).union_of_isClosed (cg.congr right) isClosed_Icc isClosed_Icc, ?_⟩
      rintro s (h | h)
      · rw [left h]; exact hf s h
      · rw [right h]; exact hg s h
  obtain ⟨n, hn⟩ := Icc.addNSMul_eq_right (zero_le_one : (0 : ℝ) ≤ 1) (half_pos hd)
  simpa only [show (t n : ℝ) = 1 from hn n le_rfl] using reach n

/-- The arc starting at p₀ moves continuously, stays free of spectrum and
keeps length at least δ. Each step follows the ends around the previous midpoint. -/
lemma exists_continuous_gap (unit : IsUnitaryFamily W) (split : IsSpectralPartition W S R)
    (pos : 0 < δ) (gap : ∀ s ∈ I₀, AreApart InnerProductGeometry.angle (S s) (R s) δ)
    {p₀ : ℝ × ℝ} (start : IsGap (S 0) (R 0) δ p₀) :
    ∃ f, f 0 = p₀ ∧ ContinuousOn f I₀ ∧ ∀ s ∈ I₀, IsGap (S s) (R s) δ (f s) := by
  have hu (s : ℝ) (hs : s ∈ I₀) (z : ℂ) (hz : z ∈ S s ∪ R s) : ‖z‖ = 1 :=
    spectrum.norm_eq_one_of_unitary (unit s hs) (by rwa [split.cover s hs])
  -- Compactness gives one step size for both lifted groups.
  have motion (ε : ℝ) (he : 0 < ε) :
      ∃ d > 0, ∀ t ∈ I₀, ∀ s ∈ I₀, dist t s < d → IsNear (S t) (S s) ε ∧ IsNear (R t) (R s) ε := by
    obtain ⟨d, hd, u⟩ := uniform_near split.continuousInner
      (fun t ht z hz ↦ hu t ht z (Or.inl hz)) he
    obtain ⟨e, he', v⟩ := uniform_near split.continuousOuter
      (fun t ht z hz ↦ hu t ht z (Or.inr hz)) he
    exact ⟨min d e, lt_min hd he', fun t ht s hs h ↦
      ⟨u t ht s hs (lt_min_iff.mp h).1, v t ht s hs (lt_min_iff.mp h).2⟩⟩
  obtain ⟨d, hd, move⟩ := motion (δ / 4) (by positivity)
  apply subdivide (P := fun t ↦ IsGap (S t) (R t) δ) hd start
  intro t ht b hb le short p g
  let m := (p.1 + p.2) / 2
  have old := g.around pos
  have room : HasRoom p m (δ / 4) := by unfold m; constructor <;> linarith [g.length]
  have sub : Icc t b ⊆ I₀ := Icc_subset_Icc ht.1 hb.2
  have small {s : ℝ} (hs : s ∈ Icc t b) :=
    (Real.dist_left_le_of_mem_uIcc (Icc_subset_uIcc hs)).trans_lt short
  have localGap (s : ℝ) (hs : s ∈ Icc t b) :
      ∃ q, IsAround (S s ∪ R s) m q ∧ HasRoom q m (δ / 4) ∧ IsGap (S s) (R s) δ q := by
    obtain ⟨u, v⟩ := move t ht s (sub hs) (small hs)
    obtain ⟨u', v'⟩ := move s (sub hs) t ht (by rw [dist_comm]; exact small hs)
    obtain ⟨q, a⟩ := surrounding ((split.compactInner s (sub hs)).union
      (split.compactOuter s (sub hs))) old room (u.union v)
    have rq := g.hasRoom a (u'.union v')
    refine ⟨q, a, rq, same_groups pos g a (old.close a room rq (u.union v) (u'.union v')) u v ?_⟩
    intro x y hx hy
    exact (gap s (sub hs) _ hx _ hy).trans (angle_phase_le x y)
  choose! f around margin good using localGap
  refine ⟨f, ?_, ?_, good⟩
  · intro s hs
    apply Metric.continuousWithinAt_iff.mpr
    intro ε he
    obtain ⟨e, he', near⟩ := motion (min ε (δ / 4)) (lt_min he (by positivity))
    refine ⟨e, he', fun z hz dz ↦ ?_⟩
    obtain ⟨u, v⟩ := near z (sub hz) s (sub hs) dz
    obtain ⟨u', v'⟩ := near s (sub hs) z (sub hz) (by rwa [dist_comm])
    have shrink {q} (h : HasRoom q m (δ / 4)) : HasRoom q m (min ε (δ / 4)) :=
      ⟨by linarith [h.1, min_le_right ε (δ / 4)], by linarith [h.2, min_le_right ε (δ / 4)]⟩
    exact (around z hz).close (around s hs) (shrink (margin z hz)) (shrink (margin s hs))
      (u.union v) (u'.union v') |>.trans_le (min_le_left _ _)
  · have a := around t (left_mem_Icc.mpr le)
    exact Prod.ext (a.left.unique old.left) (a.right.unique old.right)

/-- The midpoint stays at arc distance at least δ/2 from the spectrum. -/
lemma midpoint_clearance (unit : IsUnitaryFamily W) (split : IsSpectralPartition W S R)
    {f : ℝ → ℝ × ℝ} (gap : ∀ s ∈ I₀, IsGap (S s) (R s) δ (f s)) :
    HasCutClearance W (fun s ↦ ((f s).1 + (f s).2) / 2) δ := by
  intro s hs z hz
  obtain ⟨y, hy, ey⟩ := lift_turn (spectrum.norm_eq_one_of_unitary (unit s hs) hz) (f s).1
  rw [split.cover s hs, ← ey] at hz
  have lo := ((gap s hs).free y hz).resolve_left hy.1.not_ge
  have len := (gap s hs).length
  exact ⟨y, ⟨by linarith, by linarith [hy.2]⟩, ey.symm⟩

end SpectralGap
end ContinuousEvolutions
end
