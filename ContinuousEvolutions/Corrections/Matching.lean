/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Matching
public import ContinuousEvolutions.Corrections.TimeScale
public import ContinuousEvolutions.Corrections.Jets
public import ContinuousEvolutions.Corrections.UniformJet
public import ContinuousEvolutions.Preliminaries.IntegralEquation
public import ContinuousEvolutions.Corrections.TaylorNorm
public import ContinuousEvolutions.Definitions.TaylorExpansion
import all ContinuousEvolutions.Matching.Smoothness
import all ContinuousEvolutions.Matching.Cancellation
import all ContinuousEvolutions.Matching.Derivatives
import all ContinuousEvolutions.Corrections.RotatingFrame

/-!
# Equality of the two Dyson series at every center
-/

noncomputable section
namespace ContinuousEvolutions
open Set Finset
open Complex (I)
local notation "I₀" => Icc (0 : ℝ) 1
local notation "𝕁" => Icc (-1 / 2 : ℝ) (1 / 2)
namespace TaylorSeries
open TaylorNorm Jet
variable {A : Type*} [CStarAlgebra A] {H : ℝ → A} {s : ℝ} {F : A} {σ : JetScale}
local notation "𝒞" => C(𝕁, A)

/-- Differentiating a Taylor expansion in the displacement and multiplying by 1/T gives the
Taylor polynomial of the family differentiated in the center and multiplied by 1/T. -/
private theorem d_taylor (σ : JetScale) (s : ℝ) (f : ℕ → ℝ → A) :
    dLinear (A := A) σ (taylor σ s f) = taylor σ s (partialD f) := by
  ext ⟨n,j⟩ hi
  rw [coeff_taylor _ _ hi]
  cases n with
  | zero => simp [coeff_d_zero, jet, partialD]
  | succ n =>
    have hj : (n,j+1) ∈ σ.indices := by
      simp only [JetScale.indices, mem_tri] at *
      omega
    rw [coeff_d _ hi, coeff_taylor _ _ hj, smul_smul]
    simp only [jet, partialD, iteratedDerivWithin_succ', Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    congr 1
    field_simp

/-- Applying the scaled derivative j times to a Taylor expansion gives the Taylor polynomial of the
family to which it has been applied j times. -/
private theorem pow_d (σ : JetScale) (s : ℝ) (f : ℕ → ℝ → A) (j : ℕ) :
    (dLinear (A := A) σ ^ j) (taylor σ s f) = taylor σ s (partialD^[j] f) := by
  have h : Function.Semiconj (taylor σ s) partialD (dLinear (A := A) σ) :=
    fun g ↦ (d_taylor σ s g).symm
  rw [Module.End.pow_apply, h.iterate_right j f]

/-- Translating the Taylor expansion of a regular family by t/T gives the Taylor polynomial of the
translated family, for each t in [−1/2, 1/2]. -/
private theorem translated {f : ℕ → ℝ → A} (sf : IsRegular σ.k (σ.k + 1) f)
    (hs : s ∈ I₀) (t : 𝕁) :
    JetSeries.shift (dLinear (A := A) σ) σ.k t (taylor σ s f) =
      taylor σ s (atTime (taylorPath f) t) := by
  rw [JetSeries.shift_apply]
  ext p hp
  obtain ⟨hn,hj⟩ := mem_tri.mp hp
  rw [coeff_sum, coeff_taylor _ _ hp, jet, atTime_taylorPath f hn, iteratedDerivWithin_sum
    (f := fun i ↦ (t.val ^ i / i.factorial) • partialD^[i] f p.1)
    hs uniqueDiffOn_Icc_zero_one (fun i _ ↦
    (((partial_reg sf σ.k.le_succ i).at_index hn hj).const_smul _ s hs)), smul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [coeff_smul, pow_d, coeff_taylor _ _ hp, iteratedDerivWithin_const_smul_field, smul_comm]
  rfl

/-- Taylor expansion preserves differences of sufficiently regular families. -/
private theorem taylor_sub {f g : ℕ → ℝ → A} (hs : s ∈ I₀)
    (hf : IsRegular σ.k (σ.k + 1) f) (hg : IsRegular σ.k (σ.k + 1) g) :
    taylor σ s (f-g) = taylor σ s f - taylor σ s g := by
  rw [eq_sub_iff_add_eq, ← taylor_add hs (hf.sub hg) hg, sub_add_cancel]

/-- The Taylor polynomial in displacement and 1/T at time t. -/
private def pathJet (σ : JetScale) (s : ℝ) (f : ℕ → ℝ → 𝒞) (t : ℝ) :=
  taylor σ s (atTime f (clamp t))

/-- The Taylor polynomial of a regular family of paths is continuous in time. -/
private theorem continuous_pathJet {f : ℕ → ℝ → 𝒞} (hf : IsRegular σ.k (σ.k + 1) f)
    (hs : s ∈ I₀) : Continuous (pathJet σ s f) := by
  refine continuous_of_coeff fun p hp ↦ ?_
  simp only [pathJet, coeff_taylor _ _ hp, at_jet hf hs hp]
  exact ((jet s f p).continuous.comp continuous_projIcc).const_smul _

/-- At a time in [−1/2, 1/2] the Taylor polynomial of a family of paths is the Taylor expansion of
its values at that time. -/
private theorem pathJet_val (σ : JetScale) (s : ℝ) (v : ℕ → ℝ → 𝒞) (t : 𝕁) :
    pathJet σ s v t = taylor σ s (atTime v t) := by simp [pathJet, clamp]

/-- Evaluation at a fixed time carries the Cauchy product of two families of paths to the
Cauchy product of their values. -/
private lemma at_product (b z : ℕ → ℝ → 𝒞) (t : 𝕁) :
    atTime (cauchyProduct b z) t = cauchyProduct (atTime b t) (atTime z t) := by
  funext n x
  simp [cauchyProduct, atTime]

/-- At each time the Taylor polynomial of the Cauchy product of two regular families of paths is the
truncated product of their Taylor polynomials. -/
private theorem pathJet_mul {u v : ℕ → ℝ → 𝒞} (hs : s ∈ I₀)
    (hu : IsRegular σ.k (σ.k + 1) u) (hv : IsRegular σ.k (σ.k + 1) v) (t : ℝ) :
    pathJet σ s (cauchyProduct u v) t = pathJet σ s u t * pathJet σ s v t := by
  rw [pathJet, at_product, taylor_mul hs (at_reg hu _) (at_reg hv _)]
  rfl

/-- On the unit G is −i times the path of Taylor polynomials of v. -/
private abbrev IsGeneratorOf {σ : JetScale} (G : ℝ → Jet σ A) (s : ℝ) (v : ℕ → ℝ → 𝒞) : Prop :=
  ∀ t : 𝕁, G t = (-I) • pathJet σ s v t

/-- If each coefficient of u is −i times the integral of the coefficient of v from −1/2, then the
Taylor polynomial of u is the integral of −i times the Taylor polynomial of v. -/
private theorem primitive_path {u v : ℕ → ℝ → 𝒞} (hs : s ∈ I₀)
    (hu : IsRegular σ.k (σ.k + 1) u) (hv : IsRegular σ.k (σ.k + 1) v)
    (eq : ∀ n, EqOn (u n) (prim ∘ v n) I₀) {G : ℝ → Jet σ A} (cg : Continuous G)
    (hg : IsGeneratorOf G s v) (t : 𝕁) :
    pathJet σ s u t = ∫ x in (-1/2 : ℝ)..t.val, G x := by
  ext p hp
  obtain ⟨hn,hj⟩ := mem_tri.mp hp
  rw [pathJet_val, coeff_taylor _ _ hp, at_jet hu hs hp, jet,
    iteratedDerivWithin_congr (eq p.1) hs, mapped prim (hv.at_index hn hj) hs,
    ← evalCLM_apply, ← (evalCLM (A := A) σ p).intervalIntegral_comp_comm
      (cg.intervalIntegrable ..)]
  let f := jet s v p
  change _ • ((-I) • primitive f t) = _
  rw [primitive_eval f (g := f ∘ clamp) (by intro x; simp [clamp]),
    ← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le t.property.1] at hx
  have h : x ∈ 𝕁 := ⟨hx.1,hx.2.trans t.property.2⟩
  rw [evalCLM_apply, hg ⟨x,h⟩, coeff_smul, pathJet, coeff_taylor _ _ hp,
    at_jet hv hs hp, smul_comm]
  rfl

/-- The relative generator after subtraction of its constant term. -/
private def relative (b z : ℕ → ℝ → 𝒞) :=
  b - front b + (cauchyProduct b z - cauchyProduct z (front b))

/-- In the frame rotating with F, each Dyson coefficient of positive order is −i times the
integral of the relative generator of that order from −1/2. At order zero both sides vanish. -/
private theorem relative_eq (na : HasInverseAverage H) (hf : IsSelfAdjoint F) (n : ℕ) :
    EqOn (tail (framePath H F) n) (prim ∘ relative (gen H F) (tail (framePath H F)) n) I₀ := by
  cases n with
  | zero => intro x _; simp [relative, cauchyProduct, front, tail]
  | succ n =>
    have h : relative (gen H F) (tail (framePath H F)) (n + 1) =
        gen H F (n + 1) + cross (gen H F) (framePath H F) n := by
      simp only [relative, Pi.add_apply, Pi.sub_apply, cross_eq]
      simp [front]
    rw [h, tail, if_neg (Nat.succ_ne_zero _)]
    exact frame_equation hf na n

/-- The Taylor polynomial of the relative generator of b and z is b − b₀ + (b z − z b₀) with each
family replaced by its Taylor polynomial, where b₀ is the term of b of order zero in 1/T. -/
private theorem relative_jet {b z : ℕ → ℝ → 𝒞} (hs : s ∈ I₀)
    (hb : IsRegular σ.k (σ.k + 1) b) (hz : IsRegular σ.k (σ.k + 1) z) (t : ℝ) :
    let p := fun v ↦ pathJet σ s v t
    p (relative b z) = p b - p (front b) + (p b * p z - p z * p (front b)) := by
  intro p
  have sub {v u : ℕ → ℝ → 𝒞} (hv : IsRegular σ.k (σ.k + 1) v)
      (hu : IsRegular σ.k (σ.k + 1) u) : p (v-u) = p v - p u :=
    taylor_sub hs (at_reg hv _) (at_reg hu _)
  have add {v u : ℕ → ℝ → 𝒞} (hv : IsRegular σ.k (σ.k + 1) v)
      (hu : IsRegular σ.k (σ.k + 1) u) : p (v+u) = p v + p u :=
    taylor_add hs (at_reg hv _) (at_reg hu _)
  have hc := regular_front hb
  rw [relative, add (hb.sub hc) ((hb.mul hz).sub (hz.mul hc)), sub hb hc,
    sub (hb.mul hz) (hz.mul hc)]
  unfold p
  rw [pathJet_mul hs hb hz, pathJet_mul hs hz hc]

/-- The Taylor expansion commutes with rotation by the constant F. -/
private theorem rotate_path (F : A) {v : ℕ → ℝ → 𝒞} (hs : s ∈ I₀)
    (hv : IsRegular σ.k (σ.k + 1) v) (t : 𝕁) :
    JetSeries.rot σ F t (taylor σ s (atTime v t)) = (-I) • pathJet σ s (rotated F v) t := by
  ext p hp
  obtain ⟨hn, hj⟩ := mem_tri.mp hp
  rw [JetSeries.coeff_rot _ _ _ hp, coeff_taylor _ _ hp, coeff_smul, pathJet_val,
    coeff_taylor _ _ hp, at_jet hv hs hp, at_jet (regular_rotated F hv) hs hp,
    jet, jet, rotated, mapped _ (hv.at_index hn hj) hs, rotate_eval]
  simp [conjH]

/-- The corrections cancel the Dyson coefficients of orders 1 to K − 1 at every center. -/
public abbrev CancelDyson (H : ℝ → A) (K : ℕ) : Prop :=
  ∀ n, 1 ≤ n → n < K → ∀ s ∈ I₀, dysonEndpoint (corrections H) n s = 0

/-- If the Dyson coefficients of orders 1 to K − 1 vanish at the right endpoint for every center,
then the Taylor polynomial of the positive-order terms in the frame rotating with F is zero
there. -/
private theorem pathJet_eq_zero (hs : s ∈ I₀)
    (cancel : CancelDyson H (σ.k + 1)) :
    pathJet σ s (tail (framePath H F)) (1/2) = 0 := by
  ext p hp
  have he : EqOn (atTime (tail (framePath H F)) edge p.1) (fun _ ↦ 0) I₀ := by
    intro x hx
    cases h : p.1 with
    | zero => simp [atTime,tail]
    | succ k =>
      have bound := (mem_tri.mp hp).1
      exact framePath_edge_of_eq_zero (cancel _ k.succ_pos (by omega) _ hx)
  change (pathJet σ s (tail (framePath H F)) edge).coeff p = _
  rw [pathJet_val, coeff_taylor _ _ hp, Jet.coeff_zero, jet,
    iteratedDerivWithin_congr he hs, iteratedDerivWithin_const, ite_self, smul_zero]

open JetSeries

/-- If the coefficient of order zero in 1/T vanishes at the center, then the Taylor expansion has
no constant term. -/
private theorem hasOrderAtLeast_taylor (σ : JetScale) (s : ℝ) (f : ℕ → ℝ → A) (hf : f 0 s = 0) :
    HasOrderAtLeast 1 (taylor σ s f) := by
  rintro ⟨n,j⟩ hp lt
  dsimp at lt
  have le : n ≤ (σ.k + 2) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos _)
  rw [coeff_taylor _ _ hp]
  simp [jet, show n = 0 by omega, show j = 0 by omega, hf]

/-- If the Dyson coefficients of orders 1 to K − 1 vanish, the two evolutions agree. -/
private theorem dyson_eq_of_cancel (σ : JetScale) (na : HasInverseAverage H)
    (sm : IsSmoothAtOrder (σ.k + 1) H) (hs : s ∈ I₀)
    (cancel : CancelDyson H (σ.k + 1)) :
    let y := offset H (H s)
    dyson (shifted (H s) (taylor σ s (front y) + taylor σ s (tail y))) (1/2) =
      dyson (fun t ↦ rot σ (H s) t (taylor σ s (front y))) (1/2) := by
  intro y
  have reg := regular_offset na sm σ.k.le_succ (H s)
  have eq : front y + tail y = y := by
    funext n
    cases n <;> simp [tail, front]
  rw [← taylor_add hs (regular_front reg) (regular_tail reg), eq]
  have hy := hasOrderAtLeast_taylor σ s y (by simp [y, offset, corrections_zero])
  have hh := hasOrderAtLeast_taylor σ s (front y) (by simp [y, front, offset, corrections_zero])
  let b := gen H (H s)
  let z := tail (framePath H (H s))
  let B := shifted (H s) (taylor σ s y)
  let C := fun t ↦ rot σ (H s) t (taylor σ s (front y))
  let W := pathJet σ s z
  have ht := regular_taylorPath reg σ.k.le_succ
  have hb := regular_rotated (H s) ht
  have hz : IsRegular σ.k (σ.k + 1) z :=
    regular_tail fun n hn ↦ path_regular na sm (H s) (hn.trans σ.k.le_succ)
  have cB : Continuous B := continuous_shifted _ _
  have cC : Continuous C := continuous_rot (fun _ ↦ _) continuous_const
  have cW : Continuous W := continuous_pathJet hz hs
  refine dyson_eq_of_relative_eq_zero ⟨cB, hy.shifted _⟩ ⟨cC, hh.rot _⟩ cW ?_
    (pathJet_eq_zero hs cancel)
  let G t := B t - C t + (B t * W t - W t * C t)
  have cg : Continuous G := (cB.sub cC).add ((cB.mul cW).sub (cW.mul cC))
  have hv : IsRegular σ.k (σ.k + 1) (relative b z) :=
    (hb.sub (regular_front hb)).add ((hb.mul hz).sub (hz.mul (regular_front hb)))
  have hg (t : 𝕁) : G t = (-I) • pathJet σ s (relative b z) t := by
    have hB : B t = (-I) • pathJet σ s b t := by
      unfold B
      rw [shifted, translated reg hs]
      exact rotate_path _ hs ht t
    have hC : C t = (-I) • pathJet σ s (front b) t := by
      have e : front b = rotated (H s) (front (taylorPath y)) := by
        funext n x
        cases n <;> simp [b, y, gen, rotated, front]
      have c : atTime (front (taylorPath y)) t = front y := by
        funext n x
        cases n <;> simp [atTime, front, taylorPath, term, liftTerm, ContinuousEvolutions.weight]
      rw [e, ← rotate_path _ hs (regular_front ht), c]
    unfold G
    have rel := relative_jet (b := b) (z := z) hs hb hz t.val
    dsimp only at rel
    rw [rel, hB, hC, smul_add, smul_sub, smul_sub,
      ← smul_mul_assoc, ← mul_smul_comm _ (pathJet σ s z t)]
  intro t ht
  rw [← neg_div] at ht ⊢
  exact primitive_path hs hz hv (relative_eq na (na.herm s hs)) cg hg ⟨t,ht⟩

/-- The part of order zero in 1/T of the corrected Hamiltonian minus H(s) is H − H(s). -/
private theorem front_eq (H : ℝ → A) (s : ℝ) :
    front (offset H (H s)) = fun n t ↦ if n = 0 then -(H s) + H t else 0 := by
  funext n t
  cases n <;> simp [front, offset, corrections_zero]

/-- The part of positive order in 1/T of the corrected Hamiltonian minus H(s) consists of the
corrections Yₙ with n ≥ 1. -/
private theorem tail_eq (H : ℝ → A) (s : ℝ) :
    tail (offset H (H s)) = fun n t ↦ if n = 0 then 0 else corrections H n t := by
  funext n t
  cases n <;> simp [tail, offset]

/-- Each coefficient of the Taylor expansion of H − H(s) at s is continuous in the center s. -/
private theorem front_cont (sm : IsSmoothAtOrder (σ.k + 1) H) (p : Idx) (hp : p ∈ σ.indices) :
    Continuous (fun s : I₀ ↦ (taylor σ s (front (offset H (H s)))).coeff p) := by
  obtain ⟨_,hl⟩ := mem_tri.mp hp
  simp only [coeff_taylor _ _ hp, jet, front_eq]
  by_cases hn : p.1 = 0
  · simp only [hn, ↓reduceIte]
    by_cases hj : p.2 = 0
    · simp [hj, continuous_const]
    simp only [iteratedDerivWithin_const_add (Nat.pos_of_ne_zero hj)]
    exact continuous_const.smul (continuousOn_iff_continuous_restrict.mp
      (sm.continuousOn_iteratedDerivWithin (Nat.cast_le.mpr (by omega)) uniqueDiffOn_Icc_zero_one))
  simp [hn, continuous_const]

/-- Each coefficient at s of the Taylor expansion of the corrections of positive order is
continuous in the center s. -/
private theorem tail_cont (na : HasInverseAverage H) (sm : IsSmoothAtOrder (σ.k + 1) H)
    (p : Idx) (hp : p ∈ σ.indices) :
    Continuous (fun s : I₀ ↦ (taylor σ s (tail (offset H (H s)))).coeff p) := by
  obtain ⟨hn,hj⟩ := mem_tri.mp hp
  have reg := (regular_tail (regular_offset na sm σ.k.le_succ (H 0))).at_index hn hj
  rw [tail_eq] at reg
  simp only [coeff_taylor _ _ hp, jet, tail_eq]
  exact continuous_const.smul (continuousOn_iff_continuous_restrict.mp
    (reg.continuousOn_iteratedDerivWithin (m := p.2) le_rfl uniqueDiffOn_Icc_zero_one))

/-- X is the Taylor polynomial of H_T − H. -/
public abbrev IsCorrectionPart {S : JetScale} (X : TaylorPolynomial S A) (H : ℝ → A) : Prop :=
  ∀ (n j : ℕ) (s : I₀), n < S.k + 1 → n + j ≤ S.k + 1 → X.coeff (n, j) s =
    if n = 0 then 0 else (j.factorial : ℝ)⁻¹ • derivOrder j (corrections H n) s

/-- Δ is the Taylor polynomial of H − H(s). -/
public abbrev IsNonconstantPart {S : JetScale} (Δ : TaylorPolynomial S A) (H : ℝ → A) : Prop :=
  ∀ (n j : ℕ) (s : I₀), n < S.k + 1 → n + j ≤ S.k + 1 → Δ.coeff (n, j) s =
    if n = 0 ∧ j ≠ 0 then (j.factorial : ℝ)⁻¹ • derivOrder j H s else 0

/-- In the frame rotating with H(s), the shifted ΔH + X and the unshifted ΔH give the
same evolution, where ΔH and X are the Taylor polynomials of H − H(s) and H_T − H.
Their coefficients are continuous in the center, including at the endpoints. -/
public theorem exists_matched_taylorPolynomials (σ : JetScale) (na : HasInverseAverage H)
    (sm : ContDiffOn ℝ (σ.k + 1 : ℕ) H I₀) {κ : ℝ}
    (hr : Jet.HasMatchedWeight σ κ)
    {G : C(I₀, A)} (hg : IsRestriction G H)
    (cancel : CancelDyson H (σ.k + 1)) :
    ∃ ΔH X : TaylorPolynomial σ A,
      IsCorrectionPart X H ∧
      HasOrderAtLeast 1 ΔH ∧ HasOrderAtLeast 1 X ∧ ‖ΔH‖ = scaleSum H (σ.k + 1) κ σ.T₀ ∧
      HaveSameEndpoint (shifted G (ΔH + X)) (fun t ↦ rot σ G t ΔH) := by
  let y (s : I₀) := offset H (H s)
  let ΔH := liftBase (fun s : I₀ ↦ taylor σ s (front (y s))) (front_cont sm)
  let X := liftBase (fun s : I₀ ↦ taylor σ s (tail (y s))) (tail_cont na sm)
  have hΔ (s : I₀) : atBase (A := A) σ s ΔH = taylor σ s (front (y s)) := atBase_lift s _ _
  have hx (s : I₀) : atBase (A := A) σ s X = taylor σ s (tail (y s)) := atBase_lift s _ _
  have positive {z : Jet σ C(I₀, A)} (hz : ∀ s : I₀, HasOrderAtLeast 1 (atBase (A := A) σ s z)) :
      HasOrderAtLeast 1 z := by
    intro p hp lt
    exact ContinuousMap.ext fun s ↦ (coeff_atBase s z p).symm.trans (hz s p hp lt)
  have pΔ : HasOrderAtLeast 1 ΔH := positive fun s ↦ by
    rw [hΔ]
    exact hasOrderAtLeast_taylor _ _ _ (by simp [y, front, offset, corrections_zero])
  have px : HasOrderAtLeast 1 X := positive fun s ↦ by
    rw [hx]
    exact hasOrderAtLeast_taylor _ _ _ (by simp [tail])
  refine ⟨ΔH, X, ?_, pΔ, px,
    input_norm (fun s ↦ (hΔ s).trans (by unfold y; rw [front_eq])) hr, ?_⟩
  · intro n j s hn hj
    have hp : (n, j) ∈ σ.indices := mem_tri.mpr ⟨Nat.le_of_lt_succ hn, hj⟩
    rw [← coeff_atBase, hx, coeff_taylor _ _ hp]
    by_cases h : n = 0 <;> simp [jet, y, tail_eq, h, derivOrder]
  apply ext_atBase
  intro s
  rw [atBase_dyson s (continuous_shifted G _), atBase_dyson s
    (continuous_rot (F := G) (fun _ ↦ ΔH) continuous_const)]
  simp only [shifted, atBase_rot, atBase_shift, map_add (atBase (A := A) σ s),
    hΔ, hx, hg]
  exact dyson_eq_of_cancel σ na sm s.property cancel

/-- The Taylor polynomial of H − H(s) has coefficients H⁽ʲ⁾/j! for j ≥ 1 and no other terms. -/
public theorem exists_taylorPolynomial_sub_base (σ : JetScale)
    (sm : ContDiffOn ℝ (σ.k + 1 : ℕ) H I₀) {κ : ℝ}
    (hr : Jet.HasMatchedWeight σ κ) :
    ∃ ΔH : TaylorPolynomial σ A,
      IsNonconstantPart ΔH H ∧
      ‖ΔH‖ = scaleSum H (σ.k + 1) κ σ.T₀ := by
  let ΔH := liftBase (fun s : I₀ ↦ taylor σ s (front (offset H (H s)))) (front_cont sm)
  have hΔ (s : I₀) : atBase (A := A) σ s ΔH = taylor σ s (front (offset H (H s))) :=
    atBase_lift s _ _
  refine ⟨ΔH, fun n j s hn hj ↦ ?_, input_norm (fun s ↦ (hΔ s).trans (by rw [front_eq])) hr⟩
  rw [← coeff_atBase, hΔ, coeff_taylor _ _ (mem_tri.mpr ⟨Nat.le_of_lt_succ hn, hj⟩), front_eq]
  by_cases h : n = 0
  · by_cases z : j = 0
    · simp [jet, h, z]
    · simp [jet, h, z, derivOrder, iteratedDerivWithin_const_add (Nat.pos_of_ne_zero z)]
  · simp [jet, h]

/-- The family with H at n = 0 and zero elsewhere has the derivatives of H at n = 0 only. -/
private lemma derivOrder_single (n j : ℕ) (s : ℝ) :
    derivOrder j ((Pi.single 0 H : ℕ → ℝ → A) n) s = if n = 0 then derivOrder j H s else 0 := by
  cases n with
  | zero => simp
  | succ n => simp [derivOrder]

/-- The Taylor polynomial of H is H(s) plus the Taylor polynomial of H − H(s). -/
private lemma isTaylorPolynomial_iff_eq_add {S : JetScale} {G : C(I₀, A)} (hg : IsRestriction G H)
    {Ĥ Δ : TaylorPolynomial S A}
    (hcoeff : IsNonconstantPart Δ H) :
    IsTaylorPolynomial Ĥ (Pi.single 0 H) ↔ Ĥ = mon S 0 G + Δ := by
  have value (n j : ℕ) (s : I₀) (hn : n < S.k + 1) (hj : n + j ≤ S.k + 1) :
      (mon S 0 G + Δ).coeff (n, j) s =
        (j.factorial : ℝ)⁻¹ • derivOrder j ((Pi.single 0 H : ℕ → ℝ → A) n) s := by
    rw [coeff_add, coeff_mon (TaylorNorm.mem_tri.mpr ⟨Nat.le_of_lt_succ hn, hj⟩),
      ContinuousMap.add_apply, hcoeff n j s hn hj, derivOrder_single]
    cases n <;> cases j <;> simp [Prod.ext_iff, hg, derivOrder]
  refine ⟨fun h ↦ Jet.ext fun ⟨n, j⟩ hp ↦ ContinuousMap.ext fun s ↦ ?_, fun h ↦ h ▸ value⟩
  obtain ⟨hn, hj⟩ := TaylorNorm.mem_tri.mp hp
  exact (h n j s (Nat.lt_succ_of_le hn) hj).trans (value n j s (Nat.lt_succ_of_le hn) hj).symm

/-- Every family of class C^K has a Taylor polynomial. -/
public theorem exists_isTaylorPolynomial (S : JetScale) (sm : ContDiffOn ℝ (S.k + 1 : ℕ) H I₀)
    {κ : ℝ} (hr : Jet.HasMatchedWeight S κ) :
    ∃ Ĥ : TaylorPolynomial S A, IsTaylorPolynomial Ĥ (Pi.single 0 H) := by
  obtain ⟨Δ, hcoeff, _⟩ := exists_taylorPolynomial_sub_base S sm hr
  let G : C(I₀, A) := ⟨fun s ↦ H s, continuousOn_iff_continuous_restrict.mp sm.continuousOn⟩
  exact ⟨_, (isTaylorPolynomial_iff_eq_add (G := G) (fun _ ↦ rfl) hcoeff).mpr rfl⟩

/-- The coefficients of H_T − H are those of H_T for n ≥ 1, and zero for n = 0. -/
public theorem coeff_correctedTaylor_sub {S : JetScale} {Ĥ ĤT X : TaylorPolynomial S A}
    (base : IsTaylorPolynomial Ĥ (Pi.single 0 H)) (eq : ĤT = Ĥ + X) :
    IsTaylorPolynomial ĤT (corrections H) ↔
      IsCorrectionPart X H := by
  refine forall₅_congr fun n j s hn hj ↦ ?_
  rw [eq, coeff_add, ContinuousMap.add_apply, base n j s hn hj, derivOrder_single]
  rcases n with _ | n
  · simp [corrections_zero]
  · simp

/-- The norm of the nonconstant part of the Taylor polynomial is the time scale sum. -/
public theorem norm_taylorPolynomial_sub_base {S : JetScale} {κ : ℝ}
    (sm : ContDiffOn ℝ (S.k + 1 : ℕ) H I₀) (hr : Jet.HasMatchedWeight S κ)
    {G : C(I₀, A)} (hg : IsRestriction G H) {Ĥ : TaylorPolynomial S A}
    (taylor : IsTaylorPolynomial Ĥ (Pi.single 0 H)) :
    ‖Ĥ - mon S 0 G‖ = scaleSum H (S.k + 1) κ S.T₀ := by
  obtain ⟨Δ, hcoeff, size⟩ := exists_taylorPolynomial_sub_base S sm hr
  rw [(isTaylorPolynomial_iff_eq_add hg hcoeff).mp taylor, add_sub_cancel_left, size]

end TaylorSeries

/-- For constant H the uncorrected generator vanishes in the rotating frame.
Every correction Yₙ with n ≥ 1 and all its derivatives vanish on [0,1]. -/
public theorem corrections_eq_zero_of_constant {A : Type*} [CStarAlgebra A] {H : ℝ → A}
    (hc : IsConstantFamily H) (n : ℕ) (hn : 1 ≤ n) :
    EqOn (corrections H n) 0 I₀ ∧ ∀ j, derivativeNorm (corrections H n) j = 0 := by
  have zero (k : ℕ) (hk : 1 ≤ k) : EqOn (corrections H k) (fun _ ↦ 0) I₀ := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro s hs
      let Y := before k (corrections H)
      have gen (m : ℕ) (hm : 1 ≤ m) (t : ℝ) : generatorCoeff Y m s t = 0 := by
        rw [generatorCoeff, taylorCoeff_eq_sum, sum_eq_zero, map_zero]
        intro l _
        rcases l with _ | l
        · rw [show Y 0 = H by simp only [Y, before, if_pos (show 0 < k from hk),
            corrections_zero],
            Nat.sub_zero, iteratedDerivWithin_congr hc hs, iteratedDerivWithin_const,
            if_neg (Nat.ne_of_gt hm), smul_zero]
        have e : EqOn (Y (l + 1)) (fun _ ↦ 0) I₀ := by
          unfold Y before
          split
          · next hl => exact ih _ hl l.succ_pos
          exact fun _ _ ↦ rfl
        rw [iteratedDerivWithin_congr e hs, iteratedDerivWithin_const, ite_self, smul_zero]
      rw [correction_recursion H hk, dysonEndpoint, (dysonCoeff_recursion Y s).2 k hk,
        sum_eq_zero, smul_zero, map_zero, smul_zero]
      intro m hm
      simp only [gen m (Finset.mem_Icc.mp hm).1, zero_mul, intervalIntegral.integral_zero]
  refine ⟨zero n hn, fun j ↦ ?_⟩
  rw [derivativeNorm_const (zero n hn), ite_self, norm_zero]

end ContinuousEvolutions
end
