/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Corrections.Jets

/-!
# The finite Dyson series

When the generator has positive order, each factor raises (K + 1)n + j by at least one.
All products of length greater than K² then vanish.
-/

@[expose] public noncomputable section
namespace ContinuousEvolutions.JetSeries
open Finset TaylorNorm intervalIntegral

variable {S : JetScale} {A : Type*} [CStarAlgebra A]

/-- Order the terms T⁻ⁿxʲ by n and, for equal n, by j. As j ≤ K, the number (K + 1)n + j increases
in this order. The coefficients for which it is below n are zero. -/
def HasOrderAtLeast (n : ℕ) (x : Jet S A) : Prop :=
  ∀ p ∈ S.indices, (S.k + 2) * p.1 + p.2 < n → x.coeff p = 0

/-- A continuous generator without a term of order zero. -/
structure IsPositiveOrderGenerator (B : ℝ → Jet S A) : Prop where
  /-- The generator is continuous in time. -/
  continuous : Continuous B
  /-- At every time its coefficient of order zero vanishes. -/
  order : ∀ t, HasOrderAtLeast 1 (B t)

variable {n m : ℕ} {x y : Jet S A}

/-- Vanishing through an order implies vanishing through each lower order. -/
theorem HasOrderAtLeast.mono (h : m ≤ n) (hx : HasOrderAtLeast n x) : HasOrderAtLeast m x :=
  fun p hp lt ↦ hx p hp (lt.trans_le h)

/-- Vanishing beyond the largest retained weight forces the Taylor polynomial to be zero. -/
theorem HasOrderAtLeast.eq_zero (hx : HasOrderAtLeast ((S.k + 2) * S.k + 2) x) : x = 0 := by
  ext p hp
  obtain ⟨h₁, h₂⟩ := mem_tri.mp hp
  have le := Nat.mul_le_mul_left (S.k + 1) h₁
  rw [hx p hp (by rw [Nat.succ_mul, Nat.succ_mul _ S.k]; omega), Jet.coeff_zero]

/-- Addition preserves vanishing to a given order. -/
theorem HasOrderAtLeast.add (hx : HasOrderAtLeast n x) (hy : HasOrderAtLeast n y) :
    HasOrderAtLeast n (x + y) := by
  intro p hp lt
  rw [Jet.coeff_add, hx p hp lt, hy p hp lt, add_zero]

/-- The orders of vanishing add under multiplication. -/
theorem HasOrderAtLeast.mul (hx : HasOrderAtLeast n x) (hy : HasOrderAtLeast m y) :
    HasOrderAtLeast (n + m) (x * y) := by
  intro p hp lt
  rw [Jet.mul_def, Jet.coeff_sum]
  refine sum_eq_zero fun i hi ↦ ?_
  rw [Jet.coeff_sum]
  refine sum_eq_zero fun j hj ↦ ?_
  rw [Jet.coeff_mon hp]
  split
  · rename_i h
    rw [← h, Prod.fst_add, Prod.snd_add, mul_add] at lt
    by_cases l : (S.k + 2) * i.1 + i.2 < n
    · rw [hx i hi l, zero_mul]
    rw [hy j hj (by omega), mul_zero]
  · rfl

/-- The integral over an interval vanishes to a given order if the continuous integrand does
at each point of that interval. -/
private theorem hasOrderAtLeast_integral_on {f : ℝ → Jet S A} {a b : ℝ} (cf : Continuous f)
    (hf : ∀ s ∈ Set.uIcc a b, HasOrderAtLeast n (f s)) : HasOrderAtLeast n (∫ s in a..b, f s) := by
  intro p hp lt
  rw [← Jet.evalCLM_apply, ← (Jet.evalCLM (A := A) S p).intervalIntegral_comp_comm
    (cf.intervalIntegrable a b)]
  refine (integral_congr (g := fun _ ↦ (0 : A)) fun s hs ↦ hf s hs p hp lt).trans ?_
  simp

/-- Integration preserves vanishing to a given order. -/
theorem hasOrderAtLeast_integral {f : ℝ → Jet S A} (cf : Continuous f)
    (hf : ∀ s, HasOrderAtLeast n (f s)) (a b : ℝ) : HasOrderAtLeast n (∫ s in a..b, f s) :=
  hasOrderAtLeast_integral_on cf (fun s _ ↦ hf s)

/-- Agreement before position n passes to the integrals. -/
theorem integral_congr_below {f g : ℝ → Jet S A} (cf : Continuous f) (cg : Continuous g)
    (h : ∀ t, HasOrderAtLeast n (f t - g t)) (a b : ℝ) :
    HasOrderAtLeast n ((∫ t in a..b, f t) - ∫ t in a..b, g t) := by
  rw [← integral_sub (cf.intervalIntegrable ..) (cg.intervalIntegrable ..)]
  exact hasOrderAtLeast_integral (cf.sub cg) h a b

local notation "τ₀" => (-(1 / 2) : ℝ)

section
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {B : ℝ → R}

/-- The time-ordered integral of m + 1 factors of B. The factor −i is included in B. -/
def dysonTerm (B : ℝ → R) : ℕ → ℝ → R
  | 0 => fun t ↦ ∫ s in τ₀..t, B s
  | m + 1 => fun t ↦ ∫ s in τ₀..t, B s * dysonTerm B m s

/-- A continuous generator gives continuous iterated integrals. -/
theorem continuous_dysonTerm (cB : Continuous B) (m : ℕ) : Continuous (dysonTerm B m) := by
  induction m with
  | zero => exact continuous_primitive (fun _ _ ↦ cB.intervalIntegrable ..) _
  | succ m ih => exact continuous_primitive (fun _ _ ↦ (cB.mul ih).intervalIntegrable ..) _

end

variable {B C V : ℝ → Jet S A}

/-- For a generator of positive order, the time-ordered integral of m + 1 factors has order
at least m + 1. -/
private theorem hasOrderAtLeast_dysonTerm (hB : IsPositiveOrderGenerator B)
    (m : ℕ) (t : ℝ) : HasOrderAtLeast (m + 1) (dysonTerm B m t) := by
  induction m generalizing t with
  | zero => exact hasOrderAtLeast_integral hB.continuous hB.order _ _
  | succ m ih =>
    rw [add_comm (m + 1)]
    exact hasOrderAtLeast_integral (hB.continuous.mul (continuous_dysonTerm hB.continuous m))
      (fun s ↦ (hB.order s).mul (ih s)) _ _

/-- The Dyson sum omits the identity and retains products of length at most K².
For a generator of positive order this includes every nonzero term of positive length. -/
def dyson (B : ℝ → Jet S A) (t : ℝ) :=
  ∑ m ∈ range ((S.k + 2) * S.k + 1), dysonTerm B m t

/-- The Dyson expansion of a continuous path is continuous. -/
theorem continuous_dyson (cB : Continuous B) : Continuous (dyson B) :=
  continuous_finset_sum _ fun m _ ↦ continuous_dysonTerm cB m

/-- For a generator of positive order, the product of the next length vanishes. -/
theorem dyson_eq (hB : IsPositiveOrderGenerator B) (t : ℝ) :
    dyson B t = ∫ s in τ₀..t, B s + B s * dyson B s := by
  have cB := hB.continuous
  rw [integral_add (g := fun s ↦ B s * dyson B s) (cB.intervalIntegrable ..)
    ((cB.mul (continuous_dyson cB)).intervalIntegrable ..)]
  unfold dyson
  simp only [Finset.mul_sum]
  rw [integral_finset_sum (f := fun m s ↦ B s * dysonTerm B m s)
    (fun m _ ↦ (cB.mul (continuous_dysonTerm cB m)).intervalIntegrable ..)]
  change _ = dysonTerm B 0 t + ∑ m ∈ range ((S.k + 2) * S.k + 1), dysonTerm B (m + 1) t
  rw [add_comm (dysonTerm B 0 t),
    ← sum_range_succ' (fun m ↦ dysonTerm B m t),
    sum_range_succ _ ((S.k + 2) * S.k + 1),
    HasOrderAtLeast.eq_zero (hasOrderAtLeast_dysonTerm hB _ t), add_zero]

/-- On [−1/2, 1/2] the path V is the integral of f from −1/2. -/
abbrev IsIntegralFromLeft (V f : ℝ → Jet S A) : Prop :=
  ∀ t ∈ Set.Icc τ₀ (1 / 2), V t = ∫ s in τ₀..t, f s

/-- The Dyson sums of B and C from −1/2 agree at 1/2. -/
abbrev HaveSameEndpoint (B C : ℝ → Jet S A) : Prop := dyson B (1 / 2) = dyson C (1 / 2)

/-- The integral equation determines the evolution term by term. -/
theorem dyson_unique (hB : IsPositiveOrderGenerator B)
    (cV : Continuous V) (eqV : IsIntegralFromLeft V fun s ↦ B s + B s * V s) :
    ∀ t ∈ Set.Icc τ₀ (1 / 2), V t = dyson B t := by
  have cB := hB.continuous
  have cW := continuous_dyson cB
  have agree (j : ℕ) (t : ℝ) (ht : t ∈ Set.Icc τ₀ (1 / 2)) :
      HasOrderAtLeast j (V t - dyson B t) := by
    induction j generalizing t with
    | zero => exact fun _ _ lt ↦ (Nat.not_lt_zero _ lt).elim
    | succ j ih =>
      rw [eqV t ht, dyson_eq hB t, ← integral_sub
        (f := fun s ↦ B s + B s * V s) (g := fun s ↦ B s + B s * dyson B s)
        ((cB.add (cB.mul cV)).intervalIntegrable ..)
        ((cB.add (cB.mul cW)).intervalIntegrable ..), add_comm j]
      simp only [add_sub_add_left_eq_sub, ← mul_sub]
      apply hasOrderAtLeast_integral_on (cf := cB.mul (cV.sub cW))
      rw [Set.uIcc_of_le ht.1]
      exact fun s hs ↦ (hB.order s).mul (ih s ⟨hs.1, hs.2.trans ht.2⟩)
  exact fun t ht ↦ sub_eq_zero.mp ((agree _ t ht).eq_zero)

local notation "τ₁" => (1 / 2 : ℝ)

/-- The evolution from −1/2 solves the differential equation. -/
private theorem dyson_deriv (hB : IsPositiveOrderGenerator B) (t : ℝ) :
    HasDerivAt (fun s ↦ 1 + dyson B s) (B t * (1 + dyson B t)) t := by
  rw [mul_add, mul_one]
  have c := hB.continuous.add (hB.continuous.mul (continuous_dyson hB.continuous))
  exact ((c.integral_hasStrictDerivAt τ₀ t).hasDerivAt.congr_of_eventuallyEq
    (Filter.Eventually.of_forall (dyson_eq hB))).const_add 1

/-- In the rotating frame, 1 + U evolves from time zero with generator B, and U is continuous. -/
def FromCenter (B U : ℝ → Jet S A) : Prop :=
  Continuous U ∧ ∀ t, U t = ∫ s in 0..t, B s * (1 + U s)

/-- In the rotating frame, 1 + W evolves back to time zero with generator C, and W is continuous. -/
def ToCenter (C W : ℝ → Jet S A) : Prop :=
  Continuous W ∧ ∀ t, W t = ∫ s in 0..t, -((1 + W s) * C s)

variable {U W : ℝ → Jet S A}

/-- The evolution from the center solves the differential equation. -/
theorem FromCenter.deriv (hu : FromCenter B U) (cB : Continuous B) (t : ℝ) :
    HasDerivAt (fun s ↦ 1 + U s) (B t * (1 + U t)) t := by
  have c : Continuous fun s ↦ B s * (1 + U s) := cB.mul (continuous_const.add hu.1)
  exact ((c.integral_hasStrictDerivAt 0 t).hasDerivAt.congr_of_eventuallyEq
    (Filter.Eventually.of_forall hu.2)).const_add 1

/-- Matching over the unit gives the centered endpoint identity in the rotating frame. -/
private theorem FromCenter.endpoint (hu : FromCenter B U)
    (hB : IsPositiveOrderGenerator B) (matchH : HaveSameEndpoint B C) :
    1 + U τ₁ = (1 + dyson C τ₁) * (1 + U τ₀) := by
  have cB := hB.continuous
  rw [← matchH]
  let D t := 1 + U t - (1 + dyson B t) * (1 + U τ₀)
  have cd : Continuous D :=
    (continuous_const.add hu.1).sub
      ((continuous_const.add (continuous_dyson cB)).mul continuous_const)
  have deriv (t : ℝ) : HasDerivAt D (B t * D t) t :=
    ((hu.deriv cB t).sub ((dyson_deriv hB t).mul_const (1 + U τ₀))).congr_deriv
      (by unfold D; noncomm_ring)
  have agree (j : ℕ) (t : ℝ) : HasOrderAtLeast j (D t) := by
    induction j generalizing t with
    | zero => exact fun _ _ lt ↦ by omega
    | succ j ih =>
      have init : D τ₀ = 0 := by unfold D; rw [dyson_eq hB]; simp
      have eq := integral_eq_sub_of_hasDerivAt (a := τ₀) (b := t)
        (fun s _ ↦ deriv s) ((cB.mul cd).intervalIntegrable ..)
      rw [init, sub_zero] at eq
      rw [← eq, add_comm j]
      exact hasOrderAtLeast_integral (cB.mul cd) (fun s ↦ (hB.order s).mul (ih s)) _ _
  exact sub_eq_zero.mp (agree _ τ₁).eq_zero

/-- The derivative of the product of the two centered evolutions. -/
private theorem product_deriv (hw : ToCenter C W) (cC : Continuous C)
    (du : ∀ t, HasDerivAt U (B t * U t) t) (t : ℝ) :
    HasDerivAt (fun s ↦ (1 + W s) * U s) ((1 + W t) * (B t - C t) * U t) t := by
  have c : Continuous fun s ↦ -((1 + W s) * C s) := ((continuous_const.add hw.1).mul cC).neg
  have dw : HasDerivAt W (-((1 + W t) * C t)) t :=
    (c.integral_hasStrictDerivAt 0 t).hasDerivAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall hw.2)
  exact ((dw.const_add 1).mul (du t)).congr_deriv (by noncomm_ring)

/-- Matching the two evolutions over the unit makes the product equal at the two ends. -/
theorem product_endpoints (hu : FromCenter B U) (hw : ToCenter C W)
    (hB : IsPositiveOrderGenerator B) (hC : IsPositiveOrderGenerator C)
    (matchH : HaveSameEndpoint B C) :
    (1 + W τ₁) * (1 + U τ₁) = (1 + W τ₀) * (1 + U τ₀) := by
  have d := product_deriv hw hC.continuous (dyson_deriv hC)
  simp only [sub_self, mul_zero, zero_mul] at d
  have eq := integral_eq_sub_of_hasDerivAt (a := τ₀) (b := τ₁)
    (fun s _ ↦ d s) intervalIntegrable_const
  rw [integral_zero, dyson_eq hC τ₀, integral_same, add_zero, mul_one] at eq
  rw [hu.endpoint hB matchH, ← mul_assoc, sub_eq_zero.mp eq.symm]

/-! ## Equality at the right endpoint -/

open Filter

local notation "J" => Set.Icc τ₀ τ₁

/-- A path equal on [−1/2, 1/2] to the integral of a continuous f from −1/2 has derivative f
at each interior point. -/
private theorem deriv_of_integral {V f : ℝ → Jet S A} (cf : Continuous f)
    (eq : IsIntegralFromLeft V f) {u : ℝ} (hu : u ∈ Set.Ioo τ₀ τ₁) :
    HasDerivAt V (f u) u :=
  (cf.integral_hasStrictDerivAt τ₀ u).hasDerivAt.congr_of_eventuallyEq
    ((eventually_mem_set.mpr (Icc_mem_nhds hu.1 hu.2)).mono eq)

/-- If the relative evolution returns to the identity, the two evolutions agree at the endpoint. -/
theorem dyson_eq_of_relative_eq_zero {B C Z : ℝ → Jet S A}
    (hB : IsPositiveOrderGenerator B) (hC : IsPositiveOrderGenerator C) (cZ : Continuous Z)
    (eq : IsIntegralFromLeft Z fun s ↦ B s - C s + (B s * Z s - Z s * C s))
    (hz : Z τ₁ = 0) : dyson B τ₁ = dyson C τ₁ := by
  have cB := hB.continuous
  have cC := hC.continuous
  let V (s : ℝ) := (1 + Z s) * (1 + dyson C s) - 1
  have cW := continuous_dyson cC
  have cV : Continuous V := by unfold V; fun_prop
  have le : τ₀ ≤ τ₁ := by norm_num
  have init : V τ₀ = 0 := by
    unfold V
    rw [eq _ ⟨le_rfl, le⟩, dyson_eq hC]
    simp
  have deriv (u : ℝ) (hu : u ∈ Set.Ioo τ₀ τ₁) : HasDerivAt V (B u + B u * V u) u := by
    have dz := deriv_of_integral ((cB.sub cC).add ((cB.mul cZ).sub (cZ.mul cC))) eq hu
    have dp := ((dz.const_add 1).mul (dyson_deriv hC u)).sub_const 1
    convert dp using 1
    unfold V
    simp only [Pi.add_apply, Pi.mul_apply]
    noncomm_ring
  have sol (t : ℝ) (ht : t ∈ J) : V t = ∫ s in τ₀..t, B s + B s * V s := by
    rw [integral_eq_sub_of_hasDerivAt_of_le ht.1 cV.continuousOn
      (fun u hu ↦ deriv u ⟨hu.1, hu.2.trans_le ht.2⟩)
      ((cB.add (cB.mul cV)).intervalIntegrable ..), init, sub_zero]
  rw [← dyson_unique hB cV sol _ ⟨le, le_rfl⟩]
  unfold V
  rw [hz, add_zero, one_mul, add_sub_cancel_left]

end ContinuousEvolutions.JetSeries
end
