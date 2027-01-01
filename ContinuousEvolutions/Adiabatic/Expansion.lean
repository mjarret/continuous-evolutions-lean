/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Adiabatic.Coefficients
public import ContinuousEvolutions.Adiabatic.Endpoints
public import ContinuousEvolutions.Adiabatic.Evolution

/-!
# Expansions in powers of 1/T

A smooth family Q(1/T,s) has an expansion in powers of 1/T with smooth coefficients Pₙ(s).
With Taylor's formula for the Pₙ, the equation for one unit and Q² = Q become equations
between coefficients, which are unique.
-/

@[expose] public noncomputable section
namespace ContinuousEvolutions.Superadiabatic
open Set Filter
open scoped ContDiff Topology
local notation "I₀" => Icc (0 : ℝ) 1
variable {A : Type*} [CStarAlgebra A]

/-- The inverse run time approaches zero in the parameter interval. -/
lemma inverse_time {b : ℝ} (hb : 0 < b) :
    Tendsto (fun T : ℕ ↦ 1 / (T : ℝ)) atTop (𝓝[Icc 0 b] 0) := by
  have h := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine tendsto_nhdsWithin_iff.mpr ⟨h, ?_⟩
  filter_upwards [h.eventually_le_const hb] with T ht
  exact ⟨by positivity, ht⟩

section Coefficients
variable {G V : ℕ → A} {c d : ℕ → A} {K : ℕ}

/-- As T → ∞, G(T) is the sum of T⁻ⁿ cₙ over n < K up to O(T^(−K)). -/
def HasExpansion (G : ℕ → A) (c : ℕ → A) (K : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℕ in atTop,
    ‖G T - ∑ n ∈ Finset.range K, (1 / (T : ℝ)) ^ n • c n‖ ≤ C * (1 / (T : ℝ)) ^ K

/-- Subtract two expansions term by term. -/
lemma HasExpansion.sub (hG : HasExpansion G c K) (hV : HasExpansion V d K) :
    HasExpansion (fun T ↦ G T - V T) (fun n ↦ c n - d n) K := by
  obtain ⟨C, hC, g⟩ := hG
  obtain ⟨D, hD, v⟩ := hV
  refine ⟨C + D, add_nonneg hC hD, ?_⟩
  filter_upwards [g, v] with T hg hv
  simp only [smul_sub, Finset.sum_sub_distrib]
  rw [sub_sub_sub_comm, add_mul]
  exact norm_sub_le_of_le hg hv

/-- Multiply an expansion by a fixed operator from the left. -/
lemma HasExpansion.mul_left (hG : HasExpansion G c K) (X : A) :
    HasExpansion (fun T ↦ X * G T) (fun n ↦ X * c n) K := by
  obtain ⟨C, hC, g⟩ := hG
  refine ⟨‖X‖ * C, by positivity, g.mono fun T hg ↦ ?_⟩
  simp only [← mul_smul_comm, ← Finset.mul_sum, ← mul_sub]
  rw [mul_assoc]
  exact norm_mul_le_of_le le_rfl hg

/-- Multiply an expansion by a fixed operator from the right. -/
lemma HasExpansion.mul_right (hG : HasExpansion G c K) (X : A) :
    HasExpansion (fun T ↦ G T * X) (fun n ↦ c n * X) K := by
  obtain ⟨C, hC, g⟩ := hG
  refine ⟨C * ‖X‖, by positivity, g.mono fun T hg ↦ ?_⟩
  simp only [← smul_mul_assoc, ← Finset.sum_mul, ← sub_mul]
  rw [mul_right_comm]
  exact norm_mul_le_of_le hg le_rfl

/-- If the sum of T⁻ⁿ cₙ over n < K is O(T^(−K)), then every cₙ with n < K is zero. -/
private lemma eq_zero_of_expansion (h : HasExpansion (fun _ ↦ 0) c K) : ∀ n < K, c n = 0 := by
  induction K generalizing c with
  | zero => exact fun _ hn ↦ (Nat.not_lt_zero _ hn).elim
  | succ K ih =>
    obtain ⟨C, hC, bound⟩ := h
    have lim : Tendsto (fun T : ℕ ↦ 1 / (T : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    have first : c 0 = 0 := by
      let p (z : ℝ) := ∑ n ∈ Finset.range (K + 1), z ^ n • c n
      have cp : Continuous p := by unfold p; fun_prop
      have value : p 0 = c 0 := by simp [p, Finset.sum_range_succ']
      have small : Tendsto (fun T : ℕ ↦ C * (1 / (T : ℝ)) ^ (K + 1)) atTop (𝓝 0) := by
        simpa using (lim.pow (K + 1)).const_mul C
      have zero : Tendsto (fun T : ℕ ↦ p (1 / (T : ℝ))) atTop (𝓝 0) :=
        squeeze_zero_norm' (bound.mono fun T hT ↦ by simpa only [zero_sub, norm_neg] using hT) small
      rw [← value]
      exact tendsto_nhds_unique ((cp.tendsto 0).comp lim) zero
    have next : HasExpansion (fun _ ↦ 0) (fun n ↦ c (n + 1)) K := by
      refine ⟨C, hC, ?_⟩
      filter_upwards [bound, eventually_ge_atTop 1] with T hT one
      have pos : 0 < 1 / (T : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr one)
      have eq : ∑ n ∈ Finset.range (K + 1), (1 / (T : ℝ)) ^ n • c n =
          (1 / (T : ℝ)) • ∑ n ∈ Finset.range K, (1 / (T : ℝ)) ^ n • c (n + 1) := by
        rw [Finset.sum_range_succ', first, smul_zero, add_zero, Finset.smul_sum]
        exact Finset.sum_congr rfl fun n _ ↦ by rw [smul_smul, pow_succ']
      rw [eq, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg pos.le, pow_succ',
        mul_left_comm] at hT
      rw [zero_sub, norm_neg]
      exact le_of_mul_le_mul_left hT pos
    rintro (_ | n) hn
    · exact first
    exact ih next n (Nat.lt_of_succ_lt_succ hn)

/-- The coefficients of an expansion are unique. -/
lemma HasExpansion.unique (hG : HasExpansion G c K) (hV : HasExpansion G d K) {n : ℕ}
    (hn : n < K) : c n = d n :=
  sub_eq_zero.mp (eq_zero_of_expansion (by simpa only [sub_self] using hG.sub hV) n hn)

/-- Insert expansions of the coefficients: if G(T) is the sum of T⁻ⁿ gₙ(T) up to O(T^(−K)) and
gₙ(T) is the sum of T⁻ʲ f(n,j) up to O(T^(n−K)), then the coefficient of T⁻ᵐ in G(T) is the
sum of f(m−j,j) over j ≤ m. -/
lemma HasExpansion.nested {g : ℕ → ℕ → A} {f : ℕ → ℕ → A}
    (outer : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℕ in atTop,
      ‖G T - ∑ n ∈ Finset.range K, (1 / (T : ℝ)) ^ n • g n T‖ ≤ C * (1 / (T : ℝ)) ^ K)
    (inner : ∀ n < K, HasExpansion (g n) (f n) (K - n)) :
    HasExpansion G (fun m ↦ ∑ j ∈ Finset.range (m + 1), f (m - j) j) K := by
  obtain ⟨C, hC, out⟩ := outer
  choose! D hD inn using inner
  refine ⟨C + ∑ n ∈ Finset.range K, D n, add_nonneg hC
    (Finset.sum_nonneg fun n hn ↦ hD n (Finset.mem_range.mp hn)), ?_⟩
  have all : ∀ᶠ T : ℕ in atTop, ∀ n ∈ Finset.range K,
      ‖g n T - ∑ j ∈ Finset.range (K - n), (1 / (T : ℝ)) ^ j • f n j‖ ≤
        D n * (1 / (T : ℝ)) ^ (K - n) :=
    (Filter.eventually_all_finset _).mpr fun n hn ↦ inn n (Finset.mem_range.mp hn)
  filter_upwards [out, all] with T hT each
  let z := 1 / (T : ℝ)
  have hz : 0 ≤ z := by unfold z; positivity
  have reorder : ∑ m ∈ Finset.range K, z ^ m • ∑ j ∈ Finset.range (m + 1), f (m - j) j =
      ∑ n ∈ Finset.range K, z ^ n • ∑ j ∈ Finset.range (K - n), z ^ j • f n j := by
    simp only [Finset.smul_sum]
    rw [← Finset.sum_range_diag_flip K fun n j ↦ z ^ n • z ^ j • f n j]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_flip]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have le := Finset.mem_range_succ_iff.mp hj
    rw [Nat.sub_sub_self le, smul_smul, ← pow_add, Nat.add_sub_cancel' le]
  change ‖G T - ∑ m ∈ Finset.range K, z ^ m • ∑ j ∈ Finset.range (m + 1), f (m - j) j‖ ≤ _
  rw [reorder, ← sub_add_sub_cancel _ (∑ n ∈ Finset.range K, z ^ n • g n T), add_mul,
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine norm_add_le_of_le hT (norm_sum_le_of_le _ fun n hn ↦ ?_)
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (pow_nonneg hz n)]
  refine (mul_le_mul_of_nonneg_left (each n hn) (pow_nonneg hz n)).trans_eq ?_
  rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' (Finset.mem_range.mp hn).le]

end Coefficients

section Taylor
variable {F : ℝ × ℝ → A} {f : ℝ → A} {b s : ℝ}

/-- Differentiate in the parameter z = 1/T at fixed s. -/
def parameterDeriv (b : ℝ) (F : ℝ × ℝ → A) (x : ℝ × ℝ) :=
  derivWithin (fun z ↦ F (z, x.2)) (Icc 0 b) x.1

/-- A derivative in the parameter preserves joint smoothness. -/
private lemma smooth_parameterDeriv (hb : 0 < b) (sm : ContDiffOn ℝ ∞ F (rectangle b)) :
    ContDiffOn ℝ ∞ (parameterDeriv b F) (rectangle b) := by
  have ud := (uniqueDiffOn_Icc hb).prod (uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1))
  apply ((sm.fderivWithin ud (by simp : ∞ + 1 ≤ ∞)).clm_apply
    (contDiffOn_const (c := ((1, 0) : ℝ × ℝ)))).congr
  intro x hx
  have d : HasDerivWithinAt (fun z ↦ (z, x.2)) (1, 0) (Icc 0 b) x.1 :=
    (hasDerivWithinAt_id _ _).prodMk (hasDerivWithinAt_const _ _ _)
  have maps : MapsTo (fun z ↦ (z, x.2)) (Icc 0 b) (rectangle b) := fun _ hz ↦ ⟨hz, hx.2⟩
  have df := (sm.differentiableOn (by simp) x hx).hasFDerivWithinAt
  exact (df.comp_hasDerivWithinAt _ d maps).derivWithin (uniqueDiffOn_Icc hb _ hx.1)

/-- The derivative of order n in the parameter. -/
private lemma parameterDeriv_iterate (b : ℝ) (F : ℝ × ℝ → A) (n : ℕ) (z s : ℝ) :
    (parameterDeriv b)^[n] F (z, s) =
      iteratedDerivWithin n (fun z ↦ F (z, s)) (Icc 0 b) z := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', iteratedDerivWithin_succ]
    exact congrArg (fun g ↦ derivWithin g (Icc 0 b) z) (funext ih)

/-- The coefficient of zⁿ in Taylor's formula for F(z,s) at z = 0. -/
def parameterCoeff (b : ℝ) (F : ℝ × ℝ → A) (n : ℕ) (s : ℝ) : A :=
  (n.factorial : ℝ)⁻¹ • (parameterDeriv b)^[n] F (0, s)

/-- The coefficient of order zero is the value at z = 0. -/
lemma parameterCoeff_zero (b : ℝ) (F : ℝ × ℝ → A) : parameterCoeff b F 0 = fun s ↦ F (0, s) := by
  funext s
  simp [parameterCoeff]

/-- Every iterated parameter derivative of a smooth family is smooth. -/
private lemma smooth_iterate (hb : 0 < b) (sm : ContDiffOn ℝ ∞ F (rectangle b)) (n : ℕ) :
    ContDiffOn ℝ ∞ ((parameterDeriv b)^[n] F) (rectangle b) := by
  induction n with
  | zero => exact sm
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact smooth_parameterDeriv hb ih

/-- The coefficients are smooth in s. -/
lemma smooth_parameterCoeff (hb : 0 < b) (sm : ContDiffOn ℝ ∞ F (rectangle b)) (n : ℕ) :
    ContDiffOn ℝ ∞ (parameterCoeff b F n) I₀ :=
  (smooth_slice (smooth_iterate hb sm n) ⟨le_rfl, hb.le⟩).const_smul _

/-- **Equation (6.2)**. Taylor's formula in the parameter, uniformly in s. -/
theorem parameter_expansion (hb : 0 < b) (sm : ContDiffOn ℝ ∞ F (rectangle b)) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ rectangle b,
      ‖F x - ∑ n ∈ Finset.range K, x.1 ^ n • parameterCoeff b F n x.2‖ ≤ C * x.1 ^ K := by
  obtain ⟨C, bound⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (smooth_iterate hb sm K).continuousOn
  have hC := (norm_nonneg _).trans (bound (0, 0) ⟨⟨le_rfl, hb.le⟩, by simp⟩)
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  cases K with
  | zero => simpa using bound x hx
  | succ K =>
    have slice : ContDiffOn ℝ ∞ (fun z ↦ F (z, x.2)) (Icc 0 b) :=
      sm.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hz ↦ ⟨hz, hx.2⟩
    have rem := taylor_mean_remainder_bound (n := K) hb.le (contDiffOn_infty.mp slice (K + 1)) hx.1
      (fun z hz ↦ (congrArg norm (parameterDeriv_iterate b F (K + 1) z x.2)).symm.le.trans
        (bound (z, x.2) ⟨hz, hx.2⟩))
    rw [taylor_within_apply, sub_zero] at rem
    refine (le_of_eq ?_).trans (rem.trans (div_le_self (mul_nonneg hC (pow_nonneg hx.1.1 _))
      (by exact_mod_cast Nat.factorial_pos K)))
    refine congrArg (fun S ↦ ‖F x - S‖) (Finset.sum_congr rfl fun n _ ↦ ?_)
    rw [parameterCoeff, parameterDeriv_iterate, smul_smul, mul_comm]

/-- Taylor's formula at s for f(s + c/T). -/
private lemma shifted_expansion (sm : ContDiffOn ℝ ∞ f I₀) (hs : s ∈ Ioo (0 : ℝ) 1) (c : ℝ)
    (K : ℕ) : HasExpansion (fun T ↦ f (s + c * (1 / (T : ℝ))))
      (fun j ↦ (c ^ j / j.factorial : ℝ) • derivOrder j f s) K := by
  obtain ⟨C, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (smooth_derivOrder sm K).continuousOn
  have mem := Ioo_subset_Icc_self hs
  have hC := (norm_nonneg _).trans (bound s mem)
  have lim : Tendsto (fun T : ℕ ↦ s + c * (1 / (T : ℝ))) atTop (𝓝 s) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat.const_mul c).const_add s
  refine ⟨C * |c| ^ K, by positivity, ?_⟩
  filter_upwards [lim.eventually (Icc_mem_nhds hs.1 hs.2)] with T hT
  have hz : 0 ≤ 1 / (T : ℝ) := by positivity
  cases K with
  | zero => simpa using bound _ hT
  | succ K =>
    have rem := norm_sub_taylorWithinEval_le (contDiffOn_infty.mp sm (K + 1)) mem hT
      (fun t ht ↦ bound t (uIcc_subset_Icc hT mem ht))
    rw [taylor_within_apply, add_sub_cancel_left, abs_mul, abs_of_nonneg hz, mul_pow] at rem
    refine (le_of_eq ?_).trans (rem.trans ?_)
    · refine congrArg (fun S ↦ ‖_ - S‖) (Finset.sum_congr rfl fun n _ ↦ ?_)
      rw [smul_smul, mul_pow]
      congr 1
      ring
    rw [mul_comm _ C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_self (by positivity)
      (by exact_mod_cast Nat.factorial_pos (K + 1))) hC

/-- Insert Taylor's formula for the coefficients in the expansion of F(1/T, s + c/T). -/
private lemma joint_expansion (hb : 0 < b) (sm : ContDiffOn ℝ ∞ F (rectangle b))
    (hs : s ∈ Ioo (0 : ℝ) 1) (c : ℝ) (K : ℕ) :
    HasExpansion (fun T ↦ F (1 / (T : ℝ), s + c * (1 / (T : ℝ))))
      (fun n ↦ ∑ j ∈ Finset.range (n + 1),
        (c ^ j / j.factorial : ℝ) • derivOrder j (parameterCoeff b F (n - j)) s) K := by
  obtain ⟨C, hC, bound⟩ := parameter_expansion hb sm K
  have zero := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have lim : Tendsto (fun T : ℕ ↦ s + c * (1 / (T : ℝ))) atTop (𝓝 s) := by
    simpa using (zero.const_mul c).const_add s
  refine HasExpansion.nested (g := fun n T ↦ parameterCoeff b F n (s + c * (1 / (T : ℝ))))
    (f := fun n j ↦ (c ^ j / j.factorial : ℝ) • derivOrder j (parameterCoeff b F n) s)
    ⟨C, hC, ?_⟩ fun n _ ↦ shifted_expansion (smooth_parameterCoeff hb sm n) hs c _
  filter_upwards [lim.eventually (Icc_mem_nhds hs.1 hs.2), zero.eventually (gt_mem_nhds hb)]
    with T hT hz
  exact bound (1 / (T : ℝ), s + c * (1 / (T : ℝ))) ⟨⟨by positivity, hz.le⟩, hT⟩

end Taylor

section Equations
variable {W : ℝ → A} {Q : ℝ × ℝ → A} {b : ℝ} {K n : ℕ}

/-- The product W(s) carries Q from s − 1/(2T) to s + 1/(2T) up to O(T^(−K)). -/
def CarriesUnit (W : ℝ → A) (Q : ℝ × ℝ → A) (K : ℕ) (s : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℕ in atTop,
    transportError (W s) (Q (1 / (T : ℝ), s + -1 / 2 * (1 / (T : ℝ))))
      (Q (1 / (T : ℝ), s + 1 / 2 * (1 / (T : ℝ)))) ≤ C * (1 / (T : ℝ)) ^ K

/-- The first line of (6.4) at an interior point: compare the coefficients of T⁻ⁿ in (6.5). -/
private lemma carry_interior (hb : 0 < b) (sq : ContDiffOn ℝ ∞ Q (rectangle b)) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (carry : CarriesUnit W Q K s) (hn : n < K) :
    W s * parameterCoeff b Q n s - parameterCoeff b Q n s * W s =
      ∑ j ∈ Finset.Icc 1 n, (1 / (2 ^ j * j.factorial) : ℝ) •
        (derivOrder j (parameterCoeff b Q (n - j)) s * W s -
          (-1 : ℝ) ^ j • (W s * derivOrder j (parameterCoeff b Q (n - j)) s)) := by
  have left := (joint_expansion hb sq hs (-1 / 2) K).mul_left (W s)
  have right := (joint_expansion hb sq hs (1 / 2) K).mul_right (W s)
  have zero : HasExpansion (fun T : ℕ ↦
      W s * Q (1 / (T : ℝ), s + -1 / 2 * (1 / (T : ℝ))) -
        Q (1 / (T : ℝ), s + 1 / 2 * (1 / (T : ℝ))) * W s) (fun _ ↦ 0) K := by
    obtain ⟨C, hC, bound⟩ := carry
    exact ⟨C, hC, bound.mono fun T hT ↦ by simpa [transportError] using hT⟩
  have eq := (left.sub right).unique zero hn
  have split : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [split, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at eq
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, derivOrder,
    iteratedDerivWithin_zero, Nat.sub_zero, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul] at eq
  rw [← sub_eq_zero, ← eq, add_sub_add_comm, sub_eq_add_neg _ (Finset.sum _ _), add_right_inj,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_sub, neg_sub, smul_smul, mul_smul_comm, smul_mul_assoc]
  congr 2
  · rw [div_pow, div_div, one_div_mul_eq_div]
  rw [one_div_pow, div_div]

/-- The second line of (6.4): compare the coefficients of T⁻ⁿ in Q² = Q. -/
private lemma projection_interior (hb : 0 < b) (sq : ContDiffOn ℝ ∞ Q (rectangle b))
    (idem : ∀ x ∈ rectangle b, Q x * Q x = Q x) {s : ℝ} (hs : s ∈ I₀) (hn : 1 ≤ n) :
    parameterCoeff b Q n s - parameterCoeff b Q 0 s * parameterCoeff b Q n s -
      parameterCoeff b Q n s * parameterCoeff b Q 0 s =
      ∑ m ∈ Finset.Icc 1 (n - 1), parameterCoeff b Q m s * parameterCoeff b Q (n - m) s := by
  let K := n + 1
  let P (m : ℕ) := parameterCoeff b Q m s
  have near : ∀ᶠ T : ℕ in atTop, (1 / (T : ℝ), s) ∈ rectangle b :=
    ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hb)).mono
      fun T hT ↦ ⟨⟨by positivity, hT.le⟩, hs⟩
  have single (k : ℕ) : HasExpansion (fun T : ℕ ↦ Q (1 / (T : ℝ), s)) P k := by
    obtain ⟨C, hC, bound⟩ := parameter_expansion hb sq k
    exact ⟨C, hC, near.mono fun T hT ↦ bound _ hT⟩
  obtain ⟨M, size⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    sq.continuousOn
  have hM := (norm_nonneg _).trans (size (0, s) ⟨⟨le_rfl, hb.le⟩, hs⟩)
  have square : HasExpansion (fun T : ℕ ↦ Q (1 / (T : ℝ), s))
      (fun m ↦ ∑ j ∈ Finset.range (m + 1), P (m - j) * P j) K := by
    refine HasExpansion.nested (g := fun m T ↦ P m * Q (1 / (T : ℝ), s))
      (f := fun m j ↦ P m * P j) ?_ fun m _ ↦ (single _).mul_left (P m)
    obtain ⟨C, hC, bound⟩ := single K
    refine ⟨C * M, mul_nonneg hC hM, ?_⟩
    filter_upwards [bound, near] with T hT mem
    have eq := idem _ mem
    simp only [← smul_mul_assoc, ← Finset.sum_mul]
    conv_lhs => enter [1, 1]; rw [← eq]
    rw [← sub_mul, mul_right_comm]
    exact norm_mul_le_of_le hT (size _ mem)
  have eq := (single K).unique square (Nat.lt_succ_self n)
  have split : Finset.range (n + 1) = insert 0 (insert n (Finset.Icc 1 (n - 1))) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [split, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega), Nat.sub_zero,
    Nat.sub_self] at eq
  have flip : ∑ j ∈ Finset.Icc 1 (n - 1), P (n - j) * P j =
      ∑ m ∈ Finset.Icc 1 (n - 1), P m * P (n - m) := by
    refine Finset.sum_nbij' (fun j ↦ n - j) (fun m ↦ n - m) ?_ ?_ ?_ ?_ ?_ <;>
      intro j hj <;> have h := Finset.mem_Icc.mp hj <;> beta_reduce
    · exact Finset.mem_Icc.mpr (by omega)
    · exact Finset.mem_Icc.mpr (by omega)
    · omega
    · omega
    rw [Nat.sub_sub_self (by omega : j ≤ n)]
  change P n - P 0 * P n - P n * P 0 = _
  rw [← flip]
  nth_rewrite 1 [eq]
  abel

/-- **Equation (6.4)**. The coefficients of the expansion of Q satisfy both equations at every s.
At the two ends they hold by continuity. -/
theorem coefficient_equations (hb : 0 < b) (sW : ContDiffOn ℝ ∞ W I₀)
    (sq : ContDiffOn ℝ ∞ Q (rectangle b)) (idem : ∀ x ∈ rectangle b, Q x * Q x = Q x)
    (carry : ∀ s ∈ Ioo (0 : ℝ) 1, CarriesUnit W Q K s) (hn : 1 ≤ n) (hK : n < K) :
    ∀ s ∈ I₀,
      (W s * parameterCoeff b Q n s - parameterCoeff b Q n s * W s =
        ∑ j ∈ Finset.Icc 1 n, (1 / (2 ^ j * j.factorial) : ℝ) •
          (derivOrder j (parameterCoeff b Q (n - j)) s * W s -
            (-1 : ℝ) ^ j • (W s * derivOrder j (parameterCoeff b Q (n - j)) s))) ∧
      parameterCoeff b Q n s - parameterCoeff b Q 0 s * parameterCoeff b Q n s -
        parameterCoeff b Q n s * parameterCoeff b Q 0 s =
        ∑ m ∈ Finset.Icc 1 (n - 1), parameterCoeff b Q m s * parameterCoeff b Q (n - m) s := by
  have cP (m : ℕ) := (smooth_parameterCoeff hb sq m).continuousOn
  have cD (m j : ℕ) := (smooth_derivOrder (smooth_parameterCoeff hb sq m) j).continuousOn
  have cW := sW.continuousOn
  refine fun s hs ↦ ⟨?_, projection_interior hb sq idem hs hn⟩
  refine EqOn.of_subset_closure (fun t ht ↦ carry_interior hb sq ht (carry t ht) hK)
    ((cW.mul (cP n)).sub ((cP n).mul cW)) ?_ Ioo_subset_Icc_self
    (closure_Ioo zero_ne_one).symm.subset hs
  exact continuousOn_finset_sum _ fun j _ ↦
    (((cD (n - j) j).mul cW).sub ((cW.mul (cD (n - j) j)).const_smul _)).const_smul _

/-- Part (ii). Bounds for the coefficients Pₙ by derivatives of P bound the distance from
Q(1/T,s) to P(s). The coefficient of order k + 1 = K − 1 contributes only to the remainder. -/
theorem distance_of_coefficients {P : ℝ → A} {k : ℕ} (hb : 0 < b)
    (sq : ContDiffOn ℝ ∞ Q (rectangle b)) (start : ∀ s ∈ I₀, Q (0, s) = P s) {B : ℝ} (hB : 0 < B)
    (size : ∀ n, 1 ≤ n → n < k + 2 → ∀ s ∈ I₀, ‖parameterCoeff b Q n s‖ ≤
      B * ∑ i ∈ Finset.Icc 1 n, ‖derivOrder i P s‖) :
    ∃ D : ℝ, 0 < D ∧ ∀ T : ℕ, 1 ≤ T → 1 / (T : ℝ) ∈ Icc 0 b → ∀ s ∈ I₀,
      ‖Q (1 / (T : ℝ), s) - P s‖ ≤ D * errorBound P k T s := by
  obtain ⟨C, hC, rem⟩ := parameter_expansion hb sq (k + 2)
  obtain ⟨M, top⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (smooth_parameterCoeff hb sq (k + 1)).continuousOn
  have hM := (norm_nonneg _).trans (top 0 (by simp))
  refine ⟨C + (k * B + M) + 1, by positivity, fun T ht hz s hs ↦ ?_⟩
  let z := 1 / (T : ℝ)
  let X := errorBound P k T s
  have hX : z ^ (k + 1) ≤ X := by
    unfold z X
    rw [one_div_pow]
    exact remainder_le P k T s
  have hz₀ : 0 ≤ z := hz.1
  have le : z ≤ 1 := (div_le_one (Nat.cast_pos.mpr ht)).mpr (Nat.one_le_cast.mpr ht)
  have pos : 0 ≤ X := (pow_nonneg hz₀ _).trans hX
  have near : ‖Q (z, s) - ∑ n ∈ Finset.range (k + 2), z ^ n • parameterCoeff b Q n s‖ ≤ C * X :=
    (rem (z, s) ⟨hz, hs⟩).trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_of_le_one hz₀ le (Nat.le_succ _)).trans hX) hC)
  have low (n : ℕ) (hn : n ∈ Finset.range k) :
      ‖z ^ (n + 1) • parameterCoeff b Q (n + 1) s‖ ≤ B * X := by
    have lt := Finset.mem_range.mp hn
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hz₀ _)]
    refine (mul_le_mul_of_nonneg_left (size (n + 1) (by omega) (by omega) s hs)
      (pow_nonneg hz₀ _)).trans ?_
    rw [mul_left_comm, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hB.le
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity : 0 ≤ 1 / (T : ℝ) ^ (k + 1)))
    refine (Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hz₀ le (Finset.mem_Icc.mp hi).2) (norm_nonneg _)).trans ?_
    unfold z
    simp only [one_div_pow]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (Nat.succ_le_of_lt lt)) fun _ _ _ ↦ by positivity
  have last : ‖z ^ (k + 1) • parameterCoeff b Q (k + 1) s‖ ≤ M * X := by
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hz₀ _), mul_comm]
    exact mul_le_mul (top s hs) hX (pow_nonneg hz₀ _) hM
  have sum : ‖∑ n ∈ Finset.range (k + 2), z ^ n • parameterCoeff b Q n s - P s‖ ≤
      (k * B + M) * X := by
    rw [Finset.sum_range_succ', congrFun (parameterCoeff_zero b Q) s, pow_zero, one_smul,
      start s hs, add_sub_cancel_right, Finset.sum_range_succ, add_mul]
    refine norm_add_le_of_le ((norm_sum_le_of_le _ low).trans_eq ?_) last
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add near sum).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) pos

end Equations
end ContinuousEvolutions.Superadiabatic
