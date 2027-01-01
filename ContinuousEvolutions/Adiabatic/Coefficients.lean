/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Adiabatic.Preparation

/-!
# Operators determined by their commutator with a split unitary

An operator X is determined by [W,X] and X − PX − XP when P is the spectral projection
of a split unitary W. The bound is uniform in s. Derivatives of such an equation give
bounds for the derivatives of X.
-/

@[expose] public noncomputable section
namespace ContinuousEvolutions.Superadiabatic
open Set Filter Complex
open scoped ContDiff Topology
local notation "I₀" => Icc (0 : ℝ) 1

section Bounds
variable {A : Type*} [CStarAlgebra A] {p f g W F G : ℝ → A} {q r : ℕ}

/-- The sum of the norms of the derivatives of p of orders 1, …, m at s. -/
def derivativeSum (p : ℝ → A) (m : ℕ) (s : ℝ) : ℝ := ∑ i ∈ Finset.Icc 1 m, ‖derivOrder i p s‖

/-- The sum of norms is nonnegative. -/
lemma derivativeSum_nonneg (p : ℝ → A) (m : ℕ) (s : ℝ) : 0 ≤ derivativeSum p m s :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- The sum grows with the number of derivatives. -/
lemma derivativeSum_mono (p : ℝ → A) {m n : ℕ} (h : m ≤ n) (s : ℝ) :
    derivativeSum p m s ≤ derivativeSum p n s :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right h)
    fun _ _ _ ↦ norm_nonneg _

/-- The family f is smooth, and a constant times the sum of the derivatives of p of orders
1, …, q + j bounds its derivative of order j, uniformly on [0,1]. -/
structure IsControlled (p f : ℝ → A) (q : ℕ) : Prop where
  /-- The family is smooth. -/
  smooth : ContDiffOn ℝ ∞ f I₀
  /-- Each derivative satisfies the bound. -/
  bound : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ I₀, ‖derivOrder j f s‖ ≤ C * derivativeSum p (q + j) s

/-- The derivative of order i of f⁽ʲ⁾ is f⁽ʲ⁺ⁱ⁾. -/
private lemma derivOrder_derivOrder (f : ℝ → A) (j i : ℕ) (s : ℝ) :
    derivOrder i (derivOrder j f) s = derivOrder (j + i) f s := by
  simp only [derivOrder, iteratedDerivWithin_eq_iterate, Nat.add_comm j i,
    Function.iterate_add_apply]
  exact congrArg (fun f ↦ (fun g ↦ derivWithin g I₀)^[i] f s)
    (funext fun _ ↦ iteratedDerivWithin_eq_iterate)

/-- Every derivative of a smooth family is smooth. -/
lemma smooth_derivOrder (sm : ContDiffOn ℝ ∞ f I₀) (j : ℕ) :
    ContDiffOn ℝ ∞ (derivOrder j f) I₀ :=
  contDiffOn_infty.mpr fun n ↦ smooth_jet (contDiffOn_infty.mp sm (j + n)) le_rfl

/-- Derivatives of a controlled family are controlled. -/
lemma IsControlled.derivative (h : IsControlled p f q) (j : ℕ) :
    IsControlled p (derivOrder j f) (q + j) := by
  refine ⟨smooth_derivOrder h.smooth j, fun i ↦ ?_⟩
  obtain ⟨C, hc, bound⟩ := h.bound (j + i)
  refine ⟨C, hc, fun s hs ↦ ?_⟩
  rw [derivOrder_derivOrder, add_assoc]
  exact bound s hs

/-- A derivative of p of positive order is controlled. -/
lemma isControlled_derivOrder (sm : ContDiffOn ℝ ∞ p I₀) {j : ℕ} (hj : 1 ≤ j) :
    IsControlled p (derivOrder j p) j := by
  refine ⟨smooth_derivOrder sm j, fun i ↦ ⟨1, zero_le_one, fun s _ ↦ ?_⟩⟩
  rw [derivOrder_derivOrder, one_mul]
  exact Finset.single_le_sum (f := fun i ↦ ‖derivOrder i p s‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_Icc.mpr ⟨hj.trans (Nat.le_add_right ..), le_rfl⟩)

/-- A sum of two controlled families is controlled. -/
lemma IsControlled.add (hf : IsControlled p f q) (hg : IsControlled p g q) :
    IsControlled p (fun s ↦ f s + g s) q := by
  refine ⟨hf.smooth.add hg.smooth, fun j ↦ ?_⟩
  obtain ⟨C, hc, cf⟩ := hf.bound j
  obtain ⟨D, hd, cg⟩ := hg.bound j
  refine ⟨C + D, add_nonneg hc hd, fun s hs ↦ ?_⟩
  have eq := iteratedDerivWithin_fun_add hs (uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1))
    (contDiffOn_infty.mp hf.smooth j s hs) (contDiffOn_infty.mp hg.smooth j s hs)
  rw [derivOrder, eq, add_mul]
  exact norm_add_le_of_le (cf s hs) (cg s hs)

/-- A real multiple of a controlled family is controlled. -/
lemma IsControlled.smul (hf : IsControlled p f q) (c : ℝ) :
    IsControlled p (fun s ↦ c • f s) q := by
  refine ⟨hf.smooth.const_smul c, fun j ↦ ?_⟩
  obtain ⟨C, hc, cf⟩ := hf.bound j
  refine ⟨|c| * C, by positivity, fun s hs ↦ ?_⟩
  have eq := iteratedDerivWithin_fun_const_smul hs
    (uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)) c (contDiffOn_infty.mp hf.smooth j s hs)
  rw [derivOrder, eq, norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (cf s hs) (abs_nonneg _)

/-- A finite sum of controlled families is controlled. -/
lemma IsControlled.sum {ι : Type*} (S : Finset ι) {f : ι → ℝ → A}
    (h : ∀ i ∈ S, IsControlled p (f i) q) : IsControlled p (fun s ↦ ∑ i ∈ S, f i s) q := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using contDiffOn_const, fun j ↦ ⟨0, le_rfl, fun s _ ↦ ?_⟩⟩
    simp [derivOrder]
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk))

/-- The Leibniz rule on [0,1]. -/
private lemma derivOrder_mul (hf : ContDiffOn ℝ ∞ f I₀) (hg : ContDiffOn ℝ ∞ g I₀) (j : ℕ)
    {s : ℝ} (hs : s ∈ I₀) :
    derivOrder j (fun s ↦ f s * g s) s =
      ∑ i ∈ Finset.range (j + 1), j.choose i •
        (derivOrder i f s * derivOrder (j - i) g s) := by
  have h := iteratedDerivWithin_mul hs (uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1))
    (contDiffOn_infty.mp hf j s hs) (contDiffOn_infty.mp hg j s hs)
  refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [mul_assoc, nsmul_eq_mul]

/-- The derivative of a difference is the difference of the derivatives. -/
private lemma derivOrder_sub (hf : ContDiffOn ℝ ∞ f I₀) (hg : ContDiffOn ℝ ∞ g I₀) (j : ℕ)
    {s : ℝ} (hs : s ∈ I₀) :
    derivOrder j (fun s ↦ f s - g s) s =
      derivOrder j f s - derivOrder j g s :=
  iteratedDerivWithin_sub hs (uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1))
    (contDiffOn_infty.mp hf j s hs) (contDiffOn_infty.mp hg j s hs)

/-- A controlled family times a smooth family is controlled. -/
lemma IsControlled.mul_right (hf : IsControlled p f q) (hg : ContDiffOn ℝ ∞ g I₀) :
    IsControlled p (fun s ↦ f s * g s) q := by
  refine ⟨hf.smooth.mul hg, fun j ↦ ?_⟩
  choose C hc cf using hf.bound
  have hn (i : ℕ) : 0 ≤ derivativeNorm g i :=
    (norm_nonneg _).trans (le_derivativeNorm (contDiffOn_infty.mp hg i) (by simp : (0:ℝ) ∈ I₀))
  refine ⟨∑ i ∈ Finset.range (j + 1), j.choose i * (C i * derivativeNorm g (j - i)),
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (mul_nonneg (hc i) (hn _)),
    fun s hs ↦ ?_⟩
  rw [derivOrder_mul hf.smooth hg j hs, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i hi ↦ ?_
  refine norm_nsmul_le.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have le := derivativeSum_mono p (Nat.add_le_add_left (Finset.mem_range_succ_iff.mp hi) q) s
  refine (norm_mul_le_of_le ((cf i s hs).trans (mul_le_mul_of_nonneg_left le (hc i)))
    (le_derivativeNorm (contDiffOn_infty.mp hg (j - i)) hs)).trans_eq ?_
  ring

/-- A smooth family times a controlled family is controlled. -/
lemma IsControlled.mul_left (hf : IsControlled p f q) (hg : ContDiffOn ℝ ∞ g I₀) :
    IsControlled p (fun s ↦ g s * f s) q := by
  refine ⟨hg.mul hf.smooth, fun j ↦ ?_⟩
  choose C hc cf using hf.bound
  have hn (i : ℕ) : 0 ≤ derivativeNorm g i :=
    (norm_nonneg _).trans (le_derivativeNorm (contDiffOn_infty.mp hg i) (by simp : (0:ℝ) ∈ I₀))
  refine ⟨∑ i ∈ Finset.range (j + 1), j.choose i * (derivativeNorm g i * C (j - i)),
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (mul_nonneg (hn _) (hc _)),
    fun s hs ↦ ?_⟩
  rw [derivOrder_mul hg hf.smooth j hs, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i hi ↦ ?_
  refine norm_nsmul_le.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have le := derivativeSum_mono p (Nat.add_le_add_left (Nat.sub_le j i) q) s
  refine (norm_mul_le_of_le (le_derivativeNorm (contDiffOn_infty.mp hg i) hs)
    ((cf (j - i) s hs).trans (mul_le_mul_of_nonneg_left le (hc _)))).trans_eq ?_
  ring

/-- A difference of two controlled families is controlled. -/
lemma IsControlled.sub (hf : IsControlled p f q) (hg : IsControlled p g q) :
    IsControlled p (fun s ↦ f s - g s) q := by
  simpa [sub_eq_add_neg] using hf.add (hg.smul (-1))

/-- The bound may use more derivatives of p. -/
lemma IsControlled.mono (hf : IsControlled p f q) (le : q ≤ r) : IsControlled p f r := by
  refine ⟨hf.smooth, fun j ↦ ?_⟩
  obtain ⟨C, hc, bound⟩ := hf.bound j
  exact ⟨C, hc, fun s hs ↦ (bound s hs).trans
    (mul_le_mul_of_nonneg_left (derivativeSum_mono p (Nat.add_le_add_right le j) s) hc)⟩

/-- One constant bounds every operator X by [W,X] and X − PX − XP, uniformly on [0,1]. -/
def HasCommutatorBound (W p : ℝ → A) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ s ∈ I₀, ∀ X : A,
    ‖X‖ ≤ C * (‖adjointMap (W s) X‖ + ‖X - p s * X - X * p s‖)

/-- The derivatives of f of order below j are controlled with base order q. -/
private def IsLow (p f : ℝ → A) (q j : ℕ) : Prop :=
  ∀ i < j, ∃ C : ℝ, 0 ≤ C ∧
    ∀ s ∈ I₀, ‖derivOrder i f s‖ ≤ C * derivativeSum p (q + i) s

/-- A constant times the sum of the derivatives of p of orders 1, …, m bounds the norm of X,
uniformly on [0,1]. -/
private def IsSmall (p X : ℝ → A) (m : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ I₀, ‖X s‖ ≤ C * derivativeSum p m s

/-- A finite sum of small terms is small. -/
private lemma IsSmall.sum {ι : Type*} {S : Finset ι} {X : ι → ℝ → A} {m : ℕ}
    (h : ∀ i ∈ S, IsSmall p (X i) m) : IsSmall p (fun s ↦ ∑ i ∈ S, X i s) m := by
  choose! C hc bound using h
  refine ⟨∑ i ∈ S, C i, Finset.sum_nonneg hc, fun s hs ↦ ?_⟩
  rw [Finset.sum_mul]
  exact norm_sum_le_of_le _ fun i hi ↦ bound i hi s hs

/-- In the jth derivative of g f the terms other than g f⁽ʲ⁾ contain lower derivatives of f. -/
private lemma leibniz_left (hg : ContDiffOn ℝ ∞ g I₀) (hf : ContDiffOn ℝ ∞ f I₀) {j : ℕ}
    (low : IsLow p f q j) :
    IsSmall p (fun s ↦ derivOrder j (fun s ↦ g s * f s) s -
      g s * derivOrder j f s) (q + j) := by
  have small : IsSmall p (fun s ↦ ∑ i ∈ Finset.range j, j.choose (i + 1) •
      (derivOrder (i + 1) g s *
        derivOrder (j - (i + 1)) f s)) (q + j) := by
    refine IsSmall.sum fun i hi ↦ ?_
    have lt := Finset.mem_range.mp hi
    obtain ⟨C, hc, bound⟩ := low (j - (i + 1)) (by omega)
    have hn : 0 ≤ derivativeNorm g (i + 1) := (norm_nonneg _).trans
      (le_derivativeNorm (contDiffOn_infty.mp hg (i + 1)) (by simp : (0 : ℝ) ∈ I₀))
    refine ⟨j.choose (i + 1) * (derivativeNorm g (i + 1) * C), by positivity, fun s hs ↦ ?_⟩
    refine norm_nsmul_le.trans ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact norm_mul_le_of_le (le_derivativeNorm (contDiffOn_infty.mp hg (i + 1)) hs)
      ((bound s hs).trans (mul_le_mul_of_nonneg_left (derivativeSum_mono p (by omega) s) hc))
  obtain ⟨C, hc, bound⟩ := small
  refine ⟨C, hc, fun s hs ↦ ?_⟩
  dsimp only
  rw [derivOrder_mul hg hf j hs, Finset.sum_range_succ']
  simpa [derivOrder] using bound s hs

/-- In the jth derivative of f g the terms other than f⁽ʲ⁾ g contain lower derivatives of f. -/
private lemma leibniz_right (hg : ContDiffOn ℝ ∞ g I₀) (hf : ContDiffOn ℝ ∞ f I₀) {j : ℕ}
    (low : IsLow p f q j) :
    IsSmall p (fun s ↦ derivOrder j (fun s ↦ f s * g s) s -
      derivOrder j f s * g s) (q + j) := by
  have small : IsSmall p (fun s ↦ ∑ i ∈ Finset.range j, j.choose i •
      (derivOrder i f s *
        derivOrder (j - i) g s)) (q + j) := by
    refine IsSmall.sum fun i hi ↦ ?_
    have lt := Finset.mem_range.mp hi
    obtain ⟨C, hc, bound⟩ := low i lt
    have hn : 0 ≤ derivativeNorm g (j - i) := (norm_nonneg _).trans
      (le_derivativeNorm (contDiffOn_infty.mp hg (j - i)) (by simp : (0 : ℝ) ∈ I₀))
    refine ⟨j.choose i * (C * derivativeNorm g (j - i)), by positivity, fun s hs ↦ ?_⟩
    refine norm_nsmul_le.trans ?_
    rw [mul_assoc, mul_right_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact norm_mul_le_of_le
      ((bound s hs).trans (mul_le_mul_of_nonneg_left (derivativeSum_mono p (by omega) s) hc))
      (le_derivativeNorm (contDiffOn_infty.mp hg (j - i)) hs)
  obtain ⟨C, hc, bound⟩ := small
  refine ⟨C, hc, fun s hs ↦ ?_⟩
  dsimp only
  rw [derivOrder_mul hf hg j hs, Finset.sum_range_succ]
  simpa [derivOrder] using bound s hs

/-- If [W,f] and f − pf − fp are controlled, then so is f. In the jth derivative of the two
equations the other terms contain lower derivatives of f. -/
theorem IsControlled.of_equations (hb : HasCommutatorBound W p) (sW : ContDiffOn ℝ ∞ W I₀)
    (sp : ContDiffOn ℝ ∞ p I₀) (sf : ContDiffOn ℝ ∞ f I₀)
    (hF : IsControlled p F q) (hG : IsControlled p G q)
    (carry : ∀ s ∈ I₀, adjointMap (W s) (f s) = F s)
    (proj : ∀ s ∈ I₀, f s - p s * f s - f s * p s = G s) : IsControlled p f q := by
  refine ⟨sf, fun j ↦ ?_⟩
  induction j using Nat.strong_induction_on with
  | _ j low =>
  obtain ⟨M, hM, solve⟩ := hb
  obtain ⟨a, ha, wl⟩ := leibniz_left sW sf low
  obtain ⟨b, hb, wr⟩ := leibniz_right sW sf low
  obtain ⟨c, hc, pl⟩ := leibniz_left sp sf low
  obtain ⟨d, hd, pr⟩ := leibniz_right sp sf low
  obtain ⟨u, hu, fj⟩ := hF.bound j
  obtain ⟨v, hv, gj⟩ := hG.bound j
  refine ⟨M * (u + a + b + (v + c + d)), by positivity, fun s hs ↦ ?_⟩
  have first : adjointMap (W s) (derivOrder j f s) =
      derivOrder j F s -
        (derivOrder j (fun s ↦ W s * f s) s -
          W s * derivOrder j f s) +
        (derivOrder j (fun s ↦ f s * W s) s -
          derivOrder j f s * W s) := by
    have eq : derivOrder j F s =
        derivOrder j (fun s ↦ W s * f s) s - derivOrder j (fun s ↦ f s * W s) s :=
      (iteratedDerivWithin_congr (fun t ht ↦ (carry t ht).symm) hs).trans
        (derivOrder_sub (sW.mul sf) (sf.mul sW) j hs)
    rw [eq, adjointMap_apply]
    abel
  have second : derivOrder j f s -
      p s * derivOrder j f s - derivOrder j f s * p s =
      derivOrder j G s +
        (derivOrder j (fun s ↦ p s * f s) s -
          p s * derivOrder j f s) +
        (derivOrder j (fun s ↦ f s * p s) s -
          derivOrder j f s * p s) := by
    have eq : derivOrder j G s = derivOrder j f s -
        derivOrder j (fun s ↦ p s * f s) s - derivOrder j (fun s ↦ f s * p s) s :=
      (iteratedDerivWithin_congr (fun t ht ↦ (proj t ht).symm) hs).trans
        ((derivOrder_sub (sf.sub (sp.mul sf)) (sf.mul sp) j hs).trans
          (congrArg (· - _) (derivOrder_sub sf (sp.mul sf) j hs)))
    rw [eq]
    abel
  refine (solve s hs _).trans ?_
  rw [first, second, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hM.le
  rw [add_mul, add_mul, add_mul, add_mul, add_mul]
  exact add_le_add (norm_add_le_of_le (norm_sub_le_of_le (fj s hs) (wl s hs)) (wr s hs))
    (norm_add_le_of_le (norm_add_le_of_le (gj s hs) (pl s hs)) (pr s hs))

end Bounds

section Solve
variable {A : Type*} [CStarAlgebra A] {W H P : ℝ → A} {h p X : A}

/-- Conjugating X by exp(−iτh) from τ = −1/2 to τ = 1/2 changes it by the average of the
conjugates of i[h,X]. -/
lemma sincAd_adjointMap (X : A) :
    sincAd h (adjointMap h X) =
      I • (evol h (-1 / 2) * adjointMap (evol h 1) X * evol h (-1 / 2)) := by
  have der (t : ℝ) : HasDerivAt (conjH h X) (I • conjH h (adjointMap h X) t) t := by
    have back : HasDerivAt (fun t ↦ evol h (-t)) (-((-I • h) * evol h (-t))) t := by
      simpa using (hasDerivAt_evol h (-t)).scomp t (hasDerivAt_neg t)
    have c (u : ℝ) : Commute h (evol h u) :=
      (((Commute.refl h).smul_right (-I)).smul_right (u : ℂ)).exp_right
    refine ((back.mul_const X).mul (hasDerivAt_evol h t)).congr_deriv ?_
    have ct := (c (-t)).eq
    simp only [conjH, adjointMap_apply, neg_smul, neg_mul, neg_neg, smul_mul_assoc, mul_neg,
      mul_smul_comm, mul_sub, sub_mul, smul_sub, ← mul_assoc, ct]
    abel
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -1 / 2) (b := 1 / 2)
    (fun t _ ↦ der t) (((continuous_conjH h (adjointMap h X)).const_smul I).intervalIntegrable ..)
  rw [intervalIntegral.integral_smul] at ftc
  have half : evol h 1 = evol h (1 / 2) * evol h (1 / 2) := by rw [← evol_add]; norm_num
  have inv : evol h (-1 / 2) * evol h (1 / 2) = 1 := by rw [← evol_add]; norm_num [evol_zero]
  have inv' : evol h (1 / 2) * evol h (-1 / 2) = 1 := by rw [← evol_add]; norm_num [evol_zero]
  have ends : conjH h X (1 / 2) - conjH h X (-1 / 2) =
      -(evol h (-1 / 2) * adjointMap (evol h 1) X * evol h (-1 / 2)) := by
    have l (Y : A) : evol h (-1 / 2) * (evol h (1 / 2) * Y) = Y := by
      rw [← mul_assoc, inv, one_mul]
    have e₁ : -(1 / 2 : ℝ) = -1 / 2 := by norm_num
    have e₂ : -(-1 / 2 : ℝ) = 1 / 2 := by norm_num
    simp only [conjH, adjointMap_apply, half, mul_sub, sub_mul, mul_assoc, l, inv', mul_one,
      e₁, e₂, neg_sub]
  rw [sincAd_eq_cellAvg, cellAvg]
  apply smul_right_injective A I_ne_zero
  dsimp only
  rw [ftc, ends, smul_smul, I_mul_I, neg_one_smul]

/-- The double integral over a Riesz contour recovers [P,X] from [h,X]. -/
lemma IsRieszContour.insertion_adjointMap {Γ : List WeightedContour}
    (cut : IsRieszContour h p Γ) (X : A) :
    insertion Γ h (adjointMap h X) = adjointMap (riesz Γ h) X := by
  have move : Commute (insertion Γ h) (adjointMap h) := by
    apply Commute.list_sum_left
    intro L hL
    obtain ⟨γ, mem, rfl⟩ := List.mem_map.mp hL
    exact ContinuousLinearMap.ext (γ.doubleIntegral_adjoint (cut.off γ mem) (Commute.refl h))
  rw [← (insertion_spec cut.off).2]
  exact congrArg (fun L : A →L[ℂ] A ↦ L X) move.eq

/-- The bound at one time, for the sample of a non-aliased Hamiltonian. -/
lemma commutator_bound_at (spec : IsSpectral h p) (na : IsUnit (sincAd h)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : A,
      ‖X‖ ≤ C * (‖adjointMap (evol h 1) X‖ + ‖X - p * X - X * p‖) := by
  obtain ⟨Γ, _, eq, near⟩ := spec.fixed
  have cut := near.self_of_nhds spec.herm
  let L := insertion Γ h ∘L Ring.inverse (sincAd h)
  refine ⟨2 * ‖L‖ + 3, by positivity, fun X ↦ ?_⟩
  have unit := evol_mem_unitary spec.herm (-1 / 2)
  have off : ‖adjointMap p X‖ ≤ ‖L‖ * ‖adjointMap (evol h 1) X‖ := by
    have solve : L (I • (evol h (-1 / 2) * adjointMap (evol h 1) X * evol h (-1 / 2))) =
        adjointMap p X := by
      rw [← sincAd_adjointMap, ← eq, ← cut.insertion_adjointMap]
      exact congrArg (insertion Γ h)
        (congrArg (fun M : A →L[ℂ] A ↦ M (adjointMap h X)) (Ring.inverse_mul_cancel _ na))
    rw [← solve]
    refine (L.le_opNorm _).trans_eq ?_
    rw [norm_smul, norm_I, one_mul, CStarRing.norm_mul_mem_unitary _ unit,
      CStarRing.norm_mem_unitary_mul _ unit]
  have id : X = adjointMap p (adjointMap p X) + (1 - 2 * p) * (X - p * X - X * p) := by
    have sq := spec.proj.1.eq
    have sq' (Y : A) : p * (p * Y) = p * Y := by rw [← mul_assoc, sq]
    simp only [adjointMap_apply, mul_sub, sub_mul, one_mul, two_mul, add_mul, mul_assoc, sq, sq']
    abel
  have hp := norm_le_one_of_projection spec.proj
  have com (Y : A) : ‖adjointMap p Y‖ ≤ 2 * ‖Y‖ := by
    rw [adjointMap_apply, two_mul]
    exact norm_sub_le_of_le
      ((norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) hp))
      ((norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) hp))
  have refl (Y : A) : ‖(1 - 2 * p) * Y‖ ≤ 3 * ‖Y‖ := by
    rw [show (1 - 2 * p) * Y = Y - (p * Y + p * Y) by rw [sub_mul, one_mul, two_mul, add_mul]]
    have b := (norm_mul_le p Y).trans (mul_le_of_le_one_left (norm_nonneg _) hp)
    exact (norm_sub_le_of_le le_rfl (norm_add_le_of_le b b)).trans_eq (by ring)
  calc
    ‖X‖ ≤ 2 * (‖L‖ * ‖adjointMap (evol h 1) X‖) + 3 * ‖X - p * X - X * p‖ := by
      conv_lhs => rw [id]
      exact norm_add_le_of_le ((com _).trans (mul_le_mul_of_nonneg_left off zero_le_two)) (refl _)
    _ ≤ _ := by
      have := mul_nonneg (norm_nonneg L) (norm_nonneg (X - p * X - X * p))
      have := norm_nonneg (adjointMap (evol h 1) X)
      linarith

/-- Small changes of W and P change the bound at one time by a factor of at most two. Finitely
many times give one constant for [0,1]. -/
theorem commutator_bound (cW : ContinuousOn W I₀) (cP : ContinuousOn P I₀)
    (point : ∀ s ∈ I₀, ∃ C : ℝ, 0 < C ∧ ∀ X : A,
      ‖X‖ ≤ C * (‖adjointMap (W s) X‖ + ‖X - P s * X - X * P s‖)) :
    HasCommutatorBound W P := by
  let prop (S : Set ℝ) := ∃ C : ℝ, 0 < C ∧ ∀ s ∈ S, ∀ X : A,
    ‖X‖ ≤ C * (‖adjointMap (W s) X‖ + ‖X - P s * X - X * P s‖)
  refine isCompact_Icc.induction_on (p := prop) ⟨1, one_pos, by simp⟩ ?_ ?_ ?_
  · rintro _ _ sub ⟨C, hc, bound⟩
    exact ⟨C, hc, fun s hs ↦ bound s (sub hs)⟩
  · rintro _ _ ⟨C, hc, u⟩ ⟨D, _, v⟩
    refine ⟨max C D, lt_max_of_lt_left hc, fun s hs X ↦ ?_⟩
    rcases hs with hs | hs
    · exact (u s hs X).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
    exact (v s hs X).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  intro s hs
  obtain ⟨C, hc, bound⟩ := point s hs
  have e : 0 < 1 / (8 * C) := by positivity
  have nW := Metric.tendsto_nhds.mp (cW s hs) _ e
  have nP := Metric.tendsto_nhds.mp (cP s hs) _ e
  refine ⟨_, inter_mem nW nP, 2 * C, by positivity, fun t ht X ↦ ?_⟩
  have dW : ‖W s - W t‖ ≤ 1 / (8 * C) := by
    rw [← dist_eq_norm, dist_comm]; exact (show dist (W t) (W s) < _ from ht.1).le
  have dP : ‖P s - P t‖ ≤ 1 / (8 * C) := by
    rw [← dist_eq_norm, dist_comm]; exact (show dist (P t) (P s) < _ from ht.2).le
  have two {D : A} (hd : ‖D‖ ≤ 1 / (8 * C)) : ‖D * X‖ + ‖X * D‖ ≤ 1 / (4 * C) * ‖X‖ := by
    refine (add_le_add (norm_mul_le_of_le hd le_rfl) (norm_mul_le_of_le le_rfl hd)).trans_eq ?_
    field_simp
    ring
  have one : ‖adjointMap (W s) X‖ ≤ ‖adjointMap (W t) X‖ + 1 / (4 * C) * ‖X‖ := by
    have eq : adjointMap (W s) X = adjointMap (W t) X + ((W s - W t) * X - X * (W s - W t)) := by
      rw [adjointMap_apply, adjointMap_apply, sub_mul, mul_sub]
      abel
    rw [eq]
    exact norm_add_le_of_le le_rfl ((norm_sub_le ..).trans (two dW))
  have snd : ‖X - P s * X - X * P s‖ ≤ ‖X - P t * X - X * P t‖ + 1 / (4 * C) * ‖X‖ := by
    have eq : X - P s * X - X * P s =
        X - P t * X - X * P t - ((P s - P t) * X + X * (P s - P t)) := by
      rw [sub_mul, mul_sub]
      abel
    rw [eq]
    exact norm_sub_le_of_le le_rfl ((norm_add_le ..).trans (two dP))
  have all := (bound X).trans (mul_le_mul_of_nonneg_left (add_le_add one snd) hc.le)
  have cancel : C * (1 / (4 * C) * ‖X‖) = ‖X‖ / 4 := by field_simp
  rw [mul_add, mul_add, mul_add, cancel] at all
  rw [mul_assoc, mul_add]
  linarith

/-- At each time the projection of a split Hamiltonian is the spectral projection for an
isolated part of its spectrum. -/
lemma isSpectral_of_split [Nontrivial A] {δ : ℝ} (pos : 0 < δ) (gap : IsSplit dist H δ P)
    (sm : ContDiffOn ℝ ∞ H I₀) (herm : IsTimeDependentHamiltonian H) {s : ℝ} (hs : s ∈ I₀) :
    IsSpectral (H s) (P s) := by
  obtain ⟨a, ha, R, h, base⟩ := regular_of_split pos gap (G := fun x ↦ H x.2)
    (sm.comp contDiffOn_snd fun _ hx ↦ hx.2) (fun _ hx ↦ herm _ hx.2) (fun _ _ ↦ rfl)
  rw [← base s hs]
  exact h.spec (0, s) ⟨⟨le_rfl, ha.1.le⟩, hs⟩

end Solve
end ContinuousEvolutions.Superadiabatic
