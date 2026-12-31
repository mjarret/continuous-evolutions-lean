/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Corrections.TaylorNorm
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# The weighted algebra of Taylor polynomials

The retained monomials span a complete normed algebra. The weight K of the constant
term in x also bounds the contribution of the first derivative.
-/

@[expose] public noncomputable section
namespace ContinuousEvolutions
open Finset TaylorNorm

namespace Jet
variable {S : JetScale} {A : Type*} [CStarAlgebra A]

/-- Taylor polynomials form an additive commutative group under addition of coefficients. -/
instance : AddCommGroup (Jet S A) := inferInstanceAs (AddCommGroup (↥S.indices → A))
/-- Scalars that act on the coefficients act on Taylor polynomials coefficient by coefficient. -/
instance {R : Type*} [Semiring R] [Module R A] : Module R (Jet S A) :=
  inferInstanceAs (Module R (↥S.indices → A))

/-- Each retained term has positive weight. -/
theorem w_pos (S : JetScale) (p : Idx) : 0 < w S p := by
  have := S.ht
  have := S.hr
  unfold w
  split <;> positivity

/-- Multiplication by the weights identifies the Taylor polynomial norm with the ℓ¹ norm. -/
def weightEquiv (S : JetScale) (A : Type*) [CStarAlgebra A] :
    Jet S A ≃ₗ[ℝ] PiLp 1 (fun _ : ↥S.indices ↦ A) :=
  { toFun := fun f ↦ WithLp.toLp 1 fun p ↦ w S p • f p
    invFun := fun f p ↦ (w S p)⁻¹ • f.ofLp p
    left_inv := fun f ↦ funext fun p ↦ inv_smul_smul₀ (w_pos S p).ne' (f p)
    right_inv := fun _ ↦ PiLp.ext (fun p ↦ smul_inv_smul₀ (w_pos S p).ne' _)
    map_add' := fun f g ↦ PiLp.ext (fun p ↦ smul_add _ (f p) (g p))
    map_smul' := fun c f ↦ PiLp.ext (fun p ↦ smul_comm _ c (f p)) }

/-- The norm of a Taylor polynomial is the ℓ¹ norm of its weighted coefficients. -/
instance : NormedAddCommGroup (Jet S A) :=
  NormedAddCommGroup.induced _ _ (weightEquiv S A) (weightEquiv S A).injective

/-- The weighted norm makes the Taylor polynomials a real normed space. -/
instance : NormedSpace ℝ (Jet S A) := NormedSpace.induced ℝ _ _ (weightEquiv S A)

/-- The Taylor polynomials are complete because they are isometric to a finite ℓ¹ sum of copies of
the complete algebra A. -/
instance : CompleteSpace (Jet S A) :=
  IsometryEquiv.completeSpace
    ({ toEquiv := (weightEquiv S A).toEquiv
       isometry_toFun := AddMonoidHomClass.isometry_of_norm (weightEquiv S A) (fun _ ↦ rfl) } :
      Jet S A ≃ᵢ PiLp 1 (fun _ : ↥S.indices ↦ A))

/-- Taking a coefficient commutes with addition. -/
@[simp] theorem coeff_add (f g : Jet S A) (p : Idx) :
    (f + g).coeff p = f.coeff p + g.coeff p := by
  unfold coeff
  split
  · rfl
  · simp

/-- Taking a coefficient commutes with zero. -/
@[simp] theorem coeff_zero (p : Idx) : (0 : Jet S A).coeff p = 0 := by
  unfold coeff
  split <;> rfl

/-- Taking a coefficient commutes with scalar multiplication. -/
@[simp] theorem coeff_smul {R : Type*} [Semiring R] [Module R A] (c : R) (f : Jet S A)
    (p : Idx) :
    (c • f).coeff p = c • f.coeff p := by
  unfold coeff
  split
  · rfl
  · simp

/-- Multiplication discards the monomials outside the triangle. -/
instance : Mul (Jet S A) where
  mul f g := ∑ p ∈ S.indices, ∑ q ∈ S.indices, mon S (p + q) (f.coeff p * g.coeff q)

/-- Differentiation in x followed by multiplication by 1/T is real linear. -/
def dLinear (S : JetScale) : Jet S A →ₗ[ℝ] Jet S A where
  toFun := d S
  map_add' f g := by
    funext p
    cases p with | mk i hi =>
      rcases i with ⟨_ | n, j⟩
      · exact (zero_add _).symm
      exact (congrArg (fun x : A ↦ ((j : ℝ) + 1) • x) (coeff_add f g (n, j + 1))).trans
        (smul_add _ _ _)
  map_smul' c f := by
    funext p
    rcases p with ⟨⟨_ | n, j⟩, hi⟩
    · exact (smul_zero c).symm
    exact (congrArg (fun x : A ↦ ((j : ℝ) + 1) • x) (coeff_smul c f (n, j + 1))).trans
      (smul_comm _ _ _)

/-- Taylor polynomials agreeing on the retained coefficients are equal. -/
@[ext] theorem ext {f g : Jet S A} (h : ∀ p ∈ S.indices, f.coeff p = g.coeff p) : f = g :=
  funext fun p ↦ by simpa [coeff, p.property] using h p p.property

/-- The Taylor polynomial norm sums the weighted coefficient norms. -/
theorem norm_eq (f : Jet S A) : ‖f‖ = ∑ p ∈ S.indices, w S p * ‖f.coeff p‖ := by
  change ‖weightEquiv S A f‖ = _
  rw [PiLp.norm_eq_sum (by simp), ← sum_attach S.indices]
  simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  change ‖w S p • f p‖ = _
  simp [norm_smul, Real.norm_of_nonneg (w_pos S p).le, coeff, p.property]

/-- A monomial contributes only at its own index. -/
theorem coeff_mon {i : Idx} (hi : i ∈ S.indices) (p : Idx) (a : A) :
    (mon S p a).coeff i = if p = i then a else 0 := by simp [coeff, hi, mon]

/-- The real linear map extracting the coefficient at an index. -/
def eval (S : JetScale) (p : Idx) : Jet S A →ₗ[ℝ] A where
  toFun f := f.coeff p
  map_add' f g := coeff_add f g p
  map_smul' c f := coeff_smul c f p

/-- Extraction of a coefficient commutes with finite sums. -/
theorem coeff_sum {ι : Type*} (u : Finset ι) (f : ι → Jet S A) (p : Idx) :
    (∑ i ∈ u, f i).coeff p = ∑ i ∈ u, (f i).coeff p := by
  exact map_sum (eval (A := A) S p) f u

/-- A Taylor polynomial is the sum of its retained monomials. -/
theorem expand (f : Jet S A) : ∑ p ∈ S.indices, mon S p (f.coeff p) = f := by
  ext i hi
  simp [coeff_sum, coeff_mon hi, hi]

/-- A monomial with zero coefficient vanishes. -/
@[simp] theorem mon_zero (p : Idx) : mon S p (0 : A) = 0 := by
  ext i hi
  simp [coeff_mon hi]

/-- Forming a monomial respects addition of coefficients. -/
theorem mon_add (p : Idx) (a b : A) :
    mon S p (a + b) = mon S p a + mon S p b := by
  ext i hi
  simp only [coeff_mon hi, coeff_add]
  split <;> simp

/-- A monomial outside the retained triangle vanishes. -/
theorem mon_out {p : Idx} (hp : p ∉ S.indices) (a : A) : mon S p a = 0 := by
  ext i hi
  simp [coeff_mon hi, show p ≠ i from fun h ↦ hp (h.symm ▸ hi)]

/-- Both indices of a retained product lie in the triangle. -/
theorem lower {p q : Idx} (h : p + q ∈ S.indices) : p ∈ S.indices := by
  simp only [JetScale.indices, mem_tri, Prod.fst_add, Prod.snd_add] at *
  omega

/-- The truncated product sums the products of monomials. -/
theorem mul_def (f g : Jet S A) :
    f * g = ∑ p ∈ S.indices, ∑ q ∈ S.indices, mon S (p+q) (f.coeff p * g.coeff q) := rfl

/-- The truncated product distributes over addition, and a product with zero is zero. -/
instance : NonUnitalNonAssocRing (Jet S A) where
  left_distrib f g h := by simp [mul_def, mul_add, mon_add, sum_add_distrib]
  right_distrib f g h := by simp [mul_def, add_mul, mon_add, sum_add_distrib]
  zero_mul f := by simp [mul_def]
  mul_zero f := by simp [mul_def]

/-- The product of two monomials adds their degrees and multiplies their coefficients. -/
theorem mon_mul_mon (p q : Idx) (a b : A) :
    mon S p a * mon S q b = mon S (p+q) (a*b) := by
  by_cases hp : p ∈ S.indices
  · by_cases hq : q ∈ S.indices
    · rw [mul_def, sum_eq_single_of_mem p hp, sum_eq_single_of_mem q hq]
      · simp [coeff_mon hp, coeff_mon hq]
      · intro i hi ne
        simp [coeff_mon hi, Ne.symm ne]
      · intro i hi ne
        simp [coeff_mon hi, Ne.symm ne]
    rw [mon_out hq, mul_zero, mon_out (fun h ↦ hq (lower (by rwa [add_comm])))]
  rw [mon_out hp, zero_mul, mon_out (fun h ↦ hp (lower h))]

/-- The identity Taylor polynomial has constant term one and no other terms. -/
instance : One (Jet S A) := ⟨mon S 0 1⟩

/-- The truncated product is associative and has the identity Taylor polynomial as its unit. -/
instance : Ring (Jet S A) where
  mul_assoc f g h := by
    rw [← expand f, ← expand g, ← expand h]
    simp only [sum_mul, mul_sum, mon_mul_mon, add_assoc, mul_assoc]
  one_mul f := by
    rw [← expand f]
    simp only [show (1 : Jet S A) = mon S 0 1 from rfl, mul_sum, mon_mul_mon,
      zero_add, one_mul]
  mul_one f := by
    rw [← expand f]
    simp only [show (1 : Jet S A) = mon S 0 1 from rfl, sum_mul, mon_mul_mon,
      add_zero, mul_one]

/-- The weight times the coefficient norm bounds the norm of a monomial. -/
theorem norm_mon_le (p : Idx) (a : A) : ‖mon S p a‖ ≤ w S p * ‖a‖ := by
  by_cases hp : p ∈ S.indices
  · rw [norm_eq, sum_eq_single_of_mem p hp]
    · simp [coeff_mon hp]
    intro i hi ne
    simp [coeff_mon hi, Ne.symm ne]
  rw [mon_out hp, norm_zero]
  exact mul_nonneg (w_pos S p).le (norm_nonneg _)

/-- The weight of a product is at most the product of the weights. -/
theorem w_add_le (S : JetScale) (p q : Idx) : w S (p+q) ≤ w S p * w S q := by
  have := S.ht
  have := S.hr
  simp only [w, Prod.fst_add, Prod.snd_add, pow_add, mul_inv]
  rw [mul_mul_mul_comm (S.T₀ ^ p.1)⁻¹]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases hp : p.2 = 0
  · simp only [hp, zero_add, ↓reduceIte, pow_zero, one_mul]
    exact le_mul_of_one_le_left (by split <;> positivity) (by simp)
  by_cases hq : q.2 = 0
  · simp only [hq, add_zero, hp, ↓reduceIte, pow_zero, mul_one]
    exact le_mul_of_one_le_right (by positivity) (by simp)
  simp [hp,hq]

/-- The weighted norm of a truncated product is at most the product of the weighted norms. -/
instance : NormedRing (Jet S A) where
  dist_eq := dist_eq_norm_sub
  norm_mul_le f g := by
    rw [mul_def, norm_eq f, norm_eq g, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun p _ ↦ ?_)
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun q _ ↦ ?_)
    rw [mul_mul_mul_comm]
    exact (norm_mon_le _ _).trans (mul_le_mul (w_add_le S p q) (norm_mul_le _ _)
      (norm_nonneg _) (mul_nonneg (w_pos S p).le (w_pos S q).le))

/-- Scalar multiplication acts on the coefficient of a monomial. -/
theorem mon_smul {R : Type*} [Semiring R] [Module R A] (p : Idx) (c : R) (a : A) :
    mon S p (c • a) = c • mon S p a := by
  ext i hi
  simp only [coeff_mon hi, coeff_smul]
  split <;> simp

/-- Taylor polynomials form an algebra over every commutative semiring of scalars over which the
coefficients form an algebra. -/
instance {R : Type*} [CommSemiring R] [Algebra R A] : Algebra R (Jet S A) := Algebra.ofModule
  (by intros; simp only [mul_def, coeff_smul, smul_mul_assoc, smul_sum, mon_smul])
  (by intros; simp only [mul_def, coeff_smul, mul_smul_comm, smul_sum, mon_smul])

/-- The Taylor polynomials form a real normed algebra in the weighted norm. -/
instance : NormedAlgebra ℝ (Jet S A) where
  norm_smul_le := norm_smul_le

/-- The Taylor polynomials form a complex normed algebra in the weighted norm. -/
instance : NormedAlgebra ℂ (Jet S A) where
  norm_smul_le z f := by
    rw [norm_eq, norm_eq f, mul_sum]
    exact le_of_eq (sum_congr rfl fun p _ ↦ by rw [coeff_smul, norm_smul, mul_left_comm])

/-- Real and complex scalars act compatibly on each coefficient. -/
instance : IsScalarTower ℝ ℂ (Jet S A) where
  smul_assoc r z f := funext fun p ↦ smul_assoc r z (f p)

/-- Left multiplication by a constant acts on each coefficient. -/
theorem coeff_mon_zero_mul (G : A) (X : Jet S A) (p : Idx) :
    (mon S 0 G * X).coeff p = G * X.coeff p := by
  by_cases h : p ∈ S.indices
  · rw [← expand X]
    simp [mul_sum, mon_mul_mon, coeff_sum, coeff_mon h, h]
  simp [coeff, h]

/-- Right multiplication by a constant acts on each coefficient. -/
theorem coeff_mul_mon_zero (G : A) (X : Jet S A) (p : Idx) :
    (X * mon S 0 G).coeff p = X.coeff p * G := by
  by_cases h : p ∈ S.indices
  · rw [← expand X]
    simp [sum_mul, mon_mul_mon, coeff_sum, coeff_mon h, h]
  simp [coeff, h]

open scoped Exponential in
/-- The exponential evolution of a constant Taylor polynomial is constant in both variables. -/
theorem evol_mon_zero (S : JetScale) (G : A) (t : ℝ) :
    evol (mon S 0 G) t = mon S 0 (evol G t) := by
  let L : A →ₗ[ℂ] Jet S A := ⟨⟨mon S 0, mon_add 0⟩, mon_smul 0⟩
  let F := AlgHom.ofLinearMap L rfl (fun x y ↦ by
    change mon S 0 (x * y) = mon S 0 x * mon S 0 y
    rw [mon_mul_mon, zero_add])
  have c : Continuous F := (L.mkContinuous (w S 0) (norm_mon_le 0)).continuous
  rw [evol, evol, ← mon_smul, ← mon_smul]
  exact (NormedSpace.map_exp F c _).symm

/-- The coefficient of a truncated product is the Cauchy product at each retained index. -/
theorem coeff_mul (f g : Jet S A) {i : Idx} (hi : i ∈ S.indices) :
    (f*g).coeff i = ∑ n ∈ range (i.1+1), ∑ j ∈ range (i.2+1),
      f.coeff (n,j) * g.coeff (i.1-n,i.2-j) := by
  rw [mul_def, coeff_sum, ← sum_product' _ _ (fun n j ↦
    f.coeff (n,j) * g.coeff (i.1-n,i.2-j))]
  let R := range (i.1+1) ×ˢ range (i.2+1)
  have eq {p : Idx} (hp : p ∈ R) : p + (i-p) = i := by
    simp only [R, mem_product, mem_range_succ_iff] at hp
    exact Prod.ext (Nat.add_sub_of_le hp.1) (Nat.add_sub_of_le hp.2)
  have sub : R ⊆ S.indices := fun p hp ↦ lower ((eq hp).symm ▸ hi : p + (i-p) ∈ S.indices)
  rw [← sum_subset sub]
  · refine sum_congr rfl fun p hp ↦ ?_
    have hq : i-p ∈ S.indices := lower (q := p) (by rwa [add_comm, eq hp])
    rw [coeff_sum, sum_eq_single_of_mem (i-p) hq, coeff_mon hi, if_pos (eq hp)]
    · rfl
    intro q _ ne
    rw [coeff_mon hi, if_neg (fun h ↦ ne (add_left_cancel (h.trans (eq hp).symm)))]
  intro p _ hp
  rw [coeff_sum]
  refine sum_eq_zero fun q _ ↦ ?_
  rw [coeff_mon hi, if_neg]
  intro h
  apply hp
  simp only [R, ← h, mem_product, mem_range_succ_iff, Prod.fst_add, Prod.snd_add]
  omega

/-- Differentiation lowers the displacement degree and raises the order in 1/T. -/
theorem coeff_d (f : Jet S A) {n j : ℕ} (h : (n + 1, j) ∈ S.indices) :
    (dLinear (A := A) S f).coeff (n + 1, j) = ((j : ℝ) + 1) • f.coeff (n,j+1) := by
  rw [coeff, dif_pos h]
  rfl

/-- The derivative multiplied by 1/T has no term of order zero in 1/T. -/
theorem coeff_d_zero (f : Jet S A) (j : ℕ) : (dLinear (A := A) S f).coeff (0,j) = 0 := by
  unfold coeff
  split <;> rfl

/-- Differentiating a monomial multiplies by its displacement degree. -/
theorem d_mon (n j : ℕ) (a : A) :
    dLinear (A := A) S (mon S (n,j) a) = mon S (n+1,j-1) ((j : ℝ) • a) := by
  ext ⟨m,l⟩ hi
  rw [coeff_mon hi]
  cases m with
  | zero => simp [coeff_d_zero]
  | succ m =>
    have h : (m,l+1) ∈ S.indices := by
      simp only [JetScale.indices,mem_tri] at *
      omega
    rw [coeff_d _ hi, coeff_mon h]
    cases j with
    | zero => simp
    | succ j =>
      simp only [Prod.mk.injEq, Nat.succ.injEq, Nat.add_sub_cancel, Nat.cast_succ]
      split
      · rename_i he
        rw [he.2]
      · simp

/-- The weight of a differentiated monomial bounds the norm of the derivation. -/
theorem norm_d (f : Jet S A) :
    ‖dLinear (A := A) S f‖ ≤ (S.k + 1 : ℝ) / (S.r * S.T₀) * ‖f‖ := by
  conv_lhs => rw [← expand f, map_sum]
  rw [norm_eq f, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun ⟨n,j⟩ hp ↦ ?_)
  rw [d_mon]
  refine (norm_mon_le _ _).trans ?_
  rw [norm_smul, Real.norm_natCast, ← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have ht := S.ht
  have hr := S.hr
  cases j with
  | zero => rw [Nat.cast_zero, mul_zero]; exact mul_nonneg (by positivity) (w_pos S _).le
  | succ j =>
    simp only [w, Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte, pow_succ]
    split
    · rename_i hj
      subst j
      simp only [pow_zero, Nat.cast_add, Nat.cast_zero, Nat.cast_one]
      field_simp; norm_num
    have hj : (↑(j + 1) : ℝ) ≤ S.k + 1 := by
      simp only [JetScale.indices,mem_tri] at hp
      exact_mod_cast (by omega : j+1 ≤ S.k + 1)
    field_simp
    exact hj

/-- Evaluation of a coefficient is continuous in the weighted norm. -/
def evalCLM (S : JetScale) (p : Idx) : Jet S A →L[ℝ] A :=
  (eval (A := A) S p).mkContinuous (w S p)⁻¹ fun f ↦ by
    change ‖f.coeff p‖ ≤ _
    rw [le_inv_mul_iff₀ (w_pos S p)]
    by_cases hp : p ∈ S.indices
    · rw [norm_eq]
      exact Finset.single_le_sum (f := fun q ↦ w S q * ‖f.coeff q‖)
        (fun q _ ↦ mul_nonneg (w_pos S q).le (norm_nonneg _)) hp
    simp [coeff, hp]

/-- The continuous evaluation map returns the coefficient at the given index. -/
@[simp] theorem evalCLM_apply (S : JetScale) (p : Idx) (f : Jet S A) :
    evalCLM (A := A) S p f = f.coeff p := rfl

/-- A Taylor polynomial varies continuously if each retained coefficient does. -/
theorem continuous_of_coeff {f : ℝ → Jet S A}
    (h : ∀ p ∈ S.indices, Continuous fun t ↦ (f t).coeff p) : Continuous f := by
  have cm (p : Idx) : Continuous (mon S p : A → Jet S A) := by
    let m : A →ₗ[ℝ] Jet S A :=
      { toFun := mon S p, map_add' := mon_add p, map_smul' := mon_smul p }
    exact (m.mkContinuous (w S p) (norm_mon_le p)).continuous
  simpa only [Function.comp_def, expand] using
    continuous_finset_sum S.indices fun p hp ↦ (cm p).comp (h p hp)

local notation "I₀" => Set.Icc (0 : ℝ) 1

/-- Taylor polynomial at s of a family indexed by the order in z = 1/T. -/
def taylor (S : JetScale) (s : ℝ) (f : ℕ → ℝ → A) : Jet S A :=
  fun i ↦ (i.val.2.factorial : ℝ)⁻¹ • jet s f i

/-- The Taylor coefficient is the corresponding derivative divided by its factorial. -/
theorem coeff_taylor (f : ℕ → ℝ → A) (s : ℝ) {p : Idx} (hp : p ∈ S.indices) :
    (taylor S s f).coeff p = (p.2.factorial : ℝ)⁻¹ • jet s f p := by
  rw [coeff, dif_pos hp]
  rfl

variable {f g : ℕ → ℝ → A} {s : ℝ}

/-- Taylor expansion preserves sums of sufficiently regular families. -/
theorem taylor_add (hs : s ∈ I₀) (hf : IsRegular S.k (S.k + 1) f) (hg : IsRegular S.k (S.k + 1) g) :
    taylor S s (f+g) = taylor S s f + taylor S s g := by
  ext i hi
  rw [coeff_add, coeff_taylor _ _ hi, coeff_taylor _ _ hi, coeff_taylor _ _ hi]
  obtain ⟨hk, hl⟩ := mem_tri.mp hi
  simp only [jet, Pi.add_apply, iteratedDerivWithin_add hs uniqueDiffOn_Icc_zero_one
    (hf.at_index hk hl s hs) (hg.at_index hk hl s hs), smul_add]

/-- Dividing by j! turns the binomial coefficient in the Leibniz rule into the factors 1/l! and
1/(j − l)! of the two Taylor coefficients. -/
private theorem split_factorial (x y : A) {j l : ℕ} (hl : l ≤ j) :
    (j.factorial : ℝ)⁻¹ • ((j.choose l : A) * x * y) =
    ((l.factorial : ℝ)⁻¹ • x) * (((j-l).factorial : ℝ)⁻¹ • y) := by
  rw [mul_assoc, ← smul_eq_mul, Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
  congr 1
  rw [Nat.cast_choose ℝ hl, div_eq_mul_inv, inv_mul_cancel_left₀ (by positivity), mul_inv]

/-- Taylor expansion carries the Cauchy product to the truncated product. -/
theorem taylor_mul (hs : s ∈ I₀) (hf : IsRegular S.k (S.k + 1) f) (hg : IsRegular S.k (S.k + 1) g) :
    taylor S s (cauchyProduct f g) = taylor S s f * taylor S s g := by
  ext i hi
  obtain ⟨hk, hd⟩ := mem_tri.mp hi
  rw [coeff_mul _ _ hi, coeff_taylor _ _ hi, jet_cauchyProduct hs hf hg hk hd, smul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [smul_sum]
  refine sum_congr rfl fun l hl' ↦ ?_
  have hm' := mem_range.mp hm
  have h := mem_range.mp hl'
  rw [coeff_taylor _ _ (show (m,l) ∈ S.indices from mem_tri.mpr ⟨by omega, by omega⟩),
    coeff_taylor _ _ (show (i.1-m,i.2-l) ∈ S.indices from mem_tri.mpr ⟨by omega, by omega⟩)]
  exact split_factorial _ _ (mem_range_succ_iff.mp hl')

/-- At order K = k + 1, the constant term in x has weight K. -/
theorem norm_eq_sum (f : Jet S A) :
    ‖f‖ = ∑ n ∈ range (S.k + 1), (S.T₀ ^ n)⁻¹ *
      ((S.k + 1 : ℕ) * ‖f.coeff (n, 0)‖ + ∑ j ∈ Icc 1 (S.k + 1 - n),
        S.r ^ j * ‖f.coeff (n, j)‖) := by
  rw [norm_eq, JetScale.indices, sum_tri S.k.le_succ]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [sum_range_succ', UnitaryProducts.PaperProof.sum_Icc_one_eq_sum_range,
    mul_add, mul_sum, add_comm]
  simp [w, mul_assoc]

/-- With K = k + 1, a power of x has the weight of the same power of 2κK/T₀. -/
abbrev HasMatchedWeight (S : JetScale) (κ : ℝ) : Prop := S.r = 2 * κ * (S.k + 1 : ℕ) / S.T₀

/-- The time scale makes the differentiation factor equal to 1/(2κ). -/
theorem d_factor {κ : ℝ} (hr : HasMatchedWeight S κ) :
    (S.k + 1 : ℝ) / (S.r * S.T₀) = 1 / (2 * κ) := by
  rw [hr, div_mul_cancel₀ _ S.ht.ne', Nat.cast_succ]
  simpa only [one_mul] using
    mul_div_mul_right (1 : ℝ) (2 * κ) (by positivity : (S.k + 1 : ℝ) ≠ 0)

/-- Integrating |τ|ʲ over the unit turns each weight into one that is smaller by a factor of
at least K, and of at least 8κK if j ≥ 1. -/
theorem integrated_le {κ : ℝ} (hk : 1 ≤ κ) (hr : HasMatchedWeight S κ)
    (f : Jet S A) :
    let integrated := ∑ n ∈ range (S.k + 1), ∑ j ∈ range (S.k + 1 - n + 1),
      ‖f.coeff (n, j)‖ / (2 ^ j * (j + 1) * S.T₀ ^ (n + j))
    integrated ≤ ‖f‖ / (S.k + 1 : ℕ) ∧
      ((∀ n, f.coeff (n, 0) = 0) → integrated ≤ ‖f‖ / (8 * κ * (S.k + 1 : ℕ))) := by
  intro integrated
  let K : ℝ := (S.k + 1 : ℕ)
  have hK : 1 ≤ K := Nat.one_le_cast.mpr S.k.succ_pos
  have ht := S.ht
  have big : 1 ≤ 2 * κ * K := one_le_mul_of_one_le_of_one_le (by linarith only [hk]) hK
  have weight (j : ℕ) (hj : 1 ≤ j) :
      8 * κ * K ≤ 2 ^ j * ((j : ℝ) + 1) * (2 * κ * K) ^ j := by
    calc
      _ = 2 * (1 + 1) * (2 * κ * K) := by ring
      _ ≤ _ := by
        have hj' : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
        gcongr
        · exact le_self_pow₀ (by norm_num) (Nat.ne_of_gt hj)
        · exact le_self_pow₀ big (Nat.ne_of_gt hj)
  have bound (d : ℝ) (hd : 0 < d) (le : d ≤ 8 * κ * K)
      (zero : ∀ n, ‖f.coeff (n, 0)‖ ≤ K * ‖f.coeff (n, 0)‖ / d) : integrated ≤ ‖f‖ / d := by
    rw [norm_eq_sum, sum_div]
    refine sum_le_sum fun n _ ↦ ?_
    rw [sum_range_succ', add_comm, mul_add (S.T₀ ^ n)⁻¹, add_div, mul_sum, sum_div,
      UnitaryProducts.PaperProof.sum_Icc_one_eq_sum_range]
    refine add_le_add ?_ (sum_le_sum fun j _ ↦ ?_)
    · rw [pow_zero, Nat.cast_zero, zero_add, one_mul, one_mul, add_zero, div_eq_inv_mul,
        mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (zero n) (by positivity)
    · rw [div_le_div_iff₀ (by positivity) hd, hr, div_pow]
      calc
        _ ≤ ‖f.coeff (n, j + 1)‖ *
            (2 ^ (j + 1) * (((j + 1 : ℕ) : ℝ) + 1) * (2 * κ * K) ^ (j + 1)) :=
          mul_le_mul_of_nonneg_left (le.trans (weight (j + 1) (Nat.le_add_left 1 j)))
            (norm_nonneg _)
        _ = _ := by
          unfold K
          field_simp
          ring
  refine ⟨bound K (by positivity) ?_ fun n ↦ ?_, fun z ↦ bound _ (by positivity) le_rfl fun n ↦ ?_⟩
  · exact le_mul_of_one_le_left (by positivity) (by linarith only [hk])
  · rw [mul_div_cancel_left₀ _ (by positivity)]
  · rw [z, norm_zero, mul_zero, zero_div]

/-! ## Truncation in powers of 1/T -/

/-- The projection onto the terms of degree at most n in 1/T. -/
def trunc (n : ℕ) : Jet S A →L[ℝ] Jet S A :=
  let P : Jet S A →ₗ[ℝ] Jet S A :=
    { toFun := fun f p ↦ if p.val.1 ≤ n then f p else 0
      map_add' := by
        intro f g
        funext p
        change (if _ then f p + g p else 0) = (if _ then f p else 0) + (if _ then g p else 0)
        split <;> simp
      map_smul' := by
        intro c f
        funext p
        change (if _ then c • f p else 0) = c • (if _ then f p else 0)
        split <;> simp }
  P.mkContinuous 1 (by
    intro f
    rw [one_mul, norm_eq, norm_eq f]
    refine sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left ?_ (w_pos S p).le
    simp only [coeff, dif_pos hp, P, LinearMap.coe_mk, AddHom.coe_mk]
    split <;> simp)

local notation "πₜ" => trunc (S := S) (A := A)

/-- The truncated norm counts only degrees up to n in 1/T. -/
abbrev normUpTo (n : ℕ) (f : Jet S A) := ‖πₜ n f‖

/-- Truncation sets precisely the higher rows to zero. -/
theorem coeff_trunc (n : ℕ) (f : Jet S A) (p : Idx) :
    (πₜ n f).coeff p = if p.1 ≤ n then f.coeff p else 0 := by
  unfold coeff
  split
  · rfl
  · simp

/-- Truncation at the highest retained order gives the original polynomial. -/
theorem trunc_top (f : Jet S A) : πₜ S.k f = f := by
  ext p hp
  rw [coeff_trunc, if_pos (mem_tri.mp hp).1]

/-- Increasing the cutoff only adds nonnegative summands. -/
theorem normUpTo_mono {n m : ℕ} (h : n ≤ m) (f : Jet S A) :
    normUpTo n f ≤ normUpTo m f := by
  unfold normUpTo
  rw [norm_eq, norm_eq (πₜ m f)]
  refine sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left ?_ (w_pos S p).le
  rw [coeff_trunc, coeff_trunc]
  split
  · next hp => rw [if_pos (hp.trans h)]
  · rw [norm_zero]; exact norm_nonneg _

/-- Discarding terms cannot increase the norm. -/
theorem normUpTo_le (n : ℕ) (f : Jet S A) : normUpTo n f ≤ ‖f‖ := by
  rw [normUpTo, norm_eq, norm_eq f]
  refine sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left ?_ (w_pos S p).le
  rw [coeff_trunc]
  split <;> simp

/-- Truncation preserves the triangle inequality. -/
theorem normUpTo_add_le (n : ℕ) (X Y : Jet S A) :
    normUpTo n (X + Y) ≤ normUpTo n X + normUpTo n Y := by
  rw [normUpTo, map_add]
  exact norm_add_le ..

/-- The norm through order n is bounded by that of a comparison polynomial and the error. -/
theorem normUpTo_le_sub_add (n : ℕ) (X Y : Jet S A) :
    normUpTo n X ≤ normUpTo n (Y - X) + normUpTo n Y := by
  unfold normUpTo
  rw [map_sub, norm_sub_rev]
  exact norm_le_norm_sub_add ..

/-- A product of coefficients of total order at most m in 1/T vanishes if one of the two has order
above n. -/
abbrev HasNoHigherProducts (n m : ℕ) (f g : Jet S A) : Prop :=
  ∀ i j : Idx, i.1 + j.1 ≤ m → n < i.1 ∨ n < j.1 → f.coeff i * g.coeff j = 0

/-- In a product through order m both factors may be cut at n if all omitted pairs vanish. -/
private theorem normUpTo_mul {n m : ℕ} {f g : Jet S A}
    (h : HasNoHigherProducts n m f g) :
    normUpTo m (f * g) ≤ normUpTo n f * normUpTo n g := by
  have eq : πₜ m (f * g) = πₜ m (πₜ n f * πₜ n g) := by
    ext p hp
    rw [coeff_trunc, coeff_trunc]
    split
    · next le =>
      rw [coeff_mul _ _ hp, coeff_mul _ _ hp]
      refine sum_congr rfl fun i hi ↦ sum_congr rfl fun j _ ↦ ?_
      have l := mem_range_succ_iff.mp hi
      rw [coeff_trunc, coeff_trunc]
      by_cases hi : i ≤ n ∧ p.1 - i ≤ n
      · rw [if_pos hi.1, if_pos hi.2]
      rw [h _ _ (by dsimp only; omega) (by dsimp only; omega)]
      split_ifs <;> first | simp | omega
    · rfl
  unfold normUpTo
  rw [eq]
  exact (normUpTo_le ..).trans (norm_mul_le ..)

/-- Every truncated norm is submultiplicative. -/
theorem normUpTo_mul_le (n : ℕ) (f g : Jet S A) :
    normUpTo n (f * g) ≤ normUpTo n f * normUpTo n g :=
  normUpTo_mul fun _ _ le lt ↦ by omega

/-- If both factors vanish at order zero, the product gains one order. -/
theorem normUpTo_mul_succ_le {f g : Jet S A} (hf : πₜ 0 f = 0) (hg : πₜ 0 g = 0)
    (n : ℕ) : normUpTo (n + 1) (f * g) ≤ normUpTo n f * normUpTo n g := by
  apply normUpTo_mul
  intro i j le lt
  have zero {x : Jet S A} (hx : πₜ 0 x = 0) (p : Idx) (hp : p.1 ≤ 0) : x.coeff p = 0 := by
    simpa only [coeff_trunc, if_pos hp, coeff_zero] using congrArg (fun z ↦ z.coeff p) hx
  rcases lt with lt | lt
  · rw [zero hg j (by omega), mul_zero]
  · rw [zero hf i (by omega), zero_mul]

/-- The scaled derivative raises the cutoff by one. -/
theorem trunc_d (n : ℕ) (f : Jet S A) :
    πₜ (n + 1) (dLinear (A := A) S f) = dLinear (A := A) S (πₜ n f) := by
  ext ⟨i,j⟩ hp
  cases i with
  | zero => simp [coeff_trunc, coeff_d_zero]
  | succ i =>
    rw [coeff_trunc, coeff_d _ hp, coeff_d _ hp, coeff_trunc]
    simp only [Nat.succ_le_succ_iff]
    split <;> simp

/-- The truncated norm is the sum of the first n + 1 rows of the weighted norm. -/
theorem normUpTo_eq_sum {n : ℕ} (hn : n < S.k + 1) (f : Jet S A) :
    normUpTo n f = ∑ m ∈ range (n + 1), (S.T₀ ^ m)⁻¹ *
      ((S.k + 1 : ℕ) * ‖f.coeff (m, 0)‖ + ∑ j ∈ Icc 1 (S.k + 1 - m),
        S.r ^ j * ‖f.coeff (m, j)‖) := by
  rw [normUpTo, norm_eq_sum, ← sum_subset (range_mono hn)]
  · exact sum_congr rfl fun m hm ↦ by simp [coeff_trunc, mem_range_succ_iff.mp hm]
  · intro m _ hm
    simp [coeff_trunc, mt mem_range_succ_iff.mpr hm]

end Jet

end ContinuousEvolutions
end
