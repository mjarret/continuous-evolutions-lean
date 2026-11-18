/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import UnitaryProducts.Killing.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Roots of `ad_H` and its functional calculus

A *resolution* of `H` is a family of orthogonal idempotents `P_p` summing to `1` with `H = Σ μ_p P_p`; eigenvalues
may repeat. In it, `ad_H` acts on the block `P_p X P_q` by the root `μ_p − μ_q`, and

  `f(ad_H) X = Σ_{p,q} f(μ_p − μ_q) P_p X P_q`.

This one definition replaces entrywise multipliers in an eigenbasis. Its laws: blocks sum to `X` (`sum_block`),
`f(ad_H) g(ad_H) = (fg)(ad_H)` (`fAd_fAd`), the identity function gives the commutator (`fAd_id`), on the commutant
`f(ad_H)` is `f(0)` (`fAd_of_commute`), only the values of `f` at the roots matter (`fAd_congr`), the result does not
depend on the resolution (`fAd_eq`), and conjugation by `e^{zH}` is `e^{z ad_H}` (`conj_exp_eq_fAd`). For the trace
form, `ad_H` is self-adjoint when `H` is Hermitian (`trace_star_ad`) and the commutant is orthogonal to the range
(`trace_star_mul_eq_zero`): phases and drift on one side, transitions on the other. By `killingForm_eq` the Killing
form differs from this trace form only by the scalars, which it cannot see.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Killing

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A resolution by orthogonal idempotents summing to `1`, with real weights (eigenvalues may repeat). It resolves the
matrix `R.H = Σ μ_p P_p`. -/
structure Resolution (n ι : Type*) [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] where
  μ : ι → ℝ
  P : ι → Matrix n n ℂ
  mul_P : ∀ p q, P p * P q = if p = q then P p else 0
  sum_P : ∑ p, P p = 1

namespace Resolution

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Resolution n ι)

/-- The resolved matrix `Σ μ_p P_p`. -/
def H : Matrix n n ℂ := ∑ p, (R.μ p : ℂ) • R.P p

theorem P_mul_self (p : ι) : R.P p * R.P p = R.P p := by simp [R.mul_P]

theorem P_mul_of_ne {p q : ι} (h : p ≠ q) : R.P p * R.P q = 0 := by simp [R.mul_P, h]

theorem P_mul_H (p : ι) : R.P p * R.H = (R.μ p : ℂ) • R.P p := by
  simp_rw [H, Finset.mul_sum, Matrix.mul_smul, R.mul_P, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]

theorem H_mul_P (p : ι) : R.H * R.P p = (R.μ p : ℂ) • R.P p := by
  simp_rw [H, Finset.sum_mul, Matrix.smul_mul, R.mul_P, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

theorem H_comm_P (p : ι) : R.H * R.P p = R.P p * R.H := by rw [H_mul_P, P_mul_H]

/-- The blocks of `X` add up to `X`. -/
theorem sum_block (X : Matrix n n ℂ) : ∑ p, ∑ q, R.P p * X * R.P q = X := by
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, R.sum_P, Matrix.one_mul, Matrix.mul_one]

/-- `ad_H` acts on the block `P_p X P_q` by the root `μ_p − μ_q`. -/
theorem ad_block (X : Matrix n n ℂ) (p q : ι) :
    R.H * (R.P p * X * R.P q) - R.P p * X * R.P q * R.H = ((R.μ p - R.μ q : ℝ) : ℂ) • (R.P p * X * R.P q) := by
  rw [show R.H * (R.P p * X * R.P q) = R.H * R.P p * X * R.P q by simp only [Matrix.mul_assoc],
    show R.P p * X * R.P q * R.H = R.P p * X * (R.P q * R.H) by simp only [Matrix.mul_assoc], R.H_mul_P, R.P_mul_H]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Complex.ofReal_sub, sub_smul]

/-- `f(ad_H) X = Σ_{p,q} f(μ_p − μ_q) P_p X P_q`. -/
def fAd (f : ℝ → ℂ) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ p, ∑ q, f (R.μ p - R.μ q) • (R.P p * X * R.P q)

theorem block_fAd (f : ℝ → ℂ) (X : Matrix n n ℂ) (p q : ι) :
    R.P p * R.fAd f X * R.P q = f (R.μ p - R.μ q) • (R.P p * X * R.P q) := by
  have e : ∀ r s, R.P p * (R.P r * X * R.P s) * R.P q =
      if p = r then (if s = q then R.P p * X * R.P q else 0) else 0 := fun r s ↦ by
    by_cases hr : p = r
    · subst hr
      by_cases hs : s = q
      · subst hs; simp only [if_true, Matrix.mul_assoc, R.P_mul_self]; rw [← Matrix.mul_assoc, R.P_mul_self]
      · simp only [if_true, hs, if_false, Matrix.mul_assoc, R.P_mul_of_ne hs, Matrix.mul_zero]
    · simp only [hr, if_false, ← Matrix.mul_assoc, R.P_mul_of_ne hr, Matrix.zero_mul]
  simp only [fAd, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
  rw [Finset.sum_eq_single p (fun r _ hr ↦ by simp [Ne.symm hr]) (by simp),
    Finset.sum_eq_single q (fun r _ hr ↦ by simp [hr]) (by simp)]
  simp

/-- `f(ad_H) g(ad_H) = (fg)(ad_H)`. -/
theorem fAd_fAd (f g : ℝ → ℂ) (X : Matrix n n ℂ) : R.fAd f (R.fAd g X) = R.fAd (f * g) X := by
  simp only [fAd]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← fAd, R.block_fAd, smul_smul, Pi.mul_apply]

/-- The constant `1` gives the identity. -/
theorem fAd_one (X : Matrix n n ℂ) : R.fAd 1 X = X := by simp [fAd, R.sum_block]

/-- The identity function gives the commutator: `id(ad_H) X = HX − XH`. -/
theorem fAd_id (X : Matrix n n ℂ) : R.fAd (fun x ↦ (x : ℂ)) X = R.H * X - X * R.H := by
  conv_rhs => rw [← R.sum_block X]
  simp only [fAd, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Matrix.mul_assoc]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← R.ad_block X p q]; simp only [Matrix.mul_assoc]

/-- A block of a commutator with `H`: `P_p [H, X] P_q = (μ_p − μ_q) P_p X P_q`. -/
theorem block_ad (X : Matrix n n ℂ) (p q : ι) :
    R.P p * (R.H * X - X * R.H) * R.P q = ((R.μ p - R.μ q : ℝ) : ℂ) • (R.P p * X * R.P q) := by
  rw [← R.fAd_id, R.block_fAd]

/-- The blocks of a commutator with `P_p`: `P_q [P_p, A] P_r = (δ_{qp} − δ_{pr}) P_q A P_r`. -/
theorem block_comm_P (A : Matrix n n ℂ) (p q r : ι) :
    R.P q * (R.P p * A - A * R.P p) * R.P r =
      (if q = p then R.P q * A * R.P r else 0) - (if p = r then R.P q * A * R.P r else 0) := by
  rw [Matrix.mul_sub, Matrix.sub_mul, show R.P q * (R.P p * A) * R.P r = R.P q * R.P p * A * R.P r by
    simp only [Matrix.mul_assoc], show R.P q * (A * R.P p) * R.P r = R.P q * A * (R.P p * R.P r) by
    simp only [Matrix.mul_assoc], R.mul_P, R.mul_P]
  split_ifs <;> subst_vars <;> simp

/-- Blocks between different eigenvalues of a matrix commuting with `H` vanish. -/
theorem block_eq_zero_of_commute {X : Matrix n n ℂ} (hX : R.H * X = X * R.H) {p q : ι} (h : R.μ p ≠ R.μ q) :
    R.P p * X * R.P q = 0 := by
  have hc : R.H * (R.P p * X * R.P q) - R.P p * X * R.P q * R.H = 0 := by
    rw [show R.H * (R.P p * X * R.P q) = R.P p * (R.H * X) * R.P q by
        simp only [← Matrix.mul_assoc, R.H_comm_P],
      show R.P p * X * R.P q * R.H = R.P p * (X * R.H) * R.P q by
        simp only [Matrix.mul_assoc, ← R.H_comm_P], hX, sub_self]
  rw [R.ad_block] at hc
  exact (smul_eq_zero.mp hc).resolve_left (by exact_mod_cast sub_ne_zero.mpr h)

/-- Only the values of `f` at the roots carried by `X` matter. -/
theorem fAd_congr {f g : ℝ → ℂ} {X : Matrix n n ℂ}
    (h : ∀ p q, R.P p * X * R.P q ≠ 0 → f (R.μ p - R.μ q) = g (R.μ p - R.μ q)) : R.fAd f X = R.fAd g X := by
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hb : R.P p * X * R.P q = 0
  · simp [hb]
  · rw [h p q hb]

/-- On the commutant, `f(ad_H)` is multiplication by `f(0)`. -/
theorem fAd_of_commute (f : ℝ → ℂ) {X : Matrix n n ℂ} (hX : R.H * X = X * R.H) : R.fAd f X = f 0 • X := by
  rw [R.fAd_congr (g := fun _ ↦ f 0) fun p q hb ↦ ?_]
  · simp [fAd, ← Finset.smul_sum, R.sum_block]
  · by_contra hne
    exact hb (R.block_eq_zero_of_commute hX fun he ↦ hne (by rw [he, sub_self]))

/-! ## Independence of the resolution -/

theorem P_mul_P_eq_zero {κ : Type*} [Fintype κ] [DecidableEq κ] (R' : Resolution n κ) (h : R.H = R'.H) {p : ι}
    {r : κ} (hpr : R.μ p ≠ R'.μ r) : R.P p * R'.P r = 0 := by
  have e : (R.μ p : ℂ) • (R.P p * R'.P r) = (R'.μ r : ℂ) • (R.P p * R'.P r) := by
    rw [← Matrix.smul_mul, ← R.P_mul_H, h, Matrix.mul_assoc, R'.H_mul_P, Matrix.mul_smul]
  rw [← sub_eq_zero, ← sub_smul] at e
  exact (smul_eq_zero.mp e).resolve_left (by exact_mod_cast sub_ne_zero.mpr hpr)

omit [DecidableEq ι] in
theorem sum4_swap {κ M : Type*} [Fintype κ] [AddCommMonoid M] (g : ι → ι → κ → κ → M) :
    ∑ p, ∑ q, ∑ r, ∑ s, g p q r s = ∑ r, ∑ s, ∑ p, ∑ q, g p q r s :=
  calc _ = ∑ p, ∑ r, ∑ q, ∑ s, g p q r s := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ r, ∑ p, ∑ q, ∑ s, g p q r s := Finset.sum_comm
    _ = ∑ r, ∑ p, ∑ s, ∑ q, g p q r s :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- **`f(ad_H)` does not depend on the resolution of `H`.** -/
theorem fAd_eq {κ : Type*} [Fintype κ] [DecidableEq κ] (R' : Resolution n κ) (h : R.H = R'.H) (f : ℝ → ℂ)
    (X : Matrix n n ℂ) : R.fAd f X = R'.fAd f X := by
  have hQP : ∀ p r, R.μ p ≠ R'.μ r → R'.P r * R.P p = 0 := fun p r hpr ↦ by
    have := R'.P_mul_P_eq_zero R h.symm (Ne.symm hpr); exact this
  calc R.fAd f X
      = ∑ p, ∑ q, ∑ r, ∑ s, f (R.μ p - R.μ q) • (R.P p * (R'.P r * X * R'.P s) * R.P q) := by
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        conv_lhs => rw [← R'.sum_block X]
        simp only [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    _ = ∑ p, ∑ q, ∑ r, ∑ s, f (R'.μ r - R'.μ s) • (R.P p * (R'.P r * X * R'.P s) * R.P q) := by
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦
          Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases hpr : R.μ p = R'.μ r
        · by_cases hqs : R.μ q = R'.μ s
          · rw [hpr, hqs]
          · rw [show R.P p * (R'.P r * X * R'.P s) * R.P q = R.P p * (R'.P r * X) * (R'.P s * R.P q) by
              simp only [Matrix.mul_assoc], hQP q s hqs]
            simp
        · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, R.P_mul_P_eq_zero R' h hpr]
          simp
    _ = ∑ r, ∑ s, ∑ p, ∑ q, f (R'.μ r - R'.μ s) • (R.P p * (R'.P r * X * R'.P s) * R.P q) := sum4_swap _
    _ = R'.fAd f X := by
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← R.sum_block (f (R'.μ r - R'.μ s) • (R'.P r * X * R'.P s))]
        simp only [Matrix.mul_smul, Matrix.smul_mul]

/-! ## Conjugation by `e^{zH}` -/

/-- `c ↦ Σ c_p P_p`, a continuous ring homomorphism. -/
def spec : (ι → ℂ) →+* Matrix n n ℂ where
  toFun c := ∑ p, c p • R.P p
  map_one' := by simp [R.sum_P]
  map_mul' a b := by
    simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, R.mul_P, smul_ite, smul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.mul_apply, smul_smul]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
  map_zero' := by simp
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]

theorem continuous_spec : Continuous R.spec :=
  continuous_finset_sum _ fun p _ ↦ (continuous_apply p).smul continuous_const

/-- `e^{zH} = Σ e^{zμ_p} P_p`. -/
theorem exp_smul_H (z : ℂ) : NormedSpace.exp (z • R.H) = ∑ p, Complex.exp (z * R.μ p) • R.P p := by
  have e : z • R.H = R.spec (fun p ↦ z * R.μ p) := by
    simp only [spec, H, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Finset.smul_sum, smul_smul]
  rw [e, ← NormedSpace.map_exp R.spec R.continuous_spec, Pi.exp_def]
  simp [spec, Complex.exp_eq_exp_ℂ]

/-- **`Ad e^{zH} = e^{z ad_H}`**: `e^{zH} X e^{-zH} = Σ e^{z(μ_p − μ_q)} P_p X P_q`. -/
theorem conj_exp_eq_fAd (z : ℂ) (X : Matrix n n ℂ) :
    NormedSpace.exp (z • R.H) * X * NormedSpace.exp ((-z) • R.H) = R.fAd (fun x ↦ Complex.exp (z * x)) X := by
  rw [R.exp_smul_H, R.exp_smul_H, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.exp_add]
  congr 2; push_cast; ring

/-! ## Linearity and powers -/

theorem fAd_add (f : ℝ → ℂ) (X Y : Matrix n n ℂ) : R.fAd f (X + Y) = R.fAd f X + R.fAd f Y := by
  simp only [fAd, Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]

theorem fAd_smul (f : ℝ → ℂ) (c : ℂ) (X : Matrix n n ℂ) : R.fAd f (c • X) = c • R.fAd f X := by
  simp only [fAd, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, smul_comm c]

theorem fAd_add_fun (f g : ℝ → ℂ) (X : Matrix n n ℂ) : R.fAd (f + g) X = R.fAd f X + R.fAd g X := by
  simp only [fAd, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem fAd_smul_fun (c : ℂ) (f : ℝ → ℂ) (X : Matrix n n ℂ) : R.fAd (c • f) X = c • R.fAd f X := by
  simp only [fAd, Pi.smul_apply, smul_eq_mul, ← smul_smul, Finset.smul_sum]

/-- `f(ad_H)` as a linear map. -/
def fAdL (f : ℝ → ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun := R.fAd f
  map_add' := R.fAd_add f
  map_smul' := R.fAd_smul f

/-- `x^k(ad_H) = ad_H^k`. -/
theorem fAd_pow (k : ℕ) (X : Matrix n n ℂ) :
    R.fAd (fun x ↦ (x : ℂ) ^ k) X = (fun Y ↦ R.H * Y - Y * R.H)^[k] X := by
  induction k generalizing X with
  | zero => simpa using R.fAd_one X
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih, ← R.fAd_id, R.fAd_fAd]
    congr 1; funext x; simp [pow_succ, mul_comm]

/-- `f ↦ f(ad_H) X` commutes with finite sums. -/
theorem fAd_sum_fun {κ : Type*} (S : Finset κ) (f : κ → ℝ → ℂ) (X : Matrix n n ℂ) :
    R.fAd (∑ i ∈ S, f i) X = ∑ i ∈ S, R.fAd (f i) X :=
  map_sum (AddMonoidHom.mk' (R.fAd · X) fun f g ↦ R.fAd_add_fun f g X) f S

/-- `∫ f_σ(ad_H) X dσ = (∫ f_σ dσ)(ad_H) X`. -/
theorem integral_fAd {F : ℝ → ℝ → ℂ} (hF : ∀ x, Continuous fun σ ↦ F σ x) (a b : ℝ) (X : Matrix n n ℂ) :
    ∫ σ in a..b, R.fAd (F σ) X = R.fAd (fun x ↦ ∫ σ in a..b, F σ x) X := by
  simp only [fAd]
  rw [intervalIntegral.integral_finset_sum fun p _ ↦
    (continuous_finset_sum _ fun q _ ↦ (hF _).smul continuous_const).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [intervalIntegral.integral_finset_sum fun q _ ↦ ((hF _).smul continuous_const).intervalIntegrable _ _]
  exact Finset.sum_congr rfl fun q _ ↦ intervalIntegral.integral_smul_const _ _

/-- Rescaling the weights: `a μ_p` with the same idempotents resolves `a R.H`. -/
def scale (a : ℝ) : Resolution n ι := { R with μ := fun p ↦ a * R.μ p }

theorem scale_H (a : ℝ) : (R.scale a).H = (a : ℂ) • R.H := by
  simp only [H, scale, Finset.smul_sum, smul_smul, Complex.ofReal_mul]

end Resolution

/-! ## The resolution of a unitary eigenbasis -/

theorem sum_single_diag_one : ∑ p : n, (single p p 1 : Matrix n n ℂ) = 1 := by
  ext i j; by_cases h : i = j
  · subst h; simp [Matrix.sum_apply, single_apply]
  · simp [Matrix.sum_apply, single_apply, h, one_apply_ne h]

/-- Conjugating back from a unitary basis. -/
theorem star_mul_conj_mul {U : Matrix n n ℂ} (hUU : star U * U = 1) (M : Matrix n n ℂ) :
    star U * (U * M * star U) * U = M := by
  simp only [Matrix.mul_assoc, hUU, Matrix.mul_one]; rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]

/-- The rank-one projections `P_p = U E_pp U⋆` of a unitary `U`, with weights `e`, resolve `U diag(e) U⋆`. -/
def Resolution.ofUnitary {U : Matrix n n ℂ} (hUU : star U * U = 1) (hUU' : U * star U = 1) (e : n → ℝ) :
    Resolution n n where
  μ := e
  P p := U * single p p 1 * star U
  mul_P p q := by
    rw [show U * single p p 1 * star U * (U * single q q 1 * star U) = U * (single p p 1 * single q q 1) * star U by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (star U) U, hUU, Matrix.one_mul]]
    by_cases h : p = q
    · subst h; simp [single_mul_single_same]
    · simp [single_mul_single_of_ne (1 : ℂ) p p q h, h]
  sum_P := by rw [← Finset.sum_mul, ← Finset.mul_sum, sum_single_diag_one, Matrix.mul_one, hUU']

namespace Resolution

variable {U : Matrix n n ℂ} (hUU : star U * U = 1) (hUU' : U * star U = 1) (e : n → ℝ)

@[simp] theorem ofUnitary_μ : (ofUnitary hUU hUU' e).μ = e := rfl

@[simp] theorem ofUnitary_P (p : n) : (ofUnitary hUU hUU' e).P p = U * single p p 1 * star U := rfl

theorem ofUnitary_H {A : Matrix n n ℂ} (hA : A = U * diagonal (fun i ↦ (e i : ℂ)) * star U) :
    (ofUnitary hUU hUU' e).H = A := by
  rw [hA, H, ← sum_single_eq_diagonal, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [ofUnitary_μ, ofUnitary_P, ← Matrix.smul_mul, ← Matrix.mul_smul, smul_single, smul_eq_mul, mul_one]

/-- `f(ad_H)` in the eigenbasis: the `(p, q)` entry of `U⋆ Y U` is multiplied by `f(e_p − e_q)`. -/
theorem ofUnitary_fAd (f : ℝ → ℂ) (Y : Matrix n n ℂ) :
    (ofUnitary hUU hUU' e).fAd f Y = U * Matrix.of (fun p q ↦ f (e p - e q) * (star U * Y * U) p q) * star U := by
  have h : ∀ p q, f (e p - e q) • (U * single p p 1 * star U * Y * (U * single q q 1 * star U)) =
      U * single p q (f (e p - e q) * (star U * Y * U) p q) * star U := fun p q ↦ by
    have h := single_mul_mul_single p p q q (1 : ℂ) (star U * Y * U) 1
    rw [one_mul, mul_one] at h
    rw [show single p q (f (e p - e q) * (star U * Y * U) p q) = f (e p - e q) • single p q ((star U * Y * U) p q) by
      rw [smul_single, smul_eq_mul], ← h, Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
  conv_rhs => rw [matrix_eq_sum_single (Matrix.of _)]
  simp only [Matrix.of_apply, Finset.mul_sum, Finset.sum_mul, ← h]
  rfl

theorem ofUnitary_fAd_entry (f : ℝ → ℂ) (Y : Matrix n n ℂ) (p q : n) :
    (star U * (ofUnitary hUU hUU' e).fAd f Y * U) p q = f (e p - e q) * (star U * Y * U) p q := by
  rw [ofUnitary_fAd, star_mul_conj_mul hUU, Matrix.of_apply]

end Resolution

/-- The rank-one eigenprojections `u_p u_p⋆` of a Hermitian matrix resolve it. -/
def Resolution.ofHermitian {A : Matrix n n ℂ} (hA : A.IsHermitian) : Resolution n n :=
  ofUnitary (U := hA.eigenvectorUnitary) (Unitary.coe_star_mul_self _) (Unitary.coe_mul_star_self _) hA.eigenvalues

@[simp] theorem Resolution.ofHermitian_μ {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (Resolution.ofHermitian hA).μ = hA.eigenvalues := rfl

@[simp] theorem Resolution.ofHermitian_P {A : Matrix n n ℂ} (hA : A.IsHermitian) (p : n) :
    (Resolution.ofHermitian hA).P p =
      (hA.eigenvectorUnitary : Matrix n n ℂ) * single p p 1 * star (hA.eigenvectorUnitary : Matrix n n ℂ) := rfl

theorem Resolution.ofHermitian_H {A : Matrix n n ℂ} (hA : A.IsHermitian) : (Resolution.ofHermitian hA).H = A := by
  refine ofUnitary_H _ _ _ ?_
  conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rfl

/-! ## The trace form -/

omit [DecidableEq n] in
/-- `ad_H` is self-adjoint for the trace form `⟨X, Y⟩ = tr(Xᴴ Y)` when `H` is Hermitian. -/
theorem trace_star_ad {H : Matrix n n ℂ} (hH : H.IsHermitian) (X Y : Matrix n n ℂ) :
    trace (star (H * X - X * H) * Y) = trace (star X * (H * Y - Y * H)) := by
  have hs : star H = H := hH
  rw [star_sub, Matrix.star_mul, Matrix.star_mul, hs, Matrix.sub_mul, Matrix.mul_sub, trace_sub, trace_sub,
    Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm H (star X * Y), Matrix.mul_assoc]

omit [DecidableEq n] in
/-- The commutant of a Hermitian `H` is orthogonal to the range of `ad_H` for the trace form. -/
theorem trace_star_mul_eq_zero {H Z : Matrix n n ℂ} (hH : H.IsHermitian) (hZ : H * Z = Z * H) (X : Matrix n n ℂ) :
    trace (star Z * (H * X - X * H)) = 0 := by
  have hs : star H = H := hH
  have hZ' : star Z * H = H * star Z := by
    conv_lhs => rw [← hs]
    rw [← Matrix.star_mul, hZ, Matrix.star_mul, hs]
  rw [Matrix.mul_sub, trace_sub, ← Matrix.mul_assoc, hZ', Matrix.mul_assoc, ← Matrix.mul_assoc (star Z),
    trace_mul_comm H, sub_self]

end Killing
