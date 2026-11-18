/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersLinearGapDeriv

/-!
# Target G2: the second-order two-state kernels as a linear recursion

`linear-identity.tex`, Proposition `prop:twostate`, gives the second-order kernels `k_{a+b}[a, b](x)` through the
generating identity `E(x, X + Y) K(X, Y) = N(X, Y)` with
`N(X, Y) = E(x, Y) ∂ₓC(x, Y) − E(x, X) (C(x, X) − C(0, X)) / x`. Coefficientwise (coefficient of `XᵃYᵇ`):

`Σ_{a' ≤ a, b' ≤ b} E_{(a−a')+(b−b')}(x) · binom((a−a')+(b−b'), a−a') · k[a', b'] = N[a, b]`   (`IsQuadKernel`).

The term `a' = a, b' = b` carries the leading coefficient `E_0(x) = 2i sin(x/2)`; every other term has smaller total
order. So for `sin(x/2) ≠ 0` the identity is a linear recursion with the explicit step "divide by `2i sin(x/2)`"
(`quadKernel_eq_div`), it has at most one solution (`isQuadKernel_unique`), and on the axes the solution is the
two closed forms of the paper: `k[0, b] = ∂ₓc_b(x)` (an undifferentiated gap change shifts the gap) and
`k[a, 0] = −(c_a(x) − c_a(0))/x` (an undifferentiated coupling rotates the eigenframe) (`isQuadKernel_axes`).
-/

@[expose] public section

open scoped BigOperators Topology
open Complex Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

/-- Coefficient of `XᵃYᵇ` in `E(x, X + Y) K(X, Y)`. -/
def quadLHS (k : ℕ → ℕ → ℂ) (x : ℝ) (a b : ℕ) : ℂ :=
  ∑ a' ∈ Finset.range (a + 1), ∑ b' ∈ Finset.range (b + 1),
    cellStep ((a - a') + (b - b')) x * (((a - a') + (b - b')).choose (a - a') : ℂ) * k a' b'

/-- Coefficient of `XᵃYᵇ` in the numerator `E(x, Y) ∂ₓC(x, Y) − E(x, X)(C(x, X) − C(0, X))/x`. -/
def quadNum (x : ℝ) (a b : ℕ) : ℂ :=
  (if a = 0 then ∑ j ∈ Finset.range (b + 1), cellStep j x * deriv (linCoeff (b - j)) x else 0)
    - (if b = 0 then ∑ j ∈ Finset.range (a + 1),
        cellStep j x * ((linCoeff (a - j) x - linCoeff (a - j) 0) / x) else 0)

/-- `k` solves the coefficient identities of `prop:twostate` at gap `x`. -/
def IsQuadKernel (k : ℕ → ℕ → ℂ) (x : ℝ) : Prop := ∀ a b, quadLHS k x a b = quadNum x a b

/-- The terms of `quadLHS` of total order below `a + b`. -/
def quadRest (k : ℕ → ℕ → ℂ) (x : ℝ) (a b : ℕ) : ℂ :=
  (∑ a' ∈ Finset.range a, ∑ b' ∈ Finset.range (b + 1),
    cellStep ((a - a') + (b - b')) x * (((a - a') + (b - b')).choose (a - a') : ℂ) * k a' b')
    + ∑ b' ∈ Finset.range b, cellStep (b - b') x * k a b'

theorem quadLHS_eq_rest (k : ℕ → ℕ → ℂ) (x : ℝ) (a b : ℕ) :
    quadLHS k x a b = quadRest k x a b + cellStep 0 x * k a b := by
  unfold quadLHS quadRest
  rw [Finset.sum_range_succ, Finset.sum_range_succ (fun b' ↦ _ * _ * k a b'), add_assoc]
  congr 2
  · refine Finset.sum_congr rfl fun b' _ ↦ ?_
    simp
  · simp

theorem quadLHS_sub (k k' : ℕ → ℕ → ℂ) (x : ℝ) (a b : ℕ) :
    quadLHS (fun a b ↦ k a b - k' a b) x a b = quadLHS k x a b - quadLHS k' x a b := by
  simp only [quadLHS, mul_sub, Finset.sum_sub_distrib]

theorem two_I_sin_ne_zero {x : ℝ} (hsin : Real.sin (x / 2) ≠ 0) : (2 * I * (Real.sin (x / 2) : ℂ)) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (by exact_mod_cast hsin)

/-- **The explicit step.** A solution of the coefficient identities satisfies
`k[a, b] = (N[a, b] − (lower-order terms)) / (2i sin(x/2))`. -/
theorem quadKernel_eq_div {k : ℕ → ℕ → ℂ} {x : ℝ} (hk : IsQuadKernel k x) (hsin : Real.sin (x / 2) ≠ 0)
    (a b : ℕ) : k a b = (quadNum x a b - quadRest k x a b) / (2 * I * (Real.sin (x / 2) : ℂ)) := by
  rw [eq_div_iff (two_I_sin_ne_zero hsin), ← hk a b, quadLHS_eq_rest, cellStep_zero]
  ring

/-- **Uniqueness.** For `sin(x/2) ≠ 0` the coefficient identities have at most one solution. -/
theorem isQuadKernel_unique {k k' : ℕ → ℕ → ℂ} {x : ℝ} (hk : IsQuadKernel k x) (hk' : IsQuadKernel k' x)
    (hsin : Real.sin (x / 2) ≠ 0) (a b : ℕ) : k a b = k' a b := by
  set δ : ℕ → ℕ → ℂ := fun a b ↦ k a b - k' a b with hδ
  have h0 : ∀ a b, quadLHS δ x a b = 0 := fun a b ↦ by rw [hδ, quadLHS_sub, hk, hk', sub_self]
  suffices H : ∀ n, ∀ a b, a + b = n → δ a b = 0 from sub_eq_zero.mp (H _ a b rfl)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hab
    have hr : quadRest δ x a b = 0 := by
      unfold quadRest
      rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
      · intro b' hb'
        rw [ih (a + b') (by have := Finset.mem_range.mp hb'; omega) a b' rfl, mul_zero]
      · intro a' ha'
        refine Finset.sum_eq_zero fun b' hb' ↦ ?_
        rw [ih (a' + b') (by have := Finset.mem_range.mp ha'; have := Finset.mem_range.mp hb'; omega)
          a' b' rfl, mul_zero]
    have := h0 a b
    rw [quadLHS_eq_rest, hr, zero_add, cellStep_zero] at this
    exact (mul_eq_zero.mp this).resolve_left (two_I_sin_ne_zero hsin)

theorem deriv_linCoeff_zero {x : ℝ} (hx : cellSinc x ≠ 0) : deriv (linCoeff 0) x = 0 := by
  have hev : linCoeff 0 =ᶠ[𝓝 x] fun _ ↦ (1 : ℂ) := by
    filter_upwards [isOpen_cellSinc_ne.mem_nhds hx] with y hy
    simp [linCoeff, kappaHat, inv_mul_cancel₀ hy]
  rw [hev.deriv_eq, deriv_const]

/-- One-variable uniqueness: convolution with `(E_j(x))_j` is injective when `E_0(x) = 2i sin(x/2) ≠ 0`. -/
theorem cellStep_conv_unique {u v : ℕ → ℂ} {x : ℝ} (hsin : Real.sin (x / 2) ≠ 0)
    (h : ∀ n, ∑ j ∈ Finset.range (n + 1), cellStep j x * u (n - j) =
      ∑ j ∈ Finset.range (n + 1), cellStep j x * v (n - j)) (n : ℕ) : u n = v n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hn := h n
    rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun j ↦ cellStep j x * v (n - j))] at hn
    have hlow : ∑ j ∈ Finset.range n, cellStep (j + 1) x * u (n - (j + 1)) =
        ∑ j ∈ Finset.range n, cellStep (j + 1) x * v (n - (j + 1)) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [ih (n - (j + 1)) (by have := Finset.mem_range.mp hj; omega)]
    rw [hlow, add_left_cancel_iff, cellStep_zero] at hn
    exact mul_left_cancel₀ (two_I_sin_ne_zero hsin) hn

/-- **The axes.** If `k` solves the coefficient identities at a gap `x ≠ 0` with `sin(x/2) ≠ 0`, then
`k[0, b] = ∂ₓc_b(x)` (an undifferentiated gap change shifts the gap) and `k[a, 0] = −(c_a(x) − c_a(0))/x`
(an undifferentiated coupling rotates the eigenframe by the angle `δ₁₂/x`). -/
theorem isQuadKernel_axes {k : ℕ → ℕ → ℂ} {x : ℝ} (hk : IsQuadKernel k x) (hsin : Real.sin (x / 2) ≠ 0) :
    (∀ b, k 0 b = deriv (linCoeff b) x) ∧
      (∀ a, k a 0 = -((linCoeff a x - linCoeff a 0) / x)) := by
  have hS : cellSinc x ≠ 0 := by
    intro h0
    obtain ⟨m, -, hxm⟩ := (cellSinc_eq_zero_iff x).mp h0
    apply hsin
    rw [hxm, show 2 * Real.pi * (m : ℝ) / 2 = (m : ℝ) * Real.pi by ring]
    exact Real.sin_int_mul_pi m
  have hS0 : cellSinc 0 ≠ 0 := by rw [cellSinc_zero]; exact one_ne_zero
  have hc0 : linCoeff 0 x - linCoeff 0 0 = 0 := by
    rw [linCoeff_zero_of_ne hS, linCoeff_zero_of_ne hS0, sub_self]
  constructor
  · refine cellStep_conv_unique hsin (fun b ↦ ?_)
    have hb := hk 0 b
    simp only [quadLHS, quadNum, Finset.sum_range_one, Nat.sub_zero, zero_add, Nat.choose_zero_right,
      Nat.cast_one, mul_one, if_true] at hb
    rw [← Finset.sum_range_reflect] at hb
    have hrefl : ∑ j ∈ Finset.range (b + 1), cellStep (b - (b + 1 - 1 - j)) x * k 0 (b + 1 - 1 - j) =
        ∑ j ∈ Finset.range (b + 1), cellStep j x * k 0 (b - j) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have := Finset.mem_range.mp hj
        rw [show b - (b + 1 - 1 - j) = j by omega, show b + 1 - 1 - j = b - j by omega]
    rw [← hrefl, hb]
    split_ifs with h0
    · subst h0; simp [hc0]
    · rw [sub_zero]
  · refine cellStep_conv_unique hsin (fun a ↦ ?_)
    have ha := hk a 0
    simp only [quadLHS, quadNum, zero_add, Finset.sum_range_one, Nat.sub_self, add_zero,
      Nat.choose_self, Nat.cast_one, mul_one, if_true] at ha
    rw [← Finset.sum_range_reflect] at ha
    have hrefl : ∑ j ∈ Finset.range (a + 1), cellStep (a - (a + 1 - 1 - j)) x * k (a + 1 - 1 - j) 0 =
        ∑ j ∈ Finset.range (a + 1), cellStep j x * k (a - j) 0 :=
      Finset.sum_congr rfl fun j hj ↦ by
        have := Finset.mem_range.mp hj
        rw [show a - (a + 1 - 1 - j) = j by omega, show a + 1 - 1 - j = a - j by omega]
    rw [← hrefl, ha]
    split_ifs with h0
    · subst h0; simp [hc0, deriv_linCoeff_zero hS]
    · rw [zero_sub, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring

/-! ### Existence: the recursion has a solution

The explicit step defines a map `quadStep` on kernel tables; its `(a, b)` entry reads the table only at total order
below `a + b`. Iterating it from zero stabilises entrywise, and the stable table solves the coefficient identities. -/

/-- One application of the explicit step `k ↦ (N − (lower-order terms))/(2i sin(x/2))`. -/
def quadStep (x : ℝ) (k : ℕ → ℕ → ℂ) : ℕ → ℕ → ℂ :=
  fun a b ↦ (quadNum x a b - quadRest k x a b) / (2 * I * (Real.sin (x / 2) : ℂ))

/-- The table obtained from the explicit recursion: entry `(a, b)` after `a + b + 1` steps. -/
def quadKernelRec (x : ℝ) : ℕ → ℕ → ℂ := fun a b ↦ (quadStep x)^[a + b + 1] 0 a b

theorem quadRest_congr {k k' : ℕ → ℕ → ℂ} {x : ℝ} {a b : ℕ}
    (h : ∀ a' b', a' + b' < a + b → k a' b' = k' a' b') : quadRest k x a b = quadRest k' x a b := by
  unfold quadRest
  congr 1
  · refine Finset.sum_congr rfl fun a' ha' ↦ Finset.sum_congr rfl fun b' hb' ↦ ?_
    rw [h a' b' (by have := Finset.mem_range.mp ha'; have := Finset.mem_range.mp hb'; omega)]
  · refine Finset.sum_congr rfl fun b' hb' ↦ ?_
    rw [h a b' (by have := Finset.mem_range.mp hb'; omega)]

theorem quadStep_iterate_succ (x : ℝ) :
    ∀ m a b, a + b < m → (quadStep x)^[m + 1] 0 a b = (quadStep x)^[m] 0 a b := by
  intro m
  induction m with
  | zero => intro a b h; omega
  | succ m ih =>
    intro a b hab
    rw [Function.iterate_succ_apply' _ (m + 1), Function.iterate_succ_apply' _ m]
    exact congrArg (fun r ↦ (quadNum x a b - r) / (2 * I * (Real.sin (x / 2) : ℂ)))
      (quadRest_congr fun a' b' h ↦ by
        rw [← Function.iterate_succ_apply' (quadStep x) m]; exact ih a' b' (by omega))

theorem quadStep_iterate_eq (x : ℝ) (a b : ℕ) :
    ∀ m, a + b < m → (quadStep x)^[m] 0 a b = quadKernelRec x a b := by
  intro m hm
  obtain ⟨j, rfl⟩ : ∃ j, m = a + b + 1 + j := ⟨m - (a + b + 1), by omega⟩
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← add_assoc, quadStep_iterate_succ x _ a b (by omega), ih (by omega)]

theorem quadKernelRec_eq_step (x : ℝ) (a b : ℕ) : quadKernelRec x a b = quadStep x (quadKernelRec x) a b := by
  rw [quadKernelRec, Function.iterate_succ_apply']
  unfold quadStep
  congr 2
  exact quadRest_congr fun a' b' h ↦ quadStep_iterate_eq x a' b' _ h

/-- **Existence.** For `sin(x/2) ≠ 0` the table produced by the explicit recursion solves the coefficient
identities of `prop:twostate`. -/
theorem isQuadKernel_rec {x : ℝ} (hsin : Real.sin (x / 2) ≠ 0) : IsQuadKernel (quadKernelRec x) x := by
  intro a b
  rw [quadLHS_eq_rest, cellStep_zero, quadKernelRec_eq_step x a b]
  unfold quadStep
  rw [mul_div_cancel₀ _ (two_I_sin_ne_zero hsin)]
  ring

/-- **Exactly one solution.** For `sin(x/2) ≠ 0` the coefficient identities of `prop:twostate` have a unique
solution, the table of the explicit recursion. -/
theorem isQuadKernel_iff {k : ℕ → ℕ → ℂ} {x : ℝ} (hsin : Real.sin (x / 2) ≠ 0) :
    IsQuadKernel k x ↔ k = quadKernelRec x :=
  ⟨fun hk ↦ funext fun a ↦ funext fun b ↦ isQuadKernel_unique hk (isQuadKernel_rec hsin) hsin a b,
    fun h ↦ h ▸ isQuadKernel_rec hsin⟩

end RoundedClocksExt
