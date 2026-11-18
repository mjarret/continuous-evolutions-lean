/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Lemma `first` of lz.tex (first-order reduction), algebraic core

`Z' = −YZ`, `Z(0) = 1`, `E(s) = ∫₀ˢ Y`, values in a complete normed `ℝ`-algebra (matrices with any algebra norm).
One integration by parts (`(EZ)' = YZ − EYZ`) gives the exact identity
`Z(1) − 1 + E(1) = E(1)(1 − Z(1)) − J`, `1 − Z(1) = E(1)Z(1) + J`, `J = ∫₀¹ E Y Z`,
so the first-order remainder is controlled by `‖E(1)‖` and the single bilinear integral `J`. This replaces the
paper's double integral `∫₀¹ Y(s)∫₀ˢ EYZ` by the product `E(1)(1 − Z(1))`: with `‖E(1)‖ ≤ a/√T`, `‖Z(1)‖ ≤ 1`
and `‖J‖ ≤ b(2 + log T)/T` (Lemma `bil`, entrywise) the remainder is `≤ (a² + (ab + b)(2 + log T))/T`.
-/

@[expose] public section

open Real MeasureTheory intervalIntegral Set

noncomputable section

namespace RoundedClocksExt.LZ

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- **Lemma `first` of lz.tex, exact identity.** If `Y` is continuous and `Z' = −YZ` on `[0,1]` with `Z(0) = 1`,
then with `E(s) = ∫₀ˢ Y` and `J = ∫₀¹ E Y Z`: `1 − Z(1) = E(1)Z(1) + J` and
`Z(1) − 1 + E(1) = E(1)(1 − Z(1)) − J`. -/
theorem first_order_identity {Y Z : ℝ → A} (hY : Continuous Y)
    (hZ : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt Z (-(Y s * Z s)) s) (hZ0 : Z 0 = 1) :
    1 - Z 1 = (∫ t in (0 : ℝ)..1, Y t) * Z 1
        + ∫ s in (0 : ℝ)..1, (∫ t in (0 : ℝ)..s, Y t) * (Y s * Z s) ∧
    Z 1 - 1 + (∫ t in (0 : ℝ)..1, Y t) = (∫ t in (0 : ℝ)..1, Y t) * (1 - Z 1)
        - ∫ s in (0 : ℝ)..1, (∫ t in (0 : ℝ)..s, Y t) * (Y s * Z s) := by
  set E : ℝ → A := fun s => ∫ t in (0 : ℝ)..s, Y t with hEdef
  have hE : ∀ s, HasDerivAt E (Y s) s := fun s => (hY.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hEc : Continuous E := continuous_iff_continuousAt.2 fun s => (hE s).continuousAt
  have hZc : ContinuousOn Z (uIcc (0 : ℝ) 1) := fun s hs => (hZ s hs).continuousAt.continuousWithinAt
  have hYZ : ContinuousOn (fun s => Y s * Z s) (uIcc (0 : ℝ) 1) := hY.continuousOn.mul hZc
  have hEYZ : ContinuousOn (fun s => E s * (Y s * Z s)) (uIcc (0 : ℝ) 1) := hEc.continuousOn.mul hYZ
  have h1 : ∫ s in (0 : ℝ)..1, (Y s * Z s + E s * -(Y s * Z s)) = E 1 * Z 1 - E 0 * Z 0 :=
    integral_eq_sub_of_hasDerivAt (fun s hs => (hE s).mul (hZ s hs))
      ((hYZ.add (hEc.continuousOn.mul hYZ.neg)).intervalIntegrable)
  have h2 : ∫ s in (0 : ℝ)..1, -(Y s * Z s) = Z 1 - Z 0 :=
    integral_eq_sub_of_hasDerivAt hZ hYZ.neg.intervalIntegrable
  have hE0 : E 0 = 0 := by simp [hEdef]
  simp only [mul_neg] at h1
  rw [integral_add hYZ.intervalIntegrable hEYZ.neg.intervalIntegrable, intervalIntegral.integral_neg, hE0, zero_mul,
    sub_zero] at h1
  rw [intervalIntegral.integral_neg, hZ0] at h2
  set I := ∫ s in (0 : ℝ)..1, Y s * Z s
  set J := ∫ s in (0 : ℝ)..1, E s * (Y s * Z s)
  have hI : 1 - Z 1 = E 1 * Z 1 + J := by
    have hZI : Z 1 = 1 - I := by rw [sub_eq_neg_add, h2]; abel
    rw [← h1, hZI]; abel
  refine ⟨hI, ?_⟩
  have : Z 1 - 1 + E 1 - (E 1 * (1 - Z 1) - J) = -((1 - Z 1) - (E 1 * Z 1 + J)) := by noncomm_ring
  rw [show (1 - Z 1) - (E 1 * Z 1 + J) = 0 from sub_eq_zero.mpr hI, neg_zero] at this
  exact sub_eq_zero.mp this

/-- **Lemma `first` of lz.tex, norm form.** Under the hypotheses of `first_order_identity`,
`‖Z(1) − 1 + E(1)‖ ≤ ‖E(1)‖(‖E(1)‖‖Z(1)‖ + ‖J‖) + ‖J‖`. -/
theorem norm_first_order_le {Y Z : ℝ → A} (hY : Continuous Y)
    (hZ : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt Z (-(Y s * Z s)) s) (hZ0 : Z 0 = 1) :
    ‖Z 1 - 1 + (∫ t in (0 : ℝ)..1, Y t)‖ ≤
      ‖∫ t in (0 : ℝ)..1, Y t‖ * (‖∫ t in (0 : ℝ)..1, Y t‖ * ‖Z 1‖
        + ‖∫ s in (0 : ℝ)..1, (∫ t in (0 : ℝ)..s, Y t) * (Y s * Z s)‖)
        + ‖∫ s in (0 : ℝ)..1, (∫ t in (0 : ℝ)..s, Y t) * (Y s * Z s)‖ := by
  obtain ⟨hI, hR⟩ := first_order_identity hY hZ hZ0
  rw [hR]
  refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [hI]; exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)

/-- **Lemma `first` of lz.tex, rate form.** If moreover `‖Z(1)‖ ≤ 1`, `‖E(1)‖ ≤ a/√T` (Lemma `prim`) and
`‖J‖ ≤ b(2 + log T)/T` (Lemma `bil`), with `T ≥ 1`, then
`‖Z(1) − 1 + E(1)‖ ≤ (a² + (ab + b)(2 + log T))/T`. -/
theorem norm_first_order_le_rate {Y Z : ℝ → A} {a b T : ℝ} (hT : 1 ≤ T) (ha : 0 ≤ a)
    (hY : Continuous Y) (hZ : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt Z (-(Y s * Z s)) s) (hZ0 : Z 0 = 1)
    (hZ1 : ‖Z 1‖ ≤ 1)
    (hE1 : ‖∫ t in (0 : ℝ)..1, Y t‖ ≤ a / √T)
    (hJ : ‖∫ s in (0 : ℝ)..1, (∫ t in (0 : ℝ)..s, Y t) * (Y s * Z s)‖ ≤ b * (2 + Real.log T) / T) :
    ‖Z 1 - 1 + (∫ t in (0 : ℝ)..1, Y t)‖ ≤ (a ^ 2 + (a * b + b) * (2 + Real.log T)) / T := by
  refine (norm_first_order_le hY hZ hZ0).trans ?_
  set e := ‖∫ t in (0 : ℝ)..1, Y t‖
  set j := ‖∫ s in (0 : ℝ)..1, (∫ t in (0 : ℝ)..s, Y t) * (Y s * Z s)‖
  have hT0 : 0 < T := by linarith
  have hsq : 0 < √T := Real.sqrt_pos.2 hT0
  have hs1 : 1 ≤ √T := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hT
  have hlog : 0 ≤ 2 + Real.log T := by have := Real.log_nonneg hT; linarith
  have he0 : 0 ≤ e := norm_nonneg _
  have hj0 : 0 ≤ j := norm_nonneg _
  have hZ1' : e * ‖Z 1‖ ≤ e := mul_le_of_le_one_right he0 hZ1
  have hea : e ≤ a := hE1.trans (div_le_self ha hs1)
  have hee : e * e ≤ a ^ 2 / T := by
    calc e * e ≤ (a / √T) * (a / √T) := mul_le_mul hE1 hE1 he0 (by positivity)
      _ = a ^ 2 / T := by rw [div_mul_div_comm, Real.mul_self_sqrt hT0.le, sq]
  have hej : e * j ≤ a * (b * (2 + Real.log T) / T) :=
    mul_le_mul hea hJ hj0 ha
  calc e * (e * ‖Z 1‖ + j) + j ≤ e * (e + j) + j := by gcongr
    _ = e * e + e * j + j := by ring
    _ ≤ a ^ 2 / T + a * (b * (2 + Real.log T) / T) + b * (2 + Real.log T) / T := by gcongr
    _ = (a ^ 2 + (a * b + b) * (2 + Real.log T)) / T := by field_simp; ring

end RoundedClocksExt.LZ
