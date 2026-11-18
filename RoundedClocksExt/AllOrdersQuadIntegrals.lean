/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersQuadDyson
public import RoundedClocksExt.AllOrdersLinearAll

/-!
# Target G2, second order: the cell integrals of the step in closed form

The entries of the second-order step (`AllOrdersQuadDyson`) are cell integrals of polynomials times exponentials.
Here they are evaluated:
* full-cell moments are derivatives of `S`: `∫_{-1/2}^{1/2} τ^k e^{iτx} dτ = (-i)^k S⁽ᵏ⁾(x)`;
* the partial cell integral `∫_{-1/2}^{σ} e^{ρz} dρ = (e^{σz} - e^{-z/2})/z` (`z ≠ 0`);
* the ordered two-point cell integral (the Dyson cross term with exponential generators),
  `∫_{-1/2}^{1/2} e^{σu} ∫_{-1/2}^{σ} e^{ρv} dρ dσ = (E(u+v) - e^{-v/2} E(u))/v` for `v ≠ 0`,
  with `E(z) = ∫_{-1/2}^{1/2} e^{σz} dσ`, so `E(ix) = S(x)`.
-/

@[expose] public section

open Complex Set Real MeasureTheory

noncomputable section

namespace RoundedClocksExt

/-- `E(z) = ∫_{-1/2}^{1/2} e^{σz} dσ`; at `z = ix` this is `S(x)` (`cellExp_I_mul`). -/
def cellExp (z : ℂ) : ℂ := ∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Complex.exp (σ * z)

theorem cellExp_I_mul (x : ℝ) : cellExp (I * x) = cellSinc x := by
  unfold cellExp cellSinc
  exact intervalIntegral.integral_congr fun τ _ ↦ by ring_nf

theorem cellExp_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    cellExp z = (Complex.exp (z / 2) - Complex.exp (-(z / 2))) / z := by
  have h : cellExp z = ∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Complex.exp (z * σ) := by
    unfold cellExp
    exact intervalIntegral.integral_congr fun τ _ ↦ by ring_nf
  rw [h, integral_exp_mul_complex hz]
  push_cast
  ring_nf

/-- Full-cell moments: `∫_{-1/2}^{1/2} τ^k e^{iτx} dτ = (-i)^k S⁽ᵏ⁾(x)`. -/
theorem cellMoment_exp_eq (k : ℕ) (x : ℝ) :
    ∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (τ : ℂ) ^ k * Complex.exp (I * τ * x)
      = (-I) ^ k * iteratedDeriv k cellSinc x := by
  rw [iteratedDeriv_cellSinc, cellSincD, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [← mul_assoc, ← mul_pow, show -I * (I * (τ : ℂ)) = τ by linear_combination (-(τ : ℂ)) * I_sq]

/-- The partial cell integral of an exponential: `∫_{-1/2}^{σ} e^{ρz} dρ = (e^{σz} - e^{-z/2})/z`. -/
theorem partialCell_exp {z : ℂ} (hz : z ≠ 0) (σ : ℝ) :
    ∫ ρ in (-1 / 2 : ℝ)..σ, Complex.exp (ρ * z) = (Complex.exp (σ * z) - Complex.exp (-(z / 2))) / z := by
  have h : ∫ ρ in (-1 / 2 : ℝ)..σ, Complex.exp (ρ * z) = ∫ ρ in (-1 / 2 : ℝ)..σ, Complex.exp (z * ρ) :=
    intervalIntegral.integral_congr fun τ _ ↦ by ring_nf
  rw [h, integral_exp_mul_complex hz]
  push_cast
  ring_nf

/-- The ordered two-point cell integral: for `v ≠ 0`,
`∫_{-1/2}^{1/2} e^{σu} ∫_{-1/2}^{σ} e^{ρv} dρ dσ = (E(u+v) - e^{-v/2} E(u))/v`. -/
theorem orderedCell_exp (u : ℂ) {v : ℂ} (hv : v ≠ 0) :
    ∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Complex.exp (σ * u) * ∫ ρ in (-1 / 2 : ℝ)..σ, Complex.exp (ρ * v)
      = (cellExp (u + v) - Complex.exp (-(v / 2)) * cellExp u) / v := by
  have h : ∀ σ : ℝ, Complex.exp (σ * u) * ∫ ρ in (-1 / 2 : ℝ)..σ, Complex.exp (ρ * v)
      = (Complex.exp (σ * (u + v)) - Complex.exp (-(v / 2)) * Complex.exp (σ * u)) / v := by
    intro σ
    rw [partialCell_exp hv, mul_div_assoc', mul_sub, ← Complex.exp_add, mul_add, mul_comm (Complex.exp _)]
  simp_rw [h]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
  · rfl
  · exact (by fun_prop : Continuous fun σ : ℝ ↦ Complex.exp (σ * (u + v))).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun σ : ℝ ↦
      Complex.exp (-(v / 2)) * Complex.exp (σ * u)).intervalIntegrable _ _

/-- The ordered two-point integral with imaginary exponents, in terms of `S`: for `y ≠ 0`,
`∫_{-1/2}^{1/2} e^{iσx} ∫_{-1/2}^{σ} e^{iρy} dρ dσ = (S(x+y) - e^{-iy/2} S(x))/(iy)`. This is the
cell-time factor of the walk `p → r → q` with `x = λ_p - λ_r`, `y = λ_r - λ_q`. -/
theorem orderedCell_sinc (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    ∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Complex.exp (I * σ * x) * ∫ ρ in (-1 / 2 : ℝ)..σ, Complex.exp (I * ρ * y)
      = (cellSinc (x + y) - Complex.exp (-(I * y / 2)) * cellSinc x) / (I * y) := by
  have hv : (I * y : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hy)
  have key := orderedCell_exp (I * x) hv
  rw [show I * (x : ℂ) + I * y = I * ((x + y : ℝ) : ℂ) by push_cast; ring, cellExp_I_mul, cellExp_I_mul,
    show -(I * (y : ℂ) / 2) = -(I * y / 2) by ring] at key
  rw [← key]
  refine intervalIntegral.integral_congr fun σ _ ↦ ?_
  congr 1
  · ring_nf
  · exact intervalIntegral.integral_congr fun ρ _ ↦ by ring_nf

/-- The partial cell integral of the constant: `∫_{-1/2}^{σ} 1 dρ = σ + 1/2` (the `z = 0` case of
`partialCell_exp`). -/
theorem partialCell_zero (σ : ℝ) :
    ∫ ρ in (-1 / 2 : ℝ)..σ, Complex.exp (ρ * (0 : ℂ)) = (σ : ℂ) + 1 / 2 := by
  simp only [mul_zero, Complex.exp_zero, intervalIntegral.integral_const, real_smul, mul_one]
  push_cast
  ring

/-- The ordered two-point integral with a diagonal intermediate step (`y = 0`):
`∫_{-1/2}^{1/2} e^{iσx} (σ + 1/2) dσ = -i S'(x) + S(x)/2`. -/
theorem orderedCell_sinc_zero (x : ℝ) :
    ∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Complex.exp (I * σ * x) * ∫ ρ in (-1 / 2 : ℝ)..σ, Complex.exp (I * ρ * (0 : ℝ))
      = -I * deriv cellSinc x + cellSinc x / 2 := by
  have h1 := cellMoment_exp_eq 1 x
  have h0 := cellMoment_exp_eq 0 x
  simp only [pow_one, iteratedDeriv_one, pow_zero, one_mul, iteratedDeriv_zero] at h1 h0
  have hp : ∀ σ : ℝ, Complex.exp (I * σ * x) * ∫ ρ in (-1 / 2 : ℝ)..σ, Complex.exp (I * ρ * (0 : ℝ))
      = (σ : ℂ) * Complex.exp (I * σ * x) + (1 / 2 : ℂ) * Complex.exp (I * σ * x) := by
    intro σ
    simp only [ofReal_zero, mul_zero, Complex.exp_zero, intervalIntegral.integral_const, real_smul, mul_one]
    push_cast
    ring
  simp_rw [hp]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, h1, h0]
  · ring
  · exact (by fun_prop : Continuous fun σ : ℝ ↦ (σ : ℂ) * Complex.exp (I * σ * x)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun σ : ℝ ↦
      (1 / 2 : ℂ) * Complex.exp (I * σ * x)).intervalIntegrable _ _

/-- Weighted full-cell moments of the exponential, `E_a(z) = ∫_{-1/2}^{1/2} σ^a e^{σz} dσ`
(so `E_0 = E`, and `E_a(ix) = (-i)^a S⁽ᵃ⁾(x)` by `cellMoment_exp_eq`). -/
def cellExpMoment (a : ℕ) (z : ℂ) : ℂ :=
  ∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (σ : ℂ) ^ a * Complex.exp (σ * z)

theorem cellExpMoment_zero (z : ℂ) : cellExpMoment 0 z = cellExp z := by
  simp [cellExpMoment, cellExp]

theorem cellExpMoment_I_mul (a : ℕ) (x : ℝ) :
    cellExpMoment a (I * x) = (-I) ^ a * iteratedDeriv a cellSinc x := by
  rw [← cellMoment_exp_eq]
  exact intervalIntegral.integral_congr fun τ _ ↦ by ring_nf

/-- The ordered two-point integral with a polynomial weight on the later time: for `v ≠ 0`,
`∫_{-1/2}^{1/2} σ^a e^{σu} ∫_{-1/2}^{σ} e^{ρv} dρ dσ = (E_a(u+v) - e^{-v/2} E_a(u))/v`. -/
theorem orderedCell_exp_weighted (a : ℕ) (u : ℂ) {v : ℂ} (hv : v ≠ 0) :
    ∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (σ : ℂ) ^ a * Complex.exp (σ * u) * ∫ ρ in (-1 / 2 : ℝ)..σ, Complex.exp (ρ * v)
      = (cellExpMoment a (u + v) - Complex.exp (-(v / 2)) * cellExpMoment a u) / v := by
  have h : ∀ σ : ℝ, (σ : ℂ) ^ a * Complex.exp (σ * u) * ∫ ρ in (-1 / 2 : ℝ)..σ, Complex.exp (ρ * v)
      = ((σ : ℂ) ^ a * Complex.exp (σ * (u + v))
          - Complex.exp (-(v / 2)) * ((σ : ℂ) ^ a * Complex.exp (σ * u))) / v := by
    intro σ
    rw [partialCell_exp hv, mul_add, Complex.exp_add]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
  · rfl
  · exact (by fun_prop : Continuous fun σ : ℝ ↦ (σ : ℂ) ^ a * Complex.exp (σ * (u + v))).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun σ : ℝ ↦
      Complex.exp (-(v / 2)) * ((σ : ℂ) ^ a * Complex.exp (σ * u))).intervalIntegrable _ _

/-- The partial cell integral with a linear weight on the earlier time: for `v ≠ 0`,
`∫_{-1/2}^{σ} ρ e^{ρv} dρ = (σ e^{σv} + e^{-v/2}/2)/v - (e^{σv} - e^{-v/2})/v²`. -/
theorem partialCell_exp_weighted_one {v : ℂ} (hv : v ≠ 0) (σ : ℝ) :
    ∫ ρ in (-1 / 2 : ℝ)..σ, (ρ : ℂ) * Complex.exp (ρ * v)
      = ((σ : ℂ) * Complex.exp (σ * v) + Complex.exp (-(v / 2)) / 2) / v
        - (Complex.exp (σ * v) - Complex.exp (-(v / 2))) / v ^ 2 := by
  have hd : ∀ ρ : ℝ, HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.exp (t * v) / v - Complex.exp (t * v) / v ^ 2)
      ((ρ : ℂ) * Complex.exp (ρ * v)) ρ := by
    intro ρ
    have he : HasDerivAt (fun t : ℝ ↦ Complex.exp (t * v)) (Complex.exp (ρ * v) * v) ρ := by
      have := ((hasDerivAt_id (ρ : ℂ)).mul_const v).cexp.comp_ofReal
      simpa using this
    have hl : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 ρ := hasDerivAt_id (ρ : ℂ) |>.comp_ofReal
    convert ((hl.mul he).div_const v).sub (he.div_const (v ^ 2)) using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ρ _ ↦ hd ρ)
    ((by fun_prop : Continuous fun ρ : ℝ ↦ (ρ : ℂ) * Complex.exp (ρ * v)).intervalIntegrable _ _)]
  have : ((-1 / 2 : ℝ) : ℂ) * v = -(v / 2) := by push_cast; ring
  rw [this]
  push_cast
  field_simp
  ring

/-- The ordered two-point integral with weight `σ^a` on the later time and `ρ` on the earlier one: for `v ≠ 0`,
`∫ σ^a e^{σu} ∫_{-1/2}^{σ} ρ e^{ρv} dρ dσ
  = (E_{a+1}(u+v) + e^{-v/2} E_a(u)/2)/v - (E_a(u+v) - e^{-v/2} E_a(u))/v²`. -/
theorem orderedCell_exp_weighted_one (a : ℕ) (u : ℂ) {v : ℂ} (hv : v ≠ 0) :
    ∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (σ : ℂ) ^ a * Complex.exp (σ * u) * ∫ ρ in (-1 / 2 : ℝ)..σ, (ρ : ℂ) * Complex.exp (ρ * v)
      = (cellExpMoment (a + 1) (u + v) + Complex.exp (-(v / 2)) * cellExpMoment a u / 2) / v
        - (cellExpMoment a (u + v) - Complex.exp (-(v / 2)) * cellExpMoment a u) / v ^ 2 := by
  have h : ∀ σ : ℝ, (σ : ℂ) ^ a * Complex.exp (σ * u) * ∫ ρ in (-1 / 2 : ℝ)..σ, (ρ : ℂ) * Complex.exp (ρ * v)
      = (1 / v) * ((σ : ℂ) ^ (a + 1) * Complex.exp (σ * (u + v)))
        + (Complex.exp (-(v / 2)) / (2 * v)) * ((σ : ℂ) ^ a * Complex.exp (σ * u))
        - (1 / v ^ 2) * ((σ : ℂ) ^ a * Complex.exp (σ * (u + v)))
        + (Complex.exp (-(v / 2)) / v ^ 2) * ((σ : ℂ) ^ a * Complex.exp (σ * u)) := by
    intro σ
    rw [partialCell_exp_weighted_one hv, mul_add, Complex.exp_add]
    field_simp
    ring
  simp_rw [h]
  have c1 : Continuous fun σ : ℝ ↦ (σ : ℂ) ^ (a + 1) * Complex.exp (σ * (u + v)) := by fun_prop
  have c2 : Continuous fun σ : ℝ ↦ (σ : ℂ) ^ a * Complex.exp (σ * u) := by fun_prop
  have c3 : Continuous fun σ : ℝ ↦ (σ : ℂ) ^ a * Complex.exp (σ * (u + v)) := by fun_prop
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  · have e1 : ∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (σ : ℂ) ^ (a + 1) * Complex.exp (σ * (u + v))
        = cellExpMoment (a + 1) (u + v) := rfl
    have e2 : ∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (σ : ℂ) ^ a * Complex.exp (σ * u) = cellExpMoment a u := rfl
    have e3 : ∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (σ : ℂ) ^ a * Complex.exp (σ * (u + v))
        = cellExpMoment a (u + v) := rfl
    rw [e1, e2, e3]
    field_simp
    ring
  all_goals first
    | exact ((continuous_const.mul c1).add (continuous_const.mul c2)).intervalIntegrable _ _
    | exact (((continuous_const.mul c1).add (continuous_const.mul c2)).sub
        (continuous_const.mul c3)).intervalIntegrable _ _
    | exact (continuous_const.mul c1).intervalIntegrable _ _
    | exact (continuous_const.mul c2).intervalIntegrable _ _
    | exact (continuous_const.mul c3).intervalIntegrable _ _

/-- The partial cell integral of the linear weight with no exponential (`v = 0`):
`∫_{-1/2}^{σ} ρ dρ = (σ² - 1/4)/2`. -/
theorem partialCell_weighted_one_zero (σ : ℝ) :
    ∫ ρ in (-1 / 2 : ℝ)..σ, (ρ : ℂ) = ((σ : ℂ) ^ 2 - 1 / 4) / 2 := by
  have hd : ∀ ρ : ℝ, HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2 / 2) (ρ : ℂ) ρ := by
    intro ρ
    have hl : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 ρ := hasDerivAt_id (ρ : ℂ) |>.comp_ofReal
    convert (hl.pow 2).div_const 2 using 1
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ρ _ ↦ hd ρ)
    (Complex.continuous_ofReal.intervalIntegrable _ _)]
  push_cast
  ring

/-- The ordered two-point integral with weight `σ^a` on the later time and `ρ` on the earlier one when the earlier
exponent vanishes (`v = 0`): `∫ σ^a e^{σu} ∫_{-1/2}^{σ} ρ dρ dσ = (E_{a+2}(u) - E_a(u)/4)/2`. -/
theorem orderedCell_weighted_one_zero (a : ℕ) (u : ℂ) :
    ∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (σ : ℂ) ^ a * Complex.exp (σ * u) * ∫ ρ in (-1 / 2 : ℝ)..σ, (ρ : ℂ)
      = (cellExpMoment (a + 2) u - cellExpMoment a u / 4) / 2 := by
  have h : ∀ σ : ℝ, (σ : ℂ) ^ a * Complex.exp (σ * u) * ∫ ρ in (-1 / 2 : ℝ)..σ, (ρ : ℂ)
      = (1 / 2) * ((σ : ℂ) ^ (a + 2) * Complex.exp (σ * u))
        - (1 / 8) * ((σ : ℂ) ^ a * Complex.exp (σ * u)) := by
    intro σ
    rw [partialCell_weighted_one_zero]
    ring
  simp_rw [h]
  have c1 : Continuous fun σ : ℝ ↦ (σ : ℂ) ^ (a + 2) * Complex.exp (σ * u) := by fun_prop
  have c2 : Continuous fun σ : ℝ ↦ (σ : ℂ) ^ a * Complex.exp (σ * u) := by fun_prop
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rotate_left
  · exact (continuous_const.mul c1).intervalIntegrable _ _
  · exact (continuous_const.mul c2).intervalIntegrable _ _
  have e1 : ∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (σ : ℂ) ^ (a + 2) * Complex.exp (σ * u)
      = cellExpMoment (a + 2) u := rfl
  have e2 : ∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (σ : ℂ) ^ a * Complex.exp (σ * u) = cellExpMoment a u := rfl
  rw [e1, e2]
  ring

end RoundedClocksExt
