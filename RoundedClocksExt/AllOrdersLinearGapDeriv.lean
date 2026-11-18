/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersLinearResponseNA

/-!
# Target G2: the scalar identities behind the second-order kernels

`linear-identity.tex`, proof of Proposition `prop:twostate`, uses three scalar facts about the first-order
multipliers `c_n` (`linCoeff n`), with `C(x, ξ) = Σ c_n(x) ξⁿ` and `E(x, ξ) = Σ E_j(x) ξʲ` (`cellStep j`):

* `E(x, ξ) C(x, ξ) = E(x, 0) + S(x) ξ` (`cellStep_linCoeff`, previous file);
* at zero gap, `E(0, ξ) C(0, ξ) = ξ` (`cellStep_linCoeff_gap_zero`);
* its gap derivative, `E(x, ξ) ∂ₓC = S'(x) ξ + ∂ₓE(x, 0) − ∂ₓE(x, ξ) C(x, ξ)` coefficientwise
  (`cellStep_linCoeff_gapDeriv`), valid wherever `S(x) ≠ 0`. With `sin(x/2) ≠ 0` this is the explicit
  linear step for `∂ₓc_n = k_n[0, n]`, the kernel of an undifferentiated gap change.
-/

@[expose] public section

open scoped BigOperators Topology ContDiff
open Complex Set Real Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

theorem isOpen_cellSinc_ne : IsOpen {y : ℝ | cellSinc y ≠ 0} :=
  isOpen_ne_fun contDiff_cellSinc.continuous continuous_const

theorem differentiableAt_cellStep (j : ℕ) (x : ℝ) : DifferentiableAt ℝ (cellStep j) x := by
  have hc : Differentiable ℝ (fun y : ℝ ↦ (y : ℂ)) := ofRealCLM.differentiable
  unfold cellStep
  fun_prop

theorem differentiableAt_linCoeff_of_ne {x : ℝ} (hx : cellSinc x ≠ 0) (k : ℕ) :
    DifferentiableAt ℝ (linCoeff k) x := by
  have hV := isOpen_cellSinc_ne
  have hκ : ContDiffOn ℝ ∞ kappaHat {y : ℝ | cellSinc y ≠ 0} := fun y hy ↦
    (contDiffAt_kappaHat_of_ne hy).contDiffWithinAt
  have hlt : ((k : ℕ∞) : WithTop ℕ∞) < ∞ := WithTop.coe_lt_coe.2 (ENat.coe_lt_top k)
  have hD := ((hκ.differentiableOn_iteratedDerivWithin hlt hV.uniqueDiffOn) x hx).differentiableAt
    (hV.mem_nhds hx)
  have hEq : iteratedDerivWithin k kappaHat {y : ℝ | cellSinc y ≠ 0} =ᶠ[𝓝 x] iteratedDeriv k kappaHat := by
    filter_upwards [hV.mem_nhds hx] with y hy
    exact iteratedDerivWithin_of_isOpen hV hy
  have hk : DifferentiableAt ℝ (iteratedDeriv k kappaHat) x := hD.congr_of_eventuallyEq hEq.symm
  unfold linCoeff
  exact (hk.mul (contDiff_cellSinc.differentiable (by simp) x)).const_mul _

/-- **Zero gap: `E(0, ξ) C(0, ξ) = ξ`.** The commuting-case multipliers `c_n(0)` (coefficients of
`ξ / (e^{ξ/2} − e^{−ξ/2})`) satisfy `Σ_{j ≤ n} E_j(0) c_{n−j}(0) = δ_{n,1}`. -/
theorem cellStep_linCoeff_gap_zero (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), cellStep j 0 * linCoeff (n - j) 0 = if n = 1 then 1 else 0 := by
  have h0 : cellSinc 0 ≠ 0 := by rw [cellSinc_zero]; exact one_ne_zero
  rw [cellStep_linCoeff h0 n, cellStep_zero, cellSinc_zero]
  split_ifs <;> simp_all

/-- **The gap derivative of the generating identity** (`prop:twostate`, third identity of the proof). Where
`S(x) ≠ 0`, for every `n`:
`Σ_{j ≤ n} E_j(x) c'_{n−j}(x) = d/dx [δ_{n,0} E_0 + δ_{n,1} S](x) − Σ_{j ≤ n} E'_j(x) c_{n−j}(x)`,
i.e. `E(x, ξ) ∂ₓC = ∂ₓE(x, 0) + S'(x) ξ − ∂ₓE(x, ξ) C(x, ξ)`. -/
theorem cellStep_linCoeff_gapDeriv {x : ℝ} (hx : cellSinc x ≠ 0) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), cellStep j x * deriv (linCoeff (n - j)) x =
      deriv (fun y ↦ (if n = 0 then cellStep 0 y else 0) + (if n = 1 then cellSinc y else 0)) x
        - ∑ j ∈ Finset.range (n + 1), deriv (cellStep j) x * linCoeff (n - j) x := by
  have hL : HasDerivAt (fun y ↦ ∑ j ∈ Finset.range (n + 1), cellStep j y * linCoeff (n - j) y)
      (∑ j ∈ Finset.range (n + 1),
        (deriv (cellStep j) x * linCoeff (n - j) x + cellStep j x * deriv (linCoeff (n - j)) x)) x :=
    HasDerivAt.fun_sum fun j _ ↦
      (differentiableAt_cellStep j x).hasDerivAt.mul (differentiableAt_linCoeff_of_ne hx _).hasDerivAt
  have hev : (fun y ↦ (if n = 0 then cellStep 0 y else 0) + (if n = 1 then cellSinc y else 0)) =ᶠ[𝓝 x]
      fun y ↦ ∑ j ∈ Finset.range (n + 1), cellStep j y * linCoeff (n - j) y := by
    filter_upwards [isOpen_cellSinc_ne.mem_nhds hx] with y hy
    exact (cellStep_linCoeff hy n).symm
  rw [(hL.congr_of_eventuallyEq hev).deriv, Finset.sum_add_distrib]
  ring

end RoundedClocksExt
