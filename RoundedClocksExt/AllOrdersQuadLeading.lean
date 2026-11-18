/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersQuadGap
public import RoundedClocksExt.AllOrdersLinearResponseNA

/-!
# Target G2, second order: the perturbation of the leading operator of the linear identity

The coefficient form of the linear identity applies the operators
`E_j(A) Y = ((1/2)^j e^{iA/2} Y − (−1/2)^j e^{−iA/2} Y) / j!` (`A = [H, ·]`, `e^{iσA} Y = conjH H Y σ`) to the
jets of the corrections. Perturbing `H₀ = diag(λ)` to first order, these operators change by the two mechanisms of
the numerator of linear-identity.tex prop:twostate:

* change of the gap (`H₀ + δ diag(μ)`): the `(p, q)` entry is multiplied by `(μ_p − μ_q) ∂ₓE_j(x)`;
* turning of the eigenframe (`H₀ + δX`, diagonal input `diag(y)`): `x` times the `(p, q)` entry is
  `X_{pq}(y_q − y_p)(E_j(x) − E_j(0))`, the divided difference of the symbol.

Here `x = λ_p − λ_q`. These are the two first-order terms of the left side of the identity when it is
differentiated in the perturbation (the paper proof of prop:twostate).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **Gap change, pointwise in the cell time:**
`(∂_δ e^{iσ ad_{diag(λ+δμ)}} Y|₀)_{pq} = iσ(μ_p − μ_q) e^{iσ(λ_p−λ_q)} Y_{pq}`. -/
theorem hasDerivAt_conjH_gap_apply (lam mu : Fin d → ℝ) (Y : 𝕄) (σ : ℝ) (p q : Fin d) :
    HasDerivAt (fun δ : ℝ ↦ conjH ((diagonal fun p ↦ (lam p : ℂ)) + δ • (diagonal fun p ↦ (mu p : ℂ))) Y σ p q)
      (I * σ * ((mu p - mu q : ℝ) : ℂ) * Complex.exp (I * σ * ((lam p - lam q : ℝ) : ℂ)) * Y p q) 0 := by
  have hfun : (fun δ : ℝ ↦ conjH ((diagonal fun p ↦ (lam p : ℂ)) + δ • (diagonal fun p ↦ (mu p : ℂ))) Y σ p q) =
      fun δ : ℝ ↦ Complex.exp (I * σ * (((lam p - lam q : ℝ) : ℂ) + (δ : ℂ) * ((mu p - mu q : ℝ) : ℂ))) * Y p q := by
    funext δ
    rw [diagonal_add_smul_diagonal, conjH_diagonal_apply, mul_comm (Complex.exp _) (Y p q), mul_assoc,
      ← Complex.exp_add, mul_comm (Y p q)]
    congr 2
    push_cast
    ring
  rw [hfun]
  have hlin : HasDerivAt (fun δ : ℝ ↦ I * σ * (((lam p - lam q : ℝ) : ℂ) + (δ : ℂ) * ((mu p - mu q : ℝ) : ℂ)))
      (I * σ * ((mu p - mu q : ℝ) : ℂ)) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const ((mu p - mu q : ℝ) : ℂ)).const_add
      ((lam p - lam q : ℝ) : ℂ)
    simpa using h1.const_mul (I * σ)
  have hE := (hlin.cexp).mul_const (Y p q)
  convert hE using 1
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  ring

/-- **Frame turning, pointwise in the cell time:** for `H₀ = diag(λ)`, a coupling direction `X`, a diagonal
input `diag(y)` and `x = λ_p − λ_q`,
`x (∂_δ e^{iσ ad_{H₀+δX}} diag(y)|₀)_{pq} = X_{pq}(y_q − y_p)(e^{iσx} − 1)`. -/
theorem deriv_conjH_frame_apply [NeZero d] (lam : Fin d → ℝ) (X : 𝕄) (y : Fin d → ℂ) (σ : ℝ) (p q : Fin d) :
    ((lam p - lam q : ℝ) : ℂ) * deriv (fun δ : ℝ ↦ conjH ((diagonal fun p ↦ (lam p : ℂ)) + δ • X) (diagonal y) σ) 0 p q =
      X p q * (y q - y p) * (Complex.exp (I * σ * ((lam p - lam q : ℝ) : ℂ)) - 1) := by
  set x : ℝ := lam p - lam q
  rw [deriv_conjH_line_diagonal_apply]
  simp only [Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have key := cellSinc_mul_exp_half σ x
  have hneg : cellSinc (-σ * x) = cellSinc (σ * x) := by
    rw [show -σ * x = -(σ * x) by ring]
    rcases eq_or_ne (σ * x) 0 with h0 | h0
    · rw [h0, neg_zero]
    · rw [cellSinc_of_ne_zero (neg_ne_zero.mpr h0), cellSinc_of_ne_zero h0]
      push_cast
      rw [neg_div, Complex.sin_neg]
      ring
  try rw [show -σ * (lam p - lam q) = -σ * x from rfl]
  rw [hneg]
  have e1 : Complex.exp (-I * ((-σ * (lam p + lam q) / 2 : ℝ) : ℂ)) * Complex.exp (-I * ((σ * lam q : ℝ) : ℂ)) =
      Complex.exp (I * ((σ * x / 2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; simp only [x]; push_cast; ring
  have e2 : Complex.exp (-I * ((-σ * lam p : ℝ) : ℂ)) * Complex.exp (-I * ((σ * (lam p + lam q) / 2 : ℝ) : ℂ)) =
      Complex.exp (I * ((σ * x / 2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; simp only [x]; push_cast; ring
  have e3 : Complex.exp (I * (σ : ℂ) * (x : ℂ)) = Complex.exp (I * ((σ * x : ℝ) : ℂ)) := by
    congr 1; push_cast; ring
  rw [e3, ← key, Complex.ofReal_mul σ x]
  simp only [Complex.ofReal_neg]
  linear_combination ((x : ℂ) * I * (σ : ℂ) * X p q * cellSinc (σ * x) * y q) * e1 -
    ((x : ℂ) * I * (σ : ℂ) * X p q * cellSinc (σ * x) * y p) * e2

/-- The leading operator `E_j(A)Y = ((1/2)^j e^{iA/2}Y − (−1/2)^j e^{−iA/2}Y)/j!` of the coefficient identity. -/
def leadOp (j : ℕ) (H Y : 𝕄) : 𝕄 :=
  ((j.factorial : ℂ)⁻¹) • ((((1 / 2 : ℝ) : ℂ) ^ j) • conjH H Y (1 / 2) - (((-1 / 2 : ℝ) : ℂ) ^ j) • conjH H Y (-1 / 2))

theorem leadOp_apply (j : ℕ) (H Y : 𝕄) (p q : Fin d) :
    leadOp j H Y p q = ((((1 / 2 : ℝ) : ℂ) ^ j) * conjH H Y (1 / 2) p q
      - (((-1 / 2 : ℝ) : ℂ) ^ j) * conjH H Y (-1 / 2) p q) / j.factorial := by
  simp only [leadOp, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

/-- **On a diagonal `H₀` the leading operator is the symbol:** `(E_j(ad_{diag λ}) Y)_{pq} = E_j(λ_p − λ_q) Y_{pq}`. -/
theorem leadOp_diagonal_apply (j : ℕ) (lam : Fin d → ℝ) (Y : 𝕄) (p q : Fin d) :
    leadOp j (diagonal fun p ↦ (lam p : ℂ)) Y p q = cellStep j (lam p - lam q) * Y p q := by
  rw [leadOp_apply, conjH_diagonal_apply, conjH_diagonal_apply, cellStep]
  have h1 : Complex.exp (-I * ((-(1 / 2 : ℝ) * lam p : ℝ) : ℂ)) * Y p q *
      Complex.exp (-I * (((1 / 2 : ℝ) * lam q : ℝ) : ℂ)) =
      Complex.exp (I * ((1 / 2 : ℝ) : ℂ) * ((lam p - lam q : ℝ) : ℂ)) * Y p q := by
    rw [mul_comm (Complex.exp _) (Y p q), mul_assoc, ← Complex.exp_add, mul_comm (Y p q)]
    congr 2; push_cast; ring
  have h2 : Complex.exp (-I * ((-(-1 / 2 : ℝ) * lam p : ℝ) : ℂ)) * Y p q *
      Complex.exp (-I * (((-1 / 2 : ℝ) * lam q : ℝ) : ℂ)) =
      Complex.exp (I * ((-1 / 2 : ℝ) : ℂ) * ((lam p - lam q : ℝ) : ℂ)) * Y p q := by
    rw [mul_comm (Complex.exp _) (Y p q), mul_assoc, ← Complex.exp_add, mul_comm (Y p q)]
    congr 2; push_cast; ring
  rw [h1, h2]
  ring

/-- `δ ↦ E_j(ad_{H₀+δX}) Y` has derivative `E_j`-combination of the conjugation derivatives at `δ = 0`. -/
theorem hasDerivAt_leadOp_line (j : ℕ) (H₀ X Y : 𝕄) :
    HasDerivAt (fun δ : ℝ ↦ leadOp j (H₀ + δ • X) Y)
      (((j.factorial : ℂ)⁻¹) • ((((1 / 2 : ℝ) : ℂ) ^ j) • deriv (fun δ : ℝ ↦ conjH (H₀ + δ • X) Y (1 / 2)) 0
        - (((-1 / 2 : ℝ) : ℂ) ^ j) • deriv (fun δ : ℝ ↦ conjH (H₀ + δ • X) Y (-1 / 2)) 0)) 0 := by
  have hp := hasDerivAt_conjH_line H₀ X Y (1 / 2)
  have hm := hasDerivAt_conjH_line H₀ X Y (-1 / 2)
  have h := ((hp.const_smul (((1 / 2 : ℝ) : ℂ) ^ j)).sub (hm.const_smul (((-1 / 2 : ℝ) : ℂ) ^ j))).const_smul
    ((j.factorial : ℂ)⁻¹)
  rw [← hp.deriv, ← hm.deriv] at h
  exact h

/-- **Gap change of the leading operator:** `(∂_δ E_j(ad_{diag(λ+δμ)}) Y|₀)_{pq} = (μ_p − μ_q) E_j'(x) Y_{pq}`
with `E_j'(x) = ((i/2)(1/2)^j e^{ix/2} + (i/2)(−1/2)^j e^{−ix/2})/j!` the `x`-derivative of the symbol. -/
theorem deriv_leadOp_gap_apply (j : ℕ) (lam mu : Fin d → ℝ) (Y : 𝕄) (p q : Fin d) :
    deriv (fun δ : ℝ ↦ leadOp j ((diagonal fun p ↦ (lam p : ℂ)) + δ • (diagonal fun p ↦ (mu p : ℂ))) Y) 0 p q =
      ((mu p - mu q : ℝ) : ℂ) *
        ((I / 2 * ((1 / 2 : ℝ) : ℂ) ^ j * Complex.exp (I * ((1 / 2 : ℝ) : ℂ) * ((lam p - lam q : ℝ) : ℂ))
          + I / 2 * ((-1 / 2 : ℝ) : ℂ) ^ j * Complex.exp (I * ((-1 / 2 : ℝ) : ℂ) * ((lam p - lam q : ℝ) : ℂ)))
            / j.factorial) * Y p q := by
  rw [(hasDerivAt_leadOp_line j (diagonal fun p ↦ (lam p : ℂ)) (diagonal fun p ↦ (mu p : ℂ)) Y).deriv]
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  have hE : ∀ σ : ℝ, deriv (fun δ : ℝ ↦ conjH ((diagonal fun p ↦ (lam p : ℂ)) +
      δ • (diagonal fun p ↦ (mu p : ℂ))) Y σ) 0 p q =
      I * σ * ((mu p - mu q : ℝ) : ℂ) * Complex.exp (I * σ * ((lam p - lam q : ℝ) : ℂ)) * Y p q := by
    intro σ
    have hM := (hasDerivAt_conjH_line (diagonal fun p ↦ (lam p : ℂ)) (diagonal fun p ↦ (mu p : ℂ)) Y
      σ).differentiableAt.hasDerivAt
    have hent := ((duhamelEntryCLM (d := d) p q).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hM
    simp only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars', duhamelEntryCLM_apply] at hent
    exact hent.unique (hasDerivAt_conjH_gap_apply lam mu Y σ p q)
  rw [hE, hE]
  push_cast
  field_simp
  ring

/-- **Frame turning of the leading operator (divided difference of the symbol):** for `H₀ = diag(λ)`, a coupling
direction `X`, a diagonal input `diag(y)` and `x = λ_p − λ_q`,
`x (∂_δ E_j(ad_{H₀+δX}) diag(y)|₀)_{pq} = X_{pq}(y_q − y_p)(E_j(x) − E_j(0))`. -/
theorem deriv_leadOp_frame_apply [NeZero d] (j : ℕ) (lam : Fin d → ℝ) (X : 𝕄) (y : Fin d → ℂ) (p q : Fin d) :
    ((lam p - lam q : ℝ) : ℂ) *
        deriv (fun δ : ℝ ↦ leadOp j ((diagonal fun p ↦ (lam p : ℂ)) + δ • X) (diagonal y)) 0 p q =
      X p q * (y q - y p) * (cellStep j (lam p - lam q) - cellStep j 0) := by
  rw [(hasDerivAt_leadOp_line j (diagonal fun p ↦ (lam p : ℂ)) X (diagonal y)).deriv]
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  have h1 := deriv_conjH_frame_apply lam X y (1 / 2) p q
  have h2 := deriv_conjH_frame_apply lam X y (-1 / 2) p q
  rw [cellStep, cellStep]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  linear_combination ((j.factorial : ℂ)⁻¹ * (((1 / 2 : ℝ) : ℂ) ^ j)) * h1 -
    ((j.factorial : ℂ)⁻¹ * (((-1 / 2 : ℝ) : ℂ) ^ j)) * h2

/-- **Conjugation with a moving input (product rule):** for `Y` differentiable at `0`,
`∂_δ e^{iσ ad_{H₀+δX}} Y(δ)|₀ = ∂_δ e^{iσ ad_{H₀+δX}} Y(0)|₀ + e^{iσ ad_{H₀}} Y'(0)`. -/
theorem hasDerivAt_conjH_line_moving (H₀ X : 𝕄) {Y : ℝ → 𝕄} {Y' : 𝕄} (hY : HasDerivAt Y Y' 0) (σ : ℝ) :
    HasDerivAt (fun δ : ℝ ↦ conjH (H₀ + δ • X) (Y δ) σ)
      (deriv (fun δ : ℝ ↦ conjH (H₀ + δ • X) (Y 0) σ) 0 + conjH H₀ Y' σ) 0 := by
  have hE : ∀ τ : ℝ, HasDerivAt (fun δ : ℝ ↦ evol (H₀ + δ • X) τ)
      (deriv (fun δ : ℝ ↦ evol (H₀ + δ • X) τ) 0) 0 := by
    intro τ
    have hc := contDiff_evol_param' (E := ℝ) (H := fun δ : ℝ ↦ H₀ + δ • X)
      (contDiff_const.add (contDiff_id.smul contDiff_const)) (g := fun _ ↦ τ) contDiff_const
    exact ((hc.comp (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ))))).differentiable (by simp)
      0).hasDerivAt
  have hp := ((hE (-σ)).mul hY).mul (hE σ)
  rw [(hasDerivAt_conjH_line H₀ X (Y 0) σ).deriv]
  unfold conjH
  convert hp using 1
  simp only [zero_smul, add_zero, add_mul, Pi.mul_apply]
  abel

/-- **The leading operator with a moving input:** for `Y` differentiable at `0`,
`∂_δ E_j(ad_{H₀+δX}) Y(δ)|₀ = ∂_δ E_j(ad_{H₀+δX}) Y(0)|₀ + E_j(ad_{H₀}) Y'(0)`: the change of the operator
(gap change and frame turning, `deriv_leadOp_gap_apply`, `deriv_leadOp_frame_apply`) plus the operator applied to
the change of the input. -/
theorem hasDerivAt_leadOp_line_moving (j : ℕ) (H₀ X : 𝕄) {Y : ℝ → 𝕄} {Y' : 𝕄} (hY : HasDerivAt Y Y' 0) :
    HasDerivAt (fun δ : ℝ ↦ leadOp j (H₀ + δ • X) (Y δ))
      (deriv (fun δ : ℝ ↦ leadOp j (H₀ + δ • X) (Y 0)) 0 + leadOp j H₀ Y') 0 := by
  have hp := hasDerivAt_conjH_line_moving H₀ X hY (1 / 2)
  have hm := hasDerivAt_conjH_line_moving H₀ X hY (-1 / 2)
  have h := ((hp.const_smul (((1 / 2 : ℝ) : ℂ) ^ j)).sub (hm.const_smul (((-1 / 2 : ℝ) : ℂ) ^ j))).const_smul
    ((j.factorial : ℂ)⁻¹)
  rw [(hasDerivAt_leadOp_line j H₀ X (Y 0)).deriv]
  unfold leadOp
  convert h using 1
  simp only [smul_add, smul_sub]
  abel_nf

/-- **The differentiated coefficient identity:** if a finite sum of leading operators applied to moving inputs,
`δ ↦ Σ_{m ∈ M} E_m(ad_{H₀+δX}) Y_m(δ)`, is constant, then the operator changes balance the input changes:
`Σ_m E_m(ad_{H₀}) Y_m'(0) = −Σ_m ∂_δ E_m(ad_{H₀+δX}) Y_m(0)|₀`. This is the identity the paper proof of
prop:twostate differentiates in the perturbation. -/
theorem sum_leadOp_deriv_balance {ι : Type*} (M : Finset ι) (e : ι → ℕ) (H₀ X : 𝕄) {Y : ι → ℝ → 𝕄}
    {Y' : ι → 𝕄} (hY : ∀ m ∈ M, HasDerivAt (Y m) (Y' m) 0) (C : 𝕄)
    (hconst : ∀ δ : ℝ, ∑ m ∈ M, leadOp (e m) (H₀ + δ • X) (Y m δ) = C) :
    ∑ m ∈ M, leadOp (e m) H₀ (Y' m) = -∑ m ∈ M, deriv (fun δ : ℝ ↦ leadOp (e m) (H₀ + δ • X) (Y m 0)) 0 := by
  have hs := HasDerivAt.fun_sum (u := M) fun m hm ↦ hasDerivAt_leadOp_line_moving (e m) H₀ X (hY m hm)
  have hc : HasDerivAt (fun δ : ℝ ↦ ∑ m ∈ M, leadOp (e m) (H₀ + δ • X) (Y m δ)) 0 0 := by
    simp only [hconst]; exact hasDerivAt_const _ _
  have := hs.unique hc
  rw [Finset.sum_add_distrib] at this
  rw [eq_neg_iff_add_eq_zero, add_comm, this]

/-- The balance with a moving right side: if `Σ_m E_{e(m)}(A_δ) Y_m(δ) = R(δ)` for every `δ` and `R` has derivative `R'`
at `0`, then the leading operator applied to the change of the inputs equals the change of the right side minus the
change of the operators, `Σ_m E_{e(m)}(A₀) Y_m'(0) = R' − Σ_m (∂_δ E_{e(m)}(A_δ))|₀ Y_m(0)`. -/
theorem sum_leadOp_deriv_balance_moving {ι : Type*} (M : Finset ι) (e : ι → ℕ) (H₀ X : 𝕄) {Y : ι → ℝ → 𝕄}
    {Y' : ι → 𝕄} (hY : ∀ m ∈ M, HasDerivAt (Y m) (Y' m) 0) {R : ℝ → 𝕄} {R' : 𝕄} (hR : HasDerivAt R R' 0)
    (hid : ∀ δ : ℝ, ∑ m ∈ M, leadOp (e m) (H₀ + δ • X) (Y m δ) = R δ) :
    ∑ m ∈ M, leadOp (e m) H₀ (Y' m) =
      R' - ∑ m ∈ M, deriv (fun δ : ℝ ↦ leadOp (e m) (H₀ + δ • X) (Y m 0)) 0 := by
  have hs := HasDerivAt.fun_sum (u := M) fun m hm ↦ hasDerivAt_leadOp_line_moving (e m) H₀ X (hY m hm)
  have hR' : HasDerivAt (fun δ : ℝ ↦ ∑ m ∈ M, leadOp (e m) (H₀ + δ • X) (Y m δ)) R' 0 := by
    simp only [hid]; exact hR
  have := hs.unique hR'
  rw [Finset.sum_add_distrib] at this
  rw [eq_sub_iff_add_eq, add_comm, this]

/-- **The right side with a moving input:** for `Y` differentiable at `0`,
`∂_δ S(ad_{H₀+δX}) Y(δ)|₀ = (∂_δ S(ad_{H₀+δX})|₀) Y(0) + S(ad_{H₀}) Y'(0)` (product rule for the cell average). -/
theorem hasDerivAt_cellAvgL_line_moving (H₀ X : 𝕄) {Y : ℝ → 𝕄} {Y' : 𝕄} (hY : HasDerivAt Y Y' 0) :
    HasDerivAt (fun δ : ℝ ↦ cellAvgL (H₀ + δ • X) (Y δ))
      (deriv (fun δ : ℝ ↦ cellAvgL (H₀ + δ • X)) 0 (Y 0) + cellAvgL H₀ Y') 0 := by
  have hcd : ContDiff ℝ ∞ (fun δ : ℝ ↦ cellAvgL (H₀ + δ • X)) :=
    (contDiff_cellAvgL_mat (d := d)).comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hA := ((hcd.differentiable (by simp)) (0 : ℝ)).hasDerivAt
  have h := hA.clm_apply hY
  simpa only [zero_smul, add_zero] using h

/-- **The differentiated coefficient identity with the actual right side:** if
`Σ_m E_{e(m)}(A_δ) Y_m(δ) = S(A_δ) Z(δ)` for every `δ` (`A_δ = ad_{H₀+δX}`; in the identity `Z = H′`), with `Y_m`, `Z`
differentiable at `0`, then `Σ_m E_{e(m)}(A₀) Y_m′ = (∂_δ S(A_δ))|₀ Z(0) + S(A₀) Z′ − Σ_m (∂_δ E_{e(m)}(A_δ))|₀ Y_m(0)`.
The first term is closed by `deriv_cellAvgL_gap_apply` / `deriv_cellAvgL_frame_apply`, the last by
`deriv_leadOp_gap_apply` / `deriv_leadOp_frame_apply`. -/
theorem sum_leadOp_deriv_balance_cellAvg {ι : Type*} (M : Finset ι) (e : ι → ℕ) (H₀ X : 𝕄) {Y : ι → ℝ → 𝕄}
    {Y' : ι → 𝕄} (hY : ∀ m ∈ M, HasDerivAt (Y m) (Y' m) 0) {Z : ℝ → 𝕄} {Z' : 𝕄} (hZ : HasDerivAt Z Z' 0)
    (hid : ∀ δ : ℝ, ∑ m ∈ M, leadOp (e m) (H₀ + δ • X) (Y m δ) = cellAvgL (H₀ + δ • X) (Z δ)) :
    ∑ m ∈ M, leadOp (e m) H₀ (Y' m) =
      deriv (fun δ : ℝ ↦ cellAvgL (H₀ + δ • X)) 0 (Z 0) + cellAvgL H₀ Z' -
        ∑ m ∈ M, deriv (fun δ : ℝ ↦ leadOp (e m) (H₀ + δ • X) (Y m 0)) 0 :=
  sum_leadOp_deriv_balance_moving M e H₀ X hY (hasDerivAt_cellAvgL_line_moving H₀ X hZ) hid

end RoundedClocksExt
