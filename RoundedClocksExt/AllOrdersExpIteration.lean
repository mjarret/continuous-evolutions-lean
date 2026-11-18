/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersExpStepBound

/-!
# Theorem `exp`: the iteration `E₀ = 0`, `E_{j+1} = E_j + δE_j`

The "Iteration" paragraph of Theorem `exp`'s proof (`analysis/higher-order/allorders.tex`, Section 3): starting from
`E₀ = 0` with `d₀ ≤ e^{V₀} - 1 ≤ γεh`, and shrinking the domain by `ε/2 + δ` at every step
(`ρ_j = ρ₀ - j(ε/2 + δ)`), the defects satisfy `d_j ≤ d₀ e^{-j}` as long as `γκ̂'ε/(2δ) ≤ 1/(2e)` and
`½d₀ + 3γκ̂'V_max ≤ 1/(2e)` with `V_max = γ(εh/2 + 3κ̂'d₀) ≤ ¼`, and `sup ‖E_j‖ ≤ 2κ̂'d₀`.

* `expIter H ε j` is the sequence `E_j`;
* `norm_expDefect_zero_le`: `d₀ ≤ γεh`;
* `expIter_invariant`: for `j ≤ n`, `E_j` is analytic on `D(ρ_j)`, Hermitian on its real points,
  `‖E_j‖ ≤ 2κ̂'d₀(1 - e^{-j})` there, and `‖D_{E_j}‖ ≤ d₀ e^{-j}` on `D(ρ_j - ε/2)`
  (induction with `norm_expDefect_step_le`; the parameter conditions are exactly those supplied by `exp_params`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter Metric
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The iteration `E₀ = 0`, `E_{j+1} = E_j + δE_j`. -/
def expIter (H : ℂ → 𝕄) (ε : ℝ) : ℕ → (ℂ → 𝕄)
  | 0 => 0
  | j + 1 => expIter H ε j + expCorr H (expIter H ε j) ε

theorem expIter_zero (H : ℂ → 𝕄) (ε : ℝ) : expIter H ε 0 = 0 := rfl

theorem expIter_succ (H : ℂ → 𝕄) (ε : ℝ) (j : ℕ) :
    expIter H ε (j + 1) = expIter H ε j + expCorr H (expIter H ε j) ε := rfl

theorem khatScalar_nonneg {w : ℝ} (hw : 0 ≤ w) : 0 ≤ khatScalar w := by
  unfold khatScalar scalarSeries
  exact tsum_nonneg fun n ↦ mul_nonneg (khatCoeff_nonneg n) (pow_nonneg hw n)

/-- `e^x - 1 ≤ 2x` for `0 ≤ x ≤ 1`. -/
theorem exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1) : Real.exp x - 1 ≤ 2 * x := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_of_nonneg hx0]; exact hx)
  have h2 : Real.exp x - 1 - x ≤ x ^ 2 := (le_abs_self _).trans h
  nlinarith

section Properties

variable {ρ₀ h ε : ℝ} {H : ℂ → Matrix (Fin d) (Fin d) ℂ}

/-- **The initial defect:** `d₀ ≤ γεh` on `D(ρ₀ - ε/2)` when `V₀ = γεh/2 ≤ 1`. -/
theorem norm_expDefect_zero_le (hε : 0 ≤ ε) (hh : 0 ≤ h) (hHan : DifferentiableOn ℂ H (stripDom ρ₀))
    (hHsym : ∀ z ∈ stripDom ρ₀, star (H (starRingEnd ℂ z)) = H z)
    (hH' : ∀ z ∈ stripDom ρ₀, ‖deriv H z‖ ≤ h) (hV₀ : Real.exp (ρ₀ * h) * (ε * h / 2) ≤ 1)
    {z : ℂ} (hz : z ∈ stripDom (ρ₀ - ε / 2)) :
    ‖expDefect H 0 ε z‖ ≤ Real.exp (ρ₀ * h) * ε * h := by
  have hEan : DifferentiableOn ℂ (0 : ℂ → 𝕄) (stripDom ρ₀) := differentiableOn_const 0
  have hE : ∀ w ∈ stripDom ρ₀, ‖(0 : ℂ → 𝕄) w‖ ≤ 0 := fun w _ ↦ by simp
  have hK := continuousOn_expGen hε le_rfl hHan hEan hz
  have hKb : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖expGen H 0 ε z τ‖ ≤ Real.exp (ρ₀ * h) * (ε * h / 2) :=
    fun τ hτ ↦ by simpa using norm_expGen_le hε le_rfl hh hHan hHsym hH' hE hz hτ
  have hhalf : (1 / 2 : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by norm_num
  have hV0 : 0 ≤ Real.exp (ρ₀ * h) * (ε * h / 2) := by positivity
  have h1 := norm_cellProp_sub_one_le hK hV0 hKb _ hhalf
  show ‖cellProp (expGen H 0 ε z) (1 / 2) - 1‖ ≤ _
  refine h1.trans ?_
  have e : Real.exp (ρ₀ * h) * (ε * h / 2) * (1 / 2 + 1 / 2) = Real.exp (ρ₀ * h) * (ε * h / 2) := by ring
  rw [e]
  have := exp_sub_one_le_two_mul hV0 hV₀
  linarith

/-- **The iteration invariant.** With `γ = e^{ρ₀h}`, `κ = κ̂(w')`, `d₀ = γεh`, `θ = e⁻¹`, `ρ_j = ρ₀ - j(ε/2 + δ)`:
under the parameter conditions `n(ε/2 + δ) ≤ ¾ρ₀`, `ε < ρ₀/2`, `γκε/(2δ) ≤ 1/(2e)`, `γ(εh/2 + 3κd₀) ≤ ¼` and
`½d₀ + 3γκ·γ(εh/2 + 3κd₀) ≤ 1/(2e)`, for every `j ≤ n`: `E_j` is analytic on `D(ρ_j)`, Hermitian on its real
points, `‖E_j‖ ≤ 2κd₀(1 - θ^j)` there, and `‖D_{E_j}‖ ≤ d₀θ^j` on `D(ρ_j - ε/2)`. -/
theorem expIter_invariant [NeZero d] (hε : 0 < ε) (hh : 0 ≤ h)
    (hHan : DifferentiableOn ℂ H (stripDom ρ₀))
    (hHsym : ∀ z ∈ stripDom ρ₀, star (H (starRingEnd ℂ z)) = H z)
    (hH' : ∀ z ∈ stripDom ρ₀, ‖deriv H z‖ ≤ h) {w' : ℝ} (hw'0 : 0 ≤ w') (hw' : w' < 2 * π)
    (hwidth : ∀ z ∈ stripDom ρ₀, ‖adL (H z)‖ ≤ w') {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hεsmall : ε < ρ₀ / 2) (hdom : n * (ε / 2 + δ) ≤ 3 / 4 * ρ₀)
    (hratio : Real.exp (ρ₀ * h) * khatScalar w' * ε / (2 * δ) ≤ 1 / (2 * Real.exp 1))
    (hVmax : Real.exp (ρ₀ * h) * (ε * h / 2 + 3 * khatScalar w' * (Real.exp (ρ₀ * h) * ε * h)) ≤ 1 / 4)
    (hb : Real.exp (ρ₀ * h) * ε * h / 2 + 3 * Real.exp (ρ₀ * h) * khatScalar w' *
      (Real.exp (ρ₀ * h) * (ε * h / 2 + 3 * khatScalar w' * (Real.exp (ρ₀ * h) * ε * h))) ≤
        1 / (2 * Real.exp 1)) :
    ∀ j ≤ n,
      DifferentiableOn ℂ (expIter H ε j) (stripDom (ρ₀ - j * (ε / 2 + δ))) ∧
      (∀ x : ℝ, (x : ℂ) ∈ stripDom (ρ₀ - j * (ε / 2 + δ)) → (expIter H ε j x).IsHermitian) ∧
      (∀ z ∈ stripDom (ρ₀ - j * (ε / 2 + δ)), ‖expIter H ε j z‖ ≤
        2 * khatScalar w' * (Real.exp (ρ₀ * h) * ε * h) * (1 - (Real.exp 1)⁻¹ ^ j)) ∧
      ∀ z ∈ stripDom (ρ₀ - j * (ε / 2 + δ) - ε / 2),
        ‖expDefect H (expIter H ε j) ε z‖ ≤ Real.exp (ρ₀ * h) * ε * h * (Real.exp 1)⁻¹ ^ j := by
  have hγ0 : 0 < Real.exp (ρ₀ * h) := Real.exp_pos _
  have hκ0 : 0 ≤ khatScalar w' := khatScalar_nonneg hw'0
  have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hθ0 : 0 < (Real.exp 1)⁻¹ := by positivity
  have hθ : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
  have hθsum : 1 / (2 * Real.exp 1) + 1 / (2 * Real.exp 1) = (Real.exp 1)⁻¹ := by
    field_simp; norm_num
  have hθ1 : (Real.exp 1)⁻¹ ≤ 1 := hθ.trans (by norm_num)
  have hd₀0 : 0 ≤ Real.exp (ρ₀ * h) * ε * h := by positivity
  intro j
  induction j with
  | zero =>
    intro _
    simp only [Nat.cast_zero, zero_mul, sub_zero, expIter_zero, pow_zero, sub_self, mul_zero, mul_one]
    refine ⟨differentiableOn_const 0, fun x _ ↦ by simp, fun z _ ↦ by simp, fun z hz ↦ ?_⟩
    have hV₀ : Real.exp (ρ₀ * h) * (ε * h / 2) ≤ 1 := by
      nlinarith [mul_nonneg hκ0 hd₀0, hγ0.le]
    exact norm_expDefect_zero_le hε.le hh hHan hHsym hH' hV₀ hz
  | succ j ih =>
    intro hjn
    obtain ⟨han, hherm, hbnd, hdef⟩ := ih (by omega)
    -- the domains
    have hρj₀ : ρ₀ - j * (ε / 2 + δ) ≤ ρ₀ := by
      nlinarith [j.cast_nonneg (α := ℝ), hε, hδ]
    have hjn' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hjn
    have hρj_lb : ρ₀ / 4 + (ε / 2 + δ) ≤ ρ₀ - j * (ε / 2 + δ) := by
      have : ((j : ℝ) + 1) * (ε / 2 + δ) ≤ 3 / 4 * ρ₀ :=
        (mul_le_mul_of_nonneg_right hjn' (by positivity)).trans hdom
      nlinarith
    have hρj' : 0 < ρ₀ - j * (ε / 2 + δ) - ε / 2 := by linarith
    have hρ_succ : ρ₀ - ((j + 1 : ℕ) : ℝ) * (ε / 2 + δ) = ρ₀ - j * (ε / 2 + δ) - ε / 2 - δ := by
      push_cast; ring
    rw [hρ_succ]
    have hsub : stripDom (ρ₀ - j * (ε / 2 + δ) - ε / 2 - δ) ⊆ stripDom (ρ₀ - j * (ε / 2 + δ) - ε / 2) :=
      stripDom_mono (by linarith)
    have hsub' : stripDom (ρ₀ - j * (ε / 2 + δ) - ε / 2 - δ) ⊆ stripDom (ρ₀ - j * (ε / 2 + δ)) :=
      stripDom_mono (by linarith)
    -- the step
    have hθj0 : 0 ≤ (Real.exp 1)⁻¹ ^ j := by positivity
    have hθjle : (Real.exp 1)⁻¹ ^ j ≤ 1 := pow_le_one₀ hθ0.le hθ1
    have hkd : 0 ≤ khatScalar w' * (Real.exp (ρ₀ * h) * ε * h) := by positivity
    have he₀ : 0 ≤ 2 * khatScalar w' * (Real.exp (ρ₀ * h) * ε * h) * (1 - (Real.exp 1)⁻¹ ^ j) := by
      have : 0 ≤ 1 - (Real.exp 1)⁻¹ ^ j := by linarith
      positivity
    have hdef' : ∀ z ∈ stripDom (ρ₀ - j * (ε / 2 + δ) - ε / 2),
        ‖expDefect H (expIter H ε j) ε z‖ ≤ Real.exp (ρ₀ * h) * ε * h * (Real.exp 1)⁻¹ ^ j := fun z hz ↦ hdef z hz
    have hcorr_an := differentiableOn_expCorr hε.le hρj₀ hh hHan hHsym hH' hw'0 hw' hwidth han he₀
      hbnd hdef'
    have hcorr_b : ∀ z ∈ stripDom (ρ₀ - j * (ε / 2 + δ) - ε / 2),
        ‖expCorr H (expIter H ε j) ε z‖ ≤ khatScalar w' * (Real.exp (ρ₀ * h) * ε * h * (Real.exp 1)⁻¹ ^ j) := fun z hz ↦ by
      exact norm_expCorr_le hρj₀ hw' hwidth hε.le hdef' hz
    have hcorr_h : ∀ x : ℝ, (x : ℂ) ∈ stripDom (ρ₀ - j * (ε / 2 + δ) - ε / 2) →
        (expCorr H (expIter H ε j) ε x).IsHermitian :=
      fun x hx ↦ expCorr_isHermitian hρj₀ hHsym hw' hwidth hx hε.le
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- analytic on the smaller domain
      rw [expIter_succ]
      exact (han.mono hsub').add (hcorr_an.mono hsub)
    · -- Hermitian on the reals
      intro x hx
      rw [expIter_succ, Pi.add_apply]
      exact (hherm x (hsub' hx)).add (hcorr_h x (hsub hx))
    · -- the sup bound `‖E_{j+1}‖ ≤ 2κd₀(1 - (Real.exp 1)⁻¹^{j+1})`
      intro z hz
      rw [expIter_succ, Pi.add_apply]
      refine (norm_add_le _ _).trans ?_
      have h1 := hbnd z (hsub' hz)
      have h2 := hcorr_b z (hsub hz)
      -- `2κd₀(1 - (Real.exp 1)⁻¹^j) + κd₀(Real.exp 1)⁻¹^j ≤ 2κd₀(1 - (Real.exp 1)⁻¹^{j+1})` since `2(Real.exp 1)⁻¹ ≤ 1`
      have : khatScalar w' * (Real.exp (ρ₀ * h) * ε * h * (Real.exp 1)⁻¹ ^ j) ≤ 2 * khatScalar w' * (Real.exp (ρ₀ * h) * ε * h) * ((Real.exp 1)⁻¹ ^ j - (Real.exp 1)⁻¹ ^ (j + 1)) := by
        rw [pow_succ]
        nlinarith [mul_nonneg hkd hθj0]
      linarith
    · -- the new defect
      intro z hz
      have hinner : 2 * khatScalar w' * (Real.exp (ρ₀ * h) * ε * h) * (1 - (Real.exp 1)⁻¹ ^ j) + khatScalar w' * (Real.exp (ρ₀ * h) * ε * h * (Real.exp 1)⁻¹ ^ j) ≤
          3 * khatScalar w' * (Real.exp (ρ₀ * h) * ε * h) := by
        nlinarith [mul_nonneg hkd hθj0]
      have hV : Real.exp (ρ₀ * h) * (ε * h / 2 + (2 * khatScalar w' * (Real.exp (ρ₀ * h) * ε * h) * (1 - (Real.exp 1)⁻¹ ^ j) +
          khatScalar w' * (Real.exp (ρ₀ * h) * ε * h * (Real.exp 1)⁻¹ ^ j))) ≤ Real.exp (ρ₀ * h) * (ε * h / 2 + 3 * khatScalar w' * (Real.exp (ρ₀ * h) * ε * h)) := by
        exact mul_le_mul_of_nonneg_left (by linarith) hγ0.le
      have hstep := norm_expDefect_step_le (e₀ := 2 * khatScalar w' * (Real.exp (ρ₀ * h) * ε * h) * (1 - (Real.exp 1)⁻¹ ^ j))
        (δ₀ := Real.exp (ρ₀ * h) * ε * h * (Real.exp 1)⁻¹ ^ j) (δ := δ) (V := Real.exp (ρ₀ * h) * (ε * h / 2 + 3 * khatScalar w' * (Real.exp (ρ₀ * h) * ε * h)))
        hε.le hρj₀ hh hHan hHsym hH' hw'0 hw' hwidth han hherm he₀ hbnd hdef' hδ hρj' hV hVmax hz
      refine hstep.trans ?_
      -- `d₀(Real.exp 1)⁻¹^j (½ d₀(Real.exp 1)⁻¹^j + 3Real.exp (ρ₀ * h)κV_max + Real.exp (ρ₀ * h)khatScalar w'ε/(2δ)) ≤ d₀(Real.exp 1)⁻¹^j · (Real.exp 1)⁻¹`
      have hA : Real.exp (ρ₀ * h) * ε * h * (Real.exp 1)⁻¹ ^ j / 2 + 3 * Real.exp (ρ₀ * h) * khatScalar w' * (Real.exp (ρ₀ * h) * (ε * h / 2 + 3 * khatScalar w' * (Real.exp (ρ₀ * h) * ε * h))) +
          Real.exp (ρ₀ * h) * khatScalar w' * ε / (2 * δ) ≤ (Real.exp 1)⁻¹ := by
        have h1 : Real.exp (ρ₀ * h) * ε * h * (Real.exp 1)⁻¹ ^ j ≤ Real.exp (ρ₀ * h) * ε * h := by
          have := mul_le_mul_of_nonneg_left hθjle hd₀0
          simpa using this
        linarith [h1, hb, hratio, hθsum]
      calc Real.exp (ρ₀ * h) * ε * h * (Real.exp 1)⁻¹ ^ j * (Real.exp (ρ₀ * h) * ε * h * (Real.exp 1)⁻¹ ^ j / 2 +
            3 * Real.exp (ρ₀ * h) * khatScalar w' * (Real.exp (ρ₀ * h) * (ε * h / 2 + 3 * khatScalar w' * (Real.exp (ρ₀ * h) * ε * h))) + Real.exp (ρ₀ * h) * khatScalar w' * ε / (2 * δ))
          ≤ Real.exp (ρ₀ * h) * ε * h * (Real.exp 1)⁻¹ ^ j * (Real.exp 1)⁻¹ := by gcongr
        _ = Real.exp (ρ₀ * h) * ε * h * (Real.exp 1)⁻¹ ^ (j + 1) := by ring

end Properties

end RoundedClocksExt
