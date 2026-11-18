/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersExpCell
public import RoundedClocksExt.AllOrdersExpTools

/-!
# Theorem `exp` (exponentially small remainder for analytic `H`): the cell statement

`analysis/higher-order/allorders.tex`, Theorem `exp`: let `D(ρ) = {z : dist(z, [0,1]) < ρ}`, and let `H`
extend analytically to `D(ρ₀)` with `H(z̄)† = H(z)`, `sup ‖H'‖ ≤ h` and `‖ad_{H(z)}‖ ≤ w' < 2π` there. Put
`γ = e^{ρ₀h}` and `κ̂' = κ̂(w')`. Then there are `T₀` and `C`, depending only on `ρ₀, h, w'`, such that for
`T ≥ T₀` there is `E_*` analytic on `D(ρ₀/4)`, Hermitian on `[0,1]`, with `sup ‖E_*‖ ≤ C/T`, and
`‖T(-i ∫_{-1/2}^{1/2} (H + E_*)(s + ετ) dτ) - e^{-iH(s)}‖ ≤ (C/T) e^{-cT}`, `c = ρ₀/(2eγκ̂')`, for every
`s ∈ [ε/2, 1 - ε/2]`.

`exp_remainder_cell` is this statement with `ε = 1/T` (so `T ≥ T₀` reads `ε ≤ ε₀`, `C/T = Cε`,
`e^{-cT} = e^{-c/ε}`), for every `s ∈ [0,1]` (stronger than `[ε/2, 1-ε/2]`), and with the cell propagator
quantified as any `P` with `P(-½) = 1`, `P' = -i(H + E_*)(s + ετ)P` in the open cell and continuous on the closed
cell. `E_* = expIter H ε n` is the `n`-fold quasi-Newton iterate (`AllOrdersExpIteration`), with
`n = ⌊ρ₀/(2eγκ̂'ε)⌋` and `δ = ρ₀/(2n)` (`exp_params`); `κ̂' = khatScalar w' = Σ κ̂ₙ w'ⁿ`. The constants are
explicit: `ε₀ = min(ρ₀/4, 1/(4A+1), 1/(2e(B+1)), ρ₀/(2eγκ̂'))` with `A = γh/2 + 3κ̂'γ²h`,
`B = γh/2 + 3γ²κ̂'(h/2 + 3κ̂'γh)`, and `C = 2κ̂'γh + eγh`. The global corollary (the product of `T - 1` samples
against the evolution of `H + E_*`) is not in this file.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter Metric
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `κ̂(w) ≥ κ̂₀ = 1` for `0 ≤ w < 2π`. -/
theorem one_le_khatScalar {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) : 1 ≤ khatScalar w := by
  have hs := nonnegativeSeries_khatCoeff.converges w hw0 hw
  have := le_hasSum hs.hasSum 0 fun j _ ↦ mul_nonneg (khatCoeff_nonneg j) (pow_nonneg hw0 j)
  simpa [khatCoeff_zero, khatScalar, scalarSeries] using this

/-- **Theorem `exp`, the cell statement.** -/
theorem exp_remainder_cell [NeZero d] {ρ₀ h w' : ℝ} (hρ₀ : 0 < ρ₀) (hh : 0 ≤ h) (hw'0 : 0 ≤ w')
    (hw' : w' < 2 * π) {H : ℂ → 𝕄} (hHan : DifferentiableOn ℂ H (stripDom ρ₀))
    (hHsym : ∀ z ∈ stripDom ρ₀, star (H (starRingEnd ℂ z)) = H z)
    (hH' : ∀ z ∈ stripDom ρ₀, ‖deriv H z‖ ≤ h) (hwidth : ∀ z ∈ stripDom ρ₀, ‖adL (H z)‖ ≤ w') :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ E : ℂ → 𝕄,
      DifferentiableOn ℂ E (stripDom (ρ₀ / 4)) ∧
      (∀ x : ℝ, (x : ℂ) ∈ stripDom (ρ₀ / 4) → (E x).IsHermitian) ∧
      (∀ z ∈ stripDom (ρ₀ / 4), ‖E z‖ ≤ C * ε) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ P : ℝ → 𝕄, ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2)) → P (-1 / 2) = 1 →
        (∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt P
          (-I • ((H ((s + ε * τ : ℝ) : ℂ) + E ((s + ε * τ : ℝ) : ℂ)) * P τ)) τ) →
        ‖P (1 / 2) - evol (H s) 1‖ ≤
          C * ε * Real.exp (-(ρ₀ / (2 * Real.exp 1 * Real.exp (ρ₀ * h) * khatScalar w')) * (1 / ε)) := by
  have hγ1 : 1 ≤ Real.exp (ρ₀ * h) := Real.one_le_exp (by positivity)
  have hγ0 : 0 < Real.exp (ρ₀ * h) := Real.exp_pos _
  have hκ1 : 1 ≤ khatScalar w' := one_le_khatScalar hw'0 hw'
  have hκ0 : 0 ≤ khatScalar w' := zero_le_one.trans hκ1
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  -- the thresholds
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ,
      A = Real.exp (ρ₀ * h) * h / 2 + 3 * khatScalar w' * Real.exp (ρ₀ * h) ^ 2 * h := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = Real.exp (ρ₀ * h) * h / 2 + 3 * Real.exp (ρ₀ * h) ^ 2 *
      khatScalar w' * (h / 2 + 3 * khatScalar w' * Real.exp (ρ₀ * h) * h) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  have hB0 : 0 ≤ B := by rw [hBdef]; positivity
  refine ⟨min (ρ₀ / 4) (min (1 / (4 * A + 1)) (min (1 / (2 * Real.exp 1 * (B + 1)))
      (ρ₀ / (2 * Real.exp 1 * Real.exp (ρ₀ * h) * khatScalar w')))),
    2 * khatScalar w' * Real.exp (ρ₀ * h) * h + Real.exp 1 * Real.exp (ρ₀ * h) * h,
    by positivity, by positivity, ?_⟩
  intro ε hε hε₀
  have hε1 : ε ≤ ρ₀ / 4 := hε₀.trans (min_le_left _ _)
  have hε2 : ε ≤ 1 / (4 * A + 1) := hε₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε3 : ε ≤ 1 / (2 * Real.exp 1 * (B + 1)) :=
    hε₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε4 : ε ≤ ρ₀ / (2 * Real.exp 1 * Real.exp (ρ₀ * h) * khatScalar w') :=
    hε₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- the parameters `n`, `δ`
  have hn1 : 1 ≤ ρ₀ / (2 * Real.exp 1 * Real.exp (ρ₀ * h) * khatScalar w' * ε) := by
    rw [one_le_div (by positivity)]
    have := (le_div_iff₀ (by positivity)).mp hε4
    linarith
  obtain ⟨hn1', hratio, hdom, hexp⟩ := exp_params hρ₀ hγ1 hκ1 hε hn1
  obtain ⟨n, hn⟩ : ∃ n : ℕ,
      n = ⌊ρ₀ / (2 * Real.exp 1 * Real.exp (ρ₀ * h) * khatScalar w' * ε)⌋₊ := ⟨_, rfl⟩
  rw [← hn] at hn1' hratio hdom hexp
  obtain ⟨δ, hδeq⟩ : ∃ δ : ℝ, δ = ρ₀ / (2 * n) := ⟨_, rfl⟩
  rw [← hδeq] at hratio hdom
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1'
  have hδ : 0 < δ := by rw [hδeq]; positivity
  -- the smallness conditions of the iteration
  have hεsmall : ε < ρ₀ / 2 := by linarith
  have hVmax : Real.exp (ρ₀ * h) * (ε * h / 2 + 3 * khatScalar w' * (Real.exp (ρ₀ * h) * ε * h)) ≤
      1 / 4 := by
    have e : Real.exp (ρ₀ * h) * (ε * h / 2 + 3 * khatScalar w' * (Real.exp (ρ₀ * h) * ε * h)) =
        ε * A := by rw [hAdef]; ring
    rw [e]
    have h1 : ε * (4 * A + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp hε2
    nlinarith
  have hb : Real.exp (ρ₀ * h) * ε * h / 2 + 3 * Real.exp (ρ₀ * h) * khatScalar w' *
      (Real.exp (ρ₀ * h) * (ε * h / 2 + 3 * khatScalar w' * (Real.exp (ρ₀ * h) * ε * h))) ≤
        1 / (2 * Real.exp 1) := by
    have e : Real.exp (ρ₀ * h) * ε * h / 2 + 3 * Real.exp (ρ₀ * h) * khatScalar w' *
        (Real.exp (ρ₀ * h) * (ε * h / 2 + 3 * khatScalar w' * (Real.exp (ρ₀ * h) * ε * h))) =
          ε * B := by rw [hBdef]; ring
    rw [e]
    have h1 : ε * (2 * Real.exp 1 * (B + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hε3
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hε.le he0.le]
  -- the iterate `E_* = E_n`
  obtain ⟨han, hherm, hbnd, hdef⟩ :=
    expIter_invariant hε hh hHan hHsym hH' hw'0 hw' hwidth hδ hεsmall hdom hratio hVmax hb n le_rfl
  have hρn : ρ₀ / 4 ≤ ρ₀ - n * (ε / 2 + δ) := by linarith
  have hsub : stripDom (ρ₀ / 4) ⊆ stripDom (ρ₀ - n * (ε / 2 + δ)) := stripDom_mono hρn
  refine ⟨expIter H ε n, han.mono hsub, fun x hx ↦ hherm x (hsub hx), fun z hz ↦ ?_,
    fun s hs P hPc hP0 hP ↦ ?_⟩
  · -- the sup bound `‖E_*‖ ≤ 2κ̂'γhε ≤ Cε`
    refine (hbnd z (hsub hz)).trans ?_
    have hθ : 0 ≤ (Real.exp 1)⁻¹ ^ n := by positivity
    have h1 : 1 - (Real.exp 1)⁻¹ ^ n ≤ 1 := by linarith
    have hC : 0 ≤ 2 * khatScalar w' * (Real.exp (ρ₀ * h) * ε * h) := by positivity
    have hC' : 0 ≤ Real.exp 1 * Real.exp (ρ₀ * h) * h * ε := by positivity
    calc 2 * khatScalar w' * (Real.exp (ρ₀ * h) * ε * h) * (1 - (Real.exp 1)⁻¹ ^ n)
        ≤ 2 * khatScalar w' * (Real.exp (ρ₀ * h) * ε * h) * 1 := by gcongr
      _ ≤ (2 * khatScalar w' * Real.exp (ρ₀ * h) * h + Real.exp 1 * Real.exp (ρ₀ * h) * h) * ε := by
        nlinarith
  · -- the cell estimate
    have hpos : 0 < ρ₀ - n * (ε / 2 + δ) - ε / 2 := by linarith
    have hs' : (s : ℂ) ∈ stripDom (ρ₀ - n * (ε / 2 + δ) - ε / 2) := ofReal_mem_stripDom hpos hs
    have hnn : (0 : ℝ) ≤ n * (ε / 2 + δ) := by positivity
    have hρ : ρ₀ - n * (ε / 2 + δ) ≤ ρ₀ := by linarith
    refine (norm_cellProp_sub_evol_le_expDefect hε.le hρ hHan hHsym han hs' hPc hP0 hP).trans ?_
    refine (hdef _ hs').trans ?_
    obtain ⟨X, hX⟩ : ∃ X : ℝ,
        X = Real.exp (-(ρ₀ / (2 * Real.exp 1 * Real.exp (ρ₀ * h) * khatScalar w')) * (1 / ε)) :=
      ⟨_, rfl⟩
    rw [← hX] at hexp ⊢
    have hX0 : 0 ≤ X := by rw [hX]; exact (Real.exp_pos _).le
    have hd0 : 0 ≤ Real.exp (ρ₀ * h) * ε * h := by positivity
    have hstep1 : Real.exp (ρ₀ * h) * ε * h * (Real.exp 1)⁻¹ ^ n ≤
        Real.exp (ρ₀ * h) * ε * h * (Real.exp 1 * X) := mul_le_mul_of_nonneg_left hexp hd0
    have h0 : 0 ≤ 2 * khatScalar w' * Real.exp (ρ₀ * h) * h * ε * X := by positivity
    refine hstep1.trans ?_
    generalize Real.exp (ρ₀ * h) = γ at hstep1 h0 ⊢
    generalize khatScalar w' = κ at hstep1 h0 ⊢
    generalize Real.exp 1 = e at hstep1 h0 ⊢
    linarith only [h0]

end RoundedClocksExt
