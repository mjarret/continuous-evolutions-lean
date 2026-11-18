/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersGevreyScalar
public import RoundedClocksExt.AllOrdersExpMain
public import RoundedClocksExt.AllOrdersQuantKhat

/-!
# Gevrey bounds for the corrections `Φₙ`

`analysis/higher-order/allorders.tex`, Section `exp`: "the series `Σ T^{-n} Φₙ` diverges in general: `‖Φₙ‖`
grows roughly like `n!`". This file proves the matching upper bound (Gevrey-1) for the corrections
`PhiOn (Icc 0 1)` of Definition 1, for `H` analytic near `[0,1]` under the hypotheses of Theorem `exp`:

**`PhiOn_gevrey`.** For `ρ > 0`, `h ≥ 0`, `0 ≤ w' < 2π` there are `C ≥ 0`, `A > 0`, depending only on
`ρ, h, w'` (not on the dimension or on `H`), such that for every `H` analytic on `D(ρ)` with `H(z̄)^† = H(z)`,
`‖H'‖ ≤ h` and `‖ad_{H(z)}‖ ≤ w'` on `D(ρ)`, and all `n, k` and `s ∈ [0,1]`,

  `‖Φₙ^{(k)}(s)‖ ≤ C A^{n+k} (n+k)!`   (derivatives within `[0,1]`).

Ingredients: `PhiC_gevrey` (Nagumo bound `‖Φₙ(z)‖ δ(z)ⁿ ≤ n! νₙ` for the holomorphic corrections), `gevNu_geom`
(`νₙ ≤ Y x⁻ⁿ`), Nagumo's lemma at real points (`δ = ρ` on `[0,1]`), and the identification
`PhiOn_eq_PhiC`: on `[0,1]`, `PhiOn (Icc 0 1)` of the restriction of `H` is `PhiC H`, with all derivatives
within `[0,1]` equal to the complex derivatives (`iteratedDerivWithin_eq_iteratedDeriv_ofReal`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real Matrix Filter Metric
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

section Restriction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Real derivatives within `[0,1]` of the restriction of a holomorphic function are its complex
derivatives. -/
theorem iteratedDerivWithin_eq_iteratedDeriv_ofReal {ρ : ℝ} (hρ : 0 < ρ) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (stripDom ρ)) {g : ℝ → E} (hg : ∀ s ∈ Icc (0 : ℝ) 1, g s = f s) :
    ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, iteratedDerivWithin k g (Icc 0 1) s = iteratedDeriv k f s := by
  intro k
  induction k with
  | zero => intro s hs; rw [iteratedDerivWithin_zero, iteratedDeriv_zero]; exact hg s hs
  | succ k ih =>
    intro s hs
    rw [iteratedDerivWithin_succ, derivWithin_congr (f := fun t : ℝ ↦ iteratedDeriv k f t)
      (fun t ht ↦ ih t ht) (ih s hs)]
    have hF := differentiableOn_iteratedDeriv_stripDom hf k
    have hd : HasDerivAt (iteratedDeriv k f) (deriv (iteratedDeriv k f) s) (s : ℂ) :=
      ((hF _ (ofReal_mem_stripDom hρ hs)).differentiableAt
        ((isOpen_stripDom ρ).mem_nhds (ofReal_mem_stripDom hρ hs))).hasDerivAt
    have hd' : HasDerivAt (fun t : ℝ ↦ iteratedDeriv k f t) (deriv (iteratedDeriv k f) s) s := by
      have := HasDerivAt.scomp s hd Complex.ofRealCLM.hasDerivAt
      simpa [Function.comp_def] using this
    rw [hd'.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs), iteratedDeriv_succ]

end Restriction

variable {d : ℕ}

section Identification

variable {ρ h w' : ℝ} {H : ℂ → Matrix (Fin d) (Fin d) ℂ}

/-- **Identification:** on `[0,1]`, the corrections of Definition 1 for the restriction of `H` are the
holomorphic corrections `PhiC H`, together with all derivatives within `[0,1]`. -/
theorem PhiOn_eq_PhiC [NeZero d] (hρ : 0 < ρ) (hh : 0 ≤ h) (hw'0 : 0 ≤ w') (hw' : w' < 2 * π)
    (hHan : DifferentiableOn ℂ H (stripDom ρ))
    (hHsym : ∀ z ∈ stripDom ρ, star (H (starRingEnd ℂ z)) = H z)
    (hH' : ∀ z ∈ stripDom ρ, ‖deriv H z‖ ≤ h) (hwidth : ∀ z ∈ stripDom ρ, ‖adL (H z)‖ ≤ w') :
    ∀ n, ∀ k, ∀ s ∈ Icc (0 : ℝ) 1,
      iteratedDerivWithin k (PhiOn (Icc 0 1) (fun t : ℝ ↦ H t) n) (Icc 0 1) s =
        iteratedDeriv k (PhiC H n) s := by
  have hG := PhiC_gevrey hρ hh hw'0 hw' hHan hHsym hH' hwidth
  -- it suffices to identify the values
  suffices hval : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, PhiOn (Icc 0 1) (fun t : ℝ ↦ H t) n s = PhiC H n s by
    intro n
    exact iteratedDerivWithin_eq_iteratedDeriv_ofReal hρ (hG n).1 (hval n)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => intro s _; rw [PhiOn_zero, PhiC_zero]
    | succ n =>
      intro s hs
      set Hr : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t : ℝ ↦ H t with hHr
      -- the truncated families agree with all derivatives
      have hΦan : ∀ l, DifferentiableOn ℂ (truncPhiC H (n + 1) l) (stripDom ρ) := by
        intro l
        by_cases hl : l < n + 1
        · have : truncPhiC H (n + 1) l = PhiC H l := by simp only [truncPhiC, hl, if_true]
          rw [this]; exact (hG l).1
        · have : truncPhiC H (n + 1) l = fun _ ↦ 0 := by simp only [truncPhiC, hl, if_false]; rfl
          rw [this]; exact differentiableOn_const _
      have hΦval : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1,
          truncPhiOn (Icc 0 1) Hr (n + 1) l t = truncPhiC H (n + 1) l t := by
        intro l t ht
        by_cases hl : l < n + 1
        · simp only [truncPhiOn, truncPhiC, hl, if_true]; exact ih l hl t ht
        · simp only [truncPhiOn, truncPhiC, hl, if_false]; rfl
      have hΦder : ∀ l k, iteratedDerivWithin k (truncPhiOn (Icc 0 1) Hr (n + 1) l) (Icc 0 1) s =
          iteratedDeriv k (truncPhiC H (n + 1) l) s := fun l k ↦
        iteratedDerivWithin_eq_iteratedDeriv_ofReal hρ (hΦan l) (hΦval l) k s hs
      have hHder : ∀ k, iteratedDerivWithin k Hr (Icc 0 1) s = iteratedDeriv k H s := fun k ↦
        iteratedDerivWithin_eq_iteratedDeriv_ofReal hρ hHan (fun _ _ ↦ rfl) k s hs
      -- the generators agree
      have hgen : (fun m τ ↦ uCoeffOn (Icc 0 1) Hr (truncPhiOn (Icc 0 1) Hr (n + 1)) m s τ) =
          (fun m τ ↦ uCoeffC H (truncPhiC H (n + 1)) m (s : ℂ) τ) := by
        funext m τ
        unfold uCoeffOn uCoeffC vCoeffOn vCoeffC
        rw [hHder m]
        simp only [hΦder]
        rfl
      have hs' : (s : ℂ) ∈ stripDom ρ := ofReal_mem_stripDom hρ hs
      rw [PhiOn_succ, PhiC_succ, cellCoeffOn, dysonOn, hgen,
        cellAvgInv_eq_khatOp ((hwidth _ hs').trans_lt hw')]

end Identification

/-- **Gevrey bound for the corrections** `Φₙ = PhiOn (Icc 0 1) H n` (derivatives within `[0,1]`):
`‖Φₙ^{(k)}(s)‖ ≤ C A^{n+k} (n+k)!` on `[0,1]`, with `C, A` depending only on `ρ, h, w'`. -/
theorem PhiOn_gevrey {ρ h w' : ℝ} (hρ : 0 < ρ) (hh : 0 ≤ h) (hw'0 : 0 ≤ w') (hw' : w' < 2 * π) :
    ∃ C A : ℝ, 0 ≤ C ∧ 0 < A ∧ ∀ {d : ℕ} [NeZero d] (H : ℂ → Matrix (Fin d) (Fin d) ℂ),
      DifferentiableOn ℂ H (stripDom ρ) →
      (∀ z ∈ stripDom ρ, star (H (starRingEnd ℂ z)) = H z) →
      (∀ z ∈ stripDom ρ, ‖deriv H z‖ ≤ h) → (∀ z ∈ stripDom ρ, ‖adL (H z)‖ ≤ w') →
      ∀ n k, ∀ s ∈ Icc (0 : ℝ) 1,
        ‖iteratedDerivWithin k (PhiOn (Icc 0 1) (fun t : ℝ ↦ H t) n) (Icc 0 1) s‖ ≤
          C * A ^ (n + k) * (n + k).factorial := by
  have hγ : 1 ≤ Real.exp (ρ * h) := Real.one_le_exp (mul_nonneg hρ.le hh)
  have hκ := one_le_khatScalar hw'0 hw'
  obtain ⟨Y, x, hY, hx, hνx⟩ := gevNu_geom hγ (mul_nonneg hρ.le hh) hκ
  set B := max (Real.exp 1) (1 / x) with hB
  have hB1 : Real.exp 1 ≤ B := le_max_left _ _
  have hB2 : 1 / x ≤ B := le_max_right _ _
  have hB0 : 0 < B := (Real.exp_pos 1).trans_le hB1
  refine ⟨Y, B / ρ, hY.le, by positivity, ?_⟩
  intro d _ H hHan hHsym hH' hwidth n k s hs
  have hG := PhiC_gevrey hρ hh hw'0 hw' hHan hHsym hH' hwidth n
  rw [PhiOn_eq_PhiC hρ hh hw'0 hw' hHan hHsym hH' hwidth n k s hs]
  set ν := gevNu (Real.exp (ρ * h)) (ρ * h) (khatScalar w') with hνdef
  have hν0 : 0 ≤ ν n := gevNu_nonneg (Real.exp_pos _).le (mul_nonneg hρ.le hh)
    (zero_le_one.trans hκ) n
  have hN := norm_iteratedDeriv_ofReal_le hρ hG.1 (by positivity) hG.2 k hs
  -- `‖Φₙ^{(k)}(s)‖ ρ^{n+k} ≤ e^k (n+k)! νₙ ≤ e^k (n+k)! Y x^{-n}`
  have hνn : ν n ≤ Y * (1 / x) ^ n := by
    have := hνx n
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hx n)]
    exact this
  have hfac0 : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hρn : 0 < ρ ^ (n + k) := pow_pos hρ _
  rw [← le_div_iff₀ hρn] at hN
  refine hN.trans ?_
  rw [div_le_iff₀ hρn]
  have hpow : Real.exp 1 ^ k * (1 / x) ^ n ≤ B ^ (n + k) := by
    rw [pow_add, mul_comm]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hB2 n)
      (pow_le_pow_left₀ (Real.exp_pos 1).le hB1 k) (by positivity) (by positivity)
  calc Real.exp 1 ^ k * ((n + k).factorial / n.factorial : ℝ) * (n.factorial * ν n)
      = (n + k).factorial * (Real.exp 1 ^ k * ν n) := by field_simp
    _ ≤ (n + k).factorial * (Real.exp 1 ^ k * (Y * (1 / x) ^ n)) := by gcongr
    _ = Y * (Real.exp 1 ^ k * (1 / x) ^ n) * (n + k).factorial := by ring
    _ ≤ Y * B ^ (n + k) * (n + k).factorial := by gcongr
    _ = Y * (B / ρ) ^ (n + k) * (n + k).factorial * ρ ^ (n + k) := by
        rw [div_pow]; field_simp

end RoundedClocksExt
