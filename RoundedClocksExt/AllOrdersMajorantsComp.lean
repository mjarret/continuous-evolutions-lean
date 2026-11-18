/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersMajorantsOpNorm

/-!
# Derivatives of `s ↦ g(f(s))` for the operator series `g`: the chain-rule bound

Second brick of the dimension-free constants (FORKS F17). With the operator-norm form of Lemma `maj`
(`norm_iteratedFDeriv_wordSeries_nil_le`: `‖D^i g(M)‖ ≤ g^{(i)}(r)` for `‖M‖ ≤ r < 2π`) and
Mathlib's bound for the iterated derivative of a composition (`norm_iteratedFDerivWithin_comp_le`,
Faà di Bruno in the crude form `‖D^n (g ∘ f)‖ ≤ n! C Dⁿ`), the `n`-th derivative of
`s ↦ g(f(s))` is bounded by `n! (Σ_{i≤n} g^{(i)}(r)) Dⁿ` whenever `‖f(x)‖ ≤ r < 2π` and
`‖D^i f(x)‖ ≤ Dⁱ` for `1 ≤ i ≤ n` (`norm_iteratedFDerivWithin_wordSeries_comp_le`, any Banach
algebra and any parameter space). The instantiation on the operator algebra `𝕄 →L[ℂ] 𝕄` of the matrices (a curve `f : ℝ → 𝕄 →L[ℂ] 𝕄`,
`ContDiffOn ℝ n f s`) hits the known typeclass timeout of that type at the statement itself (pass 7);
the next brick should instantiate through the generic `A` with the matrix facts passed as arguments
(as `norm_iteratedFDeriv_algebraSeries_le` does for a single point), and use `f(s) = ad_{H(s)}` with
`‖D^i f‖ ≤ 2‖H^{(i)}‖`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

/-- `g^{(i)}(r) ≥ 0` for `0 ≤ r < 2π` and nonnegative coefficients. -/
theorem iteratedDeriv_scalarSeries_nonneg {c : ℕ → ℝ} (hc : NonnegativeSeries c) (i : ℕ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < 2 * π) : 0 ≤ iteratedDeriv i (scalarSeries c) r := by
  rw [iteratedDeriv_scalarSeries_eq_tsum_of_abs_lt hc i (abs_lt.mpr ⟨by linarith, hr⟩)]
  exact tsum_nonneg fun n ↦ by have := hc.nonneg (n + i); positivity

section WordOp

variable {A : Type*} [NormedRing A] [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
  [CompleteSpace A]

/-- **The chain-rule bound for the operator series:** if `f` maps `s` into the ball `‖·‖ < 2π`,
`‖f(x)‖ ≤ r < 2π` and `‖D^i f(x)‖ ≤ Dⁱ` for `1 ≤ i ≤ n`, then
`‖D^n (g ∘ f)(x)‖ ≤ n! (Σ_{i≤n} g^{(i)}(r)) Dⁿ`, `g(M) = Σₙ cₙ Mⁿ`. -/
theorem norm_iteratedFDerivWithin_wordSeries_comp_le {c : ℕ → ℝ} (hc : NonnegativeSeries c)
    (h1 : ‖(1 : A)‖ ≤ 1)
    (h0 : ContDiffOn ℝ ∞ (fun y : A ↦ wordSeries c y []) (Metric.ball 0 (2 * π)))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → A} {s : Set E} {x : E} {n : ℕ}
    (hf : ContDiffOn ℝ n f s) (hs : UniqueDiffOn ℝ s) (hst : MapsTo f s (Metric.ball 0 (2 * π)))
    (hx : x ∈ s) {r D : ℝ} (hfx : ‖f x‖ ≤ r) (hr : r < 2 * π)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDerivWithin ℝ i f s x‖ ≤ D ^ i) :
    ‖iteratedFDerivWithin ℝ n (fun y ↦ wordSeries c (f y) []) s x‖ ≤
      n.factorial * (∑ i ∈ Finset.range (n + 1), iteratedDeriv i (scalarSeries c) r) * D ^ n := by
  have hopen : IsOpen (Metric.ball (0 : A) (2 * π)) := Metric.isOpen_ball
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hfx
  have h := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := fun y : A ↦ wordSeries c y []) (f := f)
    (t := Metric.ball 0 (2 * π)) (N := (n : WithTop ℕ∞)) (h0.of_le (by exact_mod_cast le_top)) hf
    le_rfl hopen.uniqueDiffOn hs hst hx
    (C := ∑ i ∈ Finset.range (n + 1), iteratedDeriv i (scalarSeries c) r) (D := D) ?_ hD
  · exact h
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen i hopen (hst hx)]
    refine (norm_iteratedFDeriv_wordSeries_nil_le hc h1 h0 (mem_ball_zero_iff.mp (hst hx)) i).trans
      ?_
    refine (tsum_descFactorial_le_iteratedDeriv_scalarSeries hc i (norm_nonneg _) hfx hr).trans ?_
    exact Finset.single_le_sum (f := fun i ↦ iteratedDeriv i (scalarSeries c) r)
      (fun j _ ↦ iteratedDeriv_scalarSeries_nonneg hc j hr0 hr) (Finset.mem_range.mpr (by omega))

end WordOp

end RoundedClocksExt
