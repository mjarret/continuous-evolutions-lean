/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersMajorantsRadius

/-!
# Lemma `maj`, operator-norm form: `‖D^k g(M)‖ ≤ g^{(k)}(‖M‖)`

The mixed-direction form of Lemma `maj` (`lemma_maj`, `lemma_maj_radius`) bounds the `k`-th Fréchet
derivative of the affine parametrization `t ↦ g(ad_{A + Σ tᵢ Bᵢ})` on the standard basis. For the
quantitative regularity of the corrections (the dimension-free constants of Theorem `all`, FORKS
F17) one needs the bound on the FULL `k`-th Fréchet derivative of the operator series
`M ↦ g(M) = Σₙ cₙ Mⁿ` on a Banach algebra, as a multilinear map:
`‖D^k g(M)‖ ≤ Σₙ cₙ n!/(n-k)! ‖M‖^{n-k} = g^{(k)}(‖M‖)` (`norm_iteratedFDeriv_wordSeries_nil_le`,
`norm_iteratedFDeriv_algebraSeries_le`). This is the first brick of F17: with Mathlib's
`norm_iteratedFDeriv_comp_le` it bounds the `s`-derivatives of `s ↦ κ̂(ad_{H(s)})` by the derivative
bounds of `H` alone.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

section WordOp

variable {A : Type*} [NormedRing A] [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
  [CompleteSpace A]

/-- The `k`-th Fréchet derivative of `M ↦ Σₙ cₙ Mⁿ` at `M`, applied to `X₁, …, X_k`, is the word
series `wordSeries c M [X₁, …, X_k]` (the sum over all words with one factor `Xᵢ` for each `i`). -/
theorem iteratedFDeriv_wordSeries_nil {c : ℕ → ℝ} (hc : NonnegativeSeries c) (h1 : ‖(1 : A)‖ ≤ 1)
    (h0 : ContDiffOn ℝ ∞ (fun y : A ↦ wordSeries c y []) (Metric.ball 0 (2 * π))) {M : A}
    (hM : ‖M‖ < 2 * π) (k : ℕ) (m : Fin k → A) :
    iteratedFDeriv ℝ k (fun y : A ↦ wordSeries c y []) M m = wordSeries c M (List.ofFn m) := by
  have h := iteratedFDeriv_of_hasFDerivAt_family (E := A) (F := A) (W := A) Metric.isOpen_ball
    (fun L y ↦ wordSeries c y L) (fun L y ↦ wordSeriesCLM c y L) id
    (fun L ↦ contDiffOn_wordSeries hc h1 h0 L)
    (fun L y hy ↦ hasFDerivAt_wordSeries hc h1 (mem_ball_zero_iff.mp hy) L)
    (fun L y hy v ↦ by rw [wordSeriesCLM_apply hc h1 (mem_ball_zero_iff.mp hy)]; rfl)
    k [] M (mem_ball_zero_iff.mpr hM) m
  simpa using h

/-- **Lemma `maj`, operator-norm form, in any Banach algebra:** for `‖M‖ < 2π`,
`‖D^k (Σₙ cₙ Mⁿ)‖ ≤ Σₙ cₙ n!/(n-k)! ‖M‖^{n-k}`. -/
theorem norm_iteratedFDeriv_wordSeries_nil_le {c : ℕ → ℝ} (hc : NonnegativeSeries c)
    (h1 : ‖(1 : A)‖ ≤ 1)
    (h0 : ContDiffOn ℝ ∞ (fun y : A ↦ wordSeries c y []) (Metric.ball 0 (2 * π))) {M : A}
    (hM : ‖M‖ < 2 * π) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun y : A ↦ wordSeries c y []) M‖ ≤
      ∑' n, c n * (n.descFactorial k : ℝ) * ‖M‖ ^ (n - k) := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (tsum_nonneg fun n ↦ by have := hc.nonneg n; positivity) fun m ↦ ?_
  rw [iteratedFDeriv_wordSeries_nil hc h1 h0 hM k m]
  have := norm_wordSeries_le hc h1 hM (List.ofFn m)
  rwa [List.length_ofFn, normProd, List.map_ofFn, List.prod_ofFn] at this

end WordOp

/-! ## The scalar form `g^{(k)}(r)` -/

/-- `Σₙ cₙ n!/(n-k)! ‖M‖^{n-k} ≤ g^{(k)}(r)` for `‖M‖ ≤ r < 2π`. -/
theorem tsum_descFactorial_le_iteratedDeriv_scalarSeries {c : ℕ → ℝ} (hc : NonnegativeSeries c)
    (k : ℕ) {x r : ℝ} (hx0 : 0 ≤ x) (hxr : x ≤ r) (hr : r < 2 * π) :
    (∑' n, c n * (n.descFactorial k : ℝ) * x ^ (n - k)) ≤ iteratedDeriv k (scalarSeries c) r := by
  have hr0 : 0 ≤ r := hx0.trans hxr
  have hmono : (∑' n, c n * (n.descFactorial k : ℝ) * x ^ (n - k)) ≤
      ∑' n, c n * (n.descFactorial k : ℝ) * r ^ (n - k) := by
    refine Summable.tsum_le_tsum (fun n ↦ ?_)
      (summable_descFactorial_mul_pow hc k hx0 (hxr.trans_lt hr))
      (summable_descFactorial_mul_pow hc k hr0 hr)
    have := hc.nonneg n
    gcongr
  have hre : (∑' n, c n * (n.descFactorial k : ℝ) * r ^ (n - k)) =
      iteratedDeriv k (scalarSeries c) r := by
    rw [iteratedDeriv_scalarSeries_eq_tsum_of_abs_lt hc k (abs_lt.mpr ⟨by linarith, hr⟩),
      ← (summable_descFactorial_mul_pow hc k hr0 hr).sum_add_tsum_nat_add k]
    have hz : ∑ i ∈ Finset.range k, (c i * (i.descFactorial k : ℝ) * r ^ (i - k)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hi), Nat.cast_zero, mul_zero,
          zero_mul]
    rw [hz, zero_add]
    exact tsum_congr fun n ↦ by rw [Nat.add_sub_cancel]
  exact hmono.trans_eq hre

/-! ## On the operator algebra of the matrices -/

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **Lemma `maj`, operator-norm form, on `𝕄 →L[ℂ] 𝕄`:** for `‖M‖ ≤ r < 2π`,
`‖D^k g(M)‖ ≤ g^{(k)}(r)`, `g(M) = Σₙ cₙ Mⁿ` the library's `algebraSeries` (so `g(ad_X) Y = commutatorSeries c X Y`). -/
theorem norm_iteratedFDeriv_algebraSeries_le [NeZero d] {c : ℕ → ℝ} (hc : NonnegativeSeries c)
    {M : 𝕄 →L[ℂ] 𝕄} {r : ℝ} (hM : ‖M‖ ≤ r) (hr : r < 2 * π) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (algebraSeries c : (𝕄 →L[ℂ] 𝕄) → (𝕄 →L[ℂ] 𝕄)) M‖ ≤
      iteratedDeriv k (scalarSeries c) r := by
  haveI : IsBoundedSMul ℝ (𝕄 →L[ℂ] 𝕄) := NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := 𝕄 →L[ℂ] 𝕄)
  haveI : IsScalarTower ℝ (𝕄 →L[ℂ] 𝕄) (𝕄 →L[ℂ] 𝕄) :=
    ⟨fun r f g ↦ ContinuousLinearMap.ext fun x ↦ by
      simp only [smul_eq_mul, ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply]⟩
  haveI : SMulCommClass ℝ (𝕄 →L[ℂ] 𝕄) (𝕄 →L[ℂ] 𝕄) :=
    ⟨fun r f g ↦ ContinuousLinearMap.ext fun x ↦ by
      simp only [smul_eq_mul, ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.map_smul_of_tower]⟩
  have h1 : ‖(1 : 𝕄 →L[ℂ] 𝕄)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hnil : ∀ N : 𝕄 →L[ℂ] 𝕄, wordSeries c N [] = algebraSeries c N := by
    intro N
    unfold wordSeries algebraSeries
    exact tsum_congr fun n ↦ by rw [wordCoeff_nil, complex_smul_eq_real_smul]
  have hsm0 : ContDiffOn ℝ ∞ (fun N : 𝕄 →L[ℂ] 𝕄 ↦ wordSeries c N []) (Metric.ball 0 (2 * π)) :=
    (contDiffOn_algebraSeries_real (E := 𝕄) hc).congr fun N _ ↦ hnil N
  have hfun : (algebraSeries c : (𝕄 →L[ℂ] 𝕄) → (𝕄 →L[ℂ] 𝕄)) = fun N ↦ wordSeries c N [] :=
    funext fun N ↦ (hnil N).symm
  rw [hfun]
  have hM' : ‖M‖ < 2 * π := hM.trans_lt hr
  refine (norm_iteratedFDeriv_wordSeries_nil_le hc h1 hsm0 hM' k).trans ?_
  exact tsum_descFactorial_le_iteratedDeriv_scalarSeries hc k (ContinuousLinearMap.opNorm_nonneg M)
    hM hr

end RoundedClocksExt
