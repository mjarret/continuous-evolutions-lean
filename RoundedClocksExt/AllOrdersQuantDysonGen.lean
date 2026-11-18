/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersQuantGen
public import RoundedClocksExt.AllOrdersQuantDyson

/-!
# Dimension-free derivative bounds for the Dyson coefficients of the jet generators

Seventh brick of the dimension-free constants (FORKS F17). The generator bound
`norm_iteratedFDeriv_genJet_le` is made uniform in `|σ| ≤ 1/2` (`genBound w R m k`, depending only on
the width `w`, the table norm `R = ‖p.2‖`, `m` and `k`; monotonicity of the derivatives of a positive
series, `iteratedDeriv_scalarSeries_mono`), and fed into `norm_iteratedFDeriv_dysonG_param_le`: the
Dyson coefficients of the jet generators, as functions of the jet point `p`, satisfy
`‖D^k_p U_q(p, τ)‖ ≤ dysonBound (genBound w ‖p.2‖) q k` for `|τ| ≤ 1/2`
(`norm_iteratedFDeriv_dysonG_genJet_le`). This is the derivative bound of the map `G` in the jet
factorization `PhiOn D H (n+1) = -i κ̂(ad_H) ∘ G ∘ J` (`dysonOn_eq_jet`), before the κ̂ step and Faà di
Bruno within `D`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

/-- The derivatives of a positive series are increasing on `[0, 2π)`. -/
theorem iteratedDeriv_scalarSeries_mono {c : ℕ → ℝ} (hc : NonnegativeSeries c) (k : ℕ) {r₁ r₂ : ℝ}
    (h0 : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (h2 : r₂ < 2 * π) :
    iteratedDeriv k (scalarSeries c) r₁ ≤ iteratedDeriv k (scalarSeries c) r₂ := by
  have hpi := Real.pi_pos
  rw [iteratedDeriv_scalarSeries_eq_tsum_of_abs_lt hc k (abs_lt.mpr ⟨by linarith, by linarith⟩),
    iteratedDeriv_scalarSeries_eq_tsum_of_abs_lt hc k (abs_lt.mpr ⟨by linarith, h2⟩)]
  have hs : ∀ r, 0 ≤ r → r < 2 * π →
      Summable (fun n ↦ c (n + k) * ((n + k).descFactorial k : ℝ) * r ^ n) := by
    intro r hr0 hr
    have := (summable_descFactorial_mul_pow hc k hr0 hr).comp_injective (add_left_injective k)
    refine this.congr fun n ↦ ?_
    simp only [Function.comp_apply, Nat.add_sub_cancel]
  refine Summable.tsum_le_tsum (fun n ↦ ?_) (hs r₁ h0 (by linarith)) (hs r₂ (h0.trans h12) h2)
  have := hc.nonneg (n + k)
  gcongr

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem vJetCoeffSum_le_half (m : ℕ) {σ : ℝ} (hσ : |σ| ≤ 1 / 2) :
    vJetCoeffSum m σ ≤ vJetCoeffSum m (1 / 2) := by
  unfold vJetCoeffSum
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h0 : 0 ≤ |σ| := abs_nonneg σ
  gcongr

/-- The generator bound, uniform in `|σ| ≤ 1/2`: `genBound w R m k = Σ_{i≤k} C(k,i) i! (Σ_{j≤i} exp^{(j)}(w/2)) 2ⁱ ·
(vJetCoeffSum m (1/2) · R if i = k, (vJetCoeffSum m (1/2))^{k-i} otherwise)`. -/
def genBound (w R : ℝ) (m k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
    (i.factorial *
      (∑ j ∈ Finset.range (i + 1), iteratedDeriv j (scalarSeries expSeriesCoeff) (w / 2)) * 2 ^ i) *
    (if k - i = 0 then vJetCoeffSum m (1 / 2) * R else vJetCoeffSum m (1 / 2) ^ (k - i))

theorem genBound_nonneg {w R : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) (hR : 0 ≤ R) (m k : ℕ) :
    0 ≤ genBound w R m k := by
  unfold genBound
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hS : 0 ≤ ∑ j ∈ Finset.range (i + 1), iteratedDeriv j (scalarSeries expSeriesCoeff) (w / 2) :=
    Finset.sum_nonneg fun j _ ↦ iteratedDeriv_scalarSeries_nonneg nonnegativeSeries_expSeriesCoeff j
      (by positivity) (by linarith)
  have hV : 0 ≤ (if k - i = 0 then vJetCoeffSum m (1 / 2) * R else vJetCoeffSum m (1 / 2) ^ (k - i)) := by
    split_ifs
    · exact mul_nonneg (vJetCoeffSum_nonneg _ _) hR
    · exact pow_nonneg (vJetCoeffSum_nonneg _ _) _
  positivity

/-- **Uniform generator bound:** for `m ≥ 1`, `‖ad_{p.1}‖ ≤ w < 2π` and `|σ| ≤ 1/2`,
`‖D^k_p genJet N m (p, σ)‖ ≤ genBound w ‖zeroHead p.2‖ m k` (the entry `H(s)` of the table does not enter). -/
theorem norm_iteratedFDeriv_genJet_le_genBound [NeZero d] (N : ℕ) {m : ℕ} (hm : 1 ≤ m) {w : ℝ}
    (hw : w < 2 * π) {p : 𝕄 × (Fin N → Fin N → 𝕄)} (hp : ‖adL p.1‖ ≤ w) {σ : ℝ} (hσ : |σ| ≤ 1 / 2)
    (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun x ↦ genJet N m (x, σ)) p‖ ≤ genBound w ‖zeroHead p.2‖ m k := by
  have hw0 : 0 ≤ w := (ContinuousLinearMap.opNorm_nonneg _).trans hp
  have hσ0 : 0 ≤ |σ| := abs_nonneg σ
  refine (norm_iteratedFDeriv_genJet_le N m hw hp hσ k).trans ?_
  unfold genBound
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hS : (∑ j ∈ Finset.range (i + 1), iteratedDeriv j (scalarSeries expSeriesCoeff) (|σ| * w)) ≤
      ∑ j ∈ Finset.range (i + 1), iteratedDeriv j (scalarSeries expSeriesCoeff) (w / 2) :=
    Finset.sum_le_sum fun j _ ↦ iteratedDeriv_scalarSeries_mono nonnegativeSeries_expSeriesCoeff j
      (by positivity) (by nlinarith) (by linarith)
  have hS0 : 0 ≤ ∑ j ∈ Finset.range (i + 1), iteratedDeriv j (scalarSeries expSeriesCoeff) (|σ| * w) :=
    Finset.sum_nonneg fun j _ ↦ iteratedDeriv_scalarSeries_nonneg nonnegativeSeries_expSeriesCoeff j
      (by positivity) (by nlinarith)
  have hS0' : 0 ≤ ∑ j ∈ Finset.range (i + 1), iteratedDeriv j (scalarSeries expSeriesCoeff) (w / 2) :=
    hS0.trans hS
  have hV0 : 0 ≤ vJetBound m σ p (k - i) := by
    unfold vJetBound
    split_ifs
    · exact norm_nonneg _
    · exact pow_nonneg (vJetCoeffSum_nonneg m σ) _
  have hV : vJetBound m σ p (k - i) ≤
      (if k - i = 0 then vJetCoeffSum m (1 / 2) * ‖zeroHead p.2‖ else vJetCoeffSum m (1 / 2) ^ (k - i)) := by
    unfold vJetBound
    split_ifs
    · exact (norm_vJet_le' p.2 hm σ).trans
        (mul_le_mul_of_nonneg_right (vJetCoeffSum_le_half m hσ) (norm_nonneg _))
    · exact pow_le_pow_left₀ (vJetCoeffSum_nonneg m σ) (vJetCoeffSum_le_half m hσ) _
  gcongr

/-- **Derivative bounds for the Dyson coefficients of the jet generators, dimension-free:** for
`‖ad_{p.1}‖ ≤ w < 2π` and `|τ| ≤ 1/2`, `‖D^k_p U_q(p, τ)‖ ≤ dysonBound (genBound w ‖zeroHead p.2‖) q k`. -/
theorem norm_iteratedFDeriv_dysonG_genJet_le [NeZero d] (N : ℕ) {w : ℝ} (hw : w < 2 * π)
    {p : 𝕄 × (Fin N → Fin N → 𝕄)} (hp : ‖adL p.1‖ ≤ w) :
    ∀ q k, ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      ‖iteratedFDeriv ℝ k (fun x ↦ dysonG (fun m τ ↦ genJet N m (x, τ)) q τ) p‖ ≤
        dysonBound (genBound w ‖zeroHead p.2‖) q k :=
  have hw0 : 0 ≤ w := (ContinuousLinearMap.opNorm_nonneg _).trans hp
  norm_iteratedFDeriv_dysonG_param_le (g := fun m r ↦ genJet N m r) (fun m ↦ contDiff_genJet N m)
    (genBound_nonneg hw0 hw (norm_nonneg _))
    (fun m k hm σ hσ ↦ norm_iteratedFDeriv_genJet_le_genBound N hm hw hp
      (abs_le.mpr ⟨by linarith [hσ.1], hσ.2⟩) k)

end RoundedClocksExt
