/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersLinearCoef
public import RoundedClocksExt.AllOrdersJetLocality
public import RoundedClocksExt.AllOrdersDiscreteNFLocal

/-!
# Target G1: the linear identity under non-aliasing on `[0,1]` only

`linear_identity_coeff` asks for non-aliasing (`S(ad_{H(s)})` invertible) at every `s ∈ ℝ`. Here it is asked only on
`[0,1]`, and the identity is stated for the corrections built on `[0,1]` (derivatives within
`[0,1]`, one-sided at the ends). Invertibility is open, so it holds on some `[−δ, 1+δ]`; composing with a smooth `ψ` equal to the identity on
`[0,1]` with values there gives a family invertible everywhere with the same jets on `[0,1]` (`PhiOn_jet_locality`).

* `exists_isUnit_cthickening`: invertibility on `[0,1]` spreads to `[−δ, 1+δ]`;
* `linear_identity_coeff_Icc`: the coefficient identity at every order and every `s ∈ [0,1]`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- Invertibility of `S(ad_{H(s)})` on `[0,1]` spreads to some `[−δ, 1+δ]` for continuous `H`. -/
theorem exists_isUnit_cthickening {H : ℝ → 𝕄} (hH : Continuous H)
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s))) :
    ∃ δ > 0, ∀ s ∈ Icc (-δ) (1 + δ), IsUnit (cellAvgL (H s)) := by
  have hG : IsOpen {s : ℝ | IsUnit (cellAvgL (H s))} :=
    (Units.isOpen (R := 𝕄 →L[ℝ] 𝕄)).preimage ((contDiff_cellAvgL_mat (d := d)).continuous.comp hH)
  obtain ⟨δ, hδ, hδG⟩ := isCompact_Icc.exists_cthickening_subset_open hG hunit
  refine ⟨δ, hδ, fun s hs ↦ hδG ?_⟩
  obtain ⟨h0, h1⟩ := hs
  by_cases a : s < 0
  · refine Metric.mem_cthickening_of_dist_le s 0 δ _ ⟨le_rfl, zero_le_one⟩ ?_
    rw [Real.dist_eq, abs_le]; constructor <;> linarith
  by_cases b : 1 < s
  · refine Metric.mem_cthickening_of_dist_le s 1 δ _ ⟨zero_le_one, le_rfl⟩ ?_
    rw [Real.dist_eq, abs_le]; constructor <;> linarith
  exact Metric.self_subset_cthickening _ ⟨not_lt.mp a, not_lt.mp b⟩

/-- **Proposition `prop:coef` on `[0,1]` (Lean).** For `H` `C^∞` and Hermitian with `S(ad_{H(s)})` invertible only
for `s ∈ [0,1]` (non-aliasing on `[0,1]`), the corrections `Φ = PhiOn [0,1] H` built on `[0,1]` satisfy the linear
identity at every order `m ≥ 1` and every `s ∈ [0,1]` (derivatives within `[0,1]`):

    e^{(i/2) ad_H} κ_m(s, ½) − e^{−(i/2) ad_H} κ_m(s, −½) = δ_{m,1} S(ad_H) H'(s).

No width bound. -/
theorem linear_identity_coeff_Icc [NeZero d] {H : ℝ → 𝕄} (hH : ContDiff ℝ ∞ H)
    (hherm : ∀ s, (H s).IsHermitian) (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s)))
    {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    conjH (H s) (vCoeffOn (Icc 0 1) H (PhiOn (Icc 0 1) H) m s (1 / 2)) (1 / 2)
        - conjH (H s) (vCoeffOn (Icc 0 1) H (PhiOn (Icc 0 1) H) m s (-1 / 2)) (-1 / 2)
      = if m = 1 then cellAvg (H s) (derivWithin H (Icc 0 1) s) else 0 := by
  obtain ⟨δ, hδ, hδu⟩ := exists_isUnit_cthickening hH.continuous hunit
  obtain ⟨ψ, hψ, hψid, hψr⟩ := exists_smooth_clamp hδ
  set Ht : ℝ → 𝕄 := fun r ↦ H (ψ r) with hHtdef
  have hHt : ContDiff ℝ ∞ Ht := hH.comp hψ
  have hI : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have heq : EqOn Ht H (Icc 0 1) := fun r hr ↦ by simp only [hHtdef, hψid r hr]
  -- the jets of `H` within `[0,1]` are the jets of `Ht` at points of `[0,1]`
  have hjetH : ∀ k, iteratedDerivWithin k H (Icc 0 1) s = iteratedDerivWithin k Ht univ s := fun k ↦ by
    rw [iteratedDerivWithin_univ, ← iteratedDerivWithin_congr heq hs,
      iteratedDerivWithin_eq_iteratedDeriv hI ((hHt.of_le (by exact_mod_cast le_top)).contDiffAt) hs]
  have hloc := PhiOn_jet_locality hI uniqueDiffOn_univ hH.contDiffOn hHt.contDiffOn
    hunit (fun r _ ↦ hδu (ψ r) (hψr r)) hs (mem_univ s) (N := m) (fun k _ ↦ hjetH k)
  have key := linear_identity_coeff (H := Ht) hHt (fun r ↦ hherm (ψ r)) (fun r ↦ hδu (ψ r) (hψr r)) hm s
  have hv : ∀ τ, vCoeff Ht (PhiOn univ Ht) m s τ = vCoeffOn (Icc 0 1) H (PhiOn (Icc 0 1) H) m s τ := fun τ ↦ by
    rw [← vCoeffOn_univ]
    unfold vCoeffOn
    rw [← hjetH m]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    rw [hloc l (m - l) (by omega)]
  have hs' : Ht s = H s := heq hs
  have hd : deriv Ht s = derivWithin H (Icc 0 1) s := by
    have := hjetH 1
    rw [iteratedDerivWithin_one, iteratedDerivWithin_univ, iteratedDeriv_one] at this
    exact this.symm
  rw [hv, hv, hs', hd] at key
  exact key

end RoundedClocksExt
