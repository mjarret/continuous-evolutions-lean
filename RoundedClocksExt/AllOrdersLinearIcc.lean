/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersLinearLocal
public import RoundedClocksExt.AllOrdersIntervalExt

/-!
# The linear identity for `H ∈ C^∞[0,1]` (one-sided derivatives at the ends)

`linear_identity_coeff_Icc` asks for `H` smooth and Hermitian on all of `ℝ`. Here `H` is given on `[0,1]` only:
`C^∞` on `[0,1]` (derivatives within `[0,1]`), Hermitian and non-aliased there. A `C^∞[0,1]` function has bounded
derivatives on `[0,1]` (compactness), so the Borel-lemma extension `intervalExt` of `AllOrdersIntervalExt` is a
`C^∞` function on `ℝ` equal to `H` on `[0,1]`; its Hermitian part is still equal to `H` there. The corrections and
the coefficients built on `[0,1]` read `H` only on `[0,1]` (`PhiOn_congrH`, `vCoeffOn_congrH`).

* `exists_contDiff_hermitian_extension_Icc`: a `C^∞[0,1]` Hermitian family extends to a `C^∞` family on `ℝ`,
  Hermitian everywhere.
* `linear_identity_coeff_Icc'`: the linear identity (Theorem `thm:linid`) for `H ∈ C^∞[0,1]`.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff NNReal
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- A `C^∞[0,1]` function has every derivative (within `[0,1]`) bounded on `[0,1]`. -/
theorem exists_jet_bounds_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : ℝ → E}
    (hG : ContDiffOn ℝ ∞ G (Icc 0 1)) :
    ∃ A : ℕ → ℝ≥0, ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin k G (Icc 0 1) s‖ ≤ A k := by
  have h : ∀ k : ℕ, ∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin k G (Icc 0 1) s‖ ≤ C := fun k ↦
    isCompact_Icc.exists_bound_of_continuousOn
      (hG.continuousOn_iteratedDerivWithin (by exact_mod_cast le_top) (uniqueDiffOn_Icc zero_lt_one))
  choose C hC using h
  exact ⟨fun k ↦ (C k).toNNReal, fun k s hs ↦ (hC k s hs).trans (Real.le_coe_toNNReal _)⟩

/-- **Smooth Hermitian extension.** A family `H ∈ C^∞[0,1]`, Hermitian on `[0,1]`, extends to a `C^∞` family on `ℝ`
that is Hermitian everywhere (the Hermitian part of the Borel-lemma extension `intervalExt`). -/
theorem exists_contDiff_hermitian_extension_Icc {H : ℝ → 𝕄} (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) :
    ∃ G : ℝ → 𝕄, ContDiff ℝ ∞ G ∧ (∀ s, (G s).IsHermitian) ∧ ∀ s ∈ Icc (0 : ℝ) 1, G s = H s := by
  obtain ⟨A, hA⟩ := exists_jet_bounds_Icc hsm
  set g := intervalExt A H
  have hg : ContDiff ℝ ∞ g := contDiff_intervalExt hsm hA
  refine ⟨fun s ↦ (1 / 2 : ℝ) • (g s + star (g s)), ?_, fun s ↦ ?_, fun s hs ↦ ?_⟩
  · exact (contDiff_const (c := (1 / 2 : ℝ))).smul (hg.add ((starL' ℝ : 𝕄 ≃L[ℝ] 𝕄).contDiff.comp hg))
  · show star ((1 / 2 : ℝ) • (g s + star (g s))) = (1 / 2 : ℝ) • (g s + star (g s))
    rw [star_smul, star_add, star_star, star_trivial, add_comm]
  · show (1 / 2 : ℝ) • (g s + star (g s)) = H s
    have hs' : star (H s) = H s := (hH s hs).eq
    rw [show g s = H s from intervalExt_eq hs, hs', ← two_smul ℝ (H s), smul_smul]
    norm_num

/-- **Theorem `thm:linid` for `H ∈ C^∞[0,1]`.** For `H` `C^∞` on `[0,1]` (one-sided derivatives at the ends),
Hermitian on `[0,1]`, with `S(ad_{H(s)})` invertible for `s ∈ [0,1]` (non-aliasing on `[0,1]`), the corrections
`Φ = PhiOn [0,1] H` satisfy at every order `m ≥ 1` and every `s ∈ [0,1]`

    e^{(i/2) ad_H} κ_m(s, ½) − e^{−(i/2) ad_H} κ_m(s, −½) = δ_{m,1} S(ad_H) H'(s).

No width bound; nothing is assumed about `H` off `[0,1]`. -/
theorem linear_identity_coeff_Icc' [NeZero d] {H : ℝ → 𝕄} (hH : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hherm : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s)))
    {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    conjH (H s) (vCoeffOn (Icc 0 1) H (PhiOn (Icc 0 1) H) m s (1 / 2)) (1 / 2)
        - conjH (H s) (vCoeffOn (Icc 0 1) H (PhiOn (Icc 0 1) H) m s (-1 / 2)) (-1 / 2)
      = if m = 1 then cellAvg (H s) (derivWithin H (Icc 0 1) s) else 0 := by
  obtain ⟨G, hG, hGh, hGH⟩ := exists_contDiff_hermitian_extension_Icc hH hherm
  have heq : EqOn G H (Icc 0 1) := hGH
  have key := linear_identity_coeff_Icc hG hGh (fun r hr ↦ heq hr ▸ hunit r hr) hm hs
  have hv : ∀ τ, vCoeffOn (Icc 0 1) G (PhiOn (Icc 0 1) G) m s τ =
      vCoeffOn (Icc 0 1) H (PhiOn (Icc 0 1) H) m s τ := fun τ ↦ by
    rw [vCoeffOn_congrH heq _ m hs τ]
    unfold vCoeffOn
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [iteratedDerivWithin_congr (PhiOn_congrH heq l) hs]
  have hd : derivWithin G (Icc 0 1) s = derivWithin H (Icc 0 1) s := by
    rw [← iteratedDerivWithin_one, ← iteratedDerivWithin_one, iteratedDerivWithin_congr heq hs]
  rw [hv, hv, hd, heq hs] at key
  exact key

end RoundedClocksExt
