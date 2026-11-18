/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import UnitaryProducts.Corrector.FrameOperator

/-!
# The closed form of $\mathcal N$, and $\mathcal N(\mathrm{ad}_h)$ in an eigenbasis

## Declarations

- `frameBound_abs_eq_frameMult`
- `frameBound_zero`
- `frameMult`
- `entryCLM`
- `adL_pow_entry`
- `adL_series_entry`
- `frameOp_entry`
- `ad_power_eigenbasis_entry`
- `frameOp_eq_eigenbasis`
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator
open Real

noncomputable section

namespace UnitaryProducts.Corrector

/-- The paper's definition (eq:N-def, §4.1) of $\mathcal N$:
$(1 - (x/2)\cot(x/2))/x^2$, with its limit $1/12$ at $x = 0$. It equals
$\sum_{n \ge 1} 2/(4\pi^2n^2 - x^2)$ off $2\pi\mathbb Z \setminus \{0\}$
(`frameMult_eq_partialFractions`, `Comparison/UnitSteps.lean`) and `frameBound |x|` for
$|x| < 2\pi$ (`frameBound_abs_eq_frameMult`). At a pole $x = 2\pi n$, $n \ne 0$, Lean's `cot` is
$\cos/\sin$ with $\cos/0 = 0$, so `frameMult x` $= 1/x^2$ there: a junk value, where the paper's
$\mathcal N$ is undefined. -/
def frameMult (x : ℝ) : ℝ :=
  if x = 0 then 1 / 12 else (1 - (x / 2) * Real.cot (x / 2)) / x ^ 2

/-- The constant term is the Basel partial-fraction sum. -/
theorem frameBound_zero : frameBound 0 = 1 / 12 := by
  rw [frameBound, tsum_eq_single 0]
  · simpa only [pow_zero, mul_one] using frameCoeff_zero
  · intro n hn
    simp [zero_pow hn]

/-- The positive coefficient series is real on the real axis and even. -/
theorem positiveFrameSeries_ofReal (x : ℝ) :
    positiveFrameSeries (x : ℂ) = (frameBound |x| : ℂ) := by
  rw [positiveFrameSeries, frameBound, Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [(even_two_mul k).pow_abs]
    simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow]
  · simp only [frameCoeff_odd, Complex.ofReal_zero, zero_smul, zero_mul]

/-- **The majorant is the multiplier's closed form**: `𝔫(|x|) = θ(x)` for `|x| < 2π`. -/
theorem frameBound_abs_eq_frameMult {x : ℝ} (hx : |x| < 2 * π) :
    frameBound |x| = frameMult x := by
  unfold frameMult
  split_ifs with h0
  · rw [h0, abs_zero, frameBound_zero]
  · rcases lt_or_gt_of_ne h0 with hneg | hpos
    · rw [abs_of_neg hneg] at hx ⊢
      rw [frameBound_eq_closedForm (by linarith) hx, neg_div, Real.cot_eq_cos_div_sin,
        Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg]
      ring
    · rw [abs_of_pos hpos] at hx ⊢
      exact frameBound_eq_closedForm hpos hx

end UnitaryProducts.Corrector

namespace UnitaryProducts

open UnitaryProducts.Corrector Complex Matrix Set

variable {d : ℕ}

local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The `(a, b)` entry as a continuous linear functional. -/
def entryCLM (a b : Fin d) : 𝕄 →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ a b)

-- candidates for the framework

/-- The eigenvector unitary of a Hermitian matrix diagonalizes it. -/
theorem star_eigenvectorUnitary_mul_mul {Ω : 𝕄} (hΩ : Ω.IsHermitian) :
    star (hΩ.eigenvectorUnitary : 𝕄) * Ω * hΩ.eigenvectorUnitary =
      diagonal (fun p ↦ (hΩ.eigenvalues p : ℂ)) := by
  simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star]
    using hΩ.conjStarAlgAut_star_eigenvectorUnitary

/-- In any unitary eigenbasis `U` of `Ω`, `ad_Ω^n` multiplies the `(p, q)` entry by
`(λ_p − λ_q)^n`. -/
theorem adL_pow_entry {Ω : 𝕄} (U : Matrix.unitaryGroup (Fin d) ℂ) (ev : Fin d → ℝ)
    (hdiag : star (U : 𝕄) * Ω * (U : 𝕄) = diagonal (fun p ↦ (ev p : ℂ))) (E : 𝕄) (n : ℕ)
    (p q : Fin d) :
    (star (U : 𝕄) * (adL Ω ^ n) E * (U : 𝕄)) p q =
      ((ev p - ev q : ℝ) : ℂ) ^ n * (star (U : 𝕄) * E * (U : 𝕄)) p q := by
  let e := Unitary.conjStarAlgAut ℂ 𝕄 (star U)
  have he (X : 𝕄) : e X = star (U : 𝕄) * X * (U : 𝕄) := by
    simp only [e, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star]
  have hΩe : e Ω = diagonal (fun p ↦ (ev p : ℂ)) := (he Ω).trans hdiag
  simp only [← he]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, adL_apply, map_sub, map_mul, map_mul, hΩe]
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [ih, pow_succ]
    push_cast
    ring

/-- **A power series in `ad_Ω`, entrywise.** In any unitary eigenbasis of `Ω`, a convergent
series `Σ aₙ ad_Ωⁿ` multiplies the `(p, q)` entry by the scalar series `Σ aₙ (λ_p − λ_q)ⁿ`. -/
theorem adL_series_entry {Ω : 𝕄} {a : ℕ → ℂ} (hs : Summable fun n ↦ a n • adL Ω ^ n)
    (U : Matrix.unitaryGroup (Fin d) ℂ) (ev : Fin d → ℝ)
    (hdiag : star (U : 𝕄) * Ω * (U : 𝕄) = diagonal (fun p ↦ (ev p : ℂ))) (E : 𝕄) (p q : Fin d) :
    (star (U : 𝕄) * (∑' n, a n • adL Ω ^ n) E * (U : 𝕄)) p q =
      (∑' n, a n * ((ev p - ev q : ℝ) : ℂ) ^ n) * (star (U : 𝕄) * E * (U : 𝕄)) p q := by
  let L : (𝕄 →L[ℂ] 𝕄) →L[ℂ] ℂ := (entryCLM p q).comp
    ((ContinuousLinearMap.mulLeftRight ℂ 𝕄 (star (U : 𝕄)) U).comp (ContinuousLinearMap.apply ℂ 𝕄 E))
  have hL (T : 𝕄 →L[ℂ] 𝕄) : L T = (star (U : 𝕄) * T E * (U : 𝕄)) p q := rfl
  rw [← hL, L.map_tsum hs, ← tsum_mul_right]
  refine tsum_congr fun n ↦ ?_
  rw [map_smul, hL, adL_pow_entry U ev hdiag, smul_eq_mul]
  exact (mul_assoc _ _ _).symm

/-- The frame series `N(ad_Ω)` multiplies the `(p, q)` entry of any unitary eigenbasis by
`N(λ_p − λ_q)`. -/
theorem frameOp_entry [NeZero d] {Ω : 𝕄} (ha : ‖adL Ω‖ < 2 * π)
    (U : Matrix.unitaryGroup (Fin d) ℂ) (ev : Fin d → ℝ)
    (hdiag : star (U : 𝕄) * Ω * (U : 𝕄) = diagonal (fun p ↦ (ev p : ℂ))) (E : 𝕄) {p q : Fin d}
    (hpq : |ev p - ev q| < 2 * π) :
    (star (U : 𝕄) * frameOp Ω E * (U : 𝕄)) p q =
      (frameMult (ev p - ev q) : ℂ) * (star (U : 𝕄) * E * (U : 𝕄)) p q := by
  have hs : Summable (fun n : ℕ ↦ (frameCoeff n : ℂ) • adL Ω ^ n) :=
    (summable_norm_positiveFrameSeries (adL Ω) ha).of_norm
  rw [frameOp, positiveFrameSeries, adL_series_entry hs U ev hdiag, ← frameBound_abs_eq_frameMult hpq,
    ← positiveFrameSeries_ofReal, positiveFrameSeries]
  simp only [smul_eq_mul]

namespace Paper.UnitStepsProse

/-- Section 4, the display preceding (ps-norm): every commutator power acts by the power
of the eigenvalue difference in the chosen eigenbasis. -/
theorem ad_power_eigenbasis_entry (Ω : 𝕄) (hΩ : Ω.IsHermitian) (D : 𝕄)
    (n : ℕ) (p q : Fin d) :
    let U : 𝕄 := hΩ.eigenvectorUnitary
    (star U * ((adL Ω) ^ n) D * U) p q =
      ((hΩ.eigenvalues p - hΩ.eigenvalues q : ℝ) : ℂ) ^ n * (star U * D * U) p q :=
  adL_pow_entry _ _ (star_eigenvectorUnitary_mul_mul hΩ) D n p q

end Paper.UnitStepsProse

namespace Prose

end Prose

/-- **The frame operator in an eigenbasis.**  For `h` Hermitian with eigenvalues in an interval
of length `w < 2π`, with `U` the unitary of eigenvectors and `λ` the eigenvalues,
`N_h(D) = U · [θ(λ_a − λ_b) (U† D U)_{ab}] · U†`: in the eigenbasis of `h` the frame operator
multiplies the `(a, b)` entry by `θ(λ_a − λ_b)`. -/
theorem frameOp_eq_eigenbasis {h : 𝕄} (hh : h.IsHermitian) {m w : ℝ}
    (hw : w < 2 * π) (hev : ∀ i, hh.eigenvalues i ∈ Icc m (m + w)) (D : 𝕄) :
    frameOp h D
      = (hh.eigenvectorUnitary : 𝕄)
          * Matrix.of (fun a b ↦ (frameMult (hh.eigenvalues a - hh.eigenvalues b) : ℂ)
              * (star (hh.eigenvectorUnitary : 𝕄) * D * hh.eigenvectorUnitary) a b)
          * star (hh.eigenvectorUnitary : 𝕄) := by
  have hfin (M : 𝕄) : (hh.eigenvectorUnitary : 𝕄) * (star (hh.eigenvectorUnitary : 𝕄) * M *
      hh.eigenvectorUnitary) * star (hh.eigenvectorUnitary : 𝕄) = M :=
    (Unitary.conjStarAlgAut ℂ 𝕄 hh.eigenvectorUnitary).apply_symm_apply M
  rw [← hfin (frameOp h D)]
  congr 2
  ext a b
  letI : NeZero d := ⟨a.pos.ne'⟩
  have hw0 : 0 ≤ w := by linarith [(hev a).1, (hev a).2]
  rw [Matrix.of_apply]
  exact frameOp_entry ((norm_adL_le_of_shift (norm_sub_smul_one_le_of_eigenvalues hh hw0 hev)).trans_lt hw)
    _ _ (star_eigenvectorUnitary_mul_mul hh) D
    (abs_lt.mpr ⟨by linarith [(hev a).1, (hev b).2], by linarith [(hev a).2, (hev b).1]⟩)

end UnitaryProducts
