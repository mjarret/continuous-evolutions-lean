/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersQuantReg
public import RoundedClocksExt.AllOrdersIntervalAnalytic
public import RoundedClocksExt.AllOrdersOneCell

/-!
# Lemma `cell` with dimension-free constants

Twelfth brick of the dimension-free constants (FORKS F17). Lemma `cell` in the form `one_cell_on`
(`AllOrdersIntervalAnalytic`) is already parametrized by the bounds `CH` on `H^{(K+1)}`, `CΦ n` on
`Φₙ^{(K+1-n)}` and `M m` on the generators `uₘ`; with the quantitative Lemma `reg` (`exists_bound_PhiOn`)
these are functions of `K`, `w` and the bound `b` on `‖H^{(m)}‖`, `1 ≤ m ≤ K+1`, alone — for every
dimension. The result `one_cell_uniform_dimfree` is Lemma `cell` with a constant `C = C(K, w, b)` quantified
BEFORE the dimension and the Hamiltonian. (`‖uₘ‖ = ‖vₘ‖` by unitarity, `norm_conjH`; the `vₘ` bound
`norm_vCoeffOn_le`.)
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `‖vₘ(τ)‖ ≤ (1/2)^m/m! · b + Σ_{l=1}^m (1/2)^{m-l}/(m-l)! · Cφ l (m-l)` for `|τ| ≤ 1/2`, from
`‖H^{(m)}(s)‖ ≤ b` and `‖Φₗ^{(m-l)}(s)‖ ≤ Cφ l (m-l)`. -/
theorem norm_vCoeffOn_le {D : Set ℝ} (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (m : ℕ) (s : ℝ) {τ : ℝ}
    (hτ : |τ| ≤ 1 / 2) {b : ℝ} {Cφ : ℕ → ℕ → ℝ} (hb : ‖iteratedDerivWithin m H D s‖ ≤ b)
    (hΦ : ∀ l ∈ Finset.Icc 1 m, ‖iteratedDerivWithin (m - l) (Φ l) D s‖ ≤ Cφ l (m - l)) :
    ‖vCoeffOn D H Φ m s τ‖ ≤ (1 / 2) ^ m / m.factorial * b +
      ∑ l ∈ Finset.Icc 1 m, (1 / 2) ^ (m - l) / (m - l).factorial * Cφ l (m - l) := by
  have hτ0 : 0 ≤ |τ| := abs_nonneg τ
  unfold vCoeffOn
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun l hl ↦ ?_)))
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    have h0 : 0 ≤ ‖iteratedDerivWithin m H D s‖ := norm_nonneg _
    gcongr
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    have h0 : 0 ≤ ‖iteratedDerivWithin (m - l) (Φ l) D s‖ := norm_nonneg _
    have := hΦ l hl
    gcongr

/-- **Lemma `cell` with dimension-free constants (smooth class):** for every `K`, every width
`0 ≤ w < 2π` and every `b ≥ 0` there is `C` such that for EVERY dimension `d` and every
`H ∈ C^∞([0, 1])` Hermitian of width `≤ w` with `‖H^{(m)}‖ ≤ b` on `[0, 1]` for `1 ≤ m ≤ K + 1`, every cell
propagator of `K̃_K` satisfies `‖P(1/2) - e^{-iH(s)}‖ ≤ C ε^{K+1}`. -/
theorem one_cell_uniform_dimfree (K : ℕ) {w : ℝ} (hw : w < 2 * π) (hw0 : 0 ≤ w) {b : ℝ}
    (hb0 : 0 ≤ b) :
    ∃ C : ℝ, ∀ (d : ℕ) [NeZero d] (H : ℝ → Matrix (Fin d) (Fin d) ℂ)
      (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian),
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w) →
      ContDiffOn ℝ ∞ H (Icc 0 1) →
      (∀ j, 1 ≤ j → j ≤ K + 1 → ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin j H (Icc 0 1) y‖ ≤ b) →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 2 →
        (∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), s + ε * τ ∈ Icc (0 : ℝ) 1) →
        ∀ P : ℝ → Matrix (Fin d) (Fin d) ℂ, ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2)) → P (-1 / 2) = 1 →
          (∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
            HasDerivAt P (-I • (corrGen H (PhiOn (Icc 0 1) H) K ε (s + ε * τ) * P τ)) τ) →
          ‖P (1 / 2) - evol (H s) 1‖ ≤ C * ε ^ (K + 1) := by
  -- the dimension-free constants of Lemma `reg`
  have hC := fun n k ↦ exists_bound_PhiOn n k w b hw hb0
  choose Cφ hCφ0 hCφ using hC
  set CΦ : ℕ → ℝ := fun n ↦ Cφ n (K - n + 1) with hCΦdef
  set M : ℕ → ℝ := fun m ↦ (1 / 2) ^ m / m.factorial * b +
    ∑ l ∈ Finset.Icc 1 m, (1 / 2) ^ (m - l) / (m - l).factorial * Cφ l (m - l) with hMdef
  have hM0 : ∀ m, 0 ≤ M m := fun m ↦ by
    rw [hMdef]
    have : 0 ≤ ∑ l ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ (m - l) / (m - l).factorial * Cφ l (m - l) :=
      Finset.sum_nonneg fun l _ ↦ by have := hCφ0 l (m - l); positivity
    positivity
  set B : ℝ := ∑ m ∈ Finset.range K, M (m + 1) with hBdef
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun m _ ↦ hM0 (m + 1)
  refine ⟨(b + ∑ n ∈ Finset.Icc 1 K, CΦ n) + 2 * (Real.exp B - 1), ?_⟩
  intro d _ H hH hwidth hsm hb s hs ε hε0 hε1 hcell P hPc hP0 hP
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hwD : ∀ x ∈ Icc (0 : ℝ) 1, ‖adL (H x)‖ ≤ w := fun x hx ↦
    norm_adL_le_of_eigenvalues (hH x hx) hw0 (hwidth x hx)
  have hΦsm : ∀ n, ContDiffOn ℝ ∞ (PhiOn (Icc 0 1) H n) (Icc 0 1) :=
    contDiffOn_PhiOn hD H hH hw hwidth hsm
  have hΦ : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, (PhiOn (Icc 0 1) H l t).IsHermitian :=
    PhiOn_isHermitian H hH hw hwidth
  -- the derivative bounds of the corrections, from Lemma `reg`
  have hΦb : ∀ n k, ∀ y ∈ Icc (0 : ℝ) 1, n + k ≤ K + 1 →
      ‖iteratedDerivWithin k (PhiOn (Icc 0 1) H n) (Icc 0 1) y‖ ≤ Cφ n k := fun n k y hy hnk ↦
    hCφ n k d (Icc 0 1) hD H hsm hwD y hy fun j hj1 hj ↦ hb j hj1 (by omega) y hy
  -- the generator bounds
  have hM : ∀ m, 1 ≤ m → m ≤ K → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      ‖uCoeffOn (Icc 0 1) H (PhiOn (Icc 0 1) H) m s τ‖ ≤ M m := by
    intro m hm1 hmK τ hτ
    unfold uCoeffOn
    rw [norm_conjH (hH s hs)]
    exact norm_vCoeffOn_le H _ m s (abs_le.mpr ⟨by linarith [hτ.1], hτ.2⟩)
      (hb m hm1 (by omega) s hs)
      (fun l hl ↦ hΦb l (m - l) s hs (by have := Finset.mem_Icc.mp hl; omega))
  have h := one_cell_on hH hΦ hsm hΦsm (K := K)
    (fun q hq _ ↦ cellCoeffOn_PhiOn_eq_zero H hH hw hwidth q hq s hs) hB0 hM le_rfl
    (CH := b) (fun y hy ↦ hb (K + 1) (by omega) le_rfl y hy)
    (CΦ := CΦ) (fun n hn y hy ↦ hΦb n (K - n + 1) y hy (by have := Finset.mem_Icc.mp hn; omega))
    hε0 (by linarith) hs hcell hPc hP0 hP
  refine h.trans ?_
  have hexp : 0 ≤ Real.exp B - 1 := by linarith [Real.one_le_exp hB0]
  have hεK : 0 ≤ ε ^ (K + 1) := pow_nonneg hε0 _
  have htail : (Real.exp B - 1) * ε ^ (K + 1) / (1 - ε) ≤ 2 * (Real.exp B - 1) * ε ^ (K + 1) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hexp hεK]
  nlinarith [htail]

end RoundedClocksExt
