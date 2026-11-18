/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersInterval
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# All orders: the Magnus form of the recursion

Definition 1 of `analysis/higher-order/allorders.tex` defines the corrections by
`Φₙ = -κ̂(ad_H) Ωₙ|_{Φₙ=0}` (eq. `rec`), where `Ω = Σ εⁿ Ωₙ` is the Magnus exponent of the
interaction-picture cell generator: the formal series with `U(ε) = e^{-iΩ(ε)}`, `U(ε) = Σ_q ε^q c_q`
the formal Dyson series of the cell (`c_0 = 1`, `c_q = cellCoeffOn`). This file defines `Ωₙ` as the
coefficient of `εⁿ` in `i log U(ε)`, `log U = Σ_{r ≥ 1} (-1)^{r+1}/r (U - 1)^r` (the formal logarithm;
`wordSum c r n` is the coefficient of `εⁿ` in `(U - 1)^r`, `coeff_pow_eq_wordSum`), and proves:

* `magnusOn_succ_update` (Lemma `solv`): `Ωₙ = S(ad_H) Φₙ + Ωₙ|_{Φₙ=0}` for every family `Φ`.
* `magnusOn_truncPhiOn_eq`, `magnusOn_truncPhiOn_isHermitian`: in the recursion (`Φ₁, …, Φₙ₋₁` the
  corrections, `Φₙ = 0`) `Ωₙ|_{Φₙ=0} = i cₙ|_{Φₙ=0}` and it is Hermitian.
* `PhiMagnus`, `PhiMagnus_eq_PhiOn`: the recursion (`rec`) of the note, literally
  `Φₙ = -κ̂(ad_H) Ωₙ|_{Φₙ=0}`, produces the corrections `PhiOn` (on `D`; `PhiMagnus_univ_eq_Phi`
  globally).

The note writes `Ωₙ` through the iterated-integral Magnus terms `𝓜_r`; the formal logarithm of the
Dyson series is the definition of the Magnus series (Magnus 1954, `Ω = log 𝒯exp`), of which the
`𝓜_r` are the expanded form.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## The formal logarithm -/

/-- `wordSum c r n = Σ_{q₁ + ⋯ + q_r = n, qᵢ ≥ 1} c_{q₁} ⋯ c_{q_r}`, the coefficient of `εⁿ` in
`(Σ_{q ≥ 1} ε^q c_q)^r`. -/
def wordSum (c : ℕ → 𝕄) : ℕ → ℕ → 𝕄
  | 0, n => if n = 0 then 1 else 0
  | r + 1, n => ∑ q ∈ Finset.Icc 1 n, c q * wordSum c r (n - q)

theorem wordSum_zero_left (c : ℕ → 𝕄) (n : ℕ) : wordSum c 0 n = if n = 0 then 1 else 0 := by
  rw [wordSum]

theorem wordSum_succ (c : ℕ → 𝕄) (r n : ℕ) :
    wordSum c (r + 1) n = ∑ q ∈ Finset.Icc 1 n, c q * wordSum c r (n - q) := by
  rw [wordSum]

theorem wordSum_succ_zero (c : ℕ → 𝕄) (r : ℕ) : wordSum c (r + 1) 0 = 0 := by
  rw [wordSum_succ]
  simp

theorem wordSum_one (c : ℕ → 𝕄) {n : ℕ} (hn : 1 ≤ n) : wordSum c 1 n = c n := by
  rw [wordSum_succ, Finset.sum_eq_single n]
  · rw [Nat.sub_self, wordSum_zero_left, if_pos rfl, mul_one]
  · intro q hq hqn
    rw [wordSum_zero_left, if_neg (by have := (Finset.mem_Icc.mp hq).2; omega), mul_zero]
  · intro h
    exact absurd (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩) h

/-- `wordSum c r n` is the coefficient of `εⁿ` in `(Σ_{q ≥ 1} ε^q c_q)^r` (Mathlib power series
over the matrix ring). -/
theorem coeff_pow_eq_wordSum (c : ℕ → 𝕄) :
    ∀ r n, PowerSeries.coeff (R := 𝕄) n
      ((PowerSeries.mk (fun q ↦ if q = 0 then 0 else c q) : PowerSeries 𝕄) ^ r) =
      wordSum c r n := by
  intro r
  induction r with
  | zero =>
    intro n
    rw [pow_zero, wordSum_zero_left, PowerSeries.coeff_one]
  | succ r ih =>
    intro n
    rw [pow_succ', PowerSeries.coeff_mul, wordSum_succ,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ', sum_Icc_one]
    simp only [PowerSeries.coeff_mk, ite_true, zero_mul, add_zero, Nat.succ_ne_zero, ite_false, ih]

/-- `wordSum c r n` depends only on `c₁, …, cₙ`. -/
theorem wordSum_congr {c c' : ℕ → 𝕄} :
    ∀ r n, (∀ q, 1 ≤ q → q ≤ n → c q = c' q) → wordSum c r n = wordSum c' r n := by
  intro r
  induction r with
  | zero => intro n _; rw [wordSum_zero_left, wordSum_zero_left]
  | succ r ih =>
    intro n h
    rw [wordSum_succ, wordSum_succ]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq' := Finset.mem_Icc.mp hq
    rw [h q hq'.1 hq'.2, ih (n - q) (fun l hl1 hl2 ↦ h l hl1 (by omega))]

/-- For `r ≥ 2`, `wordSum c r n` depends only on `c₁, …, cₙ₋₁`. -/
theorem wordSum_congr_lt {c c' : ℕ → 𝕄} (r n : ℕ) (h : ∀ q, 1 ≤ q → q < n → c q = c' q) :
    wordSum c (r + 2) n = wordSum c' (r + 2) n := by
  rw [wordSum_succ, wordSum_succ]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hq' := Finset.mem_Icc.mp hq
  rcases eq_or_lt_of_le hq'.2 with rfl | hlt
  · rw [Nat.sub_self, wordSum_succ_zero, wordSum_succ_zero, mul_zero, mul_zero]
  · rw [h q hq'.1 hlt, wordSum_congr (r + 1) (n - q) (fun l hl1 hl2 ↦ h l hl1 (by omega))]

/-- For `r ≥ 2`, `wordSum c r n` vanishes when `c₁ = ⋯ = cₙ₋₁ = 0`. -/
theorem wordSum_eq_zero_of_lower {c : ℕ → 𝕄} (r n : ℕ) (h : ∀ q, 1 ≤ q → q < n → c q = 0) :
    wordSum c (r + 2) n = 0 := by
  rw [wordSum_succ]
  refine Finset.sum_eq_zero fun q hq ↦ ?_
  have hq' := Finset.mem_Icc.mp hq
  rcases eq_or_lt_of_le hq'.2 with rfl | hlt
  · rw [Nat.sub_self, wordSum_succ_zero, mul_zero]
  · rw [h q hq'.1 hlt, zero_mul]

/-- The coefficient of `εⁿ` in the formal logarithm
`log (1 + Σ_{q ≥ 1} ε^q c_q) = Σ_{r ≥ 1} (-1)^{r+1}/r (Σ_{q ≥ 1} ε^q c_q)^r`. -/
def logCoeff (c : ℕ → 𝕄) (n : ℕ) : 𝕄 :=
  ∑ r ∈ Finset.Icc 1 n, ((-1 : ℂ) ^ (r + 1) / (r : ℂ)) • wordSum c r n

theorem logCoeff_congr {c c' : ℕ → 𝕄} (n : ℕ) (h : ∀ q, 1 ≤ q → q ≤ n → c q = c' q) :
    logCoeff c n = logCoeff c' n := by
  unfold logCoeff
  exact Finset.sum_congr rfl fun r _ ↦ congrArg (fun X : 𝕄 ↦ ((-1 : ℂ) ^ (r + 1) / (r : ℂ)) • X)
    (wordSum_congr r n h)

/-- The terms `r ≥ 2` of `logCoeff c (m + 1)`. -/
def logTail (c : ℕ → 𝕄) (m : ℕ) : 𝕄 :=
  ∑ k ∈ Finset.range m, ((-1 : ℂ) ^ (k + 1 + 1 + 1) / ((k + 1 + 1 : ℕ) : ℂ)) •
    wordSum c (k + 1 + 1) (m + 1)

/-- `log` is `cₙ` plus terms of degree `≥ 2` in `c₁, …, cₙ₋₁`. -/
theorem logCoeff_succ (c : ℕ → 𝕄) (m : ℕ) : logCoeff c (m + 1) = c (m + 1) + logTail c m := by
  rw [logCoeff, sum_Icc_one, Finset.sum_range_succ', wordSum_one c (by omega), add_comm, logTail]
  congr 1
  norm_num

theorem logTail_congr {c c' : ℕ → 𝕄} (m : ℕ) (h : ∀ q, 1 ≤ q → q < m + 1 → c q = c' q) :
    logTail c m = logTail c' m := by
  unfold logTail
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [wordSum_congr_lt k (m + 1) h]

theorem logTail_eq_zero_of_lower {c : ℕ → 𝕄} (m : ℕ) (h : ∀ q, 1 ≤ q → q < m + 1 → c q = 0) :
    logTail c m = 0 := by
  unfold logTail
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [wordSum_eq_zero_of_lower k (m + 1) h, smul_zero]

/-- Once `c₁ = ⋯ = cₙ₋₁ = 0`, `[εⁿ] log U = cₙ`. -/
theorem logCoeff_succ_eq_of_lower {c : ℕ → 𝕄} (m : ℕ) (h : ∀ q, 1 ≤ q → q < m + 1 → c q = 0) :
    logCoeff c (m + 1) = c (m + 1) := by
  rw [logCoeff_succ, logTail_eq_zero_of_lower m h, add_zero]

/-! ## The Magnus coefficients of the cell -/

/-- **The formal Magnus coefficient `Ωₙ(s)`** of the interaction-picture cell generator at the sample
`s` (Definition 1): with `U(ε) = Σ_q ε^q c_q(s)` the formal Dyson series (`c_q = cellCoeffOn`) and
`U = e^{-iΩ}`, `Ω = i log U` and `Ωₙ = i [εⁿ] log U`. Derivatives within `D`. -/
def magnusOn (D : Set ℝ) (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (n : ℕ) (s : ℝ) : 𝕄 :=
  I • logCoeff (fun q ↦ cellCoeffOn D H Φ q s) n

/-- **Lemma `solv`, decomposition.** `Ωₙ = S(ad_H) Φₙ + Ωₙ|_{Φₙ=0}` at every `s ∈ D`, for every
family `Φ` (`n ≥ 1`). -/
theorem magnusOn_succ_update {D : Set ℝ} (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) {s : ℝ} (hs : s ∈ D) (n : ℕ) :
    magnusOn D H Φ (n + 1) s =
      cellAvgL (H s) (Φ (n + 1) s) + magnusOn D H (Function.update Φ (n + 1) 0) (n + 1) s := by
  have hagree : ∀ q, 1 ≤ q → q < n + 1 →
      cellCoeffOn D H Φ q s = cellCoeffOn D H (Function.update Φ (n + 1) 0) q s := by
    intro q _ hq
    unfold cellCoeffOn
    exact dysonOn_congr H hs q
      (fun l _ hl x _ ↦ by rw [Function.update_of_ne (by omega)]) _
  have hsplit : cellCoeffOn D H Φ (n + 1) s =
      cellCoeffOn D H (Function.update Φ (n + 1) 0) (n + 1) s - I • cellAvgL (H s) (Φ (n + 1) s) := by
    unfold cellCoeffOn
    rw [dysonOn_succ_split H Φ hs, cellAvgL_apply]
    rfl
  unfold magnusOn
  rw [logCoeff_succ, logCoeff_succ, logTail_congr n hagree, hsplit]
  simp only [smul_add, smul_sub, smul_smul, I_mul_I, neg_one_smul]
  abel

/-- In the recursion (`Φ₁, …, Φₙ` the corrections, `Φₙ₊₁ = 0`): `Ωₙ₊₁|_{Φₙ₊₁=0} = i cₙ₊₁|_{Φₙ₊₁=0}`,
because the lower cell coefficients vanish. -/
theorem magnusOn_truncPhiOn_eq {D : Set ℝ} (H : ℝ → 𝕄) (hH : ∀ s ∈ D, (H s).IsHermitian) {w : ℝ}
    (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ D) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (n : ℕ) {s : ℝ} (hs : s ∈ D) :
    magnusOn D H (truncPhiOn D H (n + 1)) (n + 1) s =
      I • cellCoeffOn D H (truncPhiOn D H (n + 1)) (n + 1) s := by
  have hlow : ∀ q, 1 ≤ q → q < n + 1 → cellCoeffOn D H (truncPhiOn D H (n + 1)) q s = 0 := by
    intro q hq1 hq2
    rw [← cellCoeffOn_PhiOn_eq_zero H hH hw hwidth q hq1 s hs]
    unfold cellCoeffOn
    exact dysonOn_congr H hs q
      (fun l _ hl x _ ↦ congrFun (truncPhiOn_eq_PhiOn D H (show l < n + 1 by omega)) x) _
  unfold magnusOn
  rw [logCoeff_succ_eq_of_lower n hlow]

/-- **Lemma `solv`, Hermiticity.** `Ωₙ₊₁|_{Φₙ₊₁=0}` is Hermitian in the recursion. -/
theorem magnusOn_truncPhiOn_isHermitian {D : Set ℝ} (H : ℝ → 𝕄) (hH : ∀ s ∈ D, (H s).IsHermitian)
    {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ D) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (n : ℕ) {s : ℝ} (hs : s ∈ D) :
    (magnusOn D H (truncPhiOn D H (n + 1)) (n + 1) s).IsHermitian := by
  rw [magnusOn_truncPhiOn_eq H hH hw hwidth n hs]
  have hΦ : ∀ l, ∀ x ∈ D, (truncPhiOn D H (n + 1) l x).IsHermitian := by
    intro l x hx
    unfold truncPhiOn
    split_ifs
    · exact PhiOn_isHermitian H hH hw hwidth l x hx
    · exact Matrix.isHermitian_zero
  have hlow : ∀ q, 1 ≤ q → q ≤ n → cellCoeffOn D H (truncPhiOn D H (n + 1)) q s = 0 := by
    intro q hq1 hq2
    rw [← cellCoeffOn_PhiOn_eq_zero H hH hw hwidth q hq1 s hs]
    unfold cellCoeffOn
    exact dysonOn_congr H hs q
      (fun l _ hl x _ ↦ congrFun (truncPhiOn_eq_PhiOn D H (show l < n + 1 by omega)) x) _
  have hadd := cellCoeffOn_add_star (fun m τ ↦ uCoeffOn_isHermitian hH hΦ m hs τ) n hlow
  set c := cellCoeffOn D H (truncPhiOn D H (n + 1)) (n + 1) s with hc
  have hstar : star c = -c := by
    rw [add_comm] at hadd
    exact eq_neg_of_add_eq_zero_left hadd
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, ← Matrix.star_eq_conjTranspose, hstar, Complex.star_def,
    Complex.conj_I, smul_neg, neg_smul, neg_neg]

/-! ## The recursion of Definition 1 in its Magnus form -/

/-- **The recursion `rec` of the note, literally**: `Φ₀ = 0` and
`Φₙ₊₁ = -κ̂(ad_H) Ωₙ₊₁|_{Φₙ₊₁ = 0}`, with `Ωₙ₊₁` evaluated at `Φ₁, …, Φₙ` already defined and
`Φₙ₊₁ = 0`. Derivatives within `D`. -/
def PhiMagnus (D : Set ℝ) (H : ℝ → 𝕄) : ℕ → ℝ → 𝕄
  | 0 => fun _ ↦ 0
  | n + 1 => fun s ↦ -(cellAvgInv (H s)
      (I • logCoeff (fun q ↦ dysonOn D H (fun l ↦ if h : l < n + 1 then PhiMagnus D H l else 0) s q
        (1 / 2)) (n + 1)))
decreasing_by all_goals omega

/-- The first `n` Magnus-form corrections, with `Φₗ = 0` for `l ≥ n`. -/
def truncPhiMagnus (D : Set ℝ) (H : ℝ → 𝕄) (n : ℕ) : ℕ → ℝ → 𝕄 :=
  fun l ↦ if l < n then PhiMagnus D H l else 0

theorem PhiMagnus_zero (D : Set ℝ) (H : ℝ → 𝕄) (s : ℝ) : PhiMagnus D H 0 s = 0 := by
  rw [PhiMagnus]

theorem PhiMagnus_succ (D : Set ℝ) (H : ℝ → 𝕄) (n : ℕ) (s : ℝ) :
    PhiMagnus D H (n + 1) s =
      -(cellAvgInv (H s) (magnusOn D H (truncPhiMagnus D H (n + 1)) (n + 1) s)) := by
  rw [PhiMagnus]
  rfl

/-- **Equivalence of the two forms of the recursion.** On `D`, the Magnus-form recursion
`Φₙ = -κ̂(ad_H) Ωₙ|_{Φₙ=0}` (Definition 1 of the note) produces exactly the corrections
`PhiOn D H n = -i κ̂(ad_H) cₙ|_{Φₙ=0}` of `AllOrdersInterval`. -/
theorem PhiMagnus_eq_PhiOn {D : Set ℝ} (H : ℝ → 𝕄) (hH : ∀ s ∈ D, (H s).IsHermitian) {w : ℝ}
    (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ D) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w) :
    ∀ n, EqOn (PhiMagnus D H n) (PhiOn D H n) D := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => intro s _; rw [PhiMagnus_zero, PhiOn_zero]
    | succ n =>
      intro s hs
      rw [PhiMagnus_succ, PhiOn_succ]
      have hagree : ∀ l, 1 ≤ l → l ≤ n + 1 →
          EqOn (truncPhiMagnus D H (n + 1) l) (truncPhiOn D H (n + 1) l) D := by
        intro l _ _ x hx
        unfold truncPhiMagnus truncPhiOn
        split_ifs with h
        · exact ih l h hx
        · rfl
      have hcq : ∀ q, 1 ≤ q → q ≤ n + 1 → cellCoeffOn D H (truncPhiMagnus D H (n + 1)) q s =
          cellCoeffOn D H (truncPhiOn D H (n + 1)) q s := fun q _ hq ↦ by
        unfold cellCoeffOn
        exact dysonOn_congr H hs q (fun l hl1 hl2 ↦ hagree l hl1 (by omega)) _
      have hc : magnusOn D H (truncPhiMagnus D H (n + 1)) (n + 1) s =
          magnusOn D H (truncPhiOn D H (n + 1)) (n + 1) s :=
        congrArg (fun X : 𝕄 ↦ I • X) (logCoeff_congr (n + 1) hcq)
      rw [hc, magnusOn_truncPhiOn_eq H hH hw hwidth n hs,
        cellAvgInv_smul (isUnit_cellAvgL_of_hermitian (hH s hs) hw (hwidth s hs)), neg_smul]

/-- Globally (`D = univ`): the Magnus-form recursion is the recursion `Phi` of pass 1. -/
theorem PhiMagnus_univ_eq_Phi (H : ℝ → 𝕄) (hH : ∀ s, (H s).IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s p q, |(hH s).eigenvalues p - (hH s).eigenvalues q| ≤ w) (n : ℕ) :
    PhiMagnus univ H n = Phi H n := by
  rw [← PhiOn_univ]
  exact funext fun s ↦
    PhiMagnus_eq_PhiOn H (fun s _ ↦ hH s) hw (fun s _ p q ↦ hwidth s p q) n (mem_univ s)

end RoundedClocksExt
