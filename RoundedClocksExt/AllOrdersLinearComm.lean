/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersLinearDiag
public import RoundedClocksExt.AllOrdersCommuting

/-!
# Target G2: the commuting case at every order, from the linear identity

linear-identity.tex, `sec:explicitcoef` (commuting case). If all `H(s)` commute, the linear identity is a scalar
identity for the coefficients `c_n` in `Φ_n = c_n H^{(n)}`:
`Σ_{l ≤ m} c_l a_{m−l} = δ_{m,1}`, `a_j = ((½)^j − (−½)^j)/j!`, `c_0 = 1`,
that is `(e^{z/2} − e^{−z/2}) Σ c_n z^n = z`, so `Σ c_n z^n = (z/2)/sinh(z/2)` (Bernoulli-type coefficients;
`c_1 = 0`, `c_2 = −1/24`). The coefficients are given by the explicit linear recursion `commCoef`.

* `commCoef_identity`: the scalar identity.
* `linCoef_comm`: `Ψ_n = c_n H^{(n)}` satisfies the coefficient identity of every order at every point.
* `PhiOn_eq_commCoef_of_commute`: if moreover `H` is flat at one point, the canonical corrections are
  `Φ_n = c_n H^{(n)}` for every `n ≥ 1` (uniqueness theorem `linCoef_unique`). The flat point fixes the free
  commutant constants of the converse; without it Lean has only orders one and two (`AllOrdersCommuting.lean`).
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Corrector

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `a_j = ((½)^j − (−½)^j)/j!`, the coefficients of `e^{z/2} − e^{−z/2}`. -/
def aCoef (j : ℕ) : ℝ := ((1 / 2 : ℝ) ^ j - (-1 / 2 : ℝ) ^ j) / j.factorial

/-- The coefficients of `(z/2)/sinh(z/2)`: `c_0 = 1`, `c_{n+1} = −Σ_{l ≤ n} c_l a_{n+2−l}`. -/
def commCoef : ℕ → ℝ
  | 0 => 1
  | n + 1 => -∑ l : Fin (n + 1), commCoef l * aCoef (n + 2 - l)

theorem aCoef_zero : aCoef 0 = 0 := by simp [aCoef]

theorem aCoef_one : aCoef 1 = 1 := by norm_num [aCoef]

theorem commCoef_succ (n : ℕ) :
    commCoef (n + 1) = -∑ l ∈ Finset.range (n + 1), commCoef l * aCoef (n + 2 - l) := by
  rw [commCoef, Fin.sum_univ_eq_sum_range (fun l ↦ commCoef l * aCoef (n + 2 - l))]

theorem commCoef_one : commCoef 1 = 0 := by
  rw [commCoef_succ]; norm_num [commCoef, aCoef, Nat.factorial]

theorem commCoef_two : commCoef 2 = -1 / 24 := by
  rw [commCoef_succ, Finset.sum_range_succ, Finset.sum_range_one, commCoef_one]
  norm_num [commCoef, aCoef, Nat.factorial]

/-- **The scalar identity.** `Σ_{l ≤ m} c_l a_{m−l} = δ_{m,1}` for `m ≥ 1`. -/
theorem commCoef_identity {m : ℕ} (hm : 1 ≤ m) :
    ∑ l ∈ Finset.range (m + 1), commCoef l * aCoef (m - l) = if m = 1 then 1 else 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  cases n with
  | zero => simp [Finset.sum_range_succ, commCoef, aCoef_zero, aCoef_one]
  | succ n =>
    rw [if_neg (by omega), Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self, aCoef_zero,
      show n + 1 + 1 - (n + 1) = 1 by omega, aCoef_one, commCoef_succ n]
    have e : ∀ l ∈ Finset.range (n + 1), commCoef l * aCoef (n + 1 + 1 - l) = commCoef l * aCoef (n + 2 - l) :=
      fun l _ ↦ rfl
    rw [Finset.sum_congr rfl e]
    ring

/-- `p_m(τ) = Σ_{l ≤ m} c_l τ^{m−l}/(m−l)!`. -/
def commPoly (m : ℕ) (τ : ℝ) : ℝ :=
  ∑ l ∈ Finset.range (m + 1), commCoef l * (τ ^ (m - l) / (m - l).factorial)

theorem commPoly_sub (m : ℕ) :
    commPoly m (1 / 2) - commPoly m (-1 / 2) = ∑ l ∈ Finset.range (m + 1), commCoef l * aCoef (m - l) := by
  rw [commPoly, commPoly, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [aCoef]; ring

theorem iteratedDeriv_iteratedDeriv_add (a b : ℕ) (f : ℝ → 𝕄) :
    iteratedDeriv a (iteratedDeriv b f) = iteratedDeriv (a + b) f := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add]
  rfl

/-- The commuting-case corrections `Ψ_n = c_n H^{(n)}`. -/
def commCorr (H : ℝ → 𝕄) (n : ℕ) : ℝ → 𝕄 := ((commCoef n : ℝ) : ℂ) • iteratedDeriv n H

theorem vCoeff_commCorr (H : ℝ → 𝕄) {m : ℕ} (s τ : ℝ) :
    vCoeff H (commCorr H) m s τ = ((commPoly m τ : ℝ) : ℂ) • iteratedDeriv m H s := by
  unfold vCoeff commCorr commPoly
  have e : ∀ l ∈ Finset.Icc 1 m, ((τ ^ (m - l) / (m - l).factorial : ℝ) : ℂ) •
      iteratedDeriv (m - l) (((commCoef l : ℝ) : ℂ) • iteratedDeriv l H) s
      = ((commCoef l * (τ ^ (m - l) / (m - l).factorial) : ℝ) : ℂ) • iteratedDeriv m H s := by
    intro l hl
    rw [Finset.mem_Icc] at hl
    rw [iteratedDeriv_const_smul_field, iteratedDeriv_iteratedDeriv_add, Nat.sub_add_cancel hl.2, smul_smul]
    congr 1; push_cast; ring
  rw [Finset.sum_congr rfl e, ← Finset.sum_smul, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
    zero_add, Finset.Ico_add_one_right_eq_Icc, Nat.sub_zero, ← add_smul]
  simp only [commCoef, one_mul, Complex.ofReal_add, Complex.ofReal_sum]

theorem commute_iteratedDeriv {H : ℝ → 𝕄} (hH : ContDiff ℝ ∞ H) (hcomm : ∀ s t, Commute (H s) (H t))
    (j : ℕ) (s t : ℝ) : Commute (iteratedDeriv j H s) (H t) := by
  have h := commute_iteratedDerivWithin_left uniqueDiffOn_univ hH.contDiffOn (fun s _ t _ ↦ hcomm s t) j s
    (mem_univ s) t (mem_univ t)
  rwa [iteratedDerivWithin_univ] at h

/-- **The commuting corrections satisfy the linear identity at every order.** -/
theorem linCoef_comm {H : ℝ → 𝕄} (hH : ContDiff ℝ ∞ H) (hcomm : ∀ s t, Commute (H s) (H t))
    {m : ℕ} (hm : 1 ≤ m) (s : ℝ) : LinCoef H (commCorr H) m s := by
  unfold LinCoef
  have hY := commute_iteratedDeriv hH hcomm m s s
  rw [vCoeff_commCorr, vCoeff_commCorr, conjH_of_commute (hY.smul_left _),
    conjH_of_commute (hY.smul_left _), ← sub_smul, ← Complex.ofReal_sub, commPoly_sub, commCoef_identity hm]
  split_ifs with h1
  · subst h1
    have hY1 : Commute (deriv H s) (H s) := by simpa [iteratedDeriv_one] using hY
    rw [← cellAvgL_apply, cellAvgL_of_commute hY1, iteratedDeriv_one]
    simp
  · simp

/-- **The commuting case at every order.** If all `H(s)` commute, `H` is `C^∞`, Hermitian and non-aliased on `ℝ`,
and flat at one point `s₀`, then `Φ_n = c_n H^{(n)}` for every `n ≥ 1`, with `Σ c_n z^n = (z/2)/sinh(z/2)`
(`commCoef`). -/
theorem PhiOn_eq_commCoef_of_commute [NeZero d] {H : ℝ → 𝕄} (hH : ContDiff ℝ ∞ H) (hherm : ∀ s, (H s).IsHermitian)
    (hunit : ∀ s, IsUnit (cellAvgL (H s))) (hcomm : ∀ s t, Commute (H s) (H t)) {s₀ : ℝ}
    (hflat : ∀ k, 1 ≤ k → iteratedDeriv k H s₀ = 0) {n : ℕ} (hn : 1 ≤ n) :
    PhiOn univ H n = fun r ↦ ((commCoef n : ℝ) : ℂ) • iteratedDeriv n H r := by
  have hΨs : ∀ l, ContDiff ℝ ∞ (commCorr H l) := fun l ↦ by
    unfold commCorr
    rw [iteratedDeriv_eq_iterate]
    exact (hH.iterate_deriv l).const_smul ((commCoef l : ℝ) : ℂ)
  have hΦ0 : ∀ l, PhiOn univ H l s₀ = 0 := fun l ↦ by
    have := PhiOn_flat_on_of_isUnit uniqueDiffOn_univ H (fun s _ ↦ hherm s) (fun s _ ↦ hunit s) hH.contDiffOn
      (mem_univ s₀) (fun k hk ↦ by rw [iteratedDerivWithin_univ]; exact hflat k hk) l 0
    simpa using this
  have h := linCoef_unique hH hherm hunit hΨs n (fun m hm _ s ↦ linCoef_comm hH hcomm hm s) s₀
    (fun l hl _ ↦ by simp [commCorr, hflat l hl, hΦ0 l]) n hn le_rfl
  rw [← h]
  rfl

end RoundedClocksExt
