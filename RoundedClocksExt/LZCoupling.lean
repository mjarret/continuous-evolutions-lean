/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersKato

/-!
# The frame coupling at an aliased crossing (lz.tex, eq:alpha)

In Kato's frame `A` (`P_r A = A E_rr`, `A` unitary) the coupling `α = A^† 𝒜 A`, `𝒜 = Σ_r P_r' P_r`, is expressed
through the derivative of `H = Σ_r λ_r P_r`:

* `kato_coupling_eq`: for `p ≠ q`, `(A^† H' A)_pq = (λ_q − λ_p) α_pq`, i.e. `α_pq = H'_pq / (λ_q − λ_p)` with
  `H'_pq = ψ_p^† H' ψ_q`, `ψ_r = A e_r`;
* `kato_coupling_norm_at_crossing`: where `λ_p − λ_q = 2πk`, `‖H'_pq‖ = 2π|k| ‖α_pq‖`, so `|α_pq(s*)| = g/(2π|k|)`
  with `g = |H'_pq(s*)|` (the coupling constant of Theorem lz);
* `hasDerivAt_spectral_sum`: `H' = Σ_r (λ_r' P_r + λ_r P_r')` for `H = Σ_r λ_r P_r`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator
open Complex Set Real Matrix

noncomputable section

namespace RoundedClocksExt.LZ

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **The derivative of a spectral sum**: `(Σ_r λ_r P_r)' = Σ_r (λ_r' P_r + λ_r P_r')`. -/
theorem hasDerivAt_spectral_sum {P P' : Fin d → ℝ → 𝕄} (hP' : ∀ r s, HasDerivAt (P r) (P' r s) s)
    {H : ℝ → 𝕄} {lam lam' : ℝ → Fin d → ℝ} {s : ℝ}
    (hH : ∀ u, H u = ∑ r, ((lam u r : ℝ) : ℂ) • P r u)
    (hlam : ∀ r, HasDerivAt (fun u ↦ lam u r) (lam' s r) s) :
    HasDerivAt H (∑ r, (((lam' s r : ℝ) : ℂ) • P r s + ((lam s r : ℝ) : ℂ) • P' r s)) s := by
  rw [show H = fun u ↦ ∑ r, ((lam u r : ℝ) : ℂ) • P r u from funext hH]
  refine HasDerivAt.fun_sum (u := Finset.univ) fun r _ ↦ ?_
  have h := ((hlam r).ofReal_comp).smul (hP' r s)
  convert h using 1
  rw [add_comm]

/-- **The frame coupling is `H'_pq/(λ_q − λ_p)`** (lz.tex eq:alpha): in a unitary frame `A` with `P_r A = A E_rr`,
for `p ≠ q`, `(A^† H' A)_pq = (λ_q − λ_p) (A^† 𝒜 A)_pq` where `H' = Σ_r (λ_r' P_r + λ_r P_r')`. -/
theorem kato_coupling_eq {P P' : Fin d → ℝ → 𝕄}
    (hPP : ∀ r r' s, P r s * P r' s = if r = r' then P r s else 0)
    (hsum : ∀ s, ∑ r, P r s = 1) (hP' : ∀ r s, HasDerivAt (P r) (P' r s) s)
    {A H' : 𝕄} {lam lam' : Fin d → ℝ} {s : ℝ}
    (hAu : star A * A = 1) (hPA : ∀ r, P r s * A = A * single r r 1)
    (hH' : H' = ∑ r, (((lam' r : ℝ) : ℂ) • P r s + ((lam r : ℝ) : ℂ) • P' r s))
    {p q : Fin d} (hpq : p ≠ q) :
    (star A * H' * A) p q = (((lam q : ℝ) : ℂ) - lam p) * (star A * katoGen P P' s * A) p q := by
  have hAu' : A * star A = 1 := mul_eq_one_comm.mp hAu
  have hE : ∀ r, star A * P r s * A = single r r 1 := fun r ↦ by
    rw [Matrix.mul_assoc, hPA, ← Matrix.mul_assoc, hAu, Matrix.one_mul]
  have hAP : ∀ r, star A * P r s = single r r 1 * star A := fun r ↦ by
    calc star A * P r s = star A * P r s * (A * star A) := by rw [hAu', Matrix.mul_one]
      _ = (star A * P r s * A) * star A := by simp only [Matrix.mul_assoc]
      _ = single r r 1 * star A := by rw [hE]
  -- `B_r = A^† P_r' A` and `B_r E_rr + E_rr B_r = B_r`
  have hrel : ∀ r, star A * P' r s * A * single r r 1 + single r r 1 * (star A * P' r s * A) =
      star A * P' r s * A := fun r ↦ by
    have h := kato_deriv_rel hPP hP' r r s
    simp only [if_true] at h
    calc star A * P' r s * A * single r r 1 + single r r 1 * (star A * P' r s * A)
        = star A * P' r s * (A * single r r 1) + (single r r 1 * star A) * P' r s * A := by
          simp only [Matrix.mul_assoc]
      _ = star A * (P' r s * P r s + P r s * P' r s) * A := by
          rw [← hPA, ← hAP]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = star A * P' r s * A := by rw [h]
  have hzero : ∀ r, r ≠ p → r ≠ q → (star A * P' r s * A) p q = 0 := fun r hrp hrq ↦ by
    have h := congrFun (congrFun (hrel r) p) q
    rw [Matrix.add_apply, mul_single_apply_of_ne _ _ _ _ _ hrq.symm,
      single_mul_apply_of_ne _ _ _ _ _ hrp.symm, zero_add] at h
    exact h.symm
  -- `Σ_r B_r = 0`
  have hsumB : (star A * P' p s * A) p q + (star A * P' q s * A) p q = 0 := by
    have h0 : ∑ r, star A * P' r s * A = 0 := by
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, kato_sum_deriv hsum hP' s, Matrix.mul_zero, Matrix.zero_mul]
    have h := congrFun (congrFun h0 p) q
    rw [Matrix.sum_apply, Fintype.sum_eq_add p q hpq (fun r hr ↦ hzero r hr.1 hr.2)] at h
    exact h
  -- `α_pq = B_q pq`
  have hα : (star A * katoGen P P' s * A) p q = (star A * P' q s * A) p q := by
    have h1 : star A * katoGen P P' s * A = ∑ r, star A * P' r s * A * single r r 1 := by
      simp only [katoGen, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Matrix.mul_assoc, hPA]
    rw [h1, Matrix.sum_apply, Finset.sum_eq_single q (fun r _ hrq ↦ mul_single_apply_of_ne _ _ _ _ _
      (Ne.symm hrq) _) (fun h ↦ absurd (Finset.mem_univ q) h), mul_single_apply_same, mul_one]
  -- `(A^† H' A)_pq = λ_p B_p pq + λ_q B_q pq`
  have hH'e : star A * H' * A = ∑ r, (((lam' r : ℝ) : ℂ) • single r r (1 : ℂ) +
      ((lam r : ℝ) : ℂ) • (star A * P' r s * A)) := by
    rw [hH', Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hE]
  have hHpq : (star A * H' * A) p q = ((lam p : ℝ) : ℂ) * (star A * P' p s * A) p q +
      ((lam q : ℝ) : ℂ) * (star A * P' q s * A) p q := by
    have hs : ∀ x : Fin d, (single x x (1 : ℂ)) p q = 0 := fun x ↦ by
      rw [single_apply]; split_ifs with h
      · exact absurd (h.1.symm.trans h.2) hpq
      · rfl
    rw [hH'e, Matrix.sum_apply]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hs, mul_zero, zero_add]
    exact Fintype.sum_eq_add p q hpq (fun r hr ↦ by rw [hzero r hr.1 hr.2, mul_zero])
  rw [hHpq, hα]
  linear_combination ((lam p : ℝ) : ℂ) * hsumB

/-- **The coupling at an aliased crossing**: where `λ_p − λ_q = 2πk`, `‖(A^† H' A)_pq‖ = 2π|k| ‖α_pq‖`; so for
`k ≠ 0`, `|α_pq| = g/(2π|k|)` with `g = |H'_pq|`. -/
theorem kato_coupling_norm_at_crossing {P P' : Fin d → ℝ → 𝕄}
    (hPP : ∀ r r' s, P r s * P r' s = if r = r' then P r s else 0)
    (hsum : ∀ s, ∑ r, P r s = 1) (hP' : ∀ r s, HasDerivAt (P r) (P' r s) s)
    {A H' : 𝕄} {lam lam' : Fin d → ℝ} {s : ℝ}
    (hAu : star A * A = 1) (hPA : ∀ r, P r s * A = A * single r r 1)
    (hH' : H' = ∑ r, (((lam' r : ℝ) : ℂ) • P r s + ((lam r : ℝ) : ℂ) • P' r s))
    {p q : Fin d} (hpq : p ≠ q) {k : ℤ} (hcross : lam p - lam q = 2 * π * k) :
    ‖(star A * H' * A) p q‖ = 2 * π * |(k : ℝ)| * ‖(star A * katoGen P P' s * A) p q‖ := by
  have h1 : ((lam q : ℝ) : ℂ) - lam p = ((-(2 * π * k) : ℝ) : ℂ) := by
    rw [← hcross]; push_cast; ring
  rw [kato_coupling_eq hPP hsum hP' hAu hPA hH' hpq, norm_mul, h1, Complex.norm_real, Real.norm_eq_abs,
    abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_pos Real.pi_pos]

/-- The division form: `|α_pq(s*)| = g/(2π|k|)`, `g = ‖(A^† H' A)_pq‖`, for `k ≠ 0`. -/
theorem kato_coupling_at_crossing {P P' : Fin d → ℝ → 𝕄}
    (hPP : ∀ r r' s, P r s * P r' s = if r = r' then P r s else 0)
    (hsum : ∀ s, ∑ r, P r s = 1) (hP' : ∀ r s, HasDerivAt (P r) (P' r s) s)
    {A H' : 𝕄} {lam lam' : Fin d → ℝ} {s : ℝ}
    (hAu : star A * A = 1) (hPA : ∀ r, P r s * A = A * single r r 1)
    (hH' : H' = ∑ r, (((lam' r : ℝ) : ℂ) • P r s + ((lam r : ℝ) : ℂ) • P' r s))
    {p q : Fin d} (hpq : p ≠ q) {k : ℤ} (hk : k ≠ 0) (hcross : lam p - lam q = 2 * π * k) :
    ‖(star A * katoGen P P' s * A) p q‖ = ‖(star A * H' * A) p q‖ / (2 * π * |(k : ℝ)|) := by
  have hk' : (0 : ℝ) < 2 * π * |(k : ℝ)| := by
    have : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    positivity
  rw [kato_coupling_norm_at_crossing hPP hsum hP' hAu hPA hH' hpq hcross, eq_div_iff hk'.ne']
  ring

end RoundedClocksExt.LZ
