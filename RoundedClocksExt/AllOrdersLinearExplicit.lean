/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersLinearCoef

/-!
# Target G2: the explicit linear step and the local antiderivative

linear-identity.tex, section "Explicit coefficients".

* `linear_identity_step`: the order-`m` linear identity solved for the newest correction,
  `e^{(i/2)ad_H} Φ_m − e^{−(i/2)ad_H} Φ_m = δ_{m,1} S(ad_H) H' − (e^{(i/2)ad_H} ρ_m(½) − e^{−(i/2)ad_H} ρ_m(−½))`,
  where `ρ_m(τ) = Σ_{n+j=m, n<m} τ^j/j! Φ_n^{(j)}` involves only `H` and the lower corrections (`vLow`).
* `PhiOn_entry_eq_div`: in an eigenbasis, the transition entries of `Φ_m` are that right side divided by
  `e^{iτx/2} − e^{−iτx/2} = 2i sin(x/2)`, `x = λ_p − λ_q` (nonzero exactly when `x ∉ 2πℤ`): the explicit inverse
  of the leading operator of the identity.
* `sl2_antideriv`, `sl2_antideriv_of_nilpotent`: the algebraic core of the explicit rule for the diagonal. If
  `[D, f] = W`, `[W, f] = −f`, `W x = μ x` and `f^{N+1} x = 0`, then
  `x = −Σ_{r ≤ N} β_r D^r f^{r+1} (D x)` with `β_0 μ = 1`, `β_{r+1} (r+2)(2μ−r−1)/2 = β_r`
  (closed form `β_r = 2^{r+1}(2m−r−1)!/((r+1)!(2m)!)` for `μ = m`, `beta_closed`). On jet space `D` is the total
  derivative, `W` the derivative-weight operator and `f` lowers one derivative index
  (`f H^{(k)} = −k(k−1)/2 · H^{(k−1)}`); the instantiation to the diagonal entries of `Φ_m` is in the note
  (paper), not in Lean.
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

/-! ## The explicit linear step -/

/-- The part of the cell generator coefficient `κ_m(s, τ)` without the newest correction `Φ_m`:
`ρ_m(τ) = τ^m/m! H^{(m)} + Σ_{l=1}^{m−1} τ^{m−l}/(m−l)! Φ_l^{(m−l)}`. -/
def vLow (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (m : ℕ) (s τ : ℝ) : 𝕄 :=
  ((τ ^ m / m.factorial : ℝ) : ℂ) • iteratedDeriv m H s +
    ∑ l ∈ Finset.Icc 1 (m - 1),
      ((τ ^ (m - l) / (m - l).factorial : ℝ) : ℂ) • iteratedDeriv (m - l) (Φ l) s

theorem vCoeff_eq_vLow_add (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) {m : ℕ} (hm : 1 ≤ m) (s τ : ℝ) :
    vCoeff H Φ m s τ = vLow H Φ m s τ + Φ m s := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [vCoeff, vLow, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), Nat.add_sub_cancel, Nat.sub_self]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Complex.ofReal_one, one_smul,
    iteratedDeriv_zero, add_assoc]

/-- **The linear step (order `m`).** Under non-aliasing, for `C^∞` Hermitian `H` on `ℝ`, the canonical corrections
satisfy `e^{(i/2)ad_H} Φ_m − e^{−(i/2)ad_H} Φ_m = δ_{m,1} S(ad_H) H' − (e^{(i/2)ad_H} ρ_m(½) − e^{−(i/2)ad_H} ρ_m(−½))`,
the right side involving only `H` and `Φ_1, …, Φ_{m−1}`. -/
theorem linear_identity_step [NeZero d] {H : ℝ → 𝕄} (hH : ContDiff ℝ ∞ H) (hherm : ∀ s, (H s).IsHermitian)
    (hunit : ∀ s, IsUnit (cellAvgL (H s))) {m : ℕ} (hm : 1 ≤ m) (s : ℝ) :
    conjH (H s) (PhiOn univ H m s) (1 / 2) - conjH (H s) (PhiOn univ H m s) (-1 / 2)
      = (if m = 1 then cellAvg (H s) (deriv H s) else 0)
        - (conjH (H s) (vLow H (PhiOn univ H) m s (1 / 2)) (1 / 2)
            - conjH (H s) (vLow H (PhiOn univ H) m s (-1 / 2)) (-1 / 2)) := by
  have h := linear_identity_coeff hH hherm hunit hm s
  rw [vCoeff_eq_vLow_add _ _ hm, vCoeff_eq_vLow_add _ _ hm, conjH_add, conjH_add] at h
  rw [← h]
  abel

/-- `e^{ix/2} − e^{−ix/2} = 2i sin(x/2)`. -/
theorem exp_half_sub_exp_neg_half (x : ℝ) :
    Complex.exp (I * ((1 / 2 : ℝ) : ℂ) * (x : ℂ)) - Complex.exp (I * ((-1 / 2 : ℝ) : ℂ) * (x : ℂ))
      = 2 * I * (Real.sin (x / 2) : ℂ) := by
  rw [Complex.ofReal_sin, Complex.sin]
  have e1 : I * ((1 / 2 : ℝ) : ℂ) * (x : ℂ) = ((x / 2 : ℝ) : ℂ) * I := by push_cast; ring
  have e2 : I * ((-1 / 2 : ℝ) : ℂ) * (x : ℂ) = -((x / 2 : ℝ) : ℂ) * I := by push_cast; ring
  rw [e1, e2]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **The explicit inverse of the leading operator.** In an eigenbasis `H(s) = U diag(λ) U⋆`, every entry with
`sin((λ_p − λ_q)/2) ≠ 0` (a transition `x = λ_p − λ_q ∉ 2πℤ`; under non-aliasing, every `p, q` with
`λ_p ≠ λ_q`) of the canonical `Φ_m` is the corresponding entry of the right side of `linear_identity_step`
divided by `2i sin(x/2)`. -/
theorem PhiOn_entry_eq_div [NeZero d] {H : ℝ → 𝕄} (hH : ContDiff ℝ ∞ H) (hherm : ∀ s, (H s).IsHermitian)
    (hunit : ∀ s, IsUnit (cellAvgL (H s))) {m : ℕ} (hm : 1 ≤ m) (s : ℝ) {U : 𝕄} {lam : Fin d → ℝ}
    (hUU : star U * U = 1) (hUU' : U * star U = 1) (hHU : H s = U * diagonal (fun i ↦ (lam i : ℂ)) * star U)
    {p q : Fin d} (hpq : Real.sin ((lam p - lam q) / 2) ≠ 0) :
    (star U * PhiOn univ H m s * U) p q
      = (star U * ((if m = 1 then cellAvg (H s) (deriv H s) else 0)
          - (conjH (H s) (vLow H (PhiOn univ H) m s (1 / 2)) (1 / 2)
              - conjH (H s) (vLow H (PhiOn univ H) m s (-1 / 2)) (-1 / 2))) * U) p q
        / (2 * I * (Real.sin ((lam p - lam q) / 2) : ℂ)) := by
  have h := congrArg (fun X ↦ (star U * X * U) p q) (linear_identity_step hH hherm hunit hm s)
  simp only at h
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, conjH_eigen_entry hUU hUU' hHU,
    conjH_eigen_entry hUU hUU' hHU, ← sub_mul, exp_half_sub_exp_neg_half] at h
  have hne : (2 * I * (Real.sin ((lam p - lam q) / 2) : ℂ)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) ?_
    exact_mod_cast hpq
  rw [eq_div_iff hne, mul_comm, h]

/-! ## The local antiderivative (sl₂) -/

section SL2

variable {𝕜 V : Type*} [Field 𝕜] [CharZero 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- `f^{k+1}(D x) = D(f^{k+1} x) − c_{k+1} f^k x` with `c_k = k(2μ − k + 1)/2`. -/
theorem sl2_pow_comm (D f W : V →ₗ[𝕜] V) (hDf : ∀ v, D (f v) - f (D v) = W v)
    (hWf : ∀ v, W (f v) = f (W v) - f v) {x : V} {μ : 𝕜} (hx : W x = μ • x) :
    ∀ k : ℕ, f^[k + 1] (D x) = D (f^[k + 1] x) - (((k : 𝕜) + 1) * (2 * μ - k) / 2) • f^[k] x := by
  have hW : ∀ j : ℕ, W (f^[j] x) = (μ - j) • f^[j] x := by
    intro j
    induction j with
    | zero => simp [hx]
    | succ j ih =>
      rw [Function.iterate_succ_apply', hWf, ih, map_smul]
      push_cast
      module
  intro k
  induction k with
  | zero =>
    simp only [zero_add, Function.iterate_one, Function.iterate_zero, id_eq, Nat.cast_zero, sub_zero]
    have := hDf x
    rw [hx] at this
    rw [show (1 : 𝕜) * (2 * μ) / 2 = μ by ring, ← this]
    abel
  | succ k ih =>
    rw [Function.iterate_succ_apply' f (k + 1), ih, map_sub, map_smul]
    have h1 := hDf (f^[k + 1] x)
    rw [hW (k + 1)] at h1
    rw [Function.iterate_succ_apply' f (k + 1) x, ← Function.iterate_succ_apply' f k x]
    rw [show f (D (f^[k + 1] x)) = D (f (f^[k + 1] x)) - (μ - ((k + 1 : ℕ) : 𝕜)) • f^[k + 1] x by
      rw [← h1]; abel]
    rw [← Function.iterate_succ_apply' f (k + 1) x]
    push_cast
    rw [sub_sub, ← add_smul]
    congr 2
    ring

/-- **Telescoping.** With `β_0 μ = 1` and `β_{r+1} c_{r+2} = β_r` (`c_k = k(2μ − k + 1)/2`),
`Σ_{r ≤ N} β_r D^r f^{r+1}(D x) = β_N D^{N+1} f^{N+1} x − x`. -/
theorem sl2_antideriv (D f W : V →ₗ[𝕜] V) (hDf : ∀ v, D (f v) - f (D v) = W v)
    (hWf : ∀ v, W (f v) = f (W v) - f v) {x : V} {μ : 𝕜} (hx : W x = μ • x) (β : ℕ → 𝕜)
    (hβ0 : β 0 * μ = 1) (N : ℕ) (hβ : ∀ r < N, β (r + 1) * (((r : 𝕜) + 2) * (2 * μ - (r + 1)) / 2) = β r) :
    ∑ r ∈ Finset.range (N + 1), β r • D^[r] (f^[r + 1] (D x)) = β N • D^[N + 1] (f^[N + 1] x) - x := by
  have hc := sl2_pow_comm D f W hDf hWf hx
  have hDit : ∀ (r : ℕ) (u v : V) (c : 𝕜), D^[r] (u - c • v) = D^[r] u - c • D^[r] v := by
    intro r
    induction r with
    | zero => intro u v c; rfl
    | succ r ih => intro u v c; rw [Function.iterate_succ_apply', ih, map_sub, map_smul,
        Function.iterate_succ_apply', Function.iterate_succ_apply']
  induction N with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Function.iterate_zero, id_eq,
      Function.iterate_one]
    rw [show f (D x) = f^[0 + 1] (D x) from rfl, hc 0]
    simp only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_add, sub_zero, zero_add, Function.iterate_one]
    rw [smul_sub, smul_smul, show β 0 * ((1 : 𝕜) * (2 * μ) / 2) = 1 by
      rw [show (1 : 𝕜) * (2 * μ) / 2 = μ by ring]; exact hβ0, one_smul]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih (fun r hr ↦ hβ r (by omega)), hc (N + 1), hDit]
    rw [← Function.iterate_succ_apply D (N + 1) (f^[N + 1 + 1] x)]
    have hb := hβ N (by omega)
    rw [smul_sub, smul_smul, show β (N + 1) * ((((N + 1 : ℕ) : 𝕜) + 1) * (2 * μ - ((N + 1 : ℕ) : 𝕜)) / 2) = β N by
      rw [← hb]; push_cast; ring]
    abel

/-- **The local antiderivative.** If moreover `f^{N+1} x = 0`, then `x = −Σ_{r ≤ N} β_r D^r f^{r+1}(D x)`: `x` is
recovered from its derivative `D x` alone. -/
theorem sl2_antideriv_of_nilpotent (D f W : V →ₗ[𝕜] V) (hDf : ∀ v, D (f v) - f (D v) = W v)
    (hWf : ∀ v, W (f v) = f (W v) - f v) {x : V} {μ : 𝕜} (hx : W x = μ • x) (β : ℕ → 𝕜)
    (hβ0 : β 0 * μ = 1) (N : ℕ) (hβ : ∀ r < N, β (r + 1) * (((r : 𝕜) + 2) * (2 * μ - (r + 1)) / 2) = β r)
    (hnil : f^[N + 1] x = 0) :
    x = -∑ r ∈ Finset.range (N + 1), β r • D^[r] (f^[r + 1] (D x)) := by
  rw [sl2_antideriv D f W hDf hWf hx β hβ0 N hβ, hnil]
  have h0 : ∀ r : ℕ, D^[r] (0 : V) = 0 := by
    intro r; induction r with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply', ih, map_zero]
  rw [h0, smul_zero, zero_sub, neg_neg]

/-- The closed form `β_r = 2^{r+1}(2m − r − 1)!/((r+1)!(2m)!)` satisfies the recursion for `r + 1 < 2m`. -/
theorem beta_closed {m : ℕ} (hm : 1 ≤ m) :
    ((2 : 𝕜) ^ (0 + 1) * ((2 * m - 0 - 1).factorial : 𝕜) / ((((0 : ℕ) + 1).factorial : 𝕜) * ((2 * m).factorial : 𝕜)))
        * (m : 𝕜) = 1 ∧
      ∀ r : ℕ, r + 1 < 2 * m →
        ((2 : 𝕜) ^ (r + 1 + 1) * ((2 * m - (r + 1) - 1).factorial : 𝕜)
            / (((r + 1 + 1).factorial : 𝕜) * ((2 * m).factorial : 𝕜)))
          * (((r : 𝕜) + 2) * (2 * (m : 𝕜) - (r + 1)) / 2)
        = (2 : 𝕜) ^ (r + 1) * ((2 * m - r - 1).factorial : 𝕜)
            / (((r + 1).factorial : 𝕜) * ((2 * m).factorial : 𝕜)) := by
  have hF : ((2 * m).factorial : 𝕜) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  constructor
  · have h2m : (2 * m).factorial = (2 * m) * (2 * m - 1).factorial := by
      rw [Nat.mul_factorial_pred (by omega : 2 * m ≠ 0)]
    simp only [zero_add, pow_one, Nat.sub_zero, Nat.factorial_one, Nat.cast_one, one_mul]
    rw [h2m]
    push_cast
    have hm' : (m : 𝕜) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hf' : ((2 * m - 1).factorial : 𝕜) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    field_simp
  · intro r hr
    obtain ⟨k, hk⟩ : ∃ k, 2 * m = k + r + 2 := ⟨2 * m - r - 2, by omega⟩
    rw [show 2 * m - (r + 1) - 1 = k by omega, show 2 * m - r - 1 = k + 1 by omega]
    have hmk : 2 * (m : 𝕜) = k + r + 2 := by exact_mod_cast hk
    have hf1 : ((r + 1).factorial : 𝕜) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hr2 : ((r : 𝕜) + 1 + 1) ≠ 0 := by exact_mod_cast (by omega : r + 1 + 1 ≠ 0)
    have hkf : (k.factorial : 𝕜) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    rw [Nat.factorial_succ k, Nat.factorial_succ (r + 1), hmk]
    push_cast
    field_simp
    ring

end SL2

end RoundedClocksExt
