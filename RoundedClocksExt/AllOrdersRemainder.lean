/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersTaylor
public import RoundedClocksExt.AllOrdersDysonSeries

/-!
# All orders: the corrected generator and its expansion

Towards Lemma `cell` of `analysis/higher-order/allorders.tex`:

* `dysonG_congr_gen`: the Dyson coefficient `U_q` depends on the generator family only through
  `g_1, …, g_q` (so the coefficients of the generator truncated at order `K` agree with those of
  Definition 1 through order `K`).
* `corrGen`: the corrected generator `K̃_K = H + Σ_{n=1}^{K} ε^n Φ_n`.
* `taylor_poly_eq_vCoeff`: the Taylor polynomials of `H` (order `K`) and of `ε^n Φ_n` (order `K - n`)
  at `s`, evaluated at `s + ετ`, reassemble into `H(s) + Σ_{m=1}^{K} ε^m v_m(τ)`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `U_q` uses only `g_1, …, g_q`. -/
theorem dysonG_congr_gen {g g' : ℕ → ℝ → 𝕄} :
    ∀ q, (∀ m, 1 ≤ m → m ≤ q → g m = g' m) → ∀ τ, dysonG g q τ = dysonG g' q τ := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro h τ
    cases q with
    | zero => rw [dysonG_zero, dysonG_zero]
    | succ q =>
      rw [dysonG_succ, dysonG_succ]
      refine congrArg (fun X : 𝕄 ↦ (-I) • X) (intervalIntegral.integral_congr fun σ _ ↦ ?_)
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm' := Finset.mem_range.mp hm
      rw [h (m + 1) (by omega) (by omega),
        ih (q - m) (by omega) (fun l hl1 hl2 ↦ h l hl1 (by omega)) σ]

/-- `Σ_{m=1}^{K} f m = Σ_{k<K} f (k+1)`. -/
theorem sum_Icc_one {M : Type*} [AddCommMonoid M] (f : ℕ → M) (K : ℕ) :
    ∑ m ∈ Finset.Icc 1 K, f m = ∑ k ∈ Finset.range K, f (k + 1) := by
  have : Finset.Icc 1 K = Finset.Ico 1 (K + 1) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [this, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm]

/-- The corrected generator truncated at order `K`: `K̃_K(t) = H(t) + Σ_{n=1}^{K} ε^n Φ_n(t)`. -/
def corrGen (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (K : ℕ) (ε t : ℝ) : 𝕄 :=
  H t + ∑ n ∈ Finset.Icc 1 K, (ε ^ n) • Φ n t

/-- Reindexing `(m, l) ↦ (l, k = m - l)` in the triangular double sum over `1 ≤ l ≤ m ≤ K`. -/
theorem sum_Icc_Icc_eq {M : Type*} [AddCommMonoid M] (G : ℕ → ℕ → M) (K : ℕ) :
    ∑ m ∈ Finset.Icc 1 K, ∑ l ∈ Finset.Icc 1 m, G l (m - l) =
      ∑ l ∈ Finset.Icc 1 K, ∑ k ∈ Finset.range (K - l + 1), G l k := by
  rw [Finset.sum_comm' (s' := fun l ↦ Finset.Icc l K) (t' := Finset.Icc 1 K)]
  · refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlK := (Finset.mem_Icc.mp hl).2
    have : Finset.Icc l K = Finset.Ico l (K + 1) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [this, Finset.sum_Ico_eq_sum_range, show K + 1 - l = K - l + 1 by omega]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_sub_cancel_left]
  · intro m l
    simp only [Finset.mem_Icc]
    omega

/-- `vₘ` with real scalars. -/
theorem vCoeff_eq_real_smul (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (m : ℕ) (s τ : ℝ) :
    vCoeff H Φ m s τ = (τ ^ m / m.factorial : ℝ) • iteratedDeriv m H s +
      ∑ l ∈ Finset.Icc 1 m, (τ ^ (m - l) / (m - l).factorial : ℝ) • iteratedDeriv (m - l) (Φ l) s := by
  unfold vCoeff
  simp_rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

/-- **The Taylor polynomials reassemble into the expansion of Definition 1.** -/
theorem taylor_poly_eq_vCoeff (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (K : ℕ) (ε s τ : ℝ) :
    (∑ k ∈ Finset.range (K + 1), ((ε * τ) ^ k / k.factorial : ℝ) • iteratedDeriv k H s) +
      ∑ n ∈ Finset.Icc 1 K, (ε ^ n) • ∑ k ∈ Finset.range (K - n + 1),
        ((ε * τ) ^ k / k.factorial : ℝ) • iteratedDeriv k (Φ n) s =
    H s + ∑ m ∈ Finset.Icc 1 K, (ε ^ m) • vCoeff H Φ m s τ := by
  -- the `H` part
  have hH : ∑ k ∈ Finset.range (K + 1), ((ε * τ) ^ k / k.factorial : ℝ) • iteratedDeriv k H s =
      H s + ∑ m ∈ Finset.Icc 1 K, (ε ^ m) • ((τ ^ m / m.factorial : ℝ) • iteratedDeriv m H s) := by
    rw [Finset.sum_range_succ', sum_Icc_one, add_comm]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, iteratedDeriv_zero]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, mul_pow]
    congr 1
    ring
  -- the `Φ` part
  have hΦ : ∑ n ∈ Finset.Icc 1 K, (ε ^ n) • ∑ k ∈ Finset.range (K - n + 1),
        ((ε * τ) ^ k / k.factorial : ℝ) • iteratedDeriv k (Φ n) s =
      ∑ m ∈ Finset.Icc 1 K, (ε ^ m) • ∑ l ∈ Finset.Icc 1 m,
        (τ ^ (m - l) / (m - l).factorial : ℝ) • iteratedDeriv (m - l) (Φ l) s := by
    simp_rw [Finset.smul_sum]
    have e1 : ∑ n ∈ Finset.Icc 1 K, ∑ k ∈ Finset.range (K - n + 1),
        (ε ^ n) • (((ε * τ) ^ k / k.factorial : ℝ) • iteratedDeriv k (Φ n) s) =
        ∑ l ∈ Finset.Icc 1 K, ∑ k ∈ Finset.range (K - l + 1),
          (ε ^ (l + k)) • ((τ ^ k / k.factorial : ℝ) • iteratedDeriv k (Φ l) s) := by
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_smul, smul_smul, mul_pow, pow_add]
      congr 1
      ring
    have e2 : ∑ m ∈ Finset.Icc 1 K, ∑ l ∈ Finset.Icc 1 m,
        (ε ^ m) • ((τ ^ (m - l) / (m - l).factorial : ℝ) • iteratedDeriv (m - l) (Φ l) s) =
        ∑ m ∈ Finset.Icc 1 K, ∑ l ∈ Finset.Icc 1 m,
          (ε ^ (l + (m - l))) • ((τ ^ (m - l) / (m - l).factorial : ℝ) •
            iteratedDeriv (m - l) (Φ l) s) := by
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Nat.add_sub_cancel' (Finset.mem_Icc.mp hl).2]
    rw [e1, e2, sum_Icc_Icc_eq (fun l k ↦ (ε ^ (l + k)) •
      ((τ ^ k / k.factorial : ℝ) • iteratedDeriv k (Φ l) s)) K]
  rw [hH, hΦ, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [vCoeff_eq_real_smul, smul_add]

/-- **The remainder of the corrected generator (Lemma `cell`, Taylor step).** For `C^∞` `H` and
`Φₙ` with `‖H^{(K+1)}‖ ≤ C_H` and `‖Φₙ^{(K+1-n)}‖ ≤ C_n` on `[0,1]`, and `|τ| ≤ 1/2`, `0 ≤ ε`,
`s, s + ετ ∈ [0,1]`:
`‖K̃_K(s + ετ) - (H(s) + Σ_{m=1}^{K} ε^m vₘ(τ))‖ ≤ (C_H + Σ_n C_n) ε^{K+1}`. -/
theorem norm_corrGen_remainder_le {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} (hH : ContDiff ℝ ∞ H)
    (hΦ : ∀ n, ContDiff ℝ ∞ (Φ n)) (K : ℕ) {CH : ℝ} {CΦ : ℕ → ℝ}
    (hCH : ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv (K + 1) H y‖ ≤ CH)
    (hCΦ : ∀ n ∈ Finset.Icc 1 K, ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv (K - n + 1) (Φ n) y‖ ≤ CΦ n)
    {ε s τ : ℝ} (hε0 : 0 ≤ ε) (hτ : |τ| ≤ 1 / 2) (hs : s ∈ Icc (0 : ℝ) 1)
    (hx : s + ε * τ ∈ Icc (0 : ℝ) 1) :
    ‖corrGen H Φ K ε (s + ε * τ) - (H s + ∑ m ∈ Finset.Icc 1 K, (ε ^ m) • vCoeff H Φ m s τ)‖ ≤
      (CH + ∑ n ∈ Finset.Icc 1 K, CΦ n) * ε ^ (K + 1) := by
  have hx' : s + ε * τ - s = ε * τ := add_sub_cancel_left s (ε * τ)
  have hετ : |ε * τ| ≤ ε := by
    rw [abs_mul, abs_of_nonneg hε0]
    nlinarith [abs_nonneg τ]
  have hετ0 : 0 ≤ |ε * τ| := abs_nonneg _
  -- Taylor for `H`
  have h1 := norm_taylor_remainder_le hH K hCH s hs (s + ε * τ) hx
  rw [hx'] at h1
  -- Taylor for the `Φₙ`
  have h2 : ∀ n ∈ Finset.Icc 1 K, ‖Φ n (s + ε * τ) - ∑ k ∈ Finset.range (K - n + 1),
      ((ε * τ) ^ k / k.factorial : ℝ) • iteratedDeriv k (Φ n) s‖ ≤
        CΦ n * |ε * τ| ^ (K - n + 1) := fun n hn ↦ by
    have := norm_taylor_remainder_le (hΦ n) (K - n) (hCΦ n hn) s hs (s + ε * τ) hx
    rwa [hx'] at this
  -- the decomposition
  rw [← taylor_poly_eq_vCoeff H Φ K ε s τ]
  have hdec : corrGen H Φ K ε (s + ε * τ) -
      ((∑ k ∈ Finset.range (K + 1), ((ε * τ) ^ k / k.factorial : ℝ) • iteratedDeriv k H s) +
        ∑ n ∈ Finset.Icc 1 K, (ε ^ n) • ∑ k ∈ Finset.range (K - n + 1),
          ((ε * τ) ^ k / k.factorial : ℝ) • iteratedDeriv k (Φ n) s) =
      (H (s + ε * τ) - ∑ k ∈ Finset.range (K + 1),
        ((ε * τ) ^ k / k.factorial : ℝ) • iteratedDeriv k H s) +
      ∑ n ∈ Finset.Icc 1 K, (ε ^ n) • (Φ n (s + ε * τ) - ∑ k ∈ Finset.range (K - n + 1),
        ((ε * τ) ^ k / k.factorial : ℝ) • iteratedDeriv k (Φ n) s) := by
    unfold corrGen
    simp only [smul_sub, Finset.sum_sub_distrib]
    abel
  rw [hdec]
  -- the bounds
  have hCH0 : 0 ≤ CH := (norm_nonneg _).trans (hCH 0 (by norm_num))
  have hεK : |ε * τ| ^ (K + 1) ≤ ε ^ (K + 1) := pow_le_pow_left₀ hετ0 hετ _
  have hterm : ∀ n ∈ Finset.Icc 1 K, ‖(ε ^ n) • (Φ n (s + ε * τ) -
      ∑ k ∈ Finset.range (K - n + 1), ((ε * τ) ^ k / k.factorial : ℝ) • iteratedDeriv k (Φ n) s)‖
        ≤ CΦ n * ε ^ (K + 1) := by
    intro n hn
    have hnK := (Finset.mem_Icc.mp hn).2
    have hC0 : 0 ≤ CΦ n := (norm_nonneg _).trans (hCΦ n hn 0 (by norm_num))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hε0 n)]
    refine (mul_le_mul_of_nonneg_left (h2 n hn) (pow_nonneg hε0 n)).trans ?_
    have hpow : |ε * τ| ^ (K - n + 1) ≤ ε ^ (K - n + 1) := pow_le_pow_left₀ hετ0 hετ _
    calc ε ^ n * (CΦ n * |ε * τ| ^ (K - n + 1)) ≤ ε ^ n * (CΦ n * ε ^ (K - n + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hC0) (pow_nonneg hε0 n)
      _ = CΦ n * ε ^ (K + 1) := by
          rw [show K + 1 = n + (K - n + 1) by omega, pow_add]; ring
  calc ‖(H (s + ε * τ) - ∑ k ∈ Finset.range (K + 1),
        ((ε * τ) ^ k / k.factorial : ℝ) • iteratedDeriv k H s) +
      ∑ n ∈ Finset.Icc 1 K, (ε ^ n) • (Φ n (s + ε * τ) - ∑ k ∈ Finset.range (K - n + 1),
        ((ε * τ) ^ k / k.factorial : ℝ) • iteratedDeriv k (Φ n) s)‖
      ≤ CH * |ε * τ| ^ (K + 1) + ∑ n ∈ Finset.Icc 1 K, CΦ n * ε ^ (K + 1) :=
        (norm_add_le _ _).trans (add_le_add h1 ((norm_sum_le _ _).trans
          (Finset.sum_le_sum hterm)))
    _ ≤ CH * ε ^ (K + 1) + ∑ n ∈ Finset.Icc 1 K, CΦ n * ε ^ (K + 1) :=
        add_le_add (mul_le_mul_of_nonneg_left hεK hCH0) le_rfl
    _ = (CH + ∑ n ∈ Finset.Icc 1 K, CΦ n) * ε ^ (K + 1) := by
        rw [add_mul, Finset.sum_mul]

end RoundedClocksExt
