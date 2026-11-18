/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersNormalForm

/-!
# Item (15a): the remainder of the truncated normal form

For the non-unitary gauge `1 + Y`, `Y = Σ_{n=1}^K εⁿ X_n`, of the formal normal form (`nfX`, `nfΓ`,
`nf_coeff_identity`), the remainder
`E = (D + Σ_{n≤K} εⁿ L_n)(1 + Y) − iε Y' − (1 + Y)(D + Σ_{n≤K} εⁿ Γ_n)`
is the explicit sum of the terms of total order `> K`:
`E = Σ_{k,n ≤ K, n + k > K} ε^{n+k} (L_n X_k − X_k Γ_n) − i ε^{K+1} X_K'`
(`nf_remainder_eq`). On `[0, 1]`, under the gap, the coefficients are continuous, hence
`‖E‖ ≤ M ε^{K+1}` uniformly in `s ∈ [0, 1]` and `ε ∈ [0, 1]` (`nf_remainder_le`).

* `sum_sigma_regroup`: `Σ_{k ≤ K} Σ_{n ≤ K − k} ε^{n+k} f n k = Σ_{m ≤ K} ε^m Σ_{0<k<m} f (m − k) k`;
* `nf_remainder_eq_abs`: the identity for abstract coefficients satisfying the order-`m` equations;
* `nf_remainder_eq`, `nf_remainder_le`: the normal form.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix Filter

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- Regrouping the double sum of total order `≤ K` by total order. -/
theorem sum_sigma_regroup (K : ℕ) (ε : ℝ) (f : ℕ → ℕ → 𝕄) :
    ∑ k ∈ Finset.Ioc 0 K, ∑ n ∈ Finset.Ioc 0 (K - k), ε ^ (n + k) • f n k =
      ∑ m ∈ Finset.Ioc 0 K, ε ^ m • ∑ k ∈ Finset.Ico 1 m, f (m - k) k := by
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x ↦ ⟨x.2 + x.1, x.1⟩) (fun y ↦ ⟨y.2, y.1 - y.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Ico] at hx ⊢
    omega
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Ico] at hy ⊢
    omega
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Ioc] at hx
    ext <;> simp
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Ico] at hy
    ext
    · simp; omega
    · simp
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_Ioc] at hx
    simp only [Nat.add_sub_cancel]

/-- The derivative term `ε Σ_{n≤K} εⁿ X'_n`, shifted by one order (`X'_0 = 0`). -/
theorem nf_shift (K : ℕ) (ε : ℝ) (X' : ℕ → 𝕄) (hX0 : X' 0 = 0) :
    ε • ∑ n ∈ Finset.Ioc 0 K, ε ^ n • X' n =
      ∑ m ∈ Finset.Ioc 0 K, ε ^ m • X' (m - 1) + ε ^ (K + 1) • X' K := by
  induction K with
  | zero => simp [hX0]
  | succ K ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le _), smul_add, ih, Finset.sum_Ioc_succ_top (Nat.zero_le _)]
    rw [smul_smul, ← pow_succ', Nat.add_sub_cancel]

/-- **The remainder identity, abstract form.** If `X, Γ, L, X'` satisfy the order-`m` normal-form equations
`[D, X_m] + L_m + Σ_{0<k<m} (L_{m−k} X_k − X_k Γ_{m−k}) − i X'_{m−1} = Γ_m` for `1 ≤ m ≤ K` and `X'_0 = 0`, then the
remainder of the truncated normal form is the sum of its terms of total order `> K`. -/
theorem nf_remainder_eq_abs (K : ℕ) (ε : ℝ) (D : 𝕄) (X Γ L X' : ℕ → 𝕄)
    (hcoef : ∀ m ∈ Finset.Ioc 0 K, D * X m - X m * D +
      (L m + ∑ k ∈ Finset.Ico 1 m, (L (m - k) * X k - X k * Γ (m - k)) - I • X' (m - 1)) = Γ m)
    (hX0 : X' 0 = 0) :
    (D + ∑ n ∈ Finset.Ioc 0 K, ε ^ n • L n) * (1 + ∑ k ∈ Finset.Ioc 0 K, ε ^ k • X k) -
        I • (ε • ∑ n ∈ Finset.Ioc 0 K, ε ^ n • X' n) -
        (1 + ∑ k ∈ Finset.Ioc 0 K, ε ^ k • X k) * (D + ∑ n ∈ Finset.Ioc 0 K, ε ^ n • Γ n) =
      ∑ k ∈ Finset.Ioc 0 K, ∑ n ∈ Finset.Ioc (K - k) K, ε ^ (n + k) • (L n * X k - X k * Γ n) -
        I • (ε ^ (K + 1) • X' K) := by
  -- the derivative term, shifted by one order
  have hshift := nf_shift K ε X' hX0
  -- the double sum, split at total order `K`
  have hsplit : ∀ k ∈ Finset.Ioc 0 K, ∑ n ∈ Finset.Ioc 0 K, ε ^ (n + k) • (L n * X k - X k * Γ n) =
      ∑ n ∈ Finset.Ioc 0 (K - k), ε ^ (n + k) • (L n * X k - X k * Γ n) +
        ∑ n ∈ Finset.Ioc (K - k) K, ε ^ (n + k) • (L n * X k - X k * Γ n) := by
    intro k _
    rw [Finset.sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.sub_le K k)]
  have hlow := sum_sigma_regroup K ε (fun n k ↦ L n * X k - X k * Γ n)
  -- the coefficient of `ε^m`, `m ≤ K`, vanishes
  have hzero : ∑ m ∈ Finset.Ioc 0 K, ε ^ m • (D * X m - X m * D + L m - Γ m +
      ∑ k ∈ Finset.Ico 1 m, (L (m - k) * X k - X k * Γ (m - k)) - I • X' (m - 1)) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [← hcoef m hm]
    simp only [smul_eq_zero]
    right
    abel
  have hprod : ∀ (A B : ℕ → 𝕄), (∑ k ∈ Finset.Ioc 0 K, ε ^ k • A k) * (∑ n ∈ Finset.Ioc 0 K, ε ^ n • B n) =
      ∑ k ∈ Finset.Ioc 0 K, ∑ n ∈ Finset.Ioc 0 K, ε ^ (n + k) • (A k * B n) := by
    intro A B
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [smul_mul_smul_comm, ← pow_add, add_comm k n]
  have hprod' : ∀ (A B : ℕ → 𝕄), (∑ n ∈ Finset.Ioc 0 K, ε ^ n • B n) * (∑ k ∈ Finset.Ioc 0 K, ε ^ k • A k) =
      ∑ k ∈ Finset.Ioc 0 K, ∑ n ∈ Finset.Ioc 0 K, ε ^ (n + k) • (B n * A k) := by
    intro A B
    rw [Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [smul_mul_smul_comm, ← pow_add]
  have hcross : ∑ k ∈ Finset.Ioc 0 K, ∑ n ∈ Finset.Ioc 0 K, ε ^ (n + k) • (L n * X k - X k * Γ n) =
      (∑ n ∈ Finset.Ioc 0 K, ε ^ n • L n) * (∑ k ∈ Finset.Ioc 0 K, ε ^ k • X k) -
        (∑ k ∈ Finset.Ioc 0 K, ε ^ k • X k) * (∑ n ∈ Finset.Ioc 0 K, ε ^ n • Γ n) := by
    rw [hprod' X L, hprod X Γ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    simp_rw [smul_sub]
  have hfull : ∑ k ∈ Finset.Ioc 0 K, ∑ n ∈ Finset.Ioc 0 K, ε ^ (n + k) • (L n * X k - X k * Γ n) =
      ∑ m ∈ Finset.Ioc 0 K, ε ^ m • ∑ k ∈ Finset.Ico 1 m, (L (m - k) * X k - X k * Γ (m - k)) +
        ∑ k ∈ Finset.Ioc 0 K, ∑ n ∈ Finset.Ioc (K - k) K, ε ^ (n + k) • (L n * X k - X k * Γ n) := by
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hlow]
  -- assemble
  have hlin : ∑ m ∈ Finset.Ioc 0 K, ε ^ m • (D * X m - X m * D + L m - Γ m +
      ∑ k ∈ Finset.Ico 1 m, (L (m - k) * X k - X k * Γ (m - k)) - I • X' (m - 1)) =
      D * (∑ k ∈ Finset.Ioc 0 K, ε ^ k • X k) - (∑ k ∈ Finset.Ioc 0 K, ε ^ k • X k) * D +
        ∑ n ∈ Finset.Ioc 0 K, ε ^ n • L n - ∑ n ∈ Finset.Ioc 0 K, ε ^ n • Γ n +
        ∑ m ∈ Finset.Ioc 0 K, ε ^ m • ∑ k ∈ Finset.Ico 1 m, (L (m - k) * X k - X k * Γ (m - k)) -
        I • ∑ m ∈ Finset.Ioc 0 K, ε ^ m • X' (m - 1) := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    simp only [smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_smul_comm,
      smul_mul_assoc, smul_comm (I : ℂ) (ε ^ _ : ℝ)]
  have e1 := hlin.symm.trans hzero
  have e2 := hcross.symm.trans hfull
  rw [hshift]
  clear hlin hzero hcross hfull hlow hsplit hshift hprod hprod' hcoef
  generalize (∑ k ∈ Finset.Ioc 0 K, ε ^ k • X k) = Y at e1 e2 ⊢
  generalize (∑ n ∈ Finset.Ioc 0 K, ε ^ n • L n) = LL at e1 e2 ⊢
  generalize (∑ n ∈ Finset.Ioc 0 K, ε ^ n • Γ n) = GG at e1 e2 ⊢
  generalize (∑ m ∈ Finset.Ioc 0 K, ε ^ m • ∑ k ∈ Finset.Ico 1 m, (L (m - k) * X k - X k * Γ (m - k))) = Gr
    at e1 e2 ⊢
  generalize (∑ k ∈ Finset.Ioc 0 K, ∑ n ∈ Finset.Ioc (K - k) K, ε ^ (n + k) • (L n * X k - X k * Γ n)) = Hi
    at e1 e2 ⊢
  generalize (∑ m ∈ Finset.Ioc 0 K, ε ^ m • X' (m - 1)) = Sh at e1 e2 ⊢
  rw [← sub_eq_zero]
  have hrw : (D + LL) * (1 + Y) - I • (Sh + ε ^ (K + 1) • X' K) - (1 + Y) * (D + GG) -
      (Hi - I • (ε ^ (K + 1) • X' K)) =
      (D * Y - Y * D + LL - GG + Gr - I • Sh) + (LL * Y - Y * GG - (Gr + Hi)) := by
    simp only [mul_add, add_mul, mul_one, one_mul, smul_add]
    abel
  rw [hrw, ← e1, e2, sub_self, add_zero]

/-- **The remainder of the truncated normal form** (`thm:nf`, gauge `1 + Σ_{n≤K} εⁿ X_n`, `X_n = nfX`,
`Γ_n = nfΓ`): at a point where the `λ_p` are distinct, the remainder is the sum of the terms of total order `> K`. -/
theorem nf_remainder_eq {lam : Fin d → ℝ → ℝ} (L : ℕ → ℝ → 𝕄) {s : ℝ}
    (hinj : Function.Injective fun p ↦ lam p s) (K : ℕ) (ε : ℝ) :
    (diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, ε ^ n • L n s) *
        (1 + ∑ k ∈ Finset.Ioc 0 K, ε ^ k • nfX lam L k s) -
        I • (ε • ∑ n ∈ Finset.Ioc 0 K, ε ^ n • derivWithin (nfX lam L n) (Icc 0 1) s) -
        (1 + ∑ k ∈ Finset.Ioc 0 K, ε ^ k • nfX lam L k s) *
          (diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, ε ^ n • nfΓ lam L n s) =
      ∑ k ∈ Finset.Ioc 0 K, ∑ n ∈ Finset.Ioc (K - k) K,
          ε ^ (n + k) • (L n s * nfX lam L k s - nfX lam L k s * nfΓ lam L n s) -
        I • (ε ^ (K + 1) • derivWithin (nfX lam L K) (Icc 0 1) s) := by
  refine nf_remainder_eq_abs K ε _ (fun n ↦ nfX lam L n s) (fun n ↦ nfΓ lam L n s) (fun n ↦ L n s)
    (fun n ↦ derivWithin (nfX lam L n) (Icc 0 1) s) ?_ ?_
  · intro m hm
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by rw [Finset.mem_Ioc] at hm; omega⟩
    simpa only [Nat.add_sub_cancel] using nf_coeff_identity L hinj n
  · have h0 : nfX lam L 0 = fun _ ↦ 0 := funext fun t ↦ nfX_zero lam L t
    show derivWithin (nfX lam L 0) (Icc 0 1) s = 0
    rw [h0]; exact derivWithin_const (𝕜 := ℝ) (F := 𝕄) (Icc 0 1) (0 : 𝕄) ▸ rfl

/-- The normal-form remainder constant in terms of bounds on `L_n`, `X_n`, `Γ_n` and `X_K'`. -/
def nfRemConst (K : ℕ) (bL bX bG : ℕ → ℝ) (bD : ℝ) : ℝ :=
  ∑ k ∈ Finset.Ioc 0 K, ∑ n ∈ Finset.Ioc (K - k) K, (bL n * bX k + bX k * bG n) + bD

/-- `nf_remainder_le` with the constant explicit (`nfRemConst`) in bounds on `L_n`, `X_n = nfX`, `Γ_n = nfΓ` and
`X_K'` over `[0, 1]`. -/
theorem nf_remainder_le_of_bound {lam : Fin d → ℝ → ℝ} {L : ℕ → ℝ → 𝕄}
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s) (K : ℕ) {bL bX bG : ℕ → ℝ} {bD : ℝ}
    (hbL : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, ‖L n s‖ ≤ bL n)
    (hbX : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, ‖nfX lam L n s‖ ≤ bX n)
    (hbG : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, ‖nfΓ lam L n s‖ ≤ bG n)
    (hbD : ∀ s ∈ Icc (0 : ℝ) 1, ‖derivWithin (nfX lam L K) (Icc 0 1) s‖ ≤ bD) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ ε ∈ Icc (0 : ℝ) 1,
      ‖(diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, ε ^ n • L n s) *
          (1 + ∑ k ∈ Finset.Ioc 0 K, ε ^ k • nfX lam L k s) -
          I • (ε • ∑ n ∈ Finset.Ioc 0 K, ε ^ n • derivWithin (nfX lam L n) (Icc 0 1) s) -
          (1 + ∑ k ∈ Finset.Ioc 0 K, ε ^ k • nfX lam L k s) *
            (diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, ε ^ n • nfΓ lam L n s)‖ ≤
        nfRemConst K bL bX bG bD * ε ^ (K + 1) := by
  intro s hs ε hε
  unfold nfRemConst
  have hinj : Function.Injective fun p ↦ lam p s := fun p q h ↦ by
    by_contra hpq
    exact hsep s hs p q hpq h
  rw [nf_remainder_eq L hinj K ε]
  have hε0 : 0 ≤ ε := hε.1
  have hpow : ∀ k ∈ Finset.Ioc 0 K, ∀ n ∈ Finset.Ioc (K - k) K, ε ^ (n + k) ≤ ε ^ (K + 1) := by
    intro k hk n hn
    rw [Finset.mem_Ioc] at hk hn
    exact pow_le_pow_of_le_one hε0 hε.2 (by omega)
  have hterm : ∀ k ∈ Finset.Ioc 0 K, ∀ n ∈ Finset.Ioc (K - k) K,
      ‖ε ^ (n + k) • (L n s * nfX lam L k s - nfX lam L k s * nfΓ lam L n s)‖ ≤
        ε ^ (K + 1) * (bL n * bX k + bX k * bG n) := by
    intro k hk n hn
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hε0 _)]
    have hc : ‖L n s * nfX lam L k s - nfX lam L k s * nfΓ lam L n s‖ ≤ bL n * bX k + bX k * bG n := by
      refine (norm_sub_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_) ((norm_mul_le _ _).trans ?_))
      · exact mul_le_mul (hbL n s hs) (hbX k s hs) (norm_nonneg _) ((norm_nonneg _).trans (hbL n s hs))
      · exact mul_le_mul (hbX k s hs) (hbG n s hs) (norm_nonneg _) ((norm_nonneg _).trans (hbX k s hs))
    exact mul_le_mul (hpow k hk n hn) hc (norm_nonneg _) (pow_nonneg hε0 _)
  have hsum : ‖∑ k ∈ Finset.Ioc 0 K, ∑ n ∈ Finset.Ioc (K - k) K,
      ε ^ (n + k) • (L n s * nfX lam L k s - nfX lam L k s * nfΓ lam L n s)‖ ≤
      ε ^ (K + 1) * ∑ k ∈ Finset.Ioc 0 K, ∑ n ∈ Finset.Ioc (K - k) K, (bL n * bX k + bX k * bG n) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun n hn ↦ hterm k hk n hn
  have hlast : ‖I • (ε ^ (K + 1) • derivWithin (nfX lam L K) (Icc 0 1) s)‖ ≤ ε ^ (K + 1) * bD := by
    rw [norm_smul, Complex.norm_I, one_mul, norm_smul, Real.norm_of_nonneg (pow_nonneg hε0 _)]
    exact mul_le_mul_of_nonneg_left (hbD s hs) (pow_nonneg hε0 _)
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ ε ^ (K + 1) * ∑ k ∈ Finset.Ioc 0 K, ∑ n ∈ Finset.Ioc (K - k) K, (bL n * bX k + bX k * bG n) +
        ε ^ (K + 1) * bD := add_le_add hsum hlast
    _ = _ := by ring

/-- **Uniform remainder of the truncated normal form.** For `λ_p`, `L_n` `C^∞` on `[0, 1]` with pointwise distinct
`λ_p`, there is `M` with `‖E_K(ε, s)‖ ≤ M ε^{K+1}` for all `s ∈ [0, 1]` and `ε ∈ [0, 1]`, where `E_K` is the remainder
of `nf_remainder_eq`. -/
theorem nf_remainder_le {lam : Fin d → ℝ → ℝ} {L : ℕ → ℝ → 𝕄} (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1))
    (hL : ∀ n, ContDiffOn ℝ ∞ (L n) (Icc 0 1))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s) (K : ℕ) :
    ∃ M : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ ε ∈ Icc (0 : ℝ) 1,
      ‖(diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, ε ^ n • L n s) *
          (1 + ∑ k ∈ Finset.Ioc 0 K, ε ^ k • nfX lam L k s) -
          I • (ε • ∑ n ∈ Finset.Ioc 0 K, ε ^ n • derivWithin (nfX lam L n) (Icc 0 1) s) -
          (1 + ∑ k ∈ Finset.Ioc 0 K, ε ^ k • nfX lam L k s) *
            (diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, ε ^ n • nfΓ lam L n s)‖ ≤
        M * ε ^ (K + 1) := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hbd : ∀ f : ℝ → 𝕄, ContinuousOn f (Icc 0 1) → ∃ b : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ‖f s‖ ≤ b :=
    fun f hf ↦ isCompact_Icc.exists_bound_of_continuousOn hf
  have hnf := contDiffOn_nfRes hlam hL hsep
  choose bL hbL using fun n ↦ hbd (L n) (hL n).continuousOn
  choose bX hbX using fun n ↦ hbd (nfX lam L n) (hnf n).2.1.continuousOn
  choose bG hbG using fun n ↦ hbd (nfΓ lam L n) (hnf n).2.2.continuousOn
  obtain ⟨bD, hbD⟩ := hbd (derivWithin (nfX lam L K) (Icc 0 1))
    ((hnf K).2.1.continuousOn_derivWithin hD (by exact_mod_cast le_top))
  exact ⟨_, nf_remainder_le_of_bound hsep K hbL hbX hbG hbD⟩

end RoundedClocksExt
