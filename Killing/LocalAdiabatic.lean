/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDriftAdiabatic

/-!
# The local adiabatic theorem in the adjoint representation

Bringewatt–Jarret–Mooney (Proc. R. Soc. A 481:20240193) prove their Lemma 10 (local adiabatic theorem) with resolvents,
after shifting `H` to an `H'` that makes the two block ground energies `μ`, `μ̄` equal (their Assumption 1). In the
adjoint representation the near-degeneracy `μ ≈ μ̄` is invisible: `Ṗ_μ` maps `P_μ` only into `M^⊥ = 1 − (P_μ + P_μ̄)`,
never onto `P_μ̄`, so `Ṗ_μ = [A_⊥, X]` is solved by the reduced resolvent of `A_⊥` on `M^⊥` alone.

* `prsa_eigen`: `P_μ` is an eigenprojection of `A_⊥ = H + Δ^⊥`, and `M` commutes with `A_⊥`.
* `commutator_solution`, `norm_blocks_le`: `X = R Y P − P Y R` solves `[A, X] = Y` with `‖X‖ ≤ ‖R‖ ‖Y‖`.
* `deriv_proj_blocks`, `hasDerivAt_proj_blocks`: the block form of `Ṗ_μ`.
* `local_adiabatic`: `‖V(r) P_μ(0) V(r)⋆ − P_μ(r)‖ ≤ (2 sup‖Ṗ_μ‖/δ + b)/T`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology
open Complex Set Matrix

noncomputable section

namespace Killing

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ### L1: the eigenprojection of `A_⊥` -/

/-- **`P_μ` is an eigenprojection of `A_⊥ = H + Δ^⊥`.** With `M = P_μ + P_μ̄`, `Δ^⊥ = (1 − M) Δ (1 − M)`:
`A_⊥ P_μ = μ P_μ` and `[A_⊥, M] = 0`, for any `Δ` (the block structure of `Δ` and `[H, P_S] = 0` are not needed). -/
theorem prsa_eigen {H Δ PS Pμ Pν M : 𝕄} {μ ν : ℝ} (hH : star H = H) (hPS : star PS = PS)
    (hPμ : star Pμ = Pμ) (hPν : star Pν = Pν) (hPμμ : Pμ * Pμ = Pμ) (hPνν : Pν * Pν = Pν)
    (hμS : Pμ * PS = Pμ) (hνS : Pν * PS = 0)
    (hHμ : H * Pμ = (μ : ℂ) • Pμ) (hHν : H * Pν = (ν : ℂ) • Pν) (hM : M = Pμ + Pν) :
    (H + (1 - M) * Δ * (1 - M)) * Pμ = (μ : ℂ) • Pμ ∧
      (H + (1 - M) * Δ * (1 - M)) * M = M * (H + (1 - M) * Δ * (1 - M)) := by
  have hSμ : PS * Pμ = Pμ := by
    have := congrArg star hμS
    rwa [Matrix.star_mul, hPS, hPμ] at this
  have hνμ : Pν * Pμ = 0 := by rw [← hSμ, ← Matrix.mul_assoc, hνS, Matrix.zero_mul]
  have hμν : Pμ * Pν = 0 := by
    have := congrArg star hνμ
    rwa [Matrix.star_mul, hPν, hPμ, star_zero] at this
  have hMμ : (1 - M) * Pμ = 0 := by
    rw [hM, Matrix.sub_mul, Matrix.one_mul, Matrix.add_mul, hPμμ, hνμ, add_zero, sub_self]
  have hMM : (1 - M) * M = 0 := by
    rw [hM, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, hPμμ, hνμ, hμν,
      hPνν, zero_add, add_zero, sub_self]
  have hMM' : M * (1 - M) = 0 := by
    rw [hM, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, hPμμ, hνμ, hμν,
      hPνν, zero_add, add_zero, sub_self]
  have hHM : H * M = (μ : ℂ) • Pμ + (ν : ℂ) • Pν := by rw [hM, Matrix.mul_add, hHμ, hHν]
  have hMH : M * H = (μ : ℂ) • Pμ + (ν : ℂ) • Pν := by
    have := congrArg star hHM
    rw [hM, Matrix.star_mul, hH, star_add, star_add, star_smul, star_smul, hPμ, hPν] at this
    simpa [hM] using this
  refine ⟨?_, ?_⟩
  · rw [Matrix.add_mul, hHμ, Matrix.mul_assoc, hMμ, Matrix.mul_zero, add_zero]
  · rw [Matrix.add_mul, Matrix.mul_add, hHM, hMH, Matrix.mul_assoc, hMM, Matrix.mul_zero,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hMM', Matrix.zero_mul, Matrix.zero_mul]

/-! ### L2: the commutator equation -/

/-- **Solving `[A, X] = Y` off-diagonally.** If `A P = μ P = P A`, `R` inverts `A − μ` on `1 − M` from both sides,
and `Y = P Y (1 − M) + (1 − M) Y P`, then `X = R Y P − P Y R` solves `A X − X A = Y`. -/
theorem commutator_solution {A P M Y R : 𝕄} {μ : ℂ} (hAP : A * P = μ • P) (hPA : P * A = μ • P)
    (hY : Y = P * Y * (1 - M) + (1 - M) * Y * P)
    (hRl : (A - μ • (1 : 𝕄)) * R = 1 - M) (hRr : R * (A - μ • (1 : 𝕄)) = 1 - M) :
    A * (R * Y * P - P * Y * R) - (R * Y * P - P * Y * R) * A = Y := by
  have hAR : A * R = (1 - M) + μ • R := by
    rw [← hRl, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_add_cancel]
  have hRA : R * A = (1 - M) + μ • R := by
    rw [← hRr, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, sub_add_cancel]
  calc A * (R * Y * P - P * Y * R) - (R * Y * P - P * Y * R) * A
        = (A * R) * Y * P - (A * P) * Y * R - R * Y * (P * A) + P * Y * (R * A) := by noncomm_ring
    _ = ((1 - M) + μ • R) * Y * P - (μ • P) * Y * R - R * Y * (μ • P) + P * Y * ((1 - M) + μ • R) := by
        rw [hAR, hAP, hPA, hRA]
    _ = P * Y * (1 - M) + (1 - M) * Y * P := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
        abel
    _ = Y := hY.symm

/-- A Hermitian idempotent has norm at most one. -/
theorem norm_le_one_of_proj {P : 𝕄} (hP : star P = P) (hPP : P * P = P) : ‖P‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := P)
  rw [hP, hPP] at h
  nlinarith [norm_nonneg P]

/-- If `x^(2^k) ≤ 2 c^(2^k)` for every `k`, then `x ≤ c`. -/
theorem le_of_pow_two_pow_le {x c : ℝ} (hc : 0 ≤ c) (h : ∀ k : ℕ, x ^ (2 ^ k) ≤ 2 * c ^ (2 ^ k)) : x ≤ c := by
  by_contra hlt
  push_neg at hlt
  rcases hc.eq_or_lt with hc0 | hcpos
  · have h0 := h 0
    subst hc0
    simp only [pow_zero, pow_one, mul_zero] at h0
    linarith
  · set r := x / c with hr
    have hr1 : 1 < r := (one_lt_div hcpos).mpr hlt
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (r - 1))
    have h1 : 1 < (k : ℝ) * (r - 1) := by rwa [div_lt_iff₀ (by linarith)] at hk
    have h2 : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self).le
    have h3 := one_add_mul_le_pow (show (-2 : ℝ) ≤ r - 1 by linarith) (2 ^ k)
    have h4 : r ^ (2 ^ k) ≤ 2 := by
      rw [hr, div_pow, div_le_iff₀ (pow_pos hcpos _)]
      exact h k
    rw [add_sub_cancel] at h3
    push_cast at h3
    nlinarith [mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ r - 1 by linarith)]

/-- **The sharp norm bound.** If `P` is a Hermitian idempotent and `R P = 0 = P R`, then the two blocks of
`X = R Y P − P Y R` are orthogonal and `‖X‖ ≤ ‖R‖ ‖Y‖` (not `2‖R‖‖Y‖`). Proof: `X⋆X = Z + W` with `Z W = W Z = 0`, so
`‖X‖^(2^(k+1)) = ‖(X⋆X)^(2^k)‖ ≤ ‖Z‖^(2^k) + ‖W‖^(2^k) ≤ 2 (‖R‖‖Y‖)^(2^(k+1))` for every `k`. -/
theorem norm_blocks_le {P R Y : 𝕄} (hP : star P = P) (hPP : P * P = P) (hRP : R * P = 0) (hPR : P * R = 0) :
    ‖R * Y * P - P * Y * R‖ ≤ ‖R‖ * ‖Y‖ := by
  set B := R * Y * P with hB
  set C := P * Y * R with hC
  set K := ‖R‖ * ‖Y‖ with hK
  have hK0 : 0 ≤ K := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hPn := norm_le_one_of_proj hP hPP
  have hBn : ‖B‖ ≤ K :=
    (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left hPn (norm_nonneg _)).trans
      (by rw [mul_one]; exact norm_mul_le _ _))
  have hCn : ‖C‖ ≤ K := by
    refine (norm_mul_le _ _).trans ?_
    calc ‖P * Y‖ * ‖R‖ ≤ (‖P‖ * ‖Y‖) * ‖R‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖Y‖) * ‖R‖ := by gcongr
      _ = K := by rw [hK]; ring
  have hsRP : star R * P = 0 := by
    have := congrArg star hPR
    rwa [Matrix.star_mul, hP, star_zero] at this
  have hPsR : P * star R = 0 := by
    have := congrArg star hRP
    rwa [Matrix.star_mul, hP, star_zero] at this
  have hBC : star B * C = 0 := by
    rw [show star B * C = P * star Y * (star R * P) * Y * R by
      simp only [hB, hC, Matrix.star_mul, hP, Matrix.mul_assoc], hsRP]
    simp
  have hCB : star C * B = 0 := by
    rw [show star C * B = star R * star Y * (P * R) * Y * P by
      simp only [hB, hC, Matrix.star_mul, hP, Matrix.mul_assoc], hPR]
    simp
  set Z := star B * B with hZ
  set W := star C * C with hW
  have hZW : Z * W = 0 := by
    rw [show Z * W = star B * (R * Y * (P * star R) * star Y * P) * C by
      simp only [hZ, hW, hB, hC, Matrix.star_mul, hP, Matrix.mul_assoc], hPsR]
    simp
  have hWZ : W * Z = 0 := by
    rw [show W * Z = star C * (P * Y * (R * P) * star Y * star R) * B by
      simp only [hZ, hW, hB, hC, Matrix.star_mul, hP, Matrix.mul_assoc], hRP]
    simp
  have hS : star (B - C) * (B - C) = Z + W := by
    rw [star_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hBC, hCB]
    abel
  have hpow : ∀ n : ℕ, (Z + W) ^ (n + 1) = Z ^ (n + 1) + W ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, pow_succ Z, pow_succ W,
        Matrix.mul_assoc (Z ^ n) Z W, hZW, Matrix.mul_assoc (W ^ n) W Z, hWZ, Matrix.mul_zero,
        Matrix.mul_zero, add_zero, zero_add]
      rfl
  have hSa : IsSelfAdjoint (Z + W) := hS ▸ IsSelfAdjoint.star_mul_self (B - C)
  have hZn : ‖Z‖ ≤ K ^ 2 := by
    rw [hZ, CStarRing.norm_star_mul_self, ← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hBn 2
  have hWn : ‖W‖ ≤ K ^ 2 := by
    rw [hW, CStarRing.norm_star_mul_self, ← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hCn 2
  have hSn : ‖Z + W‖ ≤ K ^ 2 := by
    refine le_of_pow_two_pow_le (sq_nonneg K) fun k ↦ ?_
    have hk : 0 < 2 ^ k := pow_pos two_pos k
    obtain ⟨n, hn⟩ : ∃ n, 2 ^ k = n + 1 := ⟨2 ^ k - 1, by omega⟩
    rw [← hSa.norm_pow_two_pow k]
    calc ‖(Z + W) ^ 2 ^ k‖ ≤ ‖Z ^ 2 ^ k‖ + ‖W ^ 2 ^ k‖ := by rw [hn, hpow n]; exact norm_add_le _ _
      _ ≤ ‖Z‖ ^ 2 ^ k + ‖W‖ ^ 2 ^ k := add_le_add (norm_pow_le' _ hk) (norm_pow_le' _ hk)
      _ ≤ (K ^ 2) ^ 2 ^ k + (K ^ 2) ^ 2 ^ k := by gcongr
      _ = 2 * (K ^ 2) ^ 2 ^ k := by ring
  have hX : ‖B - C‖ * ‖B - C‖ ≤ K * K := by
    rw [← CStarRing.norm_star_mul_self, hS, ← sq]
    exact hSn
  nlinarith [norm_nonneg (B - C)]

/-! ### L3: the block structure of `Ṗ` -/

/-- **Block form of `Ṗ`, with respect to `P_S − P`.** If `P² = P`, `Y = P Y + Y P` (from `P² = P`) and
`P_S Y = Y = Y P_S` (from `P P_S = P = P_S P` with `P_S` constant), then `Y = P Y (P_S − P) + (P_S − P) Y P`. -/
theorem deriv_proj_blocks' {P PS Y : 𝕄} (hPP : P * P = P) (hY : Y = P * Y + Y * P)
    (hSY : PS * Y = Y) (hYS : Y * PS = Y) :
    Y = P * Y * (PS - P) + (PS - P) * Y * P := by
  have h0 : P * Y * P = 0 := by
    have e : P * Y * P = P * Y * P + P * Y * P := by
      calc P * Y * P = P * (P * Y + Y * P) * P := by rw [← hY]
        _ = (P * P) * Y * P + P * Y * (P * P) := by noncomm_ring
        _ = P * Y * P + P * Y * P := by rw [hPP]
    have := sub_eq_zero.mpr e.symm
    rwa [add_sub_cancel_right] at this
  have e : P * Y * (PS - P) + (PS - P) * Y * P = P * (Y * PS) + (PS * Y) * P - (P * Y * P + P * Y * P) := by
    noncomm_ring
  rw [e, hYS, hSY, h0, add_zero, sub_zero]
  exact hY

/-- **Block form of `Ṗ_μ`, with respect to `M^⊥`.** Under the hypotheses of `deriv_proj_blocks'`, if
`M = P + P_μ̄` with `P_μ̄ P_S = 0 = P_S P_μ̄`, then `Y = P Y (1 − M) + (1 − M) Y P`: `Ṗ_μ` never reaches `P_μ̄`. -/
theorem deriv_proj_blocks {P PS Pν M Y : 𝕄} (hPP : P * P = P) (hY : Y = P * Y + Y * P)
    (hSY : PS * Y = Y) (hYS : Y * PS = Y) (hM : M = P + Pν) (hνS : Pν * PS = 0) (hSν : PS * Pν = 0) :
    Y = P * Y * (1 - M) + (1 - M) * Y * P := by
  have h0 : P * Y * P = 0 := by
    have e : P * Y * P = P * Y * P + P * Y * P := by
      calc P * Y * P = P * (P * Y + Y * P) * P := by rw [← hY]
        _ = (P * P) * Y * P + P * Y * (P * P) := by noncomm_ring
        _ = P * Y * P + P * Y * P := by rw [hPP]
    have := sub_eq_zero.mpr e.symm
    rwa [add_sub_cancel_right] at this
  have h1 : P * Y * Pν = 0 := by
    rw [← hYS]
    simp only [Matrix.mul_assoc, hSν, Matrix.mul_zero]
  have h2 : Pν * Y * P = 0 := by
    rw [← hSY]
    simp only [← Matrix.mul_assoc, hνS, Matrix.zero_mul]
  have e : P * Y * (1 - (P + Pν)) + (1 - (P + Pν)) * Y * P =
      P * Y + Y * P - (P * Y * P + P * Y * P) - P * Y * Pν - Pν * Y * P := by
    noncomm_ring
  rw [hM, e, h0, h1, h2, add_zero, sub_zero, sub_zero, sub_zero]
  exact hY

/-- The block identities of `deriv_proj_blocks` from differentiating `P² = P`, `P P_S = P`, `P_S P = P` near `u`. -/
theorem hasDerivAt_proj_blocks {P P' : ℝ → 𝕄} {PS : 𝕄} {s : Set ℝ} {u : ℝ} (hs : s ∈ 𝓝 u)
    (hd : HasDerivAt P (P' u) u) (hPP : ∀ y ∈ s, P y * P y = P y) (hPS : ∀ y ∈ s, P y * PS = P y)
    (hSP : ∀ y ∈ s, PS * P y = P y) :
    P' u = P u * P' u + P' u * P u ∧ PS * P' u = P' u ∧ P' u * PS = P' u := by
  refine ⟨?_, ?_, ?_⟩
  · have hev : P =ᶠ[𝓝 u] fun y ↦ P y * P y :=
      Filter.eventually_of_mem hs fun y hy ↦ (hPP y hy).symm
    rw [add_comm]
    exact (((hd.mul hd).congr_of_eventuallyEq hev).unique hd).symm
  · have hev : P =ᶠ[𝓝 u] fun y ↦ PS * P y :=
      Filter.eventually_of_mem hs fun y hy ↦ (hSP y hy).symm
    exact ((hd.const_mul PS).congr_of_eventuallyEq hev).unique hd
  · have hev : P =ᶠ[𝓝 u] fun y ↦ P y * PS :=
      Filter.eventually_of_mem hs fun y hy ↦ (hPS y hy).symm
    exact ((hd.mul_const PS).congr_of_eventuallyEq hev).unique hd

/-! ### L4: the local adiabatic theorem -/

/-- **Local adiabatic theorem in the adjoint representation.** This is Bringewatt–Jarret–Mooney Lemma 10 without the
shift `H′` (their Assumption 1), with transition distance `δ` from `μ` into `M^⊥` (no gap between `μ` and `μ̄`
needed).

Let `V` be the evolution `∂_u V = −iT A_⊥ V`, `V(0) = 1`, of the Hermitian `A_⊥(u)`. Let `P = P_μ(u)` be a Hermitian
idempotent with `A_⊥ P = μ(u) P = P A_⊥`, `P P_S = P = P_S P` for a constant `P_S`, and `M = P + P_μ̄` with
`P_μ̄ P_S = 0 = P_S P_μ̄` and `[A_⊥, M] = 0`. Let `R(u) = (1 − M) R (1 − M)` be the reduced resolvent,
`(A_⊥ − μ) R = 1 − M = R (A_⊥ − μ)`, with `‖R‖ ≤ 1/δ`, and `‖Ṗ‖ ≤ c`. If `X = R Ṗ P − P Ṗ R` is `C¹` with
`‖Ẋ‖ ≤ b` (assumed), then `‖V(r) P(0) V(r)⋆ − P(r)‖ ≤ (2c/δ + b)/T`. -/
theorem local_adiabatic {V A P P' Pν M R X' : ℝ → 𝕄} {μ : ℝ → ℂ} {PS : 𝕄} {T δ c b r : ℝ}
    (hT : 0 < T) (hδ : 0 < δ) (hb0 : 0 ≤ b) (hr : r ∈ Icc (0 : ℝ) 1) {S : Set ℝ} (hS : S.Countable)
    (hVc : ContinuousOn V (Icc 0 1)) (hV0 : V 0 = 1) (hVu : ∀ u ∈ Icc (0 : ℝ) 1, star (V u) * V u = 1)
    (hVd : ∀ u ∈ Ioo (0 : ℝ) 1, u ∉ S → HasDerivAt V (-((T : ℂ) * I) • (A u * V u)) u)
    (hA : ∀ u ∈ Ioo (0 : ℝ) 1, (A u).IsHermitian)
    (hPc : ContinuousOn P (Icc 0 1)) (hPd : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt P (P' u) u)
    (hPh : ∀ u ∈ Icc (0 : ℝ) 1, star (P u) = P u) (hPP : ∀ u ∈ Icc (0 : ℝ) 1, P u * P u = P u)
    (hPS : ∀ u ∈ Icc (0 : ℝ) 1, P u * PS = P u) (hSP : ∀ u ∈ Icc (0 : ℝ) 1, PS * P u = P u)
    (hνS : ∀ u ∈ Icc (0 : ℝ) 1, Pν u * PS = 0) (hSν : ∀ u ∈ Icc (0 : ℝ) 1, PS * Pν u = 0)
    (hM : ∀ u ∈ Icc (0 : ℝ) 1, M u = P u + Pν u)
    (hAP : ∀ u ∈ Ioo (0 : ℝ) 1, A u * P u = μ u • P u) (hPA : ∀ u ∈ Ioo (0 : ℝ) 1, P u * A u = μ u • P u)
    (hR : ∀ u ∈ Icc (0 : ℝ) 1, R u = (1 - M u) * R u * (1 - M u))
    (hRl : ∀ u ∈ Ioo (0 : ℝ) 1, (A u - μ u • (1 : 𝕄)) * R u = 1 - M u)
    (hRr : ∀ u ∈ Ioo (0 : ℝ) 1, R u * (A u - μ u • (1 : 𝕄)) = 1 - M u)
    (hRn : ∀ u ∈ Icc (0 : ℝ) 1, ‖R u‖ ≤ 1 / δ) (hc : ∀ u ∈ Icc (0 : ℝ) 1, ‖P' u‖ ≤ c)
    (hXc : ContinuousOn (fun u ↦ R u * P' u * P u - P u * P' u * R u) (Icc 0 1))
    (hXd : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun u ↦ R u * P' u * P u - P u * P' u * R u) (X' u) u)
    (hb : ∀ u ∈ Ioo (0 : ℝ) 1, ‖X' u‖ ≤ b) :
    ‖V r * P 0 * star (V r) - P r‖ ≤ (2 * (c / δ) + b) / T := by
  refine RoundedClocksExt.norm_conj_sub_le_of_comm (H := A) (P' := P') hT hb0 hr hS hVc hV0 hVu hVd hA hPc hPd
    (fun u hu ↦ by rw [hAP u hu, hPA u hu, sub_self]) ?_ hXc hXd ?_ hb
  · intro u hu
    have hu' := Ioo_subset_Icc_self hu
    obtain ⟨hY, hSY, hYS⟩ := hasDerivAt_proj_blocks (Icc_mem_nhds hu.1 hu.2) (hPd u hu) hPP hPS hSP
    exact (commutator_solution (hAP u hu) (hPA u hu)
      (deriv_proj_blocks (hPP u hu') hY hSY hYS (hM u hu') (hνS u hu') (hSν u hu')) (hRl u hu) (hRr u hu)).symm
  · intro u hu
    have hPν : P u * Pν u = 0 := by rw [← hPS u hu, Matrix.mul_assoc, hSν u hu, Matrix.mul_zero]
    have hνP : Pν u * P u = 0 := by rw [← hSP u hu, ← Matrix.mul_assoc, hνS u hu, Matrix.zero_mul]
    have hPM : P u * (1 - M u) = 0 := by
      rw [hM u hu, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_add, hPP u hu, hPν, add_zero, sub_self]
    have hMP : (1 - M u) * P u = 0 := by
      rw [hM u hu, Matrix.sub_mul, Matrix.one_mul, Matrix.add_mul, hPP u hu, hνP, add_zero, sub_self]
    have hRP : R u * P u = 0 := by
      rw [hR u hu]
      simp only [Matrix.mul_assoc, hMP, Matrix.mul_zero]
    have hPR : P u * R u = 0 := by
      rw [hR u hu]
      simp only [← Matrix.mul_assoc, hPM, Matrix.zero_mul]
    refine (norm_blocks_le (hPh u hu) (hPP u hu) hRP hPR).trans ?_
    calc ‖R u‖ * ‖P' u‖ ≤ (1 / δ) * c :=
          mul_le_mul (hRn u hu) (hc u hu) (norm_nonneg _) (by positivity)
      _ = c / δ := by ring

end Killing
