/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDiscreteNFColumns
public import RoundedClocksExt.AllOrdersDiscreteNFUniform

/-!
# Target G3: the clock follows the truncated discrete normal form to `O(T^{-K})`

normalform.tex, `eq:omegadnf`. The pieces proved earlier are assembled.

* `clock_phases_near_one`: gauges within `1/2` of the identity are column-normalized (`B̃_k = B_k diag(n_k)⁻¹`,
  `n_kp = ‖B_k e_p‖ ≥ 1/2`), and if every step residual is at most `r`, the clock is within `8 N r` of
  `A_N B̃_N diag(∏_k e_kp u_kp)` with unit-modulus `u_kp`.
* `dnf_clock_uniform`: for continuous eigenvalues, a unitary `C^{K+1}` eigenframe, `C^{K+1}` gauge coefficients and
  non-aliasing on `[0,1]`, the rounded clock with `N` steps (`ε = 1/N`, frames `A(k/N)`, one-step phases
  `e^{−iλ_p(k/N)}`) satisfies, for all large `N`,
  `‖V_N A(0) B̃_0 − A(1) B̃_N diag(∏_k e_kp u_kp)‖ ≤ C N^{−K}`,
  where `B̃_k` is the column-normalized order-`K` gauge at `k/N` and `u_kp` the unit-modulus normalization of the
  rescaled order-`K` phase.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real Matrix

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The length `‖B e_p‖` of the `p`-th column, as a complex number. -/
def colNorm (B : 𝕄) (p : Fin d) : ℂ := (vnorm (B *ᵥ Pi.single p 1) : ℂ)

/-- The column-normalized matrix `B diag(‖B e_p‖)⁻¹`. -/
def colNormalize (B : 𝕄) : 𝕄 := B * diagonal fun p ↦ (colNorm B p)⁻¹

theorem vnorm_col_ge_half {B : 𝕄} (hB : ‖B - 1‖ ≤ 1 / 2) (p : Fin d) :
    1 / 2 ≤ vnorm (B *ᵥ Pi.single p 1) := by
  have h := abs_vnorm_sub_le (B *ᵥ Pi.single p 1) (Pi.single p 1)
  have h2 : B *ᵥ Pi.single p (1 : ℂ) - Pi.single p 1 = (B - 1) *ᵥ Pi.single p 1 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [h2, vnorm_single] at h
  have h3 := (vnorm_mulVec_le (B - 1) (Pi.single p 1)).trans_eq (by rw [vnorm_single, mul_one])
  have := (abs_le.mp (h.trans h3)).1
  linarith

theorem colNorm_ne_zero {B : 𝕄} (hB : ‖B - 1‖ ≤ 1 / 2) (p : Fin d) : colNorm B p ≠ 0 := by
  have := vnorm_col_ge_half hB p
  unfold colNorm; exact_mod_cast (by linarith : vnorm (B *ᵥ Pi.single p 1) ≠ 0)

theorem norm_colNorm_inv_le {B : 𝕄} (hB : ‖B - 1‖ ≤ 1 / 2) (p : Fin d) : ‖(colNorm B p)⁻¹‖ ≤ 2 := by
  have h := vnorm_col_ge_half hB p
  have h0 : 0 ≤ vnorm (B *ᵥ Pi.single p 1) := norm_nonneg _
  unfold colNorm
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg h0]
  rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith

theorem vnorm_colNormalize {B : 𝕄} (hB : ‖B - 1‖ ≤ 1 / 2) (p : Fin d) :
    vnorm (colNormalize B *ᵥ Pi.single p 1) = 1 := by
  have h := vnorm_col_ge_half hB p
  have h0 : 0 ≤ vnorm (B *ᵥ Pi.single p 1) := norm_nonneg _
  unfold colNormalize
  rw [← Matrix.mulVec_mulVec, diagonal_mulVec_single_one, Matrix.mulVec_smul, vnorm_smul]
  unfold colNorm
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg h0, inv_mul_cancel₀ (by linarith)]

theorem norm_colNormalize_le {B : 𝕄} (hB : ‖B - 1‖ ≤ 1 / 2) : ‖colNormalize B‖ ≤ 3 := by
  have hB' : ‖B‖ ≤ 3 / 2 := by
    calc ‖B‖ = ‖(B - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖B - 1‖ + ‖(1 : 𝕄)‖ := norm_add_le _ _
      _ ≤ 3 / 2 := by linarith [norm_one_matrix_le (d := d)]
  have hD : ‖diagonal fun p ↦ (colNorm B p)⁻¹‖ ≤ 2 :=
    norm_diagonal_le _ (by norm_num) (norm_colNorm_inv_le hB)
  unfold colNormalize
  calc ‖B * diagonal fun p ↦ (colNorm B p)⁻¹‖ ≤ ‖B‖ * ‖diagonal fun p ↦ (colNorm B p)⁻¹‖ := norm_mul_le _ _
    _ ≤ 3 / 2 * 2 := by gcongr
    _ = 3 := by norm_num

/-- **The clock with nearly-identity gauges.** Unitary frames `A_k`, unit-modulus eigenphases `e_kp`, gauges `B_k`
with `‖B_k − 1‖ ≤ 1/2` (`k ≤ N`), diagonal factors `δ_k`, step residuals
`‖A_{k+1}ᴴ A_k E_k B_k − B_{k+1} E_k diag(δ_k)‖ ≤ r` (`k < N`). With the column-normalized gauges `B̃_k` and the
rescaled phases `δ̃_kp = δ_kp n_{k+1,p}/n_kp` (`n_kp = ‖B_k e_p‖`):
`‖V_N A_0 B̃_0 − A_N B̃_N diag(∏_k e_kp u(δ̃_kp))‖ ≤ 8 N r`. -/
theorem clock_phases_near_one (A B : ℕ → 𝕄) (e δ : ℕ → Fin d → ℂ) (hA : ∀ k, A k * (A k)ᴴ = 1)
    (he : ∀ k p, ‖e k p‖ = 1) (N : ℕ) (hB : ∀ k ≤ N, ‖B k - 1‖ ≤ 1 / 2) (r : ℝ)
    (hR : ∀ k < N,
      ‖(A (k + 1))ᴴ * A k * diagonal (e k) * B k - B (k + 1) * (diagonal (e k) * diagonal (δ k))‖ ≤ r) :
    ‖stepProd (fun k ↦ A k * diagonal (e k) * (A k)ᴴ) N * (A 0 * colNormalize (B 0)) -
        A N * colNormalize (B N) * diagonal (fun p ↦ ∏ k ∈ Finset.range N,
          (e k p * unitPhase (δ k p * colNorm (B (k + 1)) p / colNorm (B k) p)))‖ ≤ 8 * N * r := by
  refine (clock_phases_normalized A (fun k ↦ colNormalize (B k)) e
    (fun k p ↦ δ k p * colNorm (B (k + 1)) p / colNorm (B k) p) hA he N
    (fun k hk p ↦ vnorm_colNormalize (hB k hk) p)).trans ?_
  have hterm : ∀ k ∈ Finset.range N,
      (1 + ‖colNormalize (B (k + 1))‖) *
        ‖(A (k + 1))ᴴ * A k * diagonal (e k) * colNormalize (B k) - colNormalize (B (k + 1)) *
          (diagonal (e k) * diagonal (fun p ↦ δ k p * colNorm (B (k + 1)) p / colNorm (B k) p))‖ ≤ 8 * r := by
    intro k hk
    have hk := Finset.mem_range.mp hk
    have hres := step_residual_rescale ((A (k + 1))ᴴ * A k * diagonal (e k)) (B k) (B (k + 1)) (e k) (δ k)
      (colNorm (B k)) (colNorm (B (k + 1))) (colNorm_ne_zero (hB (k + 1) hk))
    have hD : ‖diagonal fun p ↦ (colNorm (B k) p)⁻¹‖ ≤ 2 :=
      norm_diagonal_le _ (by norm_num) (norm_colNorm_inv_le (hB k hk.le))
    have h3 := norm_colNormalize_le (hB (k + 1) hk)
    have hr := hR k hk
    have hr0 : 0 ≤ r := (norm_nonneg _).trans hr
    unfold colNormalize
    rw [hres]
    calc (1 + ‖B (k + 1) * diagonal fun p ↦ (colNorm (B (k + 1)) p)⁻¹‖) *
          ‖((A (k + 1))ᴴ * A k * diagonal (e k) * B k - B (k + 1) * (diagonal (e k) * diagonal (δ k))) *
            diagonal fun p ↦ (colNorm (B k) p)⁻¹‖
        ≤ (1 + 3) * (r * 2) := by
          unfold colNormalize at h3
          exact mul_le_mul (by linarith) ((norm_mul_le _ _).trans (mul_le_mul hr hD (norm_nonneg _) hr0))
            (norm_nonneg _) (by norm_num)
      _ = 8 * r := by ring
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- The order-`K` truncated gauge `Σ_{k ≤ K} ε^k Y_k(s)`. -/
def dnfGauge (lam : Fin d → ℝ → ℝ) (A : ℝ → 𝕄) (K : ℕ) (ε s : ℝ) : 𝕄 :=
  ∑ k ∈ Finset.range (K + 1), ε ^ k • dnfY lam (dnfOverlap A) k s

/-- The order-`K` truncated phase factor `Σ_{l ≤ K} ε^l D_l(s)` (a diagonal matrix). -/
def dnfPhase (lam : Fin d → ℝ → ℝ) (A : ℝ → 𝕄) (K : ℕ) (ε s : ℝ) : 𝕄 :=
  ∑ l ∈ Finset.range (K + 1), ε ^ l • dnfD lam (dnfOverlap A) l s

theorem dnfPhase_diagonal (lam : Fin d → ℝ → ℝ) (A : ℝ → 𝕄) (K : ℕ) (ε s : ℝ) :
    diagonal (fun p ↦ dnfPhase lam A K ε s p p) = dnfPhase lam A K ε s := by
  ext p q
  by_cases hpq : p = q
  · subst hpq; simp
  · rw [diagonal_apply_ne _ hpq]
    simp only [dnfPhase, Matrix.sum_apply, Matrix.smul_apply, dnfD_offdiag lam _ _ s hpq, smul_zero,
      Finset.sum_const_zero]

/-- The truncated gauge is `ε`-close to the identity, uniformly on `[0,1]`. -/
theorem dnfGauge_sub_one_le {lam : Fin d → ℝ → ℝ} {A : ℝ → 𝕄} {K : ℕ}
    (hY : ∀ k ∈ Finset.range (K + 1), ContDiff ℝ (K + 1) (dnfY lam (dnfOverlap A) k)) :
    ∃ M : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ‖dnfGauge lam A K ε s - 1‖ ≤ ε * M := by
  set Y := dnfY lam (dnfOverlap A)
  have hc : Continuous fun s ↦ ∑ k ∈ Finset.range (K + 1), ‖Y k s‖ :=
    continuous_finset_sum _ fun k hk ↦ ((hY k hk).continuous).norm
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.continuousOn (s := Icc (0 : ℝ) 1))
  refine ⟨M, fun s hs ε hε0 hε1 ↦ ?_⟩
  have hS := hM s hs
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ norm_nonneg _)] at hS
  have hsplit : dnfGauge lam A K ε s - 1 = ∑ k ∈ Finset.range K, ε ^ (k + 1) • Y (k + 1) s := by
    simp only [dnfGauge, Finset.sum_range_succ' _ K, pow_zero, one_smul]
    rw [show dnfY lam (dnfOverlap A) 0 s = 1 by simp [dnfY_zero]]
    abel
  have hsum : ∑ k ∈ Finset.range K, ‖Y (k + 1) s‖ ≤ ∑ k ∈ Finset.range (K + 1), ‖Y k s‖ := by
    rw [Finset.sum_range_succ' _ K]; linarith [norm_nonneg (Y 0 s)]
  rw [hsplit]
  calc ‖∑ k ∈ Finset.range K, ε ^ (k + 1) • Y (k + 1) s‖
      ≤ ∑ k ∈ Finset.range K, ‖ε ^ (k + 1) • Y (k + 1) s‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range K, ε * ‖Y (k + 1) s‖ := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hε0 _)]
        gcongr
        exact pow_le_of_le_one hε0 hε1 (Nat.succ_ne_zero k)
    _ = ε * ∑ k ∈ Finset.range K, ‖Y (k + 1) s‖ := by rw [Finset.mul_sum]
    _ ≤ ε * M := by gcongr; exact hsum.trans hS

/-- **The rounded clock follows the truncated discrete normal form to `O(N^{−K})`.** Continuous eigenvalues `λ_p`,
a unitary `C^{K+1}` eigenframe `A`, `C^{K+1}` gauge coefficients `Y_k` (`k ≤ K`), and non-aliasing
`e^{i(λ_p(s) − λ_q(s))} ≠ 1` (`p ≠ q`) for every `s ∈ [0,1]`. Then there are `C` and `N₀` such that for every
`N ≥ N₀` the clock `V_N = ∏_{k<N} A(k/N) e^{−iΛ(k/N)} A(k/N)ᴴ` satisfies
`‖V_N A(0) B̃_0 − A(1) B̃_N diag(∏_k e_kp u_kp)‖ ≤ C / N^K`, where `B̃_k` is the column-normalized truncated gauge at
`k/N`, `e_kp = e^{−iλ_p(k/N)}`, and `u_kp` is the unit-modulus normalization of the rescaled truncated phase. -/
theorem dnf_clock_uniform (lam : Fin d → ℝ → ℝ) (hlam : ∀ p, Continuous (lam p)) {A : ℝ → 𝕄} {K : ℕ}
    (hAu : ∀ s, (A s)ᴴ * A s = 1) (hA : ContDiff ℝ (K + 1) A)
    (hY : ∀ k ∈ Finset.range (K + 1), ContDiff ℝ (K + 1) (dnfY lam (dnfOverlap A) k))
    (hNA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ‖stepProd (fun k ↦ A ((k : ℝ) / N) * diagonal (fun p ↦ Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ))) *
            (A ((k : ℝ) / N))ᴴ) N *
          (A 0 * colNormalize (dnfGauge lam A K (1 / N) 0)) -
        A 1 * colNormalize (dnfGauge lam A K (1 / N) 1) *
          diagonal (fun p ↦ ∏ k ∈ Finset.range N,
            (Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ)) *
              unitPhase (dnfPhase lam A K (1 / N) ((k : ℝ) / N) p p *
                colNorm (dnfGauge lam A K (1 / N) (((k + 1 : ℕ) : ℝ) / N)) p /
                colNorm (dnfGauge lam A K (1 / N) ((k : ℝ) / N)) p)))‖ ≤ 8 * C / (N : ℝ) ^ K := by
  obtain ⟨C, hC⟩ := dnf_step_residual_uniform lam hlam hAu hA hY
  obtain ⟨M, hM⟩ := dnfGauge_sub_one_le hY
  refine ⟨C, ⌈2 * M⌉₊ + 1, fun N hN ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN2M : 2 * M ≤ N := by
    have := Nat.le_ceil (2 * M)
    have : ((⌈2 * M⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
    push_cast at this; linarith
  set ε : ℝ := 1 / N with hε
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 := by rw [hε, div_le_one hNpos]; exact_mod_cast (show 1 ≤ N by omega)
  have hpt : ∀ k ≤ N, ((k : ℝ) / N) ∈ Icc (0 : ℝ) 1 := fun k hk ↦
    ⟨by positivity, by rw [div_le_one hNpos]; exact_mod_cast hk⟩
  set Af : ℕ → 𝕄 := fun k ↦ A ((k : ℝ) / N)
  set B : ℕ → 𝕄 := fun k ↦ dnfGauge lam A K ε ((k : ℝ) / N)
  set e : ℕ → Fin d → ℂ := fun k p ↦ Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ))
  set δ : ℕ → Fin d → ℂ := fun k p ↦ dnfPhase lam A K ε ((k : ℝ) / N) p p
  have hAf : ∀ k, Af k * (Af k)ᴴ = 1 := fun k ↦ mul_eq_one_comm.mp (hAu _)
  have he : ∀ k p, ‖e k p‖ = 1 := by
    intro k p
    simp only [e]
    rw [Complex.norm_exp]
    simp
  have hB : ∀ k ≤ N, ‖B k - 1‖ ≤ 1 / 2 := by
    intro k hk
    refine (hM _ (hpt k hk) ε hε0 hε1).trans ?_
    rw [hε, div_mul_eq_mul_div, one_mul, div_le_iff₀ hNpos]; linarith
  have hR : ∀ k < N,
      ‖(Af (k + 1))ᴴ * Af k * diagonal (e k) * B k - B (k + 1) * (diagonal (e k) * diagonal (δ k))‖ ≤
        ε ^ (K + 1) * C := by
    intro k hk
    have hs : (((k + 1 : ℕ) : ℝ) / N) = (k : ℝ) / N + ε := by rw [hε]; push_cast; ring
    have h := hC _ (hpt k hk.le) (hNA _ (hpt k hk.le)) ε hε0 hε1
    have hδ : diagonal (δ k) = dnfPhase lam A K ε ((k : ℝ) / N) := dnfPhase_diagonal _ _ _ _ _
    simp only [Af, B, hδ, hs]
    simp only [dnfGauge, dnfPhase, dnfE] at h ⊢
    rw [← Matrix.mul_assoc]
    exact h
  have key := clock_phases_near_one Af B e δ hAf he N hB _ hR
  have hA0 : Af 0 = A 0 := by simp [Af]
  have hAN : Af N = A 1 := by simp [Af, div_self hNpos.ne']
  have hB0 : B 0 = dnfGauge lam A K (1 / N) 0 := by simp [B, hε]
  have hBN : B N = dnfGauge lam A K (1 / N) 1 := by simp [B, hε, div_self hNpos.ne']
  rw [hA0, hAN, hB0, hBN] at key
  refine key.trans (le_of_eq ?_)
  have hpow : (N : ℝ) * ε ^ (K + 1) = 1 / (N : ℝ) ^ K := by
    rw [hε, _root_.one_div_pow, pow_succ]; field_simp
  calc 8 * (N : ℝ) * (ε ^ (K + 1) * C) = 8 * C * ((N : ℝ) * ε ^ (K + 1)) := by ring
    _ = 8 * C / (N : ℝ) ^ K := by rw [hpow]; ring

end RoundedClocksExt
