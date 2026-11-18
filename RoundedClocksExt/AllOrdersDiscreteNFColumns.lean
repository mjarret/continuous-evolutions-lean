/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDiscreteNFUnitary

/-!
# Target G3: unit-modulus phases from column-normalized gauges

normalform.tex, `sec:discretenf`. With the gauge normalized by "zero diagonal" (`Y_k` off-diagonal for `k ≥ 1`) the
phases `D_k` of the truncated discrete normal form do NOT have modulus `1 + O(ε^{K+1})` in general: for an exact
solution of `O E B = B₊ E D` with unitary `O E`, column `p` gives `|D_pp| ‖B₊ e_p‖ = ‖B e_p‖`, and `‖B e_p‖² =
1 + ε² ‖Y_1 e_p‖² + …` depends on `s`, so `|D_pp| − 1` is of order `ε³` (see FORKS.md, G3 modulus). The fix is to
normalize the columns of the gauge instead. Then the modulus defect of every phase is bounded by the step residual
itself, with no further estimate.

* `abs_norm_phase_sub_one_le`: `W` unitary (`Wᴴ W = 1`), `B`, `B'` with unit `p`-th columns:
  `||c_p| − 1| ≤ ‖W B − B' diag(c)‖`.
* `clock_phases_normalized`: unitary frames, unit-modulus eigenphases, gauges with unit columns: the clock is within
  `Σ_{k<N} (1 + ‖B_{k+1}‖) ‖R_k‖` of `A_N B_N diag(∏_k e_kp u_kp)`, `u = δ/|δ|` (or `1` where `δ = 0`).
* `step_residual_rescale`: rescaling the columns of the gauges (`B̃_k = B_k diag(n_k)⁻¹`, `δ̃_kp = δ_kp n_{k+1,p}/n_kp`)
  multiplies the residual on the right by `diag(n_k)⁻¹`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator
open Complex Matrix

set_option linter.style.longLine false

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The Euclidean norm of a vector `v : Fin d → ℂ`. -/
def vnorm (v : Fin d → ℂ) : ℝ := ‖(EuclideanSpace.equiv (Fin d) ℂ).symm v‖

theorem vnorm_mulVec_le (M : 𝕄) (v : Fin d → ℂ) : vnorm (M *ᵥ v) ≤ ‖M‖ * vnorm v :=
  M.l2_opNorm_mulVec ((EuclideanSpace.equiv (Fin d) ℂ).symm v)

theorem vnorm_smul (c : ℂ) (v : Fin d → ℂ) : vnorm (c • v) = ‖c‖ * vnorm v := by
  unfold vnorm; rw [map_smul, norm_smul]

theorem abs_vnorm_sub_le (v w : Fin d → ℂ) : |vnorm v - vnorm w| ≤ vnorm (v - w) := by
  unfold vnorm; rw [map_sub]; exact abs_norm_sub_norm_le _ _

theorem vnorm_single (p : Fin d) : vnorm (Pi.single p (1 : ℂ)) = 1 := by
  unfold vnorm
  change ‖EuclideanSpace.single p (1 : ℂ)‖ = 1
  simp

/-- A matrix with `Wᴴ W = 1` preserves Euclidean norms. -/
theorem vnorm_mulVec_unitary {W : 𝕄} (hW : Wᴴ * W = 1) (v : Fin d → ℂ) : vnorm (W *ᵥ v) = vnorm v := by
  have hW' : W * Wᴴ = 1 := mul_eq_one_comm.mp hW
  have h1 : ‖W‖ ≤ 1 := norm_le_one_of_unitary hW'
  have h2 : ‖Wᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact h1
  have hn : 0 ≤ vnorm v := norm_nonneg _
  refine le_antisymm ((vnorm_mulVec_le W v).trans (by nlinarith)) ?_
  calc vnorm v = vnorm (Wᴴ *ᵥ (W *ᵥ v)) := by rw [Matrix.mulVec_mulVec, hW, Matrix.one_mulVec]
    _ ≤ ‖Wᴴ‖ * vnorm (W *ᵥ v) := vnorm_mulVec_le _ _
    _ ≤ 1 * vnorm (W *ᵥ (v)) := by gcongr; exact norm_nonneg _
    _ = vnorm (W *ᵥ v) := one_mul _

theorem diagonal_mulVec_single_one (c : Fin d → ℂ) (p : Fin d) :
    diagonal c *ᵥ (Pi.single p (1 : ℂ) : Fin d → ℂ) = c p • (Pi.single p (1 : ℂ) : Fin d → ℂ) := by
  funext i
  rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases h : i = p
  · subst h; simp
  · simp [h]

/-- **The modulus defect of a phase is bounded by the step residual.** If `Wᴴ W = 1` and the `p`-th columns of `B`
and `B'` are unit vectors, then `||c_p| − 1| ≤ ‖W B − B' diag(c)‖`. -/
theorem abs_norm_phase_sub_one_le {W B B' : 𝕄} {c : Fin d → ℂ} (hW : Wᴴ * W = 1) (p : Fin d)
    (hB : vnorm (B *ᵥ Pi.single p 1) = 1) (hB' : vnorm (B' *ᵥ Pi.single p 1) = 1) :
    |‖c p‖ - 1| ≤ ‖W * B - B' * diagonal c‖ := by
  have hcol : (W * B - B' * diagonal c) *ᵥ Pi.single p 1 =
      W *ᵥ (B *ᵥ Pi.single p 1) - c p • (B' *ᵥ Pi.single p 1) := by
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, diagonal_mulVec_single_one,
      Matrix.mulVec_smul]
  have h1 : vnorm (W *ᵥ (B *ᵥ Pi.single p 1)) = 1 := by rw [vnorm_mulVec_unitary hW, hB]
  have h2 : vnorm (c p • (B' *ᵥ Pi.single p 1)) = ‖c p‖ := by rw [vnorm_smul, hB', mul_one]
  calc |‖c p‖ - 1| = |vnorm (W *ᵥ (B *ᵥ Pi.single p 1)) - vnorm (c p • (B' *ᵥ Pi.single p 1))| := by
        rw [h1, h2, abs_sub_comm]
    _ ≤ vnorm ((W * B - B' * diagonal c) *ᵥ Pi.single p 1) := by rw [hcol]; exact abs_vnorm_sub_le _ _
    _ ≤ ‖W * B - B' * diagonal c‖ * vnorm (Pi.single p (1 : ℂ)) := vnorm_mulVec_le _ _
    _ = ‖W * B - B' * diagonal c‖ := by rw [vnorm_single, mul_one]

/-- The unit-modulus renormalization `δ/|δ|` (and `1` at `δ = 0`). -/
def unitPhase (δ : ℂ) : ℂ := if δ = 0 then 1 else δ / (‖δ‖ : ℂ)

theorem norm_unitPhase (δ : ℂ) : ‖unitPhase δ‖ = 1 := by
  unfold unitPhase; split_ifs with h
  · simp
  · exact norm_normalize h

theorem norm_sub_unitPhase (δ : ℂ) : ‖δ - unitPhase δ‖ = |‖δ‖ - 1| := by
  unfold unitPhase; split_ifs with h
  · subst h; simp
  · exact norm_sub_normalize h

/-- The step matrix `A_{k+1}ᴴ A_k diag(e_k)` of the clock in the moving frame is unitary. -/
theorem step_unitary {A A' : 𝕄} {e : Fin d → ℂ} (hA : A * Aᴴ = 1) (hA' : A' * A'ᴴ = 1) (he : ∀ p, ‖e p‖ = 1) :
    (A'ᴴ * A * diagonal e)ᴴ * (A'ᴴ * A * diagonal e) = 1 := by
  have hAA : Aᴴ * A = 1 := mul_eq_one_comm.mp hA
  have hee : (diagonal e)ᴴ * diagonal e = 1 := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext p
    simp only [Pi.star_apply, RCLike.star_def]
    rw [Complex.conj_mul', he p]; simp
  simp only [conjTranspose_mul, conjTranspose_conjTranspose]
  calc (diagonal e)ᴴ * (Aᴴ * A') * (A'ᴴ * A * diagonal e)
      = (diagonal e)ᴴ * (Aᴴ * (A' * A'ᴴ) * A) * diagonal e := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hA', Matrix.mul_one, hAA, Matrix.mul_one, hee]

/-- **The clock as a product of unit-modulus phases, column-normalized gauges.** Unitary frames `A_k`, unit-modulus
eigenphases `e_kp`, gauges `B_k` whose columns are unit vectors (`k ≤ N`), any diagonal factors `δ_k`: with
`R_k = A_{k+1}ᴴ A_k E_k B_k − B_{k+1} E_k diag(δ_k)` and `u = δ/|δ|`,
`‖V_N A_0 B_0 − A_N B_N diag(∏_k e_kp u_kp)‖ ≤ Σ_{k<N} (1 + ‖B_{k+1}‖) ‖R_k‖`. -/
theorem clock_phases_normalized (A B : ℕ → 𝕄) (e δ : ℕ → Fin d → ℂ) (hA : ∀ k, A k * (A k)ᴴ = 1)
    (he : ∀ k p, ‖e k p‖ = 1) (N : ℕ) (hB : ∀ k ≤ N, ∀ p, vnorm (B k *ᵥ Pi.single p 1) = 1) :
    ‖stepProd (fun k ↦ A k * diagonal (e k) * (A k)ᴴ) N * (A 0 * B 0) -
        A N * B N * diagonal (fun p ↦ ∏ k ∈ Finset.range N, (e k p * unitPhase (δ k p)))‖ ≤
      ∑ k ∈ Finset.range N,
        (1 + ‖B (k + 1)‖) *
          ‖(A (k + 1))ᴴ * A k * diagonal (e k) * B k - B (k + 1) * (diagonal (e k) * diagonal (δ k))‖ := by
  set R : ℕ → ℝ := fun k ↦
    ‖(A (k + 1))ᴴ * A k * diagonal (e k) * B k - B (k + 1) * (diagonal (e k) * diagonal (δ k))‖ with hR
  have hδ : ∀ k < N, ∀ p, ‖δ k p - unitPhase (δ k p)‖ ≤ R k := by
    intro k hk p
    rw [norm_sub_unitPhase]
    have hc := abs_norm_phase_sub_one_le (c := fun q ↦ e k q * δ k q)
      (step_unitary (hA k) (hA (k + 1)) (he k)) p (hB k hk.le p) (hB (k + 1) hk p)
    rw [norm_mul, he, one_mul, ← diagonal_mul_diagonal] at hc
    exact hc
  refine (clock_phases_unit A B e δ (fun k ↦ unitPhase ∘ δ k) R hA he (fun k p ↦ norm_unitPhase _) N
    (fun k _ ↦ norm_nonneg _) hδ).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [hR]; ring

/-- **Rescaling the columns of the gauges.** With `B̃_k = B_k diag(n_k)⁻¹` and `δ̃_kp = δ_kp n_{k+1,p} / n_kp`
(`n_kp ≠ 0`), the residual of the step equation is multiplied on the right by `diag(n_k)⁻¹`. -/
theorem step_residual_rescale (W B B' : 𝕄) (e δ n n' : Fin d → ℂ) (hn' : ∀ p, n' p ≠ 0) :
    W * (B * diagonal (fun p ↦ (n p)⁻¹)) -
        B' * diagonal (fun p ↦ (n' p)⁻¹) * (diagonal e * diagonal (fun p ↦ δ p * n' p / n p)) =
      (W * B - B' * (diagonal e * diagonal δ)) * diagonal (fun p ↦ (n p)⁻¹) := by
  have h : diagonal (fun p ↦ (n' p)⁻¹) * (diagonal e * diagonal (fun p ↦ δ p * n' p / n p)) =
      diagonal e * diagonal δ * diagonal (fun p ↦ (n p)⁻¹) := by
    simp only [diagonal_mul_diagonal]
    congr 1; funext p
    field_simp [hn' p]
  rw [Matrix.mul_assoc B', h, Matrix.sub_mul]
  simp only [Matrix.mul_assoc]

end RoundedClocksExt
