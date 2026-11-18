/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDiscreteNFUnitary
public import RoundedClocksExt.AllOrdersPhaseUnique

/-!
# Target G3: comparing two phase expansions of the same matrix

The comparison step of normalform.tex, eq:omegadnf. Suppose one matrix `W_N` is, for all large `N`, within
`C N^{-(n+1)}` of `X diag(w_{N,p} e^{iΣ_j a_{j,p} N^{-j}}) Y` and of
`X diag(w_{N,p} e^{iγ_p} e^{iΣ_j b_{j,p} N^{-j}}) Y`, with `X`, `Y` unitary, `|w_{N,p}| = 1` and real constants `γ_p`
(two frames that differ by constant diagonal phases at the two ends). Then the coefficients agree:
`e^{i(a_{0,p} − b_{0,p} − γ_p)} = 1` and `a_{j,p} = b_{j,p}` for `1 ≤ j ≤ n`.

* `phase_frame_compare`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator
open Complex Matrix

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- Entries of a diagonal matrix are bounded by its operator norm. -/
theorem norm_le_norm_diagonal (v : Fin d → ℂ) (p : Fin d) : ‖v p‖ ≤ ‖diagonal v‖ := by
  rw [Matrix.l2_opNorm_diagonal]; exact norm_le_pi_norm v p

/-- Conjugation by unitaries does not increase the operator norm. -/
theorem norm_diag_le_of_frames {X Y : 𝕄} (hX : Xᴴ * X = 1) (hY : Y * Yᴴ = 1) (M : 𝕄) :
    ‖M‖ ≤ ‖X * M * Y‖ := by
  have hXs : Xᴴ * (Xᴴ)ᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hX
  have hYs : Yᴴ * (Yᴴ)ᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp hY
  have hM : M = Xᴴ * (X * M * Y) * Yᴴ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hX, Matrix.one_mul, Matrix.mul_assoc, hY, Matrix.mul_one]
  calc ‖M‖ = ‖Xᴴ * (X * M * Y) * Yᴴ‖ := by rw [← hM]
    _ ≤ ‖Xᴴ‖ * ‖X * M * Y‖ * ‖Yᴴ‖ := by
        refine (norm_mul_le _ _).trans ?_
        exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ 1 * ‖X * M * Y‖ * 1 := by
        gcongr
        · exact norm_le_one_of_unitary hXs
        · exact norm_le_one_of_unitary hYs
    _ = ‖X * M * Y‖ := by ring

/-- **Comparison of two phase expansions in unitary frames.** -/
theorem phase_frame_compare {X Y : 𝕄} (hX : Xᴴ * X = 1) (hY : Y * Yᴴ = 1) {W : ℕ → 𝕄}
    {w : ℕ → Fin d → ℂ} (hw : ∀ N p, ‖w N p‖ = 1) {γ : Fin d → ℝ} {a b : ℕ → Fin d → ℝ} {n : ℕ}
    {C C' : ℝ} {N₀ N₁ : ℕ}
    (ha : ∀ N : ℕ, N₀ ≤ N → ‖W N - X * diagonal (fun p ↦ w N p *
        Complex.exp (I * ((∑ j ∈ Finset.range (n + 1), a j p * ((N : ℝ)⁻¹) ^ j : ℝ) : ℂ))) * Y‖ ≤
        C * ((N : ℝ)⁻¹) ^ (n + 1))
    (hb : ∀ N : ℕ, N₁ ≤ N → ‖W N - X * diagonal (fun p ↦ w N p * Complex.exp (I * (γ p : ℂ)) *
        Complex.exp (I * ((∑ j ∈ Finset.range (n + 1), b j p * ((N : ℝ)⁻¹) ^ j : ℝ) : ℂ))) * Y‖ ≤
        C' * ((N : ℝ)⁻¹) ^ (n + 1)) (p : Fin d) :
    Complex.exp (I * ((a 0 p - b 0 p - γ p : ℝ) : ℂ)) = 1 ∧
      ∀ j, 1 ≤ j → j < n + 1 → a j p = b j p := by
  set c : ℕ → ℝ := fun j ↦ a j p - b j p - if j = 0 then γ p else 0 with hc
  have hcs : ∀ N : ℕ, (∑ j ∈ Finset.range (n + 1), c j * ((N : ℝ)⁻¹) ^ j) =
      (∑ j ∈ Finset.range (n + 1), a j p * ((N : ℝ)⁻¹) ^ j) -
        (γ p + ∑ j ∈ Finset.range (n + 1), b j p * ((N : ℝ)⁻¹) ^ j) := by
    intro N
    simp only [hc, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_range, Nat.zero_lt_succ, if_true, pow_zero, mul_one]
    ring
  have key : ∀ N : ℕ, max N₀ N₁ ≤ N →
      ‖Complex.exp (I * ((∑ j ∈ Finset.range (n + 1), c j * ((N : ℝ)⁻¹) ^ j : ℝ) : ℂ)) - 1‖ ≤
        (C + C') * ((N : ℝ)⁻¹) ^ (n + 1) := by
    intro N hN
    set α : ℝ := ∑ j ∈ Finset.range (n + 1), a j p * ((N : ℝ)⁻¹) ^ j
    set β : ℝ := γ p + ∑ j ∈ Finset.range (n + 1), b j p * ((N : ℝ)⁻¹) ^ j
    set u : Fin d → ℂ := fun q ↦ w N q *
      Complex.exp (I * ((∑ j ∈ Finset.range (n + 1), a j q * ((N : ℝ)⁻¹) ^ j : ℝ) : ℂ))
    set v : Fin d → ℂ := fun q ↦ w N q * Complex.exp (I * (γ q : ℂ)) *
      Complex.exp (I * ((∑ j ∈ Finset.range (n + 1), b j q * ((N : ℝ)⁻¹) ^ j : ℝ) : ℂ))
    have huv : ‖u p - v p‖ ≤ (C + C') * ((N : ℝ)⁻¹) ^ (n + 1) := by
      have h1 : ‖u p - v p‖ ≤ ‖X * diagonal (fun q ↦ u q - v q) * Y‖ :=
        (norm_le_norm_diagonal (fun q ↦ u q - v q) p).trans (norm_diag_le_of_frames hX hY _)
      have h2 : X * diagonal (fun q ↦ u q - v q) * Y =
          (W N - X * diagonal v * Y) - (W N - X * diagonal u * Y) := by
        rw [← diagonal_sub, Matrix.mul_sub, Matrix.sub_mul]
        abel
      rw [h2] at h1
      refine h1.trans ((norm_sub_le _ _).trans ?_)
      rw [add_mul, add_comm (C * _)]
      exact add_le_add (hb N (le_of_max_le_right hN)) (ha N (le_of_max_le_left hN))
    have hvu : u p - v p = w N p * Complex.exp (I * (β : ℂ)) *
        (Complex.exp (I * ((α - β : ℝ) : ℂ)) - 1) := by
      have e1 : Complex.exp (I * (α : ℂ)) = Complex.exp (I * (β : ℂ)) * Complex.exp (I * ((α - β : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; push_cast; ring_nf
      have e2 : Complex.exp (I * (γ p : ℂ)) * Complex.exp (I * ((∑ j ∈ Finset.range (n + 1), b j p *
          ((N : ℝ)⁻¹) ^ j : ℝ) : ℂ)) = Complex.exp (I * (β : ℂ)) := by
        rw [← Complex.exp_add]; simp only [β]; push_cast; ring_nf; congr 3; exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)
      show w N p * Complex.exp (I * (α : ℂ)) - w N p * Complex.exp (I * (γ p : ℂ)) *
        Complex.exp (I * ((∑ j ∈ Finset.range (n + 1), b j p * ((N : ℝ)⁻¹) ^ j : ℝ) : ℂ)) = _
      rw [mul_assoc (w N p) (Complex.exp _), e2, e1]
      ring
    have hβ : ‖Complex.exp (I * (β : ℂ))‖ = 1 := Complex.norm_exp_I_mul_ofReal _
    rw [hvu, norm_mul, norm_mul, hw, hβ, one_mul, one_mul] at huv
    rw [hcs N]
    exact huv
  obtain ⟨h0, hj⟩ := phase_coeff_unique c (C + C') (max N₀ N₁) key
  refine ⟨?_, fun j hj1 hjn ↦ ?_⟩
  · simpa [hc] using h0
  · have := hj j hj1 hjn
    simp only [hc, if_neg (show j ≠ 0 by omega), sub_zero] at this
    linarith

end RoundedClocksExt
