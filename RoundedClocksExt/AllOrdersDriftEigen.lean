/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDriftPrecess

/-!
# Formal eigenvectors in series form, and the scalar factor to order 3 (F3, step 2)

* `rs_eig_series`: for constant data `L_n = V₀⋆(G_n − [n = 1] iZ)V₀`, `L₀ = V₀⋆G₀V₀ = diag μ`, the series
  `B = Σ εᵏ V₀ Y_k` satisfies `(G − ε iZ) B = B (D + Θ)` with `Θ_n = diag θ_n` (`rs_eigen` moved to the original basis).
* `sSer_coeff_le_three`: the coefficients `≤ 3` of `σ(1/2) = exp(−iΣ εⁿ Θ_n)`.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real Matrix PowerSeries
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `rs_eigen` along antidiagonals. -/
theorem rs_eigen_antidiag {μ : Fin d → ℝ} (hμ : Function.Injective μ) (C : ℕ → 𝕄) (n : ℕ) :
    ∑ x ∈ Finset.antidiagonal n, rsL μ C x.1 * rsY μ C x.2 =
      ∑ x ∈ Finset.antidiagonal n, rsY μ C x.1 * diagonal (rsTheta μ C x.2) := by
  rw [← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ rsL μ C j * rsY μ C i),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ rsY μ C i * diagonal (rsTheta μ C j))]
  exact rs_eigen hμ C n

/-- The frame data of `G − ε iZ` in the frame `V₀`. -/
def frameData (V₀ Zm : 𝕄) (Gs : ℕ → 𝕄) (n : ℕ) : 𝕄 := star V₀ * (Gs n - (if n = 1 then I • Zm else 0)) * V₀

/-- **Formal eigenvectors in the original basis.** -/
theorem rs_eig_series {μ : Fin d → ℝ} (hμ : Function.Injective μ) {V₀ Zm : 𝕄} (hV' : V₀ * star V₀ = 1)
    {Gs : ℕ → 𝕄} (hD : V₀ * diagonal (fun p ↦ ((μ p : ℝ) : ℂ)) = Gs 0 * V₀) :
    (mk Gs - X * PowerSeries.C (I • Zm)) * mk (fun k ↦ V₀ * rsY μ (frameData V₀ Zm Gs) k) =
      mk (fun k ↦ V₀ * rsY μ (frameData V₀ Zm Gs) k) *
        (PowerSeries.C (diagonal fun p ↦ ((μ p : ℝ) : ℂ)) +
          mk (fun n ↦ if n = 0 then 0 else diagonal (rsTheta μ (frameData V₀ Zm Gs) n))) := by
  set C := frameData V₀ Zm Gs
  have hM : ∀ i, coeff i (mk Gs - X * PowerSeries.C (I • Zm)) * V₀ = V₀ * rsL μ C i := by
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [rsL, hD]
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      rw [map_sub, coeff_mk, coeff_succ_X_mul, coeff_C]
      simp only [rsL, C, frameData, Nat.add_one_ne_zero, if_false]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hV', Matrix.one_mul]
      by_cases hk : k = 0
      · subst hk; simp
      · simp [hk]
  have hT : ∀ j, coeff j (PowerSeries.C (diagonal fun p ↦ ((μ p : ℝ) : ℂ)) +
      mk (fun n ↦ if n = 0 then 0 else diagonal (rsTheta μ C n))) = diagonal (rsTheta μ C j) := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [rsTheta]
    · simp [coeff_C, hj.ne']
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_mul, coeff_mul]
  simp only [coeff_mk, hT, ← Matrix.mul_assoc]
  simp only [hM, Matrix.mul_assoc, ← Matrix.mul_sum]
  rw [rs_eigen_antidiag hμ C n]

/-- Uniqueness for the coefficient ODE up to order `N`. -/
theorem coeffODE_unique_le {g : ℕ → ℝ → 𝕄} {F G : ℕ → ℝ → 𝕄} (N : ℕ)
    (hstart : ∀ q, q ≤ N → F q (-1 / 2) = G q (-1 / 2))
    (hF : ∀ q, q ≤ N → ∀ τ, HasDerivAt (F q) ((-I) • ∑ m ∈ Finset.range q, g (m + 1) τ * F (q - 1 - m) τ) τ)
    (hG : ∀ q, q ≤ N → ∀ τ, HasDerivAt (G q) ((-I) • ∑ m ∈ Finset.range q, g (m + 1) τ * G (q - 1 - m) τ) τ) :
    ∀ q, q ≤ N → ∀ τ, F q τ = G q τ := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro hq
    have hD : ∀ τ, HasDerivAt (fun t ↦ F q t - G q t) 0 τ := by
      intro τ
      refine ((hF q hq τ).sub (hG q hq τ)).congr_deriv ?_
      rw [← smul_sub, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_zero fun m hm ↦ by
        rw [Finset.mem_range] at hm
        rw [ih (q - 1 - m) (by omega) (by omega) τ, sub_self], smul_zero]
    have hconst := is_const_of_deriv_eq_zero (fun τ ↦ (hD τ).differentiableAt) (fun τ ↦ (hD τ).deriv)
    intro τ
    have := hconst τ (-1 / 2)
    rw [hstart q hq, sub_self] at this
    exact sub_eq_zero.mp this

/-- The explicit coefficients of `σ(τ) = exp(−i(τ + 1/2) Σ εⁿ Θ_n)` up to order `3`. -/
def sHat (Θ : PowerSeries 𝕄) : ℕ → ℝ → 𝕄
  | 0 => fun _ ↦ 1
  | 1 => fun τ ↦ (-I * ((τ : ℂ) + 1 / 2)) • coeff 1 Θ
  | 2 => fun τ ↦ (-I * ((τ : ℂ) + 1 / 2)) • coeff 2 Θ + ((-I * ((τ : ℂ) + 1 / 2)) ^ 2 / 2) • (coeff 1 Θ * coeff 1 Θ)
  | 3 => fun τ ↦ (-I * ((τ : ℂ) + 1 / 2)) • coeff 3 Θ +
      ((-I * ((τ : ℂ) + 1 / 2)) ^ 2 / 2) • (coeff 1 Θ * coeff 2 Θ + coeff 2 Θ * coeff 1 Θ) +
      ((-I * ((τ : ℂ) + 1 / 2)) ^ 3 / 6) • (coeff 1 Θ * coeff 1 Θ * coeff 1 Θ)
  | _ => fun _ ↦ 0

theorem hasDerivAt_lin (τ : ℝ) : HasDerivAt (fun t : ℝ ↦ -I * ((t : ℂ) + 1 / 2)) (-I) τ := by
  have h := ((hasDerivAt_id τ).ofReal_comp.add_const (1 / 2 : ℂ)).const_mul (-I)
  simpa using h

theorem sHat_deriv (Θ : PowerSeries 𝕄) {q : ℕ} (hq : q ≤ 3) (τ : ℝ) :
    HasDerivAt (sHat Θ q) ((-I) • ∑ m ∈ Finset.range q, coeff (m + 1) Θ * sHat Θ (q - 1 - m) τ) τ := by
  have hl := hasDerivAt_lin τ
  set c : ℂ := -I * ((τ : ℂ) + 1 / 2) with hc
  interval_cases q
  · simp only [sHat, Finset.range_zero, Finset.sum_empty, smul_zero]
    exact hasDerivAt_const τ (1 : 𝕄)
  · refine (hl.smul_const (coeff 1 Θ)).congr_deriv ?_
    simp [sHat]
  · have h := (hl.smul_const (coeff 2 Θ)).add (((hl.pow 2).div_const 2).smul_const (coeff 1 Θ * coeff 1 Θ))
    refine h.congr_deriv ?_
    simp only [sHat, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Matrix.mul_one, Matrix.mul_smul,
      smul_add, smul_smul, ← hc]
    rw [add_comm]
    congr 1
    · congr 1; push_cast; ring
  · have h := ((hl.smul_const (coeff 3 Θ)).add (((hl.pow 2).div_const 2).smul_const
      (coeff 1 Θ * coeff 2 Θ + coeff 2 Θ * coeff 1 Θ))).add (((hl.pow 3).div_const 6).smul_const
      (coeff 1 Θ * coeff 1 Θ * coeff 1 Θ))
    refine h.congr_deriv ?_
    simp only [sHat, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Matrix.mul_one, Matrix.mul_smul,
      Matrix.mul_add, smul_add, smul_smul, ← hc, ← Matrix.mul_assoc]
    push_cast
    module

/-- **The scalar factor at `τ = 1/2`, orders `≤ 3`**: `σ(1/2) = 1 − iΘ₁ε + (−iΘ₂ − Θ₁²/2)ε² +
(−iΘ₃ − (Θ₁Θ₂ + Θ₂Θ₁)/2 + iΘ₁³/6)ε³ + O(ε⁴)`. -/
theorem sSer_coeff_le_three {Θ : PowerSeries 𝕄} (hΘ0 : coeff 0 Θ = 0) {q : ℕ} (hq : q ≤ 3) (τ : ℝ) :
    coeff q (sSer Θ τ) = sHat Θ q τ := by
  refine (coeffODE_unique_le (g := fun n _ ↦ coeff n Θ) (F := fun q τ ↦ coeff q (sSer Θ τ)) 3 (fun q hq ↦ ?_) (fun q _ τ ↦ ?_)
    (fun q hq τ ↦ sHat_deriv Θ hq τ) q hq τ)
  · simp only [sSer, coeff_mk]
    interval_cases q
    · simp [sHat, dysonG_zero]
    all_goals simp [sHat, dysonG_start_eq_zero, show (-1 / 2 + 2⁻¹ : ℂ) = 0 by norm_num]
  · have h := serHasDeriv_sSer hΘ0 τ q
    refine h.congr_deriv ?_
    rw [coeff_smul, coeff_mul]
    congr 1
    exact antidiag_shift (fun n ↦ coeff n Θ) (fun j ↦ coeff j (sSer Θ τ)) hΘ0 q

end RoundedClocksExt
