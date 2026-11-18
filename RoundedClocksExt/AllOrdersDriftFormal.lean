/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDriftConstant
public import RoundedClocksExt.AllOrdersDysonSeries

/-!
# Formal tools for the order-3 drift of the precessing family (F3, step 2)

Two order-by-order facts used to evaluate `Φₙ(0)` and `ω^{(n)}` for the constant-rate precessing family
(normalform.tex, "Lean (driver 8, pass 5)"):

* `dysonG_eq_of_hasDerivAt`: the Dyson coefficients are the unique solution of their coefficient ODE
  `U_q' = −i Σ_{m<q} g_{m+1} U_{q−1−m}`, `U_0 = 1`, `U_q(−1/2) = 0` (`q ≥ 1`). So any family of coefficients obtained
  from an explicit (formal) propagator is the Dyson family, and the cell coefficients are its values at `τ = 1/2`.
* `rs_coeff_identity`: the Rayleigh–Schrödinger residuals of constant data solve the coefficient form of
  `L(1 + Y) = (1 + Y)(D + Γ)`, i.e. the columns of `1 + Σ εᵏ X_k` are formal eigenvectors of `D + Σ εⁿ L_n` with
  formal eigenvalues `μ_p + Σ εⁿ (R_n)_pp`.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `U_q(−1/2) = 0` for `q ≥ 1`. -/
theorem dysonG_start_eq_zero (g : ℕ → ℝ → 𝕄) {q : ℕ} (hq : 1 ≤ q) : dysonG g q (-1 / 2) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  rw [dysonG_succ, intervalIntegral.integral_same, smul_zero]

/-- **The Dyson coefficients are characterized by their ODE.** If `F 0 = 1`, `F q (−1/2) = 0` for `q ≥ 1` and
`F_q' = −i Σ_{m<q} g_{m+1} F_{q−1−m}` everywhere, then `F = dysonG g`. -/
theorem dysonG_eq_of_hasDerivAt {g : ℕ → ℝ → 𝕄} (hg : ∀ m, Continuous (g m)) {F : ℕ → ℝ → 𝕄}
    (h0 : ∀ τ, F 0 τ = 1) (hstart : ∀ q, 1 ≤ q → F q (-1 / 2) = 0)
    (hF : ∀ q τ, HasDerivAt (F q) ((-I) • ∑ m ∈ Finset.range q, g (m + 1) τ * F (q - 1 - m) τ) τ) :
    ∀ q τ, F q τ = dysonG g q τ := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · intro τ; rw [h0, dysonG_zero]
    · have hD : ∀ τ, HasDerivAt (fun t ↦ F q t - dysonG g q t) 0 τ := by
        intro τ
        have h := (hF q τ).sub (hasDerivAt_dysonG hg q τ)
        refine h.congr_deriv ?_
        rw [dysonDerivG, ← smul_sub, ← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_zero fun m hm ↦ by
          rw [Finset.mem_range] at hm
          rw [ih (q - 1 - m) (by omega) τ, sub_self], smul_zero]
      have hconst := is_const_of_deriv_eq_zero (fun τ ↦ (hD τ).differentiableAt) (fun τ ↦ (hD τ).deriv)
      intro τ
      have := hconst τ (-1 / 2)
      simp only [hstart q hq, dysonG_start_eq_zero g hq, sub_self] at this
      exact sub_eq_zero.mp this

/-- **Uniqueness for the coefficient ODE with arbitrary initial data.** Two coefficient families solving
`F_q' = −i Σ_{m<q} g_{m+1} F_{q−1−m}` with the same values at `τ = −1/2` agree. -/
theorem coeffODE_unique {g : ℕ → ℝ → 𝕄} {F G : ℕ → ℝ → 𝕄} (hstart : ∀ q, F q (-1 / 2) = G q (-1 / 2))
    (hF : ∀ q τ, HasDerivAt (F q) ((-I) • ∑ m ∈ Finset.range q, g (m + 1) τ * F (q - 1 - m) τ) τ)
    (hG : ∀ q τ, HasDerivAt (G q) ((-I) • ∑ m ∈ Finset.range q, g (m + 1) τ * G (q - 1 - m) τ) τ) :
    ∀ q τ, F q τ = G q τ := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    have hD : ∀ τ, HasDerivAt (fun t ↦ F q t - G q t) 0 τ := by
      intro τ
      refine ((hF q τ).sub (hG q τ)).congr_deriv ?_
      rw [← smul_sub, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_zero fun m hm ↦ by
        rw [Finset.mem_range] at hm
        rw [ih (q - 1 - m) (by omega) τ, sub_self], smul_zero]
    have hconst := is_const_of_deriv_eq_zero (fun τ ↦ (hD τ).differentiableAt) (fun τ ↦ (hD τ).deriv)
    intro τ
    have := hconst τ (-1 / 2)
    rw [hstart q, sub_self] at this
    exact sub_eq_zero.mp this

/-- **Coefficient solutions are Dyson coefficients times initial data.** If `F_q' = −i Σ_{m<q} g_{m+1} F_{q−1−m}`
everywhere, then `F_q(τ) = Σ_{k≤q} U_{q−k}(τ) F_k(−1/2)` (`U = dysonG g`): the formal propagator applied to the
formal initial value. -/
theorem coeffODE_eq_dyson {g : ℕ → ℝ → 𝕄} (hg : ∀ m, Continuous (g m)) {F : ℕ → ℝ → 𝕄}
    (hF : ∀ q τ, HasDerivAt (F q) ((-I) • ∑ m ∈ Finset.range q, g (m + 1) τ * F (q - 1 - m) τ) τ) :
    ∀ q τ, F q τ = ∑ k ∈ Finset.range (q + 1), dysonG g (q - k) τ * F k (-1 / 2) := by
  refine coeffODE_unique (g := g) (fun q ↦ ?_) hF (fun q τ ↦ ?_)
  · rw [Finset.sum_eq_single q (fun k hk hkq ↦ by
      rw [Finset.mem_range] at hk
      rw [dysonG_start_eq_zero g (by omega), Matrix.zero_mul]) (by simp)]
    rw [Nat.sub_self, dysonG_zero, Matrix.one_mul]
  · have h := HasDerivAt.sum (u := Finset.range (q + 1)) fun k _ ↦
      (hasDerivAt_dysonG hg (q - k) τ).mul_const (F k (-1 / 2))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by simp)
    simp only [dysonDerivG, Matrix.smul_mul, ← Finset.smul_sum, Finset.sum_mul, Finset.mul_sum, Matrix.mul_assoc]
    congr 1
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij' (fun x _ ↦ ⟨x.2, x.1⟩) (fun x _ ↦ ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
      omega
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
      omega
    · intro x _; rfl
    · intro x _; rfl
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      simp only
      congr 3
      omega

/-- **Rayleigh–Schrödinger coefficient identity.** For distinct `μ_p` and `n ≥ 0`, with `X_k = homSolve μ (R_k)` and
`Γ_k = diag R_k`: `D X_{n+1} − X_{n+1} D + L_{n+1} + Σ_{k=1}^{n} (L_{n+1−k} X_k − X_k Γ_{n+1−k}) = Γ_{n+1}`, the
coefficient of `ε^{n+1}` in `L(1 + Y) − (1 + Y)(D + Γ)` (`L₀ = D`, `Y = Σ_{k≥1} εᵏ X_k`). -/
theorem rs_coeff_identity {μ : Fin d → ℝ} (hμ : Function.Injective μ) (C : ℕ → 𝕄) (n : ℕ) :
    diagonal (fun p ↦ ((μ p : ℝ) : ℂ)) * homSolve μ (rsRes μ C (n + 1)) -
        homSolve μ (rsRes μ C (n + 1)) * diagonal (fun p ↦ ((μ p : ℝ) : ℂ)) +
      (C (n + 1) + ∑ k ∈ Finset.Ico 1 (n + 1), (C (n + 1 - k) * homSolve μ (rsRes μ C k) -
        homSolve μ (rsRes μ C k) * diagonal (fun p ↦ rsRes μ C (n + 1 - k) p p))) =
      diagonal (fun p ↦ rsRes μ C (n + 1) p p) := by
  rw [← rsRes_succ]
  exact homSolve_comm hμ _

/-- The RS gauge coefficients `Y₀ = 1`, `Y_k = X_k = homSolve μ (R_k)`. -/
def rsY (μ : Fin d → ℝ) (C : ℕ → 𝕄) (k : ℕ) : 𝕄 := if k = 0 then 1 else homSolve μ (rsRes μ C k)

/-- The formal eigenvalue coefficients `θ₀ = μ`, `θ_n = (R_n)_pp`. -/
def rsTheta (μ : Fin d → ℝ) (C : ℕ → 𝕄) (n : ℕ) (p : Fin d) : ℂ := if n = 0 then ((μ p : ℝ) : ℂ) else rsRes μ C n p p

/-- The constant data with `L₀ = D = diag μ`. -/
def rsL (μ : Fin d → ℝ) (C : ℕ → 𝕄) (n : ℕ) : 𝕄 := if n = 0 then diagonal (fun p ↦ ((μ p : ℝ) : ℂ)) else C n

/-- **Formal eigenvectors (Rayleigh–Schrödinger).** `L(1 + Y) = (1 + Y)(D + Γ)` coefficient by coefficient:
`Σ_{k≤n} L_{n−k} Y_k = Σ_{k≤n} Y_k diag θ_{n−k}`. So the `p`-th column of `1 + Σ εᵏ Y_k` is a formal eigenvector of
`Σ εⁿ L_n` with formal eigenvalue `Σ εⁿ θ_{n,p}`. -/
theorem rs_eigen {μ : Fin d → ℝ} (hμ : Function.Injective μ) (C : ℕ → 𝕄) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), rsL μ C (n - k) * rsY μ C k =
      ∑ k ∈ Finset.range (n + 1), rsY μ C k * diagonal (rsTheta μ C (n - k)) := by
  cases n with
  | zero => simp [rsL, rsY, rsTheta]
  | succ n =>
    have h := rs_coeff_identity hμ C n
    rw [Finset.sum_Ico_eq_sum_range, Finset.sum_sub_distrib, Nat.add_sub_cancel] at h
    have t0 : rsTheta μ C 0 = fun p ↦ ((μ p : ℝ) : ℂ) := funext fun p ↦ by simp [rsTheta]
    have tn : ∀ m, m ≠ 0 → rsTheta μ C m = fun p ↦ rsRes μ C m p p := fun m hm ↦ funext fun p ↦ by
      simp [rsTheta, hm]
    have split : ∀ f : ℕ → 𝕄, ∑ k ∈ Finset.range (n + 1 + 1), f k =
        f 0 + ∑ k ∈ Finset.range n, f (k + 1) + f (n + 1) := fun f ↦ by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']; abel
    rw [split, split]
    have e1 : ∀ k ∈ Finset.range n, rsL μ C (n + 1 - (k + 1)) * rsY μ C (k + 1) =
        C (n + 1 - (1 + k)) * homSolve μ (rsRes μ C (1 + k)) := fun k hk ↦ by
      rw [Finset.mem_range] at hk
      rw [rsL, rsY, if_neg (by omega), if_neg (by omega), Nat.add_comm k 1]
    have e2 : ∀ k ∈ Finset.range n, rsY μ C (k + 1) * diagonal (rsTheta μ C (n + 1 - (k + 1))) =
        homSolve μ (rsRes μ C (1 + k)) * diagonal (fun p ↦ rsRes μ C (n + 1 - (1 + k)) p p) := fun k hk ↦ by
      rw [Finset.mem_range] at hk
      rw [rsY, if_neg (by omega), tn _ (by omega), Nat.add_comm k 1]
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Nat.sub_zero, Nat.sub_self, t0, tn (n + 1) (by omega)]
    simp only [rsL, rsY, if_true, show n + 1 ≠ 0 by omega, if_false, Matrix.mul_one, Matrix.one_mul]
    rw [← h]
    abel

end RoundedClocksExt
