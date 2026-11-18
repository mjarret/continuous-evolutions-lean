/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import Killing.Transition

/-!
# Transition distance as a resolvent transition element

* `tunnel_resolvent` (static). The leak out of the region within transition distance `k − 1` is one exit step
  applied to a transition element of the barrier resolvent `G = (ν − B)^{-1}`:
  `‖P^⊥ e^{-iTA} φ‖ ≤ |T| ‖P^⊥ A G P_b A P_w φ‖`. Its decay in the number of barrier layers is the
  Combes–Thomas estimate (cited, not reproved).
* `propagator_trial`, `hierarchy_residual`, `superadiabatic` (adiabatic). In the adiabatic frame (generator
  `TΛ − iX`, `X` the connection), the dressed trial propagator `(1 + Σ_{m ≤ n} T^{-m} B_m) E` has residual exactly
  `T^{-n}(X B_n + Ḃ_n) E` once the `B_m` solve the hierarchy `i[Λ, B_1] = −X`,
  `i[Λ, B_{m+1}] = −(X B_m + Ḃ_m)`. So the propagator equals the dressed one up to that single term. The
  dressing coefficient `(B_k)_{ji}` at transition distance `k` is `⟨j|(i R_i X)^k|i⟩` (`Killing.hierarchy_leading`);
  the amplitude itself splits into such elements based at intermediate levels (analysis/killing/RESOLVENT-DISTANCE.md).
-/

@[expose] public section

open Matrix Complex

noncomputable section

namespace Killing

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Static leak through the barrier resolvent.** `P = P_w + P_b` (well and barrier), `φ ∈ ran P` with
`P A P φ = ν φ`, `G` a left inverse of `ν P_b − P_b A P_b` on the barrier, and no direct coupling from the well to
the outside (`P^⊥ A P_w = 0`). Then `‖P^⊥ e^{-iTA} φ‖² ≤ T² ‖P^⊥ A G P_b A P_w φ‖²`. -/
theorem tunnel_resolvent {A : Matrix n n ℂ} (hA : A.IsHermitian) {P : Matrix n n ℂ} (hP : P.IsHermitian)
    (hPP : P * P = P) {φ : n → ℂ} (hPφ : P *ᵥ φ = φ) {ν : ℝ} (hν : (P * A * P) *ᵥ φ = (ν : ℂ) • φ)
    {Pw Pb G : Matrix n n ℂ} (hsplit : Pw *ᵥ φ + Pb *ᵥ φ = φ) (hPbP : Pb * P = Pb)
    (hG : G * ((ν : ℂ) • Pb - Pb * A * Pb) = Pb) (hout : (1 - P) * A * Pw = 0) (T : ℝ) :
    ∑ i, ‖((1 - P) *ᵥ (NormedSpace.exp ((-(T : ℂ) * I) • A) *ᵥ φ)) i‖ ^ 2 ≤
      T ^ 2 * ∑ i, ‖(((1 - P) * A * G * Pb * A * Pw) *ᵥ φ) i‖ ^ 2 := by
  have hb : Pb *ᵥ φ = (G * Pb * A * Pw) *ᵥ φ := by
    have hPbA : (Pb * A) *ᵥ φ = (ν : ℂ) • (Pb *ᵥ φ) := by
      have h := congrArg (Pb *ᵥ ·) hν
      simp only [Matrix.mulVec_mulVec, Matrix.mulVec_smul] at h
      rw [show Pb * (P * A * P) = Pb * A * P by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPbP],
        ← Matrix.mulVec_mulVec, hPφ] at h
      exact h
    have hw : Pw *ᵥ φ = φ - Pb *ᵥ φ := eq_sub_of_add_eq hsplit
    have e : ((ν : ℂ) • Pb - Pb * A * Pb) *ᵥ φ = (Pb * A * Pw) *ᵥ φ := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, ← hPbA,
        show (Pb * A * Pw) *ᵥ φ = (Pb * A) *ᵥ (Pw *ᵥ φ) by rw [Matrix.mulVec_mulVec],
        show (Pb * A * Pb) *ᵥ φ = (Pb * A) *ᵥ (Pb *ᵥ φ) by rw [Matrix.mulVec_mulVec], hw, Matrix.mulVec_sub]
    have := congrArg (G *ᵥ ·) e
    simp only [Matrix.mulVec_mulVec, hG] at this
    rw [this]; simp only [Matrix.mul_assoc]
  have hexit : ((1 - P) * A) *ᵥ φ = ((1 - P) * A * G * Pb * A * Pw) *ᵥ φ := by
    conv_lhs => rw [← hsplit]
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hout, Matrix.zero_mulVec, zero_add, hb, Matrix.mulVec_mulVec]
    simp only [Matrix.mul_assoc]
  rw [← hexit]
  exact exit_static hA hP hPP hPφ hν T

/-- **Hierarchy residual (telescoping).** With `S = Σ_{m<n} c^{m+1} B_m`, `Ṡ = Σ_{m<n} c^{m+1} Ḃ_m`, `T c = 1`,
and the hierarchy `i[Λ, B_0] = −X`, `i[Λ, B_{m+1}] = −(X B_m + Ḃ_m)` (`m + 1 < n`):
`i T [Λ, S] + X + X S + Ṡ = c^n (X B_{n−1} + Ḃ_{n−1})`. -/
theorem hierarchy_residual (Λ X : Matrix n n ℂ) (B Bd : ℕ → Matrix n n ℂ) {T c : ℂ} (hTc : T * c = 1)
    (h0 : I • (Λ * B 0 - B 0 * Λ) = -X)
    (hm : ∀ m, I • (Λ * B (m + 1) - B (m + 1) * Λ) = -(X * B m + Bd m)) (k : ℕ) :
    (I * T) • (Λ * (∑ m ∈ Finset.range (k + 1), c ^ (m + 1) • B m) -
        (∑ m ∈ Finset.range (k + 1), c ^ (m + 1) • B m) * Λ) + X +
      X * (∑ m ∈ Finset.range (k + 1), c ^ (m + 1) • B m) + ∑ m ∈ Finset.range (k + 1), c ^ (m + 1) • Bd m =
      c ^ (k + 1) • (X * B k + Bd k) := by
  induction k with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_one]
    have e : (I * T) • (Λ * c • B 0 - c • B 0 * Λ) = (T * c) • (I • (Λ * B 0 - B 0 * Λ)) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_smul, smul_smul]; congr 1; ring
    rw [e, hTc, one_smul, h0, Matrix.mul_smul, smul_add]
    abel
  | succ k ih =>
    rw [Finset.sum_range_succ (fun m ↦ c ^ (m + 1) • B m) (k + 1),
      Finset.sum_range_succ (fun m ↦ c ^ (m + 1) • Bd m) (k + 1)]
    have hk := hm k
    have e : (I * T) • (Λ * (c ^ (k + 1 + 1) • B (k + 1)) - c ^ (k + 1 + 1) • B (k + 1) * Λ) =
        c ^ (k + 1) • (I • (Λ * B (k + 1) - B (k + 1) * Λ)) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_smul, smul_smul]
      congr 1
      calc I * T * c ^ (k + 1 + 1) = I * (T * c) * c ^ (k + 1) := by ring
        _ = c ^ (k + 1) * I := by rw [hTc]; ring
    have lhs : (I * T) • (Λ * (∑ m ∈ Finset.range (k + 1), c ^ (m + 1) • B m + c ^ (k + 1 + 1) • B (k + 1)) -
          (∑ m ∈ Finset.range (k + 1), c ^ (m + 1) • B m + c ^ (k + 1 + 1) • B (k + 1)) * Λ) + X +
        X * (∑ m ∈ Finset.range (k + 1), c ^ (m + 1) • B m + c ^ (k + 1 + 1) • B (k + 1)) +
        (∑ m ∈ Finset.range (k + 1), c ^ (m + 1) • Bd m + c ^ (k + 1 + 1) • Bd (k + 1)) =
        ((I * T) • (Λ * (∑ m ∈ Finset.range (k + 1), c ^ (m + 1) • B m) -
            (∑ m ∈ Finset.range (k + 1), c ^ (m + 1) • B m) * Λ) + X +
          X * (∑ m ∈ Finset.range (k + 1), c ^ (m + 1) • B m) + ∑ m ∈ Finset.range (k + 1), c ^ (m + 1) • Bd m) +
        (I * T) • (Λ * (c ^ (k + 1 + 1) • B (k + 1)) - c ^ (k + 1 + 1) • B (k + 1) * Λ) +
        c ^ (k + 1 + 1) • (X * B (k + 1) + Bd (k + 1)) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, smul_add, smul_sub]
      abel
    rw [lhs, ih, e, hk, smul_neg]
    abel

section Frame

open scoped Matrix.Norms.L2Operator
open Set MeasureTheory UnitaryProducts.Paper

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem en_unitary {U : 𝕄} (hU : star U * U = 1) (x : Fin d → ℂ) : en (U *ᵥ x) = en x := by
  have h := sum_norm_sq_mulVec hU x
  rw [← en_sq, ← en_sq] at h
  exact (pow_left_inj₀ (en_nonneg _) (en_nonneg _) two_ne_zero).mp h

/-- **Comparison with a trial propagator (exact).** For any differentiable matrix path `Y`,
`‖(U(b) Y(a) − Y(b)) w‖ = ‖(∫ U⋆ (i K Y + Ẏ)) w‖`. -/
theorem propagator_trial {a b : ℝ} (hab : a ≤ b) {K U Y Yd : ℝ → 𝕄}
    (hKr : IsRegulated K a b) (hU : IsEvolution K U a b)
    (hYc : ContinuousOn Y (Icc a b)) {S : Set ℝ} (hS : S.Countable)
    (hYd : ∀ t ∈ Ioo a b, t ∉ S → HasDerivAt Y (Yd t) t)
    (hYdi : IntervalIntegrable Yd volume a b) (w : Fin d → ℂ) :
    en ((U b * Y a - Y b) *ᵥ w) = en ((∫ t in a..b, star (U t) * (I • (K t * Y t) + Yd t)) *ᵥ w) := by
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hUu : star (U b) * U b = 1 := hU.2.2.1 b hb
  have hUu' : U b * star (U b) = 1 := mul_eq_one_comm.mp hUu
  have hid := trial_path_identity hab hKr hU hYc hS hYd hYdi
  have e : U b * Y a - Y b = -(U b * (star (U b) * Y b - Y a)) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hUu', Matrix.one_mul]; abel
  rw [e, hid, Matrix.neg_mulVec, en_neg, ← Matrix.mulVec_mulVec, en_unitary hUu]

/-- **Superadiabatic comparison (exact).** Adiabatic frame: `Ω` the evolution of `K = TΛ − iX`. Dressed trial
propagator `Y = (1 + S) E` with `S = Σ_{m ≤ k} T^{-(m+1)} B_m`, its derivative `Ẏ = Ṡ E − iT (1 + S) Λ E`
(i.e. `Ė = −iTΛE`), and the hierarchy. Then
`‖(Ω(b) Y(a) − Y(b)) w‖ = ‖(∫ Ω⋆ · T^{-(k+1)} (X B_k + Ḃ_k) E) w‖`. -/
theorem superadiabatic {a b : ℝ} (hab : a ≤ b) {Λ X E Ω : ℝ → 𝕄} {B Bd : ℕ → ℝ → 𝕄} {T c : ℂ}
    (hTc : T * c = 1) (k : ℕ)
    (hKr : IsRegulated (fun t ↦ T • Λ t - I • X t) a b) (hΩ : IsEvolution (fun t ↦ T • Λ t - I • X t) Ω a b)
    (h0 : ∀ t, I • (Λ t * B 0 t - B 0 t * Λ t) = -X t)
    (hm : ∀ m t, I • (Λ t * B (m + 1) t - B (m + 1) t * Λ t) = -(X t * B m t + Bd m t))
    (hYc : ContinuousOn (fun t ↦ (1 + ∑ m ∈ Finset.range (k + 1), c ^ (m + 1) • B m t) * E t) (Icc a b))
    {S : Set ℝ} (hS : S.Countable)
    (hYd : ∀ t ∈ Ioo a b, t ∉ S → HasDerivAt (fun t ↦ (1 + ∑ m ∈ Finset.range (k + 1), c ^ (m + 1) • B m t) * E t)
      ((∑ m ∈ Finset.range (k + 1), c ^ (m + 1) • Bd m t) * E t -
        (I * T) • ((1 + ∑ m ∈ Finset.range (k + 1), c ^ (m + 1) • B m t) * Λ t * E t)) t)
    (hYdi : IntervalIntegrable (fun t ↦ (∑ m ∈ Finset.range (k + 1), c ^ (m + 1) • Bd m t) * E t -
        (I * T) • ((1 + ∑ m ∈ Finset.range (k + 1), c ^ (m + 1) • B m t) * Λ t * E t)) volume a b)
    (w : Fin d → ℂ) :
    en ((Ω b * ((1 + ∑ m ∈ Finset.range (k + 1), c ^ (m + 1) • B m a) * E a) -
        (1 + ∑ m ∈ Finset.range (k + 1), c ^ (m + 1) • B m b) * E b) *ᵥ w) =
      en ((∫ t in a..b, star (Ω t) * (c ^ (k + 1) • ((X t * B k t + Bd k t) * E t))) *ᵥ w) := by
  rw [propagator_trial hab hKr hΩ hYc hS hYd hYdi w]
  congr 2
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  dsimp only
  congr 1
  have hr := hierarchy_residual (Λ t) (X t) (fun m ↦ B m t) (fun m ↦ Bd m t) hTc (h0 t) (fun m ↦ hm m t) k
  set Sm := ∑ m ∈ Finset.range (k + 1), c ^ (m + 1) • B m t
  set Sd := ∑ m ∈ Finset.range (k + 1), c ^ (m + 1) • Bd m t
  have e : I • ((T • Λ t - I • X t) * ((1 + Sm) * E t)) + (Sd * E t - (I * T) • ((1 + Sm) * Λ t * E t)) =
      ((I * T) • (Λ t * Sm - Sm * Λ t) + X t + X t * Sm + Sd) * E t := by
    have hII : I • I • X t = -X t := by rw [smul_smul, I_mul_I, neg_one_smul]
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_sub, smul_add, smul_smul, Matrix.mul_assoc]
    rw [show I * I = (-1 : ℂ) from I_mul_I]
    simp only [neg_one_smul, neg_mul, Matrix.neg_mul]
    abel
  rw [e, hr, Matrix.smul_mul]

end Frame

end Killing
