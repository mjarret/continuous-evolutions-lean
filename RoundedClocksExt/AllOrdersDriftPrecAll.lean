/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDriftOddPrecGap
public import RoundedClocksExt.AllOrdersCommutingExp

/-!
# The drift numbers of the precessing qubit at every order

`AllOrdersDriftOddPrecGap` computes `ω^{(3)}_0` of the precessing family `H_u(s) = W(s)(u N)W(s)⋆` (eigenvalues `±u`,
`cos a = 3/5`, rotation rate `φ' = 2`) from eigenvalue equations that it proves only modulo `ε⁴`. Here the truncation
is removed. The diagonal cell factor `σ(1/2) = sSer Θ (1/2)` is, at every order, the exponential coefficient series of
the diagonal series `Θ` (`precSU_coeff_all`), hence diagonal (`precSU_10_all`), and the two eigenvalue equations hold
exactly as formal power series in `ε`:

* clock (`prec_quadratic_all`): `Λ² − Λ T + 1 = 0`, with `Λ = e^{−iu} σ(1/2)₀₀` and
  `T = 2 cos u cos ε + (6/5) sin u sin ε`;
* flow (`prec_untuned_quadratic_all`): `m² = u² − (6u/5) ε + ε²` (written as a vanishing determinant).

With `nfDrift_precGap_all`, `ω^{(n)}_0 = θ_n − μ_n` for every `n ≥ 1`, where `θ_n` and `μ_n` are the coefficients of
these two series. So, as formal series in `ε`, `Σ_n ω^{(n)}_0 εⁿ = θ(ε) − E(ε)` with `cos θ(ε) = cos u cos ε + (3/5) sin u sin ε`,
`θ(0) = u`, and `E(ε)² = u² − (6u/5)ε + ε²`, `E(0) = u` (normalform.tex rem:precallorders). This identifies the
higher-order qubit integers of the OEIS log with the actual drift numbers.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real Matrix PowerSeries
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

local notation "𝕄₂" => Matrix (Fin 2) (Fin 2) ℂ

variable {u : ℝ}

theorem precΘU_coeff_diag (n : ℕ) : ∃ f : Fin 2 → ℂ, coeff n (precΘU u) = diagonal f := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, by simp [precΘU]⟩
  · exact ⟨_, precΘU_coeff (by omega)⟩

theorem precΘU_commute (m m' : ℕ) : Commute (coeff m (precΘU u)) (coeff m' (precΘU u)) := by
  obtain ⟨f, hf⟩ := precΘU_coeff_diag (u := u) m
  obtain ⟨g, hg⟩ := precΘU_coeff_diag (u := u) m'
  rw [hf, hg]
  unfold Commute SemiconjBy
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1; funext p; ring

/-- **The diagonal cell factor at every order**: `σ(1/2)_n = E_n(Θ)`, the coefficient of `εⁿ` in `exp(−i Σ_m ε^m Θ_m)`. -/
theorem precSU_coeff_all (n : ℕ) :
    coeff n (precSU u) = expCoeff (fun m ↦ coeff m (precΘU u)) n := by
  have h := dysonG_eq_expCoeff (g := fun m (_ : ℝ) ↦ coeff m (precΘU u)) (fun _ ↦ continuous_const)
    (fun m m' _ _ ↦ precΘU_commute m m') n (1 / 2)
  simp only [intervalIntegral.integral_const] at h
  rw [precSU, sSer, coeff_mk, h]
  congr 1; funext m; norm_num

/-- The projection `diag(1, 0)`. -/
def precP0 : 𝕄₂ := diagonal ![1, 0]

theorem commute_P0_of_diag (f : Fin 2 → ℂ) : Commute (diagonal f) precP0 := by
  unfold Commute SemiconjBy precP0
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1; funext p; ring

theorem entry10_of_commute_P0 {M : 𝕄₂} (h : Commute M precP0) : M 1 0 = 0 := by
  have := congrFun (congrFun h.eq 1) 0
  simpa [precP0] using this

theorem expCoeff_commute {c : ℕ → 𝕄₂} {Z : 𝕄₂} (hc : ∀ q, Commute (c q) Z) (n : ℕ) :
    Commute (expCoeff c n) Z := by
  unfold expCoeff
  exact Commute.sum_left _ _ _ fun r _ ↦ (wordSum_commute hc r n).smul_left _

/-- **The cell factor is diagonal at every order.** -/
theorem precSU_10_all : ent (precSU u) 1 0 = 0 := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [ent, coeff_mk, map_zero]
  rw [precSU_coeff_all]
  refine entry10_of_commute_P0 (expCoeff_commute (fun q ↦ ?_) n)
  obtain ⟨f, hf⟩ := precΘU_coeff_diag (u := u) q
  rw [hf]; exact commute_P0_of_diag f

/-- `Λ_n = e^{−iu} E_n(Θ)₀₀` at every order. -/
theorem precLamU_coeff_all (n : ℕ) :
    coeff n (precLamU u) = precω0 u * expCoeff (fun m ↦ coeff m (precΘU u)) n 0 0 := by
  rw [precLamU, coeff_C_mul]
  simp only [ent, coeff_mk]
  rw [precSU_coeff_all]

theorem eq_of_agree_all {f g : PowerSeries ℂ} (h : ∀ N, Agree N f g) : f = g :=
  PowerSeries.ext fun n ↦ h (n + 1) n (Nat.lt_succ_self n)

theorem prec_kernel0_all (hu : 0 < u) (hu' : u < π) :
    (PowerSeries.C (precEU u 0 0) * precβ 0 - precα 0 * precLamU u) * ent (precBU u) 0 0 +
      (PowerSeries.C (precEU u 0 1) * precβ 1) * ent (precBU u) 1 0 = 0 := by
  have h := ent_congr (prec_cellU hu hu') 0 0
  rw [show sSer (precΘU u) (1 / 2) = precSU u from rfl, prec_entLU, prec_entRU] at h
  linear_combination -h + (precα 0 * ent (precBU u) 0 1 * PowerSeries.C (precω1 u)) * precSU_10_all (u := u)

theorem prec_kernel1_all (hu : 0 < u) (hu' : u < π) :
    (PowerSeries.C (precEU u 1 0) * precβ 0) * ent (precBU u) 0 0 +
      (PowerSeries.C (precEU u 1 1) * precβ 1 - precα 1 * precLamU u) * ent (precBU u) 1 0 = 0 := by
  have h := ent_congr (prec_cellU hu hu') 1 0
  rw [show sSer (precΘU u) (1 / 2) = precSU u from rfl, prec_entLU, prec_entRU] at h
  linear_combination -h + (precα 1 * ent (precBU u) 1 1 * PowerSeries.C (precω1 u)) * precSU_10_all (u := u)

/-- **The clock eigenvalue equation at every order**: `Λ² − Λ T + 1 = 0` exactly, as formal power series in `ε`. -/
theorem prec_quadratic_all (hu : 0 < u) (hu' : u < π) :
    precLamU u * precLamU u - precLamU u * precTU u + 1 = 0 := by
  have hb : coeff 0 (ent (precBU u) 0 0) ≠ 0 := by
    simp [ent, precBU, rsY, precV]
  have hd : (PowerSeries.C (precEU u 0 0) * precβ 0 - precα 0 * precLamU u) *
        (PowerSeries.C (precEU u 1 1) * precβ 1 - precα 1 * precLamU u) -
      PowerSeries.C (precEU u 0 1) * precβ 1 * (PowerSeries.C (precEU u 1 0) * precβ 0) = 0 :=
    eq_of_agree_all fun N ↦ det2_agree_zero hb (by rw [prec_kernel0_all hu hu']; exact Agree.refl _ _)
      (by rw [prec_kernel1_all hu hu']; exact Agree.refl _ _)
  have hαα : precα 0 * precα 1 = 1 := by
    rw [precα, precα, eSer_mul_eSer, ← eSer_zero]; congr 1; simp [precZ]
  have hββ : precβ 0 * precβ 1 = 1 := by
    rw [precβ, precβ, eSer_mul_eSer, ← eSer_zero]; congr 1; simp [precZ]
  have hβα : precβ 0 * precα 1 = eSer I := by
    rw [precα, precβ, eSer_mul_eSer]; congr 1; simp [precZ]; ring
  have hβα' : precβ 1 * precα 0 = eSer (-I) := by
    rw [precα, precβ, eSer_mul_eSer]; congr 1; simp [precZ]; ring
  have hE : precEU u 0 0 * precEU u 1 1 - precEU u 0 1 * precEU u 1 0 = 1 := by
    rw [precEU_00, precEU_11, precEU_01, precEU_10]
    linear_combination (-(Complex.sin (u : ℂ)) ^ 2) * Complex.I_sq + cos_sq_add_sin_sqU
  have e : (PowerSeries.C (precEU u 0 0) * precβ 0 - precα 0 * precLamU u) *
        (PowerSeries.C (precEU u 1 1) * precβ 1 - precα 1 * precLamU u) -
      PowerSeries.C (precEU u 0 1) * precβ 1 * (PowerSeries.C (precEU u 1 0) * precβ 0) =
      (precα 0 * precα 1) * precLamU u * precLamU u -
        precLamU u * (PowerSeries.C (precEU u 0 0) * (precβ 0 * precα 1) +
          PowerSeries.C (precEU u 1 1) * (precβ 1 * precα 0)) +
        (precβ 0 * precβ 1) * PowerSeries.C (precEU u 0 0 * precEU u 1 1 - precEU u 0 1 * precEU u 1 0) := by
    simp only [map_sub, map_mul]; ring
  rw [e, hαα, hββ, hβα, hβα', hE, map_one] at hd
  rw [precTU]
  linear_combination hd

/-- **The flow eigenvalue equation at every order**: `(3u/5 − ε − m)(−3u/5 + ε − m) − (4u/5)² = 0`, i.e.
`m² = u² − (6u/5)ε + ε²`, exactly as formal power series in `ε`. -/
theorem prec_untuned_quadratic_all (hu : 0 < u) :
    (PowerSeries.C (3 * (u : ℂ) / 5) - X - precmU u) * (PowerSeries.C (-(3 * (u : ℂ) / 5)) + X - precmU u) -
      PowerSeries.C (4 * (u : ℂ) / 5) * PowerSeries.C (4 * (u : ℂ) / 5) = 0 := by
  have hb : coeff 0 (ent (precB0U u) 0 0) ≠ 0 := by simp [ent, precB0U, rsY, precV]
  have e0 := prec_untuned_eigU hu 0
  have e1 := prec_untuned_eigU hu 1
  simp only [ent_untunedU] at e0 e1
  have h0 : (PowerSeries.C (3 * (u : ℂ) / 5) - X - precmU u) * ent (precB0U u) 0 0 +
      PowerSeries.C (4 * (u : ℂ) / 5) * ent (precB0U u) 1 0 = 0 := by
    have g00 : precGU u 0 0 = 3 * (u : ℂ) / 5 := by simp [precGU, precN]; ring
    have g01 : precGU u 0 1 = 4 * (u : ℂ) / 5 := by simp [precGU, precN]; ring
    simp [g00, g01, precZ] at e0
    linear_combination e0
  have h1 : PowerSeries.C (4 * (u : ℂ) / 5) * ent (precB0U u) 0 0 +
      (PowerSeries.C (-(3 * (u : ℂ) / 5)) + X - precmU u) * ent (precB0U u) 1 0 = 0 := by
    have g10 : precGU u 1 0 = 4 * (u : ℂ) / 5 := by simp [precGU, precN]; ring
    have g11 : precGU u 1 1 = -(3 * (u : ℂ) / 5) := by simp [precGU, precN]; ring
    simp [g10, g11, precZ] at e1
    rw [map_neg]
    linear_combination e1
  exact eq_of_agree_all fun N ↦ det2_agree_zero hb (by rw [h0]; exact Agree.refl _ _)
    (by rw [h1]; exact Agree.refl _ _)

/-- **The drift numbers of the precessing family at every order**: for every `n ≥ 1` and every `u`,
`ω^{(n)}_0 = θ_n − μ_n`, the `n`-th coefficients of the clock and flow eigenvalue series. -/
theorem nfDrift_precGap_all (n : ℕ) (hn : 1 ≤ n) :
    nfDrift (fun p _ ↦ precμU u p) precA (Phi (precHU u)) 0 n = precθU u n - precμθU u n := by
  have hZW : ∀ s, star (rotWm precZ s) * diagonal precZ * rotWm precZ s = diagonal precZ := fun s ↦ by
    rw [star_rotWm precZ_star, rotWm, rotWm, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext p
    rw [mul_comm, ← mul_assoc, ← Complex.exp_add]; push_cast; ring_nf; simp
  have hA' : ∀ s ∈ Icc (0 : ℝ) 1, derivWithin precA (Icc 0 1) s = diagonal precZ * precA s := fun s hs ↦ by
    have h : HasDerivAt precA (diagonal precZ * rotWm precZ s * precV) s := (hasDerivAt_rotWm s).mul_const precV
    rw [h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs), precA, Matrix.mul_assoc]
  have hΦ : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, Phi (precHU u) n s = rotWm precZ s * Phi (precHU u) n 0 * star (rotWm precZ s) :=
    fun n s _ ↦ by rw [precHU, Phi_rotC precZ_star, rotC_eq_conj precZ_star]
  rw [nfDrift_rotating (A := precA) (W := rotWm precZ) (V₀ := precV) (Z := diagonal precZ) (μ := precμU u)
    (fun _ _ _ ↦ rfl) (fun _ ↦ rfl) (fun s ↦ (rotWm_unitary precZ_star s).1) hZW hA' hΦ 0 n]
  have hC : ∀ n, 1 ≤ n → (star precV * Phi (precHU u) n 0 * precV -
      (if n = 1 then I • (star precV * diagonal precZ * precV) else 0)) = precCU u n := fun n hn ↦ by
    simp only [precCU, frameData, rotGs, show n ≠ 0 by omega, if_false, precHU, Matrix.mul_sub, Matrix.sub_mul]
    split_ifs <;> simp [Matrix.mul_smul, Matrix.smul_mul]
  have hC0 : ∀ n, 1 ≤ n → (star precV * (0 : 𝕄₂) * precV -
      (if n = 1 then I • (star precV * diagonal precZ * precV) else 0)) = precC0U u n := fun n hn ↦ by
    simp only [precC0U, frameData, precGs0U, show n ≠ 0 by omega, if_false, Matrix.mul_sub, Matrix.sub_mul]
    split_ifs <;> simp [Matrix.mul_smul, Matrix.smul_mul]
  rw [rsRes_congr (precμU u) hC n, rsRes_congr (precμU u) hC0 n]
  simp only [precθU, precμθU, rsTheta, if_neg (show n ≠ 0 by omega)]

/-- **Package (H4 identification)**: for `0 < u < π`, the drift numbers `ω^{(n)}_0`, `n ≥ 1`, of the precessing family
are `θ_n − μ_n`, where `Λ = e^{−iu} exp(−i Σ_{m≥1} θ_m ε^m)` (coefficientwise, `precLamU_coeff_all`) solves
`Λ² − ΛT + 1 = 0` and `m = u + Σ_{m ≥ 1} μ_m ε^m` solves `m² = u² − (6u/5)ε + ε²`, all exactly as formal series. -/
theorem prec_drift_allorders (hu : 0 < u) (hu' : u < π) :
    (∀ n, 1 ≤ n → nfDrift (fun p _ ↦ precμU u p) precA (Phi (precHU u)) 0 n = precθU u n - precμθU u n) ∧
    (∀ n, coeff n (precLamU u) = precω0 u * expCoeff (fun m ↦ coeff m (precΘU u)) n 0 0) ∧
    (∀ m, 1 ≤ m → coeff m (precΘU u) 0 0 = precθU u m) ∧
    precLamU u * precLamU u - precLamU u * precTU u + 1 = 0 ∧
    coeff 0 (precmU u) = (u : ℂ) ∧ (∀ k, 1 ≤ k → coeff k (precmU u) = precμθU u k) ∧
    (PowerSeries.C (3 * (u : ℂ) / 5) - X - precmU u) * (PowerSeries.C (-(3 * (u : ℂ) / 5)) + X - precmU u) -
      PowerSeries.C (4 * (u : ℂ) / 5) * PowerSeries.C (4 * (u : ℂ) / 5) = 0 :=
  ⟨nfDrift_precGap_all, precLamU_coeff_all, fun m hm ↦ by rw [precΘU_coeff hm]; simp [precθU],
    prec_quadratic_all hu hu', precmU_coeff0, fun k hk ↦ precmU_coeff hk, prec_untuned_quadratic_all hu⟩

/-! ### Uniqueness of the two formal roots

The two quadratics determine their solutions from the constant term. Hence any formal series in `ε` that solves
them with the same constant term, for instance the Taylor series of `e^{−iθ(ε)}`, `cos θ = cos u cos ε + (3/5) sin u sin ε`,
`θ(0) = u`, or of `E(ε) = √(u² − (6u/5)ε + ε²)`, `E(0) = u` (the series expanded by `prec_allorders.py`), coincides
with `precLamU` resp. `precmU`. -/

theorem quad_root_unique {L L' T : PowerSeries ℂ} (h : L * L - L * T + 1 = 0) (h' : L' * L' - L' * T + 1 = 0)
    (h0 : coeff 0 L' = coeff 0 L) (hsq : coeff 0 L * coeff 0 L ≠ 1) : L' = L := by
  have hf : (L' - L) * (L' + L - T) = 0 := by linear_combination h' - h
  rcases mul_eq_zero.1 hf with h1 | h1
  · exact sub_eq_zero.1 h1
  · exfalso
    have c := congrArg (coeff 0) h
    have c1 := congrArg (coeff 0) h1
    simp only [coeff_zero_eq_constantCoeff, map_add, map_sub, map_mul, map_one, map_zero] at c c1
    simp only [coeff_zero_eq_constantCoeff] at h0 hsq
    rw [h0] at c1
    apply hsq
    have hT : constantCoeff T = 2 * constantCoeff L := by linear_combination -c1
    rw [hT] at c
    linear_combination -c

theorem sq_root_unique {m m' Q : PowerSeries ℂ} (h : m * m = Q) (h' : m' * m' = Q)
    (h0 : coeff 0 m' = coeff 0 m) (hne : coeff 0 m ≠ 0) : m' = m := by
  have hf : (m' - m) * (m' + m) = 0 := by linear_combination h' - h
  rcases mul_eq_zero.1 hf with h1 | h1
  · exact sub_eq_zero.1 h1
  · exfalso
    have c1 := congrArg (coeff 0) h1
    simp only [map_add, map_zero] at c1
    rw [h0] at c1
    exact hne (by linear_combination c1 / 2)

theorem precLamU_coeff0 : coeff 0 (precLamU u) = precω0 u := by
  rw [precLamU_coeff_all, expCoeff_zero]; simp

/-- **The clock series is the unique root**: every formal series `L` with `L(0) = e^{−iu}` and `L² − L T + 1 = 0`
equals `precLamU`. -/
theorem precLamU_unique (hu : 0 < u) (hu' : u < π) {L : PowerSeries ℂ}
    (hL : L * L - L * precTU u + 1 = 0) (h0 : coeff 0 L = precω0 u) : L = precLamU u := by
  refine quad_root_unique (prec_quadratic_all hu hu') hL (by rw [h0, precLamU_coeff0]) ?_
  rw [precLamU_coeff0, precω0]
  intro h
  have hs : Complex.sin (u : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sin]; exact_mod_cast (Real.sin_pos_of_pos_of_lt_pi hu hu').ne'
  have hp : Complex.cos (u : ℂ) ^ 2 + Complex.sin (u : ℂ) ^ 2 = 1 := Complex.cos_sq_add_sin_sq _
  have hf : Complex.sin (u : ℂ) * (Complex.sin (u : ℂ) + I * Complex.cos (u : ℂ)) = 0 := by
    linear_combination (-1 / 2 : ℂ) * h + (1 / 2 : ℂ) * hp + ((Complex.sin (u : ℂ)) ^ 2 / 2) * Complex.I_sq
  have h2 : Complex.sin (u : ℂ) = -(I * Complex.cos (u : ℂ)) :=
    eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 hf).resolve_left hs)
  have : (1 : ℂ) = 0 := by
    rw [h2] at hp; linear_combination -hp + (Complex.cos (u : ℂ)) ^ 2 * Complex.I_sq
  exact one_ne_zero this

/-- **The flow series is the unique root**: every formal series `m` with `m(0) = u` and `m² = u² − (6u/5)ε + ε²`
(written as the vanishing determinant of `prec_untuned_quadratic_all`) equals `precmU`. -/
theorem precmU_unique (hu : 0 < u) {m : PowerSeries ℂ}
    (hm : (PowerSeries.C (3 * (u : ℂ) / 5) - X - m) * (PowerSeries.C (-(3 * (u : ℂ) / 5)) + X - m) -
      PowerSeries.C (4 * (u : ℂ) / 5) * PowerSeries.C (4 * (u : ℂ) / 5) = 0) (h0 : coeff 0 m = (u : ℂ)) :
    m = precmU u := by
  have key : ∀ n : PowerSeries ℂ, (PowerSeries.C (3 * (u : ℂ) / 5) - X - n) * (PowerSeries.C (-(3 * (u : ℂ) / 5)) + X - n) -
      PowerSeries.C (4 * (u : ℂ) / 5) * PowerSeries.C (4 * (u : ℂ) / 5) =
      n * n - ((PowerSeries.C (3 * (u : ℂ) / 5) - X) * (PowerSeries.C (3 * (u : ℂ) / 5) - X) +
        PowerSeries.C (4 * (u : ℂ) / 5) * PowerSeries.C (4 * (u : ℂ) / 5)) := fun n ↦ by
    simp only [map_neg]; ring
  refine sq_root_unique (Q := (PowerSeries.C (3 * (u : ℂ) / 5) - X) * (PowerSeries.C (3 * (u : ℂ) / 5) - X) +
      PowerSeries.C (4 * (u : ℂ) / 5) * PowerSeries.C (4 * (u : ℂ) / 5))
    (sub_eq_zero.1 ((key _).symm.trans (prec_untuned_quadratic_all hu)))
    (sub_eq_zero.1 ((key _).symm.trans hm)) (by rw [h0, precmU_coeff0]) ?_
  rw [precmU_coeff0]; exact_mod_cast hu.ne'

end RoundedClocksExt
