/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDriftOddPrec

/-!
# The order-three drift of the precessing family with a symbolic gap

`AllOrdersDriftOddPrec` evaluates `ω^{(3)}_0` for the precessing family at `u = π/2`. Here `u ∈ (0, π)` is kept
symbolic: `H_u(s) = W(s) (u N) W(s)⋆`, eigenvalues `±u`, gap `2u`, `cos a = 3/5`. Result (`nfDrift_three_precGap`):

  `ω^{(3)}_0 = (24 − 16 sin²u)/(125 sin²u) − 24/(125 u²) = (48/125)(cot²u/2 + 1/6 − 1/(2u²))`,

the formula of normalform.tex prop:oddprec with `c(1 − c²) = 48/125`. This is the first Lean step of the gap
refutation prop:gapneeded3 (the drift is of size `1/u` after the reparametrization `φ = u^{−1/3}Ψ`).
Same route as the `u = π/2` file; the eigenvalue equations are solved with the relations `I² = −1` and
`cos²u + sin²u = 1` (`prec_thetaGap`, `prec_muGap`).
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real Matrix PowerSeries
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

local notation "𝕄₂" => Matrix (Fin 2) (Fin 2) ℂ

variable (u : ℝ)

/-- `G₀ = u N`. -/
def precGU : 𝕄₂ := ((u : ℝ) : ℂ) • precN

/-- The eigenvalues `±u`. -/
def precμU : Fin 2 → ℝ := ![u, -u]

def precDmU : 𝕄₂ := diagonal fun p ↦ ((precμU u p : ℝ) : ℂ)

/-- `e^{−iu}` and `e^{iu}`. -/
def precω0 : ℂ := Complex.cos u - I * Complex.sin u
def precω1 : ℂ := Complex.cos u + I * Complex.sin u

/-- `e^{−iG₀}`. -/
def precEU : 𝕄₂ := Complex.cos u • (1 : 𝕄₂) - (I * Complex.sin u) • precN

variable {u}

theorem precμU_inj (hu : 0 < u) : Function.Injective (precμU u) := by
  intro p q h
  fin_cases p <;> fin_cases q <;> simp [precμU] at h ⊢ <;> linarith

theorem precV_diagU : precV * diagonal (fun p ↦ ((precμU u p : ℝ) : ℂ)) = precGU u * precV := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [precV, precGU, precN, precμU, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem precGU_eq : precGU u = precV * diagonal (fun p ↦ ((precμU u p : ℝ) : ℂ)) * star precV := by
  rw [precV_diagU, Matrix.mul_assoc, precV_unitary.2, Matrix.mul_one]

theorem precGU_isUnit (hu : 0 < u) (hu' : u < π) : IsUnit (cellAvgL (precGU u)) := by
  refine isUnit_cellAvgL precV_unitary.1 precV_unitary.2 precGU_eq fun p q ↦ ?_
  fin_cases p <;> fin_cases q <;> simp [precμU] <;> (try rw [abs_lt]) <;> (try constructor) <;> linarith

theorem precDmU_eq : precDmU u = ((u : ℝ) : ℂ) • precσ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [precDmU, precσ, precμU]

theorem evol_smul_inv {N : 𝕄₂} (hN : N.IsHermitian) (hNN : N * N = 1) :
    evol (((u : ℝ) : ℂ) • N) 1 = Complex.cos u • (1 : 𝕄₂) - (I * Complex.sin u) • N := by
  rw [Complex.coe_smul, evol_real_smul, mul_one, UnitaryProducts.PaperProof.Spin.evol_involution hN hNN,
    Complex.ofReal_cos, Complex.ofReal_sin]

theorem evol_precGU_one : evol (precGU u) 1 = precEU u := evol_smul_inv precN_herm precN_sq

theorem evol_precDmU_one : evol (precDmU u) 1 = Complex.cos u • (1 : 𝕄₂) - (I * Complex.sin u) • precσ := by
  rw [precDmU_eq]; exact evol_smul_inv precσ_herm precσ_sq

theorem precEU_00 : precEU u 0 0 = Complex.cos u - I * Complex.sin u * (3 / 5) := by
  simp [precEU, precN]
theorem precEU_11 : precEU u 1 1 = Complex.cos u + I * Complex.sin u * (3 / 5) := by
  simp [precEU, precN]; ring
theorem precEU_01 : precEU u 0 1 = -(I * Complex.sin u * (4 / 5)) := by
  simp [precEU, precN]
theorem precEU_10 : precEU u 1 0 = -(I * Complex.sin u * (4 / 5)) := by
  simp [precEU, precN]

theorem cos_sq_add_sin_sqU : Complex.cos (u : ℂ) ^ 2 + Complex.sin (u : ℂ) ^ 2 = 1 := Complex.cos_sq_add_sin_sq _

variable (u)

def precCU : ℕ → 𝕄₂ := frameData precV (diagonal precZ) (rotGs precZ (precGU u))
def precBU : PowerSeries 𝕄₂ := mk fun k ↦ precV * rsY (precμU u) (precCU u) k
def precΘU : PowerSeries 𝕄₂ := mk fun n ↦ if n = 0 then 0 else diagonal (rsTheta (precμU u) (precCU u) n)

variable {u}

/-- **The cell identity of the precessing family, symbolic gap.** -/
theorem prec_cellU (hu : 0 < u) (hu' : u < π) :
    wSer precZ (1 / 2) * precBU u * PowerSeries.C (evol (precDmU u) 1) * sSer (precΘU u) (1 / 2) =
    PowerSeries.C (evol (precGU u) 1) * wSer precZ (-1 / 2) * precBU u := by
  have hΘ0 : coeff 0 (precΘU u) = 0 := by simp [precΘU]
  have hΘD : ∀ n, Commute (coeff n (precΘU u)) (precDmU u) := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [precΘU]
    · simp only [precΘU, coeff_mk, if_neg hn.ne', precDmU]
      unfold Commute SemiconjBy
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1; funext p; ring
  have hD : precV * diagonal (fun p ↦ ((precμU u p : ℝ) : ℂ)) = rotGs precZ (precGU u) 0 * precV := by
    rw [show rotGs precZ (precGU u) 0 = precGU u by simp [rotGs]]; exact precV_diagU
  have h := precess_cell_identity precZ_star (precGU_isUnit hu hu') hΘ0 hΘD
    (rs_eig_series (precμU_inj hu) precV_unitary.2 hD)
  rw [show (-1 / 2 + 1 / 2 : ℝ) = 0 by norm_num, evol_zero, map_one, mul_one, sSer_start, mul_one,
    show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num] at h
  have h2 := congrArg (fun Y ↦ PowerSeries.C (evol (precGU u) (1 / 2)) * Y) h
  simp only at h2
  have e1 : PowerSeries.C (evol (precGU u) (1 / 2)) * PowerSeries.C (evol (precGU u) (-(1 / 2))) = 1 := by
    rw [← map_mul, evol_mul_evol_neg, map_one]
  have e2 : PowerSeries.C (evol (precGU u) (1 / 2)) * PowerSeries.C (evol (precGU u) (-(-1 / 2))) =
      PowerSeries.C (evol (precGU u) 1) := by
    rw [← map_mul, ← evol_add]; norm_num
  calc wSer precZ (1 / 2) * precBU u * PowerSeries.C (evol (precDmU u) 1) * sSer (precΘU u) (1 / 2)
      = (PowerSeries.C (evol (precGU u) (1 / 2)) * PowerSeries.C (evol (precGU u) (-(1 / 2)))) * wSer precZ (1 / 2) *
          precBU u * PowerSeries.C (evol (precDmU u) 1) * sSer (precΘU u) (1 / 2) := by rw [e1, one_mul]
    _ = PowerSeries.C (evol (precGU u) (1 / 2)) * (PowerSeries.C (evol (precGU u) (-(1 / 2))) * wSer precZ (1 / 2) *
          precBU u * PowerSeries.C (evol (precDmU u) 1) * sSer (precΘU u) (1 / 2)) := by simp only [mul_assoc]
    _ = PowerSeries.C (evol (precGU u) (1 / 2)) * (PowerSeries.C (evol (precGU u) (-(-1 / 2))) * wSer precZ (-1 / 2) *
          precBU u) := h2
    _ = PowerSeries.C (evol (precGU u) 1) * wSer precZ (-1 / 2) * precBU u := by
          rw [← e2]; simp only [mul_assoc]

variable (u)

def precSU : PowerSeries 𝕄₂ := sSer (precΘU u) (1 / 2)
def precLamU : PowerSeries ℂ := PowerSeries.C (precω0 u) * ent (precSU u) 0 0
def precTU : PowerSeries ℂ := PowerSeries.C (precEU u 0 0) * eSer I + PowerSeries.C (precEU u 1 1) * eSer (-I)
/-- The tuned eigenvalue corrections `θ_k`. -/
def precθU (k : ℕ) : ℂ := rsTheta (precμU u) (precCU u) k 0

variable {u}

theorem precΘU_coeff {k : ℕ} (hk : 1 ≤ k) : coeff k (precΘU u) = diagonal (rsTheta (precμU u) (precCU u) k) := by
  simp [precΘU, show k ≠ 0 by omega]

theorem precSU_coeff {n : ℕ} (hn : n ≤ 3) : coeff n (precSU u) = sHat (precΘU u) n (1 / 2) :=
  sSer_coeff_le_three (by simp [precΘU]) hn (1 / 2)

theorem precSU_10 : Agree 4 (ent (precSU u) 1 0) 0 := by
  intro n hn
  simp only [ent, coeff_mk, map_zero]
  rw [precSU_coeff (by omega)]
  interval_cases n <;> simp [sHat, precΘU_coeff, diagonal_mul_diagonal]

theorem prec_entLU (i : Fin 2) :
    ent (wSer precZ (1 / 2) * precBU u * PowerSeries.C (evol (precDmU u) 1) * precSU u) i 0 =
      precα i * ent (precBU u) i 0 * precLamU u +
        precα i * ent (precBU u) i 1 * (PowerSeries.C (precω1 u) * ent (precSU u) 1 0) := by
  rw [evol_precDmU_one]
  fin_cases i <;> simp only [ent_mul, Fin.sum_univ_two, ent_wSer, ent_C] <;>
    simp [precσ, precα, precLamU, precω0, precω1, Matrix.smul_apply] <;> ring

theorem prec_entRU (i : Fin 2) :
    ent (PowerSeries.C (evol (precGU u) 1) * wSer precZ (-1 / 2) * precBU u) i 0 =
      PowerSeries.C (precEU u i 0) * precβ 0 * ent (precBU u) 0 0 +
        PowerSeries.C (precEU u i 1) * precβ 1 * ent (precBU u) 1 0 := by
  rw [evol_precGU_one]
  fin_cases i <;> simp only [ent_mul, Fin.sum_univ_two, ent_wSer, ent_C] <;>
    simp [precβ] <;> ring

theorem prec_kernel0U (hu : 0 < u) (hu' : u < π) :
    Agree 4 ((PowerSeries.C (precEU u 0 0) * precβ 0 - precα 0 * precLamU u) * ent (precBU u) 0 0 +
      (PowerSeries.C (precEU u 0 1) * precβ 1) * ent (precBU u) 1 0) 0 := by
  have h := ent_congr (prec_cellU hu hu') 0 0
  rw [show sSer (precΘU u) (1 / 2) = precSU u from rfl, prec_entLU, prec_entRU] at h
  have hS := (precSU_10 (u := u)).mul_left (precα 0 * ent (precBU u) 0 1 * PowerSeries.C (precω1 u))
  have e : (PowerSeries.C (precEU u 0 0) * precβ 0 - precα 0 * precLamU u) * ent (precBU u) 0 0 +
      (PowerSeries.C (precEU u 0 1) * precβ 1) * ent (precBU u) 1 0 =
      precα 0 * ent (precBU u) 0 1 * PowerSeries.C (precω1 u) * ent (precSU u) 1 0 := by
    linear_combination -h
  rw [e]
  intro n hn
  have := hS n hn
  simp only [mul_zero, map_zero] at this
  simpa using this

theorem prec_kernel1U (hu : 0 < u) (hu' : u < π) :
    Agree 4 ((PowerSeries.C (precEU u 1 0) * precβ 0) * ent (precBU u) 0 0 +
      (PowerSeries.C (precEU u 1 1) * precβ 1 - precα 1 * precLamU u) * ent (precBU u) 1 0) 0 := by
  have h := ent_congr (prec_cellU hu hu') 1 0
  rw [show sSer (precΘU u) (1 / 2) = precSU u from rfl, prec_entLU, prec_entRU] at h
  have hS := (precSU_10 (u := u)).mul_left (precα 1 * ent (precBU u) 1 1 * PowerSeries.C (precω1 u))
  have e : (PowerSeries.C (precEU u 1 0) * precβ 0) * ent (precBU u) 0 0 +
      (PowerSeries.C (precEU u 1 1) * precβ 1 - precα 1 * precLamU u) * ent (precBU u) 1 0 =
      precα 1 * ent (precBU u) 1 1 * PowerSeries.C (precω1 u) * ent (precSU u) 1 0 := by
    linear_combination -h
  rw [e]
  intro n hn
  have := hS n hn
  simp only [mul_zero, map_zero] at this
  simpa using this

/-- **The eigenvalue equation mod `ε⁴`, symbolic gap**: `λ² − λT + 1 ≡ 0`. -/
theorem prec_quadraticU (hu : 0 < u) (hu' : u < π) :
    Agree 4 (precLamU u * precLamU u - precLamU u * precTU u + 1) 0 := by
  have hb : coeff 0 (ent (precBU u) 0 0) ≠ 0 := by
    simp [ent, precBU, rsY, precV]
  have hd := det2_agree_zero hb (prec_kernel0U hu hu') (prec_kernel1U hu hu')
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
  have key : (PowerSeries.C (precEU u 0 0) * precβ 0 - precα 0 * precLamU u) *
        (PowerSeries.C (precEU u 1 1) * precβ 1 - precα 1 * precLamU u) -
      PowerSeries.C (precEU u 0 1) * precβ 1 * (PowerSeries.C (precEU u 1 0) * precβ 0) =
      precLamU u * precLamU u - precLamU u * precTU u + 1 := by
    have e : (PowerSeries.C (precEU u 0 0) * precβ 0 - precα 0 * precLamU u) *
          (PowerSeries.C (precEU u 1 1) * precβ 1 - precα 1 * precLamU u) -
        PowerSeries.C (precEU u 0 1) * precβ 1 * (PowerSeries.C (precEU u 1 0) * precβ 0) =
        (precα 0 * precα 1) * precLamU u * precLamU u -
          precLamU u * (PowerSeries.C (precEU u 0 0) * (precβ 0 * precα 1) +
            PowerSeries.C (precEU u 1 1) * (precβ 1 * precα 0)) +
          (precβ 0 * precβ 1) * PowerSeries.C (precEU u 0 0 * precEU u 1 1 - precEU u 0 1 * precEU u 1 0) := by
      simp only [map_sub, map_mul]; ring
    rw [e, hαα, hββ, hβα, hβα', hE, map_one, precTU]; ring
  rw [key] at hd
  exact hd

theorem precLamU_coeff {n : ℕ} (hn : n ≤ 3) : coeff n (precLamU u) = precω0 u * (sHat (precΘU u) n (1 / 2)) 0 0 := by
  rw [precLamU, coeff_C_mul]
  simp only [ent, coeff_mk]
  rw [precSU_coeff hn]

theorem precLamU0 : coeff 0 (precLamU u) = precω0 u := by rw [precLamU_coeff (by norm_num)]; simp [sHat]
theorem precLamU1 : coeff 1 (precLamU u) = precω0 u * ((-I) * precθU u 1) := by
  rw [precLamU_coeff (by norm_num)]
  simp only [sHat, precΘU_coeff (k := 1) (by norm_num), precΘU_coeff (k := 2) (by norm_num),
    precΘU_coeff (k := 3) (by norm_num), diagonal_mul_diagonal, Matrix.add_apply, Matrix.smul_apply, diagonal_apply_eq,
    smul_eq_mul, precθU]
  push_cast; ring
theorem precLamU2 : coeff 2 (precLamU u) =
    precω0 u * ((-I) * precθU u 2 + ((-I) ^ 2 / 2) * (precθU u 1 * precθU u 1)) := by
  rw [precLamU_coeff (by norm_num)]
  simp only [sHat, precΘU_coeff (k := 1) (by norm_num), precΘU_coeff (k := 2) (by norm_num),
    precΘU_coeff (k := 3) (by norm_num), diagonal_mul_diagonal, Matrix.add_apply, Matrix.smul_apply, diagonal_apply_eq,
    smul_eq_mul, precθU]
  push_cast; ring
theorem precLamU3 : coeff 3 (precLamU u) = precω0 u * ((-I) * precθU u 3 +
    ((-I) ^ 2 / 2) * (precθU u 1 * precθU u 2 + precθU u 2 * precθU u 1) +
    ((-I) ^ 3 / 6) * (precθU u 1 * precθU u 1 * precθU u 1)) := by
  rw [precLamU_coeff (by norm_num)]
  simp only [sHat, precΘU_coeff (k := 1) (by norm_num), precΘU_coeff (k := 2) (by norm_num),
    precΘU_coeff (k := 3) (by norm_num), diagonal_mul_diagonal, Matrix.add_apply, Matrix.smul_apply, diagonal_apply_eq,
    smul_eq_mul, precθU]
  push_cast; ring

theorem precTU_coeff (n : ℕ) :
    coeff n (precTU u) = precEU u 0 0 * (I ^ n / (n.factorial : ℂ)) + precEU u 1 1 * ((-I) ^ n / (n.factorial : ℂ)) := by
  rw [precTU, map_add, coeff_C_mul, coeff_C_mul, eSer, eSer, coeff_mk, coeff_mk]

theorem precTU0 : coeff 0 (precTU u) = (Complex.cos u - I * Complex.sin u * (3 / 5)) * I ^ 0 / 1 +
    (Complex.cos u + I * Complex.sin u * (3 / 5)) * (-I) ^ 0 / 1 := by
  rw [precTU_coeff, precEU_00, precEU_11]; simp
theorem precTU1 : coeff 1 (precTU u) = (Complex.cos u - I * Complex.sin u * (3 / 5)) * I ^ 1 / 1 +
    (Complex.cos u + I * Complex.sin u * (3 / 5)) * (-I) ^ 1 / 1 := by
  rw [precTU_coeff, precEU_00, precEU_11]; simp [Nat.factorial]
theorem precTU2 : coeff 2 (precTU u) = (Complex.cos u - I * Complex.sin u * (3 / 5)) * I ^ 2 / 2 +
    (Complex.cos u + I * Complex.sin u * (3 / 5)) * (-I) ^ 2 / 2 := by
  rw [precTU_coeff, precEU_00, precEU_11]
  have : ((Nat.factorial 2 : ℕ) : ℂ) = 2 := by norm_num [Nat.factorial]
  rw [this]; ring
theorem precTU3 : coeff 3 (precTU u) = (Complex.cos u - I * Complex.sin u * (3 / 5)) * I ^ 3 / 6 +
    (Complex.cos u + I * Complex.sin u * (3 / 5)) * (-I) ^ 3 / 6 := by
  rw [precTU_coeff, precEU_00, precEU_11]
  have : ((Nat.factorial 3 : ℕ) : ℂ) = 6 := by norm_num [Nat.factorial]
  rw [this]; ring

theorem coeff_one_pos {n : ℕ} (hn : n ≠ 0) : coeff n (1 : PowerSeries ℂ) = 0 := by
  rw [coeff_one, if_neg hn]

theorem precω0_ne : precω0 u ≠ 0 := by
  intro h
  have : precω0 u * precω1 u = 1 := by
    simp only [precω0, precω1]
    linear_combination cos_sq_add_sin_sqU - (Complex.sin (u : ℂ)) ^ 2 * Complex.I_sq
  rw [h, zero_mul] at this; exact zero_ne_one this

theorem csin_ne (hu : 0 < u) (hu' : u < π) : Complex.sin (u : ℂ) ≠ 0 := by
  rw [← Complex.ofReal_sin]; exact Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hu hu').ne'

/-- **The tuned eigenvalue to order 3, symbolic gap**: `θ₁ = −3/5`, `sin u θ₂ = (8/25) cos u`,
`125 sin²u θ₃ = 24 − 16 sin²u`. -/
theorem prec_thetaGap (hu : 0 < u) (hu' : u < π) :
    precθU u 1 = -3 / 5 ∧ Complex.sin (u : ℂ) * precθU u 2 = 8 / 25 * Complex.cos (u : ℂ) ∧
      125 * Complex.sin (u : ℂ) ^ 2 * precθU u 3 = 24 - 16 * Complex.sin (u : ℂ) ^ 2 := by
  have q := prec_quadraticU hu hu'
  have hI : I ^ 2 = -1 := Complex.I_sq
  have hp := cos_sq_add_sin_sqU (u := u)
  have hω := precω0_ne (u := u)
  have hs := csin_ne hu hu'
  have e1 := q 1 (by norm_num)
  have e2 := q 2 (by norm_num)
  have e3 := q 3 (by norm_num)
  simp only [map_add, map_sub, map_zero, coeff_mul_one', coeff_mul_two', coeff_mul_three',
    coeff_one_pos one_ne_zero, coeff_one_pos two_ne_zero, coeff_one_pos three_ne_zero,
    precLamU0, precLamU1, precLamU2, precLamU3, precTU0, precTU1, precTU2, precTU3, precω0] at e1 e2 e3
  set t1 := precθU u 1
  set t2 := precθU u 2
  set t3 := precθU u 3
  set co := Complex.cos (u : ℂ)
  set si := Complex.sin (u : ℂ)
  have k1 : (co - I * si) * si * (t1 + 3 / 5) = 0 := by
    linear_combination (-1 / 2 : ℂ) * e1 + (-si * (5 * t1 + 3) * (I * si - co) / 5) * hI
  have h1 : t1 = -3 / 5 := by
    have := (mul_eq_zero.mp k1).resolve_left (mul_ne_zero (by simpa [precω0] using hω) hs)
    linear_combination this
  have k2 : (co - I * si) * (si * t2 - 8 / 25 * co) = 0 := by
    linear_combination (-1 / 2 : ℂ) * e2 + (I ^ 2 * (I * si - co) * (10 * I * si * t1 - 5 * co * t1 + 3 * co) / 10) * h1 +
      (-(-8 * co + 25 * si * t2) * (I * si - co) / 25) * hI
  have h2 : si * t2 = 8 / 25 * co := by
    have := (mul_eq_zero.mp k2).resolve_left (by simpa [precω0] using hω)
    linear_combination this
  have k3 : (co - I * si) * (125 * si ^ 2 * t3 + 16 * si ^ 2 - 24) = 0 := by
    linear_combination (-125 / 2 * si) * e3 +
      (-5 * I ^ 2 * si * (I * si - co) * (100 * I ^ 2 * si * t1 ^ 2 - 15 * I ^ 2 * si * t1 + 9 * I ^ 2 * si -
        75 * I * co * t1 ^ 2 + 45 * I * co * t1 + 48 * I * co - 300 * I * si * t2 + 150 * co * t2) / 6) * h1 +
      (-75 * I ^ 2 * (I * si - co) ^ 2) * h2 +
      (-(I * si - co) * (8 * I ^ 2 * si ^ 2 - 24 * co ^ 2 + 125 * si ^ 2 * t3 - 8 * si ^ 2)) * hI +
      (-24 * (I * si - co)) * hp
  have h3 : 125 * si ^ 2 * t3 = 24 - 16 * si ^ 2 := by
    have := (mul_eq_zero.mp k3).resolve_left (by simpa [precω0] using hω)
    linear_combination this
  exact ⟨h1, h2, h3⟩

/-! ## The untuned eigenvalue -/

variable (u)

def precGs0U (n : ℕ) : 𝕄₂ := if n = 0 then precGU u else 0
def precC0U : ℕ → 𝕄₂ := frameData precV (diagonal precZ) (precGs0U u)
def precB0U : PowerSeries 𝕄₂ := mk fun k ↦ precV * rsY (precμU u) (precC0U u) k
def precΘ0U : PowerSeries 𝕄₂ := mk fun n ↦ if n = 0 then 0 else diagonal (rsTheta (precμU u) (precC0U u) n)
def precmU : PowerSeries ℂ := ent (PowerSeries.C (precDmU u) + precΘ0U u) 0 0
def precμθU (k : ℕ) : ℂ := rsTheta (precμU u) (precC0U u) k 0

variable {u}

theorem ent_untunedU (i k : Fin 2) :
    ent (mk (precGs0U u) - X * PowerSeries.C (I • diagonal precZ)) i k =
      PowerSeries.C (precGU u i k) - X * PowerSeries.C ((I • diagonal precZ) i k) := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [ent, coeff_mk, map_sub, Matrix.sub_apply, precGs0U, coeff_C]
  rcases n with _ | n
  · simp
  · rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_C, coeff_C]
    split_ifs <;> simp

theorem ent_untuned_diag10U : ent (PowerSeries.C (precDmU u) + precΘ0U u) 1 0 = 0 := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [ent, coeff_mk, map_add, coeff_C, precΘ0U, Matrix.add_apply, map_zero]
  split_ifs <;> simp [precDmU]

theorem prec_untuned_eigU (hu : 0 < u) (i : Fin 2) :
    ent (mk (precGs0U u) - X * PowerSeries.C (I • diagonal precZ)) i 0 * ent (precB0U u) 0 0 +
        ent (mk (precGs0U u) - X * PowerSeries.C (I • diagonal precZ)) i 1 * ent (precB0U u) 1 0 =
      ent (precB0U u) i 0 * precmU u := by
  have hD : precV * diagonal (fun p ↦ ((precμU u p : ℝ) : ℂ)) = precGs0U u 0 * precV := by
    rw [show precGs0U u 0 = precGU u by simp [precGs0U]]; exact precV_diagU
  have h := ent_congr (rs_eig_series (Zm := diagonal precZ) (precμU_inj hu) precV_unitary.2 hD) i 0
  rw [ent_mul, ent_mul, Fin.sum_univ_two, Fin.sum_univ_two] at h
  have h' : ent (mk (precGs0U u) - X * PowerSeries.C (I • diagonal precZ)) i 0 * ent (precB0U u) 0 0 +
        ent (mk (precGs0U u) - X * PowerSeries.C (I • diagonal precZ)) i 1 * ent (precB0U u) 1 0 =
      ent (precB0U u) i 0 * precmU u + ent (precB0U u) i 1 * ent (PowerSeries.C (precDmU u) + precΘ0U u) 1 0 := h
  rw [h', ent_untuned_diag10U, mul_zero, add_zero]

/-- **The untuned eigenvalue mod `ε⁴`, symbolic gap**: `m² = u² − (6u/5)ε + ε²`. -/
theorem prec_untuned_quadraticU (hu : 0 < u) :
    Agree 4 ((PowerSeries.C (3 * (u : ℂ) / 5) - X - precmU u) * (PowerSeries.C (-(3 * (u : ℂ) / 5)) + X - precmU u) -
      PowerSeries.C (4 * (u : ℂ) / 5) * PowerSeries.C (4 * (u : ℂ) / 5)) 0 := by
  have hb : coeff 0 (ent (precB0U u) 0 0) ≠ 0 := by simp [ent, precB0U, rsY, precV]
  have e0 := prec_untuned_eigU hu 0
  have e1 := prec_untuned_eigU hu 1
  simp only [ent_untunedU] at e0 e1
  have h0 : Agree 4 ((PowerSeries.C (3 * (u : ℂ) / 5) - X - precmU u) * ent (precB0U u) 0 0 +
      PowerSeries.C (4 * (u : ℂ) / 5) * ent (precB0U u) 1 0) 0 := by
    have : (PowerSeries.C (3 * (u : ℂ) / 5) - X - precmU u) * ent (precB0U u) 0 0 +
        PowerSeries.C (4 * (u : ℂ) / 5) * ent (precB0U u) 1 0 = 0 := by
      have g00 : precGU u 0 0 = 3 * (u : ℂ) / 5 := by simp [precGU, precN]; ring
      have g01 : precGU u 0 1 = 4 * (u : ℂ) / 5 := by simp [precGU, precN]; ring
      simp [g00, g01, precZ] at e0
      linear_combination e0
    rw [this]; exact Agree.refl _ _
  have h1 : Agree 4 (PowerSeries.C (4 * (u : ℂ) / 5) * ent (precB0U u) 0 0 +
      (PowerSeries.C (-(3 * (u : ℂ) / 5)) + X - precmU u) * ent (precB0U u) 1 0) 0 := by
    have : PowerSeries.C (4 * (u : ℂ) / 5) * ent (precB0U u) 0 0 +
        (PowerSeries.C (-(3 * (u : ℂ) / 5)) + X - precmU u) * ent (precB0U u) 1 0 = 0 := by
      have g10 : precGU u 1 0 = 4 * (u : ℂ) / 5 := by simp [precGU, precN]; ring
      have g11 : precGU u 1 1 = -(3 * (u : ℂ) / 5) := by simp [precGU, precN]; ring
      simp [g10, g11, precZ] at e1
      rw [map_neg]
      linear_combination e1
    rw [this]; exact Agree.refl _ _
  exact det2_agree_zero hb h0 h1

theorem precmU_coeff0 : coeff 0 (precmU u) = (u : ℂ) := by
  simp [precmU, ent, precΘ0U, coeff_C, precDmU, precμU]

theorem precmU_coeff {k : ℕ} (hk : 1 ≤ k) : coeff k (precmU u) = precμθU u k := by
  simp [precmU, ent, precΘ0U, coeff_C, show k ≠ 0 by omega, precμθU]

/-- **The untuned eigenvalue to order 3, symbolic gap**: `μ₁ = −3/5`, `u μ₂ = 8/25`, `u² μ₃ = 24/125`. -/
theorem prec_muGap (hu : 0 < u) :
    precμθU u 1 = -3 / 5 ∧ (u : ℂ) * precμθU u 2 = 8 / 25 ∧ (u : ℂ) ^ 2 * precμθU u 3 = 24 / 125 := by
  have q := prec_untuned_quadraticU hu
  have e1 := q 1 (by norm_num)
  have e2 := q 2 (by norm_num)
  have e3 := q 3 (by norm_num)
  simp only [map_add, map_sub, map_neg, map_zero, coeff_C, coeff_X, coeff_mul_one', coeff_mul_two',
    coeff_mul_three', precmU_coeff0, precmU_coeff (show 1 ≤ 1 by norm_num), precmU_coeff (show 1 ≤ 2 by norm_num),
    precmU_coeff (show 1 ≤ 3 by norm_num)] at e1 e2 e3
  norm_num at e1 e2 e3
  set m1 := precμθU u 1
  set m2 := precμθU u 2
  set m3 := precμθU u 3
  have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have h1 : m1 = -3 / 5 := by
    have : (u : ℂ) * (m1 + 3 / 5) = 0 := by linear_combination e1 / 2
    have := (mul_eq_zero.mp this).resolve_left hu0
    linear_combination this
  have h2 : (u : ℂ) * m2 = 8 / 25 := by linear_combination e2 / 2 - (m1 - 3 / 5) / 2 * h1
  have h3 : (u : ℂ) ^ 2 * m3 = 24 / 125 := by
    linear_combination (u : ℂ) / 2 * e3 - m1 * h2 - 8 / 25 * h1
  exact ⟨h1, h2, h3⟩

/-! ## The drift number -/

variable (u)

/-- The precessing family at constant rate with eigenvalues `±u`. -/
def precHU : ℝ → 𝕄₂ := rotC precZ (precGU u)

variable {u}

/-- **The drift number `ω^{(3)}_0` of the precessing family with symbolic gap `2u`, `0 < u < π`**
(corrections of Definition 1, frame `A = W V₀`):
`ω^{(3)}_0 = (24 − 16 sin²u)/(125 sin²u) − 24/(125 u²)`. -/
theorem nfDrift_three_precGap (hu : 0 < u) (hu' : u < π) :
    nfDrift (fun p _ ↦ precμU u p) precA (Phi (precHU u)) 0 3 =
      (24 - 16 * Complex.sin (u : ℂ) ^ 2) / (125 * Complex.sin (u : ℂ) ^ 2) - 24 / (125 * (u : ℂ) ^ 2) := by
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
    (fun _ _ _ ↦ rfl) (fun _ ↦ rfl) (fun s ↦ (rotWm_unitary precZ_star s).1) hZW hA' hΦ 0 3]
  have hC : ∀ n, 1 ≤ n → (star precV * Phi (precHU u) n 0 * precV -
      (if n = 1 then I • (star precV * diagonal precZ * precV) else 0)) = precCU u n := fun n hn ↦ by
    simp only [precCU, frameData, rotGs, show n ≠ 0 by omega, if_false, precHU, Matrix.mul_sub, Matrix.sub_mul]
    split_ifs <;> simp [Matrix.mul_smul, Matrix.smul_mul]
  have hC0 : ∀ n, 1 ≤ n → (star precV * (0 : 𝕄₂) * precV -
      (if n = 1 then I • (star precV * diagonal precZ * precV) else 0)) = precC0U u n := fun n hn ↦ by
    simp only [precC0U, frameData, precGs0U, show n ≠ 0 by omega, if_false, Matrix.mul_sub, Matrix.sub_mul]
    split_ifs <;> simp [Matrix.mul_smul, Matrix.smul_mul]
  rw [rsRes_congr (precμU u) hC 3, rsRes_congr (precμU u) hC0 3]
  have ht := (prec_thetaGap hu hu').2.2
  have hm := (prec_muGap hu).2.2
  simp only [precθU, precμθU, rsTheta, show (3 : ℕ) ≠ 0 by norm_num, if_false] at ht hm
  have hs := csin_ne hu hu'
  have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have ht' : rsRes (precμU u) (precCU u) 3 0 0 = (24 - 16 * Complex.sin (u : ℂ) ^ 2) / (125 * Complex.sin (u : ℂ) ^ 2) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hs))]
    linear_combination ht
  have hm' : rsRes (precμU u) (precC0U u) 3 0 0 = 24 / (125 * (u : ℂ) ^ 2) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu0))]
    linear_combination 125 * hm
  rw [ht', hm']

end RoundedClocksExt
