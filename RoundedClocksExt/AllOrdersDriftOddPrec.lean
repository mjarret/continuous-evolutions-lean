/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDriftDet
public import UnitaryProducts.PaperProof.PrecessingSpin

/-!
# F3 in Lean: an odd drift number that does not vanish

The precessing family of normalform.tex prop:oddprec at constant rate, `u = π/2`, `cos a = 3/5`, `sin a = 4/5`:
`H(s) = W(s) G₀ W(s)⋆`, `G₀ = (π/2) N`, `N = [[3/5, 4/5], [4/5, −3/5]]`, `W(s) = diag(e^{−is}, e^{is})`. In the frame
`A(s) = W(s)V₀`, `V₀ = 5^{−1/2}[[2, −1], [1, 2]]`, with the corrections of Definition 1 (`Phi`):

  `ω^{(3)}_0 = 8/125 − 96/(125π²) ≠ 0`   (`nfDrift_three_prec`, `nfDrift_three_prec_ne_zero`).

Route (normalform.tex "Step (i) without logarithms"): the cell identity of Definition 1 (`precess_cell_identity`) and
the Rayleigh–Schrödinger eigenvectors (`rs_eig_series`) give `(E − λ)b ≡ 0 mod ε⁴` for the first column `b` and
`λ = e^{−iμ₀}σ(1/2)_{00}`; the `2 × 2` determinant gives `λ² − λT + 1 ≡ 0`, `T = (6/5) sin ε`, hence `θ₁, θ₂, θ₃`.
The untuned eigenvalue satisfies `μ² = π²/4 − (3π/5)ε + ε²`. No numerics: `π² < 12` from `π < 3.15`.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real Matrix PowerSeries
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

local notation "𝕄₂" => Matrix (Fin 2) (Fin 2) ℂ

/-- `N = cos a σ_z + sin a σ_x` with `cos a = 3/5`. -/
def precN : 𝕄₂ := !![3 / 5, 4 / 5; 4 / 5, -3 / 5]

/-- `G₀ = (π/2) N`. -/
def precG : 𝕄₂ := ((π / 2 : ℝ) : ℂ) • precN

/-- `W(s) = diag(e^{−is}, e^{is})`. -/
def precZ : Fin 2 → ℂ := ![-I, I]

/-- The eigenvalues `±π/2`. -/
def precμ : Fin 2 → ℝ := ![π / 2, -(π / 2)]

/-- The eigenframe of `N`. -/
def precV : 𝕄₂ := ((Real.sqrt 5 : ℝ) : ℂ)⁻¹ • !![2, -1; 1, 2]

theorem precZ_star : ∀ p, star (precZ p) = -precZ p := by
  intro p; fin_cases p <;> simp [precZ, Complex.star_def, Complex.conj_I]

theorem precμ_inj : Function.Injective precμ := by
  intro p q h
  fin_cases p <;> fin_cases q <;> simp_all [precμ] <;> linarith [Real.pi_pos]

theorem sqrt5_sq : ((Real.sqrt 5 : ℝ) : ℂ) * ((Real.sqrt 5 : ℝ) : ℂ) = 5 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem sqrt5_ne : ((Real.sqrt 5 : ℝ) : ℂ) ≠ 0 := by
  intro h; have := sqrt5_sq; rw [h, zero_mul] at this; norm_num at this

theorem star_precV : star precV = ((Real.sqrt 5 : ℝ) : ℂ)⁻¹ • !![2, 1; -1, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [precV, Matrix.star_apply, Complex.star_def, ← Complex.ofReal_inv, Complex.conj_ofReal]

theorem precV_unitary : star precV * precV = 1 ∧ precV * star precV = 1 := by
  rw [star_precV]
  have h5 := sqrt5_sq
  have hne := sqrt5_ne
  have h5' : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by rw [sq, h5]
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [precV, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring_nf <;> simp [h5'] <;> norm_num

theorem precV_diag : precV * diagonal (fun p ↦ ((precμ p : ℝ) : ℂ)) = precG * precV := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [precV, precG, precN, precμ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem precG_eq : precG = precV * diagonal (fun p ↦ ((precμ p : ℝ) : ℂ)) * star precV := by
  rw [precV_diag, Matrix.mul_assoc, precV_unitary.2, Matrix.mul_one]

theorem precG_isUnit : IsUnit (cellAvgL precG) := by
  refine isUnit_cellAvgL precV_unitary.1 precV_unitary.2 precG_eq fun p q ↦ ?_
  have hπ := Real.pi_pos
  fin_cases p <;> fin_cases q <;> simp [precμ] <;> (try rw [abs_lt]) <;> (try constructor) <;> linarith

/-- `σ_z`. -/
def precσ : 𝕄₂ := diagonal ![1, -1]

def precDm : 𝕄₂ := diagonal fun p ↦ ((precμ p : ℝ) : ℂ)

theorem precDm_eq : precDm = ((π / 2 : ℝ) : ℂ) • precσ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [precDm, precσ, precμ]

theorem evol_half_pi {N : 𝕄₂} (hN : N.IsHermitian) (hNN : N * N = 1) :
    evol (((π / 2 : ℝ) : ℂ) • N) 1 = (-I) • N := by
  rw [Complex.coe_smul, evol_real_smul, mul_one, UnitaryProducts.PaperProof.Spin.evol_involution hN hNN, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

theorem precN_herm : precN.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [precN, Matrix.conjTranspose_apply]

theorem precN_sq : precN * precN = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [precN, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem precσ_herm : precσ.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [precσ, Matrix.conjTranspose_apply]

theorem precσ_sq : precσ * precσ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [precσ, Matrix.mul_apply, Fin.sum_univ_two]

theorem evol_precG_one : evol precG 1 = (-I) • precN := evol_half_pi precN_herm precN_sq

theorem evol_precDm_one : evol precDm 1 = (-I) • precσ := by
  rw [precDm_eq]; exact evol_half_pi precσ_herm precσ_sq

/-- The frame data, formal eigenvectors and eigenvalue corrections of the precessing family. -/
def precC : ℕ → 𝕄₂ := frameData precV (diagonal precZ) (rotGs precZ precG)
def precB : PowerSeries 𝕄₂ := mk fun k ↦ precV * rsY precμ precC k
def precΘ : PowerSeries 𝕄₂ := mk fun n ↦ if n = 0 then 0 else diagonal (rsTheta precμ precC n)

theorem sSer_start (Θ : PowerSeries 𝕄₂) : sSer Θ (-1 / 2) = 1 := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [sSer, coeff_mk, coeff_one]
  split_ifs with h
  · subst h; exact dysonG_zero _ _
  · exact dysonG_start_eq_zero _ (by omega)

/-- **The cell identity of the precessing family**: `W(ε/2) B e^{−iD} σ(1/2) = e^{−iG₀} W(−ε/2) B`. -/
theorem prec_cell : wSer precZ (1 / 2) * precB * PowerSeries.C (evol precDm 1) * sSer precΘ (1 / 2) =
    PowerSeries.C (evol precG 1) * wSer precZ (-1 / 2) * precB := by
  have hΘ0 : coeff 0 precΘ = 0 := by simp [precΘ]
  have hΘD : ∀ n, Commute (coeff n precΘ) precDm := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [precΘ]
    · simp only [precΘ, coeff_mk, if_neg hn.ne', precDm]
      unfold Commute SemiconjBy
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1; funext p; ring
  have hD : precV * diagonal (fun p ↦ ((precμ p : ℝ) : ℂ)) = rotGs precZ precG 0 * precV := by
    rw [show rotGs precZ precG 0 = precG by simp [rotGs]]; exact precV_diag
  have h := precess_cell_identity precZ_star precG_isUnit hΘ0 hΘD (rs_eig_series precμ_inj precV_unitary.2 hD)
  rw [show (-1 / 2 + 1 / 2 : ℝ) = 0 by norm_num, evol_zero, map_one, mul_one, sSer_start, mul_one,
    show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num] at h
  have h2 := congrArg (fun Y ↦ PowerSeries.C (evol precG (1 / 2)) * Y) h
  simp only at h2
  have e1 : PowerSeries.C (evol precG (1 / 2)) * PowerSeries.C (evol precG (-(1 / 2))) = 1 := by
    rw [← map_mul, evol_mul_evol_neg, map_one]
  have e2 : PowerSeries.C (evol precG (1 / 2)) * PowerSeries.C (evol precG (-(-1 / 2))) =
      PowerSeries.C (evol precG 1) := by
    rw [← map_mul, ← evol_add]; norm_num
  calc wSer precZ (1 / 2) * precB * PowerSeries.C (evol precDm 1) * sSer precΘ (1 / 2)
      = (PowerSeries.C (evol precG (1 / 2)) * PowerSeries.C (evol precG (-(1 / 2)))) * wSer precZ (1 / 2) * precB *
          PowerSeries.C (evol precDm 1) * sSer precΘ (1 / 2) := by rw [e1, one_mul]
    _ = PowerSeries.C (evol precG (1 / 2)) * (PowerSeries.C (evol precG (-(1 / 2))) * wSer precZ (1 / 2) * precB *
          PowerSeries.C (evol precDm 1) * sSer precΘ (1 / 2)) := by simp only [mul_assoc]
    _ = PowerSeries.C (evol precG (1 / 2)) * (PowerSeries.C (evol precG (-(-1 / 2))) * wSer precZ (-1 / 2) * precB) :=
          h2
    _ = PowerSeries.C (evol precG 1) * wSer precZ (-1 / 2) * precB := by
          rw [← e2]; simp only [mul_assoc]

def precS : PowerSeries 𝕄₂ := sSer precΘ (1 / 2)
def precLam : PowerSeries ℂ := PowerSeries.C (-I) * ent precS 0 0
def precα (i : Fin 2) : PowerSeries ℂ := eSer (((1 / 2 : ℝ) : ℂ) * precZ i)
def precβ (i : Fin 2) : PowerSeries ℂ := eSer (((-1 / 2 : ℝ) : ℂ) * precZ i)
def precE : 𝕄₂ := (-I) • precN

theorem precΘ_coeff {k : ℕ} (hk : 1 ≤ k) : coeff k precΘ = diagonal (rsTheta precμ precC k) := by
  simp [precΘ, show k ≠ 0 by omega]

theorem precS_coeff {n : ℕ} (hn : n ≤ 3) : coeff n precS = sHat precΘ n (1 / 2) :=
  sSer_coeff_le_three (by simp [precΘ]) hn (1 / 2)

theorem precS_10 : Agree 4 (ent precS 1 0) 0 := by
  intro n hn
  simp only [ent, coeff_mk, map_zero]
  rw [precS_coeff (by omega)]
  interval_cases n <;> simp [sHat, precΘ_coeff, diagonal_mul_diagonal]

theorem prec_entL (i : Fin 2) :
    ent (wSer precZ (1 / 2) * precB * PowerSeries.C (evol precDm 1) * precS) i 0 =
      precα i * ent precB i 0 * precLam + precα i * ent precB i 1 * (PowerSeries.C I * ent precS 1 0) := by
  rw [evol_precDm_one]
  fin_cases i <;> simp only [ent_mul, Fin.sum_univ_two, ent_wSer, ent_C] <;>
    simp [precσ, precα, precLam, Matrix.smul_apply] <;> ring

theorem prec_entR (i : Fin 2) :
    ent (PowerSeries.C (evol precG 1) * wSer precZ (-1 / 2) * precB) i 0 =
      PowerSeries.C (precE i 0) * precβ 0 * ent precB 0 0 + PowerSeries.C (precE i 1) * precβ 1 * ent precB 1 0 := by
  rw [evol_precG_one]
  fin_cases i <;> simp only [ent_mul, Fin.sum_univ_two, ent_wSer, ent_C] <;>
    simp [precβ, precE] <;> ring

theorem prec_kernel0 :
    Agree 4 ((PowerSeries.C (precE 0 0) * precβ 0 - precα 0 * precLam) * ent precB 0 0 +
      (PowerSeries.C (precE 0 1) * precβ 1) * ent precB 1 0) 0 := by
  have h := ent_congr prec_cell 0 0
  rw [show sSer precΘ (1 / 2) = precS from rfl, prec_entL, prec_entR] at h
  have hS := (precS_10.mul_left (precα 0 * ent precB 0 1 * PowerSeries.C I))
  have e : (PowerSeries.C (precE 0 0) * precβ 0 - precα 0 * precLam) * ent precB 0 0 +
      (PowerSeries.C (precE 0 1) * precβ 1) * ent precB 1 0 =
      precα 0 * ent precB 0 1 * PowerSeries.C I * ent precS 1 0 := by
    linear_combination -h
  rw [e]
  intro n hn
  have := hS n hn
  simp only [mul_zero, map_zero] at this
  simpa using this

theorem prec_kernel1 :
    Agree 4 ((PowerSeries.C (precE 1 0) * precβ 0) * ent precB 0 0 +
      (PowerSeries.C (precE 1 1) * precβ 1 - precα 1 * precLam) * ent precB 1 0) 0 := by
  have h := ent_congr prec_cell 1 0
  rw [show sSer precΘ (1 / 2) = precS from rfl, prec_entL, prec_entR] at h
  have hS := (precS_10.mul_left (precα 1 * ent precB 1 1 * PowerSeries.C I))
  have e : (PowerSeries.C (precE 1 0) * precβ 0) * ent precB 0 0 +
      (PowerSeries.C (precE 1 1) * precβ 1 - precα 1 * precLam) * ent precB 1 0 =
      precα 1 * ent precB 1 1 * PowerSeries.C I * ent precS 1 0 := by
    linear_combination -h
  rw [e]
  intro n hn
  have := hS n hn
  simp only [mul_zero, map_zero] at this
  simpa using this

theorem eSer_zero : eSer 0 = 1 := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [eSer, coeff_mk, coeff_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp [hn.ne', zero_pow hn.ne']

/-- `T = E₀₀ e^{iε} + E₁₁ e^{−iε}`. -/
def precT : PowerSeries ℂ := PowerSeries.C (precE 0 0) * eSer I + PowerSeries.C (precE 1 1) * eSer (-I)

/-- **The eigenvalue equation mod `ε⁴`**: `λ² − λT + 1 ≡ 0`. -/
theorem prec_quadratic : Agree 4 (precLam * precLam - precLam * precT + 1) 0 := by
  have hb : coeff 0 (ent precB 0 0) ≠ 0 := by
    simp [ent, precB, rsY, precV]
  have hd := det2_agree_zero hb prec_kernel0 prec_kernel1
  have hαα : precα 0 * precα 1 = 1 := by
    rw [precα, precα, eSer_mul_eSer, ← eSer_zero]; congr 1; simp [precZ]
  have hββ : precβ 0 * precβ 1 = 1 := by
    rw [precβ, precβ, eSer_mul_eSer, ← eSer_zero]; congr 1; simp [precZ]
  have hβα : precβ 0 * precα 1 = eSer I := by
    rw [precα, precβ, eSer_mul_eSer]; congr 1; simp [precZ]; ring
  have hβα' : precβ 1 * precα 0 = eSer (-I) := by
    rw [precα, precβ, eSer_mul_eSer]; congr 1; simp [precZ]; ring
  have hE : precE 0 0 * precE 1 1 - precE 0 1 * precE 1 0 = 1 := by
    simp [precE, precN]; ring_nf; rw [Complex.I_sq]; norm_num
  have key : (PowerSeries.C (precE 0 0) * precβ 0 - precα 0 * precLam) *
        (PowerSeries.C (precE 1 1) * precβ 1 - precα 1 * precLam) -
      PowerSeries.C (precE 0 1) * precβ 1 * (PowerSeries.C (precE 1 0) * precβ 0) =
      precLam * precLam - precLam * precT + 1 := by
    have e : (PowerSeries.C (precE 0 0) * precβ 0 - precα 0 * precLam) *
          (PowerSeries.C (precE 1 1) * precβ 1 - precα 1 * precLam) -
        PowerSeries.C (precE 0 1) * precβ 1 * (PowerSeries.C (precE 1 0) * precβ 0) =
        (precα 0 * precα 1) * precLam * precLam -
          precLam * (PowerSeries.C (precE 0 0) * (precβ 0 * precα 1) + PowerSeries.C (precE 1 1) * (precβ 1 * precα 0)) +
          (precβ 0 * precβ 1) * PowerSeries.C (precE 0 0 * precE 1 1 - precE 0 1 * precE 1 0) := by
      simp only [map_sub, map_mul]; ring
    rw [e, hαα, hββ, hβα, hβα', hE, map_one, precT]; ring
  rw [key] at hd
  exact hd

/-- The formal eigenvalue corrections `θ_k = (R_k)_{00}` of the tuned generator. -/
def precθ (k : ℕ) : ℂ := rsTheta precμ precC k 0

theorem coeff_mul_one' (f g : PowerSeries ℂ) : coeff 1 (f * g) = coeff 0 f * coeff 1 g + coeff 1 f * coeff 0 g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i f * coeff j g)]
  simp [Finset.sum_range_succ]

theorem coeff_mul_two' (f g : PowerSeries ℂ) :
    coeff 2 (f * g) = coeff 0 f * coeff 2 g + coeff 1 f * coeff 1 g + coeff 2 f * coeff 0 g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i f * coeff j g)]
  simp [Finset.sum_range_succ]

theorem coeff_mul_three' (f g : PowerSeries ℂ) :
    coeff 3 (f * g) = coeff 0 f * coeff 3 g + coeff 1 f * coeff 2 g + coeff 2 f * coeff 1 g + coeff 3 f * coeff 0 g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i f * coeff j g)]
  simp [Finset.sum_range_succ]

theorem precLam_coeff {n : ℕ} (hn : n ≤ 3) : coeff n precLam = -I * (sHat precΘ n (1 / 2)) 0 0 := by
  rw [precLam, coeff_C_mul]
  simp only [ent, coeff_mk]
  rw [precS_coeff hn]

theorem precLam0 : coeff 0 precLam = -I := by rw [precLam_coeff (by norm_num)]; simp [sHat]
theorem precLam1 : coeff 1 precLam = -I * ((-I) * precθ 1) := by
  rw [precLam_coeff (by norm_num)]
  simp only [sHat, precΘ_coeff (k := 1) (by norm_num), precΘ_coeff (k := 2) (by norm_num),
    precΘ_coeff (k := 3) (by norm_num), diagonal_mul_diagonal, Matrix.add_apply, Matrix.smul_apply, diagonal_apply_eq,
    smul_eq_mul, precθ]
  push_cast; ring
theorem precLam2 : coeff 2 precLam = -I * ((-I) * precθ 2 + ((-I) ^ 2 / 2) * (precθ 1 * precθ 1)) := by
  rw [precLam_coeff (by norm_num)]
  simp only [sHat, precΘ_coeff (k := 1) (by norm_num), precΘ_coeff (k := 2) (by norm_num),
    precΘ_coeff (k := 3) (by norm_num), diagonal_mul_diagonal, Matrix.add_apply, Matrix.smul_apply, diagonal_apply_eq,
    smul_eq_mul, precθ]
  push_cast; ring
theorem precLam3 : coeff 3 precLam = -I * ((-I) * precθ 3 + ((-I) ^ 2 / 2) * (precθ 1 * precθ 2 + precθ 2 * precθ 1) +
    ((-I) ^ 3 / 6) * (precθ 1 * precθ 1 * precθ 1)) := by
  rw [precLam_coeff (by norm_num)]
  simp only [sHat, precΘ_coeff (k := 1) (by norm_num), precΘ_coeff (k := 2) (by norm_num),
    precΘ_coeff (k := 3) (by norm_num), diagonal_mul_diagonal, Matrix.add_apply, Matrix.smul_apply, diagonal_apply_eq,
    smul_eq_mul, precθ]
  push_cast; ring

theorem precT_coeff (n : ℕ) : coeff n precT =
    (-I * (3 / 5)) * I ^ n / (n.factorial : ℂ) + (-I * (-3 / 5)) * (-I) ^ n / (n.factorial : ℂ) := by
  rw [precT, map_add, coeff_C_mul, coeff_C_mul, eSer, eSer, coeff_mk, coeff_mk]
  simp [precE, precN]
  ring

/-- **The tuned eigenvalue to order 3**: `θ₁ = −3/5`, `θ₂ = 0`, `θ₃ = 8/125`. -/
theorem prec_theta : precθ 1 = -3 / 5 ∧ precθ 2 = 0 ∧ precθ 3 = 8 / 125 := by
  have q := prec_quadratic
  have hI : I ^ 2 = -1 := Complex.I_sq
  have e1 := q 1 (by norm_num)
  have e2 := q 2 (by norm_num)
  have e3 := q 3 (by norm_num)
  simp only [map_add, map_sub, map_one, map_zero, coeff_one, coeff_mul_one', coeff_mul_two', coeff_mul_three',
    precLam0, precLam1, precLam2, precLam3, precT_coeff] at e1 e2 e3
  norm_num [Nat.factorial] at e1 e2 e3
  set t1 := precθ 1
  set t2 := precθ 2
  set t3 := precθ 3
  have h1 : t1 = -3 / 5 := by
    linear_combination (-I / 2) * e1 + (-I ^ 2 * t1 - 3 * I ^ 2 / 5 + t1 + 3 / 5) * hI
  have h2 : t2 = 0 := by
    linear_combination (-I / 2) * e2 + (I ^ 5 * t1 / 2 + 3 * I ^ 5 / 10 - I ^ 3 * t1 / 2 + 3 * I ^ 3 / 10) * h1 +
      (-9 * I ^ 3 / 50 - I ^ 2 * t2 + t2) * hI
  have h3 : t3 = 8 / 125 := by
    linear_combination (-I / 2) * e3 +
      (-I ^ 6 * t1 ^ 2 / 6 + I ^ 6 * t1 / 10 - 3 * I ^ 6 / 50 + I ^ 5 * t2 + I ^ 4 * t1 ^ 2 / 2 - I ^ 3 * t2) * h1 +
      (3 * I ^ 3 / 5) * h2 + (-7 * I ^ 4 / 500 - I ^ 2 * t3 + 8 * I ^ 2 / 125 + t3 - 8 / 125) * hI
  exact ⟨h1, h2, h3⟩

/-! ## The untuned eigenvalue -/

def precGs0 (n : ℕ) : 𝕄₂ := if n = 0 then precG else 0
def precC0 : ℕ → 𝕄₂ := frameData precV (diagonal precZ) precGs0
def precB0 : PowerSeries 𝕄₂ := mk fun k ↦ precV * rsY precμ precC0 k
def precΘ0 : PowerSeries 𝕄₂ := mk fun n ↦ if n = 0 then 0 else diagonal (rsTheta precμ precC0 n)
def precm : PowerSeries ℂ := ent (PowerSeries.C precDm + precΘ0) 0 0
def precμθ (k : ℕ) : ℂ := rsTheta precμ precC0 k 0

theorem ent_untuned (i k : Fin 2) :
    ent (mk precGs0 - X * PowerSeries.C (I • diagonal precZ)) i k =
      PowerSeries.C (precG i k) - X * PowerSeries.C ((I • diagonal precZ) i k) := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [ent, coeff_mk, map_sub, Matrix.sub_apply, precGs0, coeff_C]
  rcases n with _ | n
  · simp
  · rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_C, coeff_C]
    split_ifs <;> simp

theorem ent_untuned_diag10 : ent (PowerSeries.C precDm + precΘ0) 1 0 = 0 := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [ent, coeff_mk, map_add, coeff_C, precΘ0, Matrix.add_apply, map_zero]
  split_ifs <;> simp [precDm]

theorem prec_untuned_eig (i : Fin 2) :
    ent (mk precGs0 - X * PowerSeries.C (I • diagonal precZ)) i 0 * ent precB0 0 0 +
        ent (mk precGs0 - X * PowerSeries.C (I • diagonal precZ)) i 1 * ent precB0 1 0 =
      ent precB0 i 0 * precm := by
  have hD : precV * diagonal (fun p ↦ ((precμ p : ℝ) : ℂ)) = precGs0 0 * precV := by
    rw [show precGs0 0 = precG by simp [precGs0]]; exact precV_diag
  have h := ent_congr (rs_eig_series (Zm := diagonal precZ) precμ_inj precV_unitary.2 hD) i 0
  rw [ent_mul, ent_mul, Fin.sum_univ_two, Fin.sum_univ_two] at h
  have h' : ent (mk precGs0 - X * PowerSeries.C (I • diagonal precZ)) i 0 * ent precB0 0 0 +
        ent (mk precGs0 - X * PowerSeries.C (I • diagonal precZ)) i 1 * ent precB0 1 0 =
      ent precB0 i 0 * precm + ent precB0 i 1 * ent (PowerSeries.C precDm + precΘ0) 1 0 := h
  rw [h', ent_untuned_diag10, mul_zero, add_zero]

/-- **The untuned eigenvalue mod `ε⁴`**: `m² = π²/4 − (3π/5)ε + ε²`. -/
theorem prec_untuned_quadratic :
    Agree 4 ((PowerSeries.C (3 * (π : ℂ) / 10) - X - precm) * (PowerSeries.C (-(3 * (π : ℂ) / 10)) + X - precm) -
      PowerSeries.C (2 * (π : ℂ) / 5) * PowerSeries.C (2 * (π : ℂ) / 5)) 0 := by
  have hb : coeff 0 (ent precB0 0 0) ≠ 0 := by simp [ent, precB0, rsY, precV]
  have e0 := prec_untuned_eig 0
  have e1 := prec_untuned_eig 1
  simp only [ent_untuned] at e0 e1
  have h0 : Agree 4 ((PowerSeries.C (3 * (π : ℂ) / 10) - X - precm) * ent precB0 0 0 +
      PowerSeries.C (2 * (π : ℂ) / 5) * ent precB0 1 0) 0 := by
    have : (PowerSeries.C (3 * (π : ℂ) / 10) - X - precm) * ent precB0 0 0 +
        PowerSeries.C (2 * (π : ℂ) / 5) * ent precB0 1 0 = 0 := by
      have g00 : precG 0 0 = 3 * (π : ℂ) / 10 := by simp [precG, precN]; ring
      have g01 : precG 0 1 = 2 * (π : ℂ) / 5 := by simp [precG, precN]; ring
      simp [g00, g01, precZ] at e0
      linear_combination e0
    rw [this]; exact Agree.refl _ _
  have h1 : Agree 4 (PowerSeries.C (2 * (π : ℂ) / 5) * ent precB0 0 0 +
      (PowerSeries.C (-(3 * (π : ℂ) / 10)) + X - precm) * ent precB0 1 0) 0 := by
    have : PowerSeries.C (2 * (π : ℂ) / 5) * ent precB0 0 0 +
        (PowerSeries.C (-(3 * (π : ℂ) / 10)) + X - precm) * ent precB0 1 0 = 0 := by
      have g10 : precG 1 0 = 2 * (π : ℂ) / 5 := by simp [precG, precN]; ring
      have g11 : precG 1 1 = -(3 * (π : ℂ) / 10) := by simp [precG, precN]; ring
      simp [g10, g11, precZ] at e1
      rw [map_neg]
      linear_combination e1
    rw [this]; exact Agree.refl _ _
  exact det2_agree_zero hb h0 h1

theorem precm_coeff0 : coeff 0 precm = (π : ℂ) / 2 := by
  simp [precm, ent, precΘ0, coeff_C, precDm, precμ]

theorem precm_coeff {k : ℕ} (hk : 1 ≤ k) : coeff k precm = precμθ k := by
  simp [precm, ent, precΘ0, coeff_C, show k ≠ 0 by omega, precμθ]

/-- **The untuned eigenvalue to order 3**: `μ₁ = −3/5`, `π μ₂ = 16/25`, `π² μ₃ = 96/125`. -/
theorem prec_mu : precμθ 1 = -3 / 5 ∧ (π : ℂ) * precμθ 2 = 16 / 25 ∧ (π : ℂ) ^ 2 * precμθ 3 = 96 / 125 := by
  have q := prec_untuned_quadratic
  have e1 := q 1 (by norm_num)
  have e2 := q 2 (by norm_num)
  have e3 := q 3 (by norm_num)
  simp only [map_add, map_sub, map_neg, map_zero, coeff_C, coeff_X, coeff_mul_one', coeff_mul_two',
    coeff_mul_three', precm_coeff0, precm_coeff (show 1 ≤ 1 by norm_num), precm_coeff (show 1 ≤ 2 by norm_num),
    precm_coeff (show 1 ≤ 3 by norm_num)] at e1 e2 e3
  norm_num at e1 e2 e3
  set m1 := precμθ 1
  set m2 := precμθ 2
  set m3 := precμθ 3
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1 : m1 = -3 / 5 := by
    have : (π : ℂ) * (m1 + 3 / 5) = 0 := by linear_combination e1
    have := (mul_eq_zero.mp this).resolve_left hπ
    linear_combination this
  have h2 : (π : ℂ) * m2 = 16 / 25 := by linear_combination e2 - (m1 - 3 / 5) * h1
  have h3 : (π : ℂ) ^ 2 * m3 = 96 / 125 := by
    linear_combination (π : ℂ) * e3 - 2 * (π : ℂ) * m2 * h1 + (6 / 5 : ℂ) * h2
  exact ⟨h1, h2, h3⟩

/-! ## The drift number -/

theorem rsRes_congr {d : ℕ} (μ : Fin d → ℝ) {C C' : ℕ → Matrix (Fin d) (Fin d) ℂ} (h : ∀ n, 1 ≤ n → C n = C' n) :
    ∀ n, rsRes μ C n = rsRes μ C' n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [rsRes, rsRes]
    · rw [rsRes_succ, rsRes_succ, h (n + 1) (by omega)]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      rw [h (n + 1 - k) (by omega), ih k (by omega), ih (n + 1 - k) (by omega)]

/-- The precessing family at constant rate. -/
def precH : ℝ → 𝕄₂ := rotC precZ precG

/-- The frame `A(s) = W(s)V₀`. -/
def precA (s : ℝ) : 𝕄₂ := rotWm precZ s * precV

theorem hasDerivAt_rotWm (s : ℝ) : HasDerivAt (rotWm precZ) (diagonal precZ * rotWm precZ s) s := by
  have h : ∀ p, HasDerivAt (fun t : ℝ ↦ cexp ((t : ℂ) * precZ p)) (precZ p * cexp ((s : ℂ) * precZ p)) s := fun p ↦ by
    have := ((hasDerivAt_id s).ofReal_comp.mul_const (precZ p)).cexp
    simpa [mul_comm] using this
  have h2 := hasDerivAt_diagonal (d := 2) h
  have e : diagonal precZ * rotWm precZ s = diagonal fun p ↦ precZ p * cexp ((s : ℂ) * precZ p) := by
    rw [rotWm, diagonal_mul_diagonal]
  rw [e]
  exact h2

/-- `A` diagonalizes `H`: `H(s) A(s) = A(s) diag(±π/2)`. -/
theorem precH_mul_precA (s : ℝ) : precH s * precA s = precA s * diagonal fun p ↦ ((precμ p : ℝ) : ℂ) := by
  rw [precH, precA, rotC_eq_conj precZ_star, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (star _),
    (rotWm_unitary precZ_star s).1, Matrix.one_mul, Matrix.mul_assoc, precV_diag, ← Matrix.mul_assoc]

theorem precA_unitary (s : ℝ) : star (precA s) * precA s = 1 ∧ precA s * star (precA s) = 1 := by
  have hW := rotWm_unitary precZ_star s
  have hV := precV_unitary
  simp only [precA, Matrix.star_mul]
  constructor
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (star (rotWm precZ s)), hW.1, Matrix.one_mul, hV.1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc precV, hV.2, Matrix.one_mul, hW.2]

/-- **The drift number `ω^{(3)}_0` of the precessing family** (corrections of Definition 1, frame `A = W V₀`):
`ω^{(3)}_0 = θ₃ − μ₃ = 8/125 − 96/(125π²)`. -/
theorem nfDrift_three_prec :
    nfDrift (fun p _ ↦ precμ p) precA (Phi precH) 0 3 = 8 / 125 - 96 / (125 * (π : ℂ) ^ 2) := by
  have hZW : ∀ s, star (rotWm precZ s) * diagonal precZ * rotWm precZ s = diagonal precZ := fun s ↦ by
    rw [star_rotWm precZ_star, rotWm, rotWm, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext p
    rw [mul_comm, ← mul_assoc, ← Complex.exp_add]; push_cast; ring_nf; simp
  have hA' : ∀ s ∈ Icc (0 : ℝ) 1, derivWithin precA (Icc 0 1) s = diagonal precZ * precA s := fun s hs ↦ by
    have h : HasDerivAt precA (diagonal precZ * rotWm precZ s * precV) s := (hasDerivAt_rotWm s).mul_const precV
    rw [h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs), precA, Matrix.mul_assoc]
  have hΦ : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, Phi precH n s = rotWm precZ s * Phi precH n 0 * star (rotWm precZ s) :=
    fun n s _ ↦ by rw [precH, Phi_rotC precZ_star, rotC_eq_conj precZ_star]
  rw [nfDrift_rotating (A := precA) (W := rotWm precZ) (V₀ := precV) (Z := diagonal precZ) (μ := precμ) (fun _ _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun s ↦ (rotWm_unitary precZ_star s).1) hZW hA' hΦ 0 3]
  have hC : ∀ n, 1 ≤ n → (star precV * Phi precH n 0 * precV -
      (if n = 1 then I • (star precV * diagonal precZ * precV) else 0)) = precC n := fun n hn ↦ by
    simp only [precC, frameData, rotGs, show n ≠ 0 by omega, if_false, precH, Matrix.mul_sub, Matrix.sub_mul]
    split_ifs <;> simp [Matrix.mul_smul, Matrix.smul_mul]
  have hC0 : ∀ n, 1 ≤ n → (star precV * (0 : 𝕄₂) * precV -
      (if n = 1 then I • (star precV * diagonal precZ * precV) else 0)) = precC0 n := fun n hn ↦ by
    simp only [precC0, frameData, precGs0, show n ≠ 0 by omega, if_false, Matrix.mul_sub, Matrix.sub_mul]
    split_ifs <;> simp [Matrix.mul_smul, Matrix.smul_mul]
  rw [rsRes_congr precμ hC 3, rsRes_congr precμ hC0 3]
  have ht := prec_theta.2.2
  have hm := prec_mu.2.2
  simp only [precθ, precμθ, rsTheta, show (3 : ℕ) ≠ 0 by norm_num, if_false] at ht hm
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hm' : rsRes precμ precC0 3 0 0 = 96 / (125 * (π : ℂ) ^ 2) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hπ))]
    linear_combination 125 * hm
  rw [ht, hm']

/-- `π² < 12`, from `π < 3.15`. -/
theorem pi_sq_lt_twelve : π ^ 2 < 12 := by
  have h := Real.pi_lt_d2
  have h0 := Real.pi_pos
  nlinarith

/-- **F3 in Lean: odd drift numbers do not vanish in general.** -/
theorem nfDrift_three_prec_ne_zero : nfDrift (fun p _ ↦ precμ p) precA (Phi precH) 0 3 ≠ 0 := by
  rw [nfDrift_three_prec]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  intro h
  have h2 : (π : ℂ) ^ 2 = 12 := by
    field_simp at h
    linear_combination h / 8
  have h3 : π ^ 2 = 12 := by exact_mod_cast h2
  linarith [pi_sq_lt_twelve]

end RoundedClocksExt
