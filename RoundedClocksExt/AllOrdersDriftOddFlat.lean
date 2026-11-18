/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDriftReparamFlat
public import RoundedClocksExt.AllOrdersDriftGauge
public import RoundedClocksExt.AllOrdersDriftBump
public import RoundedClocksExt.AllOrdersDriftOddPrec
public import RoundedClocksExt.AllOrdersResCut
public import RoundedClocksExt.AllOrdersTunedExact

/-!
# (F3) in Lean with flat ends: an odd drift number that does not vanish

The precessing family `H(s) = W(s) G W(s)⋆` (`precH`) reparametrized by the flat bump `φ = bumpφ`:
`H_φ(s) = W(φ(s)) G W(φ(s))⋆` has every derivative of positive order zero at `s = 0` and `s = 1`, and
`ω^{(3)}_0[H_φ] = (8/125 − 96/(125π²)) ∫₀¹ φ'³ ≠ 0` (`nfDrift_three_flat`, `nfDrift_three_flat_ne_zero`).

Route (D35): by (F1) the density is `K₁φ'³ + K₂φ'φ'' + K₃φ'''` with constants independent of `φ`
(`nfDrift_reparam_three`); at flat ends the last two integrate to zero; `K₁` is the constant-rate drift number,
which is gauge invariant (`nfDrift_diagGauge`) and equals `nfDrift_three_prec` once the interval corrections are
identified with the global ones (`PhiOn_eq_Phi`, spectrum `±π/2`, width `π < 2π`).
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix

noncomputable section

namespace RoundedClocksExt

local notation "𝕄₂" => Matrix (Fin 2) (Fin 2) ℂ

theorem precN_norm_le : ‖precN‖ ≤ 1 := by
  have h : ‖star precN * precN‖ = ‖precN‖ * ‖precN‖ := CStarRing.norm_star_mul_self
  have hs : star precN = precN := precN_herm
  rw [hs, precN_sq, norm_one] at h
  nlinarith [norm_nonneg precN]

theorem precH_norm_le (s : ℝ) : ‖precH s‖ ≤ π / 2 := by
  have hW := rotWm_unitary precZ_star s
  have hWs : star (star (rotWm precZ s)) * star (rotWm precZ s) = 1 := by rw [star_star]; exact hW.2
  rw [precH, rotC_eq_conj precZ_star, Matrix.mul_assoc, norm_unitary_mul hW.1]
  rw [show ‖precG * star (rotWm precZ s)‖ = ‖precG‖ from
    CStarRing.norm_mul_coe_unitary precG ⟨star (rotWm precZ s), Unitary.mem_iff.mpr ⟨hWs, by rw [star_star]; exact hW.1⟩⟩]
  rw [precG, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have := precN_norm_le
  have hπ := Real.pi_pos
  nlinarith

theorem precH_herm (s : ℝ) : (precH s).IsHermitian := by
  rw [precH, rotC_eq_conj precZ_star]
  have hG : precG.IsHermitian := by
    unfold Matrix.IsHermitian
    ext i j
    fin_cases i <;> fin_cases j <;> simp [precG, precN, Matrix.conjTranspose_apply]
  rw [star_eq_conjTranspose]
  exact Matrix.isHermitian_mul_mul_conjTranspose (rotWm precZ s) hG

theorem precH_width (s : ℝ) (p q : Fin 2) :
    |(precH_herm s).eigenvalues p - (precH_herm s).eigenvalues q| ≤ π := by
  have hn : ‖precH s - ((0 : ℝ) : ℂ) • 1‖ ≤ π / 2 := by simpa using precH_norm_le s
  have hp := eigenvalues_mem_Icc_of_norm (precH_herm s) hn p
  have hq := eigenvalues_mem_Icc_of_norm (precH_herm s) hn q
  simp only [zero_sub, zero_add, mem_Icc] at hp hq
  rw [abs_le]; constructor <;> linarith

theorem PhiOn_precH : ∀ n, EqOn (PhiOn (Icc 0 1) precH n) (Phi precH n) (Icc 0 1) :=
  PhiOn_eq_Phi (uniqueDiffOn_Icc zero_lt_one) precH precH_herm (by linarith [Real.pi_pos]) precH_width
    (contDiff_rotC precZ_star precG)

theorem precZW (s : ℝ) : star (rotWm precZ s) * diagonal precZ * rotWm precZ s = diagonal precZ := by
  rw [star_rotWm precZ_star, rotWm, rotWm, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1; funext p
  rw [mul_comm, ← mul_assoc, ← Complex.exp_add]; push_cast; ring_nf; simp

theorem precA_deriv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    derivWithin precA (Icc 0 1) s = diagonal precZ * precA s := by
  have h : HasDerivAt precA (diagonal precZ * rotWm precZ s * precV) s := (hasDerivAt_rotWm s).mul_const precV
  rw [h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs), precA, Matrix.mul_assoc]

theorem PhiOn_precH_rot : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1,
    PhiOn (Icc 0 1) precH n s = rotWm precZ s * PhiOn (Icc 0 1) precH n 0 * star (rotWm precZ s) := fun n s hs ↦ by
  rw [PhiOn_precH n hs, PhiOn_precH n (left_mem_Icc.mpr zero_le_one), precH, Phi_rotC precZ_star,
    rotC_eq_conj precZ_star]

/-- **The constant-rate drift number with the interval corrections**, frame `W V₀`. -/
theorem nfDrift_three_prec_on :
    nfDrift (fun p _ ↦ precμ p) precA (PhiOn (Icc 0 1) precH) 0 3 = 8 / 125 - 96 / (125 * (π : ℂ) ^ 2) := by
  rw [← nfDrift_three_prec]
  have hΦ' : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, Phi precH n s = rotWm precZ s * Phi precH n 0 * star (rotWm precZ s) :=
    fun n s _ ↦ by rw [precH, Phi_rotC precZ_star, rotC_eq_conj precZ_star]
  rw [nfDrift_rotating (A := precA) (W := rotWm precZ) (V₀ := precV) (Z := diagonal precZ) (μ := precμ) (fun _ _ _ ↦ rfl)
      (fun _ ↦ rfl) (fun s ↦ (rotWm_unitary precZ_star s).1) precZW precA_deriv PhiOn_precH_rot 0 3,
    nfDrift_rotating (A := precA) (W := rotWm precZ) (V₀ := precV) (Z := diagonal precZ) (μ := precμ) (fun _ _ _ ↦ rfl)
      (fun _ ↦ rfl) (fun s ↦ (rotWm_unitary precZ_star s).1) precZW precA_deriv hΦ' 0 3]
  have h0 : ∀ m, PhiOn (Icc 0 1) precH m 0 = Phi precH m 0 := fun m ↦ PhiOn_precH m (left_mem_Icc.mpr zero_le_one)
  simp only [h0]

theorem precμ_width (p q : Fin 2) : |precμ p - precμ q| < 2 * π := by
  have hπ := Real.pi_pos
  fin_cases p <;> fin_cases q <;> simp [precμ] <;> (try rw [abs_lt]) <;> (try constructor) <;> linarith

/-- The derivative of the gauge phases. -/
theorem hasDerivAt_rpE_entry (z : Fin 2 → ℂ) (V₀ : 𝕄₂) (p : Fin 2) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ rpE z V₀ t p) (rpE z V₀ x p * -rpD z V₀ p) x := by
  have := ((hasDerivAt_id x).ofReal_comp.neg.mul_const (rpD z V₀ p)).cexp
  simp only [rpE]
  convert this using 1
  simp [mul_comm]

/-- **The constant `K₁` is the constant-rate drift number**: with `φ = id` the parallel frame `A_id = W V₀ E` and
the frame `W V₀` give the same drift numbers (diagonal gauge). -/
theorem nfDrift_three_prec_parallel :
    nfDrift (fun p _ ↦ precμ p) (rpA precZ precV fun s ↦ s) (PhiOn (Icc 0 1) (fun s ↦ rotC precZ precG s)) 0 3 =
      8 / 125 - 96 / (125 * (π : ℂ) ^ 2) := by
  rw [← nfDrift_three_prec_on]
  have hframe : rpA precZ precV (fun s ↦ s) = fun s ↦ precA s * diagonal (fun p ↦ rpE precZ precV s p) := by
    funext s; rfl
  have hH : (fun s ↦ rotC precZ precG s) = precH := rfl
  rw [hframe, hH]
  have hconst : ∀ Φ : ℕ → ℝ → 𝕄₂, (∀ n, ∀ s ∈ Icc (0 : ℝ) 1, Φ n s = rotWm precZ s * Φ n 0 * star (rotWm precZ s)) →
      ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ (nfX (fun p _ ↦ precμ p) (frameL precA Φ) n) (Icc 0 1) s := by
    intro Φ hΦ n s hs
    have hc := nfRes_const (lam := fun p _ ↦ precμ p) (μ := precμ) (fun _ _ _ ↦ rfl)
      (frameL_rotating (A := precA) (W := rotWm precZ) (V₀ := precV) (Z := diagonal precZ) (fun _ ↦ rfl)
        (fun s ↦ (rotWm_unitary precZ_star s).1) precZW precA_deriv hΦ)
    have hEq : EqOn (nfX (fun p _ ↦ precμ p) (frameL precA Φ) n)
        (fun _ ↦ homSolve precμ (rsRes precμ (fun m ↦ star precV * Φ m 0 * precV -
          (if m = 1 then I • (star precV * diagonal precZ * precV) else 0)) n)) (Icc 0 1) := fun t ht ↦ by
      simp only [nfX, hc n t ht]
    exact (differentiableWithinAt_const _).congr hEq (hEq hs)
  refine nfDrift_diagGauge (e' := fun p s ↦ rpE precZ precV s p * -rpD precZ precV p)
    (fun s _ ↦ ((hasDerivAt_rotWm s).mul_const precV).differentiableAt.differentiableWithinAt)
    (fun s _ ↦ (precA_unitary s).1)
    (fun p s _ ↦ (hasDerivAt_rpE_entry precZ precV p s).hasDerivWithinAt)
    (fun p s _ ↦ rpE_unit precZ_star s p)
    (hconst _ PhiOn_precH_rot) (hconst _ fun _ _ _ ↦ by simp) 0 3

/-- The flat precessing family `H_φ(s) = W(φ(s)) G W(φ(s))⋆`, `φ = bumpφ`. -/
def flatH (s : ℝ) : 𝕄₂ := rotC precZ precG (bumpφ s)

/-- **Flat ends.** Every derivative of positive order of `H_φ` vanishes at `0` and at `1`. -/
theorem flatH_flat {k : ℕ} (hk : 1 ≤ k) : iteratedDeriv k flatH 0 = 0 ∧ iteratedDeriv k flatH 1 = 0 :=
  ⟨iteratedDeriv_comp_bumpφ_zero (contDiff_rotC precZ_star precG) hk,
    iteratedDeriv_comp_bumpφ_one (contDiff_rotC precZ_star precG) hk⟩

theorem hasDerivAt_bumpG (s : ℝ) : HasDerivAt bumpG (deriv bumpG s) s :=
  (contDiff_bumpG.differentiable (by simp)).differentiableAt.hasDerivAt

theorem hasDerivAt_deriv_bumpG (s : ℝ) : HasDerivAt (deriv bumpG) (deriv (deriv bumpG) s) s := by
  have h : ContDiff ℝ ∞ (deriv bumpG) := contDiff_bumpG.iterate_deriv 1
  exact (h.differentiable (by simp)).differentiableAt.hasDerivAt

/-- **(F3) with flat ends, in Lean.** For the flat precessing family (eigenvalues `±π/2`, parallel eigenframe
`A_φ`), `ω^{(3)}_0 = (8/125 − 96/(125π²)) ∫₀¹ φ'³`. -/
theorem nfDrift_three_flat :
    nfDrift (fun p _ ↦ precμ p) (rpA precZ precV bumpφ) (PhiOn (Icc 0 1) flatH) 0 3 =
      (8 / 125 - 96 / (125 * (π : ℂ) ^ 2)) * ((∫ s in (0 : ℝ)..1, bumpG s ^ 3 : ℝ) : ℂ) := by
  obtain ⟨K, hK⟩ := nfDrift_reparam_three precZ_star precV_unitary precV_diag.symm precμ_inj precμ_width 0
  have hid := hK (φ := fun s ↦ s) (φ₁ := fun _ ↦ 1) (φ₂ := fun _ ↦ 0) (φ₃ := fun _ ↦ 0) contDiff_id
    (fun s ↦ hasDerivAt_id s) (fun _ ↦ hasDerivAt_const _ _) (fun _ ↦ hasDerivAt_const _ _)
  rw [nfDrift_three_prec_parallel] at hid
  simp only [Complex.ofReal_one, one_pow, mul_one, Complex.ofReal_zero, mul_zero, add_zero,
    intervalIntegral.integral_const, sub_zero, one_smul] at hid
  have hflat := hK (φ := bumpφ) (φ₁ := bumpG) (φ₂ := deriv bumpG) (φ₃ := deriv (deriv bumpG)) contDiff_bumpφ
    hasDerivAt_bumpφ hasDerivAt_bumpG hasDerivAt_deriv_bumpG
  rw [show (fun s ↦ rotC precZ precG (bumpφ s)) = flatH from rfl] at hflat
  rw [hflat, hid]
  -- the `φ'φ''` and `φ'''` terms are exact derivatives that vanish at the flat ends
  set F : ℝ → ℂ := fun s ↦ K 1 * (((bumpG s ^ 2 / 2 : ℝ)) : ℂ) + K 2 * ((deriv bumpG s : ℝ) : ℂ)
  have hF : ∀ s, HasDerivAt F (K 1 * (((bumpG s : ℝ) : ℂ) * ((deriv bumpG s : ℝ) : ℂ)) +
      K 2 * ((deriv (deriv bumpG) s : ℝ) : ℂ)) s := fun s ↦ by
    have h1 := (((hasDerivAt_bumpG s).pow 2).div_const 2).ofReal_comp.const_mul (K 1)
    have h2 := (hasDerivAt_deriv_bumpG s).ofReal_comp.const_mul (K 2)
    convert h1.add h2 using 1
    push_cast; ring
  have hc1 : Continuous fun s ↦ ((bumpG s ^ 3 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_bumpG.pow 3)
  have hc2 : Continuous fun s ↦ K 1 * (((bumpG s : ℝ) : ℂ) * ((deriv bumpG s : ℝ) : ℂ)) +
      K 2 * ((deriv (deriv bumpG) s : ℝ) : ℂ) := by
    have hd1 : Continuous (deriv bumpG) := (contDiff_bumpG.iterate_deriv 1).continuous
    have hd2 : Continuous (deriv (deriv bumpG)) := (contDiff_bumpG.iterate_deriv 2).continuous
    exact (continuous_const.mul ((Complex.continuous_ofReal.comp continuous_bumpG).mul
      (Complex.continuous_ofReal.comp hd1))).add (continuous_const.mul (Complex.continuous_ofReal.comp hd2))
  have hc1' : Continuous fun s ↦ K 0 * ((bumpG s ^ 3 : ℝ) : ℂ) := continuous_const.mul hc1
  rw [show (fun s ↦ K 0 * ((bumpG s : ℝ) : ℂ) ^ 3 + K 1 * (((bumpG s : ℝ) : ℂ) * ((deriv bumpG s : ℝ) : ℂ)) +
      K 2 * ((deriv (deriv bumpG) s : ℝ) : ℂ)) = fun s ↦ K 0 * ((bumpG s ^ 3 : ℝ) : ℂ) +
      (K 1 * (((bumpG s : ℝ) : ℂ) * ((deriv bumpG s : ℝ) : ℂ)) + K 2 * ((deriv (deriv bumpG) s : ℝ) : ℂ)) by
    funext s; push_cast; ring]
  rw [intervalIntegral.integral_add (hc1'.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF s)
      (hc2.intervalIntegrable _ _), intervalIntegral.integral_ofReal]
  have hg0 := bumpG_eq_zero_of_le (le_refl 0)
  have hg1 := bumpG_eq_zero_of_ge (le_refl 1)
  have hd0 : deriv bumpG 0 = 0 := by simpa [iteratedDeriv_one] using iteratedDeriv_bumpG_zero 1
  have hd1 : deriv bumpG 1 = 0 := by simpa [iteratedDeriv_one] using iteratedDeriv_bumpG_one 1
  simp [F, hg0, hg1, hd0, hd1]

/-- **(F3) decided with flat ends: an odd drift number that does not vanish.** -/
theorem nfDrift_three_flat_ne_zero :
    nfDrift (fun p _ ↦ precμ p) (rpA precZ precV bumpφ) (PhiOn (Icc 0 1) flatH) 0 3 ≠ 0 := by
  rw [nfDrift_three_flat]
  refine mul_ne_zero ?_ (Complex.ofReal_ne_zero.mpr integral_bumpG_cube_pos.ne')
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  intro h
  have h2 : (π : ℂ) ^ 2 = 12 := by
    field_simp at h
    linear_combination h / 8
  have h3 : π ^ 2 = 12 := by exact_mod_cast h2
  linarith [pi_sq_lt_twelve]

end RoundedClocksExt
