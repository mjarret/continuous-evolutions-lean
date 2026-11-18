/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDriftOddFlat
public import RoundedClocksExt.AllOrdersDriftOddPrecGap

/-!
# The order-three drift of a reparametrized precessing family with symbolic gap

`AllOrdersDriftOddFlat` reparametrizes the precessing family at `u = π/2`. Here `u ∈ (0, π)` is symbolic:
for every smooth angle `φ` whose first two derivatives vanish at `0` and `1`,
`H_{u,φ}(s) = W(φ(s)) (u N) W(φ(s))⋆` has, in its parallel eigenframe,

  `ω^{(3)}_0 = ((24 − 16 sin²u)/(125 sin²u) − 24/(125 u²)) ∫₀¹ φ'³`   (`nfDrift_three_flatGap`).

This is step 2 of the Lean refutation of the gap-free order-three bound (normalform.tex prop:gapneeded3):
the angle `φ = u^{−1/3}Ψ` is now allowed at every `u`.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix

noncomputable section

namespace RoundedClocksExt

local notation "𝕄₂" => Matrix (Fin 2) (Fin 2) ℂ

variable {u : ℝ}

theorem precHU_norm_le (hu : 0 ≤ u) (s : ℝ) : ‖precHU u s‖ ≤ u := by
  have hW := rotWm_unitary precZ_star s
  have hWs : star (star (rotWm precZ s)) * star (rotWm precZ s) = 1 := by rw [star_star]; exact hW.2
  rw [precHU, rotC_eq_conj precZ_star, Matrix.mul_assoc, norm_unitary_mul hW.1]
  rw [show ‖precGU u * star (rotWm precZ s)‖ = ‖precGU u‖ from
    CStarRing.norm_mul_coe_unitary (precGU u) ⟨star (rotWm precZ s), Unitary.mem_iff.mpr ⟨hWs, by rw [star_star]; exact hW.1⟩⟩]
  rw [precGU, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu]
  have := precN_norm_le
  nlinarith

theorem precHU_herm (s : ℝ) : (precHU u s).IsHermitian := by
  rw [precHU, rotC_eq_conj precZ_star]
  have hG : (precGU u).IsHermitian := by
    unfold Matrix.IsHermitian
    ext i j
    fin_cases i <;> fin_cases j <;> simp [precGU, precN, Matrix.conjTranspose_apply]
  rw [star_eq_conjTranspose]
  exact Matrix.isHermitian_mul_mul_conjTranspose (rotWm precZ s) hG

theorem precHU_width (hu : 0 ≤ u) (s : ℝ) (p q : Fin 2) :
    |(precHU_herm (u := u) s).eigenvalues p - (precHU_herm (u := u) s).eigenvalues q| ≤ 2 * u := by
  have hn : ‖precHU u s - ((0 : ℝ) : ℂ) • 1‖ ≤ u := by simpa using precHU_norm_le hu s
  have hp := eigenvalues_mem_Icc_of_norm (precHU_herm s) hn p
  have hq := eigenvalues_mem_Icc_of_norm (precHU_herm s) hn q
  simp only [zero_sub, zero_add, mem_Icc] at hp hq
  rw [abs_le]; constructor <;> linarith

theorem PhiOn_precHU (hu : 0 < u) (hu' : u < π) :
    ∀ n, EqOn (PhiOn (Icc 0 1) (precHU u) n) (Phi (precHU u) n) (Icc 0 1) :=
  PhiOn_eq_Phi (uniqueDiffOn_Icc zero_lt_one) (precHU u) precHU_herm (w := 2 * u) (by linarith)
    (precHU_width hu.le) (contDiff_rotC precZ_star (precGU u))

/-- The constant-rate drift number with the interval corrections, frame `W V₀`. -/
theorem nfDrift_three_precGap_on (hu : 0 < u) (hu' : u < π) :
    nfDrift (fun p _ ↦ precμU u p) precA (PhiOn (Icc 0 1) (precHU u)) 0 3 =
      (24 - 16 * Complex.sin (u : ℂ) ^ 2) / (125 * Complex.sin (u : ℂ) ^ 2) - 24 / (125 * (u : ℂ) ^ 2) := by
  rw [← nfDrift_three_precGap hu hu']
  have hrot : ∀ Φ : ℕ → ℝ → 𝕄₂, (∀ n, ∀ s ∈ Icc (0 : ℝ) 1, Φ n s = Phi (precHU u) n s) →
      ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, Φ n s = rotWm precZ s * Φ n 0 * star (rotWm precZ s) := fun Φ hΦ n s hs ↦ by
    rw [hΦ n s hs, hΦ n 0 (left_mem_Icc.mpr zero_le_one), precHU, Phi_rotC precZ_star, rotC_eq_conj precZ_star]
  rw [nfDrift_rotating (A := precA) (W := rotWm precZ) (V₀ := precV) (Z := diagonal precZ) (μ := precμU u)
      (fun _ _ _ ↦ rfl) (fun _ ↦ rfl) (fun s ↦ (rotWm_unitary precZ_star s).1) precZW precA_deriv
      (hrot _ fun n s hs ↦ PhiOn_precHU hu hu' n hs) 0 3,
    nfDrift_rotating (A := precA) (W := rotWm precZ) (V₀ := precV) (Z := diagonal precZ) (μ := precμU u)
      (fun _ _ _ ↦ rfl) (fun _ ↦ rfl) (fun s ↦ (rotWm_unitary precZ_star s).1) precZW precA_deriv
      (hrot _ fun _ _ _ ↦ rfl) 0 3]
  simp only [PhiOn_precHU hu hu' _ (left_mem_Icc.mpr zero_le_one)]

theorem precμU_width (hu : 0 < u) (hu' : u < π) (p q : Fin 2) : |precμU u p - precμU u q| < 2 * π := by
  fin_cases p <;> fin_cases q <;> simp [precμU] <;> (try rw [abs_lt]) <;> (try constructor) <;>
    linarith [Real.pi_pos]

/-- The constant `K₁` at symbolic gap: the parallel frame `A_id = W V₀ E` gives the constant-rate value. -/
theorem nfDrift_three_precGap_parallel (hu : 0 < u) (hu' : u < π) :
    nfDrift (fun p _ ↦ precμU u p) (rpA precZ precV fun s ↦ s) (PhiOn (Icc 0 1) (fun s ↦ rotC precZ (precGU u) s)) 0 3 =
      (24 - 16 * Complex.sin (u : ℂ) ^ 2) / (125 * Complex.sin (u : ℂ) ^ 2) - 24 / (125 * (u : ℂ) ^ 2) := by
  rw [← nfDrift_three_precGap_on hu hu']
  have hframe : rpA precZ precV (fun s ↦ s) = fun s ↦ precA s * diagonal (fun p ↦ rpE precZ precV s p) := by
    funext s; rfl
  have hH : (fun s ↦ rotC precZ (precGU u) s) = precHU u := rfl
  rw [hframe, hH]
  have hconst : ∀ Φ : ℕ → ℝ → 𝕄₂, (∀ n, ∀ s ∈ Icc (0 : ℝ) 1, Φ n s = rotWm precZ s * Φ n 0 * star (rotWm precZ s)) →
      ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ (nfX (fun p _ ↦ precμU u p) (frameL precA Φ) n) (Icc 0 1) s := by
    intro Φ hΦ n s hs
    have hc := nfRes_const (lam := fun p _ ↦ precμU u p) (μ := precμU u) (fun _ _ _ ↦ rfl)
      (frameL_rotating (A := precA) (W := rotWm precZ) (V₀ := precV) (Z := diagonal precZ) (fun _ ↦ rfl)
        (fun s ↦ (rotWm_unitary precZ_star s).1) precZW precA_deriv hΦ)
    have hEq : EqOn (nfX (fun p _ ↦ precμU u p) (frameL precA Φ) n)
        (fun _ ↦ homSolve (precμU u) (rsRes (precμU u) (fun m ↦ star precV * Φ m 0 * precV -
          (if m = 1 then I • (star precV * diagonal precZ * precV) else 0)) n)) (Icc 0 1) := fun t ht ↦ by
      simp only [nfX, hc n t ht]
    exact (differentiableWithinAt_const _).congr hEq (hEq hs)
  have hrot : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, PhiOn (Icc 0 1) (precHU u) n s =
      rotWm precZ s * PhiOn (Icc 0 1) (precHU u) n 0 * star (rotWm precZ s) := fun n s hs ↦ by
    rw [PhiOn_precHU hu hu' n hs, PhiOn_precHU hu hu' n (left_mem_Icc.mpr zero_le_one), precHU,
      Phi_rotC precZ_star, rotC_eq_conj precZ_star]
  refine nfDrift_diagGauge (e' := fun p s ↦ rpE precZ precV s p * -rpD precZ precV p)
    (fun s _ ↦ ((hasDerivAt_rotWm s).mul_const precV).differentiableAt.differentiableWithinAt)
    (fun s _ ↦ (precA_unitary s).1)
    (fun p s _ ↦ (hasDerivAt_rpE_entry precZ precV p s).hasDerivWithinAt)
    (fun p s _ ↦ rpE_unit precZ_star s p)
    (hconst _ hrot) (hconst _ fun _ _ _ ↦ by simp) 0 3

/-- **The order-three drift of the reparametrized precessing family with symbolic gap.** For `0 < u < π` and every
smooth angle `φ` with `φ', φ''` vanishing at `0` and `1` (parallel eigenframe `A_φ`, eigenvalues `±u`):
`ω^{(3)}_0 = ((24 − 16 sin²u)/(125 sin²u) − 24/(125 u²)) ∫₀¹ φ'³`. -/
theorem nfDrift_three_flatGap (hu : 0 < u) (hu' : u < π) {φ φ₁ φ₂ φ₃ : ℝ → ℝ} (hφs : ContDiff ℝ ∞ φ)
    (hφ : ∀ s, HasDerivAt φ (φ₁ s) s) (hφ₁ : ∀ s, HasDerivAt φ₁ (φ₂ s) s) (hφ₂ : ∀ s, HasDerivAt φ₂ (φ₃ s) s)
    (hc₁ : Continuous φ₁) (hc₂ : Continuous φ₂) (hc₃ : Continuous φ₃)
    (h10 : φ₁ 0 = 0) (h11 : φ₁ 1 = 0) (h20 : φ₂ 0 = 0) (h21 : φ₂ 1 = 0) :
    nfDrift (fun p _ ↦ precμU u p) (rpA precZ precV φ) (PhiOn (Icc 0 1) (fun s ↦ rotC precZ (precGU u) (φ s))) 0 3 =
      ((24 - 16 * Complex.sin (u : ℂ) ^ 2) / (125 * Complex.sin (u : ℂ) ^ 2) - 24 / (125 * (u : ℂ) ^ 2)) *
        ((∫ s in (0 : ℝ)..1, φ₁ s ^ 3 : ℝ) : ℂ) := by
  obtain ⟨K, hK⟩ := nfDrift_reparam_three precZ_star precV_unitary (precV_diagU (u := u)).symm (precμU_inj hu)
    (precμU_width hu hu') 0
  have hid := hK (φ := fun s ↦ s) (φ₁ := fun _ ↦ 1) (φ₂ := fun _ ↦ 0) (φ₃ := fun _ ↦ 0) contDiff_id
    (fun s ↦ hasDerivAt_id s) (fun _ ↦ hasDerivAt_const _ _) (fun _ ↦ hasDerivAt_const _ _)
  rw [nfDrift_three_precGap_parallel hu hu'] at hid
  simp only [Complex.ofReal_one, one_pow, mul_one, Complex.ofReal_zero, mul_zero, add_zero,
    intervalIntegral.integral_const, sub_zero, one_smul] at hid
  rw [hK hφs hφ hφ₁ hφ₂, hid]
  set F : ℝ → ℂ := fun s ↦ K 1 * (((φ₁ s ^ 2 / 2 : ℝ)) : ℂ) + K 2 * ((φ₂ s : ℝ) : ℂ)
  have hF : ∀ s, HasDerivAt F (K 1 * (((φ₁ s : ℝ) : ℂ) * ((φ₂ s : ℝ) : ℂ)) + K 2 * ((φ₃ s : ℝ) : ℂ)) s := fun s ↦ by
    have h1 := ((((hφ₁ s).pow 2).div_const 2).ofReal_comp).const_mul (K 1)
    have h2 := (hφ₂ s).ofReal_comp.const_mul (K 2)
    convert h1.add h2 using 1
    push_cast; ring
  have hc1 : Continuous fun s ↦ K 0 * ((φ₁ s ^ 3 : ℝ) : ℂ) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (hc₁.pow 3))
  have hc2 : Continuous fun s ↦ K 1 * (((φ₁ s : ℝ) : ℂ) * ((φ₂ s : ℝ) : ℂ)) + K 2 * ((φ₃ s : ℝ) : ℂ) :=
    (continuous_const.mul ((Complex.continuous_ofReal.comp hc₁).mul (Complex.continuous_ofReal.comp hc₂))).add
      (continuous_const.mul (Complex.continuous_ofReal.comp hc₃))
  rw [show (fun s ↦ K 0 * ((φ₁ s : ℝ) : ℂ) ^ 3 + K 1 * (((φ₁ s : ℝ) : ℂ) * ((φ₂ s : ℝ) : ℂ)) +
      K 2 * ((φ₃ s : ℝ) : ℂ)) = fun s ↦ K 0 * ((φ₁ s ^ 3 : ℝ) : ℂ) +
      (K 1 * (((φ₁ s : ℝ) : ℂ) * ((φ₂ s : ℝ) : ℂ)) + K 2 * ((φ₃ s : ℝ) : ℂ)) by
    funext s; push_cast; ring]
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF s)
      (hc2.intervalIntegrable _ _), intervalIntegral.integral_ofReal]
  simp [F, h10, h11, h20, h21]

/-! ## The refutation of a gap-free order-three bound (normalform.tex prop:gapneeded3) -/

/-- The real factor `g(u) = (24 − 16 sin²u)/(125 sin²u) − 24/(125u²)`. -/
def gapF (u : ℝ) : ℝ := (24 - 16 * Real.sin u ^ 2) / (125 * Real.sin u ^ 2) - 24 / (125 * u ^ 2)

/-- `g(u) ≤ −16/875` on `(0, 1/2]`: the factor stays away from zero as the gap closes. -/
theorem gapF_le (hu : 0 < u) (hu' : u ≤ 1 / 2) : gapF u ≤ -16 / 875 := by
  have hs1 := Real.sin_gt_sub_cube hu (by linarith)
  have hs2 := Real.sin_lt hu
  set s := Real.sin u
  have hcub : 0 < u - u ^ 3 / 4 := by
    have h4 : u ^ 2 ≤ 1 / 4 := by nlinarith
    have h5 : u ^ 3 = u * u ^ 2 := by ring
    nlinarith
  have hs0 : 0 < s := by linarith
  -- `u² − s² ≤ u⁴/2` and `s² ≥ 7u²/8`
  have h1 : u ^ 2 - s ^ 2 ≤ u ^ 4 / 2 := by nlinarith
  have h2 : 7 * u ^ 2 / 8 ≤ s ^ 2 := by nlinarith
  have key : 7 * (u ^ 2 - s ^ 2) ≤ 4 * s ^ 2 * u ^ 2 := by nlinarith
  unfold gapF
  rw [div_sub_div _ _ (by positivity) (by positivity), div_le_iff₀ (by positivity)]
  nlinarith

/-- The gap family: eigenvalues `±u`, angle `u^{−1/3} φ_bump`. -/
def gapH (u : ℝ) (s : ℝ) : 𝕄₂ := rotC precZ (precGU u) (u ^ (-(1 / 3 : ℝ)) * bumpφ s)

theorem gapC_cube (hu : 0 < u) : (u ^ (-(1 / 3 : ℝ))) ^ 3 = u⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]; norm_num [Real.rpow_neg_one]

theorem gapC_ge_one (hu : 0 < u) (hu1 : u ≤ 1) : 1 ≤ u ^ (-(1 / 3 : ℝ)) :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu hu1 (by norm_num)

/-- **The drift of the gap family.** `ω^{(3)}_0 = g(u) u^{−1} ∫₀¹ φ_bump'³`. -/
theorem nfDrift_three_gapH (hu : 0 < u) (hu' : u < π) :
    nfDrift (fun p _ ↦ precμU u p) (rpA precZ precV fun s ↦ u ^ (-(1 / 3 : ℝ)) * bumpφ s)
      (PhiOn (Icc 0 1) (gapH u)) 0 3 = ((gapF u * u⁻¹ * ∫ s in (0 : ℝ)..1, bumpG s ^ 3 : ℝ) : ℂ) := by
  set c := u ^ (-(1 / 3 : ℝ))
  have hd2 : Continuous (deriv bumpG) := (contDiff_bumpG.iterate_deriv 1).continuous
  have hd3 : Continuous (deriv (deriv bumpG)) := (contDiff_bumpG.iterate_deriv 2).continuous
  have h := nfDrift_three_flatGap hu hu' (φ := fun s ↦ c * bumpφ s) (φ₁ := fun s ↦ c * bumpG s)
    (φ₂ := fun s ↦ c * deriv bumpG s) (φ₃ := fun s ↦ c * deriv (deriv bumpG) s)
    (contDiff_const.mul contDiff_bumpφ) (fun s ↦ (hasDerivAt_bumpφ s).const_mul c)
    (fun s ↦ (hasDerivAt_bumpG s).const_mul c) (fun s ↦ (hasDerivAt_deriv_bumpG s).const_mul c)
    (continuous_const.mul continuous_bumpG) (continuous_const.mul hd2) (continuous_const.mul hd3)
    (by simp [bumpG_eq_zero_of_le (le_refl 0)]) (by simp [bumpG_eq_zero_of_ge (le_refl 1)])
    (by simpa [iteratedDeriv_one] using Or.inr (iteratedDeriv_bumpG_zero 1))
    (by simpa [iteratedDeriv_one] using Or.inr (iteratedDeriv_bumpG_one 1))
  rw [show gapH u = fun s ↦ rotC precZ (precGU u) (c * bumpφ s) from rfl, h]
  have hI : (∫ s in (0 : ℝ)..1, (c * bumpG s) ^ 3) = c ^ 3 * ∫ s in (0 : ℝ)..1, bumpG s ^ 3 := by
    simp_rw [mul_pow]; exact intervalIntegral.integral_const_mul _ _
  rw [hI, gapC_cube hu, gapF]
  push_cast
  ring

theorem rotC_precZ_norm (X : 𝕄₂) (x : ℝ) : ‖rotC precZ X x‖ = ‖X‖ := by
  have hW := rotWm_unitary precZ_star x
  have hWs : star (star (rotWm precZ x)) * star (rotWm precZ x) = 1 := by rw [star_star]; exact hW.2
  rw [rotC_eq_conj precZ_star, Matrix.mul_assoc, norm_unitary_mul hW.1]
  exact CStarRing.norm_mul_coe_unitary X ⟨star (rotWm precZ x), Unitary.mem_iff.mpr ⟨hWs, by rw [star_star]; exact hW.1⟩⟩

theorem rotRho_precGU (j : ℕ) : rotRho precZ j (precGU u) = ((u : ℝ) : ℂ) • rotRho precZ j precN := by
  ext p q; simp [rotRho, precGU, mul_assoc]

theorem hasCompactSupport_bumpG : HasCompactSupport bumpG :=
  HasCompactSupport.intro isCompact_Icc fun x hx ↦ by
    rcases not_and_or.mp (show ¬ (0 ≤ x ∧ x ≤ 1) from hx) with h | h
    · exact bumpG_eq_zero_of_le (by linarith)
    · exact bumpG_eq_zero_of_ge (by linarith)

/-- **Uniform jet bounds.** One constant bounds `‖H_u^{(k)}(s)‖`, `k ≤ 3`, for all `u ∈ (0, 1]` and all `s`. -/
theorem gapH_jet_bound : ∃ M : ℝ, ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ s, ∀ k ≤ 3, ‖iteratedDeriv k (gapH u) s‖ ≤ M := by
  obtain ⟨B₁, hB₁⟩ := continuous_bumpG.bounded_above_of_compact_support hasCompactSupport_bumpG
  obtain ⟨B₂, hB₂⟩ := (contDiff_bumpG.iterate_deriv 1).continuous.bounded_above_of_compact_support
    hasCompactSupport_bumpG.deriv
  obtain ⟨B₃, hB₃⟩ := (contDiff_bumpG.iterate_deriv 2).continuous.bounded_above_of_compact_support
    hasCompactSupport_bumpG.deriv.deriv
  set B := max 1 (max B₁ (max B₂ B₃))
  have hB1 : 1 ≤ B := le_max_left _ _
  have hg : ∀ x, |bumpG x| ≤ B := fun x ↦ (hB₁ x).trans (by simp [B])
  have hg' : ∀ x, |deriv bumpG x| ≤ B := fun x ↦ by
    have := hB₂ x; simp only [Function.iterate_one, Real.norm_eq_abs] at this; exact this.trans (by simp [B])
  have hg'' : ∀ x, |deriv (deriv bumpG) x| ≤ B := fun x ↦ by
    have := hB₃ x; simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, Real.norm_eq_abs] at this
    exact this.trans (by simp [B])
  set N₁ := ‖rotRho precZ 1 precN‖
  set N₂ := ‖rotRho precZ 2 precN‖
  set N₃ := ‖rotRho precZ 3 precN‖
  refine ⟨1 + B * N₁ + B ^ 2 * N₂ + 3 * B ^ 2 * N₂ + B ^ 3 * N₃, fun u hu hu1 s k hk ↦ ?_⟩
  set c := u ^ (-(1 / 3 : ℝ))
  have hc1 : 1 ≤ c := gapC_ge_one hu hu1
  have hc3 : u * c ^ 3 = 1 := by rw [gapC_cube hu, mul_inv_cancel₀ hu.ne']
  have hc2 : u * c ^ 2 ≤ 1 := by nlinarith
  have hc1' : u * c ≤ 1 := by nlinarith
  have hn : ∀ j x, ‖rotC precZ (rotRho precZ j (precGU u)) x‖ = u * ‖rotRho precZ j precN‖ := fun j x ↦ by
    rw [rotC_precZ_norm, rotRho_precGU, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
  have N₁0 : 0 ≤ N₁ := norm_nonneg _
  have N₂0 : 0 ≤ N₂ := norm_nonneg _
  have N₃0 : 0 ≤ N₃ := norm_nonneg _
  have hφ : ∀ s, HasDerivAt (fun s ↦ c * bumpφ s) (c * bumpG s) s := fun s ↦ (hasDerivAt_bumpφ s).const_mul c
  have hφ₁ : ∀ s, HasDerivAt (fun s ↦ c * bumpG s) (c * deriv bumpG s) s := fun s ↦ (hasDerivAt_bumpG s).const_mul c
  have hφ₂ : ∀ s, HasDerivAt (fun s ↦ c * deriv bumpG s) (c * deriv (deriv bumpG) s) s :=
    fun s ↦ (hasDerivAt_deriv_bumpG s).const_mul c
  have hgs : |c * bumpG s| ≤ c * B := by rw [abs_mul, abs_of_pos (by linarith)]; exact mul_le_mul_of_nonneg_left (hg s) (by linarith)
  have hgs' : |c * deriv bumpG s| ≤ c * B := by rw [abs_mul, abs_of_pos (by linarith)]; exact mul_le_mul_of_nonneg_left (hg' s) (by linarith)
  have hgs'' : |c * deriv (deriv bumpG) s| ≤ c * B := by rw [abs_mul, abs_of_pos (by linarith)]; exact mul_le_mul_of_nonneg_left (hg'' s) (by linarith)
  rw [show gapH u = fun s ↦ rotC precZ (precGU u) (c * bumpφ s) from rfl]
  have hn1 : ∀ x, ‖rotC precZ (rotRho precZ 1 (precGU u)) x‖ = u * N₁ := fun x ↦ hn 1 x
  have hn2 : ∀ x, ‖rotC precZ (rotRho precZ 2 (precGU u)) x‖ = u * N₂ := fun x ↦ hn 2 x
  have hn3 : ∀ x, ‖rotC precZ (rotRho precZ 3 (precGU u)) x‖ = u * N₃ := fun x ↦ hn 3 x
  clear_value c B N₁ N₂ N₃
  clear hn
  have hB0' : (0 : ℝ) ≤ B := by linarith
  have hq1 : 0 ≤ B * N₁ := mul_nonneg hB0' N₁0
  have hq2 : 0 ≤ B ^ 2 * N₂ := mul_nonneg (pow_nonneg hB0' 2) N₂0
  have hq3 : 0 ≤ B ^ 3 * N₃ := mul_nonneg (pow_nonneg hB0' 3) N₃0
  interval_cases k
  · rw [iteratedDeriv_zero]; rw [rotC_precZ_norm, precGU, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
    nlinarith [precN_norm_le]
  · rw [iteratedDeriv_rotC_comp_one precZ (precGU u) hφ]
    simp only
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hn1]
    have : |c * bumpG s| * (u * N₁) ≤ B * N₁ := by
      calc |c * bumpG s| * (u * N₁) ≤ (c * B) * (u * N₁) := by gcongr
        _ = (u * c) * B * N₁ := by ring
        _ ≤ 1 * B * N₁ := by gcongr
        _ = B * N₁ := by ring
    nlinarith
  · rw [iteratedDeriv_rotC_comp_two precZ (precGU u) hφ hφ₁]
    simp only
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, hn1, hn2]
    have e1 : |c * deriv bumpG s| * (u * N₁) ≤ B * N₁ := by
      calc |c * deriv bumpG s| * (u * N₁) ≤ (c * B) * (u * N₁) := by gcongr
        _ = (u * c) * B * N₁ := by ring
        _ ≤ 1 * B * N₁ := by gcongr
        _ = B * N₁ := by ring
    have e2 : |c * bumpG s| ^ 2 * (u * N₂) ≤ B ^ 2 * N₂ := by
      calc |c * bumpG s| ^ 2 * (u * N₂) ≤ (c * B) ^ 2 * (u * N₂) := by gcongr
        _ = (u * c ^ 2) * B ^ 2 * N₂ := by ring
        _ ≤ 1 * B ^ 2 * N₂ := by gcongr
        _ = B ^ 2 * N₂ := by ring
    nlinarith [sq_nonneg B, pow_pos (by linarith : (0:ℝ) < B) 3]
  · rw [iteratedDeriv_rotC_comp_three precZ (precGU u) hφ hφ₁ hφ₂]
    simp only
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    rw [norm_smul, norm_smul, norm_smul, norm_pow, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, hn1, hn2, hn3]
    have h3 : ‖(3 : ℂ)‖ = 3 := by simp
    rw [h3]
    have hB0 : 0 ≤ B := by linarith
    have hcB : 0 ≤ c * B := by positivity
    have e1 : |c * deriv (deriv bumpG) s| * (u * N₁) ≤ B * N₁ := by
      have h1 := mul_le_mul_of_nonneg_right hgs'' (show 0 ≤ u * N₁ by positivity)
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1' hB0) N₁0
      calc _ ≤ (c * B) * (u * N₁) := h1
        _ = (u * c) * B * N₁ := by ring
        _ ≤ 1 * B * N₁ := h2
        _ = B * N₁ := by ring
    have e2 : 3 * |c * bumpG s| * |c * deriv bumpG s| * (u * N₂) ≤ 3 * B ^ 2 * N₂ := by
      have hab := mul_le_mul hgs hgs' (abs_nonneg _) hcB
      have h1 := mul_le_mul_of_nonneg_right hab (show 0 ≤ 3 * (u * N₂) by positivity)
      have h2 := mul_le_mul_of_nonneg_right hc2 (show 0 ≤ 3 * B ^ 2 * N₂ by positivity)
      calc _ = |c * bumpG s| * |c * deriv bumpG s| * (3 * (u * N₂)) := by ring
        _ ≤ (c * B) * (c * B) * (3 * (u * N₂)) := h1
        _ = (u * c ^ 2) * (3 * B ^ 2 * N₂) := by ring
        _ ≤ 1 * (3 * B ^ 2 * N₂) := h2
        _ = 3 * B ^ 2 * N₂ := by ring
    have e3 : |c * bumpG s| ^ 3 * (u * N₃) ≤ B ^ 3 * N₃ := by
      have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hgs 3) (show 0 ≤ u * N₃ by positivity)
      calc _ ≤ (c * B) ^ 3 * (u * N₃) := h1
        _ = (u * c ^ 3) * B ^ 3 * N₃ := by ring
        _ = B ^ 3 * N₃ := by rw [hc3]; ring
    linarith

/-- Flat ends of the gap family. -/
theorem gapH_flat {k : ℕ} (hk : 1 ≤ k) : iteratedDeriv k (gapH u) 0 = 0 ∧ iteratedDeriv k (gapH u) 1 = 0 :=
  ⟨iteratedDeriv_comp_bumpφ_zero (c := fun x ↦ rotC precZ (precGU u) (u ^ (-(1 / 3 : ℝ)) * x))
      ((contDiff_rotC precZ_star _).comp (contDiff_const.mul contDiff_id)) hk,
    iteratedDeriv_comp_bumpφ_one (c := fun x ↦ rotC precZ (precGU u) (u ^ (-(1 / 3 : ℝ)) * x))
      ((contDiff_rotC precZ_star _).comp (contDiff_const.mul contDiff_id)) hk⟩

/-- **(F2)(e) at order three: no gap-free bound, in Lean** (normalform.tex prop:gapneeded3). The flat-ended
two-level family `gapH u` (`0 < u ≤ 1/2`, eigenvalues `±u`, so spectrum in `[−1, 1]`, the only transition `±2u`
at distance `≥ 2π − 1` from `2π(ℤ∖0)`, parallel eigenframe) has its first three derivatives bounded by one constant
`M` independent of `u`, yet its order-three drift number is unbounded as the gap `2u → 0`. -/
theorem nfDrift_three_gap_unbounded :
    ∃ M : ℝ, (∀ u : ℝ, 0 < u → u ≤ 1 → ∀ s, ∀ k ≤ 3, ‖iteratedDeriv k (gapH u) s‖ ≤ M) ∧
      ∀ C : ℝ, ∃ u : ℝ, 0 < u ∧ u ≤ 1 / 2 ∧
        C < ‖nfDrift (fun p _ ↦ precμU u p) (rpA precZ precV fun s ↦ u ^ (-(1 / 3 : ℝ)) * bumpφ s)
          (PhiOn (Icc 0 1) (gapH u)) 0 3‖ := by
  obtain ⟨M, hM⟩ := gapH_jet_bound
  refine ⟨M, hM, fun C ↦ ?_⟩
  set J := ∫ s in (0 : ℝ)..1, bumpG s ^ 3
  have hJ : 0 < J := integral_bumpG_cube_pos
  set a := 16 / 875 * J
  have ha : 0 < a := by positivity
  set u := min (1 / 2) (a / (|C| + 1))
  have hu : 0 < u := lt_min (by norm_num) (by positivity)
  have hu2 : u ≤ 1 / 2 := min_le_left _ _
  have hua : u ≤ a / (|C| + 1) := min_le_right _ _
  refine ⟨u, hu, hu2, ?_⟩
  rw [nfDrift_three_gapH hu (by linarith [Real.pi_gt_three]), Complex.norm_real, Real.norm_eq_abs]
  have hg := gapF_le hu hu2
  have hval : gapF u * u⁻¹ * J ≤ -(a / u) := by
    rw [show -(a / u) = (-16 / 875) * u⁻¹ * J by simp [a, div_eq_mul_inv]; ring]
    gcongr
  have hau : |C| + 1 ≤ a / u := by rw [le_div_iff₀ hu]; rw [le_div_iff₀ (by positivity)] at hua; linarith
  rw [abs_of_neg (by linarith [abs_nonneg C])]
  linarith [le_abs_self C]

end RoundedClocksExt
