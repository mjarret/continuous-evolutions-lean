/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDiscreteNFResidual

/-!
# Target G3: the residual of the truncated discrete normal form, Taylor part

normalform.tex, `eq:omegadnf`. `dnf_poly_residual_le` bounds the step residual once the overlap and the shifted gauge
are replaced by their order-`K` Taylor polynomials. Here the Taylor remainders are added back:

* `norm_shift_sub_taylor_le`: for a `C^{K+1}` matrix function `f`, `‖f(s+ε) − Σ_{j≤K} εʲ f^{(j)}(s)/j!‖ ≤ ε^{K+1} C/K!`
  for `0 ≤ ε ≤ 1`, with `C` a bound of `‖f^{(K+1)}‖` on `[s, s+1]`;
* `norm_overlap_sub_taylor_le`: the same for the overlap `A(s+ε)†A(s)` of an eigenframe `A`, whose Taylor
  coefficients are `dnfOverlap A n s = (A^{(n)}(s))†A(s)/n!`;
* `dnf_step_residual_le`: the step residual of the order-`K` truncated discrete normal form with the exact overlap and
  the exact shifted gauge `Σ_k εᵏ Y_k(s+ε)` is `≤ ε^{K+1} C(s)` for `0 ≤ ε ≤ 1`, at every non-aliased point `s`,
  for a unitary `C^{K+1}` eigenframe and gauge coefficients that are `C^{K+1}`.

Not here: uniformity of `C(s)` in `s ∈ [0,1]`, and the smoothness of the gauge coefficients `Y_k` (an input here).
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff Nat
open Complex Set Real Matrix

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The order-`K` Taylor polynomial of `f` at `s`, evaluated at the increment `ε`. -/
def taylorShift (f : ℝ → 𝕄) (K : ℕ) (s ε : ℝ) : 𝕄 :=
  ∑ j ∈ Finset.range (K + 1), ε ^ j • ((((j ! : ℕ) : ℝ) : ℂ)⁻¹ • iteratedDeriv j f s)

/-- **Taylor remainder of a shifted matrix function.** -/
theorem norm_shift_sub_taylor_le {f : ℝ → 𝕄} {K : ℕ} (hf : ContDiff ℝ (K + 1) f) (s : ℝ) {C ε : ℝ}
    (hC : ∀ y ∈ Icc s (s + 1), ‖iteratedDeriv (K + 1) f y‖ ≤ C) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ‖f (s + ε) - taylorShift f K s ε‖ ≤ ε ^ (K + 1) * (C / K !) := by
  have hab : s < s + 1 := by linarith
  have hU : UniqueDiffOn ℝ (Icc s (s + 1)) := uniqueDiffOn_Icc hab
  have hw : ∀ j ≤ K + 1, ∀ y ∈ Icc s (s + 1),
      iteratedDerivWithin j f (Icc s (s + 1)) y = iteratedDeriv j f y := fun j hj y hy ↦
    iteratedDerivWithin_eq_iteratedDeriv hU ((hf.of_le (by exact_mod_cast hj)).contDiffAt) hy
  have hx : s + ε ∈ Icc s (s + 1) := ⟨by linarith, by linarith⟩
  have hT := taylor_mean_remainder_bound hab.le hf.contDiffOn hx
    (fun y hy ↦ (hw (K + 1) le_rfl y hy).symm ▸ hC y hy)
  have hTay : taylorWithinEval f K (Icc s (s + 1)) s (s + ε) = taylorShift f K s ε := by
    rw [taylor_within_apply, taylorShift]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j ≤ K + 1 := by simp at hj; omega
    rw [hw j hj' s (left_mem_Icc.mpr hab.le), add_sub_cancel_left, ← Complex.ofReal_inv, Complex.coe_smul,
      smul_smul, mul_comm]
  rw [hTay, add_sub_cancel_left] at hT
  calc _ ≤ C * ε ^ (K + 1) / K ! := hT
    _ = ε ^ (K + 1) * (C / K !) := by ring

/-- Real powers of a nonnegative `ε ≤ 1` do not increase the norm of a truncated series. -/
theorem norm_sum_pow_smul_le (a : ℕ → 𝕄) (K : ℕ) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ‖∑ k ∈ Finset.range (K + 1), ε ^ k • a k‖ ≤ ∑ k ∈ Finset.range (K + 1), ‖a k‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_smul, norm_pow, Real.norm_of_nonneg h0]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ h0 h1)

/-- **Taylor remainder of the overlap.** -/
theorem norm_overlap_sub_taylor_le {A : ℝ → 𝕄} {K : ℕ} (hA : ContDiff ℝ (K + 1) A) (s : ℝ) {C ε : ℝ}
    (hC : ∀ y ∈ Icc s (s + 1), ‖iteratedDeriv (K + 1) A y‖ ≤ C) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ‖(A (s + ε))ᴴ * A s - ∑ n ∈ Finset.range (K + 1), ε ^ n • dnfOverlap A n s‖ ≤
      ε ^ (K + 1) * (C / K ! * ‖A s‖) := by
  have hsum : ∑ n ∈ Finset.range (K + 1), ε ^ n • dnfOverlap A n s = (taylorShift A K s ε)ᴴ * A s := by
    rw [taylorShift, conjTranspose_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [dnfOverlap, conjTranspose_smul, star_trivial, smul_mul_assoc, Complex.star_def, map_inv₀,
      Complex.conj_ofReal]
  rw [hsum, ← sub_mul, ← conjTranspose_sub, ← mul_assoc]
  refine (norm_mul_le _ _).trans ?_
  rw [l2_opNorm_conjTranspose]
  exact mul_le_mul_of_nonneg_right (norm_shift_sub_taylor_le hA s hC h0 h1) (norm_nonneg _)

/-- Three-term splitting of a step residual. -/
theorem norm_step_sub_le (O O' E B Bp Bp' D : 𝕄) :
    ‖O * E * B - Bp * E * D‖ ≤ ‖O' * E * B - Bp' * E * D‖ + ‖O - O'‖ * ‖E‖ * ‖B‖ + ‖Bp - Bp'‖ * ‖E‖ * ‖D‖ := by
  have h : O * E * B - Bp * E * D = (O' * E * B - Bp' * E * D) + (O - O') * E * B - (Bp - Bp') * E * D := by
    noncomm_ring
  rw [h]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)
  · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

/-- The doubly indexed Taylor polynomial of the shifted gauge is the sum of the Taylor polynomials of its
coefficients. -/
theorem sum_taylorShift_eq (Y : ℕ → ℝ → 𝕄) (K : ℕ) (s ε : ℝ) :
    ∑ k ∈ Finset.range (K + 1), ε ^ k • taylorShift (Y k) K s ε =
      ∑ x ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1), ε ^ (x.1 + x.2) •
        ((((x.2).factorial : ℝ) : ℂ)⁻¹ • iteratedDeriv x.2 (Y x.1) s) := by
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [taylorShift, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, pow_add]

/-- **The step residual of the truncated discrete normal form is `O(ε^{K+1})`.** Let `A` be a unitary `C^{K+1}`
eigenframe, `O_n` the Taylor coefficients of its overlap, and suppose the gauge coefficients `Y_k = dnfY lam O k`,
`k ≤ K`, are `C^{K+1}`. At a non-aliased point `s`, for `0 ≤ ε ≤ 1`, the exact step residual
`A(s+ε)†A(s) E B̂(s) − (Σ_k εᵏ Y_k(s+ε)) E D̂(s)` is at most `ε^{K+1}` times an explicit constant depending on `s`
(bounds of the `(K+1)`-st derivatives on `[s, s+1]` and the coefficients at `s`). -/
theorem dnf_step_residual_le (lam : Fin d → ℝ → ℝ) {A : ℝ → 𝕄} {K : ℕ} (hAu : ∀ s, (A s)ᴴ * A s = 1)
    (hA : ContDiff ℝ (K + 1) A) (hY : ∀ k ∈ Finset.range (K + 1), ContDiff ℝ (K + 1) (dnfY lam (dnfOverlap A) k))
    (s : ℝ) (hNA : ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1) {CA : ℝ} (CY : ℕ → ℝ)
    (hCA : ∀ y ∈ Icc s (s + 1), ‖iteratedDeriv (K + 1) A y‖ ≤ CA)
    (hCY : ∀ k ∈ Finset.range (K + 1), ∀ y ∈ Icc s (s + 1), ‖iteratedDeriv (K + 1) (dnfY lam (dnfOverlap A) k) y‖ ≤ CY k)
    {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ‖(A (s + ε))ᴴ * A s * dnfE lam s *
          (∑ k ∈ Finset.range (K + 1), ε ^ k • dnfY lam (dnfOverlap A) k s) -
        (∑ k ∈ Finset.range (K + 1), ε ^ k • dnfY lam (dnfOverlap A) k (s + ε)) * dnfE lam s *
          (∑ l ∈ Finset.range (K + 1), ε ^ l • dnfD lam (dnfOverlap A) l s)‖ ≤
      ε ^ (K + 1) * ((∑ x ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1),
          ‖dnfOverlap A x.1 s * dnfE lam s * dnfY lam (dnfOverlap A) x.2 s‖ +
        ∑ y ∈ (Finset.range (K + 1) ×ˢ Finset.range (K + 1)) ×ˢ Finset.range (K + 1),
          ‖((((y.1.2).factorial : ℝ) : ℂ)⁻¹ • iteratedDeriv y.1.2 (dnfY lam (dnfOverlap A) y.1.1) s) *
            dnfE lam s * dnfD lam (dnfOverlap A) y.2 s‖) +
        CA / K ! * ‖A s‖ * ‖dnfE lam s‖ * ∑ k ∈ Finset.range (K + 1), ‖dnfY lam (dnfOverlap A) k s‖ +
        (∑ k ∈ Finset.range (K + 1), CY k / K !) * ‖dnfE lam s‖ *
          ∑ l ∈ Finset.range (K + 1), ‖dnfD lam (dnfOverlap A) l s‖) := by
  set O := dnfOverlap A
  set Y := dnfY lam O
  set E := dnfE lam s
  have hpoly := dnf_poly_residual_le lam (funext (dnfOverlap_zero A hAu)) K s hNA h0 h1
  rw [← sum_taylorShift_eq] at hpoly
  refine (norm_step_sub_le _ (∑ n ∈ Finset.range (K + 1), ε ^ n • O n s) E _ _
    (∑ k ∈ Finset.range (K + 1), ε ^ k • taylorShift (Y k) K s ε) _).trans ?_
  have hO := norm_overlap_sub_taylor_le hA s hCA h0 h1
  have hB := norm_sum_pow_smul_le (fun k ↦ Y k s) K h0 h1
  have hD := norm_sum_pow_smul_le (fun l ↦ dnfD lam O l s) K h0 h1
  have hBp : ‖∑ k ∈ Finset.range (K + 1), ε ^ k • Y k (s + ε) -
      ∑ k ∈ Finset.range (K + 1), ε ^ k • taylorShift (Y k) K s ε‖ ≤
        ε ^ (K + 1) * ∑ k ∈ Finset.range (K + 1), CY k / K ! := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    rw [← smul_sub, norm_smul, norm_pow, Real.norm_of_nonneg h0]
    calc ε ^ k * ‖Y k (s + ε) - taylorShift (Y k) K s ε‖ ≤ 1 * (ε ^ (K + 1) * (CY k / K !)) :=
          mul_le_mul (pow_le_one₀ h0 h1) (norm_shift_sub_taylor_le (hY k hk) s (hCY k hk) h0 h1)
            (norm_nonneg _) zero_le_one
      _ = ε ^ (K + 1) * (CY k / K !) := one_mul _
  have hE := norm_nonneg E
  have hεK : 0 ≤ ε ^ (K + 1) := by positivity
  have hAs := norm_nonneg (A s)
  have hCA0 : 0 ≤ CA := (norm_nonneg _).trans (hCA s (left_mem_Icc.mpr (by linarith)))
  have hCY0 : 0 ≤ ∑ k ∈ Finset.range (K + 1), CY k / K ! := Finset.sum_nonneg fun k hk ↦
    div_nonneg ((norm_nonneg _).trans (hCY k hk s (left_mem_Icc.mpr (by linarith)))) (by positivity)
  have h2 : ‖(A (s + ε))ᴴ * A s - ∑ n ∈ Finset.range (K + 1), ε ^ n • O n s‖ * ‖E‖ *
      ‖∑ k ∈ Finset.range (K + 1), ε ^ k • Y k s‖ ≤
        ε ^ (K + 1) * (CA / K ! * ‖A s‖ * ‖E‖ * ∑ k ∈ Finset.range (K + 1), ‖Y k s‖) := by
    calc _ ≤ ε ^ (K + 1) * (CA / K ! * ‖A s‖) * ‖E‖ * ∑ k ∈ Finset.range (K + 1), ‖Y k s‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_right hO hE) hB (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have h3 : ‖∑ k ∈ Finset.range (K + 1), ε ^ k • Y k (s + ε) -
      ∑ k ∈ Finset.range (K + 1), ε ^ k • taylorShift (Y k) K s ε‖ * ‖E‖ *
        ‖∑ l ∈ Finset.range (K + 1), ε ^ l • dnfD lam O l s‖ ≤
        ε ^ (K + 1) * ((∑ k ∈ Finset.range (K + 1), CY k / K !) * ‖E‖ *
          ∑ l ∈ Finset.range (K + 1), ‖dnfD lam O l s‖) := by
    calc _ ≤ ε ^ (K + 1) * (∑ k ∈ Finset.range (K + 1), CY k / K !) * ‖E‖ *
          ∑ l ∈ Finset.range (K + 1), ‖dnfD lam O l s‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_right hBp hE) hD (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have := add_le_add (add_le_add hpoly h2) h3
  linarith

end RoundedClocksExt
