/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersLinearClock
public import RoundedClocksExt.AllOrdersDiscreteNFUniform
public import RoundedClocksExt.AllOrdersDiscreteNFPerturb

/-!
# Target G3: the step residual of the truncated clock amplitudes (normalform.tex sec:linamp)

The residual estimates of the discrete normal form (`dnf_poly_residual_le`, `dnf_step_residual_le`,
`dnf_step_residual_uniform`) use only the identity of every order. Here they are restated for an arbitrary
coefficient family `(Y, D)` satisfying that identity (`gen_*`), and applied to the linear clock amplitudes
`Z = linClockAmp` with `D ≡ 1`:

  `‖A(s+ε)†A(s) E(s) Ẑ_K(s) − Ẑ_K(s+ε) E(s)‖ ≤ C ε^{K+1}`   uniformly for `s ∈ [0,1]`, `0 ≤ ε ≤ 1`

(`linClock_step_residual_uniform`), the input of the discrete Duhamel (telescoping) estimate.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff Nat
open Complex Set Real Matrix

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `dnf_poly_residual_le` for any coefficient family satisfying the identity of every order up to `K`. -/
theorem gen_poly_residual_le (lam : Fin d → ℝ → ℝ) {O Y D : ℕ → ℝ → 𝕄} (K : ℕ) (s : ℝ)
    (hid : ∀ m ≤ K, dnfLhs lam O Y m s = dnfRhs lam Y D m s) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ‖(∑ n ∈ Finset.range (K + 1), ε ^ n • O n s) * dnfE lam s *
          (∑ k ∈ Finset.range (K + 1), ε ^ k • Y k s) -
        (∑ x ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1), ε ^ (x.1 + x.2) •
            ((((x.2).factorial : ℝ) : ℂ)⁻¹ • iteratedDeriv x.2 (Y x.1) s)) * dnfE lam s *
          (∑ l ∈ Finset.range (K + 1), ε ^ l • D l s)‖ ≤
      ε ^ (K + 1) * (∑ x ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1),
          ‖O x.1 s * dnfE lam s * Y x.2 s‖ +
        ∑ y ∈ (Finset.range (K + 1) ×ˢ Finset.range (K + 1)) ×ˢ Finset.range (K + 1),
          ‖((((y.1.2).factorial : ℝ) : ℂ)⁻¹ • iteratedDeriv y.1.2 (Y y.1.1) s) * dnfE lam s *
            D y.2 s‖) := by
  rw [sum_pow_mul_mul_sum_pow (fun n ↦ O n s) (fun k ↦ Y k s),
    sum_pow2_mul_mul_sum_pow (fun k j ↦ (((j.factorial : ℝ) : ℂ)⁻¹ • iteratedDeriv j (Y k) s))
      (fun l ↦ D l s)]
  have hfib : ∀ m ≤ K,
      ∑ x ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1) with x.1 + x.2 = m, O x.1 s * dnfE lam s * Y x.2 s =
        ∑ y ∈ (Finset.range (K + 1) ×ˢ Finset.range (K + 1)) ×ˢ Finset.range (K + 1) with y.1.1 + y.1.2 + y.2 = m,
          ((((y.1.2).factorial : ℝ) : ℂ)⁻¹ • iteratedDeriv y.1.2 (Y y.1.1) s) * dnfE lam s *
            D y.2 s := by
    intro m hm
    rw [dnf_fiber_lhs lam O (Y) hm s, dnf_fiber_rhs lam (Y) (D) hm s]
    exact hid m hm
  exact norm_sum_pow_sub_le (Finset.range (K + 1) ×ˢ Finset.range (K + 1))
    ((Finset.range (K + 1) ×ˢ Finset.range (K + 1)) ×ˢ Finset.range (K + 1))
    (fun x ↦ x.1 + x.2) (fun y ↦ y.1.1 + y.1.2 + y.2)
    (fun x ↦ O x.1 s * dnfE lam s * Y x.2 s)
    (fun y ↦ ((((y.1.2).factorial : ℝ) : ℂ)⁻¹ • iteratedDeriv y.1.2 (Y y.1.1) s) * dnfE lam s *
      D y.2 s) K h0 h1 hfib

/-- `dnf_step_residual_le` for any coefficient family satisfying the identity of every order up to `K`. -/
theorem gen_step_residual_le (lam : Fin d → ℝ → ℝ) {A : ℝ → 𝕄} {Y D : ℕ → ℝ → 𝕄} {K : ℕ}
    (hA : ContDiff ℝ (K + 1) A) (hY : ∀ k ∈ Finset.range (K + 1), ContDiff ℝ (K + 1) (Y k))
    (s : ℝ) (hid : ∀ m ≤ K, dnfLhs lam (dnfOverlap A) Y m s = dnfRhs lam Y D m s) {CA : ℝ} (CY : ℕ → ℝ)
    (hCA : ∀ y ∈ Icc s (s + 1), ‖iteratedDeriv (K + 1) A y‖ ≤ CA)
    (hCY : ∀ k ∈ Finset.range (K + 1), ∀ y ∈ Icc s (s + 1), ‖iteratedDeriv (K + 1) (Y k) y‖ ≤ CY k)
    {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ‖(A (s + ε))ᴴ * A s * dnfE lam s *
          (∑ k ∈ Finset.range (K + 1), ε ^ k • Y k s) -
        (∑ k ∈ Finset.range (K + 1), ε ^ k • Y k (s + ε)) * dnfE lam s *
          (∑ l ∈ Finset.range (K + 1), ε ^ l • D l s)‖ ≤
      ε ^ (K + 1) * ((∑ x ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1),
          ‖dnfOverlap A x.1 s * dnfE lam s * Y x.2 s‖ +
        ∑ y ∈ (Finset.range (K + 1) ×ˢ Finset.range (K + 1)) ×ˢ Finset.range (K + 1),
          ‖((((y.1.2).factorial : ℝ) : ℂ)⁻¹ • iteratedDeriv y.1.2 (Y y.1.1) s) *
            dnfE lam s * D y.2 s‖) +
        CA / K ! * ‖A s‖ * ‖dnfE lam s‖ * ∑ k ∈ Finset.range (K + 1), ‖Y k s‖ +
        (∑ k ∈ Finset.range (K + 1), CY k / K !) * ‖dnfE lam s‖ *
          ∑ l ∈ Finset.range (K + 1), ‖D l s‖) := by
  set O := dnfOverlap A
  set E := dnfE lam s
  have hpoly := gen_poly_residual_le lam K s hid h0 h1
  rw [← sum_taylorShift_eq] at hpoly
  refine (norm_step_sub_le _ (∑ n ∈ Finset.range (K + 1), ε ^ n • O n s) E _ _
    (∑ k ∈ Finset.range (K + 1), ε ^ k • taylorShift (Y k) K s ε) _).trans ?_
  have hO := norm_overlap_sub_taylor_le hA s hCA h0 h1
  have hB := norm_sum_pow_smul_le (fun k ↦ Y k s) K h0 h1
  have hD := norm_sum_pow_smul_le (fun l ↦ D l s) K h0 h1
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
        ‖∑ l ∈ Finset.range (K + 1), ε ^ l • D l s‖ ≤
        ε ^ (K + 1) * ((∑ k ∈ Finset.range (K + 1), CY k / K !) * ‖E‖ *
          ∑ l ∈ Finset.range (K + 1), ‖D l s‖) := by
    calc _ ≤ ε ^ (K + 1) * (∑ k ∈ Finset.range (K + 1), CY k / K !) * ‖E‖ *
          ∑ l ∈ Finset.range (K + 1), ‖D l s‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_right hBp hE) hD (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have := add_le_add (add_le_add hpoly h2) h3
  linarith

/-- `dnf_step_residual_uniform` for any coefficient family satisfying the identity on `[0,1]`. -/
theorem gen_step_residual_uniform (lam : Fin d → ℝ → ℝ) (hlam : ∀ p, Continuous (lam p)) {A : ℝ → 𝕄}
    {Y D : ℕ → ℝ → 𝕄} {K : ℕ} (hA : ContDiff ℝ (K + 1) A)
    (hDc : ∀ l ≤ K, Continuous (D l))
    (hid : ∀ s ∈ Icc (0 : ℝ) 1, ∀ m ≤ K, dnfLhs lam (dnfOverlap A) Y m s = dnfRhs lam Y D m s)
    (hY : ∀ k ∈ Finset.range (K + 1), ContDiff ℝ (K + 1) (Y k)) :
    ∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
        ‖(A (s + ε))ᴴ * A s * dnfE lam s *
              (∑ k ∈ Finset.range (K + 1), ε ^ k • Y k s) -
            (∑ k ∈ Finset.range (K + 1), ε ^ k • Y k (s + ε)) * dnfE lam s *
              (∑ l ∈ Finset.range (K + 1), ε ^ l • D l s)‖ ≤ ε ^ (K + 1) * C := by
  set O := dnfOverlap A
  have hE := continuous_dnfE hlam
  have hYj : ∀ k ∈ Finset.range (K + 1), ∀ j ≤ K + 1, Continuous (iteratedDeriv j (Y k)) := fun k hk j hj ↦
    (hY k hk).continuous_iteratedDeriv j (by exact_mod_cast hj)
  obtain ⟨CA, hCA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (hA.continuous_iteratedDeriv (K + 1) (by exact_mod_cast le_rfl)).continuousOn
  have hCYex : ∀ k ∈ Finset.range (K + 1), ∃ c : ℝ, ∀ y ∈ Icc (0 : ℝ) 2, ‖iteratedDeriv (K + 1) (Y k) y‖ ≤ c :=
    fun k hk ↦ isCompact_Icc.exists_bound_of_continuousOn (hYj k hk (K + 1) le_rfl).continuousOn
  choose! CY hCY using hCYex
  have hg : Continuous fun s ↦ (∑ x ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1),
          ‖O x.1 s * dnfE lam s * Y x.2 s‖ +
        ∑ y ∈ (Finset.range (K + 1) ×ˢ Finset.range (K + 1)) ×ˢ Finset.range (K + 1),
          ‖((((y.1.2).factorial : ℝ) : ℂ)⁻¹ • iteratedDeriv y.1.2 (Y y.1.1) s) * dnfE lam s * D y.2 s‖) +
        CA / K ! * ‖A s‖ * ‖dnfE lam s‖ * ∑ k ∈ Finset.range (K + 1), ‖Y k s‖ +
        (∑ k ∈ Finset.range (K + 1), CY k / K !) * ‖dnfE lam s‖ * ∑ l ∈ Finset.range (K + 1), ‖D l s‖ := by
    refine (((continuous_finset_sum _ fun x hx ↦ ?_).add (continuous_finset_sum _ fun y hy ↦ ?_)).add
      ((((continuous_const.mul hA.continuous.norm).mul hE.norm)).mul
        (continuous_finset_sum _ fun k hk ↦ ?_))).add
      ((continuous_const.mul hE.norm).mul (continuous_finset_sum _ fun l hl ↦ ?_))
    · obtain ⟨h1, h2⟩ := Finset.mem_product.mp hx
      have h1' := Finset.mem_range.mp h1
      exact (((continuous_dnfOverlap hA (by omega)).mul hE).mul (hY x.2 h2).continuous).norm
    · obtain ⟨h12, h3⟩ := Finset.mem_product.mp hy
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp h12
      have h2' := Finset.mem_range.mp h2
      have h3' := Finset.mem_range.mp h3
      exact ((((hYj y.1.1 h1 y.1.2 (by omega)).const_smul _).mul hE).mul (hDc y.2 (by omega))).norm
    · exact (hY k hk).continuous.norm
    · have hl' := Finset.mem_range.mp hl
      exact (hDc l (by omega)).norm
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨M, fun s hs ε h0 h1 ↦ ?_⟩
  have hsub : ∀ y ∈ Icc s (s + 1), y ∈ Icc (0 : ℝ) 2 := fun y hy ↦
    ⟨by linarith [hs.1, hy.1], by linarith [hs.2, hy.2]⟩
  refine (gen_step_residual_le lam hA hY s (hid s hs) CY (fun y hy ↦ hCA y (hsub y hy))
    (fun k hk y hy ↦ hCY k hk y (hsub y hy)) h0 h1).trans
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) (by positivity))
  have := hM s hs
  rwa [Real.norm_eq_abs] at this

theorem continuous_dnfDelta (l : ℕ) : Continuous (dnfDelta (d := d) l) := continuous_const

theorem linClockAmp_dnf_identity_all {lam : Fin d → ℝ → ℝ} (hlam : ∀ p, ContDiff ℝ ∞ (lam p)) {O : ℕ → ℝ → 𝕄}
    (hO : ∀ n, ContDiff ℝ ∞ (O n)) (hO0 : O 0 = fun _ ↦ 1) (hO1 : ∀ s p, O 1 s p p = 0)
    (hNA : ∀ s, ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1) (m : ℕ) (s : ℝ) :
    dnfLhs lam O (linClockAmp lam O) m s = dnfRhs lam (linClockAmp lam O) dnfDelta m s := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [dnfLhs, dnfRhs, dnfTerm, hO0, linClockAmp_zero, dnfDelta]
  · exact linClockAmp_dnf_identity hlam hO hO0 hO1 hNA hm s

/-- **The truncated clock amplitudes solve the step equation to order `K`, uniformly.** Smooth eigenvalues, a smooth
unitary eigenframe `A` whose overlap `A(s+ε)†A(s)` has first Taylor coefficient with zero diagonal (a parallel frame),
non-aliasing at every point: there is `C` with
`‖A(s+ε)†A(s) E(s) Ẑ_K(s) − Ẑ_K(s+ε) E(s)‖ ≤ ε^{K+1} C` for `s ∈ [0,1]`, `0 ≤ ε ≤ 1`. -/
theorem linClock_step_residual_uniform {lam : Fin d → ℝ → ℝ} (hlam : ∀ p, ContDiff ℝ ∞ (lam p)) {A : ℝ → 𝕄}
    (hAu : ∀ s, (A s)ᴴ * A s = 1) (hA : ContDiff ℝ ∞ A) (hpar : ∀ s p, dnfOverlap A 1 s p p = 0)
    (hNA : ∀ s, ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1) (K : ℕ) :
    ∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
      ‖(A (s + ε))ᴴ * A s * dnfE lam s *
            (∑ k ∈ Finset.range (K + 1), ε ^ k • linClockAmp lam (dnfOverlap A) k s) -
          (∑ k ∈ Finset.range (K + 1), ε ^ k • linClockAmp lam (dnfOverlap A) k (s + ε)) * dnfE lam s‖ ≤
        ε ^ (K + 1) * C := by
  obtain ⟨C, hC⟩ := gen_step_residual_uniform lam (fun p ↦ (hlam p).continuous) (Y := linClockAmp lam (dnfOverlap A))
    (D := dnfDelta) (K := K) (hA.of_le (by exact_mod_cast le_top)) (fun l _ ↦ continuous_dnfDelta l)
    (fun s _ m _ ↦ linClockAmp_dnf_identity_all hlam (contDiff_dnfOverlap hA)
      (funext (dnfOverlap_zero A hAu)) hpar hNA m s)
    (fun k _ ↦ (contDiff_linClockAmp hlam (contDiff_dnfOverlap hA) hNA k).of_le (by exact_mod_cast le_top))
  refine ⟨C, fun s hs ε h0 h1 ↦ ?_⟩
  have hD : ∑ l ∈ Finset.range (K + 1), ε ^ l • dnfDelta (d := d) l s = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [dnfDelta]
    · intro l _ hl; simp [dnfDelta, hl]
    · intro h; simp at h
  have := hC s hs ε h0 h1
  rwa [hD, Matrix.mul_one] at this

/-- The step `E(s) = e^{−iΛ(s)}` is unitary. -/
theorem dnfE_mem_unitary (lam : Fin d → ℝ → ℝ) (s : ℝ) : dnfE lam s ∈ unitary 𝕄 := by
  rw [← Matrix.unitaryGroup, Matrix.mem_unitaryGroup_iff']
  ext p q
  simp only [dnfE, Matrix.star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
    Matrix.one_apply, diagonal_apply]
  split_ifs with h
  · simp only [Pi.star_apply, RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp
  · rfl

/-- **Discrete Duhamel for the clock amplitudes.** Under the hypotheses of `linClock_step_residual_uniform`, with
`N` steps of size `ε = 1/N` on the grid `s_k = k/N`, the clock in the frames is `Ẑ_K(1) ∏_k E(s_k)` up to
`C N^{-K}`: `‖(∏_k A(s_{k+1})†A(s_k)E(s_k)) Ẑ_K(0) − Ẑ_K(1) ∏_k E(s_k)‖ ≤ C / N^K`. -/
theorem linClock_telescope {lam : Fin d → ℝ → ℝ} (hlam : ∀ p, ContDiff ℝ ∞ (lam p)) {A : ℝ → 𝕄}
    (hAu : ∀ s, (A s)ᴴ * A s = 1) (hA : ContDiff ℝ ∞ A) (hpar : ∀ s p, dnfOverlap A 1 s p p = 0)
    (hNA : ∀ s, ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1) (K : ℕ) :
    ∃ C : ℝ, ∀ N : ℕ, 0 < N →
      ‖stepProd (fun k ↦ (A (((k : ℝ) + 1) / N))ᴴ * A ((k : ℝ) / N) * dnfE lam ((k : ℝ) / N)) N *
            (∑ k ∈ Finset.range (K + 1), ((1 : ℝ) / N) ^ k • linClockAmp lam (dnfOverlap A) k 0) -
          (∑ k ∈ Finset.range (K + 1), ((1 : ℝ) / N) ^ k • linClockAmp lam (dnfOverlap A) k 1) *
            stepProd (fun k ↦ dnfE lam ((k : ℝ) / N)) N‖ ≤ C / (N : ℝ) ^ K := by
  obtain ⟨C, hC⟩ := linClock_step_residual_uniform hlam hAu hA hpar hNA K
  refine ⟨C, fun N hN ↦ ?_⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set B : ℕ → 𝕄 := fun j ↦ ∑ k ∈ Finset.range (K + 1),
    ((1 : ℝ) / N) ^ k • linClockAmp lam (dnfOverlap A) k ((j : ℝ) / N) with hB
  have hAmem : ∀ t, A t ∈ unitary 𝕄 := fun t ↦ by
    rw [← Matrix.unitaryGroup, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]; exact hAu t
  have hM : ∀ k : ℕ, ‖(A (((k : ℝ) + 1) / N))ᴴ * A ((k : ℝ) / N) * dnfE lam ((k : ℝ) / N)‖ ≤ 1 := fun k ↦ by
    nontriviality 𝕄
    have hm : (A (((k : ℝ) + 1) / N))ᴴ * A ((k : ℝ) / N) * dnfE lam ((k : ℝ) / N) ∈ unitary 𝕄 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact mul_mem (mul_mem (Unitary.star_mem (hAmem _)) (hAmem _)) (dnfE_mem_unitary lam _)
    exact (CStarRing.norm_of_mem_unitary hm).le
  have hE : ∀ k : ℕ, ‖dnfE lam ((k : ℝ) / N)‖ ≤ 1 := fun k ↦ by
    nontriviality 𝕄
    exact (CStarRing.norm_of_mem_unitary (dnfE_mem_unitary lam _)).le
  have h := clock_telescope_approx _ B _ hM hE N
  have hB0 : B 0 = ∑ k ∈ Finset.range (K + 1), ((1 : ℝ) / N) ^ k • linClockAmp lam (dnfOverlap A) k 0 := by
    simp [hB]
  have hBN : B N = ∑ k ∈ Finset.range (K + 1), ((1 : ℝ) / N) ^ k • linClockAmp lam (dnfOverlap A) k 1 := by
    simp [hB, div_self hNr.ne']
  rw [hB0, hBN] at h
  refine h.trans ?_
  have hterm : ∀ k ∈ Finset.range N,
      ‖(A (((k : ℝ) + 1) / N))ᴴ * A ((k : ℝ) / N) * dnfE lam ((k : ℝ) / N) * B k -
          B (k + 1) * dnfE lam ((k : ℝ) / N)‖ ≤ ((1 : ℝ) / N) ^ (K + 1) * C := by
    intro k hk
    have hk' : (k : ℝ) < N := by exact_mod_cast Finset.mem_range.mp hk
    have hs : (k : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hNr).mpr hk'.le⟩
    have e1 : (k : ℝ) / N + 1 / N = ((k : ℝ) + 1) / N := by ring
    have e2 : (((k + 1 : ℕ) : ℝ)) / N = ((k : ℝ) + 1) / N := by push_cast; ring
    have := hC _ hs (1 / N) (by positivity) ((div_le_one hNr).mpr (by exact_mod_cast hN))
    rw [e1] at this
    simpa only [hB, e2] using this
  calc ∑ k ∈ Finset.range N, _ ≤ ∑ _k ∈ Finset.range N, ((1 : ℝ) / N) ^ (K + 1) * C :=
        Finset.sum_le_sum hterm
    _ = C / (N : ℝ) ^ K := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, _root_.one_div_pow, pow_succ]
        field_simp

end RoundedClocksExt
