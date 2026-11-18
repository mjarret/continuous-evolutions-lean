/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersEvolutionExplicit
public import RoundedClocksExt.AllOrdersNormalFormBranches
public import RoundedClocksExt.AllOrdersNormalFormTune

/-!
# Target G3: the rounded clock in the eigenframes, with explicit phases (continuous side)

Step (β) of the identification of the discrete drift numbers with the continuous ones (normalform.tex,
eq:omegadnf), continuous half. Combining the clock estimate in the parallel-transport frame (`nf_clock_fixed_flat_two`)
with the true evolution in the same frame (`nf_evolution_explicit`): for a smooth Hermitian family, non-aliased, with
simple spectrum and flat at both ends, there is a smooth unitary eigenframe `B` with
`V(T) = B(1) diag(exp(−iT(∫₀¹ λ_p + Σ_{n=1}^K T^{-n} ∫₀¹ (Γ⁰_n)_pp)) · exp(−i Σ_{n=2}^K T^{1−n} ω_p^{(n)})) B(0)†
  + O(T^{-K})`, with real drift numbers `ω_p^{(n)} = nfDrift`.

* `nf_clock_explicit`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- A diagonal matrix of exponentials of `−i w` with `w` real is unitary. -/
theorem diagonal_exp_unitary {w : Fin d → ℂ} (hw : ∀ p, (w p).im = 0) :
    diagonal (fun p ↦ Complex.exp (-I * w p)) * star (diagonal (fun p ↦ Complex.exp (-I * w p))) = 1 := by
  rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext p
  have hr : w p = ((w p).re : ℂ) := Complex.ext (by simp) (by simp [hw p])
  have hn : ‖Complex.exp (-I * w p)‖ = 1 := by
    rw [hr, show -I * (((w p).re : ℝ) : ℂ) = ((-(w p).re : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  show Complex.exp (-I * w p) * star (Complex.exp (-I * w p)) = 1
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
  simp

/-- **The rounded clock in the eigenframes, explicit phases.** Smooth Hermitian `H` on `[0, 1]`, non-aliased,
flat at both ends, simple spectrum, `K ≥ 1`. There is a smooth unitary eigenframe `B` (`H B = B diag(λ)` with the
ordered eigenvalues `λ = sortedEig H`) whose drift numbers `ω_p^{(n)} = nfDrift` (`2 ≤ n ≤ K`) are real and a constant
`C` such that for every integer `T ≥ 2`
`‖V(T) − B(1) diag(e^{−iT(∫λ_p + Σ_{n=1}^K T^{-n} ∫(Γ⁰_n)_pp)} e^{−i Σ_{n=2}^K T^{1−n} ω_p^{(n)}}) B(0)†‖ ≤ C T^{-K}`. -/
theorem nf_clock_explicit (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s))) (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0)
    (hsimple : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), Function.Injective (hH s hs).eigenvalues) {K : ℕ} (hK : 1 ≤ K) :
    ∃ B : ℝ → 𝕄, ContDiffOn ℝ ∞ B (Icc 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1, star (B s) * B s = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, H s * B s = B s * diagonal (fun p ↦ ((sortedEig H p s : ℝ) : ℂ))) ∧
      (∀ n ∈ Finset.Icc 2 K, ∀ p, (nfDrift (sortedEig H) B (PhiOn (Icc 0 1) H) p n).im = 0) ∧
      ∃ C : ℝ, ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄, IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • H s) U 0 1 →
        ‖roundedClock H T - B 1 * diagonal (fun p ↦
            Complex.exp (-I * ((T : ℝ) : ℂ) * ((∫ s in (0 : ℝ)..1, ((sortedEig H p s : ℝ) : ℂ)) +
              ∑ n ∈ Finset.Ioc 0 K, ((((T : ℝ))⁻¹ ^ n : ℝ) : ℂ) *
                ∫ s in (0 : ℝ)..1, nfRes (sortedEig H) (frameL B (fun _ _ ↦ 0)) n s p p)) *
            Complex.exp (-I * ∑ n ∈ Finset.Ioc 1 K, (((T : ℝ)⁻¹ ^ (n - 1) : ℝ) : ℂ) *
              nfDrift (sortedEig H) B (PhiOn (Icc 0 1) H) p n)) * star (B 0)‖ ≤ C / (T : ℝ) ^ K := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  obtain ⟨hlam, hsep, hdiag⟩ := exists_smooth_eigenvalues H hH hsm hflat0 hflat1 hsimple
  obtain ⟨A, hA, hAu, hAu', hHA⟩ := exists_smooth_eigenframe hsm hlam hsep hdiag
  obtain ⟨B, hB, -, hBu, hBu', hHB, hB0d⟩ := exists_frame_zero_diag hA hAu hAu' hHA
  have hf0 := frameDeriv_flat hsm hB hlam hBu hBu' hHB hsep hB0d h0 hflat0
  have hf1 := frameDeriv_flat hsm hB hlam hBu hBu' hHB hsep hB0d h1 hflat1
  obtain ⟨C, hC⟩ := nf_clock_fixed_flat_two H hH hunit hsm hflat0 hflat1 hK hlam hsep hB hBu hBu' hHB hf0 hf1
  obtain ⟨M, hM⟩ := nf_evolution_explicit hK hlam hsep hsm.continuousOn hH hB hBu hBu' hHB hf0 hf1
  set z : ℕ → Fin d → ℂ := fun n p ↦ nfDrift (sortedEig H) B (PhiOn (Icc 0 1) H) p n with hz
  have hUex : ∀ T : ℕ, ∃ U : ℝ → 𝕄, IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • H s) U 0 1 := by
    intro T
    obtain ⟨Y, hY⟩ := exists_evolution_corrGen H hH hunit hsm 0 T
    refine ⟨Y, ?_⟩
    simpa [corrGen] using hY
  choose Uf hUf using hUex
  -- the drift numbers are real
  have him : ∀ n ∈ Finset.Icc 2 K, ∀ p, (z n p).im = 0 := by
    have hU1 : ∀ T : ℕ, 2 ≤ T → star (Uf T 1) * Uf T 1 = 1 := fun T _ ↦ (hUf T).2.2.1 1 h1
    have hV : ∀ T : ℕ, 2 ≤ T → star (roundedClock H T) * roundedClock H T = 1 := fun T hT ↦
      Unitary.star_mul_self_of_mem (roundedClock_mem_unitary H hH (by omega))
    refine im_eq_zero_of_phase (V := fun T ↦ roundedClock H T) (U := fun T ↦ Uf T 1) hU1 hV (hBu 0 h0)
      (hBu' 0 h0) ⟨C, fun T hT ↦ ?_⟩
    obtain ⟨Y, hY⟩ := exists_evolution_corrGen H hH hunit hsm K T
    exact hC T hT Y (Uf T) hY (hUf T)
  refine ⟨B, hB, hBu, hHB, him, C + M, fun T hT U hU ↦ ?_⟩
  set w : Fin d → ℂ := fun p ↦ ∑ n ∈ Finset.Ioc 1 K, (((T : ℝ)⁻¹ ^ (n - 1) : ℝ) : ℂ) * z n p with hwdef
  have hw : ∀ p, (w p).im = 0 := by
    intro p
    rw [hwdef, Complex.im_sum]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, him n ((Icc_two_eq_Ioc_one K).symm ▸ hn) p]
    ring
  set D : 𝕄 := diagonal (fun p ↦ Complex.exp (-I * w p)) with hD
  set E : Fin d → ℂ := fun p ↦ Complex.exp (-I * ((T : ℝ) : ℂ) * ((∫ s in (0 : ℝ)..1, ((sortedEig H p s : ℝ) : ℂ)) +
      ∑ n ∈ Finset.Ioc 0 K, ((((T : ℝ))⁻¹ ^ n : ℝ) : ℂ) *
        ∫ s in (0 : ℝ)..1, nfRes (sortedEig H) (frameL B (fun _ _ ↦ 0)) n s p p)) with hE
  set W : 𝕄 := B 0 * D * star (B 0) with hW
  have hWu : W * star W = 1 := by
    have hDu : D * star D = 1 := diagonal_exp_unitary hw
    rw [hW, Matrix.star_mul, Matrix.star_mul, star_star]
    calc B 0 * D * star (B 0) * (B 0 * (star D * star (B 0)))
        = B 0 * D * (star (B 0) * B 0) * star D * star (B 0) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hBu 0 h0, Matrix.mul_one, Matrix.mul_assoc (B 0), hDu, Matrix.mul_one, hBu' 0 h0]
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show 1 ≤ T by omega)
  have hX := hM (T : ℝ) hT1 U hU
  have hV := hC T hT _ U (exists_evolution_corrGen H hH hunit hsm K T).choose_spec hU
  have hid : roundedClock H T - B 1 * diagonal (fun p ↦ E p * Complex.exp (-I * w p)) * star (B 0) =
      (roundedClock H T - U 1 * W) + (U 1 - B 1 * diagonal E * star (B 0)) * W := by
    have : B 1 * diagonal E * star (B 0) * W = B 1 * diagonal (fun p ↦ E p * Complex.exp (-I * w p)) * star (B 0) := by
      rw [hW, hD]
      calc B 1 * diagonal E * star (B 0) * (B 0 * diagonal (fun p ↦ Complex.exp (-I * w p)) * star (B 0))
          = B 1 * diagonal E * (star (B 0) * B 0) * diagonal (fun p ↦ Complex.exp (-I * w p)) * star (B 0) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hBu 0 h0, Matrix.mul_one, Matrix.mul_assoc (B 1), diagonal_mul_diagonal]
    rw [Matrix.sub_mul, this]
    abel
  show ‖roundedClock H T - B 1 * diagonal (fun p ↦ E p * Complex.exp (-I * w p)) * star (B 0)‖ ≤ _
  rw [hid]
  calc _ ≤ ‖roundedClock H T - U 1 * W‖ + ‖(U 1 - B 1 * diagonal E * star (B 0)) * W‖ := norm_add_le _ _
    _ ≤ C / (T : ℝ) ^ K + M / (T : ℝ) ^ K := by
        rw [norm_mul_unitary hWu]
        exact add_le_add hV hX
    _ = (C + M) / (T : ℝ) ^ K := by ring

end RoundedClocksExt
