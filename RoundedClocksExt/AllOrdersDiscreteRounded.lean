/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDiscreteNFSpectral
public import RoundedClocksExt.AllOrdersDiscreteNFClockExp
public import RoundedClocksExt.AllOrdersDiscreteNFUnitary

/-!
# Target G3: the rounded clock through the discrete normal form

`dnf_clock_drift_spectral` describes the unit-step product `e^{−iH((N−1)/N)} ⋯ e^{−iH(0)}` in a frame `B` that is
flat at the two ends, up to the gauge factors `B̃_0`, `B̃_N` of the discrete normal form. Here:

* `dnfGauge_eq_one_of_flat`: where the frame is flat, every gauge coefficient `Y_n`, `n ≥ 1`, vanishes, so the
  gauge factor is the identity;
* `evol_eigenframe_smul`: `e^{−iuA diag(λ)A†} = A diag(e^{−iuλ}) A†` for unitary `A` and real `u`;
* `dnf_roundedClock_spectral`: the rounded clock `V_N = e^{−iH(1)/2} (unit-step product) e^{iH(0)/2}` is, up to
  `C N^{−K}`, `B(1) diag(e^{−iλ_p(1)/2} ∏_k e^{−iλ_p(k/N)} e^{i Im Σ_m N^{1−m} ∫ℓ_{m,p}} e^{iλ_p(0)/2}) B(0)†`.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **The gauge factor is trivial where the frame is flat.** -/
theorem dnfGauge_eq_one_of_flat {lam : Fin d → ℝ → ℝ} (hlam : ∀ p, ContDiff ℝ ∞ (lam p)) {A : ℝ → 𝕄}
    (hA : ContDiff ℝ ∞ A) (hNA : ∀ s, ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1)
    {s₀ : ℝ} (hflat : ∀ j, 1 ≤ j → iteratedDeriv j A s₀ = 0) (K : ℕ) (ε : ℝ) :
    dnfGauge lam A K ε s₀ = 1 := by
  have hO := contDiff_dnfOverlap hA
  unfold dnfGauge
  rw [Finset.sum_range_succ', dnfY_zero, pow_zero, one_smul]
  conv_rhs => rw [← zero_add (1 : 𝕄)]
  congr 1
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hY := (dnf_flat hlam hO hNA (fun n hn ↦ dnfOverlap_flat hA hflat hn) (k + 1) (by omega)).1
  have : dnfY lam (dnfOverlap A) (k + 1) s₀ = 0 := by
    ext p q
    simpa using (hY p q).2 0
  rw [this, smul_zero]

theorem colNormalize_one : colNormalize (1 : 𝕄) = 1 := by
  have h : ∀ p : Fin d, colNorm (1 : 𝕄) p = 1 := fun p ↦ by
    unfold colNorm; rw [Matrix.one_mulVec, vnorm_single]; simp
  unfold colNormalize; simp [h]

/-- `e^{−iuA diag(λ)A†} = A diag(e^{−iuλ}) A†` for unitary `A` and real `u`. -/
theorem evol_eigenframe_smul (A : 𝕄) (hA : Aᴴ * A = 1) (lam : Fin d → ℝ) (u : ℝ) :
    evol (A * diagonal (fun p ↦ (lam p : ℂ)) * Aᴴ) u =
      A * diagonal (fun p ↦ Complex.exp (-I * ((u * lam p : ℝ) : ℂ))) * Aᴴ := by
  have hM : A * diagonal (fun p ↦ ((u * lam p : ℝ) : ℂ)) * Aᴴ =
      (u : ℂ) • (A * diagonal (fun p ↦ (lam p : ℂ)) * Aᴴ) := by
    have hd : diagonal (fun p ↦ ((u * lam p : ℝ) : ℂ)) = (u : ℂ) • (diagonal (fun p ↦ (lam p : ℂ)) : 𝕄) := by
      rw [← diagonal_smul]; congr 1; funext p; simp
    rw [hd, Matrix.mul_smul, Matrix.smul_mul]
  rw [← evol_eigenframe _ hA, hM]
  unfold evol
  rw [one_smul, Complex.coe_smul, smul_comm]

theorem norm_exp_neg_I_mul_real (x : ℝ) : ‖Complex.exp (-I * (x : ℂ))‖ = 1 := by
  rw [show -I * (x : ℂ) = ((-x : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- **The rounded clock through the discrete normal form.** Same hypotheses as `dnf_clock_drift_spectral`. There
are smooth eigenvalue branches `λ_p` on `ℝ`, equal to the ordered eigenvalues of `H` on `[0,1]`, a smooth unitary
frame `B` with `B Λ B† = H` on `[0,1]`, and `C`, `N₀` such that for `N ≥ N₀` the rounded clock satisfies
`‖V_N − B(1) diag(e^{−iλ_p(1)/2} ∏_{k<N} e^{−iλ_p(k/N)} e^{i Im Σ_{m≤K} N^{−m} N ∫₀¹ ℓ_{m,p}} e^{iλ_p(0)/2}) B(0)†‖
≤ C N^{−K}`. -/
theorem dnf_roundedClock_spectral (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0)
    (hsimple : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), Function.Injective (hH s hs).eigenvalues)
    (hNA : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ i j, i ≠ j →
      Complex.exp (I * (((hH s hs).eigenvalues i : ℂ) - (hH s hs).eigenvalues j)) ≠ 1) (K : ℕ) :
    ∃ lam : Fin d → ℝ → ℝ, (∀ p, ContDiff ℝ ∞ (lam p)) ∧ (∀ s ∈ Icc (0 : ℝ) 1, ∀ p, lam p s = sortedEig H p s) ∧
    ∃ B : ℝ → 𝕄, ContDiff ℝ ∞ B ∧ (∀ s, (B s)ᴴ * B s = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, B s * diagonal (fun p ↦ (lam p s : ℂ)) * (B s)ᴴ = H s) ∧
      ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ‖roundedClock H N - B 1 * diagonal (fun p ↦
          Complex.exp (-I * (((1 / 2 : ℝ) * lam p 1 : ℝ) : ℂ)) *
          ((∏ k ∈ Finset.range N, Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ))) *
            exp (I * ((∑ m ∈ Finset.range (K + 1), ((1 / N : ℝ) : ℂ) ^ m * ((N : ℂ) *
              ∫ x in (0 : ℝ)..1, logCoef (fun l ↦ dnfD lam (dnfOverlap B) l x p p) K m)).im : ℂ))) *
          Complex.exp (-I * (((-(1 / 2) : ℝ) * lam p 0 : ℝ) : ℂ))) * (B 0)ᴴ‖ ≤
        C / (N : ℝ) ^ K := by
  obtain ⟨lam, hlam, hlamH, hNA', B, hBc, hBu, hBH, hB0, hB1, C, N₀, hC⟩ :=
    dnf_clock_drift_spectral H hH hsm hflat0 hflat1 hsimple hNA K
  refine ⟨lam, hlam, hlamH, B, hBc, hBu, hBH, C, max N₀ 1, fun N hN ↦ ?_⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hg0 := dnfGauge_eq_one_of_flat hlam hBc hNA' hB0 K (1 / N)
  have hg1 := dnfGauge_eq_one_of_flat hlam hBc hNA' hB1 K (1 / N)
  have hCN := hC N (le_of_max_le_left hN)
  rw [hg0, hg1, colNormalize_one, Matrix.mul_one, Matrix.mul_one] at hCN
  set Dp : Fin d → ℂ := fun p ↦ (∏ k ∈ Finset.range N, Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ))) *
    exp (I * ((∑ m ∈ Finset.range (K + 1), ((1 / N : ℝ) : ℂ) ^ m * ((N : ℂ) *
      ∫ x in (0 : ℝ)..1, logCoef (fun l ↦ dnfD lam (dnfOverlap B) l x p p) K m)).im : ℂ)) with hDp
  set e1 : Fin d → ℂ := fun p ↦ Complex.exp (-I * (((1 / 2 : ℝ) * lam p 1 : ℝ) : ℂ)) with he1
  set e0 : Fin d → ℂ := fun p ↦ Complex.exp (-I * (((-(1 / 2) : ℝ) * lam p 0 : ℝ) : ℂ)) with he0
  set P : 𝕄 := stepProd (fun k ↦ B ((k : ℝ) / N) *
    diagonal (fun p ↦ Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ))) * (B ((k : ℝ) / N))ᴴ) N with hP
  -- the unit-step product in the frame
  have hPu : (unitProduct H N).1 = P := by
    rw [unitProduct_eq_stepProd, hP]
    have : ∀ n ≤ N, stepProd (fun k ↦ evol (H ((k : ℝ) / N)) 1) n =
        stepProd (fun k ↦ B ((k : ℝ) / N) * diagonal (fun p ↦ Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ))) *
          (B ((k : ℝ) / N))ᴴ) n := by
      intro n hn
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [stepProd, stepProd, ih (by omega)]
        congr 1
        have hmem : ((n : ℝ) / N) ∈ Icc (0 : ℝ) 1 := by
          have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
          exact ⟨by positivity, by rw [div_le_one hNpos]; exact_mod_cast (show n ≤ N by omega)⟩
        rw [← hBH _ hmem, evol_eigenframe _ (hBu _)]
    exact this N le_rfl
  have hE1 : evol (H 1) (1 / 2) = B 1 * diagonal e1 * (B 1)ᴴ := by
    rw [← hBH 1 h1, evol_eigenframe_smul _ (hBu 1)]
  have hE0 : evol (H 0) (-(1 / 2)) = B 0 * diagonal e0 * (B 0)ᴴ := by
    rw [← hBH 0 h0, evol_eigenframe_smul _ (hBu 0)]
  set E1 : 𝕄 := B 1 * diagonal e1 * (B 1)ᴴ
  set E0 : 𝕄 := diagonal e0 * (B 0)ᴴ
  have hV : roundedClock H N = E1 * P * B 0 * E0 := by
    rw [roundedClock, hPu, hE1, hE0]
    simp only [E1, E0, Matrix.mul_assoc]
  have hT : B 1 * diagonal (fun p ↦ e1 p * Dp p * e0 p) * (B 0)ᴴ = E1 * (B 1 * diagonal Dp) * E0 := by
    simp only [E1, E0, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((B 1)ᴴ) (B 1), hBu 1, Matrix.one_mul,
      ← Matrix.mul_assoc (diagonal Dp), diagonal_mul_diagonal, ← Matrix.mul_assoc (diagonal e1),
      diagonal_mul_diagonal]
    congr 2
    funext p
    ring
  have hdiff : roundedClock H N - B 1 * diagonal (fun p ↦ e1 p * Dp p * e0 p) * (B 0)ᴴ =
      E1 * (P * B 0 - B 1 * diagonal Dp) * E0 := by
    rw [hV, hT, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc E1 P]
  have hunit : ∀ s, ‖B s‖ ≤ 1 := fun s ↦ norm_le_one_of_unitary (mul_eq_one_comm.mp (hBu s))
  have hunit' : ∀ s, ‖(B s)ᴴ‖ ≤ 1 := fun s ↦ norm_le_one_of_unitary (by rw [conjTranspose_conjTranspose]; exact hBu s)
  have hd1 : ‖(diagonal e1 : 𝕄)‖ ≤ 1 := norm_diagonal_le _ zero_le_one fun p ↦ (norm_exp_neg_I_mul_real _).le
  have hd0 : ‖(diagonal e0 : 𝕄)‖ ≤ 1 := norm_diagonal_le _ zero_le_one fun p ↦ (norm_exp_neg_I_mul_real _).le
  have hnE1 : ‖E1‖ ≤ 1 := by
    calc ‖E1‖ ≤ ‖B 1‖ * ‖(diagonal e1 : 𝕄)‖ * ‖(B 1)ᴴ‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * 1 * 1 := by gcongr; exacts [hunit 1, hunit' 1]
      _ = 1 := by ring
  have hnE0 : ‖E0‖ ≤ 1 := by
    calc ‖E0‖ ≤ ‖(diagonal e0 : 𝕄)‖ * ‖(B 0)ᴴ‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := by gcongr; exact hunit' 0
      _ = 1 := by ring
  show ‖roundedClock H N - B 1 * diagonal (fun p ↦ e1 p * Dp p * e0 p) * (B 0)ᴴ‖ ≤ C / (N : ℝ) ^ K
  rw [hdiff]
  calc ‖E1 * (P * B 0 - B 1 * diagonal Dp) * E0‖ ≤ ‖E1‖ * ‖P * B 0 - B 1 * diagonal Dp‖ * ‖E0‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖P * B 0 - B 1 * diagonal Dp‖ * 1 := by gcongr
    _ = ‖P * B 0 - B 1 * diagonal Dp‖ := by ring
    _ ≤ C / (N : ℝ) ^ K := hCN

end RoundedClocksExt
