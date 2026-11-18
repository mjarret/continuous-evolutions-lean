/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDiscreteNFParallel
public import RoundedClocksExt.AllOrdersDiscreteNFExtension
public import RoundedClocksExt.AllOrdersNormalFormBranches

/-!
# Target G3: the discrete drift estimate from `H` alone

`dnf_clock_drift_flatH_gauge` takes smooth eigenvalues and a smooth unitary eigenframe on all of `ℝ` as inputs.
Here they are built from `H`: a Hermitian `H`, `C^∞` on `[0,1]`, flat at `0` and `1`, with simple spectrum and
non-aliasing on `[0,1]`.

The construction: `G = H ∘ clampHalf` is `C^∞` and flat on `[0,1]` and covers the values of `H` on `[0,1]` from the
middle half `[1/4, 3/4]`; it has smooth eigenvalues and a smooth eigenframe on `[0,1]` (`exists_smooth_eigenvalues`,
`exists_smooth_eigenframe`). Composing with `ψ₁ = (ψ + 1/2)/2`, `ψ` a smooth map equal to the identity on `[0,1]`
with values in `[−1/2, 3/2]`, gives data that is smooth on `ℝ`, diagonalizes `H` on `[0,1]`, and is non-aliased at
every point (its values are eigen-data of `H` on `[0,1]`). Its Hamiltonian `A Λ A†` is smooth on `ℝ` and equals `H` on
`[0,1]`, so its derivatives at `0` and `1` are those of `H` within `[0,1]`, which vanish.

* `dnf_clock_drift_spectral`: the clock estimate of `dnf_clock_drift` with eigenvalues equal to the ordered
  eigenvalues of `H` on `[0,1]` and a smooth unitary eigenframe, from hypotheses on `H` only.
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

/-- **The discrete drift estimate from `H` alone.** `H` Hermitian and `C^∞` on `[0,1]`, flat at `0` and `1`, with
simple spectrum and non-aliasing (`e^{i(λ_i − λ_j)} ≠ 1` for distinct eigenvalue indices) at every `s ∈ [0,1]`. Then
there are smooth eigenvalue branches `λ_p` on `ℝ`, equal to the ordered eigenvalues of `H` on `[0,1]` and non-aliased
at every point of `ℝ`, and a smooth
unitary frame `B` on `ℝ` with `B Λ B† = H` on `[0,1]`, flat (all derivatives of order `≥ 1` zero) at `0` and `1`, for which the clock estimate of `dnf_clock_drift` holds. -/
theorem dnf_clock_drift_spectral (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0)
    (hsimple : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), Function.Injective (hH s hs).eigenvalues)
    (hNA : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ i j, i ≠ j →
      Complex.exp (I * (((hH s hs).eigenvalues i : ℂ) - (hH s hs).eigenvalues j)) ≠ 1) (K : ℕ) :
    ∃ lam : Fin d → ℝ → ℝ, (∀ p, ContDiff ℝ ∞ (lam p)) ∧ (∀ s ∈ Icc (0 : ℝ) 1, ∀ p, lam p s = sortedEig H p s) ∧
    (∀ s, ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1) ∧
    ∃ B : ℝ → 𝕄, ContDiff ℝ ∞ B ∧ (∀ s, (B s)ᴴ * B s = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, B s * diagonal (fun p ↦ (lam p s : ℂ)) * (B s)ᴴ = H s) ∧
      (∀ j, 1 ≤ j → iteratedDeriv j B 0 = 0) ∧ (∀ j, 1 ≤ j → iteratedDeriv j B 1 = 0) ∧
      ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ‖stepProd (fun k ↦ B ((k : ℝ) / N) * diagonal (fun p ↦ Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ))) *
            (B ((k : ℝ) / N))ᴴ) N *
          (B 0 * colNormalize (dnfGauge lam B K (1 / N) 0)) -
        B 1 * colNormalize (dnfGauge lam B K (1 / N) 1) *
          diagonal (fun p ↦ (∏ k ∈ Finset.range N, Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ))) *
            exp (I * ((∑ m ∈ Finset.range (K + 1), ((1 / N : ℝ) : ℂ) ^ m * ((N : ℂ) *
              ∫ x in (0 : ℝ)..1, logCoef (fun l ↦ dnfD lam (dnfOverlap B) l x p p) K m)).im : ℂ)))‖ ≤
        C / (N : ℝ) ^ K := by
  have hI : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  -- the reparametrized Hamiltonian `G = H ∘ clampHalf`
  set G : ℝ → 𝕄 := fun u ↦ H (clampHalf u) with hGdef
  have hG : ∀ u ∈ Icc (0 : ℝ) 1, (G u).IsHermitian := fun u _ ↦ hH _ (clampHalf_mem u)
  obtain ⟨hGsm, hGder⟩ := contDiffOn_comp_clampHalf H hsm hflat0 hflat1
  have hc0 : clampHalf 0 = 0 := clampHalf_of_le (by norm_num)
  have hc1 : clampHalf 1 = 1 := clampHalf_of_ge (by norm_num)
  have hGflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m G (Icc 0 1) 0 = 0 := fun m hm ↦ by
    rw [hGder m 0 (left_mem_Icc.mpr zero_le_one), hc0, hflat0 m hm, smul_zero]
  have hGflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m G (Icc 0 1) 1 = 0 := fun m hm ↦ by
    rw [hGder m 1 (right_mem_Icc.mpr zero_le_one), hc1, hflat1 m hm, smul_zero]
  have hGsimple : ∀ u (hu : u ∈ Icc (0 : ℝ) 1), Function.Injective (hG u hu).eigenvalues :=
    fun u _ ↦ hsimple _ (clampHalf_mem u)
  obtain ⟨hlG, hsepG, hdiagG⟩ := exists_smooth_eigenvalues G hG hGsm hGflat0 hGflat1 hGsimple
  obtain ⟨AG, hAG, hAGu, hAGu', hHAG⟩ := exists_smooth_eigenframe hGsm hlG hsepG hdiagG
  -- the reparametrization `ψ₁ = (ψ + 1/2)/2 : ℝ → [0,1]`
  obtain ⟨ψ, hψ, hψid, hψr⟩ := exists_smooth_clamp (δ := 1 / 2) (by norm_num)
  set ψ₁ : ℝ → ℝ := fun s ↦ (ψ s + 1 / 2) / 2 with hψ₁def
  have hψ₁ : ContDiff ℝ ∞ ψ₁ := (hψ.add contDiff_const).div_const 2
  have hψ₁m : ∀ s, ψ₁ s ∈ Icc (0 : ℝ) 1 := fun s ↦ by
    obtain ⟨a, b⟩ := hψr s
    exact ⟨by simp only [hψ₁def]; linarith, by simp only [hψ₁def]; linarith⟩
  have hcψ : ∀ s ∈ Icc (0 : ℝ) 1, clampHalf (ψ₁ s) = s := fun s hs ↦ by
    rw [clampHalf_of_mem (by simp only [hψ₁def, hψid s hs]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)]
    simp only [hψ₁def, hψid s hs]
    ring
  set lam : Fin d → ℝ → ℝ := fun p s ↦ sortedEig G p (ψ₁ s) with hlamdef
  set A : ℝ → 𝕄 := fun s ↦ AG (ψ₁ s) with hAdef
  have hmaps : MapsTo ψ₁ univ (Icc 0 1) := fun s _ ↦ hψ₁m s
  have hlam : ∀ p, ContDiff ℝ ∞ (lam p) := fun p ↦
    contDiffOn_univ.mp ((hlG p).comp hψ₁.contDiffOn hmaps)
  have hA : ContDiff ℝ ∞ A := contDiffOn_univ.mp (hAG.comp hψ₁.contDiffOn hmaps)
  have hAu : ∀ s, (A s)ᴴ * A s = 1 := fun s ↦ by
    simpa [hAdef, Matrix.star_eq_conjTranspose] using hAGu (ψ₁ s) (hψ₁m s)
  have hlamH : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, lam p s = sortedEig H p s := fun s hs p ↦ by
    show sortedEig H p (clampHalf (ψ₁ s)) = sortedEig H p s
    rw [hcψ s hs]
  -- non-aliasing at every point
  have hNA' : ∀ s, ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1 := fun s p q hpq ↦ by
    have hu := hψ₁m s
    simp only [hlamdef, sortedEig_eq (hG (ψ₁ s) hu)]
    exact hNA _ (clampHalf_mem _) _ _ (fun h ↦ hpq ((sortPerm d).injective h))
  -- the Hamiltonian of the data
  set F : ℝ → 𝕄 := fun s ↦ A s * diagonal (fun p ↦ (lam p s : ℂ)) * (A s)ᴴ with hFdef
  have hFG : ∀ s, F s = G (ψ₁ s) := fun s ↦ by
    have h := congrArg (· * star (AG (ψ₁ s))) (hHAG (ψ₁ s) (hψ₁m s))
    simp only [mul_assoc, hAGu' (ψ₁ s) (hψ₁m s), mul_one] at h
    simp only [hFdef, hAdef, hlamdef, ← Matrix.star_eq_conjTranspose, mul_assoc]
    exact h.symm
  have hFH : EqOn F H (Icc 0 1) := fun s hs ↦ by rw [hFG s]; show H (clampHalf (ψ₁ s)) = H s; rw [hcψ s hs]
  have hF : ContDiff ℝ ∞ F := by
    simp only [hFdef]
    refine (hA.mul ?_).mul (contDiff_star_mat hA)
    rw [dnf_contDiff_iff_entry]
    intro j l
    simp only [diagonal_apply]
    by_cases h : j = l
    · subst h; simp only [if_true]; exact Complex.ofRealCLM.contDiff.comp (hlam j)
    · simp only [if_neg h]; exact contDiff_const
  have hFflat : ∀ s₀ ∈ ({0, 1} : Set ℝ), ∀ j, 1 ≤ j → iteratedDeriv j F s₀ = 0 := by
    intro s₀ hs₀ j hj
    have hs : s₀ ∈ Icc (0 : ℝ) 1 := by
      rcases hs₀ with rfl | rfl
      · exact left_mem_Icc.mpr zero_le_one
      · exact right_mem_Icc.mpr zero_le_one
    rw [← iteratedDerivWithin_eq_iteratedDeriv hI ((hF.of_le (by exact_mod_cast le_top)).contDiffAt) hs,
      iteratedDerivWithin_congr hFH hs]
    rcases hs₀ with rfl | rfl
    · exact hflat0 j hj
    · exact hflat1 j hj
  obtain ⟨B, hBc, hBu, hBA, hB0, hB1, C, N₀, hC⟩ := dnf_clock_drift_flatH_gauge lam hlam K hAu hA hNA'
    (hFflat 0 (by simp)) (hFflat 1 (by simp))
  refine ⟨lam, hlam, hlamH, hNA', B, hBc, hBu, fun s hs ↦ ?_, hB0, hB1, C, N₀, fun N hN ↦ ?_⟩
  · rw [hBA s, ← hFH hs]
  · have hstep : (fun k : ℕ ↦ B ((k : ℝ) / N) *
        diagonal (fun p ↦ Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ))) * (B ((k : ℝ) / N))ᴴ) =
        fun k : ℕ ↦ A ((k : ℝ) / N) * diagonal (fun p ↦ Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ))) *
          (A ((k : ℝ) / N))ᴴ := funext fun k ↦ hBA _ _
    rw [hstep]
    exact hC N hN

end RoundedClocksExt
