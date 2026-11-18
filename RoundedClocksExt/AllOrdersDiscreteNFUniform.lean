/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDiscreteNFTaylor

/-!
# Target G3: the step residual of the truncated discrete normal form, uniformly on `[0,1]`

normalform.tex, `eq:omegadnf`. `dnf_step_residual_le` bounds the step residual at one point `s` by `ε^{K+1} C(s)`.
Here the constant is made uniform: for continuous eigenvalues `λ_p`, a unitary `C^{K+1}` eigenframe and `C^{K+1}`
gauge coefficients, one constant `C` serves every non-aliased `s ∈ [0,1]` and every `0 ≤ ε ≤ 1`.

* `continuous_dnfOverlap`, `continuous_dnfE`, `continuous_dnfD`: continuity of the ingredients (the phase
  corrections `D_l` by induction through the recursion);
* `dnf_step_residual_uniform`: the uniform bound (compactness of `[0,1]` and `[0,2]`).
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff Nat
open Complex Set Real Matrix

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem continuous_dnfOverlap {A : ℝ → 𝕄} {K : ℕ} (hA : ContDiff ℝ (K + 1) A) {n : ℕ} (hn : n ≤ K + 1) :
    Continuous (dnfOverlap A n) := by
  have h : Continuous fun s ↦ dnfOverlap A n s := by
    simp only [dnfOverlap]
    exact (((hA.continuous_iteratedDeriv n (by exact_mod_cast hn)).matrix_conjTranspose).const_smul _).mul
      hA.continuous
  exact h

theorem continuous_dnfE {lam : Fin d → ℝ → ℝ} (hlam : ∀ p, Continuous (lam p)) : Continuous (dnfE lam) := by
  have h : Continuous fun s ↦ dnfE lam s := by
    simp only [dnfE]
    exact Continuous.matrix_diagonal (continuous_pi fun p ↦
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (hlam p))))
  exact h

/-- The phase corrections `D_l`, `l ≤ K`, are continuous when the eigenvalues are continuous, the frame is
`C^{K+1}` and the gauge coefficients `Y_k`, `k ≤ K`, are `C^{K+1}`. -/
theorem continuous_dnfD {lam : Fin d → ℝ → ℝ} (hlam : ∀ p, Continuous (lam p)) {A : ℝ → 𝕄} {K : ℕ}
    (hA : ContDiff ℝ (K + 1) A) (hY : ∀ k ∈ Finset.range (K + 1), ContDiff ℝ (K + 1) (dnfY lam (dnfOverlap A) k)) :
    ∀ n ≤ K, Continuous (dnfD lam (dnfOverlap A) n) := by
  have hE := continuous_dnfE hlam
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    cases n with
    | zero => rw [dnfD_zero]; exact continuous_const
    | succ n =>
      rw [(dnf_succ lam (dnfOverlap A) n).2]
      have hQ : Continuous fun s ↦ dnfQ lam (dnfOverlap A) (dnfY lam (dnfOverlap A)) (dnfD lam (dnfOverlap A))
          (n + 1) s := by
        simp only [dnfQ]
        refine Continuous.sub (continuous_finset_sum _ fun k hk ↦ ?_)
          (continuous_finset_sum _ fun k hk ↦ continuous_finset_sum _ fun l hl ↦ ?_)
        · have hk' := Finset.mem_range.mp hk
          exact ((continuous_dnfOverlap hA (by omega)).mul hE).mul
            (hY k (Finset.mem_range.mpr (by omega))).continuous
        · have hk' := Finset.mem_range.mp hk
          have hl' := Finset.mem_range.mp hl
          by_cases h : k + l ≤ n + 1
          · beta_reduce
            unfold dnfTerm
            simp only [if_pos h]
            exact ((((hY k (Finset.mem_range.mpr (by omega))).continuous_iteratedDeriv (n + 1 - k - l)
              (by exact_mod_cast (show n + 1 - k - l ≤ K + 1 by omega))).const_smul _).mul hE).mul
              (ih l hl' (by omega))
          · beta_reduce
            unfold dnfTerm
            simp only [if_neg h]
            exact continuous_const
      have h : Continuous fun s ↦ dnfStepD lam
          (dnfQ lam (dnfOverlap A) (dnfY lam (dnfOverlap A)) (dnfD lam (dnfOverlap A)) (n + 1) s) s := by
        simp only [dnfStepD]
        exact Continuous.matrix_diagonal (continuous_pi fun p ↦
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (hlam p)))).mul
            (hQ.matrix_elem p p))
      exact h

/-- **The step residual of the truncated discrete normal form is `O(ε^{K+1})` uniformly on `[0,1]`.** Let the
eigenvalues `λ_p` be continuous, `A` a unitary `C^{K+1}` eigenframe and the gauge coefficients `Y_k`, `k ≤ K`, be
`C^{K+1}`. Then there is one constant `C` such that at every non-aliased `s ∈ [0,1]` and every `0 ≤ ε ≤ 1` the exact
step residual `A(s+ε)†A(s) E B̂(s) − (Σ_k εᵏ Y_k(s+ε)) E D̂(s)` has norm `≤ ε^{K+1} C`. -/
theorem dnf_step_residual_uniform (lam : Fin d → ℝ → ℝ) (hlam : ∀ p, Continuous (lam p)) {A : ℝ → 𝕄} {K : ℕ}
    (hAu : ∀ s, (A s)ᴴ * A s = 1) (hA : ContDiff ℝ (K + 1) A)
    (hY : ∀ k ∈ Finset.range (K + 1), ContDiff ℝ (K + 1) (dnfY lam (dnfOverlap A) k)) :
    ∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, (∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1) →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
        ‖(A (s + ε))ᴴ * A s * dnfE lam s *
              (∑ k ∈ Finset.range (K + 1), ε ^ k • dnfY lam (dnfOverlap A) k s) -
            (∑ k ∈ Finset.range (K + 1), ε ^ k • dnfY lam (dnfOverlap A) k (s + ε)) * dnfE lam s *
              (∑ l ∈ Finset.range (K + 1), ε ^ l • dnfD lam (dnfOverlap A) l s)‖ ≤ ε ^ (K + 1) * C := by
  set O := dnfOverlap A
  set Y := dnfY lam O
  set D := dnfD lam O
  have hE := continuous_dnfE hlam
  have hDc := continuous_dnfD hlam hA hY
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
  refine ⟨M, fun s hs hNA ε h0 h1 ↦ ?_⟩
  have hsub : ∀ y ∈ Icc s (s + 1), y ∈ Icc (0 : ℝ) 2 := fun y hy ↦
    ⟨by linarith [hs.1, hy.1], by linarith [hs.2, hy.2]⟩
  refine (dnf_step_residual_le lam hAu hA hY s hNA CY (fun y hy ↦ hCA y (hsub y hy))
    (fun k hk y hy ↦ hCY k hk y (hsub y hy)) h0 h1).trans
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) (by positivity))
  have := hM s hs
  rwa [Real.norm_eq_abs] at this

end RoundedClocksExt
