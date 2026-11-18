/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDiscreteNFClockExp

/-!
# Target G3: smoothness of the discrete normal form coefficients

normalform.tex, `eq:omegadnf`. The clock estimates `dnf_step_residual_uniform` … `dnf_unitProduct_uniform` take
smoothness of the gauge coefficients `Y_k` as a hypothesis. Here it is derived: if the eigenvalues `λ_p` and the
coefficients `O_n` of the overlap are smooth on `ℝ` and no transition is aliased anywhere
(`e^{i(λ_p(s) − λ_q(s))} ≠ 1` for `p ≠ q` and every `s`), then every `Y_n` and every `D_n` is smooth, by induction
through the recursion (each step multiplies, differentiates, and divides by the nonvanishing `1 − e^{i(λ_p − λ_q)}`).

* `contDiff_dnf`: the induction;
* `dnf_unitProduct_smooth`: `dnf_unitProduct_uniform` with the hypothesis on the `Y_k` removed, for a smooth unitary
  frame and smooth eigenvalues, non-aliased on all of `ℝ`.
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

theorem dnf_contDiff_iff_entry {f : ℝ → 𝕄} {k : WithTop ℕ∞} :
    ContDiff ℝ k f ↔ ∀ j l, ContDiff ℝ k (fun s ↦ f s j l) := by
  let E := (Matrix.ofLinearEquiv ℝ : (Fin d → Fin d → ℂ) ≃ₗ[ℝ] 𝕄).toContinuousLinearEquiv
  rw [← E.symm.comp_contDiff_iff, contDiff_pi]
  exact forall_congr' fun j ↦ contDiff_pi

theorem dnf_contDiff_mul {f g : ℝ → 𝕄} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun s ↦ f s * g s) := by
  rw [dnf_contDiff_iff_entry] at *
  intro j l
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun k _ ↦ (hf j k).mul (hg k l)

theorem dnf_contDiff_iteratedDeriv {f : ℝ → 𝕄} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv n f) := by
  rw [iteratedDeriv_eq_iterate]; exact hf.iterate_deriv n

theorem contDiff_dnfE' {lam : Fin d → ℝ → ℝ} (hlam : ∀ p, ContDiff ℝ ∞ (lam p)) : ContDiff ℝ ∞ (dnfE lam) := by
  rw [dnf_contDiff_iff_entry]
  intro j l
  simp only [dnfE, diagonal_apply]
  by_cases h : j = l
  · subst h; simp only [if_true]
    exact Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hlam j)))
  · simp only [if_neg h]; exact contDiff_const

/-- **The discrete normal form coefficients are smooth.** Smooth eigenvalues, smooth overlap coefficients and
non-aliasing at every point give smooth `Y_n` and `D_n` for every `n`. -/
theorem contDiff_dnf {lam : Fin d → ℝ → ℝ} (hlam : ∀ p, ContDiff ℝ ∞ (lam p)) {O : ℕ → ℝ → 𝕄}
    (hO : ∀ n, ContDiff ℝ ∞ (O n))
    (hNA : ∀ s, ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1) (n : ℕ) :
    ContDiff ℝ ∞ (dnfY lam O n) ∧ ContDiff ℝ ∞ (dnfD lam O n) := by
  have hE := contDiff_dnfE' hlam
  have hl : ∀ p, ContDiff ℝ ∞ (fun s ↦ Complex.exp (I * (lam p s : ℂ))) := fun p ↦
    Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hlam p)))
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [dnfY_zero, dnfD_zero]; exact ⟨contDiff_const, contDiff_const⟩
    | succ n =>
      obtain ⟨hYs, hDs⟩ := dnf_succ lam O n
      have hQ : ContDiff ℝ ∞ fun s ↦ dnfQ lam O (dnfY lam O) (dnfD lam O) (n + 1) s := by
        simp only [dnfQ]
        refine ContDiff.sub (ContDiff.sum fun k hk ↦ ?_) (ContDiff.sum fun k hk ↦ ContDiff.sum fun l hl ↦ ?_)
        · have hk' := Finset.mem_range.mp hk
          exact dnf_contDiff_mul (dnf_contDiff_mul (hO _) hE) (ih k hk').1
        · have hk' := Finset.mem_range.mp hk
          have hl' := Finset.mem_range.mp hl
          unfold dnfTerm
          by_cases h : k + l ≤ n + 1
          · simp only [if_pos h]
            exact dnf_contDiff_mul (dnf_contDiff_mul
              ((dnf_contDiff_iteratedDeriv (ih k hk').1 _).const_smul _) hE) (ih l hl').2
          · simp only [if_neg h]; exact contDiff_const
      have hQe := dnf_contDiff_iff_entry.mp hQ
      refine ⟨?_, ?_⟩
      · rw [hYs, dnf_contDiff_iff_entry]
        intro p q
        simp only [dnfStepY, Matrix.of_apply]
        by_cases h : p = q
        · simp only [if_pos h]; exact contDiff_const
        · simp only [if_neg h, div_eq_mul_inv]
          refine ((hl p).mul (hQe p q)).neg.mul ((contDiff_const.sub ?_).inv fun s ↦
            sub_ne_zero.mpr (Ne.symm (hNA s p q h)))
          exact Complex.contDiff_exp.comp (contDiff_const.mul
            ((Complex.ofRealCLM.contDiff.comp (hlam p)).sub (Complex.ofRealCLM.contDiff.comp (hlam q))))
      · rw [hDs, dnf_contDiff_iff_entry]
        intro p q
        simp only [dnfStepD, diagonal_apply]
        by_cases h : p = q
        · subst h; simp only [if_true]; exact (hl p).mul (hQe p p)
        · simp only [if_neg h]; exact contDiff_const

/-- The overlap coefficients of a smooth frame are smooth. -/
theorem contDiff_dnfOverlap {A : ℝ → 𝕄} (hA : ContDiff ℝ ∞ A) (n : ℕ) : ContDiff ℝ ∞ (dnfOverlap A n) := by
  have h : ContDiff ℝ ∞ fun s ↦ dnfOverlap A n s := by
    simp only [dnfOverlap]
    refine dnf_contDiff_mul (ContDiff.const_smul _ ?_) hA
    have hD := dnf_contDiff_iff_entry.mp (dnf_contDiff_iteratedDeriv hA n)
    rw [dnf_contDiff_iff_entry]
    intro j l
    simp only [conjTranspose_apply]
    exact Complex.conjCLE.contDiff.comp (hD l j)
  exact h

/-- **The unit-step clock estimate for smooth data.** `dnf_unitProduct_uniform` with the smoothness hypothesis on
the gauge coefficients removed: for smooth eigenvalues, a smooth unitary frame with `H = A Λ A†` on `[0,1]`, and no
aliased transition at any `s ∈ ℝ`, the clock after `N` unit steps is `A(1) B̃_N diag(phases) (A(0) B̃_0)⁻¹`
up to `O(N^{−K})`, for every `K`. -/
theorem dnf_unitProduct_smooth (H : ℝ → 𝕄) (lam : Fin d → ℝ → ℝ) (hlam : ∀ p, ContDiff ℝ ∞ (lam p))
    {A : ℝ → 𝕄} (K : ℕ)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s = A s * diagonal (fun p ↦ (lam p s : ℂ)) * (A s)ᴴ)
    (hAu : ∀ s, (A s)ᴴ * A s = 1) (hA : ContDiff ℝ ∞ A)
    (hNA : ∀ s, ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ‖(unitProduct H N).1 * (A 0 * colNormalize (dnfGauge lam A K (1 / N) 0)) -
        A 1 * colNormalize (dnfGauge lam A K (1 / N) 1) *
          diagonal (fun p ↦ ∏ k ∈ Finset.range N,
            (Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ)) *
              unitPhase (dnfPhase lam A K (1 / N) ((k : ℝ) / N) p p *
                colNorm (dnfGauge lam A K (1 / N) (((k + 1 : ℕ) : ℝ) / N)) p /
                colNorm (dnfGauge lam A K (1 / N) ((k : ℝ) / N)) p)))‖ ≤ 8 * C / (N : ℝ) ^ K :=
  dnf_unitProduct_uniform H lam (fun p ↦ (hlam p).continuous) hHA hAu (hA.of_le (by exact_mod_cast le_top))
    (fun k _ ↦ ((contDiff_dnf hlam (contDiff_dnfOverlap hA) hNA k).1).of_le (by exact_mod_cast le_top))
    (fun s _ ↦ hNA s)

end RoundedClocksExt
