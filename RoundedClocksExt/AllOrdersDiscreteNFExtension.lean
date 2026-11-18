/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDiscreteNFLocal

/-!
# Target G3: the gauge on `[0,1]` does not depend on the extension

`dnf_unitProduct_localNA` builds the discrete normal form gauge from data extended beyond `[0,1]` (through a smooth
clamp `ψ`). Here: any two smooth, everywhere non-aliased data that agree on `[0,1]` give the same coefficients
`Y_n`, `D_n` at every point of `[0,1]`, hence the same truncated gauge and phases there. The reason is that
derivatives of smooth functions at points of `[0,1]` (one-sided at the ends) are determined by the values on `[0,1]`.

* `iteratedDeriv_eqOn_Icc`: smooth `f = g` on `[0,1]` ⇒ `f^{(k)} = g^{(k)}` on `[0,1]`;
* `dnf_eqOn_Icc`: the recursion coefficients agree on `[0,1]`;
* `dnfGauge_eqOn_Icc`, `dnfPhase_eqOn_Icc`: the truncated gauge and phases agree on `[0,1]`.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- Derivatives at points of `[0,1]` of smooth functions are determined by the values on `[0,1]`. -/
theorem iteratedDeriv_eqOn_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h : EqOn f g (Icc 0 1)) (k : ℕ) :
    EqOn (iteratedDeriv k f) (iteratedDeriv k g) (Icc 0 1) := by
  intro s hs
  have hI : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  rw [← iteratedDerivWithin_eq_iteratedDeriv hI ((hf.of_le (by exact_mod_cast le_top)).contDiffAt) hs,
    ← iteratedDerivWithin_eq_iteratedDeriv hI ((hg.of_le (by exact_mod_cast le_top)).contDiffAt) hs,
    iteratedDerivWithin_congr h hs]

theorem dnfE_eqOn_Icc {lam lam' : Fin d → ℝ → ℝ} (hl : ∀ p, EqOn (lam p) (lam' p) (Icc 0 1)) :
    EqOn (dnfE lam) (dnfE lam') (Icc 0 1) := by
  intro s hs
  simp only [dnfE, hl _ hs]

/-- **The recursion coefficients depend only on the data on `[0,1]`.** -/
theorem dnf_eqOn_Icc {lam lam' : Fin d → ℝ → ℝ} (hlam : ∀ p, ContDiff ℝ ∞ (lam p))
    (hlam' : ∀ p, ContDiff ℝ ∞ (lam' p)) {O O' : ℕ → ℝ → 𝕄} (hO : ∀ n, ContDiff ℝ ∞ (O n))
    (hO' : ∀ n, ContDiff ℝ ∞ (O' n))
    (hNA : ∀ s, ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1)
    (hNA' : ∀ s, ∀ p q, p ≠ q → Complex.exp (I * ((lam' p s : ℂ) - lam' q s)) ≠ 1)
    (hl : ∀ p, EqOn (lam p) (lam' p) (Icc 0 1)) (hOe : ∀ n, EqOn (O n) (O' n) (Icc 0 1)) (n : ℕ) :
    EqOn (dnfY lam O n) (dnfY lam' O' n) (Icc 0 1) ∧ EqOn (dnfD lam O n) (dnfD lam' O' n) (Icc 0 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [dnfY_zero, dnfY_zero, dnfD_zero, dnfD_zero]; exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    | succ n =>
      obtain ⟨hYs, hDs⟩ := dnf_succ lam O n
      obtain ⟨hYs', hDs'⟩ := dnf_succ lam' O' n
      have hQ : ∀ s ∈ Icc (0 : ℝ) 1, dnfQ lam O (dnfY lam O) (dnfD lam O) (n + 1) s
          = dnfQ lam' O' (dnfY lam' O') (dnfD lam' O') (n + 1) s := by
        intro s hs
        simp only [dnfQ, dnfTerm]
        congr 1
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [hOe _ hs, dnfE_eqOn_Icc hl hs, (ih k (Finset.mem_range.mp hk)).1 hs]
        · refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun l hl' ↦ ?_
          have hk' := Finset.mem_range.mp hk
          have hl'' := Finset.mem_range.mp hl'
          split_ifs
          · rw [iteratedDeriv_eqOn_Icc (contDiff_dnf hlam hO hNA k).1 (contDiff_dnf hlam' hO' hNA' k).1
              (ih k hk').1 _ hs, dnfE_eqOn_Icc hl hs, (ih l hl'').2 hs]
          · rfl
      refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
      · rw [hYs, hYs']
        simp only [dnfStepY, hQ s hs, hl _ hs]
      · rw [hDs, hDs']
        simp only [dnfStepD, hQ s hs, hl _ hs]

theorem dnfOverlap_eqOn_Icc {A A' : ℝ → 𝕄} (hA : ContDiff ℝ ∞ A) (hA' : ContDiff ℝ ∞ A')
    (h : EqOn A A' (Icc 0 1)) (n : ℕ) : EqOn (dnfOverlap A n) (dnfOverlap A' n) (Icc 0 1) := by
  intro s hs
  simp only [dnfOverlap, iteratedDeriv_eqOn_Icc hA hA' h n hs, h hs]

/-- **The truncated gauge on `[0,1]` does not depend on the extension.** Two smooth, everywhere non-aliased data
(eigenvalues and frames) that agree on `[0,1]` give the same truncated gauge `Σ_{k ≤ K} ε^k Y_k(s)` and the same
truncated phases `Σ_{l ≤ K} ε^l D_l(s)` at every `s ∈ [0,1]`. -/
theorem dnfGauge_eqOn_Icc {lam lam' : Fin d → ℝ → ℝ} (hlam : ∀ p, ContDiff ℝ ∞ (lam p))
    (hlam' : ∀ p, ContDiff ℝ ∞ (lam' p)) {A A' : ℝ → 𝕄} (hA : ContDiff ℝ ∞ A) (hA' : ContDiff ℝ ∞ A')
    (hNA : ∀ s, ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1)
    (hNA' : ∀ s, ∀ p q, p ≠ q → Complex.exp (I * ((lam' p s : ℂ) - lam' q s)) ≠ 1)
    (hl : ∀ p, EqOn (lam p) (lam' p) (Icc 0 1)) (hAe : EqOn A A' (Icc 0 1)) (K : ℕ) (ε : ℝ) :
    EqOn (dnfGauge lam A K ε) (dnfGauge lam' A' K ε) (Icc 0 1) ∧
      EqOn (dnfPhase lam A K ε) (dnfPhase lam' A' K ε) (Icc 0 1) := by
  have key := dnf_eqOn_Icc hlam hlam' (contDiff_dnfOverlap hA) (contDiff_dnfOverlap hA') hNA hNA' hl
    (dnfOverlap_eqOn_Icc hA hA' hAe)
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · simp only [dnfGauge]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [(key k).1 hs]
  · simp only [dnfPhase]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [(key k).2 hs]

end RoundedClocksExt
