/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDiscreteNFDrift
public import RoundedClocksExt.AllOrdersDiscreteNFSmooth

/-!
# Target G3: the end conditions of the drift phases from those of the diagonal corrections

`dnf_clock_drift` asks the explicit log coefficients `ℓ_{m,p}` to be smooth with matching jets (value and
derivatives of orders `1..K`) at `0` and `1`. Smooth functions with matching jets at `0` and `1` up to order `K`
are closed under sums, products and constants (Leibniz rule), and `ℓ_{m,p}` is a polynomial in the diagonal
corrections `(D_l)_pp`, `1 ≤ l ≤ K`. Smoothness of `D_l` holds under smooth data and non-aliasing
(`contDiff_dnf`). So it suffices that the jets of `(D_l)_pp` match at the ends.

* `EndJet K f`: `f` smooth and `f^{(j)}(1) = f^{(j)}(0)` for `j ≤ K`; closure lemmas;
* `endJet_logCoef`: `ℓ_m` inherits `EndJet` from the `a_l`;
* `dnf_clock_drift_of_jets`: the clock with integrated drift phases, hypotheses on `(D_l)_pp` only.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators
open Complex Set
open scoped ContDiff

noncomputable section

namespace RoundedClocksExt

/-- `f` is smooth and its jets of order `≤ K` at `0` and `1` agree. -/
def EndJet (K : ℕ) (f : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ j, j ≤ K → iteratedDeriv j f 1 = iteratedDeriv j f 0

theorem contDiffAt_of_smooth {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (j : ℕ) (x : ℝ) : ContDiffAt ℝ j f x :=
  (contDiff_infty.mp hf j).contDiffAt

theorem endJet_const (K : ℕ) (c : ℂ) : EndJet K (fun _ ↦ c) :=
  ⟨contDiff_const, fun j _ ↦ by simp only [iteratedDeriv_const]⟩

theorem EndJet.add {K : ℕ} {f g : ℝ → ℂ} (hf : EndJet K f) (hg : EndJet K g) :
    EndJet K (fun s ↦ f s + g s) := by
  refine ⟨hf.1.add hg.1, fun j hj ↦ ?_⟩
  rw [iteratedDeriv_fun_add (contDiffAt_of_smooth hf.1 j 1) (contDiffAt_of_smooth hg.1 j 1),
    iteratedDeriv_fun_add (contDiffAt_of_smooth hf.1 j 0) (contDiffAt_of_smooth hg.1 j 0), hf.2 j hj, hg.2 j hj]

theorem EndJet.mul {K : ℕ} {f g : ℝ → ℂ} (hf : EndJet K f) (hg : EndJet K g) :
    EndJet K (fun s ↦ f s * g s) := by
  refine ⟨hf.1.mul hg.1, fun j hj ↦ ?_⟩
  change iteratedDeriv j (f * g) 1 = iteratedDeriv j (f * g) 0
  rw [iteratedDeriv_mul (contDiffAt_of_smooth hf.1 j 1) (contDiffAt_of_smooth hg.1 j 1),
    iteratedDeriv_mul (contDiffAt_of_smooth hf.1 j 0) (contDiffAt_of_smooth hg.1 j 0)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [hf.2 i (hi'.trans hj), hg.2 (j - i) ((Nat.sub_le j i).trans hj)]

theorem EndJet.sum {K : ℕ} {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℂ} (hf : ∀ i ∈ S, EndJet K (f i)) :
    EndJet K (fun s ↦ ∑ i ∈ S, f i s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using endJet_const K 0
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a S)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem EndJet.prod {K : ℕ} {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℂ} (hf : ∀ i ∈ S, EndJet K (f i)) :
    EndJet K (fun s ↦ ∏ i ∈ S, f i s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using endJet_const K 1
  | insert a S ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a S)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **The log coefficients inherit the end conditions.** If every `a_l`, `1 ≤ l ≤ K`, is smooth with matching
jets of order `≤ K'` at `0` and `1`, so is `s ↦ ℓ_m(a(s))`. -/
theorem endJet_logCoef {K' : ℕ} {b : ℕ → ℝ → ℂ} (K m : ℕ) (hb : ∀ l ∈ Finset.Ico 1 (K + 1), EndJet K' (b l)) :
    EndJet K' (fun s ↦ logCoef (fun l ↦ b l s) K m) := by
  unfold logCoef logTerm
  refine EndJet.sum _ fun x hx ↦ (endJet_const _ _).mul (EndJet.prod _ fun i _ ↦ hb _ ?_)
  have h := (Finset.mem_filter.mp hx).1
  simp only [logIdx, Finset.mem_sigma, Fintype.mem_piFinset] at h
  exact h.2 i

section Clock

open scoped Matrix.Norms.L2Operator
open Matrix

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **The clock with integrated drift phases, end conditions on the diagonal corrections.** Smooth eigenvalues
`λ_p`, smooth unitary eigenframe `A`, non-aliasing `e^{i(λ_p−λ_q)} ≠ 1` (`p ≠ q`) at every `s`, and for every `p`
and `1 ≤ l ≤ K` the diagonal correction `(D_l)_pp` has equal values and equal derivatives of orders `1..K` at `0`
and `1`. Then for all large `N`
`‖V_N A(0) B̃_0 − A(1) B̃_N diag(∏_k e^{−iλ_p(k/N)} · exp(i Im Σ_{m≤K} N^{1−m} ∫₀¹ ℓ_{m,p}))‖ ≤ C N^{−K}`. -/
theorem dnf_clock_drift_of_jets (lam : Fin d → ℝ → ℝ) (hlam : ∀ p, ContDiff ℝ ∞ (lam p)) {A : ℝ → 𝕄} {K : ℕ}
    (hAu : ∀ s, (A s)ᴴ * A s = 1) (hA : ContDiff ℝ ∞ A)
    (hNA : ∀ s, ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1)
    (hD : ∀ p, ∀ l ∈ Finset.Ico 1 (K + 1), ∀ j, j ≤ K →
      iteratedDeriv j (fun s ↦ dnfD lam (dnfOverlap A) l s p p) 1 =
        iteratedDeriv j (fun s ↦ dnfD lam (dnfOverlap A) l s p p) 0) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ‖stepProd (fun k ↦ A ((k : ℝ) / N) * diagonal (fun p ↦ Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ))) *
            (A ((k : ℝ) / N))ᴴ) N *
          (A 0 * colNormalize (dnfGauge lam A K (1 / N) 0)) -
        A 1 * colNormalize (dnfGauge lam A K (1 / N) 1) *
          diagonal (fun p ↦ (∏ k ∈ Finset.range N, Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ))) *
            exp (I * ((∑ m ∈ Finset.range (K + 1), ((1 / N : ℝ) : ℂ) ^ m * ((N : ℂ) *
              ∫ x in (0 : ℝ)..1, logCoef (fun l ↦ dnfD lam (dnfOverlap A) l x p p) K m)).im : ℂ)))‖ ≤
        C / (N : ℝ) ^ K := by
  have hdnf := contDiff_dnf hlam (contDiff_dnfOverlap hA) hNA
  have hJ : ∀ p, ∀ m, EndJet K (fun s ↦ logCoef (fun l ↦ dnfD lam (dnfOverlap A) l s p p) K m) := fun p m ↦
    endJet_logCoef K m fun l hl ↦ ⟨dnf_contDiff_iff_entry.mp (hdnf l).2 p p, hD p l hl⟩
  refine dnf_clock_drift lam (fun p ↦ (hlam p).continuous) hAu (by exact_mod_cast contDiff_infty.mp hA (K + 1))
    (fun k _ ↦ by exact_mod_cast contDiff_infty.mp (hdnf k).1 (K + 1)) (fun s _ ↦ hNA s)
    (fun p m _ ↦ (hJ p m).1) (fun p m _ ↦ (hJ p m).2 0 (Nat.zero_le _)) (fun p m _ j _ hj ↦ (hJ p m).2 j hj)

end Clock

end RoundedClocksExt
