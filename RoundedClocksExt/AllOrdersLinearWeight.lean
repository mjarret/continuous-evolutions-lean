/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersInterval

/-!
# Target G2: the corrections have weight `n` under rescaling of time

The local antiderivative of `linear-identity.tex` (thm:antideriv) uses three operators on local expressions: the
total derivative `D`, the index lowering `f` and the weight `W`, with `W F = m F` for an expression of weight `m`.
This file proves the semantic content of `W` for the canonical corrections: if the family is rescaled,
`H_c(s) = H(c s)`, then every correction rescales by the `n`-th power,

* `PhiOn_comp_mul`: `Φ_n[H_c](s) = c^n Φ_n[H](c s)` for every `n`, every real `c` and every `s`,

for `H` smooth on `ℝ` and non-aliased (`S(ad_{H(s)})` invertible) at every `s`. No width bound is used. The
Dyson coefficients are homogeneous (`dysonG_smul_pow`): scaling the order-`m` generator by `c^m` scales the
order-`q` coefficient by `c^q`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- Homogeneity of the Dyson coefficients: scaling the order-`m` generator by `c^m` scales the order-`q`
coefficient by `c^q`. -/
theorem dysonG_smul_pow (g : ℕ → ℝ → 𝕄) (c : ℝ) :
    ∀ q τ, dysonG (fun m σ ↦ (c ^ m) • g m σ) q τ = (c ^ q) • dysonG g q τ := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    cases q with
    | zero => intro τ; simp [dysonG_zero]
    | succ q =>
      intro τ
      rw [dysonG_succ, dysonG_succ]
      have h : ∀ σ, (∑ m ∈ Finset.range (q + 1),
          (c ^ (m + 1)) • g (m + 1) σ * dysonG (fun m σ ↦ (c ^ m) • g m σ) (q - m) σ) =
          (c ^ (q + 1)) • ∑ m ∈ Finset.range (q + 1), g (m + 1) σ * dysonG g (q - m) σ := by
        intro σ
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm' : m < q + 1 := Finset.mem_range.mp hm
        rw [ih (q - m) (by omega), smul_mul_smul_comm, ← pow_add]
        congr 2; omega
      simp_rw [h, intervalIntegral.integral_smul, smul_comm (-I) ((c : ℝ) ^ (q + 1))]

theorem iteratedDeriv_comp_mul_matrix {f : ℝ → 𝕄} (hf : ContDiff ℝ ∞ f) (c : ℝ) (k : ℕ) (s : ℝ) :
    iteratedDeriv k (fun x ↦ f (c * x)) s = (c ^ k) • iteratedDeriv k f (c * s) := by
  have := iteratedDeriv_comp_const_smul (n := k) (hf.of_le (by exact_mod_cast le_top)) c
  simpa using congrFun this s

/-- **Weight `n`.** Rescaling time by `c` rescales the `n`-th canonical correction by `c^n`. -/
theorem PhiOn_comp_mul (H : ℝ → 𝕄) (hsm : ContDiff ℝ ∞ H) (hunit : ∀ s, IsUnit (cellAvgL (H s))) (c : ℝ) :
    ∀ n s, PhiOn univ (fun x ↦ H (c * x)) n s = (c ^ n) • PhiOn univ H n (c * s) := by
  have hsmΦ : ∀ n, ContDiff ℝ ∞ (PhiOn univ H n) := fun n ↦
    contDiffOn_univ.mp (contDiffOn_PhiOn_of_isUnit uniqueDiffOn_univ H (fun s _ ↦ hunit s)
      (contDiffOn_univ.mpr hsm) n)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => intro s; simp [PhiOn_zero]
    | succ n =>
      intro s
      -- the truncated families satisfy the scaling relation at every index
      set Φc := truncPhiOn univ (fun x ↦ H (c * x)) (n + 1)
      set Φ := truncPhiOn univ H (n + 1)
      have hrel : ∀ l, Φc l = fun x ↦ (c ^ l) • Φ l (c * x) := by
        intro l; funext x
        by_cases hl : l < n + 1
        · simp only [Φc, Φ, truncPhiOn, if_pos hl]; exact ih l hl x
        · simp only [Φc, Φ, truncPhiOn, if_neg hl, Pi.zero_apply, smul_zero]
      have hΦsm : ∀ l, ContDiff ℝ ∞ (Φ l) := by
        intro l; by_cases hl : l < n + 1
        · simp only [Φ, truncPhiOn, if_pos hl]; exact hsmΦ l
        · simp only [Φ, truncPhiOn, if_neg hl]; exact contDiff_const
      have hΦd : ∀ l k, iteratedDeriv k (fun x ↦ (c ^ l) • Φ l (c * x)) s =
          (c ^ (l + k)) • iteratedDeriv k (Φ l) (c * s) := by
        intro l k
        have : (fun x ↦ (c ^ l) • Φ l (c * x)) = (c ^ l) • (fun x ↦ Φ l (c * x)) := rfl
        rw [this, iteratedDeriv_const_smul_field, iteratedDeriv_comp_mul_matrix (hΦsm l), smul_smul, pow_add]
      have hv : ∀ m τ, vCoeffOn univ (fun x ↦ H (c * x)) Φc m s τ =
          (c ^ m) • vCoeffOn univ H Φ m (c * s) τ := by
        intro m τ
        simp only [vCoeffOn, iteratedDerivWithin_univ, hrel, hΦd, iteratedDeriv_comp_mul_matrix hsm, smul_add,
          Finset.smul_sum]
        congr 1
        · rw [smul_comm]
        · refine Finset.sum_congr rfl fun l hl ↦ ?_
          have hl' := Finset.mem_Icc.mp hl
          rw [show l + (m - l) = m by omega, smul_comm]
      have hu : ∀ m τ, uCoeffOn univ (fun x ↦ H (c * x)) Φc m s τ =
          (c ^ m) • uCoeffOn univ H Φ m (c * s) τ := by
        intro m τ
        simp only [uCoeffOn, hv, conjH, Matrix.mul_smul, Matrix.smul_mul]
      have hd : cellCoeffOn univ (fun x ↦ H (c * x)) Φc (n + 1) s =
          (c ^ (n + 1)) • cellCoeffOn univ H Φ (n + 1) (c * s) := by
        simp only [cellCoeffOn, dysonOn]
        rw [← dysonG_smul_pow]
        congr 1; funext m τ; exact hu m τ
      rw [PhiOn_succ, PhiOn_succ, hd, map_smul, smul_comm]

end RoundedClocksExt
