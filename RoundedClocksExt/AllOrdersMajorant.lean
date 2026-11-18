/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersCell

/-!
# All orders: the majorant bound for the Dyson coefficients

Towards Lemma `cell` of `analysis/higher-order/allorders.tex`: for a generator family with
`‖g_m(τ)‖ ≤ M_m` on the cell and `Σ_{m ≤ q} M_m ≤ B`, the Dyson coefficients satisfy
`‖U_q(τ)‖ ≤ e^{B(τ + 1/2)} - 1` for `q ≥ 1` (`norm_dysonG_le`). For the generator truncated at order
`K` (so `B = Σ_{m ≤ K} M_m`) this bound is uniform in `q`, and the tail `Σ_{q > K} ε^q c_q` is
`O(ε^{K+1})` for `ε ≤ 1/2` by the geometric series.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem norm_one_le' : ‖(1 : 𝕄)‖ ≤ 1 :=
  norm_le_one_of_star_mul_self (by rw [star_one, one_mul])

/-- `∫_{-1/2}^{τ} B e^{B(σ + 1/2)} dσ = e^{B(τ + 1/2)} - 1`. -/
theorem integral_exp_majorant (B τ : ℝ) :
    ∫ σ in (-1 / 2 : ℝ)..τ, Real.exp (B * (σ + 1 / 2)) * B = Real.exp (B * (τ + 1 / 2)) - 1 := by
  have hd : ∀ σ : ℝ, HasDerivAt (fun σ ↦ Real.exp (B * (σ + 1 / 2)))
      (Real.exp (B * (σ + 1 / 2)) * B) σ := fun σ ↦ by
    have := (((hasDerivAt_id σ).add_const (1 / 2 : ℝ)).const_mul B).exp
    simpa using this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    ((by fun_prop : Continuous fun σ : ℝ ↦ Real.exp (B * (σ + 1 / 2)) * B).intervalIntegrable _ _)]
  norm_num

/-- **Majorant bound.** If `‖g_m(τ)‖ ≤ M m` on the cell for `m ≥ 1` and `Σ_{m=1}^{q} M m ≤ B` for
every `q`, then `‖U_q(τ)‖ ≤ e^{B(τ+1/2)}` for all `q`, and `≤ e^{B(τ+1/2)} - 1` for `q ≥ 1`. -/
theorem norm_dysonG_le {g : ℕ → ℝ → 𝕄} {M : ℕ → ℝ} {B : ℝ}
    (hB0 : 0 ≤ B) (hM : ∀ m, 1 ≤ m → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖g m τ‖ ≤ M m)
    (hMB : ∀ q, ∑ m ∈ Finset.range q, M (m + 1) ≤ B) :
    ∀ q, ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      ‖dysonG g q τ‖ ≤ Real.exp (B * (τ + 1 / 2)) - (if q = 0 then 0 else 1) := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro τ hτ
    have hτ0 : 0 ≤ B * (τ + 1 / 2) := mul_nonneg hB0 (by linarith [hτ.1])
    cases q with
    | zero =>
      rw [dysonG_zero]
      simp only [if_true, sub_zero]
      exact norm_one_le'.trans (Real.one_le_exp hτ0)
    | succ q =>
      rw [dysonG_succ, norm_smul, norm_neg, Complex.norm_I, one_mul]
      simp only [Nat.succ_ne_zero, if_false]
      have hle : ∀ σ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
          ‖∑ m ∈ Finset.range (q + 1), g (m + 1) σ * dysonG g (q - m) σ‖ ≤
            Real.exp (B * (σ + 1 / 2)) * B := by
        intro σ hσ
        have hexp := Real.exp_pos (B * (σ + 1 / 2))
        refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ m ∈ Finset.range (q + 1), ‖g (m + 1) σ * dysonG g (q - m) σ‖ ≤
            M (m + 1) * Real.exp (B * (σ + 1 / 2)) := by
          intro m hm
          have hm' := Finset.mem_range.mp hm
          have h1 := hM (m + 1) (by omega) σ hσ
          have h2 := ih (q - m) (by omega) σ hσ
          have h2' : ‖dysonG g (q - m) σ‖ ≤ Real.exp (B * (σ + 1 / 2)) := by
            refine h2.trans ?_
            split_ifs <;> linarith
          exact (norm_mul_le _ _).trans (mul_le_mul h1 h2' (norm_nonneg _)
            ((norm_nonneg _).trans h1))
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [← Finset.sum_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (hMB (q + 1)) hexp.le
      calc ‖∫ σ in (-1 / 2 : ℝ)..τ, ∑ m ∈ Finset.range (q + 1), g (m + 1) σ * dysonG g (q - m) σ‖
          ≤ ∫ σ in (-1 / 2 : ℝ)..τ, Real.exp (B * (σ + 1 / 2)) * B := by
            refine intervalIntegral.norm_integral_le_of_norm_le hτ.1
              (Filter.Eventually.of_forall fun σ hσ ↦ hle σ ⟨hσ.1.le, hσ.2.trans hτ.2⟩) ?_
            exact (by fun_prop : Continuous fun σ : ℝ ↦
              Real.exp (B * (σ + 1 / 2)) * B).intervalIntegrable _ _
        _ = Real.exp (B * (τ + 1 / 2)) - 1 := integral_exp_majorant B τ

/-- The majorant bound for `q ≥ 1`, in the form used for the tail. -/
theorem norm_dysonG_le_of_pos {g : ℕ → ℝ → 𝕄} {M : ℕ → ℝ} {B : ℝ}
    (hB0 : 0 ≤ B) (hM : ∀ m, 1 ≤ m → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖g m τ‖ ≤ M m)
    (hMB : ∀ q, ∑ m ∈ Finset.range q, M (m + 1) ≤ B) {q : ℕ} (hq : 1 ≤ q) :
    ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖dysonG g q τ‖ ≤ Real.exp B - 1 := by
  intro τ hτ
  have h := norm_dysonG_le hB0 hM hMB q τ hτ
  rw [if_neg (by omega)] at h
  refine h.trans (sub_le_sub_right (Real.exp_le_exp.2 ?_) 1)
  nlinarith [hτ.2, hB0]

/-- The crude uniform bound `‖U_q(τ)‖ ≤ e^B` on the cell. -/
theorem norm_dysonG_le_exp {g : ℕ → ℝ → 𝕄} {M : ℕ → ℝ} {B : ℝ}
    (hB0 : 0 ≤ B) (hM : ∀ m, 1 ≤ m → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖g m τ‖ ≤ M m)
    (hMB : ∀ q, ∑ m ∈ Finset.range q, M (m + 1) ≤ B) (q : ℕ) :
    ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖dysonG g q τ‖ ≤ Real.exp B := by
  intro τ hτ
  refine (norm_dysonG_le hB0 hM hMB q τ hτ).trans ?_
  have h1 : B * (τ + 1 / 2) ≤ B := by nlinarith [hτ.2, hB0]
  have h2 := Real.exp_le_exp.2 h1
  split_ifs <;> linarith

end RoundedClocksExt
