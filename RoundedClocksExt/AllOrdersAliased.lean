/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersResFrame

/-!
# The aliased-crossing reduction (item (9b), owner 14:11)

Near an aliased crossing `λ_p - λ_q = 2πk`, `k ≠ 0`, the Hamiltonian `H̃ = H - 2πk P_p` (`P_p` the spectral
projection of `λ_p`) has the same eigenprojections, `e^{-iH̃} = e^{-iH}` (`exp_two_pi_int_smul_proj`), and
width `< 2π` near the crossing. So the product `V_H(T)` is that of `H̃` (Theorem `fold`), and
`V - U_H = (V - U_{H̃}) + (U_{H̃} - U_H)`: the first is `O(T^{-K})` by Theorem `all` for `H̃`, the second is
a two-level true-crossing problem (`aliased_reduction`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `(cP)^{n+1} = c^{n+1} P` for an idempotent `P`. -/
theorem smul_idem_pow_succ {P : 𝕄} (hP : P * P = P) (c : ℂ) (n : ℕ) :
    (c • P) ^ (n + 1) = c ^ (n + 1) • P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, smul_mul_smul_comm, hP, ← pow_succ]

/-- `e^{cP} = 1 + (e^c - 1)P` for an idempotent `P`. -/
theorem exp_smul_idem {P : 𝕄} (hP : P * P = P) (c : ℂ) :
    NormedSpace.exp (c • P) = 1 + (Complex.exp c - 1) • P := by
  letI : NormedAlgebra ℚ 𝕄 := NormedAlgebra.restrictScalars ℚ ℂ 𝕄
  have hs : Summable (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • (c • P) ^ n) :=
    NormedSpace.expSeries_summable' (𝕂 := ℂ) (c • P)
  have hsc : Summable (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) * c ^ n) := by
    simpa [smul_eq_mul] using NormedSpace.expSeries_summable' (𝕂 := ℂ) c
  rw [NormedSpace.exp_eq_tsum ℂ]
  beta_reduce
  rw [hs.tsum_eq_zero_add]
  have hsc' : Summable (fun n : ℕ ↦ (((n + 1).factorial : ℂ)⁻¹) * c ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hsc
  have e1 : ∀ n : ℕ, (((n + 1).factorial : ℂ)⁻¹) • (c • P) ^ (n + 1) =
      ((((n + 1).factorial : ℂ)⁻¹) * c ^ (n + 1)) • P := fun n ↦ by
    rw [smul_idem_pow_succ hP, smul_smul]
  simp only [e1]
  rw [hsc'.tsum_smul_const P]
  have hexp : Complex.exp c = 1 + ∑' n : ℕ, (((n + 1).factorial : ℂ)⁻¹) * c ^ (n + 1) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
    beta_reduce
    simp only [smul_eq_mul]
    rw [hsc.tsum_eq_zero_add]
    simp
  rw [hexp]
  simp

/-- **`e^{-iH̃} = e^{-iH}`:** `e^{2πi k P} = 1` for an idempotent `P` and an integer `k`. -/
theorem exp_two_pi_int_smul_proj {P : 𝕄} (hP : P * P = P) (k : ℤ) :
    NormedSpace.exp ((2 * π * I : ℂ) • ((k : ℂ) • P)) = 1 := by
  rw [smul_smul, exp_smul_idem hP]
  have : Complex.exp (2 * π * I * k) = 1 := by
    rw [show (2 * π * I * k : ℂ) = k * (2 * π * I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I k
  rw [this, sub_self, zero_smul, add_zero]

/-- **The aliased-crossing reduction (9b).** `H = H̃ + 2πQ` with `Q` Hermitian, commuting with `H̃`,
`e^{2πiQ} = 1` (e.g. `Q = k P_p`, `exp_two_pi_int_smul_proj`), and `H̃` of width `≤ w < 2π`. For every `K`
there is `C` (dimension-free) with: for every evolution `Ũ` of the corrected Hamiltonian of `H̃` and every
`U` (e.g. the evolution of `H`),
`‖V_H(T) - e^{-iH(1)/2} U(T-½ ← ½) e^{-iH(0)/2}‖ ≤ C/T^K + ‖Ũ(T-½ ← ½) - U(T-½ ← ½)‖`;
the last term is the two-level true-crossing problem. -/
theorem aliased_reduction (K : ℕ) {w : ℝ} (hw : w < 2 * π) (hw0 : 0 ≤ w) {b : ℝ} (hb0 : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero d] (H Ht Q : ℝ → Matrix (Fin d) (Fin d) ℂ)
      (hHt : ∀ s ∈ Icc (0 : ℝ) 1, (Ht s).IsHermitian),
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hHt s hs).eigenvalues p - (hHt s hs).eigenvalues q| ≤ w) →
      ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) Ht (Icc 0 1) →
      (∀ j, 1 ≤ j → j ≤ K + 1 → ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin j Ht (Icc 0 1) y‖ ≤ b) →
      (∀ s ∈ Icc (0 : ℝ) 1, H s = Ht s + ((2 * π : ℝ) : ℂ) • Q s) →
      (∀ s ∈ Icc (0 : ℝ) 1, (Q s).IsHermitian) →
      (∀ s ∈ Icc (0 : ℝ) 1, Commute (Ht s) (Q s)) →
      (∀ s ∈ Icc (0 : ℝ) 1, NormedSpace.exp ((2 * π * I : ℂ) • Q s) = 1) →
      ∀ T : ℕ, 2 ≤ T → ∀ Ut U : ℝ → Matrix (Fin d) (Fin d) ℂ,
        IsEvolution (fun t ↦ corrGen Ht (PhiOn (Icc 0 1) Ht) K (1 / T) (t / T)) Ut 0 T →
        ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) -
          evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U (1 / 2))) * evol (H 0) (1 / 2)‖ ≤
            C / T ^ K + ‖Ut ((T : ℝ) - 1 / 2) * star (Ut (1 / 2)) -
              U ((T : ℝ) - 1 / 2) * star (U (1 / 2))‖ := by
  obtain ⟨C, hC0, hC⟩ := fold_global_dimfree K hw hw0 hb0
  refine ⟨C, hC0, ?_⟩
  intro d _ H Ht Q hHt hwidth hsm hb hHQ hQh hcomm hQ T hT Ut U hUt
  have hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian := fun s hs ↦ by
    rw [hHQ s hs]; exact (hHt s hs).add (isHermitian_real_smul _ (hQh s hs))
  exact thm_split_second H hH Ut U _ _
    (hC d H Ht Q hHt hwidth hsm hb hHQ hQh hcomm hQ T hT Ut hUt) le_rfl

end RoundedClocksExt
