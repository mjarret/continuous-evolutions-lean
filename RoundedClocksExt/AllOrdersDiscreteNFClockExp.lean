/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDiscreteNFClock
public import RoundedClocksExt.AllOrdersAliasedSelected

/-!
# Target G3: the unit-step product of `H` follows the truncated discrete normal form

`dnf_clock_uniform` states the clock estimate with the steps written in eigenframe form
`A(k/N) e^{−iΛ(k/N)} A(k/N)†`. Here the steps are the exponentials `e^{−iH(k/N)}` themselves.

* `evol_eigenframe`: `H = A diag(λ) A†` with `A` unitary gives `e^{−iH} = A diag(e^{−iλ}) A†`.
* `unitProduct_eq_stepProd`: the unit-step product `e^{−iH((N−1)/N)} ⋯ e^{−iH(0)}` is `stepProd` of the steps.
* `dnf_unitProduct_uniform`: if `H(s) = A(s) diag(λ(s)) A(s)†` on `[0,1]`, the estimate of `dnf_clock_uniform`
  holds with the unit-step product of `H` in place of the eigenframe product.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **One step in the eigenframe.** If `A` is unitary, `e^{−i A diag(λ) A†} = A diag(e^{−iλ}) A†`. -/
theorem evol_eigenframe (A : 𝕄) (hA : Aᴴ * A = 1) (lam : Fin d → ℝ) :
    evol (A * diagonal (fun p ↦ (lam p : ℂ)) * Aᴴ) 1 =
      A * diagonal (fun p ↦ Complex.exp (-I * (lam p : ℂ))) * Aᴴ := by
  let u : 𝕄ˣ := ⟨A, Aᴴ, mul_eq_one_comm.mp hA, hA⟩
  have hc : (1 : ℝ) • (-I • (A * diagonal (fun p ↦ (lam p : ℂ)) * Aᴴ)) =
      (u : 𝕄) * diagonal (fun p ↦ -I * (lam p : ℂ)) * ((u⁻¹ : 𝕄ˣ) : 𝕄) := by
    rw [one_smul, ← smul_mul_assoc, ← mul_smul_comm, ← Matrix.diagonal_smul]
    rfl
  rw [evol, hc, Matrix.exp_units_conj, Matrix.exp_diagonal]
  congr 2
  rw [Pi.exp_def]
  funext p
  rw [← Complex.exp_eq_exp_ℂ]

/-- The unit-step product of `H` is the ordered product of its steps `e^{−iH(k/N)}`. -/
theorem unitProduct_eq_stepProd (H : ℝ → 𝕄) (N : ℕ) :
    (unitProduct H N).1 = stepProd (fun k ↦ evol (H ((k : ℝ) / N)) 1) N := by
  simp only [unitProduct]
  generalize hT : (fun j : ℕ ↦ H ((j : ℝ) / N)) = G
  have : ∀ n, UnitaryProducts.pieceProduct (fun _ ↦ 1) G n = stepProd (fun k ↦ evol (G k) 1) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [UnitaryProducts.pieceProduct, stepProd, ih]
  rw [this]
  subst hT
  rfl

/-- **G3, clock form.** Let `H(s) = A(s) diag(λ(s)) A(s)†` for `s ∈ [0,1]`, with the hypotheses of
`dnf_clock_uniform`. Then for all large `N` the unit-step product `V_N = e^{−iH((N−1)/N)} ⋯ e^{−iH(0)}` satisfies
`‖V_N A(0) B̃_0 − A(1) B̃_N diag(∏_k e^{−iλ_p(k/N)} u_kp)‖ ≤ 8C/N^K`. -/
theorem dnf_unitProduct_uniform (H : ℝ → 𝕄) (lam : Fin d → ℝ → ℝ) (hlam : ∀ p, Continuous (lam p))
    {A : ℝ → 𝕄} {K : ℕ}
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s = A s * diagonal (fun p ↦ (lam p s : ℂ)) * (A s)ᴴ)
    (hAu : ∀ s, (A s)ᴴ * A s = 1) (hA : ContDiff ℝ (K + 1) A)
    (hY : ∀ k ∈ Finset.range (K + 1), ContDiff ℝ (K + 1) (dnfY lam (dnfOverlap A) k))
    (hNA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ‖(unitProduct H N).1 * (A 0 * colNormalize (dnfGauge lam A K (1 / N) 0)) -
        A 1 * colNormalize (dnfGauge lam A K (1 / N) 1) *
          diagonal (fun p ↦ ∏ k ∈ Finset.range N,
            (Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ)) *
              unitPhase (dnfPhase lam A K (1 / N) ((k : ℝ) / N) p p *
                colNorm (dnfGauge lam A K (1 / N) (((k + 1 : ℕ) : ℝ) / N)) p /
                colNorm (dnfGauge lam A K (1 / N) ((k : ℝ) / N)) p)))‖ ≤ 8 * C / (N : ℝ) ^ K := by
  obtain ⟨C, N₀, h⟩ := dnf_clock_uniform lam hlam hAu hA hY hNA
  refine ⟨C, N₀, fun N hN ↦ ?_⟩
  have hP : (unitProduct H N).1 =
      stepProd (fun k ↦ A ((k : ℝ) / N) * diagonal (fun p ↦ Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ))) *
        (A ((k : ℝ) / N))ᴴ) N := by
    rw [unitProduct_eq_stepProd]
    have : ∀ n ≤ N, stepProd (fun k ↦ evol (H ((k : ℝ) / N)) 1) n =
        stepProd (fun k ↦ A ((k : ℝ) / N) * diagonal (fun p ↦ Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ))) *
          (A ((k : ℝ) / N))ᴴ) n := by
      intro n hn
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [stepProd, stepProd, ih (by omega)]
        congr 1
        have hmem : ((n : ℝ) / N) ∈ Icc (0 : ℝ) 1 := by
          have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
          exact ⟨by positivity, by rw [div_le_one hNpos]; exact_mod_cast (show n ≤ N by omega)⟩
        rw [hHA _ hmem, evol_eigenframe _ (hAu _)]
    exact this N le_rfl
  rw [hP]
  exact h N hN

end RoundedClocksExt
