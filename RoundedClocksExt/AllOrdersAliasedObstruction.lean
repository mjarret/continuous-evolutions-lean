/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersEigenstate

/-!
# Item (13b): non-aliasing cannot be dropped on a coupled transition

If every unit step is trivial, `e^{-iH(s)} = 1` on `[0, 1]` (spectrum in `2πℤ`: every transition is aliased), the
product of unit steps is `1` and the rounded clock is `e^{-iH(1)/2} e^{iH(0)/2}`. It then does not move a band
projection `Q₀` of `H(0)` that commutes with `H(1)`, while the evolution carries `Q₀` to `Q₁` up to `O(T^{-K})`
(cited JRS theorem, `leak_evolution_of_lemUnif`). Hence `‖V(T) − e^{iθ} U(T)‖ ≥ ‖(1 − Q₁) Q₀‖ − C T^{-K}` for every
phase `θ`: no corrected evolution can be `O(T^{-K})`-close to the clock once `Q₀ ≠ Q₁`. Example (sharp.tex §2):
`H = 2π P` with `P(s)` a rank-one projection rotating by `π/2` along a flat reparametrization; then `Q₀ = 1 − P(0)`,
`Q₁ = P(0)` and the bound is `1 − C T^{-K}`.

* `unitProduct_eq_one_of_evol_one`: trivial unit steps give the product `1`;
* `aliased_clock_no_transport`: the lower bound.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- If every unit step on `[0, 1]` is trivial, the product of unit steps is `1`. -/
theorem unitProduct_eq_one_of_evol_one (H : ℝ → 𝕄) (hstep : ∀ s ∈ Icc (0 : ℝ) 1, evol (H s) 1 = 1)
    (T : ℕ) : (unitProduct H T).1 = 1 := by
  have key : ∀ n ≤ T, pieceProduct (fun _ ↦ (1 : ℝ)) (fun j ↦ H ((j : ℝ) / T)) n = 1 := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
      rw [pieceProduct, ih (by omega), mul_one]
      refine hstep _ ⟨by positivity, ?_⟩
      rw [div_le_one hTpos]
      exact_mod_cast (show n ≤ T by omega)
  exact key T le_rfl

/-- **Aliasing obstruction.** Under the hypotheses of item (12) (cited JRS theorem, `C^∞` Hermitian family with flat
ends, a band `(a, b)` of the family) but with every unit step trivial (`e^{-iH(s)} = 1` on `[0, 1]`) and the initial
band projection `Q₀` commuting with `H(1)`: for every `K ≥ 1` there is `C` with
`‖(1 − Q₁) Q₀‖ − C T^{-K} ≤ ‖V(T) − e^{iθ} U(T)‖` for all `T ≥ 1`, every evolution `U` of `H(t/T)` and every phase
`θ`. -/
theorem aliased_clock_no_transport (hJRS : JRSSecondAdiabatic) (K : ℕ) (hK : 1 ≤ K) (H : ℝ → 𝕄)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0)
    (hstep : ∀ s ∈ Icc (0 : ℝ) 1, evol (H s) 1 = 1)
    {a b : ℝ → ℝ} (hband : spectralWindowFamily false H a b)
    (hcomm : Commute (H 1) (spectralWindowProjector false (H 0) (a 0) (b 0))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 1 ≤ T → ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ H (t / T)) U 0 T → ∀ θ : ℝ,
      ‖(1 - spectralWindowProjector false (H 1) (a 1) (b 1)) *
          spectralWindowProjector false (H 0) (a 0) (b 0)‖ - C / (T : ℝ) ^ K ≤
        ‖roundedClock H T - Complex.exp ((θ : ℂ) * I) • U T‖ := by
  have hH0 : (H 0).IsHermitian := hH 0 ⟨le_rfl, zero_le_one⟩
  have hH1 : (H 1).IsHermitian := hH 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨C, hC0, hC⟩ := leak_evolution_of_lemUnif K (jrs_uniform_family hJRS K hK) H hH hsm hflat0 hflat1 hband
  refine ⟨C, hC0, fun T hT U hU θ ↦ ?_⟩
  set P := spectralWindowProjector false (H 0) (a 0) (b 0) with hPdef
  set Q := spectralWindowProjector false (H 1) (a 1) (b 1) with hQdef
  have hP : IsStarProjection P := isStarProjection_spectralWindowProjector_false hH0 _ _
  have hQ : IsStarProjection Q := isStarProjection_spectralWindowProjector_false hH1 _ _
  have hPn : ‖P‖ ≤ 1 := norm_le_one_of_isStarProjection hP
  have hQn : ‖1 - Q‖ ≤ 1 := norm_le_one_of_isStarProjection hQ.one_sub
  set V := roundedClock H T with hVdef
  have hV : V = evol (H 1) (1 / 2) * evol (H 0) (-(1 / 2)) := by
    rw [hVdef, roundedClock, unitProduct_eq_one_of_evol_one H hstep T, mul_one]
  -- `P` commutes with both end factors, hence with `V`.
  have hc0 : Commute P (evol (H 0) (-(1 / 2))) := commute_spectralWindowProjector_evol hH0 (a 0) (b 0) _
  have hc1 : Commute P (evol (H 1) (1 / 2)) := by
    unfold evol
    exact (((hcomm.symm.smul_right (-I)).smul_right ((1 / 2 : ℝ))).exp_right)
  have hPV : Commute P V := by rw [hV]; exact hc1.mul_right hc0
  have hVu : V ∈ unitary 𝕄 := roundedClock_mem_unitary H hH hT
  -- `‖(1 − Q) P‖ = ‖(1 − Q) V P‖`.
  have hnorm : ‖(1 - Q) * P‖ = ‖(1 - Q) * V * P‖ := by
    rw [mul_assoc, ← hPV.eq, ← mul_assoc, CStarRing.norm_mul_mem_unitary _ hVu]
  have hleak := hC T hT U hU
  set e : ℂ := Complex.exp ((θ : ℂ) * I)
  have he : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hsplit : (1 - Q) * V * P = (1 - Q) * (V - e • U T) * P + (1 - Q) * (e • U T) * P := by
    rw [← add_mul, ← mul_add, sub_add_cancel]
  have h1 : ‖(1 - Q) * (V - e • U T) * P‖ ≤ ‖V - e • U T‖ := by
    calc ‖(1 - Q) * (V - e • U T) * P‖ ≤ ‖1 - Q‖ * ‖V - e • U T‖ * ‖P‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖V - e • U T‖ * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hQn (norm_nonneg _)) hPn (norm_nonneg _)
            (mul_nonneg zero_le_one (norm_nonneg _))
      _ = ‖V - e • U T‖ := by ring
  have h2 : ‖(1 - Q) * (e • U T) * P‖ ≤ C / (T : ℝ) ^ K := by
    rw [mul_smul_comm, smul_mul_assoc, norm_smul, he, one_mul]; exact hleak
  have := norm_add_le ((1 - Q) * (V - e • U T) * P) ((1 - Q) * (e • U T) * P)
  rw [← hsplit, ← hnorm] at this
  linarith

end RoundedClocksExt
