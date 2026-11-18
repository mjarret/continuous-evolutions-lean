/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersResFinal
public import RoundedClocksExt.AllOrdersRatesCor

/-!
# Corollary `rates` for the product against the evolution (resonance.tex)

`res_Z_ode`: the interaction picture `Z = e^{iTΛ} A† X` solves `Z' = -YZ`, `Z(0) = 1`, `‖Z‖ ≤ 1`, with
`X(1) = A(1) e^{-iTΛ(1)} Z(1)`. `PairCrossings`: the crossing hypothesis of Corollary `rates` for one pair.
`thm_res_rates`: under the hypotheses of Theorem `res` (`thm_res`), if every pair of `λ` and of `λ̃ = λ - 2πn` either
never crosses or has finitely many crossings of finite order `ν` with coupling `O(|s - s₀|^r)` in Kato's frame, then
`‖V_H(T+1) - U_H(T+1)‖ ≤ C (T+1)^{-β}` for every `β ≤ min(1, min (r+1)/(ν+r+1))` and all large `T`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **The interaction picture as an ODE** (`res_frame_Z` without Lemma `osc`). -/
theorem res_Z_ode {T : ℝ} {A 𝒜 H X : ℝ → 𝕄} {lam Λ : ℝ → Fin d → ℝ}
    (hA : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt A (𝒜 s * A s) s)
    (hAu : ∀ s ∈ Icc (0:ℝ) 1, star (A s) * A s = 1) (hA0 : A 0 = 1)
    (h𝒜 : ∀ s ∈ Icc (0:ℝ) 1, star (𝒜 s) = -𝒜 s)
    (hHA : ∀ s ∈ Icc (0:ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam s p : ℝ) : ℂ)))
    (hX : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt X (-(I * T) • (H s * X s)) s)
    (hXu : ∀ s ∈ Icc (0:ℝ) 1, star (X s) * X s = 1) (hX0 : X 0 = 1)
    (hΛ : ∀ p, ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun s ↦ Λ s p) (lam s p) s) (hΛ0 : ∀ p, Λ 0 p = 0) :
    ∃ Z : ℝ → 𝕄, X 1 = A 1 * phaseDiag T (fun p ↦ -Λ 1 p) * Z 1 ∧ Z 0 = 1 ∧
      (∀ s ∈ Icc (0:ℝ) 1, HasDerivAt Z
        (-((phaseDiag T (Λ s) * (star (A s) * 𝒜 s * A s) * phaseDiag T (fun p ↦ -Λ s p)) * Z s)) s) ∧
      ∀ s ∈ Icc (0:ℝ) 1, ‖Z s‖ ≤ 1 := by
  set Z : ℝ → 𝕄 := fun s ↦ phaseDiag T (Λ s) * star (A s) * X s with hZdef
  have hZ0 : Z 0 = 1 := by
    simp only [hZdef, hA0, hX0, star_one, mul_one]
    rw [show Λ 0 = fun _ ↦ (0:ℝ) from funext hΛ0, phaseDiag_zero]
  have hZu : ∀ s ∈ Icc (0:ℝ) 1, star (Z s) * Z s = 1 := by
    intro s hs
    have hAu' : A s * star (A s) = 1 := mul_eq_one_comm.mp (hAu s hs)
    have hE : star (phaseDiag T (Λ s) : 𝕄) * phaseDiag T (Λ s) = 1 := by
      rw [star_phaseDiag, phaseDiag_neg_mul]
    simp only [hZdef, StarMul.star_mul, star_star, mul_assoc]
    rw [← mul_assoc (star (phaseDiag T (Λ s))) (phaseDiag T (Λ s)), hE, one_mul,
      ← mul_assoc (A s) (star (A s)), hAu', one_mul, hXu s hs]
  have hZ : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt Z
      (-((phaseDiag T (Λ s) * (star (A s) * 𝒜 s * A s) * phaseDiag T (fun p ↦ -Λ s p)) * Z s)) s := by
    intro s hs
    have h := interaction_picture (hA s hs) (hAu s hs) (h𝒜 s hs) (hHA s hs) (hX s hs)
      (fun p ↦ hΛ p s hs)
    rw [neg_mul] at h
    exact h
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hAu' : A 1 * star (A 1) = 1 := mul_eq_one_comm.mp (hAu 1 h1)
  refine ⟨Z, ?_, hZ0, hZ, fun s hs ↦ norm_le_one_of_star_mul_self (hZu s hs)⟩
  simp only [hZdef]
  calc X 1 = A 1 * (phaseDiag T (fun p ↦ -Λ 1 p) * phaseDiag T (Λ 1)) * star (A 1) * X 1 := by
        rw [phaseDiag_neg_mul, mul_one, hAu', one_mul]
    _ = _ := by simp only [mul_assoc]

/-- **The crossing hypothesis of Corollary `rates`** for one pair with gap `f`, `f'` and coupling `α`: either `f`
never vanishes on `[0, 1]`, or `0 = x₀ < ⋯ < x_m = 1` and each piece holds exactly one zero (possibly an end point of the piece, in particular 0 or 1) of order `ν_k`
(`D₀ = f`, `D₁ = f'`, `D_j' = D_{j+1}`), with `‖α‖ ≤ K_k|s - s₀(k)|^{r_k}` near it in `[0, 1]` and `β ≤ (r_k+1)/(ν_k+r_k+1)`. -/
def PairCrossings (β : ℝ) (f f' : ℝ → ℝ) (α : ℝ → ℂ) : Prop :=
  (∀ s ∈ Icc (0:ℝ) 1, f s ≠ 0) ∨
    ∃ (m : ℕ) (x s0 r K ρ' : ℕ → ℝ) (ν : ℕ → ℕ) (D : ℕ → ℝ → ℝ),
      (∀ s ∈ Icc (0:ℝ) 1, D 0 s = f s) ∧ (∀ s ∈ Icc (0:ℝ) 1, D 1 s = f' s) ∧
      x 0 = 0 ∧ x m = 1 ∧ (∀ k < m, x k < x (k + 1)) ∧ (∀ k < m, 1 ≤ ν k) ∧
      (∀ k < m, ∀ j < ν k, ∀ s, HasDerivAt (D j) (D (j + 1) s) s) ∧
      (∀ k < m, ContinuousAt (D (ν k)) (s0 k)) ∧
      (∀ k < m, ∀ j < ν k, D j (s0 k) = 0) ∧ (∀ k < m, D (ν k) (s0 k) ≠ 0) ∧
      (∀ k < m, s0 k ∈ Icc (x k) (x (k + 1))) ∧
      (∀ k < m, ∀ s ∈ Icc (x k) (x (k + 1)), D 0 s = 0 → s = s0 k) ∧
      (∀ k < m, 0 ≤ r k) ∧ (∀ k < m, 0 ≤ K k) ∧ (∀ k < m, 0 < ρ' k) ∧
      (∀ k < m, ∀ s ∈ Icc (s0 k - ρ' k) (s0 k + ρ' k), s ∈ Icc (0:ℝ) 1 → ‖α s‖ ≤ K k * |s - s0 k| ^ r k) ∧
      (∀ k < m, β ≤ (r k + 1) / ((ν k : ℝ) + r k + 1))

/-- **Corollary `rates`** (resonance.tex): under the hypotheses of Theorem `res`, Kato's transport `A` is such that,
whenever every pair of `λ` and of `λ̃ = λ - 2πn` satisfies the crossing hypothesis `PairCrossings β` with coupling
`α_pq = (A†𝒜A)_pq`, `β ≤ 1`, then `‖V_H(T+1) - U_H(T+1)‖ ≤ C (T+1)^{-β}` for all `T + 1 ≥ T₀` and every evolution
`U_H` of `H(t/(T+1))`. -/
theorem thm_res_rates [NeZero d] {P P' P'' : Fin d → ℝ → Matrix (Fin d) (Fin d) ℂ} {H F Fd : ℝ → 𝕄}
    {lam lam' Λ : ℝ → Fin d → ℝ} (n : Fin d → ℤ)
    (hPh : ∀ p s, (P p s).IsHermitian) (hPP : ∀ p q s, P p s * P q s = if p = q then P p s else 0)
    (hsum : ∀ s, ∑ p, P p s = 1) (hP' : ∀ p s, HasDerivAt (P p) (P' p s) s)
    (hP'' : ∀ p s, HasDerivAt (P' p) (P'' p s) s) (hP''c : ∀ p, Continuous (P'' p))
    (hP0 : ∀ p, P p 0 = single p p 1)
    (hH : ∀ s, H s = ∑ p, ((lam s p : ℝ) : ℂ) • P p s)
    (hFH : ∀ s, F s = ∑ p, ((lam s p - 2 * π * n p : ℝ) : ℂ) • P p s)
    (hlam : ∀ p s, HasDerivAt (fun s ↦ lam s p) (lam' s p) s)
    (hlam'c : ∀ p, ContinuousOn (fun s ↦ lam' s p) (Icc 0 1))
    (hΛ : ∀ p, ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun s ↦ Λ s p) (lam s p) s) (hΛ0 : ∀ p, Λ 0 p = 0)
    (hF : ∀ s ∈ Icc (0:ℝ) 1, (F s).IsHermitian)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F (Fd s) (Icc 0 1) s) {L w : ℝ}
    (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖Fd t - Fd s‖ ≤ L * |t - s|)
    (hw : w < 2 * π)
    (hwidth : ∀ T : ℕ, ∀ j : ℕ, ∀ hj : j ≤ T + 1, ∀ p q,
      |(hF _ (walkCubic_sample hj)).eigenvalues p - (hF _ (walkCubic_sample hj)).eigenvalues q| ≤ w) :
    ∃ A : ℝ → 𝕄, A 0 = 1 ∧ (∀ s ∈ Icc (0:ℝ) 1, star (A s) * A s = 1) ∧
      (∀ s ∈ Icc (0:ℝ) 1, ∀ p, P p s * A s = A s * single p p 1) ∧
      ∀ β : ℝ, β ≤ 1 →
        (∀ p q, p ≠ q → PairCrossings β (fun s ↦ lam s p - lam s q) (fun s ↦ lam' s p - lam' s q)
          (fun s ↦ (star (A s) * katoGen P P' s * A s : 𝕄) p q)) →
        (∀ p q, p ≠ q → PairCrossings β (fun s ↦ (lam s p - 2 * π * n p) - (lam s q - 2 * π * n q))
          (fun s ↦ lam' s p - lam' s q) (fun s ↦ (star (A s) * katoGen P P' s * A s : 𝕄) p q)) →
        ∃ C T0 : ℝ, ∀ T : ℕ, T0 ≤ ((T + 1 : ℕ) : ℝ) →
          ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ H (t / (T + 1 : ℕ))) U 0 (T + 1 : ℕ) →
            ‖evol (H 1) (1 / 2) * (unitProduct H (T + 1)).1 * evol (H 0) (-(1 / 2)) - U ((T + 1 : ℕ) : ℝ)‖ ≤
              C * ((T + 1 : ℕ) : ℝ) ^ (-β) := by
  have hPc : ∀ p, Continuous (P p) := fun p ↦ continuous_iff_continuousAt.mpr fun s ↦ (hP' p s).continuousAt
  have hP'c : ∀ p, Continuous (P' p) := fun p ↦ continuous_iff_continuousAt.mpr fun s ↦ (hP'' p s).continuousAt
  have hlamc : ∀ p, Continuous (fun s ↦ lam s p) := fun p ↦
    continuous_iff_continuousAt.mpr fun s ↦ (hlam p s).continuousAt
  obtain ⟨A, hA0, hAd, hAu, hskew, hHA, hdiag, hαd, hαc, hPA⟩ :=
    kato_frame hPh hPP hsum hP' hP'' hP''c hP0 (fun s _ ↦ hH s)
  have hAc : ContinuousOn A (Icc 0 1) := fun s hs ↦ (hAd s hs).continuousAt.continuousWithinAt
  have h𝒜c : Continuous (katoGen P P') := by
    show Continuous (fun s ↦ ∑ p, P' p s * P p s)
    exact continuous_finset_sum _ fun p _ ↦ (hP'c p).mul (hPc p)
  have hent : ∀ p q, ContinuousOn (fun s ↦ (star (A s) * katoGen P P' s * A s : 𝕄) p q) (Icc 0 1) :=
    fun p q ↦ ((entryCLM p q).restrictScalars ℝ).continuous.comp_continuousOn
      ((hAc.star.mul h𝒜c.continuousOn).mul hAc)
  choose Aα hAα using fun p q ↦ isCompact_Icc.exists_bound_of_continuousOn (hent p q)
  refine ⟨A, hA0, hAu, hPA, fun β hβ1 hcH hcF ↦ ?_⟩
  have hyc : ContinuousOn (fun s ↦ ‖katoGen P P' s‖) (Icc 0 1) := h𝒜c.norm.continuousOn
  obtain ⟨C1, T1, hC1⟩ := cor_rates_crossings (β := β) hβ1 (Φ := fun p q s ↦ Λ s p - Λ s q)
    (f := fun p q s ↦ lam s p - lam s q) (f' := fun p q s ↦ lam' s p - lam' s q)
    (α := fun p q s ↦ (star (A s) * katoGen P P' s * A s : 𝕄) p q)
    (α' := fun p q s ↦ (star (A s) * (∑ r, (P'' r s * P r s + P' r s * P' r s)) * A s : 𝕄) p q)
    (A := Aα) hyc (fun p q _ s hs ↦ (hΛ p s hs).sub (hΛ q s hs))
    (fun p q _ s _ ↦ (hlam p s).sub (hlam q s)) (fun p q _ ↦ (hlam'c p).sub (hlam'c q))
    (fun p q _ s hs ↦ hαd p q s hs) (fun p q _ ↦ hαc p q) (fun p q _ s hs ↦ hAα p q s hs) hcH
  obtain ⟨C2, T2, hC2⟩ := cor_rates_crossings (β := β) hβ1
    (Φ := fun p q s ↦ (Λ s p - 2 * π * n p * s) - (Λ s q - 2 * π * n q * s))
    (f := fun p q s ↦ (lam s p - 2 * π * n p) - (lam s q - 2 * π * n q))
    (f' := fun p q s ↦ lam' s p - lam' s q)
    (α := fun p q s ↦ (star (A s) * katoGen P P' s * A s : 𝕄) p q)
    (α' := fun p q s ↦ (star (A s) * (∑ r, (P'' r s * P r s + P' r s * P' r s)) * A s : 𝕄) p q)
    (A := Aα) hyc
    (fun p q _ s hs ↦ by
      have hp := (hΛ p s hs).sub ((hasDerivAt_id s).const_mul (2 * π * n p))
      have hq := (hΛ q s hs).sub ((hasDerivAt_id s).const_mul (2 * π * n q))
      simpa using hp.sub hq)
    (fun p q _ s _ ↦ ((hlam p s).sub_const _).sub ((hlam q s).sub_const _))
    (fun p q _ ↦ (hlam'c p).sub (hlam'c q))
    (fun p q _ s hs ↦ hαd p q s hs) (fun p q _ ↦ hαc p q) (fun p q _ s hs ↦ hAα p q s hs) hcF
  refine ⟨|hamiltonianEnergy w L F| + max C1 0 + max C2 0, max 1 (max T1 T2), fun T hT U hU ↦ ?_⟩
  have hT' : (0:ℝ) < ((T + 1 : ℕ) : ℝ) := by positivity
  have hT'1 : (1:ℝ) ≤ ((T + 1 : ℕ) : ℝ) := (le_max_left _ _).trans hT
  have hT1 : T1 ≤ ((T + 1 : ℕ) : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hT2 : T2 ≤ ((T + 1 : ℕ) : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hherm : ∀ (c : Fin d → ℝ) s, (∑ p, ((c p : ℝ) : ℂ) • P p s).IsHermitian := by
    intro c s
    have he := fun p ↦ (hPh p s).eq
    simp only [Matrix.IsHermitian, conjTranspose_sum, conjTranspose_smul, he, Complex.star_def,
      Complex.conj_ofReal]
  have hHc : Continuous H := by
    rw [show H = fun s ↦ ∑ p, ((lam s p : ℝ) : ℂ) • P p s from funext hH]
    exact continuous_finset_sum _ fun p _ ↦ (Complex.continuous_ofReal.comp (hlamc p)).smul (hPc p)
  have hFc : Continuous F := by
    rw [show F = fun s ↦ ∑ p, ((lam s p - 2 * π * n p : ℝ) : ℂ) • P p s from funext hFH]
    exact continuous_finset_sum _ fun p _ ↦
      (Complex.continuous_ofReal.comp ((hlamc p).sub continuous_const)).smul (hPc p)
  have hFh : ∀ s, (F s).IsHermitian := fun s ↦ by rw [hFH]; exact hherm (fun p ↦ lam s p - 2 * π * n p) s
  have h1 : (1 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨X, hX0, hXd, hXu, hXU⟩ := slow_evolution (G := H) (fun s ↦ by rw [hH]; exact hherm _ s) hHc hT'
  obtain ⟨Xt, hXt0, hXtd, hXtu, hXtU⟩ := slow_evolution (G := F) hFh hFc hT'
  have hFA : ∀ s ∈ Icc (0:ℝ) 1,
      F s * A s = A s * diagonal (fun p ↦ (((lam s p - 2 * π * n p : ℝ)) : ℂ)) := fun s hs ↦ by
    rw [hFH s]; exact kato_diag (fun p ↦ lam s p - 2 * π * n p) (hPA s hs)
  have hΛt : ∀ p, ∀ s ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun s ↦ Λ s p - 2 * π * n p * s) (lam s p - 2 * π * n p) s := fun p s hs ↦ by
    simpa using (hΛ p s hs).sub ((hasDerivAt_id s).const_mul (2 * π * n p))
  obtain ⟨Z, hXZ, hZ0, hZd, hZ1⟩ := res_Z_ode hAd hAu hA0 (fun s _ ↦ hskew s) hHA hXd hXu hX0 hΛ hΛ0
  obtain ⟨Zt, hXZt, hZt0, hZtd, hZt1⟩ := res_Z_ode (lam := fun s p ↦ lam s p - 2 * π * n p)
    (Λ := fun s p ↦ Λ s p - 2 * π * n p * s) hAd hAu hA0 (fun s _ ↦ hskew s) hFA hXtd hXtu hXt0
    hΛt (fun p ↦ by simp [hΛ0])
  have hbZ := hC1 _ _ Z hT1 (fun s hs ↦ interaction_Y_eq_sum _ (Λ s) _ (hdiag s hs)) hZd hZ0 hZ1
    (fun s hs ↦ (norm_interaction_Y _ _ _ _ (hAu s hs)).le)
  have hbZt := hC2 _ _ Zt hT2 (fun s hs ↦ by
      rw [interaction_Y_eq_sum _ _ _ (hdiag s hs)]) hZtd hZt0 hZt1
    (fun s hs ↦ (norm_interaction_Y _ _ _ _ (hAu s hs)).le)
  -- the fold data
  have hPcomm : ∀ p q s, Commute (P p s) (P q s) := by
    intro p q s
    show P p s * P q s = P q s * P p s
    rw [hPP, hPP]
    by_cases h : p = q
    · subst h; rfl
    · simp [h, Ne.symm h]
  set Q : ℝ → 𝕄 := fun s ↦ ∑ p, ((n p : ℂ)) • P p s with hQdef
  have hHF : ∀ s ∈ Icc (0:ℝ) 1, H s = F s + ((2 * π : ℝ) : ℂ) • Q s := by
    intro s _
    rw [hH, hFH, hQdef, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [smul_smul, ← add_smul]
    congr 1
    push_cast
    ring
  have hFQ : ∀ s ∈ Icc (0:ℝ) 1, Commute (F s) (Q s) := by
    intro s _
    rw [hFH, hQdef]
    exact Commute.sum_left _ _ _ fun p _ ↦ Commute.sum_right _ _ _ fun q _ ↦
      ((hPcomm p q s).smul_left _).smul_right _
  have hQ : ∀ s ∈ Icc (0:ℝ) 1, NormedSpace.exp ((2 * π * I : ℂ) • Q s) = 1 := by
    intro s _
    rw [hQdef, Finset.smul_sum, Matrix.exp_sum_of_commute _ _
      (fun p _ q _ _ ↦ (((hPcomm p q s).smul_left _).smul_right _).smul_left _ |>.smul_right _),
      Finset.noncommProd_eq_pow_card _ _ _ 1 fun p _ ↦ exp_two_pi_int_smul_proj (by rw [hPP]; simp) (n p),
      one_pow]
  have hdn : ∀ s ∈ Icc (0:ℝ) 1, Q s * A s = A s * diagonal (fun p ↦ (n p : ℂ)) := by
    intro s hs
    have h := kato_diag (fun p ↦ (n p : ℝ)) (hPA s hs)
    simp only [Complex.ofReal_intCast] at h
    exact h
  have hQ1 : Q 1 = A 1 * diagonal (fun p ↦ (n p : ℂ)) * star (A 1) := by
    have hu : A 1 * star (A 1) = 1 := mul_eq_one_comm.mp (hAu 1 h1)
    rw [← hdn 1 h1, Matrix.mul_assoc, hu, Matrix.mul_one]
  have hQ0 : Q 0 = diagonal (fun p ↦ (n p : ℂ)) := by
    have h := hdn 0 ⟨le_rfl, zero_le_one⟩
    rwa [hA0, Matrix.mul_one, Matrix.one_mul] at h
  have hFTh : ∀ t ∈ Icc 0 ((T + 1 : ℕ) : ℝ), (F (t / (T + 1 : ℕ))).IsHermitian := fun t _ ↦ hFh _
  obtain ⟨UFe, hUFe, -⟩ := exists_unique_evolution (fun t ↦ F (t / (T + 1 : ℕ))) _ hT' hFTh
    (UnitaryProducts.Prose.regulated_of_continuousOn (hFc.comp (continuous_id.div_const _)).continuousOn)
  have hs : ∀ t, UnitStepsProse.sample (T + 1) (t / (T + 1 : ℕ)) = (UnitStepsProse.clock t : ℝ) / (T + 1 : ℕ) := by
    intro t
    simp only [UnitStepsProse.sample, show ((T + 1 : ℕ) : ℝ) * (t / (T + 1 : ℕ)) = t by field_simp]
  have hreg : IsRegulated (fun t ↦ F (UnitStepsProse.sample (T + 1) (t / (T + 1 : ℕ)))) 0 (T + 1 : ℕ) := by
    simpa only [hs, UnitStepsProse.clock] using rounded_hamiltonian_regulated F (T + 1)
  obtain ⟨V, hV, -⟩ := (regulated_evolution_rounded (d := d)).1 _ _ hT' (fun t _ ↦ hFh _) hreg
  have hUF : UFe ((T + 1 : ℕ) : ℝ) =
      A 1 * phaseDiag ((T + 1 : ℕ) : ℝ) (fun p ↦ -(Λ 1 p - 2 * π * n p)) * Zt 1 := by
    have e := hXtU UFe hUFe 1 h1
    rw [mul_one] at e
    rw [e, hXZt]
    simp only [mul_one]
  have hj := thm_res_jumps hF hHF hFQ hQ T (A 1) (Z 1) (Zt 1) (X 1) (hAu 1 h1) (Λ 1) n hQ1 hQ0 hXZ hd hlip
    hw (hwidth T) hUFe hV hUF
  have eU := hXU U hU 1 h1
  rw [mul_one] at eU
  rw [eU]
  have hpow : 0 < ((T + 1 : ℕ) : ℝ) ^ (-β) := Real.rpow_pos_of_pos hT' _
  have hE : hamiltonianEnergy w L F / (T + 1 : ℕ) ≤ |hamiltonianEnergy w L F| * ((T + 1 : ℕ) : ℝ) ^ (-β) := by
    have hinv : 1 / ((T + 1 : ℕ) : ℝ) ≤ ((T + 1 : ℕ) : ℝ) ^ (-β) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hT'1 (by linarith)
    calc hamiltonianEnergy w L F / (T + 1 : ℕ) ≤ |hamiltonianEnergy w L F| * (1 / ((T + 1 : ℕ) : ℝ)) := by
          rw [mul_one_div]; exact div_le_div_of_nonneg_right (le_abs_self _) hT'.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
  have hm1 : C1 * ((T + 1 : ℕ) : ℝ) ^ (-β) ≤ max C1 0 * ((T + 1 : ℕ) : ℝ) ^ (-β) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hpow.le
  have hm2 : C2 * ((T + 1 : ℕ) : ℝ) ^ (-β) ≤ max C2 0 * ((T + 1 : ℕ) : ℝ) ^ (-β) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hpow.le
  have e : (|hamiltonianEnergy w L F| + max C1 0 + max C2 0) * ((T + 1 : ℕ) : ℝ) ^ (-β) =
      |hamiltonianEnergy w L F| * ((T + 1 : ℕ) : ℝ) ^ (-β) + max C1 0 * ((T + 1 : ℕ) : ℝ) ^ (-β) +
        max C2 0 * ((T + 1 : ℕ) : ℝ) ^ (-β) := by ring
  rw [e]
  linarith

end RoundedClocksExt
