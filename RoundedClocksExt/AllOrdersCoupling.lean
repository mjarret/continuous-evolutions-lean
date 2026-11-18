/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersRatesIcc

/-!
# The coupling of Theorem `res` is `H'_{pq}/(λ_q − λ_p)` (resonance.tex)

resonance.tex, before the definition of the modulus of resonance: in Kato's transported eigenbasis
`ψ_p^† ψ_q' = ψ_p^† 𝒜 ψ_q = H'_{pq}/(λ_q − λ_p)` for `p ≠ q`, `H'_{pq} = ψ_p^† H' ψ_q`.

* `proj_kato_proj`: `(λ_q − λ_p) P_p 𝒜 P_q = P_p H' P_q` for `H = Σ λ_r P_r`, `H' = Σ (λ_r' P_r + λ_r P_r')`.
* `kato_coupling`: in the frame `A` (`P_r A = A E_rr`, `A` unitary),
  `(λ_q − λ_p) (A^† 𝒜 A)_{pq} = (A^† H' A)_{pq}`.
* **`thm_res_rates_R_coupling`**: Corollary `rates` as stated, with the coupling hypothesis
  `|H'_{pq}(s)| = O(|s − s_*|^r)` on `H' = dH/ds` (within `[0, 1]`) in the transported eigenbasis `ψ_p = W A e_p`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The derivative of `Σ_r λ_r P_r`. -/
def specDeriv (P P' : Fin d → ℝ → 𝕄) (lam lam' : ℝ → Fin d → ℝ) (s : ℝ) : 𝕄 :=
  ∑ r, (((lam' s r : ℝ) : ℂ) • P r s + ((lam s r : ℝ) : ℂ) • P' r s)

theorem hasDerivAt_spec {P P' : Fin d → ℝ → 𝕄} {lam lam' : ℝ → Fin d → ℝ}
    (hP' : ∀ p s, HasDerivAt (P p) (P' p s) s) (hlam : ∀ p s, HasDerivAt (fun s ↦ lam s p) (lam' s p) s)
    (s : ℝ) : HasDerivAt (fun s ↦ ∑ r, ((lam s r : ℝ) : ℂ) • P r s) (specDeriv P P' lam lam' s) s := by
  unfold specDeriv
  refine HasDerivAt.fun_sum (u := Finset.univ) fun r _ ↦ ?_
  have hl : HasDerivAt (fun s ↦ ((lam s r : ℝ) : ℂ)) ((lam' s r : ℝ) : ℂ) s := (hlam r s).ofReal_comp
  have h := hl.smul (hP' r s)
  convert h using 1
  rw [add_comm]

/-- **`(λ_q − λ_p) P_p 𝒜 P_q = P_p H' P_q`** for `p ≠ q`. -/
theorem proj_kato_proj {P P' : Fin d → ℝ → 𝕄} {lam lam' : ℝ → Fin d → ℝ} {s : ℝ}
    (hPP' : ∀ p q, P p s * P q s = if p = q then P p s else 0)
    (R' : ∀ p q, P' p s * P q s + P p s * P' q s = if p = q then P' p s else 0) {p q : Fin d} (hpq : p ≠ q) :
    ((lam s q - lam s p : ℝ) : ℂ) • (P p s * katoGen P P' s * P q s) =
      P p s * specDeriv P P' lam lam' s * P q s := by
  set X := P p s * P' q s with hX
  -- `P_p P_r' P_q = (δ_{rq} − δ_{pr}) X`, from `P_r' P_q = δ_{rq} P_r' − P_r P_q'`
  have hP' : ∀ r, P p s * P' r s * P q s = (if r = q then X else 0) - (if p = r then X else 0) := fun r ↦ by
    rw [Matrix.mul_assoc, eq_sub_of_add_eq (R' r q), Matrix.mul_sub, ← Matrix.mul_assoc (P p s) (P r s), hPP' p r]
    split_ifs <;> subst_vars <;> simp_all
  have hP : ∀ r, P p s * P r s * P q s = 0 := fun r ↦ by rw [hPP' p r]; split_ifs <;> simp_all
  have h1 : P p s * katoGen P P' s * P q s = X := by
    simp only [katoGen, Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc, hPP' _ q, mul_ite, Matrix.mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simpa [Matrix.mul_assoc, hpq] using hP' q
  rw [h1]
  simp only [specDeriv, Finset.mul_sum, Finset.sum_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, hP, hP', smul_zero, zero_add, smul_sub, smul_ite, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Complex.ofReal_sub, sub_smul]

/-- **The coupling in Kato's frame**: `(λ_q − λ_p) (A^† 𝒜 A)_{pq} = (A^† H' A)_{pq}` for `p ≠ q`. -/
theorem kato_coupling {P P' : Fin d → ℝ → 𝕄} {lam lam' : ℝ → Fin d → ℝ} {A : ℝ → 𝕄} {s : ℝ}
    (hPP : ∀ p q, P p s * P q s = if p = q then P p s else 0)
    (R : ∀ p q, P' p s * P q s + P p s * P' q s = if p = q then P' p s else 0) (hAu : star (A s) * A s = 1)
    (hPA : ∀ p, P p s * A s = A s * single p p 1) {p q : Fin d} (hpq : p ≠ q) :
    ((lam s q - lam s p : ℝ) : ℂ) * (star (A s) * katoGen P P' s * A s : 𝕄) p q =
      (star (A s) * specDeriv P P' lam lam' s * A s : 𝕄) p q := by
  have hAu' : A s * star (A s) = 1 := mul_eq_one_comm.mp hAu
  -- `A^† P_r = E_rr A^†`
  have hAP : ∀ r, star (A s) * P r s = single r r 1 * star (A s) := by
    intro r
    calc star (A s) * P r s = star (A s) * P r s * (A s * star (A s)) := by rw [hAu', mul_one]
      _ = star (A s) * (P r s * A s) * star (A s) := by simp only [mul_assoc]
      _ = single r r 1 * star (A s) := by rw [hPA r, ← mul_assoc, hAu, one_mul]
  have hent : ∀ Y : 𝕄, (star (A s) * (P p s * Y * P q s) * A s : 𝕄) p q = (star (A s) * Y * A s : 𝕄) p q := by
    intro Y
    have e : star (A s) * (P p s * Y * P q s) * A s =
        single p p 1 * (star (A s) * Y * A s) * single q q 1 := by
      calc star (A s) * (P p s * Y * P q s) * A s = (star (A s) * P p s) * Y * (P q s * A s) := by
            simp only [mul_assoc]
        _ = _ := by rw [hAP p, hPA q]; simp only [mul_assoc]
    rw [e]
    simp [Matrix.mul_apply, Matrix.single_apply]
  rw [← hent (specDeriv P P' lam lam' s), ← proj_kato_proj (lam := lam) (lam' := lam') hPP R hpq,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, hent]

/-- Differentiating `P_p P_q = δ_{pq} P_p` within `[0, 1]`, where the relations hold. -/
theorem kato_deriv_rel_Icc {P P' : Fin d → ℝ → 𝕄}
    (hPP : ∀ p q, ∀ s ∈ Icc (0:ℝ) 1, P p s * P q s = if p = q then P p s else 0)
    (hP' : ∀ p s, HasDerivAt (P p) (P' p s) s) (p q : Fin d) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    P' p s * P q s + P p s * P' q s = if p = q then P' p s else 0 := by
  have hU : UniqueDiffWithinAt ℝ (Icc (0:ℝ) 1) s := uniqueDiffOn_Icc zero_lt_one s hs
  have h1 := ((hP' p s).mul (hP' q s)).hasDerivWithinAt (s := Icc (0:ℝ) 1)
  by_cases hpq : p = q
  · subst hpq
    have h2 : HasDerivWithinAt (fun s ↦ P p s * P p s) (P' p s) (Icc 0 1) s :=
      (hP' p s).hasDerivWithinAt.congr (fun x hx ↦ by rw [hPP p p x hx, if_pos rfl])
        (by rw [hPP p p s hs, if_pos rfl])
    rw [if_pos rfl]
    exact hU.eq_deriv _ h1 h2
  · have h2 : HasDerivWithinAt (fun s ↦ P p s * P q s) 0 (Icc 0 1) s :=
      (hasDerivWithinAt_const s _ (0 : 𝕄)).congr (fun x hx ↦ by rw [hPP p q x hx, if_neg hpq])
        (by rw [hPP p q s hs, if_neg hpq])
    rw [if_neg hpq]
    exact hU.eq_deriv _ h1 h2

/-- A smaller coupling: if `Γ‖α‖ ≤ ‖c‖` on `[0, 1]` (`Γ > 0`), `PairZeros` for `c` gives it for `α`. -/
theorem pairZeros_of_le {N : ℕ} {β Γ : ℝ} {f : ℝ → ℝ} {c α : ℝ → ℂ} (hΓ : 0 < Γ)
    (hle : ∀ s ∈ Icc (0:ℝ) 1, Γ * ‖α s‖ ≤ ‖c s‖) (h : PairZeros N β f c) : PairZeros N β f α := by
  rcases h with h | ⟨m, x, s0, r, K, ρ', ν, hx0, hxm, hx, hν, hz, hnz, hs0, honly, hr, hK, hρ', hαK, hβ⟩
  · exact Or.inl h
  refine Or.inr ⟨m, x, s0, r, fun k ↦ K k / Γ, ρ', ν, hx0, hxm, hx, hν, hz, hnz, hs0, honly, hr,
    fun k hk ↦ div_nonneg (hK k hk) hΓ.le, hρ', fun k hk s hs h01 ↦ ?_, hβ⟩
  have h1 := hle s h01
  have h2 := hαK k hk s hs h01
  rw [div_mul_eq_mul_div, le_div_iff₀ hΓ]
  linarith

/-- **Corollary `rates` of resonance.tex as stated, with the coupling `H'_{pq}`**: Assumption (R) with
`H ∈ C^N[0, 1]`, `N ≥ 2`; each pair gap of `λ` and of `λ̃ = λ − 2πn` is zero-free on `[0, 1]` or has finitely many zeros
of finite order `ν ≤ N` (end points allowed), with `|H'_{pq}(s)| ≤ K|s − s_*|^r` near each zero, where
`H'_{pq} = ψ_p^† H' ψ_q` in the transported eigenbasis `ψ_p = W A e_p` and `H' = dH/ds` within `[0, 1]`. Then
`‖V_H(T+1) − U_H(T+1)‖ ≤ C (T+1)^{-β}` for `β ≤ min(1, min (r+1)/(ν+r+1))` and all large `T`. (`kato_coupling`:
the coupling of Theorem `res` is `H'_{pq}/(λ_q − λ_p)`.) -/
theorem thm_res_rates_R_coupling [NeZero d] {N : ℕ} (hN : 2 ≤ N) {H : ℝ → 𝕄}
    (hsm : ContDiffOn ℝ N H (Icc 0 1)) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hsimple : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ p q, p ≠ q →
      (hH s hs).eigenvalues p ≠ (hH s hs).eigenvalues q) :
    ∃ (W : 𝕄) (P P' P'' : Fin d → ℝ → 𝕄) (lam lam' : ℝ → Fin d → ℝ),
      star W * W = 1 ∧ W * star W = 1 ∧
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ p, W * P p s * star W = eigProj (hH s hs) p ∧
        lam s p = (hH s hs).eigenvalues p) ∧
      (∀ p s, HasDerivAt (P p) (P' p s) s) ∧ (∀ p s, HasDerivAt (P' p) (P'' p s) s) ∧
      (∀ p s, HasDerivAt (fun s ↦ lam s p) (lam' s p) s) ∧
      ∀ (n : Fin d → ℤ) (Λ : ℝ → Fin d → ℝ) (F Fd : ℝ → 𝕄),
        (∀ s, F s = ∑ p, ((lam s p - 2 * π * n p : ℝ) : ℂ) • P p s) →
        (∀ p, ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun s ↦ Λ s p) (lam s p) s) → (∀ p, Λ 0 p = 0) →
        ∀ (hF : ∀ s ∈ Icc (0:ℝ) 1, (F s).IsHermitian),
        (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F (Fd s) (Icc 0 1) s) → ∀ {L w : ℝ},
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖Fd t - Fd s‖ ≤ L * |t - s|) → w < 2 * π →
        (∀ T : ℕ, ∀ j : ℕ, ∀ hj : j ≤ T + 1, ∀ p q,
          |(hF _ (walkCubic_sample hj)).eigenvalues p - (hF _ (walkCubic_sample hj)).eigenvalues q| ≤ w) →
        ∃ A : ℝ → 𝕄, A 0 = 1 ∧ (∀ s ∈ Icc (0:ℝ) 1, star (A s) * A s = 1) ∧
          (∀ s ∈ Icc (0:ℝ) 1, ∀ p, P p s * A s = A s * single p p 1) ∧
          ∀ β : ℝ, β ≤ 1 →
            (∀ p q, p ≠ q → PairZeros N β (fun s ↦ lam s p - lam s q)
              (fun s ↦ (star (A s) * (star W * derivWithin H (Icc 0 1) s * W) * A s : 𝕄) p q)) →
            (∀ p q, p ≠ q → PairZeros N β (fun s ↦ (lam s p - 2 * π * n p) - (lam s q - 2 * π * n q))
              (fun s ↦ (star (A s) * (star W * derivWithin H (Icc 0 1) s * W) * A s : 𝕄) p q)) →
            ∃ C T0 : ℝ, ∀ T : ℕ, T0 ≤ ((T + 1 : ℕ) : ℝ) →
              ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ H (t / (T + 1 : ℕ))) U 0 (T + 1 : ℕ) →
                ‖evol (H 1) (1 / 2) * (unitProduct H (T + 1)).1 * evol (H 0) (-(1 / 2)) -
                  U ((T + 1 : ℕ) : ℝ)‖ ≤ C * ((T + 1 : ℕ) : ℝ) ^ (-β) := by
  obtain ⟨W, P, P', P'', lam, lam', hWW, hWW', hid, hP', hP'', hlam, hmain⟩ :=
    thm_res_rates_R_order hN hsm hH hsimple
  refine ⟨W, P, P', P'', lam, lam', hWW, hWW', hid, hP', hP'', hlam, ?_⟩
  intro n Λ F Fd hFdef hΛ hΛ0 hF hd L w hlip hw hwidth
  obtain ⟨A, hA0, hAu, hPA, hfin⟩ := hmain n Λ F Fd hFdef hΛ hΛ0 hF hd hlip hw hwidth
  refine ⟨A, hA0, hAu, hPA, fun β hβ hc1 hc2 ↦ ?_⟩
  -- `P = W† E W` on `[0, 1]`: the projector relations there
  have hPW : ∀ s (hs : s ∈ Icc (0:ℝ) 1) p, P p s = star W * eigProj (hH s hs) p * W := by
    intro s hs p
    rw [← (hid s hs p).1]
    simp only [← mul_assoc, hWW, one_mul]
    rw [mul_assoc, hWW, mul_one]
  have hPP : ∀ p q, ∀ s ∈ Icc (0:ℝ) 1, P p s * P q s = if p = q then P p s else 0 := by
    intro p q s hs
    rw [hPW s hs p, hPW s hs q]
    calc star W * eigProj (hH s hs) p * W * (star W * eigProj (hH s hs) q * W)
        = star W * (eigProj (hH s hs) p * eigProj (hH s hs) q) * W := by
          simp only [mul_assoc]; rw [← mul_assoc W (star W), hWW', one_mul]
      _ = _ := by rw [eigProj_mul]; split_ifs <;> simp
  -- `W† H' W = Σ (λ' P + λ P')` on `[0, 1]`
  have hHW : ∀ s ∈ Icc (0:ℝ) 1, star W * derivWithin H (Icc 0 1) s * W = specDeriv P P' lam lam' s := by
    intro s hs
    have hU : UniqueDiffWithinAt ℝ (Icc (0:ℝ) 1) s := uniqueDiffOn_Icc zero_lt_one s hs
    have hEq : ∀ x ∈ Icc (0:ℝ) 1, H x = W * (∑ r, ((lam x r : ℝ) : ℂ) • P r x) * star W := by
      intro x hx
      rw [eq_sum_eigProj (hH x hx), Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [(hid x hx r).2, Matrix.mul_smul, Matrix.smul_mul, (hid x hx r).1]
    have hd' := (((hasDerivAt_spec hP' hlam s).const_mul W).mul_const (star W)).hasDerivWithinAt
      (s := Icc (0:ℝ) 1)
    have h := (hd'.congr (fun x hx ↦ hEq x hx) (hEq s hs)).derivWithin hU
    rw [h]
    simp only [← mul_assoc, hWW, one_mul]
    rw [mul_assoc, hWW, mul_one]
  -- the gaps are bounded below on `[0, 1]`
  have hgap : ∀ p q, p ≠ q → ∃ Γ > 0, ∀ s ∈ Icc (0:ℝ) 1, Γ ≤ |lam s q - lam s p| := by
    intro p q hpq
    have hc : ContinuousOn (fun s ↦ |lam s q - lam s p|) (Icc 0 1) :=
      (((continuous_iff_continuousAt.mpr fun s ↦ (hlam q s).continuousAt).sub
        (continuous_iff_continuousAt.mpr fun s ↦ (hlam p s).continuousAt)).abs).continuousOn
    obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hc
    refine ⟨|lam m q - lam m p|, abs_pos.mpr (sub_ne_zero.mpr ?_), fun s hs ↦ hmin hs⟩
    rw [(hid m hm q).2, (hid m hm p).2]
    exact hsimple m hm q p (Ne.symm hpq)
  have hle : ∀ p q, p ≠ q → ∀ s ∈ Icc (0:ℝ) 1,
      |lam s q - lam s p| * ‖(star (A s) * katoGen P P' s * A s : 𝕄) p q‖ =
        ‖(star (A s) * (star W * derivWithin H (Icc 0 1) s * W) * A s : 𝕄) p q‖ := by
    intro p q hpq s hs
    rw [hHW s hs, ← kato_coupling (lam := lam) (lam' := lam') (fun a b ↦ hPP a b s hs)
      (fun a b ↦ kato_deriv_rel_Icc hPP hP' a b hs) (hAu s hs) (hPA s hs) hpq, norm_mul,
      Complex.norm_real, Real.norm_eq_abs]
  refine hfin β hβ ?_ ?_
  · intro p q hpq
    obtain ⟨Γ, hΓ, hΓle⟩ := hgap p q hpq
    refine pairZeros_of_le hΓ (fun s hs ↦ ?_) (hc1 p q hpq)
    rw [← hle p q hpq s hs]
    exact mul_le_mul_of_nonneg_right (hΓle s hs) (norm_nonneg _)
  · intro p q hpq
    obtain ⟨Γ, hΓ, hΓle⟩ := hgap p q hpq
    refine pairZeros_of_le hΓ (fun s hs ↦ ?_) (hc2 p q hpq)
    rw [← hle p q hpq s hs]
    exact mul_le_mul_of_nonneg_right (hΓle s hs) (norm_nonneg _)

end RoundedClocksExt
