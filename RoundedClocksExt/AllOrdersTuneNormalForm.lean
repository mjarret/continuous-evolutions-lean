/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersNormalFormFixed
public import RoundedClocksExt.AllOrdersTuneFixedPoint

/-!
# Target B2, step (L1): comparison of a tuned and an untuned evolution in a common frame

The tuned family `H_a = (1 + δ_a) H` has the eigenframe `A` of `H` and the eigenvalues `(1 + δ_a) λ_p`. Its corrected
evolution `Y` and the evolution `U` of `H` are both `A(1)` times a diagonal evolution times `A(0)⋆`, up to the
normal-form constants (`NfFrameEvolBound`). The diagonal evolutions are explicit, so
`U(1)⁻¹ Y(1) = A(0) exp(−i diag Ω) A(0)⋆ + O(T^{-K})`, with
`Ω_p = T ∫ (λ'_p − λ_p) + Σ_{n ≤ K} T^{1−n} ∫ (γ_{n,p}(λ', L) − γ_{n,p}(λ, L⁰))` (`nfDriftTwo`). The constant is explicit
in the two normal-form constants and a bound on the drift integrals (`nf_cor_fixed_evolution_two_of_const`), which is
what the uniformity in the tuning coefficients needs.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- Drift numbers between two eigenvalue families in a common frame: `∫₀¹ (γ_{n,p}(λ', A⋆ΦA) − γ_{n,p}(λ, frame term))`. -/
def nfDriftTwo (lam' lam : Fin d → ℝ → ℝ) (A : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (p : Fin d) (n : ℕ) : ℂ :=
  ∫ s in (0 : ℝ)..1, (nfRes lam' (frameL A Φ) n s p p - nfRes lam (frameL A (fun _ _ ↦ 0)) n s p p)

/-- **Tuned against untuned evolution, explicit constant (B2, L1).** Let `H'`, `H` share the unitary frame `A`
(`H' A = A diag λ'`, `H A = A diag λ`), and suppose the frame step holds for `H'` with corrections `Φ` and constant
`M`, and for `H` without corrections with constant `M₀`. If `Σ_p Σ_{n ≤ K} ‖nfDriftTwo λ' λ A Φ p n‖ ≤ Cb`, then for
every `T ≥ 1`, every slow-time evolution `Y` of `T(H' + Σ T^{-n}Φ_n)` and every slow-time evolution `U` of `T H`,
`‖Y(1) − U(1) A(0) exp(−i diag Ω) A(0)⋆‖ ≤ (M + M₀ ‖A(0)‖ e^{Cb} ‖A(0)⋆‖)/T^K`, with
`Ω_p = T ∫₀¹ (λ'_p − λ_p) + Σ_{n ≤ K} T^{1−n} nfDriftTwo λ' λ A Φ p n`. -/
theorem nf_cor_fixed_evolution_two_of_const {lam' lam : Fin d → ℝ → ℝ} {H' H A : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄}
    {K : ℕ} (hlam' : ∀ p, ContinuousOn (lam' p) (Icc 0 1)) (hlam : ∀ p, ContinuousOn (lam p) (Icc 0 1))
    (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hent' : ∀ n p, ContinuousOn (fun s ↦ nfRes lam' (frameL A Φ) n s p p) (Icc 0 1))
    (hent : ∀ n p, ContinuousOn (fun s ↦ nfRes lam (frameL A (fun _ _ ↦ 0)) n s p p) (Icc 0 1))
    {M M₀ Cb : ℝ} (hM : NfFrameEvolBound lam' H' A Φ K M)
    (hM₀ : NfFrameEvolBound lam H A (fun _ _ ↦ 0) K M₀)
    (hCb : ∑ p, ∑ n ∈ Finset.Ioc 0 K, ‖nfDriftTwo lam' lam A Φ p n‖ ≤ Cb) :
    ∀ T : ℝ, 1 ≤ T → ∀ Y U : ℝ → 𝕄,
      IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • (H' s + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • Φ n s)) Y 0 1 →
      IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • H s) U 0 1 →
      ‖Y 1 - U 1 * (A 0 * diagonal (fun p ↦ Complex.exp (-I * (((T * ∫ s in (0 : ℝ)..1, (lam' p s - lam p s) : ℝ) : ℂ)
          + ∑ n ∈ Finset.Ioc 0 K, ((T⁻¹ ^ (n - 1) : ℝ) : ℂ) * nfDriftTwo lam' lam A Φ p n))) * star (A 0))‖ ≤
        (M + M₀ * (‖A 0‖ * Real.exp Cb * ‖star (A 0)‖)) / T ^ K := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  choose Λ' hΛ'0 hΛ' using fun p ↦ exists_antideriv_Icc (Complex.continuous_ofReal.comp_continuousOn (hlam' p))
  choose Λ hΛ0 hΛ using fun p ↦ exists_antideriv_Icc (Complex.continuous_ofReal.comp_continuousOn (hlam p))
  choose R hR0 hR using fun n p ↦ exists_antideriv_Icc (hent' n p)
  choose R₀ hR₀0 hR₀ using fun n p ↦ exists_antideriv_Icc (hent n p)
  have hω : ∀ p n, nfDriftTwo lam' lam A Φ p n = R n p 1 - R₀ n p 1 := by
    intro p n
    refine (antideriv_one_eq_integral ((hent' n p).sub (hent n p)) (by simp [hR0, hR₀0])
      fun s hs ↦ (hR n p s hs).sub (hR₀ n p s hs)).symm
  have hΛint : ∀ p, Λ' p 1 - Λ p 1 = (((∫ s in (0 : ℝ)..1, (lam' p s - lam p s) : ℝ)) : ℂ) := by
    intro p
    have hc : ContinuousOn (fun s ↦ (((lam' p s - lam p s : ℝ)) : ℂ)) (Icc 0 1) :=
      Complex.continuous_ofReal.comp_continuousOn ((hlam' p).sub (hlam p))
    have h := antideriv_one_eq_integral hc (F := fun s ↦ Λ' p s - Λ p s) (by simp [hΛ'0, hΛ0])
      (fun s hs ↦ by
        have := (hΛ' p s hs).sub (hΛ p s hs)
        simpa [Complex.ofReal_sub] using this)
    exact h.trans intervalIntegral.integral_ofReal
  intro T hT Y U hY hU
  have hT0 : 0 < T := one_pos.trans_le hT
  obtain ⟨Ψ, hΨd, hΨ0, hΨ, hYb⟩ := hM T hT
  obtain ⟨Ψ₀, hΨ₀d, hΨ₀0, hΨ₀, hUb⟩ := hM₀ T hT
  have hU' : IsEvolution (fun s ↦ ((T : ℝ) : ℂ) •
      (H s + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • (fun _ _ ↦ (0 : 𝕄)) n s)) U 0 1 := by
    simpa using hU
  set E : 𝕄 := diagonal (fun p ↦ Complex.exp (-I * (((T * ∫ s in (0 : ℝ)..1, (lam' p s - lam p s) : ℝ) : ℂ)
    + ∑ n ∈ Finset.Ioc 0 K, ((T⁻¹ ^ (n - 1) : ℝ) : ℂ) * nfDriftTwo lam' lam A Φ p n))) with hE
  -- `Ψ(1) = Ψ₀(1) E`
  have hΨE : Ψ 1 = Ψ₀ 1 * E := by
    obtain ⟨v, hv⟩ := hΨd 1
    obtain ⟨v₀, hv₀⟩ := hΨ₀d 1
    have hvp : ∀ p, v p = v₀ p * Complex.exp (-I * (((T * ∫ s in (0 : ℝ)..1, (lam' p s - lam p s) : ℝ) : ℂ)
        + ∑ n ∈ Finset.Ioc 0 K, ((T⁻¹ ^ (n - 1) : ℝ) : ℂ) * nfDriftTwo lam' lam A Φ p n)) := by
      intro p
      have e1 := diag_evolution_entry hΨd hΨ0 hΨ hΛ'0 hΛ' hR0 hR p
      have e0 := diag_evolution_entry hΨ₀d hΨ₀0 hΨ₀ hΛ0 hΛ hR₀0 hR₀ p
      rw [hv, diagonal_apply_eq] at e1
      rw [hv₀, diagonal_apply_eq] at e0
      rw [e1, e0, ← Complex.exp_add]
      congr 1
      simp only [hω]
      have hn : ∀ n ∈ Finset.Ioc 0 K, ((T⁻¹ ^ (n - 1) : ℝ) : ℂ) = (T : ℂ) * ((T⁻¹ ^ n : ℝ) : ℂ) := by
        intro n hn
        have hn1 : 1 ≤ n := (Finset.mem_Ioc.1 hn).1
        have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT0.ne'
        push_cast
        conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        field_simp
      have hs : ∑ n ∈ Finset.Ioc 0 K, ((T⁻¹ ^ (n - 1) : ℝ) : ℂ) * (R n p 1 - R₀ n p 1) =
          (T : ℂ) * (∑ n ∈ Finset.Ioc 0 K, ((T⁻¹ ^ n : ℝ) : ℂ) * R n p 1 -
            ∑ n ∈ Finset.Ioc 0 K, ((T⁻¹ ^ n : ℝ) : ℂ) * R₀ n p 1) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun n hm ↦ by rw [hn n hm]; ring
      rw [hs, Complex.ofReal_mul, ← hΛint p]
      ring
    rw [hv, hv₀, hE, diagonal_mul_diagonal]
    exact congrArg diagonal (funext hvp)
  have hYb' := hYb Y hY
  have hUb' := hUb U hU'
  have hTK : 0 < T ^ K := pow_pos hT0 K
  have hM₀0 : 0 ≤ M₀ := by
    have := (norm_nonneg _).trans hUb'
    exact (div_nonneg_iff.1 this).elim (fun h ↦ h.1) fun h ↦ absurd h.2 (not_le.2 hTK)
  -- `‖E‖ ≤ exp Cb`: the `T ∫ (λ' − λ)` part is real
  have hEb : ‖E‖ ≤ Real.exp Cb := by
    rw [hE, l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2 fun p ↦ ?_
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ?_
    set w : ℂ := ∑ n ∈ Finset.Ioc 0 K, ((T⁻¹ ^ (n - 1) : ℝ) : ℂ) * nfDriftTwo lam' lam A Φ p n with hw
    have hre : (-I * ((((T * ∫ s in (0 : ℝ)..1, (lam' p s - lam p s)) : ℝ) : ℂ) + w)).re = w.im := by
      simp [Complex.mul_re, Complex.add_im]
    rw [hre]
    refine (Complex.im_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    calc ∑ n ∈ Finset.Ioc 0 K, ‖((T⁻¹ ^ (n - 1) : ℝ) : ℂ) * nfDriftTwo lam' lam A Φ p n‖
        ≤ ∑ n ∈ Finset.Ioc 0 K, ‖nfDriftTwo lam' lam A Φ p n‖ := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact mul_le_of_le_one_left (norm_nonneg _)
            (pow_le_one₀ (inv_nonneg.2 hT0.le) (inv_le_one_of_one_le₀ hT))
      _ ≤ ∑ q, ∑ n ∈ Finset.Ioc 0 K, ‖nfDriftTwo lam' lam A Φ q n‖ :=
          Finset.single_le_sum (f := fun q ↦ ∑ n ∈ Finset.Ioc 0 K, ‖nfDriftTwo lam' lam A Φ q n‖)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ p)
      _ ≤ Cb := hCb
  set X : 𝕄 := A 0 * E * star (A 0) with hX
  have hXb : ‖X‖ ≤ ‖A 0‖ * Real.exp Cb * ‖star (A 0)‖ := by
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left hEb (norm_nonneg _))) (norm_nonneg _))
  have hsplit : Y 1 - U 1 * X =
      (Y 1 - A 1 * Ψ 1 * star (A 0)) + (A 1 * Ψ₀ 1 * star (A 0) - U 1) * X := by
    have hP : A 1 * Ψ 1 * star (A 0) = A 1 * Ψ₀ 1 * star (A 0) * X := by
      rw [hX, hΨE]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star (A 0)) (A 0), hAu 0 h0, Matrix.one_mul]
    rw [hP, Matrix.sub_mul]
    abel
  rw [hsplit, add_div]
  refine (norm_add_le _ _).trans (add_le_add hYb' ?_)
  refine (norm_mul_le _ _).trans ?_
  rw [norm_sub_rev, mul_div_right_comm]
  exact mul_le_mul hUb' hXb (norm_nonneg _) (div_nonneg hM₀0 hTK.le)

section JointNF

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `contDiffOn_homSolve` for functions of a parameter and `s`. -/
theorem contDiffOn_homSolve_joint {S : Set (E × ℝ)} {lam : Fin d → E × ℝ → ℝ} {R : E × ℝ → 𝕄}
    (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) S) (hR : ContDiffOn ℝ ∞ R S)
    (hsep : ∀ x ∈ S, ∀ p q, p ≠ q → lam p x ≠ lam q x) :
    ContDiffOn ℝ ∞ (fun x ↦ homSolve (fun p ↦ lam p x) (R x)) S := by
  simp only [homSolve_eq_sum]
  refine ContDiffOn.sum fun p _ ↦ ContDiffOn.sum fun q _ ↦ ?_
  refine (?_ : ContDiffOn ℝ ∞ (fun x ↦ (if p = q then (0 : ℂ) else
    -R x p q * (((lam p x - lam q x)⁻¹ : ℝ) : ℂ))) S).smul contDiffOn_const
  by_cases hpq : p = q
  · simp only [hpq, if_true]; exact contDiffOn_const
  · simp only [hpq, if_false]
    have hent : ContDiffOn ℝ ∞ (fun x ↦ R x p q) S :=
      ((entryCLM p q).restrictScalars ℝ).contDiff.comp_contDiffOn hR
    have hinv : ContDiffOn ℝ ∞ (fun x ↦ (lam p x - lam q x)⁻¹) S :=
      ((hlam p).sub (hlam q)).inv fun x hx ↦ sub_ne_zero.mpr (hsep x hx p q hpq)
    exact hent.neg.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hinv)

/-- **The formal normal form is jointly smooth in a parameter.** If `(c, s) ↦ λ_p(c, s)` and `(c, s) ↦ L_n(c, s)` are
`C^∞` on `Λ × [0, 1]` (`Λ` with unique differentiability) and the `λ_p(c, s)` are pointwise distinct, then
`(c, s) ↦ R_n, X_n, Γ_n` (`nfRes`, `nfX`, `nfΓ` of `λ(c, ·)`, `L(c, ·)`) are `C^∞` on `Λ × [0, 1]`. -/
theorem contDiffOn_nfRes_joint {Λ : Set E} (hΛ : UniqueDiffOn ℝ Λ) {lam : E → Fin d → ℝ → ℝ}
    {L : E → ℕ → ℝ → 𝕄} (hlam : ∀ p, ContDiffOn ℝ ∞ (fun x : E × ℝ ↦ lam x.1 p x.2) (Λ ×ˢ Icc 0 1))
    (hL : ∀ n, ContDiffOn ℝ ∞ (fun x : E × ℝ ↦ L x.1 n x.2) (Λ ×ˢ Icc 0 1))
    (hsep : ∀ x ∈ Λ ×ˢ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam x.1 p x.2 ≠ lam x.1 q x.2) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun x : E × ℝ ↦ nfRes (lam x.1) (L x.1) n x.2) (Λ ×ˢ Icc 0 1) ∧
      ContDiffOn ℝ ∞ (fun x : E × ℝ ↦ nfX (lam x.1) (L x.1) n x.2) (Λ ×ˢ Icc 0 1) ∧
      ContDiffOn ℝ ∞ (fun x : E × ℝ ↦ nfΓ (lam x.1) (L x.1) n x.2) (Λ ×ˢ Icc 0 1) := by
  set S := Λ ×ˢ Icc (0 : ℝ) 1 with hS
  have hXof : ∀ m, ContDiffOn ℝ ∞ (fun x : E × ℝ ↦ nfRes (lam x.1) (L x.1) m x.2) S →
      ContDiffOn ℝ ∞ (fun x : E × ℝ ↦ nfX (lam x.1) (L x.1) m x.2) S :=
    fun m h ↦ contDiffOn_homSolve_joint (lam := fun p x ↦ lam x.1 p x.2) hlam h hsep
  have hΓof : ∀ m, ContDiffOn ℝ ∞ (fun x : E × ℝ ↦ nfRes (lam x.1) (L x.1) m x.2) S →
      ContDiffOn ℝ ∞ (fun x : E × ℝ ↦ nfΓ (lam x.1) (L x.1) m x.2) S := by
    intro m h
    have e : (fun x : E × ℝ ↦ nfΓ (lam x.1) (L x.1) m x.2) =
        fun x ↦ ∑ p, (nfRes (lam x.1) (L x.1) m x.2 p p) • single p p (1 : ℂ) := by
      funext x
      rw [nfΓ, ← sum_single_eq_diagonal]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [smul_single, smul_eq_mul, mul_one]
    rw [e]
    exact ContDiffOn.sum fun p _ ↦
      (((entryCLM p p).restrictScalars ℝ).contDiff.comp_contDiffOn h).smul contDiffOn_const
  have hR : ∀ n, ContDiffOn ℝ ∞ (fun x : E × ℝ ↦ nfRes (lam x.1) (L x.1) n x.2) S := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    rcases n with _ | n
    · have e0 : (fun x : E × ℝ ↦ nfRes (lam x.1) (L x.1) 0 x.2) = fun _ ↦ 0 := by
        funext x; rw [nfRes]
      rw [e0]
      exact contDiffOn_const
    · have hXn := hXof n (ih n (by omega))
      have hder : ContDiffOn ℝ ∞ (fun x : E × ℝ ↦
          derivWithin (nfX (lam x.1) (L x.1) n) (Icc 0 1) x.2) S :=
        (contDiffOn_sDeriv hΛ hXn).congr fun x hx ↦
          derivWithin_slice (f := fun x : E × ℝ ↦ nfX (lam x.1) (L x.1) n x.2)
            (hXn.differentiableOn (by simp)) hx.1 hx.2
      have e : (fun x : E × ℝ ↦ nfRes (lam x.1) (L x.1) (n + 1) x.2) = fun x ↦ L x.1 (n + 1) x.2 +
          ∑ k ∈ Finset.Ico 1 (n + 1), (L x.1 (n + 1 - k) x.2 * nfX (lam x.1) (L x.1) k x.2 -
            nfX (lam x.1) (L x.1) k x.2 * nfΓ (lam x.1) (L x.1) (n + 1 - k) x.2) -
          I • derivWithin (nfX (lam x.1) (L x.1) n) (Icc 0 1) x.2 :=
        funext fun x ↦ nfRes_succ (lam x.1) (L x.1) n x.2
      rw [e]
      refine ((hL _).add (ContDiffOn.sum fun k hk ↦ ?_)).sub (hder.const_smul I)
      rw [Finset.mem_Ico] at hk
      exact ((hL _).mul (hXof k (ih k (by omega)))).sub
        ((hXof k (ih k (by omega))).mul (hΓof _ (ih _ (by omega))))
  exact ⟨hR n, hXof n (hR n), hΓof n (hR n)⟩

end JointNF

section Uniform

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Uniform derivative bounds for a jointly smooth non-aliased family over a compact parameter set: one `A` bounds
the first `K + 1` `s`-derivatives of every `H c` and of its corrections `Φ₁, …, Φ_K`. -/
theorem exists_uniform_derivBound {Λ : Set E} (hΛc : IsCompact Λ) (hΛ : UniqueDiffOn ℝ Λ) (H : E → ℝ → 𝕄)
    (hsm : ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ H p.1 p.2) (Λ ×ˢ Icc 0 1))
    (hunit : ∀ c ∈ Λ, ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H c s))) (K : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧
      (∀ c ∈ Λ, ∀ j ≤ K + 1, ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin j (H c) (Icc 0 1) y‖ ≤ A) ∧
      (∀ c ∈ Λ, ∀ n ∈ Finset.Icc 1 K, ∀ j ≤ K + 1, ∀ y ∈ Icc (0 : ℝ) 1,
        ‖iteratedDerivWithin j (PhiOn (Icc 0 1) (H c) n) (Icc 0 1) y‖ ≤ A) := by
  have hK := hΛc.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  have hcH : ∀ j, ContinuousOn (fun p : E × ℝ ↦ iteratedDerivWithin j (H p.1) (Icc 0 1) p.2)
      (Λ ×ˢ Icc 0 1) := fun j ↦ (contDiffOn_iteratedDerivWithin_slice hΛ j _ hsm).continuousOn
  have hcΦ : ∀ n j, ContinuousOn
      (fun p : E × ℝ ↦ iteratedDerivWithin j (PhiOn (Icc 0 1) (H p.1) n) (Icc 0 1) p.2) (Λ ×ˢ Icc 0 1) :=
    fun n j ↦ (contDiffOn_iteratedDerivWithin_slice hΛ j _
      (contDiffOn_PhiOn_joint hΛ hsm (fun p hp ↦ hunit p.1 hp.1 p.2 hp.2) n)).continuousOn
  choose bH hbH using fun j ↦ hK.exists_bound_of_continuousOn (hcH j)
  choose bΦ hbΦ using fun n j ↦ hK.exists_bound_of_continuousOn (hcΦ n j)
  set A : ℝ := ∑ j ∈ Finset.range (K + 2), (|bH j| + ∑ n ∈ Finset.range (K + 1), |bΦ n j|) with hAdef
  have hle : ∀ j ≤ K + 1, |bH j| + ∑ n ∈ Finset.range (K + 1), |bΦ n j| ≤ A := fun j hj ↦
    Finset.single_le_sum (f := fun j ↦ |bH j| + ∑ n ∈ Finset.range (K + 1), |bΦ n j|)
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by omega))
  refine ⟨A, Finset.sum_nonneg fun _ _ ↦ by positivity, fun c hc j hj y hy ↦ ?_, fun c hc n hn j hj y hy ↦ ?_⟩
  · have h1 := hbH j (c, y) (Set.mk_mem_prod hc hy)
    have h2 : 0 ≤ ∑ n ∈ Finset.range (K + 1), |bΦ n j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith [le_abs_self (bH j), hle j hj]
  · have h1 := hbΦ n j (c, y) (Set.mk_mem_prod hc hy)
    have hn' : n ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by
      have := (Finset.mem_Icc.mp hn).2; omega)
    have h2 : |bΦ n j| ≤ ∑ n ∈ Finset.range (K + 1), |bΦ n j| :=
      Finset.single_le_sum (f := fun n ↦ |bΦ n j|) (fun _ _ ↦ abs_nonneg _) hn'
    linarith [le_abs_self (bΦ n j), hle j hj, abs_nonneg (bH j)]

/-- **Theorem 1 at flat ends, uniform over a compact parameter set (the clock half of B2, Step 1).** For a jointly
smooth family `H c`, `c ∈ Λ` (compact, unique differentiability), Hermitian, non-aliased and flat at both ends for
every `c`, there is one `C` such that for all `c ∈ Λ`, all integers `T ≥ 2` and every slow-time evolution `Y` of
`T·H_K^c`: `‖V_c(T) − Y(1)‖ ≤ C T^{-K}` (`V_c` the rounded clock of `H c`). -/
theorem clock_sub_evolution_flat_uniform {Λ : Set E} (hΛc : IsCompact Λ) (hΛ : UniqueDiffOn ℝ Λ)
    (H : E → ℝ → 𝕄) (hsm : ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ H p.1 p.2) (Λ ×ˢ Icc 0 1))
    (hH : ∀ c ∈ Λ, ∀ s ∈ Icc (0 : ℝ) 1, (H c s).IsHermitian)
    (hunit : ∀ c ∈ Λ, ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H c s)))
    (hflat0 : ∀ c ∈ Λ, ∀ m, 1 ≤ m → iteratedDerivWithin m (H c) (Icc 0 1) 0 = 0)
    (hflat1 : ∀ c ∈ Λ, ∀ m, 1 ≤ m → iteratedDerivWithin m (H c) (Icc 0 1) 1 = 0) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c ∈ Λ, ∀ T : ℕ, 2 ≤ T → ∀ Y : ℝ → 𝕄,
      IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • corrGen (H c) (PhiOn (Icc 0 1) (H c)) K (1 / T) s) Y 0 1 →
      ‖roundedClock (H c) T - Y 1‖ ≤ C / (T : ℝ) ^ K := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hsc : ∀ c ∈ Λ, ContDiffOn ℝ ∞ (H c) (Icc 0 1) := fun c hc ↦
    hsm.comp (contDiffOn_const.prodMk contDiffOn_id) fun s hs ↦ Set.mk_mem_prod hc hs
  obtain ⟨A, hA0, hA, hAΦ⟩ := exists_uniform_derivBound hΛc hΛ H hsm hunit K
  have hThm := thm_all_uniform_of_bounds Λ H hH hunit hsc K hA hAΦ
  set C' : ℝ := A + ∑ _n ∈ Finset.Icc 1 K, A with hC'
  have hC'0 : 0 ≤ C' := add_nonneg hA0 (Finset.sum_nonneg fun _ _ ↦ hA0)
  refine ⟨thmAllConst K A + 2 * C', add_nonneg (thmAllConst_nonneg K hA0) (by positivity),
    fun c hc T hT Y hY ↦ ?_⟩
  have hΦsm := contDiffOn_PhiOn_of_isUnit hD (H c) (hunit c hc) (hsc c hc)
  have hMk : ∀ ε ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (K + 1) (corrGen (H c) (PhiOn (Icc 0 1) (H c)) K ε) (Icc 0 1) s‖ ≤ C' := by
    intro ε hε s hs
    rw [iteratedDerivWithin_corrGen hD (H c) _ ((hsc c hc).of_le (by exact_mod_cast le_top))
      (fun n ↦ (hΦsm n).of_le (by exact_mod_cast le_top)) K ε hs]
    refine (norm_add_le _ _).trans (add_le_add (hA c hc (K + 1) le_rfl s hs) ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hε.1 n)]
    calc ε ^ n * ‖iteratedDerivWithin (K + 1) (PhiOn (Icc 0 1) (H c) n) (Icc 0 1) s‖ ≤ 1 * A :=
          mul_le_mul (pow_le_one₀ hε.1 hε.2) (hAΦ c hc n hn (K + 1) le_rfl s hs) (norm_nonneg _)
            zero_le_one
      _ = A := one_mul _
  exact clock_sub_evolution_flat_of_const (H c) (hH c hc) (hunit c hc) (hsc c hc) (hflat0 c hc)
    (hflat1 c hc) K hC'0 (fun T hT U hU ↦ (hThm c hc T hT U hU).2.1)
    (end_factors_sub_one_le_flat_of_bound (H c) (hH c hc) (hunit c hc) (hsc c hc) (hflat0 c hc)
      (hflat1 c hc) K hMk) T hT Y hY

end Uniform

section UniformNF

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The slice `s ↦ f(c, s)` of a jointly smooth function is smooth on `[0, 1]`. -/
theorem contDiffOn_slice {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {Λ : Set E} {f : E × ℝ → F}
    (hf : ContDiffOn ℝ ∞ f (Λ ×ˢ Icc 0 1)) {c : E} (hc : c ∈ Λ) :
    ContDiffOn ℝ ∞ (fun s ↦ f (c, s)) (Icc 0 1) :=
  hf.comp (contDiffOn_const.prodMk contDiffOn_id) fun s hs ↦ Set.mk_mem_prod hc hs

/-- A jointly continuous function is bounded on the compact `Λ × [0, 1]`. -/
theorem exists_bound_joint {F : Type} [NormedAddCommGroup F] {Λ : Set E} (hΛc : IsCompact Λ) {f : E × ℝ → F}
    (hf : ContinuousOn f (Λ ×ˢ Icc 0 1)) : ∃ b : ℝ, ∀ c ∈ Λ, ∀ s ∈ Icc (0 : ℝ) 1, ‖f (c, s)‖ ≤ b := by
  obtain ⟨b, hb⟩ := (hΛc.prod isCompact_Icc).exists_bound_of_continuousOn hf
  exact ⟨b, fun c hc s hs ↦ hb (c, s) (Set.mk_mem_prod hc hs)⟩

/-- **The normal-form frame step with one constant for a family (B2, Step 1, normal-form half).** Let `A` be a
smooth unitary frame on `[0, 1]` with `A'` flat at the ends, common to a family `H c`, `c ∈ Λ` (compact, unique
differentiability): `H c A = A diag λ(c, ·)`, with `λ` jointly smooth and pointwise distinct, and let the corrections
`Φ c` be jointly smooth, Hermitian and flat at the ends. Then there is one `M` with `NfFrameEvolBound (λ c) (H c) A
(Φ c) K M` for every `c ∈ Λ`. -/
theorem exists_nfFrameEvolBound_uniform {Λ : Set E} (hΛc : IsCompact Λ) (hΛ : UniqueDiffOn ℝ Λ) {K : ℕ}
    (hK : 1 ≤ K) {lam : E → Fin d → ℝ → ℝ} {H : E → ℝ → 𝕄} {A : ℝ → 𝕄} {Φ : E → ℕ → ℝ → 𝕄}
    (hlam : ∀ p, ContDiffOn ℝ ∞ (fun x : E × ℝ ↦ lam x.1 p x.2) (Λ ×ˢ Icc 0 1))
    (hsep : ∀ x ∈ Λ ×ˢ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam x.1 p x.2 ≠ lam x.1 q x.2)
    (hHc : ∀ c ∈ Λ, ContinuousOn (H c) (Icc 0 1)) (hHh : ∀ c ∈ Λ, ∀ s ∈ Icc (0 : ℝ) 1, (H c s).IsHermitian)
    (hA : ContDiffOn ℝ ∞ A (Icc 0 1)) (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHA : ∀ c ∈ Λ, ∀ s ∈ Icc (0 : ℝ) 1, H c s * A s = A s * diagonal (fun p ↦ ((lam c p s : ℝ) : ℂ)))
    (hΦ : ∀ n, ContDiffOn ℝ ∞ (fun x : E × ℝ ↦ Φ x.1 n x.2) (Λ ×ˢ Icc 0 1))
    (hΦh : ∀ c ∈ Λ, ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (Φ c n s).IsHermitian)
    (hΦ0 : ∀ c ∈ Λ, ∀ n, 1 ≤ n → FlatAt (Icc 0 1) (Φ c n) 0)
    (hΦ1 : ∀ c ∈ Λ, ∀ n, 1 ≤ n → FlatAt (Icc 0 1) (Φ c n) 1)
    (hA'0 : FlatAt (Icc 0 1) (derivWithin A (Icc 0 1)) 0) (hA'1 : FlatAt (Icc 0 1) (derivWithin A (Icc 0 1)) 1) :
    ∃ M : ℝ, ∀ c ∈ Λ, NfFrameEvolBound (lam c) (H c) A (Φ c) K M := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  set S := Λ ×ˢ Icc (0 : ℝ) 1 with hS
  have hsnd : ∀ {g : ℝ → 𝕄}, ContDiffOn ℝ ∞ g (Icc 0 1) → ContDiffOn ℝ ∞ (fun x : E × ℝ ↦ g x.2) S :=
    fun hg ↦ hg.comp contDiffOn_snd fun x hx ↦ hx.2
  have hA' : ContDiffOn ℝ ∞ (derivWithin A (Icc 0 1)) (Icc 0 1) := hA.derivWithin hD (by simp)
  -- the frame corrections are jointly smooth
  have hLj : ∀ n, ContDiffOn ℝ ∞ (fun x : E × ℝ ↦ frameL A (Φ x.1) n x.2) S := by
    intro n
    by_cases hn : n = 1
    · have e : (fun x : E × ℝ ↦ frameL A (Φ x.1) n x.2) = fun x ↦
          star (A x.2) * Φ x.1 n x.2 * A x.2 - I • (star (A x.2) * derivWithin A (Icc 0 1) x.2) := by
        funext x; simp [frameL, hn]
      rw [e]
      exact (((hsnd (contDiffOn_star' hA)).mul (hΦ n)).mul (hsnd hA)).sub
        (((hsnd (contDiffOn_star' hA)).mul (hsnd hA')).const_smul I)
    · have e : (fun x : E × ℝ ↦ frameL A (Φ x.1) n x.2) = fun x ↦ star (A x.2) * Φ x.1 n x.2 * A x.2 := by
        funext x; simp [frameL, hn]
      rw [e]
      exact ((hsnd (contDiffOn_star' hA)).mul (hΦ n)).mul (hsnd hA)
  have hnf := contDiffOn_nfRes_joint (L := fun c ↦ frameL A (Φ c)) hΛ hlam hLj hsep
  -- uniform bounds
  choose bL hbL using fun n ↦ exists_bound_joint hΛc (hLj n).continuousOn
  choose bX hbX using fun n ↦ exists_bound_joint hΛc (hnf n).2.1.continuousOn
  choose bG hbG using fun n ↦ exists_bound_joint hΛc (hnf n).2.2.continuousOn
  obtain ⟨bD, hbD⟩ := exists_bound_joint hΛc (contDiffOn_sDeriv hΛ (hnf K).2.1).continuousOn
  have hent : ∀ n p, ContinuousOn
      (fun x : E × ℝ ↦ nfRes (lam x.1) (frameL A (Φ x.1)) n x.2 p p) S := fun n p ↦
    (continuous_apply p).comp_continuousOn ((continuous_apply p).comp_continuousOn (hnf n).1.continuousOn)
  choose b hb using fun n p ↦ exists_bound_joint hΛc (hent n p)
  refine ⟨nfRemConst K bL bX bG bD * Real.exp (∑ n ∈ Finset.Ioc 0 K, ∑ p, b n p), fun c hc ↦ ?_⟩
  have hlamc : ∀ p, ContDiffOn ℝ ∞ (lam c p) (Icc 0 1) := fun p ↦ contDiffOn_slice (hlam p) hc
  have hΦc : ∀ n, ContDiffOn ℝ ∞ (Φ c n) (Icc 0 1) := fun n ↦ contDiffOn_slice (hΦ n) hc
  have hLc : ∀ n, ContDiffOn ℝ ∞ (frameL A (Φ c) n) (Icc 0 1) := fun n ↦ contDiffOn_slice (hLj n) hc
  have hsepc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam c p s ≠ lam c q s := fun s hs ↦
    hsep (c, s) (Set.mk_mem_prod hc hs)
  have hrem := nf_remainder_le_of_bound hsepc K (fun n s hs ↦ hbL n c hc s hs)
    (fun n s hs ↦ hbX n c hc s hs) (fun n s hs ↦ hbG n c hc s hs)
    (fun s hs ↦ by
      rw [derivWithin_slice (f := fun x : E × ℝ ↦ nfX (lam x.1) (frameL A (Φ x.1)) K x.2)
        ((hnf K).2.1.differentiableOn (by simp)) hc hs]
      exact hbD c hc s hs)
  have hdiag := nf_evolution_diag_of_bound hlamc hLc hsepc K hrem (fun n p s hs ↦ hb n p c hc s hs)
  have hflat := nf_evolution_flat_of_const hlamc hLc hsepc (frameL_flat hA hΦc h0 (hΦ0 c hc) hA'0)
    (frameL_flat hA hΦc h1 (hΦ1 c hc) hA'1) K
    (M := nfRemConst K bL bX bG bD * Real.exp (∑ n ∈ Finset.Ioc 0 K, ∑ p, b n p)) hdiag
  exact nf_frame_evolution_flat_of_const hK hlamc hsepc (hHc c hc) (hHh c hc) hA hAu hAu' (hHA c hc) hΦc
    (hΦh c hc) (hΦ0 c hc) (hΦ1 c hc) hA'0 hA'1 hflat

end UniformNF

end RoundedClocksExt
