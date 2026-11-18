/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersNormalFormFrame

/-!
# Item (15c): `cor:fixed` from the evolution form of the normal form

normalform.tex, Corollary `cor:fixed`, re-derived from `nf_frame_evolution_flat` (the evolution form) instead of the
generator-form hypothesis `hNF` of `cor_fixed_of_normalForm`. Apply the frame step to `H_K` and to `H` (all
`Φ_n = 0`). Both diagonal evolutions are explicit (`diag_evolution_entry`): `Ψ_T(1)_pp = exp(−iT ∫₀¹ g_p)` with
`g_p = λ_p + Σ T^{-n} (Γ_n)_pp`. Their quotient is `exp(−i Σ_n T^{1−n} ω_p^{(n)})`, with the drift numbers

  `ω_p^{(n)} = ∫₀¹ ((Γ_n)_pp − (Γ⁰_n)_pp)` (`nfDrift`),

`Γ_n` the normal-form diagonals of the frame corrections of `H_K`, `Γ⁰_n` those of `H` alone.

* `nf_cor_fixed_evolution`: `‖Y(1) − U(1) A(0) exp(−i Σ_{n=1}^K T^{1−n} diag ω^{(n)}) A(0)⋆‖ ≤ M T^{-K}` for every
  evolution `Y` of `T H_K` and every evolution `U` of `T H` (slow time).

The `n = 1` term is `T⁰`: `ω^{(1)}` is the diagonal of `A⋆Φ₁A` integrated, which vanishes for the clock corrections
under non-aliasing (`PhiOn_one_eigen_diag_of_nonAliased`); it is kept here because the statement is for general `Φ_n`.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **Drift numbers at order `n`**: `ω_p^{(n)} = ∫₀¹ ((Γ_n)_pp − (Γ⁰_n)_pp)`, the normal-form diagonals of the frame
corrections of `H + Σ T^{-n} Φ_n` minus those of `H`. -/
def nfDrift (lam : Fin d → ℝ → ℝ) (A : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (p : Fin d) (n : ℕ) : ℂ :=
  ∫ s in (0 : ℝ)..1, (nfRes lam (frameL A Φ) n s p p - nfRes lam (frameL A (fun _ _ ↦ 0)) n s p p)

/-- A scalar solution of `ψ' = c g ψ`, `ψ(0) = 1`, is `exp(c G)` with `G' = g`, `G(0) = 0` (within `[0, 1]`). -/
theorem scalar_evolution_eq {ψ g G : ℝ → ℂ} {c : ℂ} (hψ0 : ψ 0 = 1)
    (hψ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ψ (c * g s * ψ s) (Icc 0 1) s) (hG0 : G 0 = 0)
    (hG : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt G (g s) (Icc 0 1) s) : ψ 1 = Complex.exp (c * G 1) := by
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t ↦ ψ t * Complex.exp (-c * G t)) 0 (Icc 0 1) s := by
    intro s hs
    have h := (hψ s hs).mul (((hG s hs).const_mul (-c)).cexp)
    refine h.congr_deriv ?_
    ring
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd (C := 0) (fun _ _ ↦ by simp)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero, hψ0, hG0, mul_zero, Complex.exp_zero, mul_one] at h
  calc ψ 1 = ψ 1 * Complex.exp (-c * G 1) * Complex.exp (c * G 1) := by
        rw [mul_assoc, ← Complex.exp_add]; simp
    _ = Complex.exp (c * G 1) := by rw [h, one_mul]

/-- An antiderivative within `[0, 1]` vanishing at `0` evaluates at `1` to the integral. -/
theorem antideriv_one_eq_integral {f F : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) (hF0 : F 0 = 0)
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F (f s) (Icc 0 1) s) : F 1 = ∫ s in (0 : ℝ)..1, f s := by
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one
    (fun s hs ↦ (hF s hs).continuousWithinAt)
    (fun s hs ↦ ((hF s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).hasDerivWithinAt)
    (hf.intervalIntegrable_of_Icc zero_le_one), hF0, sub_zero]

/-- **The diagonal evolution is explicit.** A diagonal `Ψ` with `Ψ(0) = 1` and
`iΨ' = T(diag λ + Σ_{n≤K} T^{-n} Γ_n)Ψ` has `Ψ(1)_pp = exp(−iT(Λ_p + Σ T^{-n} R_{n,p}))` for any antiderivatives
`Λ_p`, `R_{n,p}` of `λ_p`, `(Γ_n)_pp` vanishing at `0`. -/
theorem diag_evolution_entry {lam : Fin d → ℝ → ℝ} {L : ℕ → ℝ → 𝕄} {K : ℕ} {T : ℝ} {Ψ : ℝ → 𝕄}
    (hΨd : ∀ s, ∃ v : Fin d → ℂ, Ψ s = diagonal v) (hΨ0 : Ψ 0 = 1)
    (hΨ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Ψ (-I • (((T : ℝ) : ℂ) •
      ((diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • nfΓ lam L n s) * Ψ s))) (Icc 0 1) s)
    {Λ : Fin d → ℝ → ℂ} {R : ℕ → Fin d → ℝ → ℂ} (hΛ0 : ∀ p, Λ p 0 = 0)
    (hΛ : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (Λ p) ((lam p s : ℝ) : ℂ) (Icc 0 1) s)
    (hR0 : ∀ n p, R n p 0 = 0)
    (hR : ∀ n p, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (R n p) (nfRes lam L n s p p) (Icc 0 1) s) (p : Fin d) :
    Ψ 1 p p = Complex.exp (-I * (T : ℂ) * (Λ p 1 + ∑ n ∈ Finset.Ioc 0 K, ((T⁻¹ ^ n : ℝ) : ℂ) * R n p 1)) := by
  set g : ℝ → ℂ := fun s ↦ ((lam p s : ℝ) : ℂ) + ∑ n ∈ Finset.Ioc 0 K, ((T⁻¹ ^ n : ℝ) : ℂ) * nfRes lam L n s p p
  refine scalar_evolution_eq (ψ := fun s ↦ Ψ s p p) (g := g)
    (G := fun s ↦ Λ p s + ∑ n ∈ Finset.Ioc 0 K, ((T⁻¹ ^ n : ℝ) : ℂ) * R n p s) (by simp [hΨ0]) (fun s hs ↦ ?_)
    (by simp [hΛ0, hR0]) (fun s hs ↦ ?_)
  · set e : 𝕄 →L[ℝ] ℂ := (ContinuousLinearMap.proj p).comp (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin d ↦ Fin d → ℂ) p) with he
    have h := e.hasFDerivAt.comp_hasDerivWithinAt s (hΨ s hs)
    refine h.congr_deriv ?_
    obtain ⟨v, hv⟩ := hΨd s
    rw [show ∀ x : 𝕄, e x = x p p from fun _ ↦ rfl]
    simp only [hv,
      Matrix.smul_apply, Matrix.mul_diagonal, Matrix.add_apply, Matrix.sum_apply, diagonal_apply_eq, nfΓ, smul_eq_mul, g]
    simp only [Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_inv]
    ring
  · have h := HasDerivWithinAt.sum (u := Finset.Ioc 0 K) fun n _ ↦ (hR n p s hs).const_mul (((T⁻¹ ^ n : ℝ) : ℂ))
    rw [Finset.sum_fn] at h
    exact (hΛ p s hs).add h

/-- **Item (15c): `cor:fixed`, evolution form.** Hypotheses of `nf_frame_evolution_flat`. There is `M` such that for
every `T ≥ 1`, every evolution `Y` of `T H_K` and every evolution `U` of `T H` (slow time, from `0`),
`‖Y(1) − U(1) A(0) exp(−i Σ_{n=1}^K T^{1−n} diag ω^{(n)}) A(0)⋆‖ ≤ M T^{-K}`, `ω_p^{(n)} = nfDrift`. -/
theorem nf_cor_fixed_evolution {lam : Fin d → ℝ → ℝ} {H A : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} {K : ℕ} (hK : 1 ≤ K)
    (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (hHc : ContinuousOn H (Icc 0 1)) (hHh : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hA : ContDiffOn ℝ ∞ A (Icc 0 1)) (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    (hΦ : ∀ n, ContDiffOn ℝ ∞ (Φ n) (Icc 0 1)) (hΦh : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (Φ n s).IsHermitian)
    (hΦ0 : ∀ n, 1 ≤ n → FlatAt (Icc 0 1) (Φ n) 0) (hΦ1 : ∀ n, 1 ≤ n → FlatAt (Icc 0 1) (Φ n) 1)
    (hA'0 : FlatAt (Icc 0 1) (derivWithin A (Icc 0 1)) 0) (hA'1 : FlatAt (Icc 0 1) (derivWithin A (Icc 0 1)) 1) :
    ∃ M : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ Y U : ℝ → 𝕄,
      IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • (H s + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • Φ n s)) Y 0 1 →
      IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • H s) U 0 1 →
      ‖Y 1 - U 1 * (A 0 * diagonal (fun p ↦ Complex.exp (-I * ∑ n ∈ Finset.Ioc 0 K,
          ((T⁻¹ ^ (n - 1) : ℝ) : ℂ) * nfDrift lam A Φ p n)) * star (A 0))‖ ≤ M / T ^ K := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  set Z : ℕ → ℝ → 𝕄 := fun _ _ ↦ 0 with hZdef
  obtain ⟨M, hM⟩ := nf_frame_evolution_flat hK hlam hsep hHc hHh hA hAu hAu' hHA hΦ hΦh hΦ0 hΦ1 hA'0 hA'1
  obtain ⟨M₀, hM₀⟩ := nf_frame_evolution_flat (Φ := Z) hK hlam hsep hHc hHh hA hAu hAu' hHA
    (fun _ ↦ contDiffOn_const) (fun _ s _ ↦ Matrix.isHermitian_zero) (fun _ _ ↦ flatAt_zero _ _)
    (fun _ _ ↦ flatAt_zero _ _) hA'0 hA'1
  -- smoothness of the frame corrections, hence continuity of the normal-form diagonals
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hA' : ContDiffOn ℝ ∞ (derivWithin A (Icc 0 1)) (Icc 0 1) := hA.derivWithin hD (by simp)
  have hL : ∀ Ψ : ℕ → ℝ → 𝕄, (∀ n, ContDiffOn ℝ ∞ (Ψ n) (Icc 0 1)) → ∀ n, ContDiffOn ℝ ∞ (frameL A Ψ n) (Icc 0 1) := by
    intro Ψ hΨ n
    by_cases hn : n = 1
    · have e : frameL A Ψ n = fun s ↦ star (A s) * Ψ n s * A s - I • (star (A s) * derivWithin A (Icc 0 1) s) := by
        funext s; simp [frameL, hn]
      rw [e]; exact (((contDiffOn_star' hA).mul (hΨ n)).mul hA).sub (((contDiffOn_star' hA).mul hA').const_smul I)
    · have e : frameL A Ψ n = fun s ↦ star (A s) * Ψ n s * A s := by
        funext s; simp [frameL, hn]
      rw [e]; exact ((contDiffOn_star' hA).mul (hΨ n)).mul hA
  have hentry : ∀ Ψ : ℕ → ℝ → 𝕄, (∀ n, ContDiffOn ℝ ∞ (Ψ n) (Icc 0 1)) → ∀ n p,
      ContinuousOn (fun s ↦ nfRes lam (frameL A Ψ) n s p p) (Icc 0 1) := by
    intro Ψ hΨ n p
    have hc := (contDiffOn_nfRes hlam (hL Ψ hΨ) hsep n).1.continuousOn
    exact (continuous_apply p).comp_continuousOn ((continuous_apply p).comp_continuousOn hc)
  have hZs : ∀ n, ContDiffOn ℝ ∞ (Z n) (Icc 0 1) := fun _ ↦ contDiffOn_const
  choose Λ hΛ0 hΛ using fun p ↦ exists_antideriv_Icc (Complex.continuous_ofReal.comp_continuousOn
    (hlam p).continuousOn)
  choose R hR0 hR using fun n p ↦ exists_antideriv_Icc (hentry Φ hΦ n p)
  choose R₀ hR₀0 hR₀ using fun n p ↦ exists_antideriv_Icc (hentry Z hZs n p)
  have hω : ∀ p n, nfDrift lam A Φ p n = R n p 1 - R₀ n p 1 := by
    intro p n
    refine (antideriv_one_eq_integral ((hentry Φ hΦ n p).sub (hentry Z hZs n p)) (by simp [hR0, hR₀0])
      fun s hs ↦ (hR n p s hs).sub (hR₀ n p s hs)).symm
  set C : ℝ := ∑ p, ∑ n ∈ Finset.Ioc 0 K, ‖nfDrift lam A Φ p n‖ with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨M + M₀ * (‖A 0‖ * Real.exp C * ‖star (A 0)‖), fun T hT Y U hY hU ↦ ?_⟩
  have hT0 : 0 < T := one_pos.trans_le hT
  obtain ⟨Ψ, hΨd, hΨ0, hΨ, hYb⟩ := hM T hT
  obtain ⟨Ψ₀, hΨ₀d, hΨ₀0, hΨ₀, hUb⟩ := hM₀ T hT
  have hU' : IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • (H s + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • Z n s)) U 0 1 := by
    simpa [hZdef] using hU
  set E : 𝕄 := diagonal (fun p ↦ Complex.exp (-I * ∑ n ∈ Finset.Ioc 0 K,
    ((T⁻¹ ^ (n - 1) : ℝ) : ℂ) * nfDrift lam A Φ p n)) with hE
  -- `Ψ(1) = Ψ₀(1) E`
  have hΨE : Ψ 1 = Ψ₀ 1 * E := by
    obtain ⟨v, hv⟩ := hΨd 1
    obtain ⟨v₀, hv₀⟩ := hΨ₀d 1
    have hvp : ∀ p, v p = v₀ p * Complex.exp (-I * ∑ n ∈ Finset.Ioc 0 K,
        ((T⁻¹ ^ (n - 1) : ℝ) : ℂ) * nfDrift lam A Φ p n) := by
      intro p
      have e1 := diag_evolution_entry hΨd hΨ0 hΨ hΛ0 hΛ hR0 hR p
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
      rw [hs]
      ring
    rw [hv, hv₀, hE, diagonal_mul_diagonal]
    exact congrArg diagonal (funext hvp)
  have hYb' := hYb Y hY
  have hUb' := hUb U hU'
  have hTK : 0 < T ^ K := pow_pos hT0 K
  have hM₀0 : 0 ≤ M₀ := by
    have := (norm_nonneg _).trans hUb'
    exact (div_nonneg_iff.1 this).elim (fun h ↦ h.1) fun h ↦ absurd h.2 (not_le.2 hTK)
  -- `‖E‖ ≤ exp C`
  have hEb : ‖E‖ ≤ Real.exp C := by
    rw [hE, l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2 fun p ↦ ?_
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ Finset.Ioc 0 K, ‖((T⁻¹ ^ (n - 1) : ℝ) : ℂ) * nfDrift lam A Φ p n‖
        ≤ ∑ n ∈ Finset.Ioc 0 K, ‖nfDrift lam A Φ p n‖ := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact mul_le_of_le_one_left (norm_nonneg _)
            (pow_le_one₀ (inv_nonneg.2 hT0.le) (inv_le_one_of_one_le₀ hT))
      _ ≤ C := Finset.single_le_sum (f := fun q ↦ ∑ n ∈ Finset.Ioc 0 K, ‖nfDrift lam A Φ q n‖)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ p)
  set X : 𝕄 := A 0 * E * star (A 0) with hX
  have hXb : ‖X‖ ≤ ‖A 0‖ * Real.exp C * ‖star (A 0)‖ := by
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left hEb (norm_nonneg _))) (norm_nonneg _))
  have hsplit : Y 1 - U 1 * X = (Y 1 - A 1 * Ψ 1 * star (A 0)) + (A 1 * Ψ₀ 1 * star (A 0) - U 1) * X := by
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

/-- **Item (15c): the clock against the evolution, at flat ends.** `H` `C^∞` Hermitian on `[0, 1]`, non-aliased
(`IsUnit (cellAvgL (H s))`), flat at `0` and `1`; `λ_p` smooth and pointwise distinct, `A` a smooth unitary frame with
`H A = A diag λ` and `A'` flat at `0` and `1`; `Φ_n = PhiOn` the clock corrections. There is `C` such that for every
integer `T ≥ 2`, every slow-time evolution `Y` of `T H_K` (Theorem 1's comparison evolution) and every slow-time
evolution `U` of `T H`:
`‖V(T) − U(1) A(0) exp(−i Σ_{n=1}^K T^{1−n} diag ω^{(n)}) A(0)⋆‖ ≤ C T^{-K}`. -/
theorem nf_clock_fixed_flat (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s))) (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0)
    {lam : Fin d → ℝ → ℝ} {A : ℝ → 𝕄} {K : ℕ} (hK : 1 ≤ K)
    (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (hA : ContDiffOn ℝ ∞ A (Icc 0 1)) (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    (hA'0 : FlatAt (Icc 0 1) (derivWithin A (Icc 0 1)) 0) (hA'1 : FlatAt (Icc 0 1) (derivWithin A (Icc 0 1)) 1) :
    ∃ C : ℝ, ∀ T : ℕ, 2 ≤ T → ∀ Y U : ℝ → 𝕄,
      IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • corrGen H (PhiOn (Icc 0 1) H) K (1 / T) s) Y 0 1 →
      IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • H s) U 0 1 →
      ‖roundedClock H T - U 1 * (A 0 * diagonal (fun p ↦ Complex.exp (-I * ∑ n ∈ Finset.Ioc 0 K,
          (((T : ℝ)⁻¹ ^ (n - 1) : ℝ) : ℂ) * nfDrift lam A (PhiOn (Icc 0 1) H) p n)) * star (A 0))‖ ≤
        C / (T : ℝ) ^ K := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  obtain ⟨C, -, hC⟩ := clock_sub_evolution_flat_of_isUnit H hH hunit hsm hflat0 hflat1 K
  obtain ⟨-, hΦh, -, -, -⟩ := thm_all_full_of_isUnit H hH hunit hsm
  have hΦsm := contDiffOn_PhiOn_of_isUnit hD H hunit hsm
  obtain ⟨M, hM⟩ := nf_cor_fixed_evolution hK hlam hsep hsm.continuousOn hH hA hAu hAu' hHA hΦsm hΦh
    (fun n _ m ↦ PhiOn_flat_of_isUnit H hH hunit hsm h0 hflat0 n m)
    (fun n _ m ↦ PhiOn_flat_of_isUnit H hH hunit hsm h1 hflat1 n m) hA'0 hA'1
  refine ⟨C + M, fun T hT Y U hY hU ↦ ?_⟩
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (le_trans one_le_two hT)
  have hIcc : Finset.Icc 1 K = Finset.Ioc 0 K := by ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hY' : IsEvolution (fun s ↦ (((T : ℝ) : ℝ) : ℂ) • (H s + ∑ n ∈ Finset.Ioc 0 K,
      (T : ℝ)⁻¹ ^ n • PhiOn (Icc 0 1) H n s)) Y 0 1 := by
    have e : (fun s ↦ ((T : ℝ) : ℂ) • corrGen H (PhiOn (Icc 0 1) H) K (1 / T) s) =
        fun s ↦ (((T : ℝ) : ℝ) : ℂ) • (H s + ∑ n ∈ Finset.Ioc 0 K, (T : ℝ)⁻¹ ^ n • PhiOn (Icc 0 1) H n s) := by
      funext s; simp only [corrGen, hIcc, one_div]
    rwa [e] at hY
  have hb := hM T hT1 Y U hY' hU
  rw [add_div]
  calc _ ≤ ‖roundedClock H T - Y 1‖ + ‖Y 1 - U 1 * (A 0 * diagonal (fun p ↦ Complex.exp (-I * ∑ n ∈ Finset.Ioc 0 K,
          (((T : ℝ)⁻¹ ^ (n - 1) : ℝ) : ℂ) * nfDrift lam A (PhiOn (Icc 0 1) H) p n)) * star (A 0))‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add (hC T hT Y hY) hb

/-! ## `ω^{(1)} = 0` for the clock corrections (non-aliasing) -/

/-- In any unitary eigenframe `H = U diag λ U⋆`, invertibility of `S(ad_H)` forces `S(λ_p − λ_q) ≠ 0`: otherwise
`U E_pq U⋆` is in the kernel. -/
theorem cellSinc_ne_of_isUnit {H U : 𝕄} {lam : Fin d → ℝ} (hUU : star U * U = 1) (hUU' : U * star U = 1)
    (hHU : H = U * diagonal (fun i ↦ (lam i : ℂ)) * star U) (hu : IsUnit (cellAvgL H)) (p q : Fin d) :
    cellSinc (lam p - lam q) ≠ 0 := by
  intro hz
  set R := Killing.Resolution.ofUnitary hUU hUU' lam
  have hR : R.H = H := Killing.Resolution.ofUnitary_H hUU hUU' _ hHU
  set Y : 𝕄 := U * single p q 1 * star U with hYdef
  have hY0 : cellAvgL H Y = 0 := by
    rw [cellAvgL_apply, cellAvg_eq_fAd R hR, Killing.Resolution.ofUnitary_fAd,
      Killing.star_mul_conj_mul hUU]
    have h0 : (Matrix.of fun a b ↦ cellSinc (lam a - lam b) * (single p q (1 : ℂ)) a b) = 0 := by
      ext a b
      rw [Matrix.of_apply, Matrix.single_apply, Matrix.zero_apply]
      split_ifs with hab
      · obtain ⟨rfl, rfl⟩ := hab
        rw [hz, zero_mul]
      · rw [mul_zero]
    rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  have hinj := (ContinuousLinearMap.isUnit_iff_bijective.mp hu).1
  have hY : Y = 0 := hinj (by rw [hY0, map_zero])
  have hE : (single p q (1 : ℂ) : 𝕄) = 0 := by
    rw [← Killing.star_mul_conj_mul hUU (single p q (1 : ℂ)), ← hYdef, hY, Matrix.mul_zero,
      Matrix.zero_mul]
  have := congrFun (congrFun hE p) q
  rw [Matrix.single_apply_same, Matrix.zero_apply] at this
  exact one_ne_zero this

/-- **`ω^{(1)} = 0`** for the clock corrections `Φ_n = PhiOn` in any smooth unitary eigenframe `A` of `H`, under
non-aliasing: `nfRes 1 = frameL 1`, the frame term `iA⋆A'` cancels in the difference, and `(A⋆Φ₁A)_pp = 0`. -/
theorem nfDrift_one_eq_zero (H : ℝ → 𝕄) (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s)))
    {lam : Fin d → ℝ → ℝ} {A : ℝ → 𝕄} (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ))) (p : Fin d) :
    nfDrift lam A (PhiOn (Icc 0 1) H) p 1 = 0 := by
  have hpt : ∀ s ∈ Icc (0 : ℝ) 1, nfRes lam (frameL A (PhiOn (Icc 0 1) H)) 1 s p p -
      nfRes lam (frameL A (fun _ _ ↦ 0)) 1 s p p = 0 := by
    intro s hs
    have hHU : H s = A s * diagonal (fun i ↦ ((lam i s : ℝ) : ℂ)) * star (A s) := by
      rw [← hHA s hs, Matrix.mul_assoc, hAu' s hs, Matrix.mul_one]
    have h := PhiOn_one_eigen_diag_of_ne (Icc 0 1) H s (hAu s hs) (hAu' s hs) hHU
      (cellSinc_ne_of_isUnit (hAu s hs) (hAu' s hs) hHU (hunit s hs)) p
    have hX0 : ∀ L, nfX lam L 0 = fun _ ↦ 0 := fun L ↦ funext (nfX_zero lam L)
    simp only [nfRes_succ, Finset.Ico_self, Finset.sum_empty, add_zero, hX0, frameL]
    simp only [Matrix.mul_zero, Matrix.zero_mul, zero_sub,
      Matrix.sub_apply, Matrix.neg_apply]
    rw [h]; ring
  unfold nfDrift
  rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℂ)) (fun s hs ↦ hpt s (by
    rw [uIcc_of_le zero_le_one] at hs; exact hs)), intervalIntegral.integral_zero]

/-- **Corollary `cor:fixed` at flat ends, with `ω^{(1)} = 0`.** As `nf_clock_fixed_flat`, the exponent now starting
at `n = 2`: `‖V(T) − U(1) A(0) exp(−i Σ_{n=2}^K T^{1−n} diag ω^{(n)}) A(0)⋆‖ ≤ C T^{-K}`. -/
theorem nf_clock_fixed_flat_two (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s))) (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0)
    {lam : Fin d → ℝ → ℝ} {A : ℝ → 𝕄} {K : ℕ} (hK : 1 ≤ K)
    (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (hA : ContDiffOn ℝ ∞ A (Icc 0 1)) (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    (hA'0 : FlatAt (Icc 0 1) (derivWithin A (Icc 0 1)) 0) (hA'1 : FlatAt (Icc 0 1) (derivWithin A (Icc 0 1)) 1) :
    ∃ C : ℝ, ∀ T : ℕ, 2 ≤ T → ∀ Y U : ℝ → 𝕄,
      IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • corrGen H (PhiOn (Icc 0 1) H) K (1 / T) s) Y 0 1 →
      IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • H s) U 0 1 →
      ‖roundedClock H T - U 1 * (A 0 * diagonal (fun p ↦ Complex.exp (-I * ∑ n ∈ Finset.Ioc 1 K,
          (((T : ℝ)⁻¹ ^ (n - 1) : ℝ) : ℂ) * nfDrift lam A (PhiOn (Icc 0 1) H) p n)) * star (A 0))‖ ≤
        C / (T : ℝ) ^ K := by
  obtain ⟨C, hC⟩ := nf_clock_fixed_flat H hH hunit hsm hflat0 hflat1 hK hlam hsep hA hAu hAu' hHA hA'0 hA'1
  refine ⟨C, fun T hT Y U hY hU ↦ ?_⟩
  have hs : ∀ p, ∑ n ∈ Finset.Ioc 0 K, (((T : ℝ)⁻¹ ^ (n - 1) : ℝ) : ℂ) * nfDrift lam A (PhiOn (Icc 0 1) H) p n =
      ∑ n ∈ Finset.Ioc 1 K, (((T : ℝ)⁻¹ ^ (n - 1) : ℝ) : ℂ) * nfDrift lam A (PhiOn (Icc 0 1) H) p n := by
    intro p
    rw [← Finset.sum_Ioc_consecutive _ zero_le_one hK, show Finset.Ioc 0 1 = {1} from rfl, Finset.sum_singleton,
      nfDrift_one_eq_zero H hunit hAu hAu' hHA p, mul_zero, zero_add]
  simpa only [hs] using hC T hT Y U hY hU

end RoundedClocksExt
