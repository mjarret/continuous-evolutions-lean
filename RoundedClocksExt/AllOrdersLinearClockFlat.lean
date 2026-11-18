/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersLinearClockResidual
public import RoundedClocksExt.AllOrdersLinearAmpFlat
public import RoundedClocksExt.AllOrdersNormalFormOriginal

/-!
# Target G3: the clock amplitudes at a point where the frame is flat (normalform.tex sec:linamp)

Discrete analogue of `AllOrdersLinearAmpFlat`. If the overlap coefficients `O_j` (`j ≥ 1`) are flat at `s₀`
(this holds when `A'` is flat at `s₀`, `dnfOverlap_flatAt_univ`), then the derivative of every clock amplitude `Z_n` is
flat at `s₀` (`linClockAmp_deriv_flat`). Hence the off-diagonal entries of `Z_{n+1}` vanish at `s₀`
(`linClockAmp_offDiag_eq_zero_of_flat`); at `s₀ = 0` every correction vanishes, so `Ẑ_K(0) = 1`
(`linClockSum_zero_of_flat`), and `Ẑ_K(s₀)` is diagonal (`linClockSum_offDiag_of_flat`).
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- Every iterated derivative of a flat function is flat. -/
theorem flatAt_iteratedDeriv {g : ℝ → 𝕄} {s₀ : ℝ} (h : FlatAt univ g s₀) (i : ℕ) :
    FlatAt univ (iteratedDeriv i g) s₀ := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [iteratedDeriv_succ]
    have := flatAt_derivWithin ih
    simpa [derivWithin_univ] using this

/-- If `f'` is flat at `s₀`, so is `f^{(j)}` for every `j ≥ 1`. -/
theorem flatAt_iteratedDeriv_of_deriv {f : ℝ → 𝕄} {s₀ : ℝ} (h : FlatAt univ (deriv f) s₀) {j : ℕ}
    (hj : 1 ≤ j) : FlatAt univ (iteratedDeriv j f) s₀ := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [iteratedDeriv_succ']
  exact flatAt_iteratedDeriv h i

/-- The known part `Q_m` is flat where the overlaps and the derivatives of the lower amplitudes are. -/
theorem lzQ_flat {lam : Fin d → ℝ → ℝ} (hlam : ∀ p, ContDiff ℝ ∞ (lam p)) {O Z : ℕ → ℝ → 𝕄}
    (hO : ∀ n, ContDiff ℝ ∞ (O n)) {s₀ : ℝ} (hOf : ∀ j, 1 ≤ j → FlatAt univ (O j) s₀) {m : ℕ}
    (hZ : ∀ k < m, ContDiff ℝ ∞ (Z k)) (hZf : ∀ k < m, FlatAt univ (deriv (Z k)) s₀) :
    FlatAt univ (lzQ lam O Z m) s₀ := by
  have hD : UniqueDiffOn ℝ (univ : Set ℝ) := uniqueDiffOn_univ
  have hs : s₀ ∈ (univ : Set ℝ) := mem_univ _
  have hE := contDiff_dnfE' hlam
  have e : lzQ lam O Z m = fun s ↦ ∑ k ∈ Finset.range m, O (m - k) s * dnfE lam s * Z k s -
      ∑ k ∈ Finset.range m, ((((m - k).factorial : ℝ) : ℂ)⁻¹ • iteratedDeriv (m - k) (Z k) s) *
        dnfE lam s := rfl
  rw [e]
  refine flatAt_sub hD hs (ContDiffOn.sum fun k hk ↦ ?_) (ContDiffOn.sum fun k hk ↦ ?_)
    (flatAt_sum hD hs _ (fun k hk ↦ ?_) fun k hk ↦ ?_) (flatAt_sum hD hs _ (fun k hk ↦ ?_) fun k hk ↦ ?_)
  · exact (dnf_contDiff_mul (dnf_contDiff_mul (hO _) hE) (hZ k (Finset.mem_range.mp hk))).contDiffOn
  · exact (dnf_contDiff_mul ((dnf_contDiff_iteratedDeriv (hZ k (Finset.mem_range.mp hk)) _).const_smul _)
      hE).contDiffOn
  · exact (dnf_contDiff_mul (dnf_contDiff_mul (hO _) hE) (hZ k (Finset.mem_range.mp hk))).contDiffOn
  · have hk' := Finset.mem_range.mp hk
    exact flatAt_mul_right hD hs (dnf_contDiff_mul (hO _) hE).contDiffOn (hZ k hk').contDiffOn
      (flatAt_mul_right hD hs (hO _).contDiffOn hE.contDiffOn (hOf _ (by omega)))
  · exact (dnf_contDiff_mul ((dnf_contDiff_iteratedDeriv (hZ k (Finset.mem_range.mp hk)) _).const_smul _)
      hE).contDiffOn
  · have hk' := Finset.mem_range.mp hk
    exact flatAt_mul_right hD hs ((dnf_contDiff_iteratedDeriv (hZ k hk') _).const_smul _).contDiffOn
      hE.contDiffOn (flatAt_const_smul _ (flatAt_iteratedDeriv_of_deriv (hZf k hk') (by omega)))

/-- The discrete homological step preserves flatness. -/
theorem dnfStepY_flat {lam : Fin d → ℝ → ℝ} (hlam : ∀ p, ContDiff ℝ ∞ (lam p)) {Q : ℝ → 𝕄}
    (hQ : ContDiff ℝ ∞ Q) (hNA : ∀ s, ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1)
    {s₀ : ℝ} (hf : FlatAt univ Q s₀) : FlatAt univ (fun s ↦ dnfStepY lam (Q s) s) s₀ := by
  have hD : UniqueDiffOn ℝ (univ : Set ℝ) := uniqueDiffOn_univ
  have hs : s₀ ∈ (univ : Set ℝ) := mem_univ _
  set c : Fin d → Fin d → ℝ → ℂ := fun p q s ↦ if p = q then 0 else
    -Complex.exp (I * (lam p s : ℂ)) * (1 - Complex.exp (I * ((lam p s : ℂ) - lam q s)))⁻¹ with hc
  have hcc : ∀ p q, ContDiff ℝ ∞ (c p q) := by
    intro p q
    by_cases h : p = q
    · simp only [hc, if_pos h]; exact contDiff_const
    · simp only [hc, if_neg h]
      have hl : ContDiff ℝ ∞ (fun s ↦ Complex.exp (I * (lam p s : ℂ))) :=
        Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hlam p)))
      refine hl.neg.mul ((contDiff_const.sub ?_).inv fun s ↦ sub_ne_zero.mpr (Ne.symm (hNA s p q h)))
      exact Complex.contDiff_exp.comp (contDiff_const.mul
        ((Complex.ofRealCLM.contDiff.comp (hlam p)).sub (Complex.ofRealCLM.contDiff.comp (hlam q))))
  have e : (fun s ↦ dnfStepY lam (Q s) s) = fun s ↦ ∑ p, ∑ q,
      (c p q s • (1 : 𝕄)) * (single p p (1 : ℂ) * Q s * single q q (1 : ℂ)) := by
    funext s
    conv_lhs => rw [matrix_eq_sum_single (dnfStepY lam (Q s) s)]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [smul_one_mul, single_mul_mul_single, smul_single]
    congr 1
    simp only [dnfStepY, Matrix.of_apply, hc, one_mul, mul_one, smul_eq_mul]
    split_ifs <;> simp [div_eq_mul_inv]; ring
  rw [e]
  have hg : ∀ p q, ContDiff ℝ ∞ (fun s ↦ single p p (1 : ℂ) * Q s * single q q (1 : ℂ)) := fun p q ↦
    (contDiff_const.mul hQ).mul contDiff_const
  refine flatAt_sum hD hs _ (fun p _ ↦ ContDiffOn.sum fun q _ ↦ ?_) fun p _ ↦
    flatAt_sum hD hs _ (fun q _ ↦ ?_) fun q _ ↦ ?_
  · exact (((hcc p q).smul contDiff_const).mul (hg p q)).contDiffOn
  · exact (((hcc p q).smul contDiff_const).mul (hg p q)).contDiffOn
  · exact flatAt_mul_left hD hs ((hcc p q).smul contDiff_const).contDiffOn (hg p q).contDiffOn
      (flatAt_mul_right hD hs (contDiff_const.mul hQ).contDiffOn contDiffOn_const
        (flatAt_mul_left hD hs contDiffOn_const hQ.contDiffOn hf))

/-- **The derivative of every clock amplitude is flat where the overlaps are.** -/
theorem linClockAmp_deriv_flat {lam : Fin d → ℝ → ℝ} (hlam : ∀ p, ContDiff ℝ ∞ (lam p)) {O : ℕ → ℝ → 𝕄}
    (hO : ∀ n, ContDiff ℝ ∞ (O n))
    (hNA : ∀ s, ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1) {s₀ : ℝ}
    (hOf : ∀ j, 1 ≤ j → FlatAt univ (O j) s₀) (n : ℕ) :
    FlatAt univ (deriv (linClockAmp lam O n)) s₀ := by
  have hD : UniqueDiffOn ℝ (univ : Set ℝ) := uniqueDiffOn_univ
  have hs : s₀ ∈ (univ : Set ℝ) := mem_univ _
  have hZc := contDiff_linClockAmp hlam hO hNA
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      have e : deriv (linClockAmp lam O 0) = fun _ ↦ 0 := by
        rw [linClockAmp_zero]; funext s; simp
      rw [e]; exact flatAt_zero _ _
    | succ n =>
      set Z := linClockAmp lam O with hZ
      set off : ℝ → 𝕄 := lzOff lam O Z (n + 1) with hoff
      have hQf : FlatAt univ (lzQ lam O Z (n + 1)) s₀ :=
        lzQ_flat hlam hO hOf (fun k _ ↦ hZc k) fun k hk ↦ ih k hk
      have hQc : ContDiff ℝ ∞ (lzQ lam O Z (n + 1)) := contDiff_lzQ hlam hO fun k _ ↦ hZc k
      have hoffc : ContDiff ℝ ∞ off := contDiff_dnfStepY_fun hlam hQc hNA
      have hofff : FlatAt univ off s₀ := dnfStepY_flat hlam hQc hNA hQf
      have hoffd : FlatAt univ (deriv off) s₀ := by
        have := flatAt_derivWithin hofff
        simpa [derivWithin_univ] using this
      set Z' := Function.update Z (n + 1) off with hZ'
      have hZ'c : ∀ k < n + 1 + 1, ContDiff ℝ ∞ (Z' k) := by
        intro k _
        by_cases hk : k = n + 1
        · subst hk; simpa [hZ'] using hoffc
        · rw [hZ', Function.update_of_ne hk]; exact hZc k
      have hZ'f : ∀ k < n + 1 + 1, FlatAt univ (deriv (Z' k)) s₀ := by
        intro k hk1
        by_cases hk : k = n + 1
        · subst hk; simpa [hZ'] using hoffd
        · rw [hZ', Function.update_of_ne hk]; exact ih k (by omega)
      set Q' := lzQ lam O Z' (n + 1 + 1) with hQ'
      have hQ'f : FlatAt univ Q' s₀ := lzQ_flat hlam hO hOf hZ'c hZ'f
      have hQ'c : ContDiff ℝ ∞ Q' := contDiff_lzQ hlam hO hZ'c
      have hl : ∀ p, ContDiff ℝ ∞ (fun s ↦ Complex.exp (I * (lam p s : ℂ))) := fun p ↦
        Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hlam p)))
      have hQe := dnf_contDiff_iff_entry.mp hQ'c
      set dg : ℝ → 𝕄 := lzDiag lam O Z (n + 1) with hdg
      have hdgc : ContDiff ℝ ∞ dg :=
        contDiff_diagonal_fun fun p ↦ contDiff_primitive ((hl p).mul (hQe p p)) 0
      have hdgd : ∀ s, deriv dg s =
          diagonal (fun p ↦ Complex.exp (I * (lam p s : ℂ))) * diagonal (fun p ↦ Q' s p p) := fun s ↦ by
        rw [diagonal_mul_diagonal]
        exact (hasDerivAt_diagonal fun p ↦
          (((hl p).mul (hQe p p)).continuous.integral_hasStrictDerivAt 0 s).hasDerivAt).deriv
      have hEc : ContDiff ℝ ∞ (fun s ↦ (diagonal (fun p ↦ Complex.exp (I * (lam p s : ℂ))) : 𝕄)) :=
        contDiff_diagonal_fun hl
      have hdgf : FlatAt univ (deriv dg) s₀ := by
        rw [show deriv dg = fun s ↦ diagonal (fun p ↦ Complex.exp (I * (lam p s : ℂ))) *
          diagonal (fun p ↦ Q' s p p) from funext hdgd]
        exact flatAt_mul_left hD hs hEc.contDiffOn (contDiff_diagonal_fun fun p ↦ hQe p p).contDiffOn
          (flatAt_diagPart hQ'c hQ'f)
      have hsum : linClockAmp lam O (n + 1) = fun s ↦ off s + dg s := by
        rw [linClockAmp_succ]; rfl
      have hder : deriv (linClockAmp lam O (n + 1)) = fun s ↦ deriv off s + deriv dg s := by
        funext s
        rw [hsum]
        exact deriv_add (hoffc.differentiable (by simp) s) (hdgc.differentiable (by simp) s)
      rw [hder]
      exact flatAt_add hD hs (contDiff_infty_iff_deriv.1 hoffc).2.contDiffOn
        (contDiff_infty_iff_deriv.1 hdgc).2.contDiffOn hoffd hdgf

/-- **Off the diagonal, every clock correction vanishes where the overlaps are flat.** -/
theorem linClockAmp_offDiag_eq_zero_of_flat {lam : Fin d → ℝ → ℝ} (hlam : ∀ p, ContDiff ℝ ∞ (lam p))
    {O : ℕ → ℝ → 𝕄} (hO : ∀ n, ContDiff ℝ ∞ (O n))
    (hNA : ∀ s, ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1) {s₀ : ℝ}
    (hOf : ∀ j, 1 ≤ j → FlatAt univ (O j) s₀) (n : ℕ) {p q : Fin d} (hpq : p ≠ q) :
    linClockAmp lam O (n + 1) s₀ p q = 0 := by
  have hZc := contDiff_linClockAmp hlam hO hNA
  have hQ : lzQ lam O (linClockAmp lam O) (n + 1) s₀ = 0 :=
    (lzQ_flat hlam hO hOf (fun k _ ↦ hZc k) fun k _ ↦ linClockAmp_deriv_flat hlam hO hNA hOf k).apply
  rw [linClockAmp_succ]
  simp only [lzNext, lzOff, lzDiag, Matrix.add_apply, diagonal_apply_ne _ hpq, add_zero, dnfStepY,
    Matrix.of_apply, if_neg hpq, hQ, Matrix.zero_apply]
  simp

/-- The overlaps of a frame whose derivative is flat at `s₀` are flat there (orders `j ≥ 1`). -/
theorem dnfOverlap_flatAt_univ {A : ℝ → 𝕄} (hA : ContDiff ℝ ∞ A) {s₀ : ℝ} (hf : FlatAt univ (deriv A) s₀) {j : ℕ}
    (hj : 1 ≤ j) : FlatAt univ (dnfOverlap A j) s₀ := by
  have hD : UniqueDiffOn ℝ (univ : Set ℝ) := uniqueDiffOn_univ
  have hs : s₀ ∈ (univ : Set ℝ) := mem_univ _
  have hAj := dnf_contDiff_iteratedDeriv hA j
  set Lc : 𝕄 →L[ℝ] 𝕄 := ((starL' ℝ : 𝕄 ≃L[ℝ] 𝕄) : 𝕄 →L[ℝ] 𝕄) with hLc
  have hst : FlatAt univ (fun s ↦ Lc (iteratedDeriv j A s)) s₀ :=
    flatAt_clm hD hs Lc hAj.contDiffOn (flatAt_iteratedDeriv_of_deriv hf hj)
  have hstc : ContDiff ℝ ∞ (fun s ↦ Lc (iteratedDeriv j A s)) := Lc.contDiff.comp hAj
  have e : dnfOverlap A j = fun s ↦ ((((j.factorial : ℝ) : ℂ)⁻¹ • Lc (iteratedDeriv j A s))) * A s := by
    funext s; simp [dnfOverlap, hLc, Matrix.star_eq_conjTranspose]
  rw [e]
  exact flatAt_mul_right hD hs (hstc.const_smul _).contDiffOn hA.contDiffOn (flatAt_const_smul _ hst)

/-- At `s = 0`, where the overlaps are flat, every clock correction vanishes. -/
theorem linClockAmp_eq_zero_of_flat_zero {lam : Fin d → ℝ → ℝ} (hlam : ∀ p, ContDiff ℝ ∞ (lam p))
    {O : ℕ → ℝ → 𝕄} (hO : ∀ n, ContDiff ℝ ∞ (O n))
    (hNA : ∀ s, ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1)
    (hOf : ∀ j, 1 ≤ j → FlatAt univ (O j) 0) (n : ℕ) : linClockAmp lam O (n + 1) 0 = 0 := by
  ext p q
  by_cases hpq : p = q
  · subst hpq; rw [linClockAmp_diag_zero]; rfl
  · rw [linClockAmp_offDiag_eq_zero_of_flat hlam hO hNA hOf n hpq]; rfl

/-- **The truncated clock amplitude is diagonal where the overlaps are flat.** -/
theorem linClockSum_eq_diag {lam : Fin d → ℝ → ℝ} (hlam : ∀ p, ContDiff ℝ ∞ (lam p))
    {O : ℕ → ℝ → 𝕄} (hO : ∀ n, ContDiff ℝ ∞ (O n))
    (hNA : ∀ s, ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1) {s₀ : ℝ}
    (hOf : ∀ j, 1 ≤ j → FlatAt univ (O j) s₀) (K : ℕ) (ε : ℝ) :
    ∑ k ∈ Finset.range (K + 1), ε ^ k • linClockAmp lam O k s₀ =
      diagonal (fun p ↦ 1 + ∑ l ∈ Finset.Ico 1 (K + 1), (ε : ℂ) ^ l * linClockAmp lam O l s₀ p p) := by
  ext p q
  rw [Matrix.sum_apply, Finset.sum_range_succ']
  by_cases hpq : p = q
  · subst hpq
    rw [diagonal_apply_eq, add_comm, Finset.sum_Ico_eq_sum_range]
    simp only [Matrix.smul_apply, Complex.real_smul, pow_zero, Complex.ofReal_one, one_mul,
      linClockAmp_zero, Matrix.one_apply_eq, Complex.ofReal_pow]
    congr 1
    refine Finset.sum_congr (by simp) fun l _ ↦ ?_
    rw [add_comm 1 l]
  · rw [diagonal_apply_ne _ hpq]
    simp only [Matrix.smul_apply, Complex.real_smul, linClockAmp_offDiag_eq_zero_of_flat hlam hO hNA hOf _ hpq,
      mul_zero, Finset.sum_const_zero, zero_add, pow_zero, Complex.ofReal_one, one_mul, linClockAmp_zero,
      Matrix.one_apply_ne hpq]

/-- **The truncated clock amplitude is `1` at `s = 0`.** -/
theorem linClockSum_zero_of_flat {lam : Fin d → ℝ → ℝ} (hlam : ∀ p, ContDiff ℝ ∞ (lam p))
    {O : ℕ → ℝ → 𝕄} (hO : ∀ n, ContDiff ℝ ∞ (O n))
    (hNA : ∀ s, ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1)
    (hOf : ∀ j, 1 ≤ j → FlatAt univ (O j) 0) (K : ℕ) (ε : ℝ) :
    ∑ k ∈ Finset.range (K + 1), ε ^ k • linClockAmp lam O k 0 = 1 := by
  rw [Finset.sum_range_succ']
  simp only [linClockAmp_eq_zero_of_flat_zero hlam hO hNA hOf, smul_zero, Finset.sum_const_zero, zero_add,
    pow_zero, one_smul, linClockAmp_zero]

/-- **The clock in the end frames, through the linear amplitudes.** A smooth unitary frame `A` on `ℝ`, parallel
(first overlap with zero diagonal), with `A'` flat at `0` and `1`, smooth eigenvalues, non-aliased everywhere. Then
`‖∏_k A(k/N) E(k/N) A(k/N)† − A(1) diag(z_p ∏_k e^{−iλ_p(k/N)}) A(0)†‖ ≤ C N^{−K}` with
`z_p = 1 + Σ_{1≤l≤K} N^{−l} (Z_l)_pp(1)`. -/
theorem linClock_spectral {lam : Fin d → ℝ → ℝ} (hlam : ∀ p, ContDiff ℝ ∞ (lam p)) {A : ℝ → 𝕄}
    (hAu : ∀ s, (A s)ᴴ * A s = 1) (hA : ContDiff ℝ ∞ A) (hpar : ∀ s p, dnfOverlap A 1 s p p = 0)
    (hNA : ∀ s, ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1)
    (hflat0 : FlatAt univ (deriv A) 0) (hflat1 : FlatAt univ (deriv A) 1) (K : ℕ) :
    ∃ C : ℝ, ∀ N : ℕ, 0 < N →
      ‖stepProd (fun k ↦ A ((k : ℝ) / N) * dnfE lam ((k : ℝ) / N) * (A ((k : ℝ) / N))ᴴ) N -
        A 1 * diagonal (fun p ↦ (1 + ∑ l ∈ Finset.Ico 1 (K + 1),
          (((1 : ℝ) / N : ℝ) : ℂ) ^ l * linClockAmp lam (dnfOverlap A) l 1 p p) *
          ∏ k ∈ Finset.range N, Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ))) * (A 0)ᴴ‖ ≤
        C / (N : ℝ) ^ K := by
  obtain ⟨C, hC⟩ := linClock_telescope hlam hAu hA hpar hNA K
  have hO := contDiff_dnfOverlap hA
  refine ⟨C, fun N hN ↦ ?_⟩
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have h := hC N hN
  rw [linClockSum_zero_of_flat hlam hO hNA (fun j hj ↦ dnfOverlap_flatAt_univ hA hflat0 hj),
    linClockSum_eq_diag hlam hO hNA (fun j hj ↦ dnfOverlap_flatAt_univ hA hflat1 hj), Matrix.mul_one,
    show (fun k : ℕ ↦ dnfE lam ((k : ℝ) / N)) = fun k : ℕ ↦ diagonal (fun p ↦
      Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ))) from rfl, stepProd_diagonal, diagonal_mul_diagonal] at h
  have hAA : ∀ k : ℕ, A ((k : ℝ) / N) * (A ((k : ℝ) / N))ᴴ = 1 := fun k ↦ mul_eq_one_comm.mp (hAu _)
  have hce := clock_eigenframe (fun k : ℕ ↦ A ((k : ℝ) / N)) (fun k ↦ dnfE lam ((k : ℝ) / N)) hAA N
  have hcast : (fun k : ℕ ↦ (A (((k + 1 : ℕ) : ℝ) / N))ᴴ * A ((k : ℝ) / N) * dnfE lam ((k : ℝ) / N)) =
      fun k : ℕ ↦ (A (((k : ℝ) + 1) / N))ᴴ * A ((k : ℝ) / N) * dnfE lam ((k : ℝ) / N) := by
    funext k; push_cast; rfl
  simp only [hcast, div_self hNr, Nat.cast_zero, zero_div] at hce
  rw [hce]
  set P := stepProd (fun k ↦ (A (((k : ℝ) + 1) / N))ᴴ * A ((k : ℝ) / N) * dnfE lam ((k : ℝ) / N)) N
  set Dg : 𝕄 := diagonal (fun p ↦ (1 + ∑ l ∈ Finset.Ico 1 (K + 1),
    (((1 : ℝ) / N : ℝ) : ℂ) ^ l * linClockAmp lam (dnfOverlap A) l 1 p p) *
    ∏ k ∈ Finset.range N, Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ)))
  have e : A 1 * P * (A 0)ᴴ - A 1 * Dg * (A 0)ᴴ = A 1 * (P - Dg) * (A 0)ᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [e]
  have h1 : ‖A 1‖ ≤ 1 := norm_le_one_of_unitary (mul_eq_one_comm.mp (hAu 1))
  have h0 : ‖(A 0)ᴴ‖ ≤ 1 := norm_le_one_of_unitary (by rw [conjTranspose_conjTranspose]; exact hAu 0)
  calc ‖A 1 * (P - Dg) * (A 0)ᴴ‖ ≤ ‖A 1‖ * ‖P - Dg‖ * ‖(A 0)ᴴ‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖P - Dg‖ * 1 := by gcongr
    _ = ‖P - Dg‖ := by ring
    _ ≤ C / (N : ℝ) ^ K := h

end RoundedClocksExt
