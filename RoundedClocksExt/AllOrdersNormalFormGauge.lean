/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersNormalFormFixed

/-!
# Item (15a): flatness of the frame derivative from flatness of `H`

normalform.tex, the frame step of Theorem `thm:nf`. The hypothesis "`A'` flat at the ends" of `nf_frame_evolution_flat`
and `nf_clock_fixed_flat(_two)` is not true for every smooth unitary eigenframe (the phases `A ↦ A e^{iθ(s)}` are
free), but it is true for the parallel-transport frame, the one with `diag(A⋆A') = 0`:

* `frame_offdiag_eq`: for `H A = A diag λ`, `A` unitary, `(λ_p − λ_q)(A⋆A')_{pq} + (A⋆H'A)_{pq} = 0`.
* `frame_deriv_eq_homSolve`: if moreover `diag(A⋆A') = 0`, then `A' = A · homSolve λ (A⋆H'A)` on `[0, 1]`.
* `frameDeriv_flat`: so `A'` is flat wherever `H'` is (gap).
* `exists_frame_zero_diag`: every smooth unitary eigenframe `A` can be rephased, `B = A diag(e^{-iθ_p})`, `B(0) = A(0)`,
  to a smooth unitary eigenframe with `diag(B⋆B') = 0`.
* `nf_clock_fixed_flat_frame`: `nf_clock_fixed_flat_two` without the flatness hypotheses on `A'`.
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

/-- **Off-diagonal entries of the frame generator.** For `H A = A diag λ` with `A` unitary and `H`, `A`
differentiable within `[0, 1]`: `(λ_p − λ_q)(A⋆A')_{pq} + (A⋆H'A)_{pq} = 0` for `p ≠ q`. -/
theorem frame_offdiag_eq {H A : ℝ → 𝕄} {lam : Fin d → ℝ → ℝ}
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ H (Icc 0 1) s)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ A (Icc 0 1) s)
    (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {p q : Fin d} (hpq : p ≠ q) :
    ((lam p t - lam q t : ℝ) : ℂ) * (star (A t) * derivWithin A (Icc 0 1) t) p q +
      (star (A t) * derivWithin H (Icc 0 1) t * A t) p q = 0 := by
  have hdiag : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * H s * A s = diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) :=
    fun s hs ↦ by rw [Matrix.mul_assoc, hHA s hs, ← Matrix.mul_assoc, hAu s hs, Matrix.one_mul]
  set A' := derivWithin A (Icc 0 1) t
  set H' := derivWithin H (Icc 0 1) t
  set Kt := star (A t) * A'
  set Dt := diagonal (fun p ↦ ((lam p t : ℝ) : ℂ))
  have hW : HasDerivWithinAt A A' (Icc 0 1) t := (hA t ht).hasDerivWithinAt
  have hF : HasDerivWithinAt (fun s ↦ star (A s) * H s * A s)
      ((star A' * H t + star (A t) * H') * A t + star (A t) * H t * A') (Icc 0 1) t :=
    (hW.star.mul (hH t ht).hasDerivWithinAt).mul hW
  have hE := ((entryCLM p q).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t hF
  have h0 : HasDerivWithinAt (((entryCLM p q).restrictScalars ℝ) ∘ fun s ↦ star (A s) * H s * A s) 0
      (Icc 0 1) t :=
    (hasDerivWithinAt_const t _ (0 : ℂ)).congr
      (fun s hs ↦ by
        change (star (A s) * H s * A s) p q = 0
        rw [hdiag s hs, diagonal_apply_ne _ hpq])
      (by
        change (star (A t) * H t * A t) p q = 0
        rw [hdiag t ht, diagonal_apply_ne _ hpq])
  have h : ((star A' * H t + star (A t) * H') * A t + star (A t) * H t * A') p q = 0 :=
    (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ hE h0
  have hK : star Kt = -Kt :=
    star_mul_deriv_skew hA hAu ht
  have e1 : star A' * H t * A t = -Kt * Dt := by
    calc star A' * H t * A t = star A' * (A t * star (A t)) * H t * A t := by rw [hAu' t ht, Matrix.mul_one]
      _ = star Kt * (star (A t) * H t * A t) := by
        simp only [Kt, StarMul.star_mul, star_star, Matrix.mul_assoc]
      _ = -Kt * Dt := by rw [hK, hdiag t ht]
  have e2 : star (A t) * H t * A' = Dt * Kt := by
    calc star (A t) * H t * A' = star (A t) * H t * (A t * star (A t)) * A' := by rw [hAu' t ht, Matrix.mul_one]
      _ = (star (A t) * H t * A t) * Kt := by simp only [Kt, Matrix.mul_assoc]
      _ = Dt * Kt := by rw [hdiag t ht]
  rw [Matrix.add_mul, e1, e2] at h
  simp only [Matrix.add_apply, Matrix.neg_mul, Matrix.neg_apply, mul_diagonal, diagonal_mul, Dt] at h
  push_cast
  linear_combination h

/-- **The parallel-transport frame.** If moreover `diag(A⋆A') = 0` on `[0, 1]` and the `λ_p` are distinct, then
`A' = A · homSolve λ (A⋆H'A)` on `[0, 1]`. -/
theorem frame_deriv_eq_homSolve {H A : ℝ → 𝕄} {lam : Fin d → ℝ → ℝ}
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ H (Icc 0 1) s)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ A (Icc 0 1) s)
    (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, (star (A s) * derivWithin A (Icc 0 1) s) p p = 0) :
    EqOn (derivWithin A (Icc 0 1))
      (fun s ↦ A s * homSolve (fun p ↦ lam p s) (star (A s) * derivWithin H (Icc 0 1) s * A s)) (Icc 0 1) := by
  intro s hs
  have hK : star (A s) * derivWithin A (Icc 0 1) s =
      homSolve (fun p ↦ lam p s) (star (A s) * derivWithin H (Icc 0 1) s * A s) := by
    ext p q
    by_cases hpq : p = q
    · subst hpq; rw [h0 s hs, homSolve_diag]
    · have hne : ((lam p s - lam q s : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hsep s hs p q hpq))
      simp only [homSolve, Matrix.of_apply, if_neg hpq]
      rw [eq_div_iff hne]
      linear_combination frame_offdiag_eq hH hA hAu hAu' hHA hs hpq
  show derivWithin A (Icc 0 1) s = A s * homSolve (fun p ↦ lam p s) (star (A s) * derivWithin H (Icc 0 1) s * A s)
  rw [← hK, ← Matrix.mul_assoc, hAu' s hs, Matrix.one_mul]

/-- **Flatness of the parallel-transport frame.** Under the gap, with `diag(A⋆A') = 0`, `A'` is flat at every point of
`[0, 1]` where `H'` is flat. -/
theorem frameDeriv_flat {H A : ℝ → 𝕄} {lam : Fin d → ℝ → ℝ} (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hA : ContDiffOn ℝ ∞ A (Icc 0 1)) (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1))
    (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, (star (A s) * derivWithin A (Icc 0 1) s) p p = 0)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (hflat : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) s₀ = 0) :
    FlatAt (Icc 0 1) (derivWithin A (Icc 0 1)) s₀ := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hH' : ContDiffOn ℝ ∞ (derivWithin H (Icc 0 1)) (Icc 0 1) := hsm.derivWithin hD (by simp)
  have hH'f : FlatAt (Icc 0 1) (derivWithin H (Icc 0 1)) s₀ := fun m ↦ by
    rw [← iteratedDerivWithin_succ']; exact hflat (m + 1) (by omega)
  have hM : ContDiffOn ℝ ∞ (fun s ↦ star (A s) * derivWithin H (Icc 0 1) s * A s) (Icc 0 1) :=
    ((contDiffOn_star' hA).mul hH').mul hA
  have hMf : FlatAt (Icc 0 1) (fun s ↦ star (A s) * derivWithin H (Icc 0 1) s * A s) s₀ :=
    flatAt_mul_right hD hs₀ ((contDiffOn_star' hA).mul hH') hA
      (flatAt_mul_left hD hs₀ (contDiffOn_star' hA) hH' hH'f)
  have hdiff : ∀ {f : ℝ → 𝕄}, ContDiffOn ℝ ∞ f (Icc 0 1) → ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ f (Icc 0 1) s :=
    fun hf s hs ↦ hf.differentiableOn (by simp) s hs
  have heq := frame_deriv_eq_homSolve (hdiff hsm) (hdiff hA) hAu hAu' hHA hsep h0
  have hfl := flatAt_mul_left hD hs₀ hA (contDiffOn_homSolve hlam hM hsep) (flatAt_homSolve hD hs₀ hlam hM hsep hMf)
  intro m
  rw [iteratedDerivWithin_congr heq hs₀]
  exact hfl m

/-- **Rephasing to the parallel-transport frame.** Every smooth unitary eigenframe `A` on `[0, 1]` has a rephasing
`B = A diag(e^{-iθ_p})` with `θ_p(0) = 0` (so `B(0) = A(0)`) which is again a smooth unitary eigenframe and has
`diag(B⋆B') = 0` on `[0, 1]`. -/
theorem exists_frame_zero_diag {H A : ℝ → 𝕄} {lam : Fin d → ℝ → ℝ} (hA : ContDiffOn ℝ ∞ A (Icc 0 1))
    (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ))) :
    ∃ B : ℝ → 𝕄, ContDiffOn ℝ ∞ B (Icc 0 1) ∧ B 0 = A 0 ∧ (∀ s ∈ Icc (0 : ℝ) 1, star (B s) * B s = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, B s * star (B s) = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, H s * B s = B s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ))) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, (star (B s) * derivWithin B (Icc 0 1) s) p p = 0 := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  set Kf : ℝ → 𝕄 := fun s ↦ star (A s) * derivWithin A (Icc 0 1) s with hKf_def
  have hKc : ContDiffOn ℝ ∞ Kf (Icc 0 1) := (contDiffOn_star' hA).mul (hA.derivWithin hD (by simp))
  have hKs : ∀ s ∈ Icc (0 : ℝ) 1, star (Kf s) = -Kf s :=
    fun s hs ↦ star_mul_deriv_skew (fun s hs ↦ hA.differentiableOn (by simp) s hs) hAu hs
  -- the diagonal entries of `A⋆A'` are purely imaginary
  have hre : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, Kf s p p = I * ((Kf s p p).im : ℂ) := by
    intro s hs p
    have h := congrFun (congrFun (hKs s hs) p) p
    rw [star_apply, Matrix.neg_apply] at h
    have hr : (Kf s p p).re = 0 := by
      have := congrArg Complex.re h
      simp only [star_def, conj_re, neg_re] at this
      linarith
    apply Complex.ext <;> simp [hr]
  have hentry : ∀ p, ContDiffOn ℝ ∞ (fun s ↦ ((Kf s p p).im : ℂ)) (Icc 0 1) := fun p ↦
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (Complex.imCLM.contDiff.comp_contDiffOn (((entryCLM p p).restrictScalars ℝ).contDiff.comp_contDiffOn hKc))
  let g : Fin d → ℝ → ℝ := fun p u ↦ (Kf (projIcc 0 1 zero_le_one u) p p).im
  have hgc : ∀ p, Continuous (g p) := fun p ↦
    Complex.continuous_im.comp
      ((((entryCLM p p).restrictScalars ℝ).continuous.comp_continuousOn hKc.continuousOn).comp_continuous
        (continuous_subtype_val.comp continuous_projIcc) (fun u ↦ (projIcc 0 1 zero_le_one u).2))
  have hgK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, g p s = (Kf s p p).im := fun s hs p ↦ by
    simp only [g, projIcc_of_mem _ hs]
  let θ : Fin d → ℝ → ℝ := fun p s ↦ ∫ u in (0 : ℝ)..s, g p u
  have hθ : ∀ p s, HasDerivAt (θ p) (g p s) s := fun p s ↦ ((hgc p).integral_hasStrictDerivAt 0 s).hasDerivAt
  let e : Fin d → ℝ → ℂ := fun p s ↦ Complex.exp (((-θ p s : ℝ) : ℂ) * I)
  have he : ∀ p s, HasDerivAt (e p) (-(I * (g p s : ℂ)) * e p s) s := by
    intro p s
    have := (((hθ p s).neg.ofReal_comp).mul_const I).cexp
    convert this using 1
    simp only [e, Pi.neg_apply]; push_cast; ring_nf
  let Φ : ℝ → 𝕄 := fun s ↦ diagonal (fun p ↦ e p s)
  let 𝒜 : ℝ → 𝕄 := fun s ↦ diagonal (fun p ↦ -(I * ((Kf s p p).im : ℂ)))
  let dg : (Fin d → ℂ) →L[ℝ] 𝕄 :=
    (LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap (Fin d) ℂ ℂ)).restrictScalars ℝ
  have hΦd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Φ (𝒜 s * Φ s) (Icc 0 1) s := by
    intro s hs
    have h1 : HasDerivAt (fun s ↦ fun p ↦ e p s) (fun p ↦ -(I * (g p s : ℂ)) * e p s) s :=
      hasDerivAt_pi.mpr fun p ↦ he p s
    have h2 := dg.hasFDerivAt.comp_hasDerivAt s h1
    refine (h2.congr_deriv ?_).hasDerivWithinAt
    change diagonal (fun p ↦ -(I * (g p s : ℂ)) * e p s) = 𝒜 s * Φ s
    simp only [𝒜, Φ, diagonal_mul_diagonal, hgK s hs]
  have h𝒜 : ContDiffOn ℝ ∞ 𝒜 (Icc 0 1) :=
    dg.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun p ↦ (contDiffOn_const.mul (hentry p)).neg)
  have hΦc : ContDiffOn ℝ ∞ Φ (Icc 0 1) := contDiffOn_of_hasDerivWithinAt_mul h𝒜 hΦd
  have hee : ∀ p s, star (e p s) * e p s = 1 := fun p s ↦ by
    rw [star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp [Complex.conj_ofReal]
  have hΦu : ∀ s, star (Φ s) * Φ s = 1 := fun s ↦ by
    simp only [Φ, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, Pi.star_apply, hee,
      diagonal_one]
  have hΦu' : ∀ s, Φ s * star (Φ s) = 1 := fun s ↦ by
    simp only [Φ, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, Pi.star_apply]
    simp only [mul_comm (e _ s), hee, diagonal_one]
  refine ⟨fun s ↦ A s * Φ s, hA.mul hΦc, ?_, fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs p ↦ ?_⟩
  · have : Φ 0 = 1 := by simp [Φ, e, θ, diagonal_one]
    simp only [this, Matrix.mul_one]
  · rw [StarMul.star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (star (A s)), hAu s hs, Matrix.one_mul, hΦu]
  · rw [StarMul.star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Φ s), hΦu', Matrix.one_mul, hAu' s hs]
  · rw [← Matrix.mul_assoc, hHA s hs, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    simp only [Φ, diagonal_mul_diagonal, mul_comm]
  · have hAd : HasDerivWithinAt A (derivWithin A (Icc 0 1) s) (Icc 0 1) s :=
      (hA.differentiableOn (by simp) s hs).hasDerivWithinAt
    have hB := hAd.mul (hΦd s hs)
    change (star (A s * Φ s) * derivWithin (A * Φ) (Icc 0 1) s) p p = 0
    rw [hB.derivWithin (hD s hs)]
    have e3 : star (A s * Φ s) * (derivWithin A (Icc 0 1) s * Φ s + A s * (𝒜 s * Φ s)) =
        star (Φ s) * (Kf s + 𝒜 s) * Φ s := by
      rw [StarMul.star_mul, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, hKf_def]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star (A s)) (A s), hAu s hs, Matrix.one_mul]
    rw [e3]
    simp only [Φ, 𝒜, star_eq_conjTranspose, diagonal_conjTranspose, mul_diagonal, diagonal_mul, Matrix.add_apply,
      diagonal_apply_eq]
    rw [hre s hs p]
    simp

/-- **Item (15c) without the frame hypothesis.** Under the hypotheses of `nf_clock_fixed_flat_two` except flatness of
`A'` at the ends, the rephased (parallel-transport) frame `B` of `A` (`B(0) = A(0)`) is a smooth unitary eigenframe
for which the bound holds with the drift numbers computed in `B`:
`‖V(T) − U(1) A(0) exp(−i Σ_{n=2}^K T^{1−n} diag ω^{(n)}) A(0)⋆‖ ≤ C T^{-K}`. -/
theorem nf_clock_fixed_flat_frame (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s))) (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0)
    {lam : Fin d → ℝ → ℝ} {A : ℝ → 𝕄} {K : ℕ} (hK : 1 ≤ K)
    (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (hA : ContDiffOn ℝ ∞ A (Icc 0 1)) (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ))) :
    ∃ B : ℝ → 𝕄, ContDiffOn ℝ ∞ B (Icc 0 1) ∧ B 0 = A 0 ∧ (∀ s ∈ Icc (0 : ℝ) 1, star (B s) * B s = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, H s * B s = B s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ))) ∧
      ∃ C : ℝ, ∀ T : ℕ, 2 ≤ T → ∀ Y U : ℝ → 𝕄,
        IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • corrGen H (PhiOn (Icc 0 1) H) K (1 / T) s) Y 0 1 →
        IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • H s) U 0 1 →
        ‖roundedClock H T - U 1 * (A 0 * diagonal (fun p ↦ Complex.exp (-I * ∑ n ∈ Finset.Ioc 1 K,
            (((T : ℝ)⁻¹ ^ (n - 1) : ℝ) : ℂ) * nfDrift lam B (PhiOn (Icc 0 1) H) p n)) * star (A 0))‖ ≤
          C / (T : ℝ) ^ K := by
  obtain ⟨B, hB, hB0, hBu, hBu', hHB, hB0d⟩ := exists_frame_zero_diag hA hAu hAu' hHA
  have h0 := frameDeriv_flat hsm hB hlam hBu hBu' hHB hsep hB0d (left_mem_Icc.mpr zero_le_one) hflat0
  have h1 := frameDeriv_flat hsm hB hlam hBu hBu' hHB hsep hB0d (right_mem_Icc.mpr zero_le_one) hflat1
  obtain ⟨C, hC⟩ := nf_clock_fixed_flat_two H hH hunit hsm hflat0 hflat1 hK hlam hsep hB hBu hBu' hHB h0 h1
  exact ⟨B, hB, hB0, hBu, hHB, C, fun T hT Y U hY hU ↦ by simpa only [hB0] using hC T hT Y U hY hU⟩

end RoundedClocksExt
