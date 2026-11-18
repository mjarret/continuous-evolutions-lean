/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDiscreteNFFlat

/-!
# Target G3: a flat Hamiltonian gives a flat parallel eigenframe

`dnf_clock_drift_flat` asks the eigenframe `A` to be flat at the ends. Here this is derived from flatness of the
Hamiltonian `H = A Λ A†` for a *parallel* frame, i.e. one whose connection `M = A† A'` has zero diagonal.
Differentiating `H = A Λ A†` and using `A'† A = -M` gives `A† H' A = M Λ - Λ M + Λ'`, so off the diagonal
`M_pq = (A† H' A)_pq / (λ_q - λ_p)` (distinct eigenvalues). If every derivative of order `≥ 1` of `H` vanishes at
`s₀`, then `H'` vanishes there to infinite order, hence so does `M` (its diagonal is zero), hence so does
`A' = A M`. The eigenvalues need not be flat.

* `mflat_deriv_of_flat`: all derivatives of order `≥ 1` of `H` vanish at `s₀` ⇒ `H'` is flat at `s₀`;
* `frame_connection_identity`: `A† H' A = M Λ - Λ M + Λ'`;
* `frame_flat_of_parallel`: a parallel smooth unitary eigenframe with distinct eigenvalues is flat where `H` is;
* `dnf_clock_drift_flatH`: the clock with integrated drift phases for a parallel frame and `H` flat at `0`, `1`.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Matrix

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- Entrywise differentiation of a diagonal matrix. -/
theorem hasDerivAt_diagonal' {g : Fin d → ℝ → ℂ} {g' : Fin d → ℂ} {s : ℝ}
    (h : ∀ p, HasDerivAt (g p) (g' p) s) :
    HasDerivAt (fun s ↦ (diagonal (fun p ↦ g p s) : 𝕄)) (diagonal g') s := by
  have e : ∀ v : Fin d → ℂ, (diagonal v : 𝕄) = ∑ p, v p • (single p p 1 : 𝕄) := by
    intro v
    rw [← sum_single_eq_diagonal]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [smul_single, smul_eq_mul, mul_one]
  simp only [e]
  exact HasDerivAt.fun_sum (A := fun p s ↦ g p s • (single p p 1 : 𝕄)) fun p _ ↦
    (h p).smul_const (single p p 1 : 𝕄)

theorem contDiff_star_mat {A : ℝ → 𝕄} (hA : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (fun s ↦ (A s)ᴴ) :=
  ((starL' ℝ : 𝕄 ≃L[ℝ] 𝕄) : 𝕄 →L[ℝ] 𝕄).contDiff.comp hA

/-- If every derivative of order `≥ 1` of a smooth `H` vanishes at `s₀`, then `H'` is flat at `s₀`. -/
theorem mflat_deriv_of_flat {H : ℝ → 𝕄} (hH : ContDiff ℝ ∞ H) {s₀ : ℝ}
    (hflat : ∀ j, 1 ≤ j → iteratedDeriv j H s₀ = 0) : MFlat s₀ (deriv H) := by
  have hc : ContDiff ℝ ∞ (fun s ↦ H s - H s₀) := hH.sub contDiff_const
  have hd : deriv (fun s ↦ H s - H s₀) = deriv H := by
    funext s; exact deriv_sub_const (H s₀)
  have h0 : MFlat s₀ (fun s ↦ H s - H s₀) := fun p q ↦ by
    refine ⟨dnf_contDiff_iff_entry.mp hc p q, fun j ↦ ?_⟩
    rw [iteratedDeriv_entry hc]
    rcases j with _ | j
    · simp
    · rw [iteratedDeriv_succ', hd, ← iteratedDeriv_succ', hflat _ (by omega)]
      rfl
  have h1 := h0.iteratedDeriv 1
  rwa [iteratedDeriv_one, hd] at h1

/-- **The connection identity.** For a differentiable unitary frame `A` and differentiable eigenvalues, with
`H = A Λ A†` and `M = A† A'`: `A† H' A = M Λ - Λ M + Λ'`. -/
theorem frame_connection_identity {lam : Fin d → ℝ → ℝ} {A : ℝ → 𝕄} {s : ℝ}
    (hlam : ∀ p, DifferentiableAt ℝ (lam p) s) (hA : Differentiable ℝ A) (hAu : ∀ s, (A s)ᴴ * A s = 1) :
    (A s)ᴴ * deriv (fun t ↦ A t * diagonal (fun p ↦ (lam p t : ℂ)) * (A t)ᴴ) s * A s =
      (A s)ᴴ * deriv A s * diagonal (fun p ↦ (lam p s : ℂ)) -
        diagonal (fun p ↦ (lam p s : ℂ)) * ((A s)ᴴ * deriv A s) +
        diagonal (fun p ↦ ((deriv (lam p) s : ℝ) : ℂ)) := by
  have hAd : HasDerivAt A (deriv A s) s := (hA s).hasDerivAt
  have hΛ : HasDerivAt (fun t ↦ (diagonal (fun p ↦ (lam p t : ℂ)) : 𝕄))
      (diagonal (fun p ↦ ((deriv (lam p) s : ℝ) : ℂ))) s :=
    hasDerivAt_diagonal' fun p ↦ (hlam p).hasDerivAt.ofReal_comp
  have hH : HasDerivAt (fun t ↦ A t * diagonal (fun p ↦ (lam p t : ℂ)) * (A t)ᴴ) _ s :=
    (hAd.mul hΛ).mul (hasDerivAt_star_real hAd)
  rw [hH.deriv]
  -- `A'† A = -(A† A')` from `A† A = 1`
  have hskew : (deriv A s)ᴴ * A s = -((A s)ᴴ * deriv A s) := by
    have h1 : HasDerivAt (fun t ↦ star (A t) * A t) (star (deriv A s) * A s + star (A s) * deriv A s) s :=
      (hasDerivAt_star_real hAd).mul hAd
    have h2 : HasDerivAt (fun t ↦ star (A t) * A t) 0 s := by
      have : (fun t ↦ star (A t) * A t) = fun _ ↦ (1 : 𝕄) := funext hAu
      rw [this]; exact hasDerivAt_const s _
    simpa only [Matrix.star_eq_conjTranspose] using eq_neg_of_add_eq_zero_left (h1.unique h2)
  have hu : ∀ X : 𝕄, (A s)ᴴ * (A s * X) = X := fun X ↦ by rw [← Matrix.mul_assoc, hAu, Matrix.one_mul]
  simp only [Pi.mul_apply, Matrix.star_eq_conjTranspose, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hu,
    hAu, Matrix.mul_one, hskew, Matrix.mul_neg]
  abel

/-- **A parallel frame is flat where `H` is.** Smooth eigenvalues, distinct at every point; a smooth unitary
frame `A` whose connection `A† A'` has zero diagonal; every derivative of order `≥ 1` of `H = A Λ A†` vanishes
at `s₀`. Then every derivative of order `≥ 1` of `A` vanishes at `s₀`. -/
theorem frame_flat_of_parallel {lam : Fin d → ℝ → ℝ} (hlam : ∀ p, ContDiff ℝ ∞ (lam p)) {A : ℝ → 𝕄}
    (hA : ContDiff ℝ ∞ A) (hAu : ∀ s, (A s)ᴴ * A s = 1)
    (hdist : ∀ s, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (hpar : ∀ s p, ((A s)ᴴ * deriv A s) p p = 0) {s₀ : ℝ}
    (hH : ∀ j, 1 ≤ j → iteratedDeriv j (fun s ↦ A s * diagonal (fun p ↦ (lam p s : ℂ)) * (A s)ᴴ) s₀ = 0) :
    ∀ j, 1 ≤ j → iteratedDeriv j A s₀ = 0 := by
  have hAd : Differentiable ℝ A := hA.differentiable (by simp)
  have hlamd : ∀ p, Differentiable ℝ (lam p) := fun p ↦ (hlam p).differentiable (by simp)
  set H : ℝ → 𝕄 := fun s ↦ A s * diagonal (fun p ↦ (lam p s : ℂ)) * (A s)ᴴ with hHdef
  have hΛc : ContDiff ℝ ∞ (fun s ↦ (diagonal (fun p ↦ (lam p s : ℂ)) : 𝕄)) := by
    rw [dnf_contDiff_iff_entry]
    intro p q
    simp only [diagonal_apply]
    by_cases h : p = q
    · subst h; simp only [if_true]; exact Complex.ofRealCLM.contDiff.comp (hlam p)
    · simp only [if_neg h]; exact contDiff_const
  have hHc : ContDiff ℝ ∞ H := dnf_contDiff_mul (dnf_contDiff_mul hA hΛc) (contDiff_star_mat hA)
  have hW : MFlat s₀ (fun s ↦ (A s)ᴴ * deriv H s * A s) :=
    ((mflat_deriv_of_flat hHc hH).mul_left (contDiff_star_mat hA)).mul_right hA
  -- the connection, entry by entry
  have hM : MFlat s₀ (fun s ↦ (A s)ᴴ * deriv A s) := fun p q ↦ by
    by_cases hpq : p = q
    · subst hpq
      have : (fun s ↦ ((A s)ᴴ * deriv A s) p p) = fun _ ↦ 0 := funext fun s ↦ hpar s p
      rw [this]; exact flat_zero s₀
    · have hg : ContDiff ℝ ∞ (fun s ↦ ((lam q s : ℂ) - lam p s)⁻¹) :=
        ((Complex.ofRealCLM.contDiff.comp (hlam q)).sub (Complex.ofRealCLM.contDiff.comp (hlam p))).inv
          fun s ↦ sub_ne_zero.mpr fun h ↦ hdist s p q hpq (Complex.ofReal_injective h).symm
      have he : (fun s ↦ ((A s)ᴴ * deriv A s) p q) =
          fun s ↦ ((A s)ᴴ * deriv H s * A s) p q * ((lam q s : ℂ) - lam p s)⁻¹ := by
        funext s
        have hne : (lam q s : ℂ) - lam p s ≠ 0 :=
          sub_ne_zero.mpr fun h ↦ hdist s p q hpq (Complex.ofReal_injective h).symm
        have key := congrArg (fun X : 𝕄 ↦ X p q)
          (frame_connection_identity (fun p ↦ hlamd p s) hAd hAu (s := s))
        simp only [Matrix.add_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul,
          diagonal_apply_ne _ hpq, add_zero] at key
        rw [show deriv H s = deriv (fun t ↦ A t * diagonal (fun p ↦ (lam p t : ℂ)) * (A t)ᴴ) s from rfl, key]
        field_simp
      rw [he]
      exact (hW p q).mul_right hg
  -- `A' = A (A† A')`
  have hA' : deriv A = fun s ↦ A s * ((A s)ᴴ * deriv A s) := by
    funext s
    rw [← Matrix.mul_assoc, mul_eq_one_comm.mp (hAu s), Matrix.one_mul]
  have hA'f : MFlat s₀ (deriv A) := by rw [hA']; exact hM.mul_left hA
  intro j hj
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hdc : ContDiff ℝ ∞ (deriv A) := by
    simpa [iteratedDeriv_one] using dnf_contDiff_iteratedDeriv hA 1
  ext p q
  rw [iteratedDeriv_succ', ← iteratedDeriv_entry hdc]
  exact (hA'f p q).2 k

/-- **G3 with a flat Hamiltonian.** Smooth eigenvalues, a smooth unitary parallel eigenframe `A` (zero diagonal
of `A† A'`), non-aliasing at every `s`, and `H = A Λ A†` with all derivatives of order `≥ 1` vanishing at `0`
and `1`: the conclusion of `dnf_clock_drift_flat`. -/
theorem dnf_clock_drift_flatH (lam : Fin d → ℝ → ℝ) (hlam : ∀ p, ContDiff ℝ ∞ (lam p)) {A : ℝ → 𝕄} {K : ℕ}
    (hAu : ∀ s, (A s)ᴴ * A s = 1) (hA : ContDiff ℝ ∞ A)
    (hNA : ∀ s, ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1)
    (hpar : ∀ s p, ((A s)ᴴ * deriv A s) p p = 0)
    (hH0 : ∀ j, 1 ≤ j → iteratedDeriv j (fun s ↦ A s * diagonal (fun p ↦ (lam p s : ℂ)) * (A s)ᴴ) 0 = 0)
    (hH1 : ∀ j, 1 ≤ j → iteratedDeriv j (fun s ↦ A s * diagonal (fun p ↦ (lam p s : ℂ)) * (A s)ᴴ) 1 = 0) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ‖stepProd (fun k ↦ A ((k : ℝ) / N) * diagonal (fun p ↦ Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ))) *
            (A ((k : ℝ) / N))ᴴ) N *
          (A 0 * colNormalize (dnfGauge lam A K (1 / N) 0)) -
        A 1 * colNormalize (dnfGauge lam A K (1 / N) 1) *
          diagonal (fun p ↦ (∏ k ∈ Finset.range N, Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ))) *
            exp (I * ((∑ m ∈ Finset.range (K + 1), ((1 / N : ℝ) : ℂ) ^ m * ((N : ℂ) *
              ∫ x in (0 : ℝ)..1, logCoef (fun l ↦ dnfD lam (dnfOverlap A) l x p p) K m)).im : ℂ)))‖ ≤
        C / (N : ℝ) ^ K := by
  have hdist : ∀ s, ∀ p q, p ≠ q → lam p s ≠ lam q s := fun s p q hpq h ↦
    hNA s p q hpq (by rw [h, sub_self, mul_zero, Complex.exp_zero])
  exact dnf_clock_drift_flat lam hlam hAu hA hNA (frame_flat_of_parallel hlam hA hAu hdist hpar hH0)
    (frame_flat_of_parallel hlam hA hAu hdist hpar hH1)

/-- **A parallel gauge exists.** Every smooth unitary frame `A` can be rephased column by column,
`B = A diag(g)` with `g_p(s) = exp(-∫₀ˢ (A† A')_pp)` of modulus one, into a smooth unitary frame with zero diagonal
of `B† B'`; conjugation of diagonal matrices by `B` and by `A` agree. -/
theorem exists_parallel_frame {A : ℝ → 𝕄} (hA : ContDiff ℝ ∞ A) (hAu : ∀ s, (A s)ᴴ * A s = 1) :
    ∃ B : ℝ → 𝕄, ContDiff ℝ ∞ B ∧ (∀ s, (B s)ᴴ * B s = 1) ∧ (∀ s p, ((B s)ᴴ * deriv B s) p p = 0) ∧
      ∀ s (v : Fin d → ℂ), B s * diagonal v * (B s)ᴴ = A s * diagonal v * (A s)ᴴ := by
  have hAd : Differentiable ℝ A := hA.differentiable (by simp)
  have hdc : ContDiff ℝ ∞ (deriv A) := by
    simpa [iteratedDeriv_one] using dnf_contDiff_iteratedDeriv hA 1
  set c : Fin d → ℝ → ℂ := fun p s ↦ ((A s)ᴴ * deriv A s) p p with hcdef
  have hcc : ∀ p, ContDiff ℝ ∞ (c p) := fun p ↦
    dnf_contDiff_iff_entry.mp (dnf_contDiff_mul (contDiff_star_mat hA) hdc) p p
  -- `(A† A')_pp` is purely imaginary
  have hskew : ∀ s, (deriv A s)ᴴ * A s = -((A s)ᴴ * deriv A s) := fun s ↦ by
    have hAs : HasDerivAt A (deriv A s) s := (hAd s).hasDerivAt
    have h1 : HasDerivAt (fun t ↦ star (A t) * A t) (star (deriv A s) * A s + star (A s) * deriv A s) s :=
      (hasDerivAt_star_real hAs).mul hAs
    have h2 : HasDerivAt (fun t ↦ star (A t) * A t) 0 s := by
      have : (fun t ↦ star (A t) * A t) = fun _ ↦ (1 : 𝕄) := funext hAu
      rw [this]; exact hasDerivAt_const s _
    simpa only [Matrix.star_eq_conjTranspose] using eq_neg_of_add_eq_zero_left (h1.unique h2)
  have hcconj : ∀ p s, (starRingEnd ℂ) (c p s) = -c p s := fun p s ↦ by
    have h := congrArg (fun X : 𝕄 ↦ X p p) (hskew s)
    have h' : ((deriv A s)ᴴ * A s) p p = (starRingEnd ℂ) (((A s)ᴴ * deriv A s) p p) := by
      rw [show (deriv A s)ᴴ * A s = ((A s)ᴴ * deriv A s)ᴴ by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose], Matrix.conjTranspose_apply]
      rfl
    simp only [Matrix.neg_apply] at h
    rw [hcdef]; rw [← h', h]
  set F : Fin d → ℝ → ℂ := fun p s ↦ ∫ x in (0 : ℝ)..s, c p x with hFdef
  have hFd : ∀ p s, HasDerivAt (F p) (c p s) s := fun p s ↦
    ((hcc p).continuous.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hFc : ∀ p, ContDiff ℝ ∞ (F p) := fun p ↦ by
    have hdF : deriv (F p) = c p := funext fun s ↦ (hFd p s).deriv
    exact contDiff_infty_iff_deriv.mpr ⟨fun s ↦ (hFd p s).differentiableAt, hdF ▸ hcc p⟩
  have hFconj : ∀ p s, (starRingEnd ℂ) (F p s) = -F p s := fun p s ↦ by
    have hi : IntervalIntegrable (c p) MeasureTheory.volume 0 s := (hcc p).continuous.intervalIntegrable 0 s
    have h := (Complex.conjCLE.toContinuousLinearMap).intervalIntegral_comp_comm hi
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at h
    rw [hFdef]; simp only
    rw [← h]
    simp only [hcconj, intervalIntegral.integral_neg]
  set g : Fin d → ℝ → ℂ := fun p s ↦ Complex.exp (-F p s) with hgdef
  have hgu : ∀ p s, (starRingEnd ℂ) (g p s) * g p s = 1 := fun p s ↦ by
    simp only [hgdef, ← Complex.exp_conj, map_neg, hFconj, neg_neg, ← Complex.exp_add, add_neg_cancel,
      Complex.exp_zero]
  have hgd : ∀ p s, HasDerivAt (g p) (g p s * -c p s) s := fun p s ↦ (hFd p s).neg.cexp
  have hgc : ContDiff ℝ ∞ (fun s ↦ (diagonal (fun p ↦ g p s) : 𝕄)) := by
    rw [dnf_contDiff_iff_entry]
    intro p q
    simp only [diagonal_apply]
    by_cases h : p = q
    · subst h; simp only [if_true]; exact Complex.contDiff_exp.comp (hFc p).neg
    · simp only [if_neg h]; exact contDiff_const
  have hstarg : ∀ s, (diagonal (fun p ↦ g p s) : 𝕄)ᴴ * diagonal (fun p ↦ g p s) = 1 := fun s ↦ by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext p; exact hgu p s
  refine ⟨fun s ↦ A s * diagonal (fun p ↦ g p s), dnf_contDiff_mul hA hgc, fun s ↦ ?_, fun s p ↦ ?_,
    fun s v ↦ ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (A s)ᴴ, hAu, Matrix.one_mul, hstarg]
  · have hB : HasDerivAt (fun t ↦ A t * diagonal (fun p ↦ g p t))
        (deriv A s * diagonal (fun p ↦ g p s) + A s * diagonal (fun p ↦ g p s * -c p s)) s :=
      ((hAd s).hasDerivAt).mul (hasDerivAt_diagonal' fun p ↦ hgd p s)
    rw [hB.deriv, Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.add_apply, diagonal_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (A s)ᴴ (A s), hAu, Matrix.one_mul, ← Matrix.mul_assoc (A s)ᴴ (deriv A s)]
    simp only [diagonal_mul, mul_diagonal, diagonal_apply_eq, Pi.star_apply, RCLike.star_def]
    rw [show ((A s)ᴴ * deriv A s) p p = c p s from rfl]
    ring
  · have hD : diagonal (fun p ↦ g p s) * diagonal v * (diagonal (fun p ↦ g p s))ᴴ = diagonal v := by
      rw [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1; funext p
      simp only [Pi.star_apply, RCLike.star_def]
      linear_combination (v p) * hgu p s
    calc A s * diagonal (fun p ↦ g p s) * diagonal v * (A s * diagonal (fun p ↦ g p s))ᴴ
        = A s * (diagonal (fun p ↦ g p s) * diagonal v * (diagonal (fun p ↦ g p s))ᴴ) * (A s)ᴴ := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = A s * diagonal v * (A s)ᴴ := by rw [hD]

/-- **G3 with a flat Hamiltonian, any eigenframe.** Smooth eigenvalues, a smooth unitary eigenframe `A`,
non-aliasing at every `s`, and `H = A Λ A†` with all derivatives of order `≥ 1` vanishing at `0` and `1`. Then
there is a rephased frame `B = A diag(g)`, `|g_p| = 1`, with `B Λ B† = A Λ A†` for every diagonal `Λ` (so the
clock is unchanged), all of whose derivatives of order `≥ 1` vanish at `0` and `1`, for which the conclusion of
`dnf_clock_drift_flat` holds. -/
theorem dnf_clock_drift_flatH_gauge (lam : Fin d → ℝ → ℝ) (hlam : ∀ p, ContDiff ℝ ∞ (lam p)) {A : ℝ → 𝕄}
    (K : ℕ) (hAu : ∀ s, (A s)ᴴ * A s = 1) (hA : ContDiff ℝ ∞ A)
    (hNA : ∀ s, ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1)
    (hH0 : ∀ j, 1 ≤ j → iteratedDeriv j (fun s ↦ A s * diagonal (fun p ↦ (lam p s : ℂ)) * (A s)ᴴ) 0 = 0)
    (hH1 : ∀ j, 1 ≤ j → iteratedDeriv j (fun s ↦ A s * diagonal (fun p ↦ (lam p s : ℂ)) * (A s)ᴴ) 1 = 0) :
    ∃ B : ℝ → 𝕄, ContDiff ℝ ∞ B ∧ (∀ s, (B s)ᴴ * B s = 1) ∧
      (∀ s (v : Fin d → ℂ), B s * diagonal v * (B s)ᴴ = A s * diagonal v * (A s)ᴴ) ∧
      (∀ j, 1 ≤ j → iteratedDeriv j B 0 = 0) ∧ (∀ j, 1 ≤ j → iteratedDeriv j B 1 = 0) ∧
      ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ‖stepProd (fun k ↦ A ((k : ℝ) / N) * diagonal (fun p ↦ Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ))) *
            (A ((k : ℝ) / N))ᴴ) N *
          (B 0 * colNormalize (dnfGauge lam B K (1 / N) 0)) -
        B 1 * colNormalize (dnfGauge lam B K (1 / N) 1) *
          diagonal (fun p ↦ (∏ k ∈ Finset.range N, Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ))) *
            exp (I * ((∑ m ∈ Finset.range (K + 1), ((1 / N : ℝ) : ℂ) ^ m * ((N : ℂ) *
              ∫ x in (0 : ℝ)..1, logCoef (fun l ↦ dnfD lam (dnfOverlap B) l x p p) K m)).im : ℂ)))‖ ≤
        C / (N : ℝ) ^ K := by
  obtain ⟨B, hBc, hBu, hBpar, hBA⟩ := exists_parallel_frame hA hAu
  have hHB : (fun s ↦ B s * diagonal (fun p ↦ (lam p s : ℂ)) * (B s)ᴴ) =
      fun s ↦ A s * diagonal (fun p ↦ (lam p s : ℂ)) * (A s)ᴴ := funext fun s ↦ hBA s _
  obtain ⟨C, N₀, h⟩ := dnf_clock_drift_flatH lam hlam (K := K) hBu hBc hNA hBpar (hHB ▸ hH0) (hHB ▸ hH1)
  have hdist : ∀ s, ∀ p q, p ≠ q → lam p s ≠ lam q s := fun s p q hpq h ↦
    hNA s p q hpq (by rw [h, sub_self, mul_zero, Complex.exp_zero])
  refine ⟨B, hBc, hBu, hBA, frame_flat_of_parallel hlam hBc hBu hdist hBpar (hHB ▸ hH0),
    frame_flat_of_parallel hlam hBc hBu hdist hBpar (hHB ▸ hH1), C, N₀, fun N hN ↦ ?_⟩
  have hstep : (fun k : ℕ ↦ A ((k : ℝ) / N) * diagonal (fun p ↦ Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ))) *
      (A ((k : ℝ) / N))ᴴ) = fun k : ℕ ↦ B ((k : ℝ) / N) *
        diagonal (fun p ↦ Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ))) * (B ((k : ℝ) / N))ᴴ :=
    funext fun k ↦ (hBA _ _).symm
  rw [hstep]
  exact h N hN

end RoundedClocksExt
