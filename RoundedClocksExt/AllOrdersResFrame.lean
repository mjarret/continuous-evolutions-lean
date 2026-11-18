/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersSplitTwo

/-!
# Theorem `res` of resonance.tex: the interaction picture

`A` is a frame (`A' = 𝒜A`, `A` unitary, `𝒜` skew-Hermitian; Kato's transport is one) diagonalizing `H`,
`HA = A diag(λ)`, and `X` solves `X' = -iT H X` (the evolution of `H` in slow time). With `Λ' = λ` and
`E = diag(e^{iTΛ})`, the matrix `Z = E A^† X` solves `Z' = -YZ` with `Y = E (A^†𝒜A) E^{-1}`
(`interaction_picture`), and `Y_{pq} = e^{iT(Λ_p - Λ_q)} (A^†𝒜A)_{pq}` (`interaction_Y_apply`): the `Y` of
Lemma `osc` with `f_{pq} = λ_p - λ_q`, `α_{pq} = (A^†𝒜A)_{pq} = ψ_p^†ψ_q'`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- Entrywise differentiation of a diagonal matrix. -/
theorem hasDerivAt_diagonal {g : Fin d → ℝ → ℂ} {g' : Fin d → ℂ} {s : ℝ}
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

/-- The phase `E(s) = diag(e^{iTΛ_p(s)})`. -/
def phaseDiag (T : ℝ) (Λ : Fin d → ℝ) : 𝕄 :=
  diagonal fun p ↦ Complex.exp (I * T * Λ p)

theorem phaseDiag_neg_mul (T : ℝ) (Λ : Fin d → ℝ) :
    phaseDiag T (fun p ↦ -Λ p) * phaseDiag T Λ = (1 : 𝕄) := by
  simp only [phaseDiag, diagonal_mul_diagonal]
  rw [← diagonal_one]
  congr 1
  ext p
  rw [← Complex.exp_add]
  push_cast
  ring_nf
  exact Complex.exp_zero

/-- **The interaction picture** (proof of Theorem `res`). -/
theorem interaction_picture {T s : ℝ} {A 𝒜 H X : ℝ → 𝕄} {lam Λ : ℝ → Fin d → ℝ}
    (hA : HasDerivAt A (𝒜 s * A s) s) (hAu : star (A s) * A s = 1)
    (h𝒜 : star (𝒜 s) = -𝒜 s)
    (hHA : H s * A s = A s * diagonal (fun p ↦ ((lam s p : ℝ) : ℂ)))
    (hX : HasDerivAt X (-(I * T) • (H s * X s)) s)
    (hΛ : ∀ p, HasDerivAt (fun s ↦ Λ s p) (lam s p) s) :
    HasDerivAt (fun s ↦ phaseDiag T (Λ s) * star (A s) * X s)
      (-(phaseDiag T (Λ s) * (star (A s) * 𝒜 s * A s) * phaseDiag T (fun p ↦ -Λ s p)) *
        (phaseDiag T (Λ s) * star (A s) * X s)) s := by
  set D : 𝕄 := diagonal (fun p ↦ ((lam s p : ℝ) : ℂ)) with hD
  set E : 𝕄 := phaseDiag T (Λ s) with hE
  set Ei : 𝕄 := phaseDiag T (fun p ↦ -Λ s p) with hEi
  have hAu' : A s * star (A s) = 1 := mul_eq_one_comm.mp hAu
  -- derivatives of the three factors
  have hEd : HasDerivAt (fun s ↦ phaseDiag T (Λ s)) ((I * T) • (D * E)) s := by
    have h := hasDerivAt_diagonal (g := fun p s ↦ Complex.exp (I * T * Λ s p))
      (g' := fun p ↦ Complex.exp (I * T * Λ s p) * (I * T * lam s p))
      (fun p ↦ (((hΛ p).ofReal_comp).const_mul (I * T)).cexp)
    convert h using 1
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [hD, hE, phaseDiag, diagonal_mul_diagonal]; ring
    · simp [hD, hE, phaseDiag, diagonal_mul_diagonal, hij]
  have hAs : HasDerivAt (fun s ↦ star (A s)) (-(star (A s) * 𝒜 s)) s := by
    have h := hA.star
    convert h using 1
    rw [StarMul.star_mul, h𝒜, mul_neg]
  have h := (hEd.mul hAs).mul hX
  convert h using 1
  -- the algebra
  have hAH : ∀ Y : 𝕄, star (A s) * (H s * Y) = D * (star (A s) * Y) := by
    intro Y
    have : star (A s) * H s = D * star (A s) := by
      calc star (A s) * H s = star (A s) * H s * (A s * star (A s)) := by rw [hAu', mul_one]
        _ = star (A s) * (H s * A s) * star (A s) := by simp only [mul_assoc]
        _ = D * star (A s) := by rw [hHA, ← mul_assoc, hAu, one_mul]
    rw [← mul_assoc, this, mul_assoc]
  have hED : ∀ Y : 𝕄, E * (D * Y) = D * (E * Y) := by
    intro Y
    rw [← mul_assoc, ← mul_assoc]
    congr 1
    simp only [hD, hE, phaseDiag, diagonal_mul_diagonal]
    congr 1
    ext p
    ring
  have hEiE : ∀ Y : 𝕄, Ei * (E * Y) = Y := by
    intro Y; rw [← mul_assoc, hEi, hE, phaseDiag_neg_mul, one_mul]
  have hAA : ∀ Y : 𝕄, A s * (star (A s) * Y) = Y := by
    intro Y; rw [← mul_assoc, hAu', one_mul]
  simp only [Pi.mul_apply, add_mul, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, mul_assoc,
    neg_smul, ← hE]
  rw [hAH, hED, hEiE, hAA]
  abel

/-- The entries of the interaction-picture generator: `Y_{pq} = e^{iT(Λ_p - Λ_q)} M_{pq}`. -/
theorem interaction_Y_apply (T : ℝ) (Λ : Fin d → ℝ) (M : 𝕄) (p q : Fin d) :
    (phaseDiag T Λ * M * phaseDiag T (fun p ↦ -Λ p)) p q =
      Complex.exp (I * T * ((Λ p - Λ q : ℝ) : ℂ)) * M p q := by
  simp only [phaseDiag, diagonal_mul, mul_diagonal]
  rw [mul_comm (Complex.exp _ * M p q), ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- With vanishing diagonal (`ψ_p^†ψ_p' = 0` for Kato's transport), the interaction-picture generator is
the `Y` of Lemma `osc` (`lem_osc`) with phases `Λ_p - Λ_q` and amplitudes `α_{pq} = M_{pq}`. -/
theorem interaction_Y_eq_sum (T : ℝ) (Λ : Fin d → ℝ) (M : 𝕄) (hM : ∀ p, M p p = 0) :
    phaseDiag T Λ * M * phaseDiag T (fun p ↦ -Λ p) = ∑ p, ∑ q,
      if p = q then 0 else (Complex.exp (I * T * ((Λ p - Λ q : ℝ) : ℂ)) * M p q) •
        (single p q (1 : ℂ) : 𝕄) := by
  conv_lhs => rw [matrix_eq_sum_single (phaseDiag T Λ * M * phaseDiag T (fun p ↦ -Λ p))]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [interaction_Y_apply]
  split_ifs with h
  · subst h; simp [hM]
  · rw [smul_single, smul_eq_mul, mul_one]

theorem star_phaseDiag (T : ℝ) (Λ : Fin d → ℝ) :
    star (phaseDiag T Λ : 𝕄) = phaseDiag T (fun p ↦ -Λ p) := by
  rw [Matrix.star_eq_conjTranspose, phaseDiag, diagonal_conjTranspose, phaseDiag]
  congr 1
  ext p
  simp only [Pi.star_apply, RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal]
  congr 1
  push_cast
  ring

theorem phaseDiag_zero (T : ℝ) : phaseDiag T (fun _ ↦ (0:ℝ)) = (1 : 𝕄) := by
  simp [phaseDiag]

/-- **Theorem `res`, one Hamiltonian (proof of Theorem `res`).** In a frame `A` (`A' = 𝒜A`,
`A(0) = 1`, unitary, `𝒜` skew-Hermitian, `HA = A diag(λ)`, `(A^†𝒜A)_{pp} = 0`, as for Kato's
transport), with `Λ' = λ`, `Λ(0) = 0`, the slow-time evolution `X` of `TH`
(`X' = -iTHX`, `X(0) = 1`, unitary) satisfies `‖X(1) - A(1)e^{-iTΛ(1)}‖ ≤` the right side of Lemma `osc`
with `f_{pq} = λ_p - λ_q`, `α_{pq} = (A^†𝒜A)_{pq}`, and `Y` the interaction-picture generator. -/
theorem res_frame_bound {T : ℝ} (hT : 0 < T) {A 𝒜 H X : ℝ → 𝕄} {lam lam' Λ : ℝ → Fin d → ℝ}
    {α' : Fin d → Fin d → ℝ → ℂ} {δ Aα : Fin d → Fin d → ℝ} {M : Fin d → Fin d → ℕ}
    {x : Fin d → Fin d → ℕ → ℝ} (good : Fin d → Fin d → Finset ℕ)
    (hA : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt A (𝒜 s * A s) s)
    (hAu : ∀ s ∈ Icc (0:ℝ) 1, star (A s) * A s = 1) (hA0 : A 0 = 1)
    (h𝒜 : ∀ s ∈ Icc (0:ℝ) 1, star (𝒜 s) = -𝒜 s)
    (hHA : ∀ s ∈ Icc (0:ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam s p : ℝ) : ℂ)))
    (hX : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt X (-(I * T) • (H s * X s)) s)
    (hXu : ∀ s ∈ Icc (0:ℝ) 1, star (X s) * X s = 1) (hX0 : X 0 = 1)
    (hΛ : ∀ p, ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun s ↦ Λ s p) (lam s p) s)
    (hΛ0 : ∀ p, Λ 0 p = 0)
    (hlam : ∀ p, ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun s ↦ lam s p) (lam' s p) s)
    (hlam'c : ∀ p, ContinuousOn (fun s ↦ lam' s p) (Icc 0 1))
    (hMdiag : ∀ s ∈ Icc (0:ℝ) 1, ∀ p, (star (A s) * 𝒜 s * A s) p p = 0)
    (hα : ∀ p q, p ≠ q → ∀ s ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun s ↦ (star (A s) * 𝒜 s * A s) p q) (α' p q s) s)
    (hα'c : ∀ p q, p ≠ q → ContinuousOn (α' p q) (Icc 0 1))
    (hαA : ∀ p q, p ≠ q → ∀ s ∈ Icc (0:ℝ) 1, ‖(star (A s) * 𝒜 s * A s) p q‖ ≤ Aα p q)
    (hδ : ∀ p q, p ≠ q → 0 < δ p q)
    (hx0 : ∀ p q, p ≠ q → x p q 0 = 0) (hxM : ∀ p q, p ≠ q → x p q (M p q) = 1)
    (hxm : ∀ p q, p ≠ q → ∀ i < M p q, x p q i ≤ x p q (i + 1))
    (hfδ : ∀ p q, p ≠ q → ∀ i ∈ good p q, ∀ s ∈ Icc (x p q i) (x p q (i + 1)),
      δ p q ≤ |lam s p - lam s q|) :
    ‖X 1 - A 1 * phaseDiag T (fun p ↦ -Λ 1 p)‖ ≤ ∑ p, ∑ q, if p = q then 0 else
      ((∑ i ∈ (Finset.range (M p q)).filter (· ∉ good p q),
          ∫ s in x p q i..x p q (i + 1), ‖(star (A s) * 𝒜 s * A s) p q‖) +
        (2 * ((Finset.range (M p q)).filter (· ∈ good p q)).card * Aα p q +
            (∫ s in (0:ℝ)..1, ‖α' p q s‖) + Aα p q * ∫ s in (0:ℝ)..1,
              ‖phaseDiag T (Λ s) * (star (A s) * 𝒜 s * A s) * phaseDiag T (fun p ↦ -Λ s p)‖) /
            (T * δ p q) +
        Aα p q / T * ∑ i ∈ (Finset.range (M p q)).filter (· ∈ good p q),
          ∫ s in x p q i..x p q (i + 1), |lam' s p - lam' s q| / (lam s p - lam s q) ^ 2) := by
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
  have hosc := lem_osc_unitary (Φ := fun p q s ↦ Λ s p - Λ s q) (f := fun p q s ↦ lam s p - lam s q)
    (f' := fun p q s ↦ lam' s p - lam' s q) (α := fun p q s ↦ (star (A s) * 𝒜 s * A s) p q)
    (α' := α') (A := Aα) hT good
    (Y := fun s ↦ phaseDiag T (Λ s) * (star (A s) * 𝒜 s * A s) * phaseDiag T (fun p ↦ -Λ s p))
    (fun s hs ↦ interaction_Y_eq_sum T (Λ s) _ (hMdiag s hs)) hZ hZ0 hZu hδ hx0 hxM hxm
    (fun p q _ s hs ↦ (hΛ p s hs).sub (hΛ q s hs))
    (fun p q _ s hs ↦ (hlam p s hs).sub (hlam q s hs))
    (fun p q _ ↦ (hlam'c p).sub (hlam'c q)) hα hα'c hfδ hαA
  refine le_trans ?_ hosc
  -- `X(1) = A(1) e^{-iTΛ(1)} Z(1)`
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hAu' : A 1 * star (A 1) = 1 := mul_eq_one_comm.mp (hAu 1 h1)
  have hX1 : X 1 = A 1 * phaseDiag T (fun p ↦ -Λ 1 p) * Z 1 := by
    simp only [hZdef]
    calc X 1 = A 1 * (phaseDiag T (fun p ↦ -Λ 1 p) * phaseDiag T (Λ 1)) * star (A 1) * X 1 := by
          rw [phaseDiag_neg_mul, mul_one, hAu', one_mul]
      _ = _ := by simp only [mul_assoc]
  have hnA : ‖A 1‖ ≤ 1 := norm_le_one_of_star_mul_self (hAu 1 h1)
  have hnE : ‖(phaseDiag T (fun p ↦ -Λ 1 p) : 𝕄)‖ ≤ 1 := by
    refine norm_le_one_of_star_mul_self ?_
    rw [star_phaseDiag]
    have := phaseDiag_neg_mul T (fun p ↦ -Λ 1 p)
    simpa only [neg_neg] using this
  calc ‖X 1 - A 1 * phaseDiag T (fun p ↦ -Λ 1 p)‖
      = ‖A 1 * phaseDiag T (fun p ↦ -Λ 1 p) * (Z 1 - 1)‖ := by
        rw [hX1, mul_sub, mul_one]
    _ ≤ ‖A 1‖ * ‖(phaseDiag T (fun p ↦ -Λ 1 p) : 𝕄)‖ * ‖Z 1 - 1‖ := by
        refine (norm_mul_le _ _).trans ?_
        exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ 1 * 1 * ‖Z 1 - 1‖ := by gcongr
    _ = ‖Z 1 - 1‖ := by ring

/-- `res_frame_bound` with the interaction-picture factor exposed: `X(1) = A(1)e^{-iTΛ(1)}Z(1)` and
`‖Z(1) - 1‖` is bounded by Lemma `osc`. -/
theorem res_frame_Z {T : ℝ} (hT : 0 < T) {A 𝒜 H X : ℝ → 𝕄} {lam lam' Λ : ℝ → Fin d → ℝ}
    {α' : Fin d → Fin d → ℝ → ℂ} {δ Aα : Fin d → Fin d → ℝ} {M : Fin d → Fin d → ℕ}
    {x : Fin d → Fin d → ℕ → ℝ} (good : Fin d → Fin d → Finset ℕ)
    (hA : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt A (𝒜 s * A s) s)
    (hAu : ∀ s ∈ Icc (0:ℝ) 1, star (A s) * A s = 1) (hA0 : A 0 = 1)
    (h𝒜 : ∀ s ∈ Icc (0:ℝ) 1, star (𝒜 s) = -𝒜 s)
    (hHA : ∀ s ∈ Icc (0:ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam s p : ℝ) : ℂ)))
    (hX : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt X (-(I * T) • (H s * X s)) s)
    (hXu : ∀ s ∈ Icc (0:ℝ) 1, star (X s) * X s = 1) (hX0 : X 0 = 1)
    (hΛ : ∀ p, ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun s ↦ Λ s p) (lam s p) s)
    (hΛ0 : ∀ p, Λ 0 p = 0)
    (hlam : ∀ p, ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun s ↦ lam s p) (lam' s p) s)
    (hlam'c : ∀ p, ContinuousOn (fun s ↦ lam' s p) (Icc 0 1))
    (hMdiag : ∀ s ∈ Icc (0:ℝ) 1, ∀ p, (star (A s) * 𝒜 s * A s) p p = 0)
    (hα : ∀ p q, p ≠ q → ∀ s ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun s ↦ (star (A s) * 𝒜 s * A s) p q) (α' p q s) s)
    (hα'c : ∀ p q, p ≠ q → ContinuousOn (α' p q) (Icc 0 1))
    (hαA : ∀ p q, p ≠ q → ∀ s ∈ Icc (0:ℝ) 1, ‖(star (A s) * 𝒜 s * A s) p q‖ ≤ Aα p q)
    (hδ : ∀ p q, p ≠ q → 0 < δ p q)
    (hx0 : ∀ p q, p ≠ q → x p q 0 = 0) (hxM : ∀ p q, p ≠ q → x p q (M p q) = 1)
    (hxm : ∀ p q, p ≠ q → ∀ i < M p q, x p q i ≤ x p q (i + 1))
    (hfδ : ∀ p q, p ≠ q → ∀ i ∈ good p q, ∀ s ∈ Icc (x p q i) (x p q (i + 1)),
      δ p q ≤ |lam s p - lam s q|) :
    ∃ Z1 : 𝕄, X 1 = A 1 * phaseDiag T (fun p ↦ -Λ 1 p) * Z1 ∧ ‖Z1 - 1‖ ≤ ∑ p, ∑ q, if p = q then 0 else
      ((∑ i ∈ (Finset.range (M p q)).filter (· ∉ good p q),
          ∫ s in x p q i..x p q (i + 1), ‖(star (A s) * 𝒜 s * A s) p q‖) +
        (2 * ((Finset.range (M p q)).filter (· ∈ good p q)).card * Aα p q +
            (∫ s in (0:ℝ)..1, ‖α' p q s‖) + Aα p q * ∫ s in (0:ℝ)..1,
              ‖phaseDiag T (Λ s) * (star (A s) * 𝒜 s * A s) * phaseDiag T (fun p ↦ -Λ s p)‖) /
            (T * δ p q) +
        Aα p q / T * ∑ i ∈ (Finset.range (M p q)).filter (· ∈ good p q),
          ∫ s in x p q i..x p q (i + 1), |lam' s p - lam' s q| / (lam s p - lam s q) ^ 2) := by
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
  have hosc := lem_osc_unitary (Φ := fun p q s ↦ Λ s p - Λ s q) (f := fun p q s ↦ lam s p - lam s q)
    (f' := fun p q s ↦ lam' s p - lam' s q) (α := fun p q s ↦ (star (A s) * 𝒜 s * A s) p q)
    (α' := α') (A := Aα) hT good
    (Y := fun s ↦ phaseDiag T (Λ s) * (star (A s) * 𝒜 s * A s) * phaseDiag T (fun p ↦ -Λ s p))
    (fun s hs ↦ interaction_Y_eq_sum T (Λ s) _ (hMdiag s hs)) hZ hZ0 hZu hδ hx0 hxM hxm
    (fun p q _ s hs ↦ (hΛ p s hs).sub (hΛ q s hs))
    (fun p q _ s hs ↦ (hlam p s hs).sub (hlam q s hs))
    (fun p q _ ↦ (hlam'c p).sub (hlam'c q)) hα hα'c hfδ hαA
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hAu' : A 1 * star (A 1) = 1 := mul_eq_one_comm.mp (hAu 1 h1)
  refine ⟨Z 1, ?_, hosc⟩
  simp only [hZdef]
  calc X 1 = A 1 * (phaseDiag T (fun p ↦ -Λ 1 p) * phaseDiag T (Λ 1)) * star (A 1) * X 1 := by
        rw [phaseDiag_neg_mul, mul_one, hAu', one_mul]
    _ = _ := by simp only [mul_assoc]

/-- The folded phase at an integer time: `e^{-iT(Λ - 2πn)} = e^{-iTΛ}` for `T ∈ ℕ`, `n ∈ ℤ^d`. -/
theorem phaseDiag_fold (T : ℕ) (Λ : Fin d → ℝ) (n : Fin d → ℤ) :
    phaseDiag (T : ℝ) (fun p ↦ -(Λ p - 2 * π * n p)) = (phaseDiag (T : ℝ) (fun p ↦ -Λ p) : 𝕄) := by
  simp only [phaseDiag]
  congr 1
  funext p
  have h : I * ((T : ℝ) : ℂ) * ((-(Λ p - 2 * π * n p) : ℝ) : ℂ) =
      I * ((T : ℝ) : ℂ) * ((-Λ p : ℝ) : ℂ) + ((T : ℤ) * n p : ℤ) * (2 * π * I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **Theorem `res`, the comparison** (proof of Theorem `res`). `H` and its fold `F` share the frame `A`
with `λ̃ = λ - 2πn` (`n ∈ ℤ^d` constant, Lemma `foldreg` (iii)), so `Λ̃(1) = Λ(1) - 2πn`. At integer `T`
the two phases agree, and the evolutions of `TH` and `TF` differ by at most the two right sides of
Lemma `osc` (`res_frame_bound` for `H` and for `F`). -/
theorem res_compare (T : ℕ) (A1 X1 Xt1 : 𝕄) (Λ1 : Fin d → ℝ) (n : Fin d → ℤ) (R R' : ℝ)
    (hX : ‖X1 - A1 * phaseDiag (T : ℝ) (fun p ↦ -Λ1 p)‖ ≤ R)
    (hXt : ‖Xt1 - A1 * phaseDiag (T : ℝ) (fun p ↦ -(Λ1 p - 2 * π * n p))‖ ≤ R') :
    ‖Xt1 - X1‖ ≤ R' + R := by
  rw [phaseDiag_fold] at hXt
  calc ‖Xt1 - X1‖ ≤ ‖Xt1 - A1 * phaseDiag (T : ℝ) (fun p ↦ -Λ1 p)‖ +
        ‖A1 * phaseDiag (T : ℝ) (fun p ↦ -Λ1 p) - X1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ R' + R := by rw [norm_sub_rev (A1 * _)]; exact add_le_add hXt hX

/-- **Lemma `osc` without a sublevel set** (the gap case of Theorem `res`): if `|f_{pq}| ≥ δ_{pq}` on all of
`[0,1]` (e.g. `δ = Γ` for `f = λ_p - λ_q`), the one-piece partition gives
`‖Z(1) - 1‖ ≤ ∑_{p≠q} [(2A + ‖α'‖₁ + A‖Y‖₁)/(Tδ) + (A/T) ∫|f'|/f²]`, which is `O(1/T)`. -/
theorem lem_osc_gap {T : ℝ} (hT : 0 < T)
    {Φ f f' : Fin d → Fin d → ℝ → ℝ} {α α' : Fin d → Fin d → ℝ → ℂ}
    {δ A : Fin d → Fin d → ℝ} {Y Z : ℝ → 𝕄}
    (hY : ∀ s ∈ Icc (0:ℝ) 1, Y s = ∑ p, ∑ q,
      if p = q then 0 else (Complex.exp (I * T * Φ p q s) * α p q s) • Matrix.single p q (1:ℂ))
    (hZ : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt Z (-(Y s * Z s)) s) (hZ0 : Z 0 = 1)
    (hZ1 : ∀ s ∈ Icc (0:ℝ) 1, ‖Z s‖ ≤ 1)
    (hδ : ∀ p q, p ≠ q → 0 < δ p q)
    (hΦ : ∀ p q, p ≠ q → ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (Φ p q) (f p q s) s)
    (hf : ∀ p q, p ≠ q → ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (f p q) (f' p q s) s)
    (hf'c : ∀ p q, p ≠ q → ContinuousOn (f' p q) (Icc 0 1))
    (hα : ∀ p q, p ≠ q → ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (α p q) (α' p q s) s)
    (hα'c : ∀ p q, p ≠ q → ContinuousOn (α' p q) (Icc 0 1))
    (hfδ : ∀ p q, p ≠ q → ∀ s ∈ Icc (0:ℝ) 1, δ p q ≤ |f p q s|)
    (hαA : ∀ p q, p ≠ q → ∀ s ∈ Icc (0:ℝ) 1, ‖α p q s‖ ≤ A p q) :
    ‖Z 1 - 1‖ ≤ ∑ p, ∑ q, if p = q then 0 else
      ((2 * A p q + (∫ s in (0:ℝ)..1, ‖α' p q s‖) + A p q * ∫ s in (0:ℝ)..1, ‖Y s‖) / (T * δ p q) +
        A p q / T * ∫ s in (0:ℝ)..1, |f' p q s| / f p q s ^ 2) := by
  have h := lem_osc (M := fun _ _ ↦ 1) (x := fun _ _ i ↦ if i = 0 then 0 else 1) hT
    (fun _ _ ↦ {0}) hY hZ hZ0 hZ1 hδ (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun _ _ _ i hi ↦ by interval_cases i; simp)
    hΦ hf hf'c hα hα'c (fun p q hpq i hi s hs ↦ by
      rw [Finset.mem_singleton.mp hi] at hs
      exact hfδ p q hpq s (by simpa using hs)) hαA
  have hb : (Finset.range 1).filter (· ∉ ({0} : Finset ℕ)) = ∅ := by decide
  have hg : (Finset.range 1).filter (· ∈ ({0} : Finset ℕ)) = {0} := by decide
  simp only [hb, hg, Finset.sum_empty, Finset.sum_singleton, Finset.card_singleton, zero_add,
    Nat.cast_one, mul_one] at h
  simpa using h

/-- The fold phase `N = e^{-iπ diag(n)}`: diagonal, unitary, `N² = 1`. -/
def foldPhase (n : Fin d → ℤ) : 𝕄 := diagonal fun p ↦ Complex.exp (-(π * I * n p))

theorem foldPhase_mul_self (n : Fin d → ℤ) : foldPhase n * foldPhase n = (1 : 𝕄) := by
  simp only [foldPhase, diagonal_mul_diagonal]
  rw [← diagonal_one]
  congr 1
  funext p
  rw [← Complex.exp_add, show -(π * I * (n p : ℂ)) + -(π * I * n p) = (-(n p) : ℤ) * (2 * π * I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I _

theorem star_foldPhase (n : Fin d → ℤ) : star (foldPhase n : 𝕄) = foldPhase n := by
  rw [Matrix.star_eq_conjTranspose, foldPhase, diagonal_conjTranspose]
  congr 1
  funext p
  simp only [Pi.star_apply, RCLike.star_def, ← Complex.exp_conj, map_neg, map_mul,
    Complex.conj_I, Complex.conj_ofReal, map_intCast]
  rw [show -(π * -I * (n p : ℂ)) = (n p : ℤ) * (2 * π * I) + -(π * I * n p) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

theorem foldPhase_comm_phaseDiag (n : Fin d → ℤ) (T : ℝ) (Λ : Fin d → ℝ) (Y : 𝕄) :
    foldPhase n * (phaseDiag T Λ * Y) = phaseDiag T Λ * (foldPhase n * Y) := by
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  simp only [foldPhase, phaseDiag, diagonal_mul_diagonal]
  congr 1
  funext p
  ring

/-- **Theorem `res`, the key display** (proof of Theorem `res`). With the fold phases
`e^{i(F(1)-H(1))/2} = A(1) N A(1)^†`, `e^{i(F(0)-H(0))/2} = N` (`N = e^{-iπ diag(n)}`, `F = H - 2πA diag(n)A^†`,
`A(0) = 1`), `X(1) = A(1)e^{-iTΛ(1)}Z(1)`, `X̃(1) = A(1)e^{-iT(Λ(1) - 2πn)}Z̃(1)` and `T ∈ ℕ`:
`‖A(1)NA(1)^† X̃(1) N - X(1)‖ ≤ ‖Z̃(1) - 1‖ + ‖Z(1) - 1‖`. -/
theorem res_key (T : ℕ) (A1 Z Zt X1 Xt1 : 𝕄) (hA1 : star A1 * A1 = 1) (Λ1 : Fin d → ℝ)
    (n : Fin d → ℤ) (hX1 : X1 = A1 * phaseDiag (T : ℝ) (fun p ↦ -Λ1 p) * Z)
    (hXt1 : Xt1 = A1 * phaseDiag (T : ℝ) (fun p ↦ -(Λ1 p - 2 * π * n p)) * Zt) :
    ‖A1 * foldPhase n * star A1 * Xt1 * foldPhase n - X1‖ ≤ ‖Zt - 1‖ + ‖Z - 1‖ := by
  rw [hXt1, phaseDiag_fold, hX1]
  set E := phaseDiag (T : ℝ) (fun p ↦ -Λ1 p) with hE
  set N := foldPhase n with hN
  have hNN : N * N = 1 := foldPhase_mul_self n
  have hNu : star N * N = 1 := by rw [hN, star_foldPhase, foldPhase_mul_self]
  have hEu : star E * E = 1 := by
    rw [hE, star_phaseDiag]
    simpa only [neg_neg] using phaseDiag_neg_mul (T : ℝ) (fun p ↦ -Λ1 p)
  have hrw : A1 * N * star A1 * (A1 * E * Zt) * N - A1 * E * Z =
      A1 * E * (N * (Zt - 1) * N + (1 - Z)) := by
    have hc : N * (E * (Zt * N)) = E * (N * (Zt * N)) := foldPhase_comm_phaseDiag n _ _ _
    calc A1 * N * star A1 * (A1 * E * Zt) * N - A1 * E * Z
        = A1 * (N * ((star A1 * A1) * (E * (Zt * N)))) - A1 * E * Z := by
          simp only [mul_assoc]
      _ = A1 * (E * (N * (Zt * N))) - A1 * E * Z := by rw [hA1, one_mul, hc]
      _ = A1 * E * (N * (Zt - 1) * N + (1 - Z)) := by
          rw [show N * (Zt - 1) * N + (1 - Z) = N * (Zt * N) - Z by
            rw [mul_sub, sub_mul, mul_one, hNN, ← mul_assoc]; abel]
          simp only [mul_sub, mul_assoc]
  rw [hrw]
  have hnA : ‖A1‖ ≤ 1 := norm_le_one_of_star_mul_self hA1
  have hnE : ‖E‖ ≤ 1 := norm_le_one_of_star_mul_self hEu
  have hnN : ‖N‖ ≤ 1 := norm_le_one_of_star_mul_self hNu
  calc ‖A1 * E * (N * (Zt - 1) * N + (1 - Z))‖
      ≤ ‖A1‖ * ‖E‖ * (‖N‖ * ‖Zt - 1‖ * ‖N‖ + ‖1 - Z‖) := by
        refine (norm_mul_le _ _).trans ?_
        refine mul_le_mul (norm_mul_le _ _) ((norm_add_le _ _).trans (add_le_add ?_ le_rfl))
          (norm_nonneg _) (by positivity)
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * 1 * (1 * ‖Zt - 1‖ * 1 + ‖Z - 1‖) := by
        rw [norm_sub_rev 1 Z]
        gcongr
    _ = ‖Zt - 1‖ + ‖Z - 1‖ := by ring

/-- **The fold phases are `A N A^†`:** for `Q = A diag(n) A^†` (`F = H - 2πQ`), `e^{i(F-H)/2} = e^{-iπQ} = A N A^†`. -/
theorem exp_fold_phase (A1 : 𝕄) (hA1 : star A1 * A1 = 1) (n : Fin d → ℤ) :
    NormedSpace.exp ((-(π * I)) • (A1 * diagonal (fun p ↦ (n p : ℂ)) * star A1)) =
      A1 * foldPhase n * star A1 := by
  letI : NormedAlgebra ℚ ℂ := NormedAlgebra.restrictScalars ℚ ℂ ℂ
  have hinv : A1⁻¹ = star A1 := Matrix.inv_eq_left_inv hA1
  have hU : IsUnit A1 := (Matrix.isUnit_iff_isUnit_det A1).mpr (Matrix.isUnit_det_of_left_inverse hA1)
  rw [← hinv, show (-(π * I)) • (A1 * diagonal (fun p ↦ (n p : ℂ)) * A1⁻¹) =
      A1 * diagonal ((-(π * I)) • fun p ↦ (n p : ℂ)) * A1⁻¹ by
    rw [diagonal_smul, Matrix.mul_smul, Matrix.smul_mul], Matrix.exp_conj _ _ hU, exp_diagonal,
    Pi.exp_def]
  congr 2
  simp only [foldPhase]
  congr 1
  funext p
  rw [← Complex.exp_eq_exp_ℂ]
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- `‖Y‖ = ‖𝒜‖`: the interaction-picture generator is a unitary conjugate of `𝒜` (resonance.tex:
`‖Y‖_{L¹} = ‖𝒜‖_{L¹}`). -/
theorem norm_interaction_Y (T : ℝ) (Λ : Fin d → ℝ) (A 𝒜 : 𝕄) (hA : star A * A = 1) :
    ‖phaseDiag T Λ * (star A * 𝒜 * A) * phaseDiag T (fun p ↦ -Λ p)‖ = ‖𝒜‖ := by
  have hAu : A ∈ unitary 𝕄 := Unitary.mem_iff.mpr ⟨hA, mul_eq_one_comm.mp hA⟩
  have hAsu : star A ∈ unitary 𝕄 := Unitary.star_mem hAu
  have hE : phaseDiag T Λ ∈ unitary 𝕄 := by
    have h1 : star (phaseDiag T Λ : 𝕄) * phaseDiag T Λ = 1 := by
      rw [star_phaseDiag, phaseDiag_neg_mul]
    exact Unitary.mem_iff.mpr ⟨h1, mul_eq_one_comm.mp h1⟩
  have hEi : phaseDiag T (fun p ↦ -Λ p) ∈ unitary 𝕄 := by
    rw [← star_phaseDiag]; exact Unitary.star_mem hE
  rw [CStarRing.norm_mul_mem_unitary _ hEi, CStarRing.norm_mem_unitary_mul _ hE,
    CStarRing.norm_mul_mem_unitary _ hAu, CStarRing.norm_mem_unitary_mul _ hAsu]

end RoundedClocksExt
