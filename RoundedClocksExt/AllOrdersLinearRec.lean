/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersLinearExplicit
public import RoundedClocksExt.AllOrdersLinearDiag

/-!
# Target G2: the explicit linear recursion reproduces the canonical corrections at every order

linear-identity.tex, section "Explicit coefficients" (cor:explicitrec with the diagonal of cor:flatdiag).

Given a `C¹` unitary eigenframe `H(s) = U(s) diag(λ(s)) U(s)⋆` with `sin((λ_p − λ_q)/2) ≠ 0` for `p ≠ q`
(simple spectrum and non-aliasing) and a point `s₀` where `H` is flat, `explicitPhi` defines `Φ_1, Φ_2, …`
by a linear recursion: the order-`m` right side `R_m` of the linear identity (`linRhs`, built from `H` and the
already computed `Φ_1, …, Φ_{m−1}`) is written in the frame, its transition entries are divided by
`2i sin((λ_p − λ_q)/2)` (`explicitOff`), and the diagonal entries are
`∫_{s₀}^s [tr(P_p′ · explicitOff) − tr(P_p (σ_m(½) − σ_m(−½)))]`, `P_p = U e_p e_p⋆ U⋆` (`explicitDiag`).
`explicitPhi_eq_PhiOn`: for every `m ≥ 1` this recursion equals the canonical correction `PhiOn univ H m`.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Corrector

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The projector onto the `p`-th frame vector, `P_p(s) = U(s) e_p e_p⋆ U(s)⋆`. -/
def frameProj (U : ℝ → 𝕄) (p : Fin d) (s : ℝ) : 𝕄 :=
  U s * diagonal (fun i ↦ if i = p then (1 : ℂ) else 0) * star (U s)

/-- The right side of the order-`m` linear identity (`linear_identity_step`). -/
def linRhs (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (m : ℕ) (s : ℝ) : 𝕄 :=
  (if m = 1 then cellAvg (H s) (deriv H s) else 0)
    - (conjH (H s) (vLow H Φ m s (1 / 2)) (1 / 2) - conjH (H s) (vLow H Φ m s (-1 / 2)) (-1 / 2))

/-- The transition part: frame entries `p ≠ q` of `R_m` divided by `2i sin((λ_p − λ_q)/2)`, diagonal zero. -/
def explicitOff (U : ℝ → 𝕄) (lam : ℝ → Fin d → ℝ) (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (m : ℕ) (s : ℝ) : 𝕄 :=
  U s * Matrix.of (fun p q ↦ if p = q then 0 else
    (star (U s) * linRhs H Φ m s * U s) p q / (2 * I * (Real.sin ((lam s p - lam s q) / 2) : ℂ))) * star (U s)

/-- The diagonal (commutant) part, by integration from `s₀`. -/
def explicitDiag (U : ℝ → 𝕄) (lam : ℝ → Fin d → ℝ) (H : ℝ → 𝕄) (s₀ : ℝ) (Φ : ℕ → ℝ → 𝕄) (m : ℕ)
    (p : Fin d) (s : ℝ) : ℂ :=
  ∫ r in s₀..s, (trace (deriv (frameProj U p) r * explicitOff U lam H Φ m r)
    - trace (frameProj U p r * (vLow2 H Φ m r (1 / 2) - vLow2 H Φ m r (-1 / 2))))

/-- One step of the explicit recursion. -/
def explicitStep (U : ℝ → 𝕄) (lam : ℝ → Fin d → ℝ) (H : ℝ → 𝕄) (s₀ : ℝ) (Φ : ℕ → ℝ → 𝕄) (m : ℕ)
    (s : ℝ) : 𝕄 :=
  explicitOff U lam H Φ m s + U s * diagonal (fun p ↦ explicitDiag U lam H s₀ Φ m p s) * star (U s)

/-- **The explicit linear recursion** for the corrections: `Φ_m = explicitStep(Φ_1, …, Φ_{m−1})`. -/
def explicitPhi (U : ℝ → 𝕄) (lam : ℝ → Fin d → ℝ) (H : ℝ → 𝕄) (s₀ : ℝ) : ℕ → ℝ → 𝕄
  | m => explicitStep U lam H s₀ (fun l ↦ if l < m then explicitPhi U lam H s₀ l else 0) m

theorem explicitPhi_eq (U : ℝ → 𝕄) (lam : ℝ → Fin d → ℝ) (H : ℝ → 𝕄) (s₀ : ℝ) (m : ℕ) :
    explicitPhi U lam H s₀ m
      = explicitStep U lam H s₀ (fun l ↦ if l < m then explicitPhi U lam H s₀ l else 0) m := by
  rw [explicitPhi]

/-! ## The step only sees the lower corrections -/

theorem vLow_congr_low (H : ℝ → 𝕄) {Φ Ψ : ℕ → ℝ → 𝕄} {m : ℕ} (h : ∀ l, 1 ≤ l → l < m → Φ l = Ψ l) (s τ : ℝ) :
    vLow H Φ m s τ = vLow H Ψ m s τ := by
  unfold vLow
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_Icc] at hl
  rw [h l hl.1 (by omega)]

theorem vLow2_congr_low (H : ℝ → 𝕄) {Φ Ψ : ℕ → ℝ → 𝕄} {m : ℕ} (h : ∀ l, 1 ≤ l → l < m → Φ l = Ψ l) (s τ : ℝ) :
    vLow2 H Φ m s τ = vLow2 H Ψ m s τ := by
  unfold vLow2
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_Icc] at hl
  rw [h l hl.1 (by omega)]

theorem explicitStep_congr (U : ℝ → 𝕄) (lam : ℝ → Fin d → ℝ) (H : ℝ → 𝕄) (s₀ : ℝ) {Φ Ψ : ℕ → ℝ → 𝕄} {m : ℕ}
    (h : ∀ l, 1 ≤ l → l < m → Φ l = Ψ l) :
    explicitStep U lam H s₀ Φ m = explicitStep U lam H s₀ Ψ m := by
  have hR : linRhs H Φ m = linRhs H Ψ m := by
    funext s; unfold linRhs; rw [vLow_congr_low H h, vLow_congr_low H h]
  have hO : explicitOff U lam H Φ m = explicitOff U lam H Ψ m := by
    funext s; unfold explicitOff; rw [hR]
  have hV : ∀ r τ, vLow2 H Φ m r τ = vLow2 H Ψ m r τ := fun r τ ↦ vLow2_congr_low H h r τ
  funext s
  unfold explicitStep explicitDiag
  simp only [hO, hV]

/-! ## Frame algebra -/

theorem frameProj_commute {U : ℝ → 𝕄} (hUU : ∀ s, star (U s) * U s = 1) (p : Fin d) (s : ℝ) (v : Fin d → ℂ) :
    frameProj U p s * (U s * diagonal v * star (U s)) = (U s * diagonal v * star (U s)) * frameProj U p s := by
  unfold frameProj
  have e : ∀ a b : Fin d → ℂ, U s * diagonal a * star (U s) * (U s * diagonal b * star (U s))
      = U s * diagonal (a * b) * star (U s) := by
    intro a b
    rw [show U s * diagonal a * star (U s) * (U s * diagonal b * star (U s))
        = U s * diagonal a * (star (U s) * U s) * diagonal b * star (U s) by simp only [Matrix.mul_assoc],
      hUU s, Matrix.mul_one, Matrix.mul_assoc (U s) (diagonal a), diagonal_mul_diagonal]
    rfl
  rw [e, e, mul_comm]

theorem frameProj_idem {U : ℝ → 𝕄} (hUU : ∀ s, star (U s) * U s = 1) (p : Fin d) (s : ℝ) : frameProj U p s * frameProj U p s = frameProj U p s := by
  unfold frameProj
  rw [show U s * diagonal (fun i ↦ if i = p then (1 : ℂ) else 0) * star (U s)
        * (U s * diagonal (fun i ↦ if i = p then (1 : ℂ) else 0) * star (U s))
      = U s * diagonal (fun i ↦ if i = p then (1 : ℂ) else 0) * (star (U s) * U s)
        * diagonal (fun i ↦ if i = p then (1 : ℂ) else 0) * star (U s) by simp only [Matrix.mul_assoc],
    hUU s, Matrix.mul_one, Matrix.mul_assoc (U s) (diagonal _), diagonal_mul_diagonal]
  congr 3
  funext i
  split_ifs <;> simp

theorem trace_frameProj_mul {U : ℝ → 𝕄} (p : Fin d) (s : ℝ) (X : 𝕄) :
    trace (frameProj U p s * X) = (star (U s) * X * U s) p p := by
  unfold frameProj
  rw [show U s * diagonal (fun i ↦ if i = p then (1 : ℂ) else 0) * star (U s) * X
      = U s * (diagonal (fun i ↦ if i = p then (1 : ℂ) else 0) * (star (U s) * X)) by
        simp only [Matrix.mul_assoc], Matrix.trace_mul_comm, Matrix.mul_assoc]
  simp [Matrix.trace, Matrix.diagonal_mul, Matrix.mul_assoc]

/-- For a differentiable idempotent `P` and `Y` commuting with `P(r)`, `tr(P′(r) Y) = 0`. -/
theorem trace_deriv_idem_mul {P : ℝ → 𝕄} (hP : Differentiable ℝ P) (hidem : ∀ r, P r * P r = P r) (r : ℝ)
    {Y : 𝕄} (hY : P r * Y = Y * P r) : trace (deriv P r * Y) = 0 := by
  have h1 : HasDerivAt (fun r ↦ P r * P r) (deriv P r * P r + P r * deriv P r) r :=
    ((hP r).hasDerivAt.mul (hP r).hasDerivAt).congr_deriv (by rfl)
  have h2 : HasDerivAt (fun r ↦ P r * P r) (deriv P r) r := by
    simp only [hidem]; exact (hP r).hasDerivAt
  have hD : deriv P r = deriv P r * P r + P r * deriv P r := h2.unique h1
  set Q := deriv P r
  have hPQP : P r * Q * P r = 0 := by
    have : P r * Q * P r = P r * Q * P r + P r * Q * P r := by
      conv_lhs => rw [hD]
      simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, hidem]
      rw [Matrix.mul_assoc (P r * Q) (P r) (P r), hidem]
    have := congrArg (fun A ↦ A - P r * Q * P r) this
    simpa using this.symm
  have hPY : P r * Y = P r * Y * P r := by rw [Matrix.mul_assoc, ← hY, ← Matrix.mul_assoc, hidem]
  have hA : trace (Q * P r * Y) = 0 := by
    calc trace (Q * P r * Y) = trace ((Q * P r * Y) * P r) := by
          rw [show Q * P r * Y * P r = Q * (P r * Y * P r) by simp only [Matrix.mul_assoc], ← hPY, Matrix.mul_assoc]
      _ = trace (P r * Q * P r * Y) := by rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hPQP, Matrix.zero_mul, Matrix.trace_zero]
  have hB : trace (P r * Q * Y) = 0 := by
    have e : trace (P r * Q * Y) = trace (Q * Y * P r) := by rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    rw [e, Matrix.mul_assoc, ← hY, ← Matrix.mul_assoc, hA]
  rw [hD, Matrix.add_mul, Matrix.trace_add, hA, hB, add_zero]

/-! ## The main theorem -/

/-- Frame decomposition of the canonical correction: off-diagonal frame entries are explicit. -/
theorem PhiOn_frame_decomp [NeZero d] {H : ℝ → 𝕄} (hH : ContDiff ℝ ∞ H) (hherm : ∀ s, (H s).IsHermitian)
    (hunit : ∀ s, IsUnit (cellAvgL (H s))) {U : ℝ → 𝕄} {lam : ℝ → Fin d → ℝ}
    (hUU : ∀ s, star (U s) * U s = 1) (hUU' : ∀ s, U s * star (U s) = 1)
    (hHU : ∀ s, H s = U s * diagonal (fun i ↦ (lam s i : ℂ)) * star (U s))
    (hsin : ∀ s p q, p ≠ q → Real.sin ((lam s p - lam s q) / 2) ≠ 0) {m : ℕ} (hm : 1 ≤ m) (s : ℝ) :
    PhiOn univ H m s = explicitOff U lam H (PhiOn univ H) m s
      + U s * diagonal (fun p ↦ (star (U s) * PhiOn univ H m s * U s) p p) * star (U s) := by
  have hM : star (U s) * PhiOn univ H m s * U s
      = Matrix.of (fun p q ↦ if p = q then 0 else
          (star (U s) * linRhs H (PhiOn univ H) m s * U s) p q / (2 * I * (Real.sin ((lam s p - lam s q) / 2) : ℂ)))
        + diagonal (fun p ↦ (star (U s) * PhiOn univ H m s * U s) p p) := by
    ext p q
    by_cases hpq : p = q
    · subst hpq; simp
    · simp only [Matrix.add_apply, Matrix.of_apply, if_neg hpq, diagonal_apply_ne _ hpq, add_zero]
      exact PhiOn_entry_eq_div hH hherm hunit hm s (hUU s) (hUU' s) (hHU s) (hsin s p q hpq)
  have e : PhiOn univ H m s = U s * (star (U s) * PhiOn univ H m s * U s) * star (U s) := by
    simp only [← Matrix.mul_assoc, hUU' s, Matrix.one_mul]
    rw [Matrix.mul_assoc, hUU' s, Matrix.mul_one]
  conv_lhs => rw [e, hM]
  rw [Matrix.mul_add, Matrix.add_mul]
  rfl

/-- **The explicit linear recursion equals the canonical corrections at every order.** For `C^∞` Hermitian
`H` with `IsUnit (cellAvgL (H s))` (non-aliasing) at every `s`, a `C¹` unitary eigenframe
`H(s) = U(s) diag(λ(s)) U(s)⋆` with `sin((λ_p(s) − λ_q(s))/2) ≠ 0` for `p ≠ q`, and a point `s₀` where every
derivative of positive order of `H` vanishes: `explicitPhi U λ H s₀ m = PhiOn univ H m` for every `m ≥ 1`. -/
theorem explicitPhi_eq_PhiOn [NeZero d] {H : ℝ → 𝕄} (hH : ContDiff ℝ ∞ H) (hherm : ∀ s, (H s).IsHermitian)
    (hunit : ∀ s, IsUnit (cellAvgL (H s))) {U : ℝ → 𝕄} {lam : ℝ → Fin d → ℝ} (hUc : ContDiff ℝ 1 U)
    (hUU : ∀ s, star (U s) * U s = 1) (hUU' : ∀ s, U s * star (U s) = 1)
    (hHU : ∀ s, H s = U s * diagonal (fun i ↦ (lam s i : ℂ)) * star (U s))
    (hsin : ∀ s p q, p ≠ q → Real.sin ((lam s p - lam s q) / 2) ≠ 0)
    {s₀ : ℝ} (hflat : ∀ k, 1 ≤ k → iteratedDeriv k H s₀ = 0) :
    ∀ m, 1 ≤ m → explicitPhi U lam H s₀ m = PhiOn univ H m := by
  have hPc : ∀ p, ContDiff ℝ 1 (frameProj U p) := by
    intro p
    have hs : ContDiff ℝ 1 (fun s ↦ star (U s)) :=
      ((starL' ℝ : 𝕄 ≃L[ℝ] 𝕄) : 𝕄 →L[ℝ] 𝕄).contDiff.comp hUc
    exact (hUc.mul contDiff_const).mul hs
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm
  rw [explicitPhi_eq, explicitStep_congr U lam H s₀ (Ψ := PhiOn univ H) (fun l hl hlm ↦ by
    simp only [if_pos hlm]; exact ih l hlm hl)]
  funext s
  have hd : ∀ p, explicitDiag U lam H s₀ (PhiOn univ H) m p s = (star (U s) * PhiOn univ H m s * U s) p p := by
    intro p
    rw [← trace_frameProj_mul p s]
    rw [PhiOn_commutant_integral hH hherm hunit hm (hPc p) (fun r ↦ by
      rw [hHU r]; exact frameProj_commute hUU p r _) hflat s]
    unfold explicitDiag
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    congr 1
    rw [PhiOn_frame_decomp hH hherm hunit hUU hUU' hHU hsin hm r, Matrix.mul_add, Matrix.trace_add,
      trace_deriv_idem_mul ((hPc p).differentiable one_ne_zero) (frameProj_idem hUU p) r
        (frameProj_commute hUU p r _), add_zero]
  show explicitOff U lam H (PhiOn univ H) m s
      + U s * diagonal (fun p ↦ explicitDiag U lam H s₀ (PhiOn univ H) m p s) * star (U s) = _
  rw [show (fun p ↦ explicitDiag U lam H s₀ (PhiOn univ H) m p s)
      = fun p ↦ (star (U s) * PhiOn univ H m s * U s) p p from funext hd]
  exact (PhiOn_frame_decomp hH hherm hunit hUU hUU' hHU hsin hm s).symm

end RoundedClocksExt
