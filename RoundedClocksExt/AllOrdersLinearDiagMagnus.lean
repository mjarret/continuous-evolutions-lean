/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersMagnusNA
public import RoundedClocksExt.AllOrdersCommuting
public import RoundedClocksExt.AllOrdersLinearExplicit
public import RoundedClocksExt.AllOrdersLinearGauge

/-!
# Target G2: the diagonal of the corrections at any point, from the cell average with `κ(0) = 1`

The cell average `S(ad_H) Y = ∫_{−1/2}^{1/2} e^{iτH} Y e^{−iτH} dτ` acts as the identity on the commutant, and it is
symmetric for the trace pairing. Hence, for `X` commuting with `H`, `tr(X S(ad_H)^{-1} Y) = tr(X Y)`. With the Magnus
form of the corrections `Φ_n = −S(ad_H)^{-1} Ω_n|_{Φ_n = 0}` this gives the commutant (diagonal) part of every
correction at every point, with no flat point and no integral:

* `trace_mul_cellAvg`, `trace_mul_cellAvgInv`: `tr(X S(ad_H)^{±1} Y) = tr(X Y)` for `X` commuting with `H`;
* `PhiOn_commutant_magnus`: `tr(X Φ_{n+1}(s)) = −tr(X Ω_{n+1}(s)|_{Φ_{n+1} = 0})`;
* `PhiOn_diag_magnus`: in an eigenframe `U`, `(U†Φ_{n+1}U)_pp = −(U†Ω_{n+1}|_{Φ_{n+1}=0}U)_pp`.

Together with the linear transition step (`PhiOn_entry_eq_div`) this is an explicit rule for both parts of `Φ_n`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem trace_mul_conjH {H X : 𝕄} (h : Commute X H) (Y : 𝕄) (τ : ℝ) :
    (X * conjH H Y τ).trace = (X * Y).trace := by
  have h1 : Commute X (evol H (-τ)) := ((h.smul_right (-I)).smul_right (-τ)).exp_right
  unfold conjH
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1.eq, Matrix.mul_assoc (evol H (-τ)),
    Matrix.mul_assoc (evol H (-τ)), Matrix.trace_mul_comm (evol H (-τ)), Matrix.mul_assoc, ← evol_add,
    add_neg_cancel, evol_zero, Matrix.mul_one]

/-- **The cell average is the identity on the commutant, for the trace pairing.** -/
theorem trace_mul_cellAvg {H X : 𝕄} (h : Commute X H) (Y : 𝕄) : (X * cellAvg H Y).trace = (X * Y).trace := by
  let L : 𝕄 →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    (((Matrix.traceLinearMap (Fin d) ℂ ℂ).restrictScalars ℝ).comp (LinearMap.mulLeft ℝ X))
  have hL : ∀ M, L M = (X * M).trace := fun M ↦ rfl
  unfold cellAvg
  rw [← hL, ← ContinuousLinearMap.intervalIntegral_comp_comm L ((continuous_conjH H Y).intervalIntegrable _ _)]
  simp only [hL, trace_mul_conjH h, intervalIntegral.integral_const]
  norm_num

theorem trace_mul_cellAvgInv {H X : 𝕄} (hu : IsUnit (cellAvgL H)) (h : Commute X H) (Y : 𝕄) :
    (X * cellAvgInv H Y).trace = (X * Y).trace := by
  conv_rhs => rw [← cellAvgL_cellAvgInv hu Y, cellAvgL_apply]
  rw [trace_mul_cellAvg h]

/-- **The commutant part of every correction, from the Magnus coefficient.** Under non-aliasing at `s ∈ D`, for
every `X` commuting with `H(s)`: `tr(X Φ_{n+1}(s)) = −tr(X Ω_{n+1}(s)|_{Φ_{n+1}=0})`. -/
theorem PhiOn_commutant_magnus {D : Set ℝ} (H : ℝ → 𝕄) (hunit : ∀ s ∈ D, IsUnit (cellAvgL (H s))) (n : ℕ)
    {s : ℝ} (hs : s ∈ D) {X : 𝕄} (hX : Commute X (H s)) :
    (X * PhiOn D H (n + 1) s).trace = -(X * magnusOn D H (truncPhiOn D H (n + 1)) (n + 1) s).trace := by
  rw [PhiOn_succ, magnusOn_truncPhiOn_eq_of_isUnit H hunit n hs, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_smul, trace_mul_cellAvgInv (hunit s hs) hX]
  simp only [smul_eq_mul]
  ring

/-- **The diagonal of every correction in an eigenframe, from the Magnus coefficient.** `H(s) U = U diag(λ)` with
`U` unitary, non-aliasing on `D`: `(U†Φ_{n+1}(s)U)_pp = −(U†Ω_{n+1}(s)|_{Φ_{n+1}=0}U)_pp` for every `p` (no condition
on the spectrum). -/
theorem PhiOn_diag_magnus {D : Set ℝ} (H : ℝ → 𝕄) (hunit : ∀ s ∈ D, IsUnit (cellAvgL (H s))) (n : ℕ)
    {s : ℝ} (hs : s ∈ D) {U : 𝕄} (hU : star U * U = 1) (hU' : U * star U = 1) {lam : Fin d → ℝ}
    (hHU : H s * U = U * diagonal (fun p ↦ (lam p : ℂ))) (p : Fin d) :
    (star U * PhiOn D H (n + 1) s * U) p p =
      -(star U * magnusOn D H (truncPhiOn D H (n + 1)) (n + 1) s * U) p p := by
  set E : 𝕄 := diagonal (fun q ↦ if q = p then 1 else 0) with hE
  have hH : H s = U * diagonal (fun p ↦ (lam p : ℂ)) * star U := by
    rw [← hHU, Matrix.mul_assoc, hU', Matrix.mul_one]
  have hX : Commute (U * E * star U) (H s) := by
    show U * E * star U * H s = H s * (U * E * star U)
    rw [hH]
    have hc : E * diagonal (fun p ↦ (lam p : ℂ)) = diagonal (fun p ↦ (lam p : ℂ)) * E := by
      rw [hE, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1
      funext q
      ring
    calc U * E * star U * (U * diagonal (fun p ↦ (lam p : ℂ)) * star U)
        = U * (E * (star U * U) * diagonal (fun p ↦ (lam p : ℂ))) * star U := by simp only [Matrix.mul_assoc]
      _ = U * (diagonal (fun p ↦ (lam p : ℂ)) * (star U * U) * E) * star U := by
          rw [hU, Matrix.mul_one, Matrix.mul_one, hc]
      _ = U * diagonal (fun p ↦ (lam p : ℂ)) * star U * (U * E * star U) := by simp only [Matrix.mul_assoc]
  have htr : ∀ M : 𝕄, (U * E * star U * M).trace = (star U * M * U) p p := by
    intro M
    rw [show U * E * star U * M = U * (E * (star U * M)) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm, Matrix.mul_assoc E]
    simp only [Matrix.trace, Matrix.diag, diagonal_mul, hE, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Matrix.mul_assoc]
  have key := PhiOn_commutant_magnus H hunit n hs hX
  rw [htr, htr] at key
  exact key

/-- **Every entry of every correction, explicitly, at any point.** Smooth Hermitian non-aliased `H` on `ℝ`, an
eigenframe `H(s) = U diag(λ) U†` at `s` with `sin((λ_p − λ_q)/2) ≠ 0` for `p ≠ q` (simple spectrum). Then the
transition entries of `U†Φ_{n+1}(s)U` are those of the linear step divided by `2i sin((λ_p−λ_q)/2)`
(`PhiOn_entry_eq_div`) and the diagonal entries are minus those of the Magnus coefficient `Ω_{n+1}|_{Φ_{n+1}=0}`
(`PhiOn_diag_magnus`). No flat point, no integral. -/
theorem PhiOn_entry_explicit [NeZero d] {H : ℝ → 𝕄} (hH : ContDiff ℝ ∞ H) (hherm : ∀ s, (H s).IsHermitian)
    (hunit : ∀ s, IsUnit (cellAvgL (H s))) (n : ℕ) (s : ℝ) {U : 𝕄} {lam : Fin d → ℝ}
    (hUU : star U * U = 1) (hUU' : U * star U = 1) (hHU : H s = U * diagonal (fun i ↦ (lam i : ℂ)) * star U)
    (hsin : ∀ p q, p ≠ q → Real.sin ((lam p - lam q) / 2) ≠ 0) (p q : Fin d) :
    (star U * PhiOn univ H (n + 1) s * U) p q =
      if p = q then -(star U * magnusOn univ H (truncPhiOn univ H (n + 1)) (n + 1) s * U) p p
      else (star U * ((if n + 1 = 1 then cellAvg (H s) (deriv H s) else 0)
          - (conjH (H s) (vLow H (PhiOn univ H) (n + 1) s (1 / 2)) (1 / 2)
              - conjH (H s) (vLow H (PhiOn univ H) (n + 1) s (-1 / 2)) (-1 / 2))) * U) p q
        / (2 * I * (Real.sin ((lam p - lam q) / 2) : ℂ)) := by
  by_cases hpq : p = q
  · rw [if_pos hpq]
    subst hpq
    have hHU' : H s * U = U * diagonal (fun i ↦ (lam i : ℂ)) := by
      rw [hHU, Matrix.mul_assoc, hUU, Matrix.mul_one]
    exact PhiOn_diag_magnus H (fun s _ ↦ hunit s) n (mem_univ s) hUU hUU' hHU' p
  · rw [if_neg hpq]
    exact PhiOn_entry_eq_div hH hherm hunit (by omega) s hUU hUU' hHU (hsin p q hpq)

/-- **The linear recursion from any point, with explicit starting values.** The explicit linear recursion `genPhi`
(transition entries by the linear step, diagonal entries by one integral from `s₀`), started at `s₀` from the
numbers `a_{l,p} = −tr(P_p(s₀) Ω_l(s₀)|_{Φ_l=0})` given by the Magnus coefficient, equals the canonical corrections at
every order `n ≥ 1`. No flat point. -/
theorem genPhi_magnus_eq_PhiOn [NeZero d] {H : ℝ → 𝕄} (hH : ContDiff ℝ ∞ H) (hherm : ∀ s, (H s).IsHermitian)
    (hunit : ∀ s, IsUnit (cellAvgL (H s))) {U : ℝ → 𝕄} {lam : ℝ → Fin d → ℝ} (hU : ContDiff ℝ ∞ U)
    (hlam : ∀ p, ContDiff ℝ ∞ (fun s ↦ lam s p))
    (hUU : ∀ s, star (U s) * U s = 1) (hUU' : ∀ s, U s * star (U s) = 1)
    (hHU : ∀ s, H s = U s * diagonal (fun i ↦ (lam s i : ℂ)) * star (U s))
    (hsin : ∀ s p q, p ≠ q → Real.sin ((lam s p - lam s q) / 2) ≠ 0) (s₀ : ℝ) :
    ∀ n, 1 ≤ n → genPhi U lam H s₀ (fun l p ↦ if l = 0 then trace (frameProj U p s₀ * PhiOn univ H 0 s₀) else
        -trace (frameProj U p s₀ * magnusOn univ H (truncPhiOn univ H l) l s₀)) n = PhiOn univ H n := by
  have ha : (fun l p ↦ if l = 0 then trace (frameProj U p s₀ * PhiOn univ H 0 s₀) else
      -trace (frameProj U p s₀ * magnusOn univ H (truncPhiOn univ H l) l s₀)) =
      fun l p ↦ trace (frameProj U p s₀ * PhiOn univ H l s₀) := by
    funext l p
    rcases l with _ | l
    · rfl
    · rw [if_neg (by omega)]
      have hX : Commute (frameProj U p s₀) (H s₀) := by
        show frameProj U p s₀ * H s₀ = H s₀ * frameProj U p s₀
        rw [hHU s₀]
        exact frameProj_commute hUU p s₀ _
      exact (PhiOn_commutant_magnus H (fun s _ ↦ hunit s) l (mem_univ s₀) hX).symm
  rw [ha]
  exact genPhi_eq_PhiOn hH hherm hunit hU hlam hUU hUU' hHU hsin s₀

end RoundedClocksExt
