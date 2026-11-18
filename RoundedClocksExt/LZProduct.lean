/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersAliasedSelected
public import RoundedClocksExt.LZSplit
public import RoundedClocksExt.LZLimit

/-!
# The product's amplitude at an aliased crossing, from `H` (Theorem `lz` of lz.tex, second display)

`lz_split` and `lz_amplitude_limit` take the fold's rounded-clock error `R/T` as a hypothesis. Here it is supplied
from `H`: under the hypotheses of `aliased_reduction_selected` (spectral data of `H`, a selected aliased crossing,
the fold `H̃ = H − 2πk P_p` narrow on `[0, 1]`), the earlier paper's Theorem 4.4 for `H̃` gives `R = E_w(H̃)`, and

* `lz_product_amplitude`: `| |(A(1)^† V_H(T+1))_pq| − |Z̃(1)_pq| | ≤ E_w(H̃)/(T+1)`, with `Z̃` the fold's
  interaction-picture propagator (`Z̃(0) = 1`, `Z̃' = −Ỹ Z̃`);
* `lz_product_limit`: if moreover `|Z̃_T(1)_pq|` is within `C(2 + log T)/T` of `g/(|k|√(2π|v|T))` (the conclusion of
  `lz_chirp`), then `√T |(A(1)^† V_H(T))_pq| → g/(|k|√(2π|v|))`.

With `A(1)e_p = ψ_p(1)`, `e_q = ψ_q(0)`, the left side is `√T |⟨ψ_p(1), V_H(T) ψ_q(0)⟩|`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt.LZ

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

set_option maxHeartbeats 1600000 in
/-- **The product's transition amplitude is the fold's, up to `E_w(H̃)/(T+1)`** (lz.tex, second display of
Theorem `lz`, with the fold's rounded-clock error supplied by `aliased_reduction_selected`). Under the hypotheses of
`aliased_reduction_selected`, Kato's frame `A` (`A(0) = 1`, unitary, `P_r A = A E_rr`) satisfies: for every integer
`T + 1` and all evolutions `U` of `H(t/(T+1))`, `Ũ` of `H̃(t/(T+1))`, the fold's interaction-picture propagator `Z̃`
(`Z̃(0) = 1`, `Z̃' = −Ỹ Z̃`, `‖Z̃‖ ≤ 1`) has
`| |(A(1)^† V_H(T+1))_pq| − |Z̃(1)_pq| | ≤ E_w(H̃)/(T+1)` for all `p, q`. -/
theorem lz_product_amplitude [NeZero d] {P P' P'' : Fin d → ℝ → 𝕄} {H : ℝ → 𝕄}
    {lam lam' Λ : ℝ → Fin d → ℝ}
    (hPh : ∀ r s, (P r s).IsHermitian) (hPP : ∀ r r' s, P r s * P r' s = if r = r' then P r s else 0)
    (hsum : ∀ s, ∑ r, P r s = 1) (hP' : ∀ r s, HasDerivAt (P r) (P' r s) s)
    (hP'' : ∀ r s, HasDerivAt (P' r) (P'' r s) s) (hP''c : ∀ r, Continuous (P'' r))
    (hP0 : ∀ r, P r 0 = single r r 1)
    (hH : ∀ s, H s = ∑ r, ((lam s r : ℝ) : ℂ) • P r s)
    (hlam : ∀ r s, HasDerivAt (fun s ↦ lam s r) (lam' s r) s)
    (hΛ : ∀ r, ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun s ↦ Λ s r) (lam s r) s) (hΛ0 : ∀ r, Λ 0 r = 0)
    {p q : Fin d} (hpq : p ≠ q) {k : ℤ} {s0 : ℝ}
    (hcross : lam s0 p - lam s0 q = 2 * π * k)
    (hHt : ∀ s ∈ Icc (0 : ℝ) 1, (H s - ((2 * π * k : ℝ) : ℂ) • P p s).IsHermitian)
    {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) r r',
      |(hHt s hs).eigenvalues r - (hHt s hs).eigenvalues r'| ≤ w)
    {Fd : ℝ → 𝕄} {L : ℝ}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ H s - ((2 * π * k : ℝ) : ℂ) • P p s) (Fd s) (Icc 0 1) s)
    (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖Fd t - Fd s‖ ≤ L * |t - s|) :
    ∃ A : ℝ → 𝕄, A 0 = 1 ∧ (∀ s ∈ Icc (0:ℝ) 1, star (A s) * A s = 1) ∧
      (∀ s ∈ Icc (0:ℝ) 1, ∀ r, P r s * A s = A s * single r r 1) ∧
      ∀ T : ℕ, ∀ U Ut : ℝ → 𝕄, IsEvolution (fun t ↦ H (t / (T + 1 : ℕ))) U 0 (T + 1 : ℕ) →
        IsEvolution (fun t ↦ H (t / (T + 1 : ℕ)) - ((2 * π * k : ℝ) : ℂ) • P p (t / (T + 1 : ℕ))) Ut 0
          (T + 1 : ℕ) →
        ∃ Zt : ℝ → 𝕄, Zt 0 = 1 ∧
          (∀ s ∈ Icc (0:ℝ) 1, HasDerivAt Zt (-((phaseDiag ((T + 1 : ℕ) : ℝ) (aliasPhase Λ p k s) *
            (star (A s) * katoGen P P' s * A s) *
            phaseDiag ((T + 1 : ℕ) : ℝ) (fun r ↦ -aliasPhase Λ p k s r)) * Zt s)) s) ∧
          (∀ s ∈ Icc (0:ℝ) 1, ‖Zt s‖ ≤ 1) ∧
          ∀ a b : Fin d,
            |‖(star (A 1) * (evol (H 1) (1 / 2) * (unitProduct H (T + 1)).1 * evol (H 0) (-(1 / 2)))) a b‖ -
              ‖Zt 1 a b‖| ≤
              hamiltonianEnergy w L (fun s ↦ H s - ((2 * π * k : ℝ) : ℂ) • P p s) / (T + 1 : ℕ) := by
  obtain ⟨A, hA0, hAu, hPA, hE1, hE0, hrest⟩ := aliased_reduction_selected hPh hPP hsum hP' hP'' hP''c hP0 hH
    hlam hΛ hΛ0 hpq hcross hHt hw hwidth hd hlip
  refine ⟨A, hA0, hAu, hPA, fun T U Ut hU hUt ↦ ?_⟩
  obtain ⟨Z, Zt, hUZ, hZt0, hZtd, hZt1, -, hfirst, hsecond, -⟩ := hrest T U Ut hU hUt
  refine ⟨Zt, hZt0, hZtd, hZt1, fun a b ↦ ?_⟩
  have h1 : (1 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hA1 : star (A 1) * A 1 = 1 := hAu 1 h1
  have hAu1 : A 1 ∈ unitary 𝕄 := Unitary.mem_iff.mpr ⟨hA1, mul_eq_one_comm.mp hA1⟩
  rw [hE1, hE0] at hfirst hsecond
  set N : 𝕄 := foldPhase (aliasVec p k)
  set E : 𝕄 := phaseDiag ((T + 1 : ℕ) : ℝ) (fun r ↦ -Λ 1 r)
  set V := evol (H 1) (1 / 2) * (unitProduct H (T + 1)).1 * evol (H 0) (-(1 / 2))
  set X := A 1 * N * star (A 1) * Ut ((T + 1 : ℕ) : ℝ) * N
  -- `X = U + A E (N Z̃ N − Z) = A E (N Z̃ N)`
  have hX : X = A 1 * E * (N * Zt 1 * N) := by
    have h := congrArg (· + U ((T + 1 : ℕ) : ℝ)) hsecond
    simp only [sub_add_cancel] at h
    rw [h, hUZ, mul_sub, sub_add_cancel]
  have hdec : star (A 1) * V = star (A 1) * (V - X) + E * (N * Zt 1 * N) := by
    have hAX : star (A 1) * X = E * (N * Zt 1 * N) := by
      rw [hX, show star (A 1) * (A 1 * E * (N * Zt 1 * N)) = (star (A 1) * A 1) * E * (N * Zt 1 * N) by
        simp only [mul_assoc], hA1, one_mul]
    rw [mul_sub, hAX]; abel
  have hsmall : ‖(star (A 1) * (V - X)) a b‖ ≤
      hamiltonianEnergy w L (fun s ↦ H s - ((2 * π * k : ℝ) : ℂ) • P p s) / (T + 1 : ℕ) := by
    refine (norm_entry_le_l2 _ a b).trans ?_
    rw [CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hAu1)]; exact hfirst
  have hb : ‖(E * (N * Zt 1 * N)) a b‖ = ‖Zt 1 a b‖ := by
    simp only [E, N, phaseDiag, foldPhase, diagonal_mul, mul_diagonal, norm_mul, Complex.norm_exp]
    simp
  rw [hdec, Matrix.add_apply, ← hb]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [add_sub_cancel_right]; exact hsmall

/-- **Theorem `lz` of lz.tex, limit form, with the product's side supplied from `H`.** Given, for each integer
`T ≥ 1`, the frame `A_T(1)`, the product `V_T` and a matrix `Z̃_T(1)` with
`| |(A_T(1)^† V_T)_pq| − |Z̃_T(1)_pq| | ≤ R/T` (`lz_product_amplitude`, `R = E_w(H̃)`) and
`| |Z̃_T(1)_pq| − g/(|k|√(2π|v|T)) | ≤ C(2 + log T)/T` (`lz_chirp`), the product's amplitude satisfies
`√T |(A_T(1)^† V_T)_pq| → g/(|k|√(2π|v|))`. -/
theorem lz_product_limit {p q : Fin d} {g k v C R : ℝ} (A1 V Zt : ℕ → 𝕄)
    (hV : ∀ T : ℕ, 1 ≤ T → |‖(star (A1 T) * V T) p q‖ - ‖Zt T p q‖| ≤ R / T)
    (hZt : ∀ T : ℕ, 1 ≤ T →
      |‖Zt T p q‖ - g / (|k| * √(2 * π * |v| * T))| ≤ C * (2 + Real.log T) / T) :
    Tendsto (fun T : ℕ ↦ √(T : ℝ) * ‖(star (A1 T) * V T) p q‖) atTop
      (𝓝 (g / (|k| * √(2 * π * |v|)))) :=
  lz_amplitude_limit (fun _ ↦ 0) A1 V Zt (fun T hT ↦ by
    simpa [foldPhase, norm_foldPhase_apply] using hV T hT) hZt

end RoundedClocksExt.LZ
