/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersAliasedLocal
public import RoundedClocksExt.AllOrdersResAliased

/-!
# The aliased-crossing reduction at a selected crossing, assembled (item (9b), owner 14:11)

Owner's statement: near an aliased zero `s₀` of `λ_p − λ_q − 2πk` (`k ≠ 0`), `H̃ = H − 2πk P_p` has the same
eigenprojections and `e^{-iH̃} = e^{-iH}`; `V − U_H = (V − U_{H̃}) + (U_{H̃} − U_H)`, the first `O(1/T)` by the
first-order theorem for `H̃` (width `< 2π` on the window), the second a true-crossing problem whose first-order
amplitude is the oscillatory integral `∫ ⟨p|dP q⟩ e^{iT∫(λ̃_p − λ̃_q)} ds`.

`aliased_reduction_selected` composes, for the CONSTRUCTED `H̃` (`aliased_shift`), on the window `[0, 1]` (any clock
segment between integer steps is the clock of the rescaled Hamiltonian, so `[0, 1]` stands for the window around
`s₀`):

* the fold endpoint phases `e^{-iπkP_p(1)} = A(1) N A(1)^†`, `e^{-iπkP_p(0)} = N` (`N = e^{-iπ diag(n)}`,
  `n = k e_p`), which make `V_H(T) = e^{-iπkP_p(1)} V_{H̃}(T) e^{-iπkP_p(0)}` (`roundedClock_fold`);
* the first term, from the earlier paper's Theorem 4.4 (`UnitaryProducts.PaperProof.thm_jumps`, cited) for the
  UNCORRECTED shifted evolution `Ũ` of `H̃(t/T)`: `‖V_H(T) − e^{-iπkP_p(1)} Ũ(T) e^{-iπkP_p(0)}‖ ≤ E_w(H̃)/T`;
* the second term, in Kato's frame `A` common to `H` and `H̃` (`aliased_residual`):
  `e^{-iπkP_p(1)} Ũ(T) e^{-iπkP_p(0)} − U_H(T) = A(1) e^{-iTΛ(1)} (N Z̃(1) N − Z(1))`, with `Z̃` the
  interaction-picture propagator of the true crossing and its first-order (Dyson) amplitude `∫₀¹ Ỹ`;
* hence `‖V_H(T) − U_H(T)‖ ≤ E_w(H̃)/T + ‖N Z̃(1) N − Z(1)‖`.

`aliased_reduction_isolated` isolates the two-level subsystem: if every pair of `λ` and every pair of `λ̃` other than
the selected `{p, q}` keeps a gap `≥ Γ`, then `‖V_H(T) − U_H(T)‖ ≤ C/T + oscTerm_{pq}(λ̃) + oscTerm_{qp}(λ̃)` (Lemma
`osc` for the crossing pair alone; `C` independent of `T`).

`roundedClock_window` / `roundedClock_window_comparison` localize: the clock of `H` with `N` steps is
`L · V_{H_w}(M) · R` for the window Hamiltonian `H_w(u) = H((j₀ + Mu)/N)` and unitary outer parts `L`, `R`, so a
window estimate is a full-clock estimate; `aliased_reduction_local` is the isolated reduction for the window
Hamiltonian, still with its spectral data given on all of `ℝ`. The version with every hypothesis on the window only
(data constructed from `H ∈ C²` with simple spectrum on the window) is `aliased_reduction_window`
(AllOrdersAliasedIcc.lean).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The alias vector `n = k e_p`. -/
def aliasVec (p : Fin d) (k : ℤ) : Fin d → ℤ := fun r ↦ if r = p then k else 0

theorem diagonal_aliasVec (p : Fin d) (k : ℤ) :
    diagonal (fun r ↦ ((aliasVec p k r : ℤ) : ℂ)) = (k : ℂ) • (single p p 1 : 𝕄) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = p
    · subst hi; simp [aliasVec]
    · simp [aliasVec, hi, Ne.symm hi]
  · rw [diagonal_apply_ne _ hij, Matrix.smul_apply, Matrix.single_apply]
    split_ifs with h
    · exact absurd (h.1.symm.trans h.2) hij
    · simp

set_option maxHeartbeats 1600000 in
/-- **The aliased-crossing reduction at a selected crossing (item (9b)), assembled.** Spectral data as in Theorem
`res`: `H = Σ_r λ_r P_r` with `C²` projections, `P_r(0) = E_rr`, `Λ' = λ`, `Λ(0) = 0`. Select `p ≠ q`, `k ≠ 0` and an
aliased crossing `s₀ ∈ [0, 1]`, `λ_p(s₀) − λ_q(s₀) = 2πk` (the paper's `k ≠ 0` and `s₀ ∈ [0, 1]` are not needed
and are dropped), and let `H̃ = H − 2πk P_p` (constructed, `aliased_shift`:
same projections, `e^{-iH̃} = e^{-iH}`, `λ̃_p(s₀) = λ̃_q(s₀)`). Narrow-fold hypothesis on the window: `H̃` has width
`≤ w < 2π` and `H̃'` is `L`-Lipschitz on `[0, 1]`. Then Kato's frame `A` of `H` (`A(0) = 1`, `P_r A = A E_rr`) is
also the frame of `H̃`, and for every integer `T + 1` and all evolutions `U_H` of `H(t/(T+1))`, `Ũ` of
`H̃(t/(T+1))`:
* the fold endpoint phases are `e^{-iπkP_p(1)} = A(1) N A(1)^†` and `e^{-iπkP_p(0)} = N`, `N = foldPhase (k e_p)`;
* (first term) `‖V_H(T+1) − e^{-iπkP_p(1)} Ũ(T+1) e^{-iπkP_p(0)}‖ ≤ E_w(H̃)/(T+1)`;
* (second term) `e^{-iπkP_p(1)} Ũ(T+1) e^{-iπkP_p(0)} − U_H(T+1) = A(1) e^{-i(T+1)Λ(1)} (N Z̃(1) N − Z(1))`, where
  `U_H(T+1) = A(1) e^{-i(T+1)Λ(1)} Z(1)` and `Z̃` is the true-crossing interaction-picture propagator
  (`Z̃' = −Ỹ Z̃`, `Z̃(0) = 1`, `‖Z̃‖ ≤ 1`, `Ỹ = e^{i(T+1)Λ̃} A^†𝒜A e^{-i(T+1)Λ̃}`, `Λ̃ = aliasPhase`) with first-order
  amplitude `‖Z̃(1) − 1 + ∫₀¹ Ỹ‖ ≤ (∫₀¹ ‖Ỹ‖)²`;
* hence `‖V_H(T+1) − U_H(T+1)‖ ≤ E_w(H̃)/(T+1) + ‖N Z̃(1) N − Z(1)‖`. -/
theorem aliased_reduction_selected [NeZero d] {P P' P'' : Fin d → ℝ → 𝕄} {H : ℝ → 𝕄}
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
      NormedSpace.exp ((-(π * I)) • ((k : ℂ) • P p 1)) = A 1 * foldPhase (aliasVec p k) * star (A 1) ∧
      NormedSpace.exp ((-(π * I)) • ((k : ℂ) • P p 0)) = foldPhase (aliasVec p k) ∧
      ∀ T : ℕ, ∀ U Ut : ℝ → 𝕄, IsEvolution (fun t ↦ H (t / (T + 1 : ℕ))) U 0 (T + 1 : ℕ) →
        IsEvolution (fun t ↦ H (t / (T + 1 : ℕ)) - ((2 * π * k : ℝ) : ℂ) • P p (t / (T + 1 : ℕ))) Ut 0
          (T + 1 : ℕ) →
        ∃ Z Zt : ℝ → 𝕄, U ((T + 1 : ℕ) : ℝ) = A 1 * phaseDiag ((T + 1 : ℕ) : ℝ) (fun r ↦ -Λ 1 r) * Z 1 ∧
          Zt 0 = 1 ∧
          (∀ s ∈ Icc (0:ℝ) 1, HasDerivAt Zt (-((phaseDiag ((T + 1 : ℕ) : ℝ) (aliasPhase Λ p k s) *
            (star (A s) * katoGen P P' s * A s) *
            phaseDiag ((T + 1 : ℕ) : ℝ) (fun r ↦ -aliasPhase Λ p k s r)) * Zt s)) s) ∧
          (∀ s ∈ Icc (0:ℝ) 1, ‖Zt s‖ ≤ 1) ∧
          ‖Zt 1 - 1 + ∫ s in (0:ℝ)..1, phaseDiag ((T + 1 : ℕ) : ℝ) (aliasPhase Λ p k s) *
            (star (A s) * katoGen P P' s * A s) *
              phaseDiag ((T + 1 : ℕ) : ℝ) (fun r ↦ -aliasPhase Λ p k s r)‖ ≤
            (∫ s in (0:ℝ)..1, ‖phaseDiag ((T + 1 : ℕ) : ℝ) (aliasPhase Λ p k s) *
              (star (A s) * katoGen P P' s * A s) *
                phaseDiag ((T + 1 : ℕ) : ℝ) (fun r ↦ -aliasPhase Λ p k s r)‖) ^ 2 ∧
          ‖evol (H 1) (1 / 2) * (unitProduct H (T + 1)).1 * evol (H 0) (-(1 / 2)) -
            NormedSpace.exp ((-(π * I)) • ((k : ℂ) • P p 1)) * Ut ((T + 1 : ℕ) : ℝ) *
              NormedSpace.exp ((-(π * I)) • ((k : ℂ) • P p 0))‖ ≤
            hamiltonianEnergy w L (fun s ↦ H s - ((2 * π * k : ℝ) : ℂ) • P p s) / (T + 1 : ℕ) ∧
          NormedSpace.exp ((-(π * I)) • ((k : ℂ) • P p 1)) * Ut ((T + 1 : ℕ) : ℝ) *
              NormedSpace.exp ((-(π * I)) • ((k : ℂ) • P p 0)) - U ((T + 1 : ℕ) : ℝ) =
            A 1 * phaseDiag ((T + 1 : ℕ) : ℝ) (fun r ↦ -Λ 1 r) *
              (foldPhase (aliasVec p k) * Zt 1 * foldPhase (aliasVec p k) - Z 1) ∧
          ‖evol (H 1) (1 / 2) * (unitProduct H (T + 1)).1 * evol (H 0) (-(1 / 2)) -
            U ((T + 1 : ℕ) : ℝ)‖ ≤
            hamiltonianEnergy w L (fun s ↦ H s - ((2 * π * k : ℝ) : ℂ) • P p s) / (T + 1 : ℕ) +
              ‖foldPhase (aliasVec p k) * Zt 1 * foldPhase (aliasVec p k) - Z 1‖ := by
  obtain ⟨A, hA0, -, hAu, hPA, hres⟩ :=
    aliased_residual hPh hPP hsum hP' hP'' hP''c hP0 hH hlam hΛ hΛ0 p k
  have h0 : (0 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set n := aliasVec p k with hn
  set N : 𝕄 := foldPhase n with hN
  set Ht : ℝ → 𝕄 := fun s ↦ H s - ((2 * π * k : ℝ) : ℂ) • P p s with hHtdef
  set Q : ℝ → 𝕄 := fun s ↦ (k : ℂ) • P p s with hQdef
  have hsh := fun s ↦ aliased_shift hPh hPP hH hpq k hcross s
  have hA1 : star (A 1) * A 1 = 1 := hAu 1 h1
  have hA1' : A 1 * star (A 1) = 1 := mul_eq_one_comm.mp hA1
  have hdiag : diagonal (fun r ↦ ((n r : ℤ) : ℂ)) = (k : ℂ) • (single p p 1 : 𝕄) := diagonal_aliasVec p k
  have hQ1 : Q 1 = A 1 * diagonal (fun r ↦ ((n r : ℤ) : ℂ)) * star (A 1) := by
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, ← hPA 1 h1 p, Matrix.mul_assoc, hA1', Matrix.mul_one]
  have hQ0 : Q 0 = diagonal (fun r ↦ ((n r : ℤ) : ℂ)) := by
    rw [hdiag]; simp only [hQdef, hP0]
  have hE1 : NormedSpace.exp ((-(π * I)) • Q 1) = A 1 * N * star (A 1) := by
    rw [hQ1, exp_fold_phase (A 1) hA1 n]
  have hE0 : NormedSpace.exp ((-(π * I)) • Q 0) = N := by
    have h := exp_fold_phase (1 : 𝕄) (by simp) n
    simp only [one_mul, star_one, mul_one] at h
    rw [hQ0, h]
  refine ⟨A, hA0, hAu, hPA, hE1, hE0, fun T U Ut hU hUt ↦ ?_⟩
  have hTpos : 0 < T + 1 := Nat.succ_pos T
  have hT' : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := by exact_mod_cast hTpos
  obtain ⟨Z, Zt, hUZ, hUtZ, hZt0, hZtd, hZt1, hdy⟩ := hres (T + 1) hTpos U Ut hU hUt
  -- the first term: the earlier paper's Theorem 4.4 for the uncorrected `H̃`
  have hHtg : ∀ s, (Ht s).IsHermitian := fun s ↦ (hsh s).2.1
  have hs : ∀ t, UnitStepsProse.sample (T + 1) (t / (T + 1 : ℕ)) =
      (UnitStepsProse.clock t : ℝ) / (T + 1 : ℕ) := by
    intro t
    simp only [UnitStepsProse.sample, show ((T + 1 : ℕ) : ℝ) * (t / (T + 1 : ℕ)) = t by field_simp]
  have hreg : IsRegulated (fun t ↦ Ht (UnitStepsProse.sample (T + 1) (t / (T + 1 : ℕ)))) 0 (T + 1 : ℕ) := by
    simpa only [hs, UnitStepsProse.clock] using rounded_hamiltonian_regulated Ht (T + 1)
  obtain ⟨V, hV, -⟩ := (regulated_evolution_rounded (d := d)).1 _ _ hT' (fun t _ ↦ hHtg _) hreg
  have hwidth' : ∀ j : ℕ, ∀ hj : j ≤ T + 1, ∀ r r',
      |(hHt _ (walkCubic_sample hj)).eigenvalues r - (hHt _ (walkCubic_sample hj)).eigenvalues r'| ≤ w :=
    fun j hj r r' ↦ hwidth _ (walkCubic_sample hj) r r'
  have hj := thm_jumps (T := T + 1) hTpos Ht Fd Ut V hHt hd hlip hw hwidth' hUt hV
  rw [rounded_evol_eq_product hHt (T + 1) (by omega) hV] at hj
  have hfold := roundedClock_fold (H := H) (F := Ht) (Q := Q) (fun s _ ↦ (hsh s).2.2.2.1)
    (fun s _ ↦ ((hsh s).2.2.1 p).smul_right _)
    (fun s _ ↦ exp_two_pi_int_smul_proj (P := P p s) (by rw [hPP]; simp) k) T
  rw [hE1, hE0] at hfold
  have hNu : star N * N = 1 := by rw [hN, star_foldPhase, foldPhase_mul_self]
  have hnN : ‖N‖ ≤ 1 := norm_le_one_of_star_mul_self hNu
  have hnA : ‖A 1‖ ≤ 1 := norm_le_one_of_star_mul_self hA1
  have hnP : ‖A 1 * N * star (A 1)‖ ≤ 1 := by
    calc ‖A 1 * N * star (A 1)‖ ≤ ‖A 1‖ * ‖N‖ * ‖star (A 1)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * 1 * 1 := by rw [norm_star]; gcongr
      _ = 1 := by ring
  set VF := evol (Ht 1) (1 / 2) * (unitProduct Ht (T + 1)).1 * evol (Ht 0) (-(1 / 2)) with hVF
  have hfirst : ‖evol (H 1) (1 / 2) * (unitProduct H (T + 1)).1 * evol (H 0) (-(1 / 2)) -
      A 1 * N * star (A 1) * Ut ((T + 1 : ℕ) : ℝ) * N‖ ≤
      hamiltonianEnergy w L Ht / (T + 1 : ℕ) := by
    rw [hfold]
    have e : A 1 * N * star (A 1) * VF * N - A 1 * N * star (A 1) * Ut ((T + 1 : ℕ) : ℝ) * N =
        A 1 * N * star (A 1) * (VF - Ut ((T + 1 : ℕ) : ℝ)) * N := by
      simp only [mul_sub, sub_mul]
    rw [e]
    calc ‖A 1 * N * star (A 1) * (VF - Ut ((T + 1 : ℕ) : ℝ)) * N‖
        ≤ ‖A 1 * N * star (A 1)‖ * ‖VF - Ut ((T + 1 : ℕ) : ℝ)‖ * ‖N‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖VF - Ut ((T + 1 : ℕ) : ℝ)‖ * 1 := by gcongr
      _ = ‖VF - Ut ((T + 1 : ℕ) : ℝ)‖ := by ring
      _ ≤ _ := hj
  -- the second term: the residual in Kato's frame
  set E : 𝕄 := phaseDiag ((T + 1 : ℕ) : ℝ) (fun r ↦ -Λ 1 r) with hE
  have hEu : star E * E = 1 := by
    rw [hE, star_phaseDiag]
    simpa only [neg_neg] using phaseDiag_neg_mul ((T + 1 : ℕ) : ℝ) (fun r ↦ -Λ 1 r)
  have hnE : ‖E‖ ≤ 1 := norm_le_one_of_star_mul_self hEu
  have hsecond : A 1 * N * star (A 1) * Ut ((T + 1 : ℕ) : ℝ) * N - U ((T + 1 : ℕ) : ℝ) =
      A 1 * E * (N * Zt 1 * N - Z 1) := by
    rw [hUtZ, hUZ]
    have hc : N * (E * (Zt 1 * N)) = E * (N * (Zt 1 * N)) := foldPhase_comm_phaseDiag n _ _ _
    calc A 1 * N * star (A 1) * (A 1 * E * Zt 1) * N - A 1 * E * Z 1
        = A 1 * (N * ((star (A 1) * A 1) * (E * (Zt 1 * N)))) - A 1 * E * Z 1 := by
          simp only [mul_assoc]
      _ = A 1 * (E * (N * (Zt 1 * N))) - A 1 * E * Z 1 := by rw [hA1, one_mul, hc]
      _ = A 1 * E * (N * Zt 1 * N - Z 1) := by simp only [mul_sub, mul_assoc]
  have hE1' : NormedSpace.exp ((-(π * I)) • ((k : ℂ) • P p 1)) = A 1 * N * star (A 1) := hE1
  have hE0' : NormedSpace.exp ((-(π * I)) • ((k : ℂ) • P p 0)) = N := hE0
  rw [hE1', hE0']
  refine ⟨Z, Zt, hUZ, hZt0, hZtd, hZt1, hdy, hfirst, hsecond, ?_⟩
  calc ‖evol (H 1) (1 / 2) * (unitProduct H (T + 1)).1 * evol (H 0) (-(1 / 2)) - U ((T + 1 : ℕ) : ℝ)‖
      ≤ ‖evol (H 1) (1 / 2) * (unitProduct H (T + 1)).1 * evol (H 0) (-(1 / 2)) -
          A 1 * N * star (A 1) * Ut ((T + 1 : ℕ) : ℝ) * N‖ +
        ‖A 1 * N * star (A 1) * Ut ((T + 1 : ℕ) : ℝ) * N - U ((T + 1 : ℕ) : ℝ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ hamiltonianEnergy w L Ht / (T + 1 : ℕ) + ‖N * Zt 1 * N - Z 1‖ := by
        refine add_le_add hfirst ?_
        rw [hsecond]
        calc ‖A 1 * E * (N * Zt 1 * N - Z 1)‖ ≤ ‖A 1‖ * ‖E‖ * ‖N * Zt 1 * N - Z 1‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ 1 * 1 * ‖N * Zt 1 * N - Z 1‖ := by gcongr
          _ = ‖N * Zt 1 * N - Z 1‖ := by ring

/-- The selected crossing pair `{p, q}` (either orientation). -/
def IsCrossPair (p q r r' : Fin d) : Prop := (r = p ∧ r' = q) ∨ (r = q ∧ r' = p)

instance (p q r r' : Fin d) : Decidable (IsCrossPair p q r r') := by
  unfold IsCrossPair; infer_instance

/-- Lemma `osc`'s partition data for ONE pair `(p, q)` of gaps `f = λ̃_p − λ̃_q`: `0 = x₀ ≤ ⋯ ≤ x_M = 1`, and on the
good cells `|f| ≥ δ > 0`. -/
def PairPartition (lt : ℝ → Fin d → ℝ) (p q : Fin d) (δ : ℝ) (M : ℕ) (x : ℕ → ℝ) (good : Finset ℕ) : Prop :=
  0 < δ ∧ x 0 = 0 ∧ x M = 1 ∧ (∀ i < M, x i ≤ x (i + 1)) ∧
    ∀ i ∈ good, ∀ s ∈ Icc (x i) (x (i + 1)), δ ≤ |lt s p - lt s q|

theorem sum_crossPair {p q : Fin d} (f : Fin d → Fin d → ℝ) (hpq : p ≠ q) :
    (∑ r, ∑ r', if IsCrossPair p q r r' then f r r' else 0) = f p q + f q p := by
  have hrow : ∀ r, (∑ r', if IsCrossPair p q r r' then f r r' else 0) =
      (if r = p then f p q else 0) + (if r = q then f q p else 0) := by
    intro r
    by_cases hrp : r = p
    · subst hrp
      rw [Finset.sum_eq_single q]
      · simp [IsCrossPair, Ne.symm hpq, hpq]
      · intro b _ hb
        simp [IsCrossPair, hb, hpq]
      · simp
    · by_cases hrq : r = q
      · subst hrq
        rw [Finset.sum_eq_single p]
        · simp [IsCrossPair, hpq, Ne.symm hpq]
        · intro b _ hb
          simp [IsCrossPair, hb, Ne.symm hpq]
        · simp
      · simp [IsCrossPair, hrp, hrq]
  rw [Finset.sum_congr rfl fun r _ ↦ hrow r, Finset.sum_add_distrib]
  simp

/-- **The aliased-crossing reduction with the two-level subsystem isolated (item (9b)).** Spectral data as in
`aliased_reduction_selected` (`H = Σ_r λ_r P_r`, `C²` projections, `P_r(0) = E_rr`, `λ'` continuous, `Λ' = λ`,
`Λ(0) = 0`), a selected aliased crossing `λ_p(s₀) − λ_q(s₀) = 2πk` (the paper's `k ≠ 0`, `s₀ ∈ [0, 1]` are not needed and are
dropped), and the constructed `H̃ = H − 2πk P_p`
(eigenvalues `λ̃ = λ − 2πn`, `n = k e_p`) a narrow fold on the window (width `≤ w < 2π`, `H̃'` `L`-Lipschitz).
Isolation: every pair of `λ` keeps a gap `≥ Γ > 0` (`H` itself does not cross on the window) and every pair of `λ̃`
other than the selected `{p, q}` keeps a gap `≥ Γ`. Then Kato's frame `A` (common to `H` and `H̃`) is fixed, and for
every bound `Aα ≥ ‖(A^†𝒜A)_{rr'}‖_∞`, every integer `T + 1`, every partition data of Lemma `osc` for the single
crossing pair `λ̃_p − λ̃_q`, and every evolution `U_H` of `H(t/(T+1))`:
`‖V_H(T+1) − U_H(T+1)‖ ≤ C/(T+1) + oscTerm_{pq}(λ̃) + oscTerm_{qp}(λ̃)`, with
`C = E_w(H̃) + Σ_{r≠r'} gapConst_{rr'}(λ) + Σ_{r≠r', {r,r'}≠{p,q}} gapConst_{rr'}(λ̃)` independent of `T` and of the
partition: only the two-level true crossing `(p, q)` of `H̃` carries a term that is not `O(1/T)`. -/
theorem aliased_reduction_isolated [NeZero d] {P P' P'' : Fin d → ℝ → 𝕄} {H : ℝ → 𝕄}
    {lam lam' Λ : ℝ → Fin d → ℝ}
    (hPh : ∀ r s, (P r s).IsHermitian) (hPP : ∀ r r' s, P r s * P r' s = if r = r' then P r s else 0)
    (hsum : ∀ s, ∑ r, P r s = 1) (hP' : ∀ r s, HasDerivAt (P r) (P' r s) s)
    (hP'' : ∀ r s, HasDerivAt (P' r) (P'' r s) s) (hP''c : ∀ r, Continuous (P'' r))
    (hP0 : ∀ r, P r 0 = single r r 1)
    (hH : ∀ s, H s = ∑ r, ((lam s r : ℝ) : ℂ) • P r s)
    (hlam : ∀ r s, HasDerivAt (fun s ↦ lam s r) (lam' s r) s)
    (hlam'c : ∀ r, ContinuousOn (fun s ↦ lam' s r) (Icc 0 1))
    (hΛ : ∀ r, ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun s ↦ Λ s r) (lam s r) s) (hΛ0 : ∀ r, Λ 0 r = 0)
    {p q : Fin d} (hpq : p ≠ q) {k : ℤ} {s0 : ℝ}
    (_hcross : lam s0 p - lam s0 q = 2 * π * k)
    (hHt : ∀ s ∈ Icc (0 : ℝ) 1, (H s - ((2 * π * k : ℝ) : ℂ) • P p s).IsHermitian)
    {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) r r',
      |(hHt s hs).eigenvalues r - (hHt s hs).eigenvalues r'| ≤ w)
    {Fd : ℝ → 𝕄} {L : ℝ}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ H s - ((2 * π * k : ℝ) : ℂ) • P p s) (Fd s) (Icc 0 1) s)
    (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖Fd t - Fd s‖ ≤ L * |t - s|)
    {Γ : ℝ} (hΓ : 0 < Γ) (hgap : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r r', r ≠ r' → Γ ≤ |lam s r - lam s r'|)
    (hgapt : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r r', r ≠ r' → ¬ IsCrossPair p q r r' →
      Γ ≤ |(lam s r - 2 * π * aliasVec p k r) - (lam s r' - 2 * π * aliasVec p k r')|) :
    ∃ A : ℝ → 𝕄, A 0 = 1 ∧ (∀ s ∈ Icc (0:ℝ) 1, HasDerivAt A (katoGen P P' s * A s) s) ∧
      (∀ s ∈ Icc (0:ℝ) 1, star (A s) * A s = 1) ∧
      (∀ s ∈ Icc (0:ℝ) 1, ∀ r, P r s * A s = A s * single r r 1) ∧
      ∀ Aα : Fin d → Fin d → ℝ,
        (∀ r r', ∀ s ∈ Icc (0:ℝ) 1, ‖(star (A s) * katoGen P P' s * A s : 𝕄) r r'‖ ≤ Aα r r') →
        ∀ T : ℕ, ∀ (δ : ℝ) (M : ℕ) (x : ℕ → ℝ) (good : Finset ℕ),
        PairPartition (fun s r ↦ lam s r - 2 * π * aliasVec p k r) p q δ M x good →
        ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ H (t / (T + 1 : ℕ))) U 0 (T + 1 : ℕ) →
          ‖evol (H 1) (1 / 2) * (unitProduct H (T + 1)).1 * evol (H 0) (-(1 / 2)) - U ((T + 1 : ℕ) : ℝ)‖ ≤
            (hamiltonianEnergy w L (fun s ↦ H s - ((2 * π * k : ℝ) : ℂ) • P p s) +
              (∑ r, ∑ r', if r = r' then 0 else gapConst P P' P'' A Aα Γ lam lam' r r') +
              (∑ r, ∑ r', if r = r' ∨ IsCrossPair p q r r' then 0 else
                gapConst P P' P'' A Aα Γ (fun s r ↦ lam s r - 2 * π * aliasVec p k r) lam' r r')) /
                (T + 1 : ℕ) +
            (oscTerm P P' P'' A Aα δ M x good (T + 1 : ℕ) (fun s r ↦ lam s r - 2 * π * aliasVec p k r) lam'
                (fun s r ↦ Λ s r - 2 * π * aliasVec p k r * s) p q +
              oscTerm P P' P'' A Aα δ M x good (T + 1 : ℕ) (fun s r ↦ lam s r - 2 * π * aliasVec p k r) lam'
                (fun s r ↦ Λ s r - 2 * π * aliasVec p k r * s) q p) := by
  set n := aliasVec p k with hn
  have hFH : ∀ s, H s - ((2 * π * k : ℝ) : ℂ) • P p s = ∑ r, ((lam s r - 2 * π * n r : ℝ) : ℂ) • P r s := by
    intro s
    rw [aliasShift_sum hH p k s]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 2
    simp only [aliasShift, hn, aliasVec]
    split_ifs <;> simp
  obtain ⟨A, hA0, hAd, hsk, hAu, hPA, hαC, hmain⟩ := thm_res (H := H)
    (F := fun s ↦ H s - ((2 * π * k : ℝ) : ℂ) • P p s) n hPh hPP hsum hP' hP'' hP''c hP0 hH hFH hlam hlam'c
    hΛ hΛ0 hHt hd hlip hw
  refine ⟨A, hA0, hAd, hAu, hPA, fun Aα hAα T δ M x good hpp U hU ↦ ?_⟩
  obtain ⟨hδ0, hx0, hxM, hxm, hxg⟩ := hpp
  have hTpos : (0:ℝ) < ((T + 1 : ℕ) : ℝ) := by positivity
  have htriv : ∀ i < 1, trivX i ≤ trivX (i + 1) := by
    intro i hi
    simp [trivX, Nat.lt_one_iff.mp hi]
  have hwidth' : ∀ j : ℕ, ∀ hj : j ≤ T + 1, ∀ r r',
      |(hHt _ (walkCubic_sample hj)).eigenvalues r - (hHt _ (walkCubic_sample hj)).eigenvalues r'| ≤ w :=
    fun j hj r r' ↦ hwidth _ (walkCubic_sample hj) r r'
  -- the partition for `λ`: one piece for every pair
  have hosc : OscPartition lam (fun _ _ ↦ Γ) (fun _ _ ↦ 1) (fun _ _ ↦ trivX) (fun _ _ ↦ {0}) := by
    refine ⟨fun _ _ _ ↦ hΓ, fun _ _ _ ↦ by simp [trivX], fun _ _ _ ↦ by simp [trivX], fun _ _ _ ↦ htriv, ?_⟩
    intro r r' hrr i hi s hs
    rw [Finset.mem_singleton] at hi
    subst hi
    exact hgap s (by simpa [trivX] using hs) r r' hrr
  -- the partition for `λ̃`: the given one on the crossing pair, one piece elsewhere
  set δ' : Fin d → Fin d → ℝ := fun r r' ↦ if IsCrossPair p q r r' then δ else Γ with hδ'
  set M' : Fin d → Fin d → ℕ := fun r r' ↦ if IsCrossPair p q r r' then M else 1 with hM'
  set x' : Fin d → Fin d → ℕ → ℝ := fun r r' ↦ if IsCrossPair p q r r' then x else trivX with hx'
  set good' : Fin d → Fin d → Finset ℕ := fun r r' ↦ if IsCrossPair p q r r' then good else {0} with hgood'
  have hosc' : OscPartition (fun s r ↦ lam s r - 2 * π * n r) δ' M' x' good' := by
    refine ⟨fun r r' _ ↦ ?_, fun r r' _ ↦ ?_, fun r r' _ ↦ ?_, fun r r' _ ↦ ?_, fun r r' hrr ↦ ?_⟩
    · by_cases h : IsCrossPair p q r r'
      · simp only [hδ', if_pos h]; exact hδ0
      · simp only [hδ', if_neg h]; exact hΓ
    · by_cases h : IsCrossPair p q r r'
      · simp only [hx', if_pos h]; exact hx0
      · simp [hx', h, trivX]
    · by_cases h : IsCrossPair p q r r'
      · simp only [hx', hM', if_pos h]; exact hxM
      · simp [hx', hM', h, trivX]
    · by_cases h : IsCrossPair p q r r'
      · simp only [hx', hM', if_pos h]; exact hxm
      · simp only [hx', hM', if_neg h]; exact htriv
    · by_cases h : IsCrossPair p q r r'
      · intro i hi s hs
        simp only [hgood', if_pos h] at hi
        simp only [hx', if_pos h] at hs
        simp only [hδ', if_pos h]
        have hb := hxg i hi s hs
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hb
        · rw [abs_sub_comm]; exact hb
      · intro i hi s hs
        simp only [hgood', if_neg h, Finset.mem_singleton] at hi
        subst hi
        simp only [hx', if_neg h] at hs
        simp only [hδ', if_neg h]
        exact hgapt s (by simpa [trivX] using hs) r r' hrr h
  have hb := hmain Aα hAα T hwidth' _ _ _ _ hosc δ' M' x' good' hosc' U hU
  have e1 : oscBound P P' P'' A Aα (fun _ _ ↦ Γ) (fun _ _ ↦ 1) (fun _ _ ↦ trivX) (fun _ _ ↦ {0}) (T + 1 : ℕ)
      lam lam' Λ =
      (∑ r, ∑ r', if r = r' then 0 else gapConst P P' P'' A Aα Γ lam lam' r r') / (T + 1 : ℕ) := by
    rw [oscBound_eq, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun r' _ ↦ ?_
    split_ifs
    · simp
    · exact oscTerm_trivial hAu Aα hΓ hTpos _ _ _ r r'
  have e2 : oscBound P P' P'' A Aα δ' M' x' good' (T + 1 : ℕ) (fun s r ↦ lam s r - 2 * π * n r) lam'
      (fun s r ↦ Λ s r - 2 * π * n r * s) =
      (∑ r, ∑ r', if r = r' ∨ IsCrossPair p q r r' then 0 else
          gapConst P P' P'' A Aα Γ (fun s r ↦ lam s r - 2 * π * n r) lam' r r') / (T + 1 : ℕ) +
        ∑ r, ∑ r', if IsCrossPair p q r r' then
          oscTerm P P' P'' A Aα δ M x good (T + 1 : ℕ) (fun s r ↦ lam s r - 2 * π * n r) lam'
            (fun s r ↦ Λ s r - 2 * π * n r * s) r r' else 0 := by
    rw [oscBound_eq, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r' _ ↦ ?_
    by_cases hrr : r = r'
    · subst hrr
      have hnc : ¬ IsCrossPair p q r r := by
        unfold IsCrossPair
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact hpq (by rw [← h1, ← h2])
      simp [hnc]
    · by_cases h : IsCrossPair p q r r'
      · simp only [hrr, h, if_false, if_true, or_true, zero_div, zero_add, hδ', hM', hx', hgood']
      · simp only [hrr, h, if_false, false_or, add_zero, hδ', hM', hx', hgood']
        exact oscTerm_trivial hAu Aα hΓ hTpos _ _ _ r r'
  have e3 : (∑ r, ∑ r', if IsCrossPair p q r r' then
          oscTerm P P' P'' A Aα δ M x good (T + 1 : ℕ) (fun s r ↦ lam s r - 2 * π * n r) lam'
            (fun s r ↦ Λ s r - 2 * π * n r * s) r r' else 0) =
      oscTerm P P' P'' A Aα δ M x good (T + 1 : ℕ) (fun s r ↦ lam s r - 2 * π * n r) lam'
          (fun s r ↦ Λ s r - 2 * π * n r * s) p q +
        oscTerm P P' P'' A Aα δ M x good (T + 1 : ℕ) (fun s r ↦ lam s r - 2 * π * n r) lam'
          (fun s r ↦ Λ s r - 2 * π * n r * s) q p := by
    exact sum_crossPair _ hpq
  rw [e1, e2, e3] at hb
  rw [add_div, add_div]
  linarith [hb]

/-! ## Localization: a window of the clock is the clock of the rescaled Hamiltonian -/

theorem pieceProduct_add (τ : ℕ → ℝ) (G : ℕ → 𝕄) (a : ℕ) : ∀ M : ℕ,
    pieceProduct τ G (a + M) = pieceProduct (fun j ↦ τ (a + j)) (fun j ↦ G (a + j)) M * pieceProduct τ G a
  | 0 => by simp [pieceProduct]
  | M + 1 => by
    show pieceProduct τ G ((a + M) + 1) = _
    rw [pieceProduct, pieceProduct_add τ G a M, pieceProduct, mul_assoc]

theorem norm_pieceProduct_le (τ : ℕ → ℝ) {G : ℕ → 𝕄} : ∀ n : ℕ, (∀ j < n, (G j).IsHermitian) →
    ‖pieceProduct τ G n‖ ≤ 1
  | 0, _ => by simpa [pieceProduct] using norm_one_le' (d := d)
  | n + 1, h => by
    rw [pieceProduct]
    calc ‖evol (G n) (τ n) * pieceProduct τ G n‖ ≤ ‖evol (G n) (τ n)‖ * ‖pieceProduct τ G n‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := by
        gcongr
        · exact norm_evol_le (h n (Nat.lt_succ_self n)) _
        · exact norm_pieceProduct_le τ n fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
      _ = 1 := one_mul 1

/-- The window `[j₀/N, (j₀ + M)/N]` of the clock with `N` unit steps, rescaled to `[0, 1]`. -/
def windowH (H : ℝ → 𝕄) (N j0 M : ℕ) (u : ℝ) : 𝕄 := H (((j0 : ℝ) + M * u) / N)

/-- The rounded clock `V(T) = e^{-iH(1)/2} e^{-iH((T-1)/T)} ⋯ e^{-iH(0)} e^{iH(0)/2}`. -/
def roundedClock (H : ℝ → 𝕄) (T : ℕ) : 𝕄 :=
  evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2))

/-- **Clock factorization at a window.** For `j₀ + M ≤ N`, `M ≥ 1`, the rounded clock of `H` with `N` steps is
`L · V_{H_w}(M) · R`, where `V_{H_w}(M)` is the rounded clock of the window Hamiltonian
`H_w(u) = H((j₀ + Mu)/N)` with `M` steps and `L = e^{-iH(1)/2} e^{-iH((N−1)/N)} ⋯ e^{-iH((j₀+M)/N)} e^{iH((j₀+M)/N)/2}`,
`R = e^{-iH(j₀/N)/2} e^{-iH((j₀−1)/N)} ⋯ e^{-iH(0)} e^{iH(0)/2}` are the outer parts of the clock. -/
theorem roundedClock_window (H : ℝ → 𝕄) {N j0 M : ℕ} (hM : 1 ≤ M) (hN : j0 + M ≤ N) :
    roundedClock H N =
      (evol (H 1) (1 / 2) *
          pieceProduct (fun _ ↦ 1) (fun j ↦ H (((j0 + M + j : ℕ) : ℝ) / N)) (N - (j0 + M)) *
          evol (H (((j0 + M : ℕ) : ℝ) / N)) (-(1 / 2))) *
        roundedClock (windowH H N j0 M) M *
        (evol (H ((j0 : ℝ) / N)) (1 / 2) * pieceProduct (fun _ ↦ 1) (fun j ↦ H ((j : ℝ) / N)) j0 *
          evol (H 0) (-(1 / 2))) := by
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have hseg : (unitProduct (windowH H N j0 M) M).1 =
      pieceProduct (fun _ ↦ 1) (fun j ↦ H (((j0 + j : ℕ) : ℝ) / N)) M := by
    unfold unitProduct
    refine pieceProduct_congr _ M fun j _ ↦ ?_
    show H (((j0 : ℝ) + M * ((j : ℝ) / M)) / N) = H (((j0 + j : ℕ) : ℝ) / N)
    rw [mul_div_cancel₀ _ hM0, Nat.cast_add]
  have hfull : (unitProduct H N).1 =
      pieceProduct (fun _ ↦ 1) (fun j ↦ H (((j0 + M + j : ℕ) : ℝ) / N)) (N - (j0 + M)) *
        (pieceProduct (fun _ ↦ 1) (fun j ↦ H (((j0 + j : ℕ) : ℝ) / N)) M *
          pieceProduct (fun _ ↦ 1) (fun j ↦ H ((j : ℝ) / N)) j0) := by
    unfold unitProduct
    have h2 := pieceProduct_add (fun _ ↦ (1:ℝ)) (fun j : ℕ ↦ H ((j : ℝ) / N)) (j0 + M) (N - (j0 + M))
    rw [Nat.add_sub_cancel' hN] at h2
    rw [h2, pieceProduct_add (fun _ ↦ (1:ℝ)) (fun j : ℕ ↦ H ((j : ℝ) / N)) j0 M]
  have hw1 : windowH H N j0 M 1 = H (((j0 + M : ℕ) : ℝ) / N) := by
    unfold windowH; push_cast; ring_nf
  have hw0 : windowH H N j0 M 0 = H ((j0 : ℝ) / N) := by
    unfold windowH; simp
  unfold roundedClock
  rw [hseg, hfull, hw1, hw0]
  have c1 : evol (H (((j0 + M : ℕ) : ℝ) / N)) (-(1 / 2)) * evol (H (((j0 + M : ℕ) : ℝ) / N)) (1 / 2) = 1 := by
    rw [← evol_add]; norm_num [evol_zero]
  have c0 : evol (H ((j0 : ℝ) / N)) (-(1 / 2)) * evol (H ((j0 : ℝ) / N)) (1 / 2) = 1 := by
    rw [← evol_add]; norm_num [evol_zero]
  set Rt := pieceProduct (fun _ ↦ (1:ℝ)) (fun j ↦ H (((j0 + M + j : ℕ) : ℝ) / N)) (N - (j0 + M))
  set Sg := pieceProduct (fun _ ↦ (1:ℝ)) (fun j ↦ H (((j0 + j : ℕ) : ℝ) / N)) M
  set Pr := pieceProduct (fun _ ↦ (1:ℝ)) (fun j ↦ H ((j : ℝ) / N)) j0
  set X1 := H (((j0 + M : ℕ) : ℝ) / N)
  set X0 := H ((j0 : ℝ) / N)
  calc evol (H 1) (1 / 2) * (Rt * (Sg * Pr)) * evol (H 0) (-(1 / 2))
      = evol (H 1) (1 / 2) * Rt * (evol X1 (-(1 / 2)) * evol X1 (1 / 2)) * Sg *
          (evol X0 (-(1 / 2)) * evol X0 (1 / 2)) * Pr * evol (H 0) (-(1 / 2)) := by
        rw [c1, c0]; simp only [mul_one, mul_assoc]
    _ = _ := by simp only [mul_assoc]

/-- **The localized comparison.** At a window `[j₀/N, (j₀ + M)/N]` of a Hamiltonian Hermitian at the samples, the full
clock is within `‖V_{H_w}(M) − U‖` of `L · U · R` for any `U` (the outer parts `L`, `R` are unitary): every window
estimate for the rescaled `H_w` is an estimate for the full clock. -/
theorem roundedClock_window_comparison {H : ℝ → 𝕄} (hH : ∀ s ∈ Icc (0:ℝ) 1, (H s).IsHermitian)
    {N j0 M : ℕ} (hM : 1 ≤ M) (hN : j0 + M ≤ N) (U : 𝕄) :
    ‖roundedClock H N -
        (evol (H 1) (1 / 2) *
            pieceProduct (fun _ ↦ 1) (fun j ↦ H (((j0 + M + j : ℕ) : ℝ) / N)) (N - (j0 + M)) *
            evol (H (((j0 + M : ℕ) : ℝ) / N)) (-(1 / 2))) * U *
          (evol (H ((j0 : ℝ) / N)) (1 / 2) * pieceProduct (fun _ ↦ 1) (fun j ↦ H ((j : ℝ) / N)) j0 *
            evol (H 0) (-(1 / 2)))‖ ≤ ‖roundedClock (windowH H N j0 M) M - U‖ := by
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hmem : ∀ j : ℕ, j ≤ N → (j : ℝ) / N ∈ Icc (0:ℝ) 1 := fun j hj ↦
    ⟨by positivity, (div_le_one hNpos).mpr (by exact_mod_cast hj)⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  set Lf := evol (H 1) (1 / 2) *
    pieceProduct (fun _ ↦ 1) (fun j ↦ H (((j0 + M + j : ℕ) : ℝ) / N)) (N - (j0 + M)) *
    evol (H (((j0 + M : ℕ) : ℝ) / N)) (-(1 / 2)) with hLf
  set Rg := evol (H ((j0 : ℝ) / N)) (1 / 2) * pieceProduct (fun _ ↦ 1) (fun j ↦ H ((j : ℝ) / N)) j0 *
    evol (H 0) (-(1 / 2)) with hRg
  have hnL : ‖Lf‖ ≤ 1 := by
    have a := norm_evol_le (hH 1 h1) (1 / 2)
    have b := norm_pieceProduct_le (fun _ ↦ (1:ℝ)) (G := fun j ↦ H (((j0 + M + j : ℕ) : ℝ) / N)) (N - (j0 + M))
      fun j hj ↦ hH _ (hmem _ (by omega))
    have c := norm_evol_le (hH _ (hmem (j0 + M) hN)) (-(1 / 2))
    calc ‖Lf‖ ≤ ‖evol (H 1) (1 / 2)‖ * ‖pieceProduct (fun _ ↦ 1) (fun j ↦ H (((j0 + M + j : ℕ) : ℝ) / N))
          (N - (j0 + M))‖ * ‖evol (H (((j0 + M : ℕ) : ℝ) / N)) (-(1 / 2))‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * 1 * 1 := by gcongr
      _ = 1 := by ring
  have hnR : ‖Rg‖ ≤ 1 := by
    have a := norm_evol_le (hH _ (hmem j0 (by omega))) (1 / 2)
    have b := norm_pieceProduct_le (fun _ ↦ (1:ℝ)) (G := fun j ↦ H ((j : ℝ) / N)) j0
      fun j hj ↦ hH _ (hmem _ (by omega))
    have c := norm_evol_le (hH 0 h0) (-(1 / 2))
    calc ‖Rg‖ ≤ ‖evol (H ((j0 : ℝ) / N)) (1 / 2)‖ *
          ‖pieceProduct (fun _ ↦ 1) (fun j ↦ H ((j : ℝ) / N)) j0‖ * ‖evol (H 0) (-(1 / 2))‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * 1 * 1 := by gcongr
      _ = 1 := by ring
  rw [roundedClock_window H hM hN, ← hLf, ← hRg]
  have e : Lf * roundedClock (windowH H N j0 M) M * Rg - Lf * U * Rg =
      Lf * (roundedClock (windowH H N j0 M) M - U) * Rg := by simp only [mul_sub, sub_mul]
  rw [e]
  calc ‖Lf * (roundedClock (windowH H N j0 M) M - U) * Rg‖
      ≤ ‖Lf‖ * ‖roundedClock (windowH H N j0 M) M - U‖ * ‖Rg‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖roundedClock (windowH H N j0 M) M - U‖ * 1 := by gcongr
    _ = _ := by ring

/-- **The aliased-crossing reduction on a local window (item (9b)).** Let `H` be Hermitian on `[0, 1]`, clocked with
`N` unit steps, and let the window `[j₀/N, (j₀ + T + 1)/N]` around the selected aliased crossing be rescaled to
`[0, 1]` (`H_w = windowH H N j₀ (T + 1)`, clocked with `T + 1` steps). If `H_w` has the spectral data, the selected
aliased crossing `λ_p(s₀) − λ_q(s₀) = 2πk` (the paper's `k ≠ 0`, `s₀ ∈ [0, 1]` are not needed and are dropped), the
narrow-fold hypothesis for `H̃_w = H_w − 2πk P_p` and the
isolation hypotheses of `aliased_reduction_isolated` (the spectral decomposition and its derivatives are given
as data on all of `ℝ`; for hypotheses on the window only see `aliased_reduction_window`), then for Kato's frame `A` of the window, every
coupling bound `Aα`, every partition of the crossing pair and every evolution `U` of `H_w(t/(T+1))`:
`‖V_H(N) − L · U(T+1) · R‖ ≤ C/(T+1) + oscTerm_{pq}(λ̃) + oscTerm_{qp}(λ̃)`, where `L`, `R` are the outer (unitary)
parts of the clock (`roundedClock_window`) and `C = E_w(H̃_w) + Σ gapConst(λ) + Σ_{non-crossing} gapConst(λ̃)`. -/
theorem aliased_reduction_local [NeZero d] {H : ℝ → 𝕄} (hHs : ∀ s ∈ Icc (0:ℝ) 1, (H s).IsHermitian)
    {N j0 T : ℕ} (hN : j0 + (T + 1) ≤ N)
    {P P' P'' : Fin d → ℝ → 𝕄} {lam lam' Λ : ℝ → Fin d → ℝ}
    (hPh : ∀ r s, (P r s).IsHermitian) (hPP : ∀ r r' s, P r s * P r' s = if r = r' then P r s else 0)
    (hsum : ∀ s, ∑ r, P r s = 1) (hP' : ∀ r s, HasDerivAt (P r) (P' r s) s)
    (hP'' : ∀ r s, HasDerivAt (P' r) (P'' r s) s) (hP''c : ∀ r, Continuous (P'' r))
    (hP0 : ∀ r, P r 0 = single r r 1)
    (hH : ∀ s, windowH H N j0 (T + 1) s = ∑ r, ((lam s r : ℝ) : ℂ) • P r s)
    (hlam : ∀ r s, HasDerivAt (fun s ↦ lam s r) (lam' s r) s)
    (hlam'c : ∀ r, ContinuousOn (fun s ↦ lam' s r) (Icc 0 1))
    (hΛ : ∀ r, ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun s ↦ Λ s r) (lam s r) s) (hΛ0 : ∀ r, Λ 0 r = 0)
    {p q : Fin d} (hpq : p ≠ q) {k : ℤ} {s0 : ℝ}
    (hcross : lam s0 p - lam s0 q = 2 * π * k)
    (hHt : ∀ s ∈ Icc (0 : ℝ) 1, (windowH H N j0 (T + 1) s - ((2 * π * k : ℝ) : ℂ) • P p s).IsHermitian)
    {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) r r',
      |(hHt s hs).eigenvalues r - (hHt s hs).eigenvalues r'| ≤ w)
    {Fd : ℝ → 𝕄} {L : ℝ}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun s ↦ windowH H N j0 (T + 1) s - ((2 * π * k : ℝ) : ℂ) • P p s) (Fd s) (Icc 0 1) s)
    (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖Fd t - Fd s‖ ≤ L * |t - s|)
    {Γ : ℝ} (hΓ : 0 < Γ) (hgap : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r r', r ≠ r' → Γ ≤ |lam s r - lam s r'|)
    (hgapt : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r r', r ≠ r' → ¬ IsCrossPair p q r r' →
      Γ ≤ |(lam s r - 2 * π * aliasVec p k r) - (lam s r' - 2 * π * aliasVec p k r')|) :
    ∃ A : ℝ → 𝕄, A 0 = 1 ∧ (∀ s ∈ Icc (0:ℝ) 1, HasDerivAt A (katoGen P P' s * A s) s) ∧
      (∀ s ∈ Icc (0:ℝ) 1, star (A s) * A s = 1) ∧
      (∀ s ∈ Icc (0:ℝ) 1, ∀ r, P r s * A s = A s * single r r 1) ∧
      ∀ Aα : Fin d → Fin d → ℝ,
        (∀ r r', ∀ s ∈ Icc (0:ℝ) 1, ‖(star (A s) * katoGen P P' s * A s : 𝕄) r r'‖ ≤ Aα r r') →
        ∀ (δ : ℝ) (M : ℕ) (x : ℕ → ℝ) (good : Finset ℕ),
        PairPartition (fun s r ↦ lam s r - 2 * π * aliasVec p k r) p q δ M x good →
        ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ windowH H N j0 (T + 1) (t / (T + 1 : ℕ))) U 0 (T + 1 : ℕ) →
          ‖roundedClock H N -
              (evol (H 1) (1 / 2) *
                  pieceProduct (fun _ ↦ 1) (fun j ↦ H (((j0 + (T + 1) + j : ℕ) : ℝ) / N)) (N - (j0 + (T + 1))) *
                  evol (H (((j0 + (T + 1) : ℕ) : ℝ) / N)) (-(1 / 2))) * U ((T + 1 : ℕ) : ℝ) *
                (evol (H ((j0 : ℝ) / N)) (1 / 2) * pieceProduct (fun _ ↦ 1) (fun j ↦ H ((j : ℝ) / N)) j0 *
                  evol (H 0) (-(1 / 2)))‖ ≤
            (hamiltonianEnergy w L (fun s ↦ windowH H N j0 (T + 1) s - ((2 * π * k : ℝ) : ℂ) • P p s) +
              (∑ r, ∑ r', if r = r' then 0 else gapConst P P' P'' A Aα Γ lam lam' r r') +
              (∑ r, ∑ r', if r = r' ∨ IsCrossPair p q r r' then 0 else
                gapConst P P' P'' A Aα Γ (fun s r ↦ lam s r - 2 * π * aliasVec p k r) lam' r r')) /
                (T + 1 : ℕ) +
            (oscTerm P P' P'' A Aα δ M x good (T + 1 : ℕ) (fun s r ↦ lam s r - 2 * π * aliasVec p k r) lam'
                (fun s r ↦ Λ s r - 2 * π * aliasVec p k r * s) p q +
              oscTerm P P' P'' A Aα δ M x good (T + 1 : ℕ) (fun s r ↦ lam s r - 2 * π * aliasVec p k r) lam'
                (fun s r ↦ Λ s r - 2 * π * aliasVec p k r * s) q p) := by
  obtain ⟨A, hA0, hAd, hAu, hPA, hmain⟩ := aliased_reduction_isolated hPh hPP hsum hP' hP'' hP''c hP0 hH hlam
    hlam'c hΛ hΛ0 hpq hcross hHt hw hwidth hd hlip hΓ hgap hgapt
  refine ⟨A, hA0, hAd, hAu, hPA, fun Aα hAα δ M x good hpp U hU ↦ ?_⟩
  refine (roundedClock_window_comparison hHs (by omega) hN _).trans ?_
  exact hmain Aα hAα T δ M x good hpp U hU

end RoundedClocksExt
