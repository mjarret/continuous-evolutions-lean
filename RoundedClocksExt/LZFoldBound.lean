/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.LZProduct

/-!
# The product's amplitude at an aliased crossing, with the fold's first-order bound as a hypothesis

`lz_product_amplitude` takes the selected fold `H̃ = H − 2πk P_p` narrow (width `≤ w < 2π` on `[0, 1]`) only to
obtain the first-order bound `‖V_{H̃}(T) − U_{H̃}(T)‖ ≤ R/T` for the fold's own rounded clock (the earlier paper's
Theorem 4.4). The crossing hypothesis (LZ) of lz.tex does not imply that width in general dimension (spectrum
`0, 2π + δ(s), 4π + 1`). Here the first-order bound is isolated as a named hypothesis:

* `FoldFirstOrder F R`: for every integer `T + 1` and every evolution `Ũ` of `F(t/(T+1))`,
  `‖e^{-iF(1)/2} V_F(T+1) e^{iF(0)/2} − Ũ(T+1)‖ ≤ R/(T+1)`;
* `foldFirstOrder_of_width`: the width hypotheses give it with `R = E_w(F)` (the earlier paper's Theorem 4.4);
* `lz_product_amplitude_of_firstOrder`: the amplitude comparison of `lz_product_amplitude` from
  `FoldFirstOrder H̃ R` alone (no width), with error `R/(T+1)`;
* `lz_product_amplitude_width`: `lz_product_amplitude` recovered as the composition.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt.LZ

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **The first-order bound for the rounded clock of `F`, with constant `R`.** For every integer `T + 1 ≥ 1` and
every evolution `Ũ` of `F(t/(T+1))` on `[0, T+1]`, the rounded clock with half-step end factors,
`e^{-iF(1)/2} e^{-iF(T/(T+1))} ⋯ e^{-iF(0)} e^{iF(0)/2}`, is within `R/(T+1)` of `Ũ(T+1)`. -/
def FoldFirstOrder (F : ℝ → 𝕄) (R : ℝ) : Prop :=
  ∀ T : ℕ, ∀ Ut : ℝ → 𝕄, IsEvolution (fun t ↦ F (t / (T + 1 : ℕ))) Ut 0 (T + 1 : ℕ) →
    ‖evol (F 1) (1 / 2) * (unitProduct F (T + 1)).1 * evol (F 0) (-(1 / 2)) - Ut ((T + 1 : ℕ) : ℝ)‖ ≤
      R / (T + 1 : ℕ)

/-- **The width case (the earlier paper's Theorem 4.4).** `F` Hermitian, of width `≤ w < 2π` on `[0, 1]`, with
`L`-Lipschitz derivative there: `FoldFirstOrder F (E_w(F))`. -/
theorem foldFirstOrder_of_width [NeZero d] {F Fd : ℝ → 𝕄} (hFg : ∀ s, (F s).IsHermitian)
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, (F s).IsHermitian) {w L : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) r r', |(hF s hs).eigenvalues r - (hF s hs).eigenvalues r'| ≤ w)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F (Fd s) (Icc 0 1) s)
    (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖Fd t - Fd s‖ ≤ L * |t - s|) :
    FoldFirstOrder F (hamiltonianEnergy w L F) := by
  intro T Ut hUt
  have hTpos : 0 < T + 1 := Nat.succ_pos T
  have hT' : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := by exact_mod_cast hTpos
  have hs : ∀ t, UnitStepsProse.sample (T + 1) (t / (T + 1 : ℕ)) =
      (UnitStepsProse.clock t : ℝ) / (T + 1 : ℕ) := by
    intro t
    simp only [UnitStepsProse.sample, show ((T + 1 : ℕ) : ℝ) * (t / (T + 1 : ℕ)) = t by field_simp]
  have hreg : IsRegulated (fun t ↦ F (UnitStepsProse.sample (T + 1) (t / (T + 1 : ℕ)))) 0 (T + 1 : ℕ) := by
    simpa only [hs, UnitStepsProse.clock] using rounded_hamiltonian_regulated F (T + 1)
  obtain ⟨V, hV, -⟩ := (regulated_evolution_rounded (d := d)).1 _ _ hT' (fun t _ ↦ hFg _) hreg
  have hwidth' : ∀ j : ℕ, ∀ hj : j ≤ T + 1, ∀ r r',
      |(hF _ (walkCubic_sample hj)).eigenvalues r - (hF _ (walkCubic_sample hj)).eigenvalues r'| ≤ w :=
    fun j hj r r' ↦ hwidth _ (walkCubic_sample hj) r r'
  have hj := thm_jumps (T := T + 1) hTpos F Fd Ut V hF hd hlip hw hwidth' hUt hV
  rwa [rounded_evol_eq_product hF (T + 1) (by omega) hV] at hj

set_option maxHeartbeats 1600000 in
/-- **The product's transition amplitude is the fold's, up to `R/(T+1)`, with no width hypothesis.** Spectral
data as in `lz_product_amplitude` and a selected aliased crossing `λ_p(s₀) − λ_q(s₀) = 2πk`; instead of the width
of `H̃ = H − 2πk P_p`, only its first-order bound `FoldFirstOrder H̃ R`. Then Kato's frame `A` (`A(0) = 1`,
unitary, `P_r A = A E_rr`) satisfies: for every integer `T + 1` and all evolutions `U` of `H(t/(T+1))`, `Ũ` of
`H̃(t/(T+1))`, the fold's interaction-picture propagator `Z̃` (`Z̃(0) = 1`, `Z̃' = −Ỹ Z̃`, `‖Z̃‖ ≤ 1`) has
`| |(A(1)^† V_H(T+1))_ab| − |Z̃(1)_ab| | ≤ R/(T+1)` for all `a, b`. -/
theorem lz_product_amplitude_of_firstOrder [NeZero d] {P P' P'' : Fin d → ℝ → 𝕄} {H : ℝ → 𝕄}
    {lam lam' Λ : ℝ → Fin d → ℝ}
    (hPh : ∀ r s, (P r s).IsHermitian) (hPP : ∀ r r' s, P r s * P r' s = if r = r' then P r s else 0)
    (hsum : ∀ s, ∑ r, P r s = 1) (hP' : ∀ r s, HasDerivAt (P r) (P' r s) s)
    (hP'' : ∀ r s, HasDerivAt (P' r) (P'' r s) s) (hP''c : ∀ r, Continuous (P'' r))
    (hP0 : ∀ r, P r 0 = single r r 1)
    (hH : ∀ s, H s = ∑ r, ((lam s r : ℝ) : ℂ) • P r s)
    (hlam : ∀ r s, HasDerivAt (fun s ↦ lam s r) (lam' s r) s)
    (hΛ : ∀ r, ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun s ↦ Λ s r) (lam s r) s) (hΛ0 : ∀ r, Λ 0 r = 0)
    {p q : Fin d} (hpq : p ≠ q) {k : ℤ} {s0 : ℝ}
    (hcross : lam s0 p - lam s0 q = 2 * π * k) {R : ℝ}
    (hR : FoldFirstOrder (fun s ↦ H s - ((2 * π * k : ℝ) : ℂ) • P p s) R) :
    ∃ A : ℝ → 𝕄, A 0 = 1 ∧ (∀ s ∈ Icc (0:ℝ) 1, HasDerivAt A (katoGen P P' s * A s) s) ∧
      (∀ s ∈ Icc (0:ℝ) 1, star (A s) * A s = 1) ∧
      (∀ s ∈ Icc (0:ℝ) 1, ∀ r, P r s * A s = A s * single r r 1) ∧
      ∀ T : ℕ, ∀ U Ut : ℝ → 𝕄, IsEvolution (fun t ↦ H (t / (T + 1 : ℕ))) U 0 (T + 1 : ℕ) →
        IsEvolution (fun t ↦ H (t / (T + 1 : ℕ)) - ((2 * π * k : ℝ) : ℂ) • P p (t / (T + 1 : ℕ))) Ut 0
          (T + 1 : ℕ) →
        ∃ Zt : ℝ → 𝕄, Zt 0 = 1 ∧
          (∀ s ∈ Icc (0:ℝ) 1, HasDerivAt Zt (-((phaseDiag ((T + 1 : ℕ) : ℝ) (aliasPhase Λ p k s) *
            (star (A s) * katoGen P P' s * A s) *
            phaseDiag ((T + 1 : ℕ) : ℝ) (fun r ↦ -aliasPhase Λ p k s r)) * Zt s)) s) ∧
          (∀ s ∈ Icc (0:ℝ) 1, ‖Zt s‖ ≤ 1) ∧
          ‖evol (H 1) (1 / 2) * (unitProduct H (T + 1)).1 * evol (H 0) (-(1 / 2)) -
            A 1 * phaseDiag ((T + 1 : ℕ) : ℝ) (fun r ↦ -Λ 1 r) *
              (foldPhase (aliasVec p k) * Zt 1 * foldPhase (aliasVec p k))‖ ≤ R / (T + 1 : ℕ) ∧
          ∀ a b : Fin d,
            |‖(star (A 1) * (evol (H 1) (1 / 2) * (unitProduct H (T + 1)).1 * evol (H 0) (-(1 / 2)))) a b‖ -
              ‖Zt 1 a b‖| ≤ R / (T + 1 : ℕ) := by
  obtain ⟨A, hA0, hAd, hAu, hPA, hres⟩ :=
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
  have hAu1 : A 1 ∈ unitary 𝕄 := Unitary.mem_iff.mpr ⟨hA1, hA1'⟩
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
  refine ⟨A, hA0, hAd, hAu, hPA, fun T U Ut hU hUt ↦ ?_⟩
  have hTpos : 0 < T + 1 := Nat.succ_pos T
  obtain ⟨Z, Zt, hUZ, hUtZ, hZt0, hZtd, hZt1, -⟩ := hres (T + 1) hTpos U Ut hU hUt
  refine ⟨Zt, hZt0, hZtd, hZt1, ?_⟩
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
  set V := evol (H 1) (1 / 2) * (unitProduct H (T + 1)).1 * evol (H 0) (-(1 / 2)) with hVdef
  set X := A 1 * N * star (A 1) * Ut ((T + 1 : ℕ) : ℝ) * N
  have hfirst : ‖V - X‖ ≤ R / (T + 1 : ℕ) := by
    rw [hfold]
    have e : A 1 * N * star (A 1) * VF * N - X =
        A 1 * N * star (A 1) * (VF - Ut ((T + 1 : ℕ) : ℝ)) * N := by
      simp only [X, mul_sub, sub_mul]
    rw [e]
    calc ‖A 1 * N * star (A 1) * (VF - Ut ((T + 1 : ℕ) : ℝ)) * N‖
        ≤ ‖A 1 * N * star (A 1)‖ * ‖VF - Ut ((T + 1 : ℕ) : ℝ)‖ * ‖N‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖VF - Ut ((T + 1 : ℕ) : ℝ)‖ * 1 := by gcongr
      _ = ‖VF - Ut ((T + 1 : ℕ) : ℝ)‖ := by ring
      _ ≤ _ := hR T Ut hUt
  set E : 𝕄 := phaseDiag ((T + 1 : ℕ) : ℝ) (fun r ↦ -Λ 1 r)
  have hX : X = A 1 * E * (N * Zt 1 * N) := by
    have hc : N * (E * (Zt 1 * N)) = E * (N * (Zt 1 * N)) := foldPhase_comm_phaseDiag n _ _ _
    simp only [X, hUtZ]
    calc A 1 * N * star (A 1) * (A 1 * E * Zt 1) * N
        = A 1 * (N * ((star (A 1) * A 1) * (E * (Zt 1 * N)))) := by simp only [mul_assoc]
      _ = A 1 * (E * (N * (Zt 1 * N))) := by rw [hA1, one_mul, hc]
      _ = A 1 * E * (N * Zt 1 * N) := by simp only [mul_assoc]
  refine ⟨by rw [← hX]; exact hfirst, fun a b ↦ ?_⟩
  have hdec : star (A 1) * V = star (A 1) * (V - X) + E * (N * Zt 1 * N) := by
    have hAX : star (A 1) * X = E * (N * Zt 1 * N) := by
      rw [hX, show star (A 1) * (A 1 * E * (N * Zt 1 * N)) = (star (A 1) * A 1) * E * (N * Zt 1 * N) by
        simp only [mul_assoc], hA1, one_mul]
    rw [mul_sub, hAX]; abel
  have hsmall : ‖(star (A 1) * (V - X)) a b‖ ≤ R / (T + 1 : ℕ) := by
    refine (norm_entry_le_l2 _ a b).trans ?_
    rw [CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hAu1)]; exact hfirst
  have hb : ‖(E * (N * Zt 1 * N)) a b‖ = ‖Zt 1 a b‖ := by
    simp only [E, N, phaseDiag, foldPhase, diagonal_mul, mul_diagonal, norm_mul, Complex.norm_exp]
    simp
  rw [hdec, Matrix.add_apply, ← hb]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [add_sub_cancel_right]; exact hsmall

/-- **`lz_product_amplitude` is the width case of `lz_product_amplitude_of_firstOrder`:** under the selected-fold
width hypotheses, `FoldFirstOrder H̃ (E_w(H̃))` holds (`foldFirstOrder_of_width`), and the amplitude comparison
follows with error `E_w(H̃)/(T+1)`. -/
theorem lz_product_amplitude_width [NeZero d] {P P' P'' : Fin d → ℝ → 𝕄} {H : ℝ → 𝕄}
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
    ∃ A : ℝ → 𝕄, A 0 = 1 ∧ (∀ s ∈ Icc (0:ℝ) 1, HasDerivAt A (katoGen P P' s * A s) s) ∧
      (∀ s ∈ Icc (0:ℝ) 1, star (A s) * A s = 1) ∧
      (∀ s ∈ Icc (0:ℝ) 1, ∀ r, P r s * A s = A s * single r r 1) ∧
      ∀ T : ℕ, ∀ U Ut : ℝ → 𝕄, IsEvolution (fun t ↦ H (t / (T + 1 : ℕ))) U 0 (T + 1 : ℕ) →
        IsEvolution (fun t ↦ H (t / (T + 1 : ℕ)) - ((2 * π * k : ℝ) : ℂ) • P p (t / (T + 1 : ℕ))) Ut 0
          (T + 1 : ℕ) →
        ∃ Zt : ℝ → 𝕄, Zt 0 = 1 ∧
          (∀ s ∈ Icc (0:ℝ) 1, HasDerivAt Zt (-((phaseDiag ((T + 1 : ℕ) : ℝ) (aliasPhase Λ p k s) *
            (star (A s) * katoGen P P' s * A s) *
            phaseDiag ((T + 1 : ℕ) : ℝ) (fun r ↦ -aliasPhase Λ p k s r)) * Zt s)) s) ∧
          (∀ s ∈ Icc (0:ℝ) 1, ‖Zt s‖ ≤ 1) ∧
          ‖evol (H 1) (1 / 2) * (unitProduct H (T + 1)).1 * evol (H 0) (-(1 / 2)) -
            A 1 * phaseDiag ((T + 1 : ℕ) : ℝ) (fun r ↦ -Λ 1 r) *
              (foldPhase (aliasVec p k) * Zt 1 * foldPhase (aliasVec p k))‖ ≤ hamiltonianEnergy w L (fun s ↦ H s - ((2 * π * k : ℝ) : ℂ) • P p s) / (T + 1 : ℕ) ∧
          ∀ a b : Fin d,
            |‖(star (A 1) * (evol (H 1) (1 / 2) * (unitProduct H (T + 1)).1 * evol (H 0) (-(1 / 2)))) a b‖ -
              ‖Zt 1 a b‖| ≤
              hamiltonianEnergy w L (fun s ↦ H s - ((2 * π * k : ℝ) : ℂ) • P p s) / (T + 1 : ℕ) :=
  lz_product_amplitude_of_firstOrder hPh hPP hsum hP' hP'' hP''c hP0 hH hlam hΛ hΛ0 hpq hcross
    (foldFirstOrder_of_width (fun s ↦ (aliased_shift hPh hPP hH hpq k hcross s).2.1) hHt hw hwidth hd hlip)

end RoundedClocksExt.LZ
