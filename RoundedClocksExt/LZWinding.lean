/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.LZHamNorm

/-!
# Theorem `lz` for the general winding fold of lz.tex

lz.tex folds with a whole winding vector: `F = H − 2π Σ_r n_r P_r`, `n ∈ ℤ^d` constant, and the crossing pair has
`n_p − n_q = k`. The earlier Lean statements (`lz_amplitude_hamiltonian`, `lz_hamiltonian`) take the selected fold
`H − 2πk P_p` instead, whose width need not be below `2π` (spectrum `0, 2π + δ, 4π + 1`). This file removes that
restriction by a change of Hamiltonian that the rounded clock cannot see.

Put `m = n − k e_p`, so `m_p = m_q`, and `H₁ = H − 2π Σ_r m_r P_r`. Then
* the selected fold of `H₁` is the winding fold of `H`: `H₁ − 2πk P_p = F`;
* `H₁` has the same crossing, speed and other folded gaps (`λ₁ = λ − 2πm`, and `m_p = m_q`);
* the rounded clocks agree up to diagonal signs in Kato's frame: `A(1)^† V_H(T) = N A(1)^† V_{H₁}(T) N`,
  `N = diag(e^{−iπ m_r})` (`norm_frame_roundedClock_shift`), so all frame amplitudes have the same modulus;
* the coupling at the crossing is the same: `(A^† H₁' A)_pq = (A^† H' A)_pq` (`frame_deriv_winding_shift`,
  because `λ₁_q − λ₁_p = λ_q − λ_p` in the Kato coupling identity).

Results:
* `lz_amplitude_winding`: first display of Theorem `lz` with `FoldFirstOrder F R` for the winding fold `F`;
* `lz_hamiltonian_winding`: displays (i)–(iii) of `lz_hamiltonian` (amplitude, evolution transitions, lower norm
  bounds for every phase) for the winding fold;
* `foldFirstOrder_winding_of_cut`: the cut of lz.tex (`λ_r − 2πn_r ∈ [a(s), a(s) + w]`, `w < 2π`) gives
  `FoldFirstOrder F R` through the earlier paper's Theorem 4.4;
* `lz_hamiltonian_cut`: (i)–(iii) with no first-order hypothesis at all, from the spectral data and the cut.
-/

@[expose] public section

open scoped BigOperators Topology ContDiff Matrix.Norms.L2Operator
open Complex Set Real Matrix Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt.LZ

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **The winding fold** `F = H − 2π Σ_r n_r P_r` of lz.tex. -/
def windingFold (P : Fin d → ℝ → 𝕄) (H : ℝ → 𝕄) (n : Fin d → ℤ) (s : ℝ) : 𝕄 :=
  H s - ∑ r, ((2 * π * n r : ℝ) : ℂ) • P r s

theorem spectral_proj_commute {P : Fin d → ℝ → 𝕄}
    (hPP : ∀ r r' s, P r s * P r' s = if r = r' then P r s else 0) (r r' : Fin d) (s : ℝ) :
    Commute (P r s) (P r' s) := by
  show P r s * P r' s = P r' s * P r s
  by_cases h : r = r'
  · subst h; rfl
  · rw [hPP, hPP, if_neg h, if_neg (Ne.symm h)]

theorem spectral_sum_commute {P : Fin d → ℝ → 𝕄}
    (hPP : ∀ r r' s, P r s * P r' s = if r = r' then P r s else 0) (c c' : Fin d → ℂ) (s : ℝ) :
    Commute (∑ r, c r • P r s) (∑ r, c' r • P r s) :=
  Commute.sum_left _ _ _ fun r _ ↦ Commute.sum_right _ _ _ fun r' _ ↦
    ((spectral_proj_commute hPP r r' s).smul_left _).smul_right _

/-- A spectral sum in a unitary frame: `Σ_r c_r P_r = A diag(c) A^†` when `P_r A = A E_rr`. -/
theorem spectral_sum_eq_frame {P : Fin d → ℝ → 𝕄} {A : 𝕄} {s : ℝ} (hAu : star A * A = 1)
    (hPA : ∀ r, P r s * A = A * single r r 1) (c : Fin d → ℂ) :
    ∑ r, c r • P r s = A * diagonal c * star A := by
  have hAu' : A * star A = 1 := mul_eq_one_comm.mp hAu
  have hP : ∀ r, P r s = A * single r r 1 * star A := fun r ↦ by
    rw [← hPA r, mul_assoc, hAu', mul_one]
  have hD : ∑ r, c r • (single r r 1 : 𝕄) = diagonal c := by
    ext i j
    rw [Matrix.sum_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i (fun r _ hr ↦ by simp [hr])
        (fun h ↦ absurd (Finset.mem_univ i) h)]
      simp
    · rw [diagonal_apply_ne _ hij]
      exact Finset.sum_eq_zero fun r _ ↦ by
        simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
        rw [if_neg (fun h ↦ hij (h.1.symm.trans h.2)), mul_zero]
  simp_rw [hP]
  rw [show ∑ r, c r • (A * single r r 1 * star A) = A * (∑ r, c r • (single r r 1 : 𝕄)) * star A by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul], hD]

theorem exp_two_pi_frame_int (A1 : 𝕄) (hA1 : star A1 * A1 = 1) (n : Fin d → ℤ) :
    NormedSpace.exp ((2 * π * I : ℂ) • (A1 * diagonal (fun p ↦ (n p : ℂ)) * star A1)) = 1 := by
  letI : NormedAlgebra ℚ ℂ := NormedAlgebra.restrictScalars ℚ ℂ ℂ
  have hinv : A1⁻¹ = star A1 := Matrix.inv_eq_left_inv hA1
  have hU : IsUnit A1 := (Matrix.isUnit_iff_isUnit_det A1).mpr (Matrix.isUnit_det_of_left_inverse hA1)
  rw [← hinv, show (2 * π * I : ℂ) • (A1 * diagonal (fun p ↦ (n p : ℂ)) * A1⁻¹) =
      A1 * diagonal ((2 * π * I : ℂ) • fun p ↦ (n p : ℂ)) * A1⁻¹ by
    rw [diagonal_smul, Matrix.mul_smul, Matrix.smul_mul], Matrix.exp_conj _ _ hU, exp_diagonal,
    Pi.exp_def]
  have key : ∀ M : 𝕄, M = 1 → A1 * M * A1⁻¹ = 1 := fun M hM ↦ by
    rw [hM, mul_one, hinv, mul_eq_one_comm.mp hA1]
  refine key _ ?_
  rw [← diagonal_one]
  congr 1
  funext p
  rw [← Complex.exp_eq_exp_ℂ]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [show (2 * π * I * (n p : ℂ)) = (n p : ℂ) * (2 * π * I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I _

theorem norm_foldPhase_conj_apply (n : Fin d → ℤ) (X : 𝕄) (a b : Fin d) :
    ‖(foldPhase n * X * foldPhase n) a b‖ = ‖X a b‖ := by
  simp only [foldPhase, diagonal_mul, mul_diagonal, norm_mul, Complex.norm_exp]
  simp

/-- **Shifting `H` by `2π Σ_r m_r P_r` does not change any frame amplitude of the rounded clock.** In Kato's frame
`A` (`A(0) = 1`, unitary, `P_r A = A E_rr` on `[0, 1]`), for every integer `T ≥ 1`,
`|(A(1)^† V_H(T))_ab| = |(A(1)^† V_{H − 2πΣ m_r P_r}(T))_ab|`: the unit steps coincide and the half steps differ by
`A N A^†` with `N = diag(e^{−iπ m_r})`. -/
theorem norm_frame_roundedClock_shift {P : Fin d → ℝ → 𝕄} {H : ℝ → 𝕄} {lam : ℝ → Fin d → ℝ}
    (hPP : ∀ r r' s, P r s * P r' s = if r = r' then P r s else 0)
    (hH : ∀ s, H s = ∑ r, ((lam s r : ℝ) : ℂ) • P r s) {A : ℝ → 𝕄}
    (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hPA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r, P r s * A s = A s * single r r 1) (hA0 : A 0 = 1)
    (m : Fin d → ℤ) (T : ℕ) (hT : 1 ≤ T) (a b : Fin d) :
    ‖(star (A 1) * (evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)))) a b‖ =
      ‖(star (A 1) * (evol (windingFold P H m 1) (1 / 2) * (unitProduct (windingFold P H m) T).1 *
        evol (windingFold P H m 0) (-(1 / 2)))) a b‖ := by
  obtain ⟨N', rfl⟩ : ∃ N', T = N' + 1 := ⟨T - 1, by omega⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set Q : ℝ → 𝕄 := fun s ↦ ∑ r, ((m r : ℤ) : ℂ) • P r s with hQdef
  have hHF : ∀ s ∈ Icc (0 : ℝ) 1, H s = windingFold P H m s + ((2 * π : ℝ) : ℂ) • Q s := by
    intro s _
    have e : ∀ r, ((2 * π * m r : ℝ) : ℂ) • P r s = ((2 * π : ℝ) : ℂ) • (((m r : ℤ) : ℂ) • P r s) := fun r ↦ by
      rw [smul_smul]; push_cast; ring_nf
    simp only [windingFold, hQdef, Finset.smul_sum, ← e, sub_add_cancel]
  have hFQ : ∀ s ∈ Icc (0 : ℝ) 1, Commute (windingFold P H m s) (Q s) := by
    intro s _
    rw [windingFold, hH s]
    exact (spectral_sum_commute hPP (fun r ↦ ((lam s r : ℝ) : ℂ)) (fun r ↦ ((m r : ℤ) : ℂ)) s).sub_left
      (spectral_sum_commute hPP (fun r ↦ ((2 * π * m r : ℝ) : ℂ)) (fun r ↦ ((m r : ℤ) : ℂ)) s)
  have hQf : ∀ s ∈ Icc (0 : ℝ) 1, Q s = A s * diagonal (fun r ↦ ((m r : ℤ) : ℂ)) * star (A s) :=
    fun s hs ↦ spectral_sum_eq_frame (hAu s hs) (hPA s hs) _
  have hQ : ∀ s ∈ Icc (0 : ℝ) 1, NormedSpace.exp ((2 * π * I : ℂ) • Q s) = 1 := fun s hs ↦ by
    rw [hQf s hs]; exact exp_two_pi_frame_int (A s) (hAu s hs) m
  have hfold := roundedClock_fold hHF hFQ hQ N'
  have hA1 : star (A 1) * A 1 = 1 := hAu 1 h1
  have hE1 : NormedSpace.exp ((-(π * I)) • Q 1) = A 1 * foldPhase m * star (A 1) := by
    rw [hQf 1 h1, exp_fold_phase (A 1) hA1 m]
  have hE0 : NormedSpace.exp ((-(π * I)) • Q 0) = foldPhase m := by
    have h := exp_fold_phase (1 : 𝕄) (by simp) m
    simp only [one_mul, star_one, mul_one] at h
    rw [hQf 0 h0, hA0, one_mul, star_one, mul_one, h]
  rw [hfold, hE1, hE0]
  set X := evol (windingFold P H m 1) (1 / 2) * (unitProduct (windingFold P H m) (N' + 1)).1 *
    evol (windingFold P H m 0) (-(1 / 2))
  have e : star (A 1) * (A 1 * foldPhase m * star (A 1) * X * foldPhase m) =
      foldPhase m * (star (A 1) * X) * foldPhase m := by
    simp only [← mul_assoc]
    rw [hA1, one_mul]
  rw [e, norm_foldPhase_conj_apply]

/-- **The coupling at the crossing is unchanged by the shift.** For `m_p = m_q`, in a unitary frame with
`P_r A = A E_rr` at `s`, `(A^† (H − 2πΣ m_r P_r)' A)_pq = (A^† H' A)_pq`. -/
theorem frame_deriv_winding_shift {P : Fin d → ℝ → 𝕄} {H : ℝ → 𝕄} {lam : ℝ → Fin d → ℝ}
    (hPP : ∀ r r' s, P r s * P r' s = if r = r' then P r s else 0)
    (hsum : ∀ s, ∑ r, P r s = 1) (hP : ∀ r, ContDiff ℝ 3 (P r))
    (hH : ∀ s, H s = ∑ r, ((lam s r : ℝ) : ℂ) • P r s) (hlam : ∀ r, ContDiff ℝ 4 fun s ↦ lam s r)
    {A : 𝕄} {s : ℝ} (hAu : star A * A = 1) (hPA : ∀ r, P r s * A = A * single r r 1)
    (m : Fin d → ℤ) {p q : Fin d} (hpq : p ≠ q) (hm : m p = m q) :
    (star A * deriv (windingFold P H m) s * A) p q = (star A * deriv H s * A) p q := by
  have hP' : ∀ r s, HasDerivAt (P r) (deriv (P r) s) s := fun r s ↦
    ((hP r).differentiable (by norm_num) s).hasDerivAt
  have hlamd : ∀ r s, HasDerivAt (fun s ↦ lam s r) (deriv (fun s ↦ lam s r) s) s := fun r s ↦
    ((hlam r).differentiable (by norm_num) s).hasDerivAt
  have hH₁ : ∀ u, windingFold P H m u = ∑ r, ((lam u r - 2 * π * m r : ℝ) : ℂ) • P r u := by
    intro u
    simp only [windingFold, hH u, Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib]
  have hd1 := (hasDerivAt_spectral_sum (lam := fun u r ↦ lam u r - 2 * π * m r)
    (lam' := fun u r ↦ deriv (fun s ↦ lam s r) u) hP' hH₁ (fun r ↦ (hlamd r s).sub_const _)).deriv
  have hd := (hasDerivAt_spectral_sum (lam' := fun u r ↦ deriv (fun s ↦ lam s r) u) hP' hH
    (fun r ↦ hlamd r s)).deriv
  rw [kato_coupling_eq (lam := fun r ↦ lam s r - 2 * π * m r) (lam' := fun r ↦ deriv (fun s ↦ lam s r) s)
      hPP hsum hP' hAu hPA hd1 hpq,
    kato_coupling_eq (lam := fun r ↦ lam s r) (lam' := fun r ↦ deriv (fun s ↦ lam s r) s)
      hPP hsum hP' hAu hPA hd hpq]
  congr 1
  simp only [hm]
  push_cast
  ring

/-- `λ₁_r − 2πk[r = p] = λ_r − 2πn_r` for `λ₁ = λ − 2π(n − k e_p)`. -/
theorem shift_foldShift (lam : ℝ → Fin d → ℝ) (n : Fin d → ℤ) (p : Fin d) (k : ℤ) (s : ℝ) (r : Fin d) :
    lam s r - 2 * π * ((n r - if r = p then k else 0 : ℤ) : ℝ) - foldShift p k r = lam s r - 2 * π * n r := by
  unfold foldShift
  split_ifs <;> push_cast <;> ring

set_option maxHeartbeats 1600000 in
/-- **Theorem `lz`, first display, for the winding fold of lz.tex.** Spectral data as in
`lz_amplitude_hamiltonian`; a winding vector `n ∈ ℤ^d` with `n_p − n_q = k ≠ 0`; the crossing
`λ_p(s_*) − λ_q(s_*) = 2πk` (unique on `[0, 1]`, transversal); every other folded gap
`(λ_l − 2πn_l) − (λ_m − 2πn_m)` nonzero on `[0, 1]`; and the first-order bound `FoldFirstOrder F R` for the winding
fold `F = H − 2πΣ n_r P_r` (supplied by the cut, `foldFirstOrder_winding_of_cut`). Conclusion: as in
`lz_amplitude_hamiltonian`. -/
theorem lz_amplitude_winding [NeZero d] {P : Fin d → ℝ → 𝕄} {H : ℝ → 𝕄} {lam : ℝ → Fin d → ℝ}
    (hPh : ∀ r s, (P r s).IsHermitian) (hPP : ∀ r r' s, P r s * P r' s = if r = r' then P r s else 0)
    (hsum : ∀ s, ∑ r, P r s = 1) (hP : ∀ r, ContDiff ℝ 3 (P r)) (hP0 : ∀ r, P r 0 = single r r 1)
    (hH : ∀ s, H s = ∑ r, ((lam s r : ℝ) : ℂ) • P r s) (hlam : ∀ r, ContDiff ℝ 4 fun s ↦ lam s r)
    {p q : Fin d} (hpq : p ≠ q) (n : Fin d → ℤ) {k : ℤ} (hk : k ≠ 0) (hnk : n p - n q = k)
    {sₛ : ℝ} (hs0 : 0 < sₛ) (hs1 : sₛ < 1)
    (hcross : lam sₛ p - lam sₛ q = 2 * π * k)
    (hzero : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ sₛ → lam s p - lam s q ≠ 2 * π * k)
    (hv : deriv (fun s ↦ lam s p - lam s q) sₛ ≠ 0)
    (hother : ∀ l m, l ≠ m → ¬(l = p ∧ m = q) → ¬(l = q ∧ m = p) → ∀ s ∈ Icc (0 : ℝ) 1,
      lam s l - 2 * π * n l ≠ lam s m - 2 * π * n m)
    {R : ℝ} (hR : FoldFirstOrder (windingFold P H n) R) :
    ∃ A : ℝ → 𝕄, A 0 = 1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt A (katoGen P (fun r ↦ deriv (P r)) s * A s) s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ r, P r s * A s = A s * single r r 1) ∧
      ∃ C : ℝ, ∀ T : ℕ, 1 ≤ T →
        |‖(star (A 1) * (evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)))) p q‖ -
          ‖(star (A sₛ) * deriv H sₛ * A sₛ) p q‖ /
            (|(k : ℝ)| * √(2 * π * |deriv (fun s ↦ lam s p - lam s q) sₛ| * T))| ≤
          C * (2 + Real.log T) / T := by
  set mm : Fin d → ℤ := fun r ↦ n r - if r = p then k else 0 with hmm
  have hmpq : mm p = mm q := by
    show n p - (if p = p then k else 0) = n q - (if q = p then k else 0)
    rw [if_pos rfl, if_neg (Ne.symm hpq)]; omega
  set lam₁ : ℝ → Fin d → ℝ := fun s r ↦ lam s r - 2 * π * mm r with hlam₁
  have hH₁ : ∀ s, windingFold P H mm s = ∑ r, ((lam₁ s r : ℝ) : ℂ) • P r s := by
    intro s
    simp only [windingFold, hH s, hlam₁, Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib]
  have hlam₁c : ∀ r, ContDiff ℝ 4 fun s ↦ lam₁ s r := fun r ↦ (hlam r).sub contDiff_const
  have hdiff : (fun s ↦ lam₁ s p - lam₁ s q) = fun s ↦ lam s p - lam s q := by
    funext s; simp only [hlam₁, hmpq]; ring
  have hgap : ∀ s, lam₁ s p - lam₁ s q = lam s p - lam s q := fun s ↦ congrFun hdiff s
  have hother₁ : ∀ l m, l ≠ m → ¬(l = p ∧ m = q) → ¬(l = q ∧ m = p) → ∀ s ∈ Icc (0 : ℝ) 1,
      lam₁ s l - foldShift p k l ≠ lam₁ s m - foldShift p k m := by
    intro l m hlm h1 h2 s hs
    simp only [hlam₁, hmm, shift_foldShift]
    exact hother l m hlm h1 h2 s hs
  have hF : (fun s ↦ windingFold P H mm s - ((2 * π * k : ℝ) : ℂ) • P p s) = windingFold P H n := by
    funext s
    have e : ∀ r, ((2 * π * n r : ℝ) : ℂ) • P r s =
        ((2 * π * mm r : ℝ) : ℂ) • P r s + (if r = p then ((2 * π * k : ℝ) : ℂ) • P r s else 0) := by
      intro r
      by_cases h : r = p
      · subst h
        simp only [hmm, ↓reduceIte]
        rw [← add_smul]
        congr 1; push_cast; ring
      · simp [hmm, h]
    simp only [windingFold]
    rw [Finset.sum_congr rfl fun r _ ↦ e r, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    abel
  have hR₁ : FoldFirstOrder (fun s ↦ windingFold P H mm s - ((2 * π * k : ℝ) : ℂ) • P p s) R := by
    rw [hF]; exact hR
  obtain ⟨A, hA0, hAd, hAu, hPA, C, hC⟩ := lz_amplitude_hamiltonian (H := windingFold P H mm) (lam := lam₁)
    hPh hPP hsum hP hP0 hH₁ hlam₁c hpq hk hs0 hs1 (by rw [hgap]; exact hcross)
    (fun s hs hne ↦ by rw [hgap]; exact hzero s hs hne) (by rw [hdiff]; exact hv) hother₁ hR₁
  refine ⟨A, hA0, hAd, hAu, hPA, C, fun T hT ↦ ?_⟩
  have h := hC T hT
  have hsI : sₛ ∈ Icc (0 : ℝ) 1 := ⟨hs0.le, hs1.le⟩
  rw [hdiff, frame_deriv_winding_shift hPP hsum hP hH hlam (hAu sₛ hsI) (hPA sₛ hsI) mm hpq hmpq,
    ← norm_frame_roundedClock_shift hPP hH hAu hPA hA0 mm T hT p q] at h
  exact h

set_option maxHeartbeats 1600000 in
/-- **Theorem `lz` (lz.tex) for the winding fold: the transition amplitude, the evolution's transitions, and the
lower bounds of both norm displays.** Hypotheses of `lz_amplitude_winding` and simple spectrum on `[0, 1]`. With
`L_T = g/(|k|√(2π|v|T))`, there is `C` such that for every integer `T ≥ 1` and every evolution `U` of `H(t/T)`:
(i) `| |(A(1)^† V(T))_pq| − L_T | ≤ C(2 + log T)/T`; (ii) `|(A(1)^† U(T))_ab| ≤ C(2 + log T)/T` for `a ≠ b`;
(iii) `L_T − ‖V(T) − e^{iθ} U(T)‖ ≤ C(2 + log T)/T` for every real `θ`. -/
theorem lz_hamiltonian_winding [NeZero d] {P : Fin d → ℝ → 𝕄} {H : ℝ → 𝕄} {lam : ℝ → Fin d → ℝ}
    (hPh : ∀ r s, (P r s).IsHermitian) (hPP : ∀ r r' s, P r s * P r' s = if r = r' then P r s else 0)
    (hsum : ∀ s, ∑ r, P r s = 1) (hP : ∀ r, ContDiff ℝ 3 (P r)) (hP0 : ∀ r, P r 0 = single r r 1)
    (hH : ∀ s, H s = ∑ r, ((lam s r : ℝ) : ℂ) • P r s) (hlam : ∀ r, ContDiff ℝ 4 fun s ↦ lam s r)
    (hsimple : ∀ l m, l ≠ m → ∀ s ∈ Icc (0 : ℝ) 1, lam s l ≠ lam s m)
    {p q : Fin d} (hpq : p ≠ q) (n : Fin d → ℤ) {k : ℤ} (hk : k ≠ 0) (hnk : n p - n q = k)
    {sₛ : ℝ} (hs0 : 0 < sₛ) (hs1 : sₛ < 1)
    (hcross : lam sₛ p - lam sₛ q = 2 * π * k)
    (hzero : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ sₛ → lam s p - lam s q ≠ 2 * π * k)
    (hv : deriv (fun s ↦ lam s p - lam s q) sₛ ≠ 0)
    (hother : ∀ l m, l ≠ m → ¬(l = p ∧ m = q) → ¬(l = q ∧ m = p) → ∀ s ∈ Icc (0 : ℝ) 1,
      lam s l - 2 * π * n l ≠ lam s m - 2 * π * n m)
    {R : ℝ} (hR : FoldFirstOrder (windingFold P H n) R) :
    ∃ A : ℝ → 𝕄, A 0 = 1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt A (katoGen P (fun r ↦ deriv (P r)) s * A s) s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ r, P r s * A s = A s * single r r 1) ∧
      ∃ C : ℝ, ∀ T : ℕ, 1 ≤ T →
        |‖(star (A 1) * (evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)))) p q‖ -
          ‖(star (A sₛ) * deriv H sₛ * A sₛ) p q‖ /
            (|(k : ℝ)| * √(2 * π * |deriv (fun s ↦ lam s p - lam s q) sₛ| * T))| ≤
          C * (2 + Real.log T) / T ∧
        ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ H (t / T)) U 0 T →
          (∀ a b, a ≠ b → ‖(star (A 1) * U T) a b‖ ≤ C * (2 + Real.log T) / T) ∧
          ∀ θ : ℝ, ‖(star (A sₛ) * deriv H sₛ * A sₛ) p q‖ /
              (|(k : ℝ)| * √(2 * π * |deriv (fun s ↦ lam s p - lam s q) sₛ| * T)) -
            ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) - cexp (θ * I) • U T‖ ≤
            C * (2 + Real.log T) / T := by
  obtain ⟨A, hA0, hAd, hAu, hPA, C₁, h1⟩ := lz_amplitude_winding hPh hPP hsum hP hP0 hH hlam hpq n hk hnk
    hs0 hs1 hcross hzero hv hother hR
  obtain ⟨C₂, h2⟩ := lz_evolution_offdiag hPh hPP hsum hP hH hlam hsimple hAd hA0 hAu hPA
  refine ⟨A, hA0, hAd, hAu, hPA, |C₁| + |C₂|, fun T hT ↦ ?_⟩
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hℓ : 0 ≤ 2 + Real.log (T : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ T by exact_mod_cast hT); linarith
  have hC1 : C₁ * (2 + Real.log T) / T ≤ (|C₁| + |C₂|) * (2 + Real.log T) / T :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))) hℓ) hT0.le
  have hC2 : C₂ * (2 + Real.log T) / T ≤ (|C₁| + |C₂|) * (2 + Real.log T) / T :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))) hℓ) hT0.le
  have hsplit : C₁ * (2 + Real.log T) / T + C₂ * (2 + Real.log T) / T =
      (C₁ + C₂) * (2 + Real.log T) / T := by ring
  have hC12 : (C₁ + C₂) * (2 + Real.log T) / T ≤ (|C₁| + |C₂|) * (2 + Real.log T) / T :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add (le_abs_self _) (le_abs_self _)) hℓ)
      hT0.le
  have hamp := h1 T hT
  refine ⟨hamp.trans hC1, fun U hU ↦ ⟨fun a b hab ↦ (h2 T (by exact_mod_cast hT) U hU a b hab).trans hC2,
    fun θ ↦ ?_⟩⟩
  have hev := h2 T (by exact_mod_cast hT) U hU p q hpq
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hA1 : star (A 1) * A 1 = 1 := hAu 1 h1I
  have hAu1 : A 1 ∈ unitary 𝕄 := Unitary.mem_iff.mpr ⟨hA1, mul_eq_one_comm.mp hA1⟩
  set V := evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) with hVdef
  have hn : ‖(star (A 1) * (V - cexp (θ * I) • U T)) p q‖ ≤ ‖V - cexp (θ * I) • U T‖ := by
    refine (norm_entry_le_l2 _ p q).trans ?_
    rw [CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hAu1)]
  have he : (star (A 1) * (V - cexp (θ * I) • U T)) p q =
      (star (A 1) * V) p q - cexp (θ * I) * (star (A 1) * U T) p q := by
    simp [Matrix.mul_sub]
  have hc : ‖cexp (θ * I) * (star (A 1) * U T) p q‖ = ‖(star (A 1) * U T) p q‖ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hlow : ‖(star (A 1) * V) p q‖ - ‖(star (A 1) * U T) p q‖ ≤ ‖V - cexp (θ * I) • U T‖ := by
    rw [← hc]
    exact (norm_sub_norm_le _ _).trans (he ▸ hn)
  have hamp' := (abs_le.mp hamp).1
  linarith

/-- The eigenvalues of a Hermitian spectral sum `Σ_r μ_r P_r` are among the `μ_r`. -/
theorem eigenvalue_of_spectral_sum {P : Fin d → 𝕄} (hPP : ∀ r r', P r * P r' = if r = r' then P r else 0)
    (hsum : ∑ r, P r = 1) (μ : Fin d → ℝ) {X : 𝕄} (hX : X.IsHermitian)
    (hXe : X = ∑ r, ((μ r : ℝ) : ℂ) • P r) (i : Fin d) : ∃ r, hX.eigenvalues i = μ r := by
  have hev : X *ᵥ ⇑(hX.eigenvectorBasis i) = ((hX.eigenvalues i : ℝ) : ℂ) • ⇑(hX.eigenvectorBasis i) :=
    hX.mulVec_eigenvectorBasis i
  have hv0 : (⇑(hX.eigenvectorBasis i) : Fin d → ℂ) ≠ 0 := by
    intro h
    apply hX.eigenvectorBasis.orthonormal.ne_zero i
    apply WithLp.ofLp_injective (p := 2)
    rw [h, WithLp.ofLp_zero]
  have hPX : ∀ t, P t * X = ((μ t : ℝ) : ℂ) • P t := by
    intro t
    rw [hXe, Finset.mul_sum]
    simp_rw [Matrix.mul_smul, hPP]
    rw [Finset.sum_eq_single t (fun r _ hr ↦ by rw [if_neg (Ne.symm hr), smul_zero])
      (fun h ↦ absurd (Finset.mem_univ t) h), if_pos rfl]
  by_contra hne
  push_neg at hne
  apply hv0
  have hz : ∀ t, P t *ᵥ ⇑(hX.eigenvectorBasis i) = 0 := by
    intro t
    have h1 := congrArg (fun w ↦ P t *ᵥ w) hev
    simp only [mulVec_mulVec, hPX, Matrix.smul_mulVec, mulVec_smul] at h1
    have h2 : (((hX.eigenvalues i : ℝ) : ℂ) - ((μ t : ℝ) : ℂ)) • (P t *ᵥ ⇑(hX.eigenvectorBasis i)) = 0 := by
      rw [sub_smul, ← h1, sub_self]
    have hc : ((hX.eigenvalues i : ℝ) : ℂ) - ((μ t : ℝ) : ℂ) ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast hne t
    exact (smul_eq_zero.mp h2).resolve_left hc
  have h1 : (1 : 𝕄) *ᵥ ⇑(hX.eigenvectorBasis i) = 0 := by
    rw [← hsum, Matrix.sum_mulVec]
    exact Finset.sum_eq_zero fun t _ ↦ hz t
  simpa using h1

/-- **The cut gives the winding fold's first-order bound** (the earlier paper's Theorem 4.4 applied to the fold).
Spectral data as in `lz_amplitude_hamiltonian`; a winding vector `n` and a cut: `λ_r(s) − 2πn_r ∈ [a(s), a(s) + w]`
for all `r` and `s ∈ [0, 1]`, `w < 2π`. Then `FoldFirstOrder F R` for the winding fold `F = H − 2πΣ n_r P_r`, with
`R` depending only on `w` and `F`. -/
theorem foldFirstOrder_winding_of_cut [NeZero d] {P : Fin d → ℝ → 𝕄} {H : ℝ → 𝕄} {lam : ℝ → Fin d → ℝ}
    (hPh : ∀ r s, (P r s).IsHermitian) (hPP : ∀ r r' s, P r s * P r' s = if r = r' then P r s else 0)
    (hsum : ∀ s, ∑ r, P r s = 1) (hP : ∀ r, ContDiff ℝ 3 (P r))
    (hH : ∀ s, H s = ∑ r, ((lam s r : ℝ) : ℂ) • P r s) (hlam : ∀ r, ContDiff ℝ 4 fun s ↦ lam s r)
    (n : Fin d → ℤ) (a : ℝ → ℝ) {w : ℝ} (hw : w < 2 * π)
    (hcut : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r, lam s r - 2 * π * n r ∈ Icc (a s) (a s + w)) :
    ∃ R : ℝ, FoldFirstOrder (windingFold P H n) R := by
  set F := windingFold P H n with hFdef
  have hFe : ∀ s, F s = ∑ r, ((lam s r - 2 * π * n r : ℝ) : ℂ) • P r s := by
    intro s
    simp only [hFdef, windingFold, hH s, Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib]
  have hFg : ∀ s, (F s).IsHermitian := by
    intro s
    rw [hFe s]
    have he := fun r ↦ (hPh r s).eq
    simp only [Matrix.IsHermitian, conjTranspose_sum, conjTranspose_smul, he, Complex.star_def,
      Complex.conj_ofReal]
  have hFc : ContDiff ℝ 3 F := by
    rw [show F = fun s ↦ ∑ r, ((lam s r - 2 * π * n r : ℝ) : ℂ) • P r s from funext hFe]
    exact ContDiff.sum fun r _ ↦
      (Complex.ofRealCLM.contDiff.comp (((hlam r).of_le (by norm_num)).sub contDiff_const)).smul (hP r)
  have hD2 : ContDiff ℝ (1 : ℕ) (deriv (deriv F)) :=
    contDiff_deriv_of_succ (contDiff_deriv_of_succ (by simpa using hFc))
  have hD1 : ContDiff ℝ (2 : ℕ) (deriv F) := contDiff_deriv_of_succ (by simpa using hFc)
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    (f := deriv (deriv F)) hD2.continuous.continuousOn
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F (deriv F s) (Icc 0 1) s := fun s _ ↦
    ((hFc.differentiable (by norm_num) s).hasDerivAt).hasDerivWithinAt
  have hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv F t - deriv F s‖ ≤ L * |t - s| := by
    intro s hs t ht
    rw [← Real.norm_eq_abs]
    exact (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun x _ ↦ hD1.differentiable (by norm_num) x) hL hs ht
  have hF : ∀ s ∈ Icc (0 : ℝ) 1, (F s).IsHermitian := fun s _ ↦ hFg s
  have hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) r r',
      |(hF s hs).eigenvalues r - (hF s hs).eigenvalues r'| ≤ w := by
    intro s hs r r'
    obtain ⟨t, ht⟩ := eigenvalue_of_spectral_sum (P := fun r ↦ P r s) (fun r r' ↦ hPP r r' s) (hsum s)
      (fun r ↦ lam s r - 2 * π * n r) (hF s hs) (hFe s) r
    obtain ⟨t', ht'⟩ := eigenvalue_of_spectral_sum (P := fun r ↦ P r s) (fun r r' ↦ hPP r r' s) (hsum s)
      (fun r ↦ lam s r - 2 * π * n r) (hF s hs) (hFe s) r'
    rw [ht, ht', abs_le]
    have h1 := hcut s hs t
    have h2 := hcut s hs t'
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  exact ⟨_, foldFirstOrder_of_width hFg hF hw hwidth hd hlip⟩

set_option maxHeartbeats 1600000 in
/-- **Theorem `lz` (lz.tex) from the spectral data and the cut, with no first-order hypothesis.** Spectral data
(`H = Σ_r λ_r P_r`, `P_r` Hermitian, orthogonal, summing to `1`, `C³`, `P_r(0) = E_rr`; `λ_r ∈ C⁴`), simple
spectrum on `[0, 1]`, a cut `λ_r − 2πn_r ∈ [a(s), a(s) + w]` (`w < 2π`, `n ∈ ℤ^d`), a selected pair with
`n_p − n_q = k ≠ 0` crossing once and transversally (`λ_p(s_*) − λ_q(s_*) = 2πk`, `s_* ∈ (0, 1)`,
`v = (λ_p − λ_q)'(s_*) ≠ 0`), and every other folded gap nonzero on `[0, 1]`. Conclusion: displays (i)–(iii) of
`lz_hamiltonian_winding`. -/
theorem lz_hamiltonian_cut [NeZero d] {P : Fin d → ℝ → 𝕄} {H : ℝ → 𝕄} {lam : ℝ → Fin d → ℝ}
    (hPh : ∀ r s, (P r s).IsHermitian) (hPP : ∀ r r' s, P r s * P r' s = if r = r' then P r s else 0)
    (hsum : ∀ s, ∑ r, P r s = 1) (hP : ∀ r, ContDiff ℝ 3 (P r)) (hP0 : ∀ r, P r 0 = single r r 1)
    (hH : ∀ s, H s = ∑ r, ((lam s r : ℝ) : ℂ) • P r s) (hlam : ∀ r, ContDiff ℝ 4 fun s ↦ lam s r)
    (hsimple : ∀ l m, l ≠ m → ∀ s ∈ Icc (0 : ℝ) 1, lam s l ≠ lam s m)
    (n : Fin d → ℤ) (a : ℝ → ℝ) {w : ℝ} (hw : w < 2 * π)
    (hcut : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r, lam s r - 2 * π * n r ∈ Icc (a s) (a s + w))
    {p q : Fin d} (hpq : p ≠ q) {k : ℤ} (hk : k ≠ 0) (hnk : n p - n q = k)
    {sₛ : ℝ} (hs0 : 0 < sₛ) (hs1 : sₛ < 1)
    (hcross : lam sₛ p - lam sₛ q = 2 * π * k)
    (hzero : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ sₛ → lam s p - lam s q ≠ 2 * π * k)
    (hv : deriv (fun s ↦ lam s p - lam s q) sₛ ≠ 0)
    (hother : ∀ l m, l ≠ m → ¬(l = p ∧ m = q) → ¬(l = q ∧ m = p) → ∀ s ∈ Icc (0 : ℝ) 1,
      lam s l - 2 * π * n l ≠ lam s m - 2 * π * n m) :
    ∃ A : ℝ → 𝕄, A 0 = 1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt A (katoGen P (fun r ↦ deriv (P r)) s * A s) s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ r, P r s * A s = A s * single r r 1) ∧
      ∃ C : ℝ, ∀ T : ℕ, 1 ≤ T →
        |‖(star (A 1) * (evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)))) p q‖ -
          ‖(star (A sₛ) * deriv H sₛ * A sₛ) p q‖ /
            (|(k : ℝ)| * √(2 * π * |deriv (fun s ↦ lam s p - lam s q) sₛ| * T))| ≤
          C * (2 + Real.log T) / T ∧
        ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ H (t / T)) U 0 T →
          (∀ a b, a ≠ b → ‖(star (A 1) * U T) a b‖ ≤ C * (2 + Real.log T) / T) ∧
          ∀ θ : ℝ, ‖(star (A sₛ) * deriv H sₛ * A sₛ) p q‖ /
              (|(k : ℝ)| * √(2 * π * |deriv (fun s ↦ lam s p - lam s q) sₛ| * T)) -
            ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) - cexp (θ * I) • U T‖ ≤
            C * (2 + Real.log T) / T := by
  obtain ⟨R, hR⟩ := foldFirstOrder_winding_of_cut hPh hPP hsum hP hH hlam n a hw hcut
  exact lz_hamiltonian_winding hPh hPP hsum hP hP0 hH hlam hsimple hpq n hk hnk hs0 hs1 hcross hzero hv
    hother hR

end RoundedClocksExt.LZ
