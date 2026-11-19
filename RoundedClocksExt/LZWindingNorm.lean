/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.LZWinding

/-!
# Theorem `lz` for the winding fold: the upper norm bound and all displays

`lz_norm_upper_winding` is `lz_norm_upper` for the paper's winding fold `F = H − 2πΣ n_r P_r` (`n_p − n_q = k`). The
fold side of the argument runs for `H₁ = H − 2πΣ m_r P_r`, `m = n − k e_p` (whose selected fold is `F`); the
evolution side runs for `H` itself. The bridge is `winding_op_bound`: the operator comparison of the rounded clock of
`H₁` with its fold propagator transfers to `H`, with fold phase `N = diag(e^{−iπ n_r})`, since
`V_H = A(1) M A(1)^† V_{H₁} M` (`M = diag(e^{−iπ m_r})`, `roundedClock_shift_eq`) and `e^{−iTΛ₁(1)} = e^{−iTΛ(1)}`
for integer `T`.

* `lz_theorem_winding`: all three displays of Theorem `lz` with `FoldFirstOrder F R`;
* `lz_theorem_cut`: all three displays from the spectral data and the cut, no first-order hypothesis.
-/

@[expose] public section

open scoped BigOperators Topology ContDiff Matrix.Norms.L2Operator
open Complex Set Real Matrix Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt.LZ

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The selected fold of `H − 2πΣ (n_r − k[r = p]) P_r` is the winding fold `H − 2πΣ n_r P_r`. -/
theorem windingFold_shift_selected (P : Fin d → ℝ → 𝕄) (H : ℝ → 𝕄) (p : Fin d) (n : Fin d → ℤ) (k : ℤ) :
    (fun s ↦ windingFold P H (fun r ↦ n r - if r = p then k else 0) s - ((2 * π * k : ℝ) : ℂ) • P p s) =
      windingFold P H n := by
  funext s
  have e : ∀ r, ((2 * π * n r : ℝ) : ℂ) • P r s =
      ((2 * π * ((n r - if r = p then k else 0 : ℤ) : ℝ) : ℝ) : ℂ) • P r s +
        (if r = p then ((2 * π * k : ℝ) : ℂ) • P r s else 0) := by
    intro r
    by_cases h : r = p
    · subst h
      simp only [↓reduceIte]
      rw [← add_smul]
      congr 1; push_cast; ring
    · simp [h]
  simp only [windingFold]
  rw [Finset.sum_congr rfl fun r _ ↦ e r, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  abel

theorem foldPhase_mul_foldPhase (a b : Fin d → ℤ) : (foldPhase a * foldPhase b : 𝕄) = foldPhase (a + b) := by
  simp only [foldPhase, diagonal_mul_diagonal]
  congr 1
  funext r
  rw [← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply]
  push_cast
  ring

theorem lzPrim_shift {lam : ℝ → Fin d → ℝ} (hc : ∀ r, Continuous fun s ↦ lam s r) (m : Fin d → ℤ) (s : ℝ)
    (r : Fin d) : lzPrim (fun s r ↦ lam s r - 2 * π * m r) s r = lzPrim lam s r - 2 * π * m r * s := by
  simp only [lzPrim]
  rw [intervalIntegral.integral_sub ((hc r).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  ring

/-- `V_H(T) = A(1) M A(1)^† V_{H − 2πΣ m_r P_r}(T) M`, `M = diag(e^{−iπ m_r})`, in Kato's frame. -/
theorem roundedClock_shift_eq {P : Fin d → ℝ → 𝕄} {H : ℝ → 𝕄} {lam : ℝ → Fin d → ℝ}
    (hPP : ∀ r r' s, P r s * P r' s = if r = r' then P r s else 0)
    (hH : ∀ s, H s = ∑ r, ((lam s r : ℝ) : ℂ) • P r s) {A : ℝ → 𝕄}
    (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hPA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r, P r s * A s = A s * single r r 1) (hA0 : A 0 = 1)
    (m : Fin d → ℤ) (N : ℕ) :
    evol (H 1) (1 / 2) * (unitProduct H (N + 1)).1 * evol (H 0) (-(1 / 2)) =
      A 1 * foldPhase m * star (A 1) * (evol (windingFold P H m 1) (1 / 2) *
        (unitProduct (windingFold P H m) (N + 1)).1 * evol (windingFold P H m 0) (-(1 / 2))) * foldPhase m := by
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
  have hfold := roundedClock_fold hHF hFQ hQ N
  have hA1 : star (A 1) * A 1 = 1 := hAu 1 h1
  have hE1 : NormedSpace.exp ((-(π * I)) • Q 1) = A 1 * foldPhase m * star (A 1) := by
    rw [hQf 1 h1, exp_fold_phase (A 1) hA1 m]
  have hE0 : NormedSpace.exp ((-(π * I)) • Q 0) = foldPhase m := by
    have h := exp_fold_phase (1 : 𝕄) (by simp) m
    simp only [one_mul, star_one, mul_one] at h
    rw [hQf 0 h0, hA0, one_mul, star_one, mul_one, h]
  rw [hfold, hE1, hE0]

/-- **The fold comparison transfers from `H₁` to `H`.** With `m = n − k e_p` and `H₁ = H − 2πΣ m_r P_r`, a bound
`‖V_{H₁}(T) − A(1) e^{−iTΛ₁(1)} (N_k Z̃ N_k)‖ ≤ R/T` (`N_k = diag(e^{−iπ k[r = p]})`, `Λ₁ = ∫ λ₁`) gives
`‖V_H(T) − A(1) e^{−iTΛ(1)} (N Z̃ N)‖ ≤ R/T` with `N = diag(e^{−iπ n_r})`. -/
theorem winding_op_bound {P : Fin d → ℝ → 𝕄} {H : ℝ → 𝕄} {lam : ℝ → Fin d → ℝ}
    (hPP : ∀ r r' s, P r s * P r' s = if r = r' then P r s else 0)
    (hH : ∀ s, H s = ∑ r, ((lam s r : ℝ) : ℂ) • P r s) (hlamc : ∀ r, Continuous fun s ↦ lam s r)
    {A : ℝ → 𝕄} (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hPA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r, P r s * A s = A s * single r r 1) (hA0 : A 0 = 1)
    (p : Fin d) (n : Fin d → ℤ) (k : ℤ) (N : ℕ) (Zt1 : 𝕄) {R : ℝ}
    (hop : ‖evol (windingFold P H (fun r ↦ n r - if r = p then k else 0) 1) (1 / 2) *
        (unitProduct (windingFold P H (fun r ↦ n r - if r = p then k else 0)) (N + 1)).1 *
        evol (windingFold P H (fun r ↦ n r - if r = p then k else 0) 0) (-(1 / 2)) -
      A 1 * phaseDiag ((N + 1 : ℕ) : ℝ)
        (fun r ↦ -lzPrim (fun s r ↦ lam s r - 2 * π * ((n r - if r = p then k else 0 : ℤ) : ℝ)) 1 r) *
        (foldPhase (aliasVec p k) * Zt1 * foldPhase (aliasVec p k))‖ ≤ R / (N + 1 : ℕ)) :
    ‖evol (H 1) (1 / 2) * (unitProduct H (N + 1)).1 * evol (H 0) (-(1 / 2)) -
      A 1 * phaseDiag ((N + 1 : ℕ) : ℝ) (fun r ↦ -lzPrim lam 1 r) * (foldPhase n * Zt1 * foldPhase n)‖ ≤
      R / (N + 1 : ℕ) := by
  set mm : Fin d → ℤ := fun r ↦ n r - if r = p then k else 0 with hmm
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hA1 : star (A 1) * A 1 = 1 := hAu 1 h1
  set E : 𝕄 := phaseDiag ((N + 1 : ℕ) : ℝ) (fun r ↦ -lzPrim lam 1 r) with hEdef
  have hE : (phaseDiag ((N + 1 : ℕ) : ℝ)
      (fun r ↦ -lzPrim (fun s r ↦ lam s r - 2 * π * ((mm r : ℤ) : ℝ)) 1 r) : 𝕄) = E := by
    rw [hEdef, ← phaseDiag_fold (N + 1) (fun r ↦ lzPrim lam 1 r) mm]
    congr 1
    funext r
    rw [lzPrim_shift hlamc mm 1 r, mul_one]
  rw [hE] at hop
  set M : 𝕄 := foldPhase mm with hMdef
  set Nk : 𝕄 := foldPhase (aliasVec p k) with hNkdef
  have hsum : mm + aliasVec p k = n := by
    funext r
    simp only [Pi.add_apply, hmm, aliasVec]
    split_ifs <;> ring
  have hMN : M * Nk = foldPhase n := by rw [hMdef, hNkdef, foldPhase_mul_foldPhase, hsum]
  have hNM : Nk * M = foldPhase n := by rw [hMdef, hNkdef, foldPhase_mul_foldPhase, add_comm, hsum]
  have hcomm : M * E = E * M := by
    have h := foldPhase_comm_phaseDiag mm ((N + 1 : ℕ) : ℝ) (fun r ↦ -lzPrim lam 1 r) 1
    simpa only [mul_one] using h
  have hX : A 1 * E * (foldPhase n * Zt1 * foldPhase n) =
      A 1 * M * star (A 1) * (A 1 * E * (Nk * Zt1 * Nk)) * M := by
    rw [show foldPhase n * Zt1 * foldPhase n = M * Nk * Zt1 * (Nk * M) by rw [hMN, hNM]]
    simp only [mul_assoc]
    rw [← mul_assoc (star (A 1)) (A 1), hA1, one_mul, ← mul_assoc M E, hcomm]
    simp only [mul_assoc]
  rw [roundedClock_shift_eq hPP hH hAu hPA hA0 mm N, hX, ← sub_mul, ← mul_sub]
  have hMu : star M * M = 1 := by rw [hMdef, star_foldPhase, foldPhase_mul_self]
  have hnM : ‖M‖ ≤ 1 := norm_le_one_of_star_mul_self hMu
  have hnA : ‖A 1‖ ≤ 1 := norm_le_one_of_star_mul_self hA1
  have hnP : ‖A 1 * M * star (A 1)‖ ≤ 1 := by
    calc ‖A 1 * M * star (A 1)‖ ≤ ‖A 1‖ * ‖M‖ * ‖star (A 1)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * 1 * 1 := by rw [norm_star]; gcongr
      _ = 1 := by ring
  calc _ ≤ ‖A 1 * M * star (A 1)‖ * ‖evol (windingFold P H mm 1) (1 / 2) *
        (unitProduct (windingFold P H mm) (N + 1)).1 * evol (windingFold P H mm 0) (-(1 / 2)) -
        A 1 * E * (Nk * Zt1 * Nk)‖ * ‖M‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖evol (windingFold P H mm 1) (1 / 2) *
        (unitProduct (windingFold P H mm) (N + 1)).1 * evol (windingFold P H mm 0) (-(1 / 2)) -
        A 1 * E * (Nk * Zt1 * Nk)‖ * 1 := by gcongr
    _ ≤ R / (N + 1 : ℕ) := by rw [one_mul, mul_one]; exact hop

set_option maxHeartbeats 6400000 in
/-- **Theorem `lz`, upper half of the second display, for the winding fold.** Hypotheses of `lz_hamiltonian_winding`.
There is `C` such that for every integer `T ≥ 1` and every evolution `U` of `H(t/T)`,
`‖V(T) − U(T)‖ ≤ g/(|k|√(2π|v|T)) + C(2 + log T)/T`, `g = |(A^† H' A)_pq(s_*)|` in Kato's frame `A`. -/
theorem lz_norm_upper_winding [NeZero d] {P : Fin d → ℝ → 𝕄} {H : ℝ → 𝕄} {lam : ℝ → Fin d → ℝ}
    (hPh : ∀ r s, (P r s).IsHermitian) (hPP : ∀ r r' s, P r s * P r' s = if r = r' then P r s else 0)
    (hsum : ∀ s, ∑ r, P r s = 1) (hP : ∀ r, ContDiff ℝ 3 (P r)) (hP0 : ∀ r, P r 0 = single r r 1)
    (hH : ∀ s, H s = ∑ r, ((lam s r : ℝ) : ℂ) • P r s) (hlam : ∀ r, ContDiff ℝ 4 fun s ↦ lam s r)
    (hsimple : ∀ l m, l ≠ m → ∀ s ∈ Icc (0 : ℝ) 1, lam s l ≠ lam s m)
    {p q : Fin d} (hpq : p ≠ q) (n : Fin d → ℤ) {k : ℤ} (hk : k ≠ 0) (hnk : n p - n q = k) {sₛ : ℝ} (hs0 : 0 < sₛ) (hs1 : sₛ < 1)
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
      ∃ C : ℝ, ∀ T : ℕ, 1 ≤ T → ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ H (t / T)) U 0 T →
        ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) - U T‖ ≤
          ‖(star (A sₛ) * deriv H sₛ * A sₛ) p q‖ /
            (|(k : ℝ)| * √(2 * π * |deriv (fun s ↦ lam s p - lam s q) sₛ| * T)) +
          C * (2 + Real.log T) / T := by
  have hIcc : ∀ s ∈ Icc (0 : ℝ) 1, s ∈ Ioo (-1 : ℝ) 2 := fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsI : sₛ ∈ Icc (0 : ℝ) 1 := ⟨hs0.le, hs1.le⟩
  -- spectral data and derivatives
  set P' : Fin d → ℝ → 𝕄 := fun r ↦ deriv (P r) with hP'def
  set P'' : Fin d → ℝ → 𝕄 := fun r ↦ deriv (P' r) with hP''def
  have hP2 : ∀ r, ContDiff ℝ (2 : ℕ) (P' r) := fun r ↦ contDiff_deriv_of_succ (by simpa using hP r)
  have hP1 : ∀ r, ContDiff ℝ (1 : ℕ) (P'' r) := fun r ↦ contDiff_deriv_of_succ (by simpa using hP2 r)
  have hP' : ∀ r s, HasDerivAt (P r) (P' r s) s := fun r s ↦
    ((hP r).differentiable (by norm_num) s).hasDerivAt
  have hP'' : ∀ r s, HasDerivAt (P' r) (P'' r s) s := fun r s ↦
    ((hP2 r).differentiable (by norm_num) s).hasDerivAt
  have hP''c : ∀ r, Continuous (P'' r) := fun r ↦ (hP1 r).continuous
  have hP'c : ∀ r, Continuous (P' r) := fun r ↦ (hP2 r).continuous
  have hPc : ∀ r, Continuous (P r) := fun r ↦ (hP r).continuous
  set lam' : ℝ → Fin d → ℝ := fun s r ↦ deriv (fun s ↦ lam s r) s with hlam'def
  have hlamd : ∀ r s, HasDerivAt (fun s ↦ lam s r) (lam' s r) s := fun r s ↦
    ((hlam r).differentiable (by norm_num) s).hasDerivAt
  have hlamc : ∀ r, Continuous fun s ↦ lam s r := fun r ↦ (hlam r).continuous
  set Λ : ℝ → Fin d → ℝ := lzPrim lam with hΛdef
  have hΛ : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ Λ s r) (lam s r) s := fun r s _ ↦
    hasDerivAt_lzPrim hlamc r s
  have hΛ0 : ∀ r, Λ 0 r = 0 := lzPrim_zero lam
  -- the shifted Hamiltonian `H₁ = H − 2πΣ m_r P_r`, `m = n − k e_p`, whose selected fold is the winding fold
  set mm : Fin d → ℤ := fun r ↦ n r - if r = p then k else 0 with hmm
  have hmpq : mm p = mm q := by
    show n p - (if p = p then k else 0) = n q - (if q = p then k else 0)
    rw [if_pos rfl, if_neg (Ne.symm hpq)]; omega
  set lam₁ : ℝ → Fin d → ℝ := fun s r ↦ lam s r - 2 * π * mm r with hlam₁
  have hH₁ : ∀ s, windingFold P H mm s = ∑ r, ((lam₁ s r : ℝ) : ℂ) • P r s := by
    intro s
    simp only [windingFold, hH s, hlam₁, Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib]
  have hlam₁c : ∀ r, ContDiff ℝ 4 fun s ↦ lam₁ s r := fun r ↦ (hlam r).sub contDiff_const
  have hlam₁d : ∀ r s, HasDerivAt (fun s ↦ lam₁ s r) (lam' s r) s := fun r s ↦ (hlamd r s).sub_const _
  have hlam₁cont : ∀ r, Continuous fun s ↦ lam₁ s r := fun r ↦ (hlam₁c r).continuous
  have hgap₁ : ∀ s, lam₁ s p - lam₁ s q = lam s p - lam s q := fun s ↦ by simp only [hlam₁, hmpq]; ring
  have hcross₁ : lam₁ sₛ p - lam₁ sₛ q = 2 * π * k := by rw [hgap₁]; exact hcross
  have hother₁ : ∀ l m, l ≠ m → ¬(l = p ∧ m = q) → ¬(l = q ∧ m = p) → ∀ s ∈ Icc (0 : ℝ) 1,
      lam₁ s l - foldShift p k l ≠ lam₁ s m - foldShift p k m := by
    intro l m hlm h1 h2 s hs
    simp only [hlam₁, hmm, shift_foldShift]
    exact hother l m hlm h1 h2 s hs
  have hR₁ : FoldFirstOrder (fun s ↦ windingFold P H mm s - ((2 * π * k : ℝ) : ℂ) • P p s) R := by
    have e : (fun s ↦ windingFold P H mm s - ((2 * π * k : ℝ) : ℂ) • P p s) = windingFold P H n :=
      windingFold_shift_selected P H p n k
    rw [e]; exact hR
  set Λ₁ : ℝ → Fin d → ℝ := lzPrim lam₁ with hΛ₁def
  have hΛ₁ : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ Λ₁ s r) (lam₁ s r) s := fun r s _ ↦
    hasDerivAt_lzPrim hlam₁cont r s
  have hΛ₁0 : ∀ r, Λ₁ 0 r = 0 := lzPrim_zero lam₁
  -- the amplitude comparison and Kato's frame
  obtain ⟨A, hA0, hAd, hAu, hPA, hamp⟩ :=
    lz_product_amplitude_of_firstOrder hPh hPP hsum hP' hP'' hP''c hP0 hH₁ hlam₁d hΛ₁ hΛ₁0 hpq hcross₁ hR₁
  obtain ⟨B, hB0, hBd⟩ := kato_transport_open hPh hPP hsum hP' hP'c
  have hBA : ∀ s ∈ Icc (0 : ℝ) 1, B s = A s :=
    eqOn_of_linear_ode (kato_skew hPh hPP hsum hP') hAd (fun s hs ↦ hBd s (hIcc s hs)) hA0 hB0 hAu
  -- the coupling
  set α : Fin d → Fin d → ℝ → ℂ := cutCoupling P P' B with hαdef
  have hα2 : ∀ l m, ContDiff ℝ (2 : ℕ) (α l m) := fun l m ↦
    contDiff_cutCoupling (m := 2) (fun r ↦ by simpa using hP r) hBd l m
  have hαA : ∀ l m, ∀ s ∈ Icc (0 : ℝ) 1, α l m s = (star (A s) * katoGen P P' s * A s) l m := by
    intro l m s hs
    rw [hαdef, cutCoupling_eq l m hs, hBA s hs]
  set α' : Fin d → Fin d → ℝ → ℂ := fun l m ↦ deriv (α l m) with hα'def
  have hαd : ∀ l m s, HasDerivAt (α l m) (α' l m s) s := fun l m s ↦
    ((hα2 l m).differentiable (by norm_num) s).hasDerivAt
  have hα'c : ∀ l m, Continuous (α' l m) := fun l m ↦ (hα2 l m).continuous_deriv (by norm_num)
  have hαc : ∀ l m, Continuous (α l m) := fun l m ↦ (hα2 l m).continuous
  -- the phases
  set Φt : Fin d → Fin d → ℝ → ℝ := lzPhase Λ₁ p k with hΦtdef
  have hΦ5 : ∀ l m, ContDiff ℝ (5 : ℕ) (Φt l m) := fun l m ↦
    contDiff_lzPhase (fun r ↦ contDiff_lzPrim (m := 4) (fun r ↦ by simpa using hlam₁c r) r) p k l m
  set φt : Fin d → Fin d → ℝ → ℝ := fun l m ↦ deriv (Φt l m) with hφtdef
  set φt' : Fin d → Fin d → ℝ → ℝ := fun l m ↦ deriv (φt l m) with hφt'def
  have hφ4 : ∀ l m, ContDiff ℝ (4 : ℕ) (φt l m) := fun l m ↦ contDiff_deriv_of_succ (hΦ5 l m)
  have hΦd : ∀ l m s, HasDerivAt (Φt l m) (φt l m s) s := fun l m s ↦
    ((hΦ5 l m).differentiable (by norm_num) s).hasDerivAt
  have hφd : ∀ l m s, HasDerivAt (φt l m) (φt' l m s) s := fun l m s ↦
    ((hφ4 l m).differentiable (by norm_num) s).hasDerivAt
  have hφ'c : ∀ l m, Continuous (φt' l m) := fun l m ↦ (hφ4 l m).continuous_deriv (by norm_num)
  have hφoff : ∀ l m, l ≠ m → φt l m = fun s ↦ (lam₁ s l - foldShift p k l) - (lam₁ s m - foldShift p k m) :=
    fun l m h ↦ deriv_lzPhase_off hlam₁cont p k h
  have hfp : foldShift p k p = 2 * π * k := by simp [foldShift]
  have hfq : foldShift p k q = 0 := by simp [foldShift, Ne.symm hpq]
  have hφpq : φt p q = fun s ↦ (lam s p - lam s q) - 2 * π * k := by
    rw [hφoff p q hpq, hfp, hfq]; funext s; linarith [hgap₁ s]
  have hφqp : ∀ s, φt q p s = -φt p q s := by
    intro s; rw [hφoff q p (Ne.symm hpq), hφpq, hfp, hfq]; try dsimp only
    linarith [hgap₁ s]
  -- the stationary pair
  have hcr : deriv (Φt p q) sₛ = 0 := by
    show φt p q sₛ = 0
    rw [hφpq]; simp only; rw [hcross, sub_self]
  have hvv : deriv (deriv (Φt p q)) sₛ = deriv (fun s ↦ lam s p - lam s q) sₛ := by
    show deriv (φt p q) sₛ = _
    rw [hφpq]
    exact deriv_sub_const _
  have hv' : deriv (deriv (Φt p q)) sₛ ≠ 0 := hvv ▸ hv
  have hz : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ sₛ → deriv (Φt p q) s ≠ 0 := by
    intro s hs hne
    show φt p q s ≠ 0
    rw [hφpq]
    exact sub_ne_zero.2 (hzero s hs hne)
  have hΦpq2 : ContDiff ℝ 2 (Φt p q) := (hΦ5 p q).of_le (by norm_num)
  obtain ⟨hq, hd, c₀, hc₀, hcrit₀⟩ := stationary_phase_hyps_of_simple_zero hΦpq2 hsI hcr hv' hz
  -- critical-point bounds for every pair
  have hpair : ∀ l m : Fin d, ∃ c > 0, ∃ s₀ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      c * |s - s₀| ≤ |φt l m s| := by
    intro l m
    by_cases hlm : l = m
    · subst hlm
      refine ⟨1, one_pos, 0, ⟨le_rfl, zero_le_one⟩, fun s hs ↦ ?_⟩
      have e : φt l l s = s := (hasDerivAt_offDiagPhase_diag _ l s).deriv
      rw [e, sub_zero, one_mul]
    by_cases h1 : l = p ∧ m = q
    · obtain ⟨rfl, rfl⟩ := h1
      exact ⟨c₀, hc₀, sₛ, hsI, hcrit₀⟩
    by_cases h2 : l = q ∧ m = p
    · obtain ⟨rfl, rfl⟩ := h2
      exact ⟨c₀, hc₀, sₛ, hsI, fun s hs ↦ by rw [hφqp, abs_neg]; exact hcrit₀ s hs⟩
    have hcont : ContinuousOn (φt l m) (Icc 0 1) := (hφ4 l m).continuous.continuousOn
    obtain ⟨Γ, hΓ, hΓle⟩ := exists_gap_of_ne_zero hcont (fun s hs ↦ by
      rw [hφoff l m hlm]; exact sub_ne_zero.2 (hother₁ l m hlm h1 h2 s hs))
    exact ⟨Γ, hΓ, 0, ⟨le_rfl, zero_le_one⟩, crit_of_gap hΓ.le ⟨le_rfl, zero_le_one⟩ hΓle⟩
  choose cf hcf s0f hs0f hbf using hpair
  obtain ⟨c, hc, hcle⟩ := exists_pos_le_of_fintype (fun x : Fin d × Fin d ↦ cf x.1 x.2) (fun x ↦ hcf _ _)
  have hcritt : ∀ l m, ∀ s ∈ Icc (0 : ℝ) 1, c * |s - s0f l m| ≤ |φt l m s| := fun l m s hs ↦
    (mul_le_mul_of_nonneg_right (hcle (l, m)) (abs_nonneg _)).trans (hbf l m s hs)
  -- sup bounds
  obtain ⟨Mα, hMα⟩ := exists_bound_Icc_of_fintype (fun x : Fin d × Fin d ↦ α x.1 x.2) (fun x ↦ hαc _ _)
  obtain ⟨Mα', hMα'⟩ := exists_bound_Icc_of_fintype (fun x : Fin d × Fin d ↦ α' x.1 x.2) (fun x ↦ hα'c _ _)
  obtain ⟨M, hM⟩ := exists_bound_Icc_of_fintype (fun x : Fin d × Fin d ↦ φt' x.1 x.2) (fun x ↦ hφ'c _ _)
  have hMt : ∀ l m, ∀ s ∈ Icc (0 : ℝ) 1, |φt' l m s| ≤ M := fun l m s hs ↦ by
    simpa [Real.norm_eq_abs] using hM (l, m) s hs
  -- the coupling at the crossing
  have hH'eq : deriv H sₛ = ∑ r, (((lam' sₛ r : ℝ) : ℂ) • P r sₛ + ((lam sₛ r : ℝ) : ℂ) • P' r sₛ) :=
    (hasDerivAt_spectral_sum hP' hH (fun r ↦ hlamd r sₛ)).deriv
  have hg : ‖α p q sₛ‖ = ‖(star (A sₛ) * deriv H sₛ * A sₛ) p q‖ / (2 * π * |(k : ℝ)|) := by
    rw [hαA p q sₛ hsI]
    exact kato_coupling_at_crossing hPP hsum hP' (hAu sₛ hsI) (hPA sₛ hsI) hH'eq hpq hk hcross
  have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  -- continuity and Hermiticity for the evolutions
  have hHc : Continuous H := by
    rw [show H = fun s ↦ ∑ r, ((lam s r : ℝ) : ℂ) • P r s from funext hH]
    exact continuous_finset_sum _ fun r _ ↦ (Complex.continuous_ofReal.comp (hlamc r)).smul (hPc r)
  have hHh : ∀ s, (H s).IsHermitian := by
    intro s
    rw [hH s]
    have he := fun r ↦ (hPh r s).eq
    simp only [Matrix.IsHermitian, conjTranspose_sum, conjTranspose_smul, he, Complex.star_def,
      Complex.conj_ofReal]
  have hHth : ∀ s, (windingFold P H mm s - ((2 * π * k : ℝ) : ℂ) • P p s).IsHermitian := fun s ↦
    (aliased_shift hPh hPP hH₁ hpq k hcross₁ s).2.1
  have hH₁c : Continuous (windingFold P H mm) := by
    rw [show windingFold P H mm = fun s ↦ ∑ r, ((lam₁ s r : ℝ) : ℂ) • P r s from funext hH₁]
    exact continuous_finset_sum _ fun r _ ↦ (Complex.continuous_ofReal.comp (hlam₁cont r)).smul (hPc r)
  have hH₁h : ∀ s, (windingFold P H mm s).IsHermitian := by
    intro s
    rw [hH₁ s]
    have he := fun r ↦ (hPh r s).eq
    simp only [Matrix.IsHermitian, conjTranspose_sum, conjTranspose_smul, he, Complex.star_def,
      Complex.conj_ofReal]
  refine ⟨A, hA0, hAd, hAu, hPA, ?_⟩
  have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hαc' : ∀ l m, Continuous (α l m) := hαc
  have hΦc : ∀ l m, Continuous (Φt l m) := fun l m ↦ (hΦ5 l m).continuous
  -- unfolded phases (the evolution's frame)
  have hΛ5 : ∀ r, ContDiff ℝ (5 : ℕ) (fun s ↦ Λ s r) := fun r ↦
    contDiff_lzPrim (m := 4) (fun r ↦ by simpa using hlam r) r
  set Ψ : Fin d → Fin d → ℝ → ℝ := evolPhase Λ with hΨdef
  have hΨoff : ∀ l m, l ≠ m → Ψ l m = fun s ↦ Λ s l - Λ s m := fun l m h ↦ by
    funext s; simp [hΨdef, evolPhase, offDiagPhase, h]
  have hΨdiag : ∀ l, Ψ l l = fun s ↦ s ^ 2 / 2 := fun l ↦ by
    funext s; simp [hΨdef, evolPhase, offDiagPhase]
  have hΨ5 : ∀ l m, ContDiff ℝ (5 : ℕ) (Ψ l m) := by
    intro l m
    by_cases h : l = m
    · subst h; rw [hΨdiag]; exact (contDiff_id.pow 2).div_const 2
    · rw [hΨoff l m h]; exact (hΛ5 l).sub (hΛ5 m)
  set ψ : Fin d → Fin d → ℝ → ℝ := fun l m ↦ deriv (Ψ l m) with hψdef
  set ψ' : Fin d → Fin d → ℝ → ℝ := fun l m ↦ deriv (ψ l m) with hψ'def
  have hψ4 : ∀ l m, ContDiff ℝ (4 : ℕ) (ψ l m) := fun l m ↦ contDiff_deriv_of_succ (hΨ5 l m)
  have hΨd : ∀ l m s, HasDerivAt (Ψ l m) (ψ l m s) s := fun l m s ↦
    ((hΨ5 l m).differentiable (by norm_num) s).hasDerivAt
  have hψd : ∀ l m s, HasDerivAt (ψ l m) (ψ' l m s) s := fun l m s ↦
    ((hψ4 l m).differentiable (by norm_num) s).hasDerivAt
  have hψ'c : ∀ l m, Continuous (ψ' l m) := fun l m ↦ (hψ4 l m).continuous_deriv (by norm_num)
  have hΨc : ∀ l m, Continuous (Ψ l m) := fun l m ↦ (hΨ5 l m).continuous
  have hψoff : ∀ l m, l ≠ m → ψ l m = fun s ↦ lam s l - lam s m := by
    intro l m h
    funext s
    show deriv (Ψ l m) s = _
    rw [hΨoff l m h]
    exact ((hasDerivAt_lzPrim hlamc l s).sub (hasDerivAt_lzPrim hlamc m s)).deriv
  have hψdiag : ∀ l s, ψ l l s = s := fun l s ↦ by
    show deriv (Ψ l l) s = s
    rw [hΨdiag]
    exact ((hasDerivAt_pow 2 s).div_const 2).deriv.trans (by ring)
  have hgap1 : ∀ x : Fin d × Fin d, ∃ Γ > 0, x.1 ≠ x.2 → ∀ s ∈ Icc (0 : ℝ) 1, Γ ≤ |ψ x.1 x.2 s| := by
    intro x
    by_cases h : x.1 = x.2
    · exact ⟨1, one_pos, fun h' ↦ (h' h).elim⟩
    · obtain ⟨Γ, hΓ, hΓle⟩ := exists_gap_of_ne_zero (hψ4 x.1 x.2).continuous.continuousOn (fun s hs ↦ by
        rw [hψoff _ _ h]; exact sub_ne_zero.2 (hsimple _ _ h s hs))
      exact ⟨Γ, hΓ, fun _ ↦ hΓle⟩
  choose Γf hΓf hΓfle using hgap1
  obtain ⟨Γ, hΓ, hΓle⟩ := exists_pos_le_of_fintype Γf hΓf
  have hgap : ∀ l m, l ≠ m → ∀ s ∈ Icc (0 : ℝ) 1, Γ ≤ |ψ l m s| := fun l m h s hs ↦
    (hΓle (l, m)).trans (hΓfle (l, m) h s hs)
  set cU := min Γ 1 with hcUdef
  have hcU : 0 < cU := lt_min hΓ one_pos
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hcritU : ∀ l m, ∀ s ∈ Icc (0 : ℝ) 1, cU * |s - (fun _ _ ↦ (0 : ℝ)) l m| ≤ |ψ l m s| := by
    intro l m s hs
    by_cases h : l = m
    · subst h
      rw [hψdiag, sub_zero]
      exact mul_le_of_le_one_left (abs_nonneg s) (min_le_right _ _)
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)).trans
        (crit_of_gap hΓ.le h0I (hgap l m h) s hs)
  obtain ⟨MU, hMU⟩ := exists_bound_Icc_of_fintype (fun x : Fin d × Fin d ↦ ψ' x.1 x.2) (fun x ↦ hψ'c _ _)
  have hMtU : ∀ l m, ∀ s ∈ Icc (0 : ℝ) 1, |ψ' l m s| ≤ MU := fun l m s hs ↦ by
    simpa [Real.norm_eq_abs] using hMU (l, m) s hs
  -- folded gaps off the crossing pair
  have hgapt1 : ∀ x : Fin d × Fin d, ∃ Γ > 0, x.1 ≠ x.2 → ¬(x.1 = p ∧ x.2 = q) → ¬(x.1 = q ∧ x.2 = p) →
      ∀ s ∈ Icc (0 : ℝ) 1, Γ ≤ |φt x.1 x.2 s| := by
    intro x
    by_cases h : x.1 = x.2
    · exact ⟨1, one_pos, fun h' ↦ (h' h).elim⟩
    by_cases h1 : x.1 = p ∧ x.2 = q
    · exact ⟨1, one_pos, fun _ h' ↦ (h' h1).elim⟩
    by_cases h2 : x.1 = q ∧ x.2 = p
    · exact ⟨1, one_pos, fun _ _ h' ↦ (h' h2).elim⟩
    obtain ⟨Γ, hΓ, hΓle⟩ := exists_gap_of_ne_zero (hφ4 x.1 x.2).continuous.continuousOn (fun s hs ↦ by
      rw [hφoff _ _ h]; exact sub_ne_zero.2 (hother₁ _ _ h h1 h2 s hs))
    exact ⟨Γ, hΓ, fun _ _ _ ↦ hΓle⟩
  choose Γtf hΓtf hΓtfle using hgapt1
  obtain ⟨Γt, hΓt, hΓtle⟩ := exists_pos_le_of_fintype Γtf hΓtf
  have hgapt : ∀ l m, l ≠ m → ¬(l = p ∧ m = q) → ¬(l = q ∧ m = p) → ∀ s ∈ Icc (0 : ℝ) 1,
      Γt ≤ |φt l m s| := fun l m h h1 h2 s hs ↦ (hΓtle (l, m)).trans (hΓtfle (l, m) h h1 h2 s hs)
  -- the stationary entry
  obtain ⟨K₄, hK₄⟩ := exists_stationary_bound (a := α p q) (Φ := Φt p q) ((hΦ5 p q).of_le (by norm_num))
    ((hα2 p q).of_le (by norm_num)) hs0 hs1 hcr hvv hv hq hd
  -- skew coupling and antisymmetric phase of the pair
  have hαskew : ∀ s ∈ Icc (0 : ℝ) 1, α q p s = -star (α p q s) := by
    intro s hs
    rw [hαA q p s hs, hαA p q s hs]
    have hM : star (star (A s) * katoGen P P' s * A s) = -(star (A s) * katoGen P P' s * A s) := by
      simp only [StarMul.star_mul, star_star, kato_skew hPh hPP hsum hP' s, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.mul_assoc]
    have h := congrFun (congrFun hM q) p
    rw [Matrix.star_apply, Matrix.neg_apply] at h
    rw [h, neg_neg]
  have hΦqp : ∀ s, Φt q p s = -Φt p q s := by
    intro s
    show lzPhase Λ₁ p k q p s = -(lzPhase Λ₁ p k p q s)
    rw [lzPhase_off Λ₁ p k (Ne.symm hpq), lzPhase_off Λ₁ p k hpq]
    ring
  have hαdiag : ∀ l, ∀ s ∈ Icc (0 : ℝ) 1, α l l s = 0 := fun l s hs ↦ by
    rw [hαA l l s hs]; exact kato_frame_diag_zero hPh hPP hsum hP' (hPA s hs) l
  have hint0 : ∀ (Φ : Fin d → Fin d → ℝ → ℝ) (T : ℝ) l,
      ∫ s in (0 : ℝ)..1, α l l s * cexp (I * T * Φ l l s) = 0 := by
    intro Φ T l
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℂ)) (fun s hs ↦ by
      rw [uIcc_of_le zero_le_one] at hs; simp [hαdiag l s hs]), intervalIntegral.integral_zero]
  have hconj : ∀ T : ℝ, ∫ s in (0 : ℝ)..1, α q p s * cexp (I * T * Φt q p s) =
      -star (∫ s in (0 : ℝ)..1, α p q s * cexp (I * T * Φt p q s)) := by
    intro T
    have hpt : ∀ s ∈ Icc (0 : ℝ) 1,
        α q p s * cexp (I * T * Φt q p s) = -star (α p q s * cexp (I * T * Φt p q s)) := by
      intro s hs
      rw [hαskew s hs, hΦqp s, star_mul', neg_mul]
      congr 2
      change _ = (starRingEnd ℂ) _
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast
      ring
    rw [intervalIntegral.integral_congr (g := fun s ↦ -star (α p q s * cexp (I * T * Φt p q s)))
      (fun s hs ↦ by rw [uIcc_of_le zero_le_one] at hs; exact hpt s hs), intervalIntegral.integral_neg]
    congr 1
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    exact integral_conj
  -- constants
  set Et : ℝ := ((d : ℝ) * primConst Mα Mα' M c) ^ 2 * (d : ℝ) + (((d : ℝ) * primConst Mα Mα' M c) * ((d : ℝ) ^ 3 * (4 * primConst Mα Mα' M c * Mα + primConst Mα Mα' M c * primConst Mα (Mα' + (d : ℝ) * Mα ^ 2) M c)) + (d : ℝ) ^ 3 * (4 * primConst Mα Mα' M c * Mα + primConst Mα Mα' M c * primConst Mα (Mα' + (d : ℝ) * Mα ^ 2) M c)) with hEtdef
  set Eu : ℝ := ((d : ℝ) * primConst Mα Mα' MU cU) ^ 2 * (d : ℝ) + (((d : ℝ) * primConst Mα Mα' MU cU) * ((d : ℝ) ^ 3 * (4 * primConst Mα Mα' MU cU * Mα + primConst Mα Mα' MU cU * primConst Mα (Mα' + (d : ℝ) * Mα ^ 2) MU cU)) + (d : ℝ) ^ 3 * (4 * primConst Mα Mα' MU cU * Mα + primConst Mα Mα' MU cU * primConst Mα (Mα' + (d : ℝ) * Mα ^ 2) MU cU)) with hEudef
  set K₂u : ℝ := 2 * Mα / Γ + (Mα' / Γ + Mα * MU / Γ ^ 2) with hK₂udef
  set K₂t : ℝ := 2 * Mα / Γt + (Mα' / Γt + Mα * M / Γt ^ 2) with hK₂tdef
  refine ⟨|R| + (d : ℝ) * (d : ℝ) * (|Et| + |Eu| + |K₂u| + |K₄| + |K₂t|), fun T hT U hU ↦ ?_⟩
  obtain ⟨N, rfl⟩ : ∃ N, T = N + 1 := ⟨T - 1, by omega⟩
  have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
  obtain ⟨Ut, hUt, -⟩ := exists_unique_evolution
    (fun t ↦ windingFold P H mm (t / (N + 1 : ℕ)) - ((2 * π * k : ℝ) : ℂ) • P p (t / (N + 1 : ℕ)))
    ((N + 1 : ℕ) : ℝ) hNpos
    (fun t _ ↦ hHth _)
    (UnitaryProducts.Prose.regulated_of_continuousOn
      ((hH₁c.comp (continuous_id.div_const _)).sub
        (continuous_const.smul ((hPc p).comp (continuous_id.div_const _)))).continuousOn)
  obtain ⟨U₁, hU₁, -⟩ := exists_unique_evolution
    (fun t ↦ windingFold P H mm (t / (N + 1 : ℕ))) ((N + 1 : ℕ) : ℝ) hNpos (fun t _ ↦ hH₁h _)
    (UnitaryProducts.Prose.regulated_of_continuousOn (hH₁c.comp (continuous_id.div_const _)).continuousOn)
  obtain ⟨Zt, hZt0, hZtd, hZtb, hop, -⟩ := hamp N U₁ Ut hU₁ hUt
  have hop' := winding_op_bound hPP hH hlamc (fun s hs ↦ hAu s hs) hPA hA0 p n k N (Zt 1) hop
  have hchirp := lz_product_chirp_form_offDiag hPh hPP hsum hP' hPA hZtd
  have hZt : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt Zt (-(chirpMat ((N + 1 : ℕ) : ℝ) α Φt s * Zt s)) s := by
    intro s hs
    have e : chirpMat ((N + 1 : ℕ) : ℝ) α Φt s =
        chirpMat ((N + 1 : ℕ) : ℝ) (fun l m s ↦ (star (A s) * katoGen P P' s * A s) l m)
          (offDiagPhase fun l m s ↦ aliasPhase Λ₁ p k s l - aliasPhase Λ₁ p k s m) s := by
      ext l m
      simp only [chirpMat, Matrix.of_apply, hαA l m s hs]
      rfl
    rw [e]
    exact hchirp s hs
  set T' : ℝ := ((N + 1 : ℕ) : ℝ) with hT'def
  have hT1 : (1 : ℝ) ≤ T' := by rw [hT'def]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
  have hT0 : 0 < T' := hNpos
  have hℓ : 1 ≤ 2 + Real.log T' := by have := Real.log_nonneg hT1; linarith
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the evolution's frame propagator
  obtain ⟨X, hX0, hXd, hXu, hXU⟩ := slow_evolution (G := H) hHh hHc hT0
  have hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun r ↦ ((lam s r : ℝ) : ℂ)) := fun s hs ↦ by
    rw [hH s]; exact kato_diag (lam s) (hPA s hs)
  obtain ⟨Z, hXZ, hZ0, hZd, hZb⟩ :=
    res_Z_ode hAd hAu hA0 (fun s _ ↦ kato_skew hPh hPP hsum hP' s) hHA hXd hXu hX0 hΛ hΛ0
  have hUT : U T' = X 1 := by
    have := hXU U hU 1 h1I
    rwa [mul_one] at this
  have hZc : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt Z (-(chirpMat T' α Ψ s * Z s)) s := by
    intro s hs
    have e1 : phaseDiag T' (Λ s) * (star (A s) * katoGen P P' s * A s) * phaseDiag T' (fun r ↦ -Λ s r) =
        chirpMat T' (fun l m s ↦ (star (A s) * katoGen P P' s * A s) l m) (fun l m s ↦ Λ s l - Λ s m) s :=
      phaseDiag_conj_eq_chirpMat T' (fun s ↦ star (A s) * katoGen P P' s * A s) Λ s
    have e2 : chirpMat T' (fun l m s ↦ (star (A s) * katoGen P P' s * A s) l m) (fun l m s ↦ Λ s l - Λ s m) s =
        chirpMat T' α Ψ s := by
      ext l m
      simp only [chirpMat, Matrix.of_apply, hαA l m s hs]
      by_cases h : l = m
      · subst h
        rw [kato_frame_diag_zero hPh hPP hsum hP' (hPA s hs) l]
        simp
      · rw [hΨoff l m h]
    have h := hZd s hs
    rw [e1, e2] at h
    exact h
  have hZte : ∀ s ∈ Icc (0 : ℝ) 1, ∀ l j, ‖Zt s l j‖ ≤ 1 := fun s hs l j ↦
    (norm_entry_le_l2 (Zt s) l j).trans (hZtb s hs)
  have hZe : ∀ s ∈ Icc (0 : ℝ) 1, ∀ l j, ‖Z s l j‖ ≤ 1 := fun s hs l j ↦
    (norm_entry_le_l2 (Z s) l j).trans (hZb s hs)
  have hfoT := first_order_chirp (n := d) (z := (d : ℝ)) hT1 hc hs0f hαd hΦd hφd hα'c hφ'c hcritt
    (fun l m s hs ↦ hMα (l, m) s hs) (fun l m s hs ↦ hMα' (l, m) s hs) hMt hZt hZt0 hZte
    (linfty_norm_le_card (Zt 1) (hZte 1 h1I))
  have hfoU := first_order_chirp (n := d) (z := (d : ℝ)) (s₀ := fun _ _ ↦ (0 : ℝ)) hT1 hcU (fun _ _ ↦ h0I)
    hαd hΨd hψd hα'c hψ'c hcritU (fun l m s hs ↦ hMα (l, m) s hs) (fun l m s hs ↦ hMα' (l, m) s hs) hMtU hZc
    hZ0 hZe (linfty_norm_le_card (Z 1) (hZe 1 h1I))
  have eT : ∀ i j, ‖Zt 1 i j - (1 : 𝕄) i j + ∫ s in (0 : ℝ)..1, α i j s * cexp (I * T' * Φt i j s)‖ ≤
      Et * (2 + Real.log T') / T' := fun i j ↦ by
    have := entry_of_first_order hαc hΦc (hfoT.trans (rate_absorb' (by positivity) hℓ hT0)) i j
    convert this using 2 <;> (try simp only [hEtdef]) <;> ring
  have eU : ∀ i j, ‖Z 1 i j - (1 : 𝕄) i j + ∫ s in (0 : ℝ)..1, α i j s * cexp (I * T' * Ψ i j s)‖ ≤
      Eu * (2 + Real.log T') / T' := fun i j ↦ by
    have := entry_of_first_order hαc hΨc (hfoU.trans (rate_absorb' (by positivity) hℓ hT0)) i j
    convert this using 2 <;> (try simp only [hEudef]) <;> ring
  -- the four matrices
  set Ef : 𝕄 := Matrix.of fun i j ↦ ∫ s in (0 : ℝ)..1, α i j s * cexp (I * T' * Φt i j s) with hEfdef
  set Eh : 𝕄 := Matrix.of fun i j ↦ ∫ s in (0 : ℝ)..1, α i j s * cexp (I * T' * Ψ i j s) with hEhdef
  set c₀ : ℂ := -(α p q sₛ * cexp (I * T' * Φt p q sₛ) *
    fresnelValue (T' * deriv (fun s ↦ lam s p - lam s q) sₛ / 2)) with hc₀def
  set Pm : 𝕄 := pairMat p q c₀ with hPmdef
  set Nf : 𝕄 := foldPhase n with hNfdef
  have hNN : Nf * Nf = 1 := foldPhase_mul_self _
  have hNu : star Nf * Nf = 1 := by rw [hNfdef, star_foldPhase, foldPhase_mul_self]
  have hNn : ‖Nf‖ ≤ 1 := norm_le_one_of_star_mul_self hNu
  have hW1 : ‖Zt 1 - 1 + Ef‖ ≤ d * (d * (Et * (2 + Real.log T') / T')) :=
    norm_le_card_mul_of_entries fun i j ↦ eT i j
  have hW2 : ‖Z 1 - 1 + Eh‖ ≤ d * (d * (Eu * (2 + Real.log T') / T')) :=
    norm_le_card_mul_of_entries fun i j ↦ eU i j
  have hW3 : ‖Eh‖ ≤ d * (d * (|K₂u| / T')) := by
    refine norm_le_card_mul_of_entries fun i j ↦ ?_
    show ‖∫ s in (0 : ℝ)..1, α i j s * cexp (I * T' * Ψ i j s)‖ ≤ _
    by_cases h : i = j
    · subst h; rw [hint0, norm_zero]; positivity
    · exact (norm_integral_nonstationary_le hT0 hΓ le_rfl zero_le_one le_rfl (fun s _ ↦ hαd i j s)
        (fun s _ ↦ hΨd i j s) (fun s _ ↦ hψd i j s) (hα'c i j).continuousOn (hψ'c i j).continuousOn
        (hgap i j h) (fun s hs ↦ hMα (i, j) s hs) (fun s hs ↦ hMα' (i, j) s hs) (hMtU i j)).trans
        (div_le_div_of_nonneg_right (le_abs_self _) hT0.le)
  have hstat := (hK₄ T' hT1).1
  have hPe : ∀ i j, Pm i j = (if p = i ∧ q = j then c₀ else 0) - (if q = i ∧ p = j then star c₀ else 0) := by
    intro i j
    simp only [hPmdef, pairMat, Matrix.sub_apply, Matrix.single_apply]
  have hW4 : ‖Ef + Pm‖ ≤ d * (d * ((|K₄| + |K₂t|) / T')) := by
    have hK4T : K₄ / T' ≤ (|K₄| + |K₂t|) / T' :=
      div_le_div_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))) hT0.le
    refine norm_le_card_mul_of_entries fun i j ↦ ?_
    rw [Matrix.add_apply, hPe i j, hEfdef, Matrix.of_apply]
    by_cases h1 : p = i ∧ q = j
    · obtain ⟨rfl, rfl⟩ := h1
      rw [if_pos ⟨rfl, rfl⟩, if_neg (fun h ↦ hpq h.2), sub_zero, hc₀def, ← sub_eq_add_neg]
      exact hstat.trans hK4T
    by_cases h2 : q = i ∧ p = j
    · obtain ⟨rfl, rfl⟩ := h2
      rw [if_neg (fun h ↦ hpq h.1), if_pos ⟨rfl, rfl⟩, zero_sub, hconj, ← neg_add, norm_neg, ← star_add,
        norm_star, hc₀def, ← sub_eq_add_neg]
      exact hstat.trans hK4T
    rw [if_neg h1, if_neg h2, sub_zero, add_zero]
    by_cases h : i = j
    · subst h; rw [hint0, norm_zero]; positivity
    · exact (norm_integral_nonstationary_le hT0 hΓt le_rfl zero_le_one le_rfl (fun s _ ↦ hαd i j s)
        (fun s _ ↦ hΦd i j s) (fun s _ ↦ hφd i j s) (hα'c i j).continuousOn (hφ'c i j).continuousOn
        (hgapt i j h (fun h' ↦ h1 ⟨h'.1.symm, h'.2.symm⟩) (fun h' ↦ h2 ⟨h'.1.symm, h'.2.symm⟩))
        (fun s hs ↦ hMα (i, j) s hs) (fun s hs ↦ hMα' (i, j) s hs) (hMt i j)).trans
        (div_le_div_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))) hT0.le)
  have key : Nf * Zt 1 * Nf - Z 1 - Nf * Pm * Nf =
      Nf * (Zt 1 - 1 + Ef) * Nf - (Z 1 - 1 + Eh) + (Eh - Nf * (Ef + Pm) * Nf) := by
    have h : Nf * (Zt 1 - 1 + Ef) * Nf - (Z 1 - 1 + Eh) + (Eh - Nf * (Ef + Pm) * Nf) =
        Nf * Zt 1 * Nf - Z 1 - Nf * Pm * Nf + (1 - Nf * Nf) := by noncomm_ring
    rw [h, hNN, sub_self, add_zero]
  have hmid : ‖Nf * Zt 1 * Nf - Z 1 - Nf * Pm * Nf‖ ≤
      d * (d * (Et * (2 + Real.log T') / T')) + d * (d * (Eu * (2 + Real.log T') / T')) +
        d * (d * (|K₂u| / T')) + d * (d * ((|K₄| + |K₂t|) / T')) := by
    rw [key]
    calc _ ≤ ‖Nf * (Zt 1 - 1 + Ef) * Nf‖ + ‖Z 1 - 1 + Eh‖ + (‖Eh‖ + ‖Nf * (Ef + Pm) * Nf‖) :=
          (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sub_le _ _))
      _ ≤ _ := by
          have := norm_conj_le (X := Zt 1 - 1 + Ef) hNn
          have := norm_conj_le (X := Ef + Pm) hNn
          linarith
  -- the pair block has norm `L_T`
  have hv0 := hv
  have hPm : ‖Nf * Pm * Nf‖ ≤ ‖(star (A sₛ) * deriv H sₛ * A sₛ) p q‖ /
      (|(k : ℝ)| * √(2 * π * |deriv (fun s ↦ lam s p - lam s q) sₛ| * T')) := by
    refine (norm_conj_le hNn).trans (le_of_eq ?_)
    have hex : ‖cexp (I * T' * Φt p q sₛ)‖ = 1 := by
      rw [show I * (T' : ℂ) * (Φt p q sₛ : ℂ) = ((T' * Φt p q sₛ : ℝ) : ℂ) * I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hPmdef, norm_pairMat hpq, hc₀def, norm_neg, norm_mul, norm_mul, hex, norm_fresnelValue, hg, mul_one]
    exact lz_constant_eq hkR hv0 hT0
  -- assembly
  have hA1 : star (A 1) * A 1 = 1 := hAu 1 h1I
  have hAu1 : A 1 ∈ unitary 𝕄 := Unitary.mem_iff.mpr ⟨hA1, mul_eq_one_comm.mp hA1⟩
  have hEu : (phaseDiag T' (fun r ↦ -Λ 1 r) : 𝕄) ∈ unitary 𝕄 := phaseDiag_unitary _ _
  have hsplit : ‖A 1 * phaseDiag T' (fun r ↦ -Λ 1 r) * (Nf * Zt 1 * Nf) - U T'‖ =
      ‖Nf * Zt 1 * Nf - Z 1‖ := by
    rw [hUT, hXZ, ← mul_sub, Matrix.mul_assoc, CStarRing.norm_mem_unitary_mul _ hAu1,
      CStarRing.norm_mem_unitary_mul _ hEu]
  have hZZ : ‖Nf * Zt 1 * Nf - Z 1‖ ≤ ‖Nf * Pm * Nf‖ + ‖Nf * Zt 1 * Nf - Z 1 - Nf * Pm * Nf‖ := by
    have := norm_add_le (Nf * Pm * Nf) (Nf * Zt 1 * Nf - Z 1 - Nf * Pm * Nf)
    rwa [add_sub_cancel] at this
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (evol (H 1) (1 / 2) * (unitProduct H (N + 1)).1 * evol (H 0) (-(1 / 2)))
    (A 1 * phaseDiag T' (fun r ↦ -Λ 1 r) * (Nf * Zt 1 * Nf)) (U T')
  rw [hsplit] at htri
  have hD : (0 : ℝ) ≤ (d : ℝ) * (d : ℝ) := by positivity
  have hfin := lz_norm_combine (L := ‖(star (A sₛ) * deriv H sₛ * A sₛ) p q‖ /
      (|(k : ℝ)| * √(2 * π * |deriv (fun s ↦ lam s p - lam s q) sₛ| * T'))) (D := (d : ℝ) * (d : ℝ))
    (a2 := d * (d * (Et * (2 + Real.log T') / T'))) (a3 := d * (d * (Eu * (2 + Real.log T') / T')))
    (a4 := d * (d * (|K₂u| / T'))) (a5 := d * (d * ((|K₄| + |K₂t|) / T')))
    hT0 hℓ hD hop' (by rw [mul_assoc]) (by rw [mul_assoc]) (by rw [mul_assoc]) (by rw [mul_assoc])
  have e : (|R| + (d : ℝ) * (d : ℝ) * (|Et| + |Eu| + |K₂u| + |K₄| + |K₂t|)) =
      (|R| + (d : ℝ) * (d : ℝ) * (|Et| + |Eu| + |K₂u| + |K₄| + |K₂t|)) := rfl
  linarith


set_option maxHeartbeats 1600000 in
/-- **Theorem `lz` (lz.tex) for the winding fold, all three displays.** Hypotheses of `lz_hamiltonian_winding`
(winding fold `F = H − 2πΣ n_r P_r`, `n_p − n_q = k`, with `FoldFirstOrder F R`). Conclusions as in `lz_theorem`. -/
theorem lz_theorem_winding [NeZero d] {P : Fin d → ℝ → 𝕄} {H : ℝ → 𝕄} {lam : ℝ → Fin d → ℝ}
    (hPh : ∀ r s, (P r s).IsHermitian) (hPP : ∀ r r' s, P r s * P r' s = if r = r' then P r s else 0)
    (hsum : ∀ s, ∑ r, P r s = 1) (hP : ∀ r, ContDiff ℝ 3 (P r)) (hP0 : ∀ r, P r 0 = single r r 1)
    (hH : ∀ s, H s = ∑ r, ((lam s r : ℝ) : ℂ) • P r s) (hlam : ∀ r, ContDiff ℝ 4 fun s ↦ lam s r)
    (hsimple : ∀ l m, l ≠ m → ∀ s ∈ Icc (0 : ℝ) 1, lam s l ≠ lam s m)
    {p q : Fin d} (hpq : p ≠ q) (n : Fin d → ℤ) {k : ℤ} (hk : k ≠ 0) (hnk : n p - n q = k) {sₛ : ℝ} (hs0 : 0 < sₛ) (hs1 : sₛ < 1)
    (hcross : lam sₛ p - lam sₛ q = 2 * π * k)
    (hzero : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ sₛ → lam s p - lam s q ≠ 2 * π * k)
    (hv : deriv (fun s ↦ lam s p - lam s q) sₛ ≠ 0)
    (hother : ∀ l m, l ≠ m → ¬(l = p ∧ m = q) → ¬(l = q ∧ m = p) → ∀ s ∈ Icc (0 : ℝ) 1,
      lam s l - 2 * π * n l ≠ lam s m - 2 * π * n m)
    {R : ℝ} (hR : FoldFirstOrder (windingFold P H n) R) :
    ∃ A : ℝ → 𝕄, A 0 = 1 ∧ (∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ r, P r s * A s = A s * single r r 1) ∧
      ∃ C : ℝ, ∀ T : ℕ, 1 ≤ T →
        |‖(star (A 1) * (evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)))) p q‖ -
          ‖(star (A sₛ) * deriv H sₛ * A sₛ) p q‖ /
            (|(k : ℝ)| * √(2 * π * |deriv (fun s ↦ lam s p - lam s q) sₛ| * T))| ≤
          C * (2 + Real.log T) / T ∧
        ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ H (t / T)) U 0 T →
          (∀ a b, a ≠ b → ‖(star (A 1) * U T) a b‖ ≤ C * (2 + Real.log T) / T) ∧
          (∀ θ : ℝ, ‖(star (A sₛ) * deriv H sₛ * A sₛ) p q‖ /
              (|(k : ℝ)| * √(2 * π * |deriv (fun s ↦ lam s p - lam s q) sₛ| * T)) -
            ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) - cexp (θ * I) • U T‖ ≤
            C * (2 + Real.log T) / T) ∧
          ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) - U T‖ ≤
            ‖(star (A sₛ) * deriv H sₛ * A sₛ) p q‖ /
              (|(k : ℝ)| * √(2 * π * |deriv (fun s ↦ lam s p - lam s q) sₛ| * T)) +
            C * (2 + Real.log T) / T := by
  obtain ⟨A, hA0, hAd, hAu, hPA, C₁, h1⟩ := lz_hamiltonian_winding hPh hPP hsum hP hP0 hH hlam hsimple hpq n hk hnk hs0 hs1
    hcross hzero hv hother hR
  obtain ⟨B, hB0, hBd, -, -, C₂, h2⟩ := lz_norm_upper_winding hPh hPP hsum hP hP0 hH hlam hsimple hpq n hk hnk hs0 hs1
    hcross hzero hv hother hR
  have hP' : ∀ r s, HasDerivAt (P r) (deriv (P r) s) s := fun r s ↦
    ((hP r).differentiable (by norm_num) s).hasDerivAt
  have hBA : B sₛ = A sₛ :=
    eqOn_of_linear_ode (kato_skew hPh hPP hsum hP') hAd hBd hA0 hB0 hAu sₛ ⟨hs0.le, hs1.le⟩
  refine ⟨A, hA0, hAu, hPA, |C₁| + |C₂|, fun T hT ↦ ?_⟩
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hℓ : 0 ≤ 2 + Real.log (T : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ T by exact_mod_cast hT); linarith
  have hC1 : C₁ * (2 + Real.log T) / T ≤ (|C₁| + |C₂|) * (2 + Real.log T) / T :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))) hℓ) hT0.le
  have hC2 : C₂ * (2 + Real.log T) / T ≤ (|C₁| + |C₂|) * (2 + Real.log T) / T :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))) hℓ) hT0.le
  obtain ⟨ha, hrest⟩ := h1 T hT
  refine ⟨ha.trans hC1, fun U hU ↦ ?_⟩
  obtain ⟨hb, hc⟩ := hrest U hU
  have hup := h2 T hT U hU
  rw [hBA] at hup
  exact ⟨fun a b hab ↦ (hb a b hab).trans hC1, fun θ ↦ (hc θ).trans hC1, hup.trans (by linarith)⟩

set_option maxHeartbeats 1600000 in
/-- **Theorem `lz` (lz.tex), all three displays, from the spectral data and the cut, with no first-order
hypothesis.** Hypotheses of `lz_hamiltonian_cut`. With `L_T = g/(|k|√(2π|v|T))`, there is `C` such that for every
integer `T ≥ 1` and every evolution `U` of `H(t/T)`: (i) `| |(A(1)^† V(T))_pq| − L_T | ≤ C(2 + log T)/T`;
(ii) `|(A(1)^† U(T))_ab| ≤ C(2 + log T)/T` for `a ≠ b`; (iii) `L_T − ‖V(T) − e^{iθ}U(T)‖ ≤ C(2 + log T)/T` for
every `θ`, and `‖V(T) − U(T)‖ ≤ L_T + C(2 + log T)/T`. -/
theorem lz_theorem_cut [NeZero d] {P : Fin d → ℝ → 𝕄} {H : ℝ → 𝕄} {lam : ℝ → Fin d → ℝ}
    (hPh : ∀ r s, (P r s).IsHermitian) (hPP : ∀ r r' s, P r s * P r' s = if r = r' then P r s else 0)
    (hsum : ∀ s, ∑ r, P r s = 1) (hP : ∀ r, ContDiff ℝ 3 (P r)) (hP0 : ∀ r, P r 0 = single r r 1)
    (hH : ∀ s, H s = ∑ r, ((lam s r : ℝ) : ℂ) • P r s) (hlam : ∀ r, ContDiff ℝ 4 fun s ↦ lam s r)
    (hsimple : ∀ l m, l ≠ m → ∀ s ∈ Icc (0 : ℝ) 1, lam s l ≠ lam s m)
    (n : Fin d → ℤ) (a : ℝ → ℝ) {w : ℝ} (hw : w < 2 * π)
    (hcut : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r, lam s r - 2 * π * n r ∈ Icc (a s) (a s + w))
    {p q : Fin d} (hpq : p ≠ q) {k : ℤ} (hk : k ≠ 0) (hnk : n p - n q = k) {sₛ : ℝ} (hs0 : 0 < sₛ) (hs1 : sₛ < 1)
    (hcross : lam sₛ p - lam sₛ q = 2 * π * k)
    (hzero : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ sₛ → lam s p - lam s q ≠ 2 * π * k)
    (hv : deriv (fun s ↦ lam s p - lam s q) sₛ ≠ 0)
    (hother : ∀ l m, l ≠ m → ¬(l = p ∧ m = q) → ¬(l = q ∧ m = p) → ∀ s ∈ Icc (0 : ℝ) 1,
      lam s l - 2 * π * n l ≠ lam s m - 2 * π * n m) :
    ∃ A : ℝ → 𝕄, A 0 = 1 ∧ (∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ r, P r s * A s = A s * single r r 1) ∧
      ∃ C : ℝ, ∀ T : ℕ, 1 ≤ T →
        |‖(star (A 1) * (evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)))) p q‖ -
          ‖(star (A sₛ) * deriv H sₛ * A sₛ) p q‖ /
            (|(k : ℝ)| * √(2 * π * |deriv (fun s ↦ lam s p - lam s q) sₛ| * T))| ≤
          C * (2 + Real.log T) / T ∧
        ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ H (t / T)) U 0 T →
          (∀ a b, a ≠ b → ‖(star (A 1) * U T) a b‖ ≤ C * (2 + Real.log T) / T) ∧
          (∀ θ : ℝ, ‖(star (A sₛ) * deriv H sₛ * A sₛ) p q‖ /
              (|(k : ℝ)| * √(2 * π * |deriv (fun s ↦ lam s p - lam s q) sₛ| * T)) -
            ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) - cexp (θ * I) • U T‖ ≤
            C * (2 + Real.log T) / T) ∧
          ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) - U T‖ ≤
            ‖(star (A sₛ) * deriv H sₛ * A sₛ) p q‖ /
              (|(k : ℝ)| * √(2 * π * |deriv (fun s ↦ lam s p - lam s q) sₛ| * T)) +
            C * (2 + Real.log T) / T := by
  obtain ⟨R, hR⟩ := foldFirstOrder_winding_of_cut hPh hPP hsum hP hH hlam n a hw hcut
  exact lz_theorem_winding hPh hPP hsum hP hP0 hH hlam hsimple hpq n hk hnk hs0 hs1 hcross hzero hv hother hR

end RoundedClocksExt.LZ
