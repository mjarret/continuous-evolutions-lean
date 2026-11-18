/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersAliasedLocal

/-!
# The integer shift of the fold is constant (resonance.tex, Assumption (R), VERIFY-27 (9) gap 3)

resonance.tex, after Assumption (R): "By Lemma foldreg (iii) the fold has `F ψ_p = λ̃_p ψ_p` with `λ_p − λ̃_p ∈ 2πℤ`
continuous, hence constant." Here: if `H = Σ_r λ_r P_r` has simple spectrum on `[0, 1]` (rank-one `P_r`, through a
frame `A` with `P_r A = A E_rr`), and `H = F + 2πQ` with `Q` commuting with `F`, `e^{2πiQ} = 1` (`fold_decomp`,
`thm_fold_of_cut`), `F` continuous, then there is ONE `n ∈ ℤ^d` with `Q = Σ_r n_r P_r` and
`F = Σ_r (λ_r − 2πn_r) P_r` on `[0, 1]`: the input `hFH` of Theorem `res` (`thm_res_rates` and its descendants) is
derived, not supplied.

* `eq_zero_of_int_valued`: a continuous integer-valued function on `[0, 1]` is constant.
* `fold_shift_const`.
* `fold_shift_of_cut`: from Theorem `res`'s spectral data and a cut, the fold `F` of `thm_fold_of_cut` is
  `Σ_r (λ_r − 2πn_r) P_r` for one `n ∈ ℤ^d`, in Kato's frame.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Corrector

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- A continuous integer-valued function on `[0, 1]` is constant (intermediate value theorem). -/
theorem eq_of_int_valued {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    (hint : ∀ s ∈ Icc (0:ℝ) 1, ∃ n : ℤ, g s = n) : ∀ s ∈ Icc (0:ℝ) 1, g s = g 0 := by
  intro s hs
  obtain ⟨m, hm⟩ := hint 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨k, hk⟩ := hint s hs
  have hsub : Icc 0 s ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hs.2
  have hgs := hg.mono hsub
  have hhalf : ∀ t ∈ Icc (0:ℝ) s, ∀ j : ℤ, g t ≠ j + 1 / 2 := by
    intro t ht j hgt
    obtain ⟨i, hi⟩ := hint t (hsub ht)
    have e : ((i - j : ℤ) : ℝ) = 1 / 2 := by push_cast; linarith
    rcases le_or_gt (i - j) 0 with h | h
    · have h1 : ((i - j : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h
      linarith
    · have h1 : (1 : ℝ) ≤ ((i - j : ℤ) : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ i - j by omega)
      linarith
  rw [hm, hk]
  by_contra hne
  rcases lt_or_gt_of_ne (show k ≠ m from fun h ↦ hne (by rw [h])) with hlt | hlt
  · have h1 : (k : ℝ) + 1 ≤ m := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' hs.1 hgs
      (show (k : ℝ) + 1 / 2 ∈ Icc (g s) (g 0) by rw [hk, hm]; constructor <;> linarith)
    exact hhalf t ht k hgt
  · have h1 : (m : ℝ) + 1 ≤ k := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc hs.1 hgs
      (show (m : ℝ) + 1 / 2 ∈ Icc (g 0) (g s) by rw [hk, hm]; constructor <;> linarith)
    exact hhalf t ht m hgt

/-- **The integer shift of the fold is constant** (resonance.tex after Assumption (R): `λ_p − λ̃_p ∈ 2πℤ` continuous,
hence constant). `H = Σ_r λ_r P_r` with simple spectrum on `[0, 1]` and rank-one `P_r` (`P_r A = A E_rr`, `A`
unitary, pointwise; `P_r` continuous), `H = F + 2πQ`, `[F, Q] = 0`, `e^{2πiQ} = 1`, `H, F` continuous: then one `n ∈ ℤ^d` gives
`Q = Σ_r n_r P_r` and `F = Σ_r (λ_r − 2πn_r) P_r` on `[0, 1]`. -/
theorem fold_shift_const {P : Fin d → ℝ → 𝕄} {A H F Q : ℝ → 𝕄} {lam : ℝ → Fin d → ℝ}
    (hAu : ∀ s ∈ Icc (0:ℝ) 1, star (A s) * A s = 1)
    (hPA : ∀ s ∈ Icc (0:ℝ) 1, ∀ r, P r s * A s = A s * single r r 1)
    (hPc : ∀ r, ContinuousOn (P r) (Icc 0 1))
    (hH : ∀ s ∈ Icc (0:ℝ) 1, H s = ∑ r, ((lam s r : ℝ) : ℂ) • P r s)
    (hsimple : ∀ s ∈ Icc (0:ℝ) 1, ∀ r r', r ≠ r' → lam s r ≠ lam s r')
    (hHF : ∀ s ∈ Icc (0:ℝ) 1, H s = F s + ((2 * π : ℝ) : ℂ) • Q s)
    (hFQ : ∀ s ∈ Icc (0:ℝ) 1, Commute (F s) (Q s))
    (hQ : ∀ s ∈ Icc (0:ℝ) 1, NormedSpace.exp ((2 * π * I : ℂ) • Q s) = 1)
    (hHc : ContinuousOn H (Icc 0 1)) (hFc : ContinuousOn F (Icc 0 1)) :
    ∃ n : Fin d → ℤ, ∀ s ∈ Icc (0:ℝ) 1, Q s = ∑ r, ((n r : ℂ)) • P r s ∧
      F s = ∑ r, ((lam s r - 2 * π * n r : ℝ) : ℂ) • P r s := by
  letI : NormedAlgebra ℚ 𝕄 := NormedAlgebra.restrictScalars ℚ ℂ 𝕄
  set B : ℝ → 𝕄 := fun s ↦ star (A s) * Q s * A s with hBdef
  have h2π : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  -- `B` is diagonal with integer entries
  have hdiagB : ∀ s ∈ Icc (0:ℝ) 1, B s = diagonal (fun r ↦ B s r r) := by
    intro s hs
    have hu' : A s * star (A s) = 1 := mul_eq_one_comm.mp (hAu s hs)
    have hHA : H s * A s = A s * diagonal (fun r ↦ ((lam s r : ℝ) : ℂ)) := by
      rw [hH s hs]; exact kato_diag (lam s) (hPA s hs)
    have hD : diagonal (fun r ↦ ((lam s r : ℝ) : ℂ)) = star (A s) * H s * A s := by
      rw [mul_assoc, hHA, ← mul_assoc, hAu s hs, one_mul]
    have hHQ : Commute (H s) (Q s) := by
      rw [hHF s hs]; exact (hFQ s hs).add_left ((Commute.refl _).smul_left _)
    have hBD : B s * diagonal (fun r ↦ ((lam s r : ℝ) : ℂ)) = diagonal (fun r ↦ ((lam s r : ℝ) : ℂ)) * B s := by
      rw [hD]
      simp only [hBdef, mul_assoc]
      rw [← mul_assoc (A s) (star (A s)) (H s * A s), ← mul_assoc (A s) (star (A s)) (Q s * A s), hu', one_mul,
        one_mul, ← mul_assoc (Q s), ← mul_assoc (H s), hHQ.eq]
    ext r r'
    by_cases h : r = r'
    · subst h; simp
    · rw [diagonal_apply_ne _ h]
      have e := congrFun (congrFun hBD r) r'
      rw [mul_diagonal, diagonal_mul] at e
      have hne : ((lam s r' : ℝ) : ℂ) - ((lam s r : ℝ) : ℂ) ≠ 0 :=
        sub_ne_zero.mpr (by exact_mod_cast (hsimple s hs r' r (Ne.symm h)))
      have e2 : B s r r' * (((lam s r' : ℝ) : ℂ) - ((lam s r : ℝ) : ℂ)) = 0 := by
        rw [mul_sub, e]; ring
      exact (mul_eq_zero.mp e2).resolve_right hne
  have hintB : ∀ s ∈ Icc (0:ℝ) 1, ∀ r, ∃ n : ℤ, B s r r = n := by
    intro s hs r
    have hu' : A s * star (A s) = 1 := mul_eq_one_comm.mp (hAu s hs)
    let u : 𝕄ˣ := ⟨A s, star (A s), hu', hAu s hs⟩
    have hexp : NormedSpace.exp ((2 * π * I : ℂ) • B s) = 1 := by
      have h := NormedSpace.exp_units_conj' u ((2 * π * I : ℂ) • Q s)
      have e : (2 * π * I : ℂ) • B s = (↑u⁻¹ : 𝕄) * ((2 * π * I : ℂ) • Q s) * (u : 𝕄) := by
        show _ = star (A s) * _ * A s
        simp only [hBdef, Matrix.mul_smul, Matrix.smul_mul]
      rw [e, h]
      show star (A s) * _ * A s = 1
      rw [hQ s hs, mul_one, hAu s hs]
    rw [hdiagB s hs, ← diagonal_smul, Matrix.exp_diagonal] at hexp
    have hent := congrFun (congrFun hexp r) r
    rw [diagonal_apply_eq, one_apply_eq, Pi.coe_exp] at hent
    simp only [Pi.smul_apply, smul_eq_mul] at hent
    rw [← Complex.exp_eq_exp_ℂ, Complex.exp_eq_one_iff] at hent
    obtain ⟨n, hn⟩ := hent
    refine ⟨n, ?_⟩
    have hI : (2 * π * I : ℂ) ≠ 0 := by
      refine mul_ne_zero ?_ I_ne_zero
      exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
    have := hn
    rw [mul_comm (n : ℂ)] at this
    exact mul_left_cancel₀ hI this
  -- the integer entries are constant
  have hQc : ContinuousOn Q (Icc 0 1) := by
    refine ((continuousOn_const.smul (hHc.sub hFc))).congr (f := fun s ↦ (((2 * π : ℝ) : ℂ))⁻¹ • (H s - F s))
      fun s hs ↦ ?_
    show Q s = (((2 * π : ℝ) : ℂ))⁻¹ • (H s - F s)
    rw [hHF s hs, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ h2π, one_smul]
  have htr : ∀ s ∈ Icc (0:ℝ) 1, ∀ r, B s r r = (P r s * Q s).trace := by
    intro s hs r
    have hu' : A s * star (A s) = 1 := mul_eq_one_comm.mp (hAu s hs)
    have hP : P r s = A s * single r r 1 * star (A s) := by
      rw [← hPA s hs r, mul_assoc, hu', mul_one]
    rw [hP, mul_assoc, mul_assoc, Matrix.trace_mul_comm, mul_assoc, mul_assoc, trace_single_mul, one_smul]
    simp only [hBdef, mul_assoc]
  have hBc : ∀ r, ContinuousOn (fun s ↦ (B s r r).re) (Icc 0 1) := fun r ↦
    (Complex.continuous_re.comp_continuousOn
      ((continuous_id.matrix_trace).comp_continuousOn ((hPc r).mul hQc))).congr
      fun s hs ↦ by simp only [Function.comp_apply, id, htr s hs r, Pi.mul_apply]
  have hconst : ∀ r, ∀ s ∈ Icc (0:ℝ) 1, (B s r r).re = (B 0 r r).re := fun r ↦
    eq_of_int_valued (hBc r) fun s hs ↦ by
      obtain ⟨n, hn⟩ := hintB s hs r
      exact ⟨n, by rw [hn]; simp⟩
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  choose n hn using hintB 0 h0
  refine ⟨n, fun s hs ↦ ?_⟩
  have hBn : ∀ r, B s r r = (n r : ℂ) := by
    intro r
    obtain ⟨m, hm⟩ := hintB s hs r
    have e := hconst r s hs
    rw [hm, hn r] at e
    rw [hm]
    simp only [Complex.intCast_re] at e
    exact_mod_cast e
  have hu' : A s * star (A s) = 1 := mul_eq_one_comm.mp (hAu s hs)
  have hQs : Q s = ∑ r, ((n r : ℂ)) • P r s := by
    have hk := kato_diag (fun r ↦ (n r : ℝ)) (hPA s hs)
    simp only [Complex.ofReal_intCast] at hk
    have e1 : Q s = A s * B s * star (A s) := by
      simp only [hBdef, mul_assoc]
      rw [hu', mul_one, ← mul_assoc, hu', one_mul]
    have e2 : B s = diagonal (fun r ↦ (n r : ℂ)) := by
      rw [hdiagB s hs]; exact congrArg diagonal (funext hBn)
    rw [e1, e2, ← hk, mul_assoc, hu', mul_one]
  refine ⟨hQs, ?_⟩
  have hF : F s = H s - ((2 * π : ℝ) : ℂ) • Q s := by rw [hHF s hs]; abel
  rw [hF, hH s hs, hQs, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [smul_smul, ← sub_smul]
  congr 1
  push_cast
  ring

/-- **From a cut to the fold input of Theorem `res`.** Spectral data as in `thm_res` (`H = Σ_r λ_r P_r`, simple
spectrum on `[0, 1]`), `H ∈ C^{K+1}[0, 1]` (`K ≥ 1`) and a cut `(a, w)`: Kato's frame `A` and the fold `F` of the cut
(`thm_fold_of_cut`: spectrum in `[a(s), a(s) + w]`, `e^{-iF} = e^{-iH}`, `C^{K+1}`) satisfy, for ONE `n ∈ ℤ^d`,
`F = Σ_r (λ_r − 2πn_r) P_r` on `[0, 1]`, i.e. `λ̃_r = λ_r − 2πn_r` (`λ − λ̃ ∈ 2πℤ` constant). -/
theorem fold_shift_of_cut [NeZero d] (K : ℕ) (hK : 1 ≤ K) {P P' P'' : Fin d → ℝ → 𝕄} {H : ℝ → 𝕄}
    {lam : ℝ → Fin d → ℝ}
    (hPh : ∀ r s, (P r s).IsHermitian) (hPP : ∀ r r' s, P r s * P r' s = if r = r' then P r s else 0)
    (hsum : ∀ s, ∑ r, P r s = 1) (hP' : ∀ r s, HasDerivAt (P r) (P' r s) s)
    (hP'' : ∀ r s, HasDerivAt (P' r) (P'' r s) s) (hP''c : ∀ r, Continuous (P'' r))
    (hP0 : ∀ r, P r 0 = single r r 1)
    (hH : ∀ s ∈ Icc (0:ℝ) 1, H s = ∑ r, ((lam s r : ℝ) : ℂ) • P r s)
    (hsimple : ∀ s ∈ Icc (0:ℝ) 1, ∀ r r', r ≠ r' → lam s r ≠ lam s r')
    (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1)) (a : ℝ → ℝ)
    (ha : ContinuousOn a (Icc (0 : ℝ) 1)) {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hcut : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ spectrum ℂ (evol (H s) 1),
      ∃ θ ∈ Icc (a s) (a s + w), z = Complex.exp (-I * (θ : ℂ))) :
    ∃ (A F : ℝ → 𝕄) (hF : ∀ s ∈ Icc (0 : ℝ) 1, (F s).IsHermitian) (n : Fin d → ℤ),
      A 0 = 1 ∧ (∀ s ∈ Icc (0:ℝ) 1, star (A s) * A s = 1) ∧
      (∀ s ∈ Icc (0:ℝ) 1, ∀ r, P r s * A s = A s * single r r 1) ∧
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1) i, (hF s hs).eigenvalues i ∈ Icc (a s) (a s + w)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, evol (F s) 1 = evol (H s) 1) ∧
      ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) F (Icc 0 1) ∧
      ∀ s ∈ Icc (0:ℝ) 1, F s = ∑ r, ((lam s r - 2 * π * n r : ℝ) : ℂ) • P r s := by
  have hHh : ∀ s ∈ Icc (0:ℝ) 1, (H s).IsHermitian := by
    intro s hs
    rw [hH s hs]
    have he := fun r ↦ (hPh r s).eq
    simp only [Matrix.IsHermitian, conjTranspose_sum, conjTranspose_smul, he, Complex.star_def,
      Complex.conj_ofReal]
  obtain ⟨A, hA0, -, hAu, -, -, -, -, -, hPA⟩ := kato_frame hPh hPP hsum hP' hP'' hP''c hP0 hH
  obtain ⟨F, Q, hF, hFw, hFe, -, hFsm, hQ, -⟩ := thm_fold_of_cut K hK H hHh hsm a ha hw0 hw hcut
  have hPc : ∀ r, ContinuousOn (P r) (Icc 0 1) := fun r s _ ↦ (hP' r s).continuousAt.continuousWithinAt
  obtain ⟨n, hn⟩ := fold_shift_const hAu hPA hPc hH hsimple (fun s hs ↦ (hQ s hs).1)
    (fun s hs ↦ (hQ s hs).2.2.1) (fun s hs ↦ (hQ s hs).2.2.2) hsm.continuousOn hFsm.continuousOn
  exact ⟨A, F, hF, n, hA0, hAu, hPA, hFw, hFe, hFsm, fun s hs ↦ (hn s hs).2⟩

end RoundedClocksExt
