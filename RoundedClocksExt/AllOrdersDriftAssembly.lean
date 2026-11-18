/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDriftAdiabatic
public import RoundedClocksExt.AllOrdersDriftKicks

/-!
# Toward the assembly of Theorem `thm:drift` (item (11))

`proj_mul_mul_proj_of_trace_one`: a Hermitian idempotent of trace one is rank one, so `P Z P = tr(P Z) P`; with a simple
spectrum the diagonal part of `Y` is `Σ_p tr(P_p Y) P_p` (samples.tex, Section 4: `Σ_p P_p Y P_p = Σ_p y_p P_p`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **Rank one.** A Hermitian idempotent `P` of trace `1` satisfies `P Z P = tr(P Z) P` for every `Z`. -/
theorem proj_mul_mul_proj_of_trace_one {P : 𝕄} (hP : P.IsHermitian) (hPP : P * P = P) (htr : P.trace = 1)
    (Z : 𝕄) : P * Z * P = (P * Z).trace • P := by
  classical
  set U : 𝕄 := (hP.eigenvectorUnitary : 𝕄) with hU
  set μ := hP.eigenvalues with hμ
  set D : 𝕄 := diagonal (fun i ↦ (μ i : ℂ)) with hD
  have hdec : P = U * D * star U := eigen_decomp_of_isHermitian hP
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have h1 : star U * P * U = D := by
    rw [hdec]; simp only [Matrix.mul_assoc]; rw [hUU, Matrix.mul_one, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hDD : D * D = D := by
    calc D * D = (star U * P * U) * (star U * P * U) := by rw [h1]
      _ = star U * (P * (U * star U) * P) * U := by noncomm_ring
      _ = D := by rw [hUU', Matrix.mul_one, hPP, h1]
  have hsq : ∀ i, μ i * μ i = μ i := fun i ↦ by
    have h := congrFun (congrFun hDD i) i
    simp only [hD, diagonal_mul_diagonal, diagonal_apply_eq] at h
    exact_mod_cast h
  have h01 : ∀ i, μ i = 0 ∨ μ i = 1 := fun i ↦ by
    have : μ i * (μ i - 1) = 0 := by rw [mul_sub, hsq, mul_one, sub_self]
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have hnn : ∀ i, 0 ≤ μ i := fun i ↦ by rcases h01 i with h | h <;> rw [h] <;> norm_num
  have hsum : ∑ i, μ i = 1 := by
    have htrD : P.trace = D.trace := by
      rw [hdec, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
    rw [htrD, hD, trace_diagonal] at htr
    exact_mod_cast htr
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := μ)
    (by rw [hsum]; exact one_ne_zero)
  have hk1 : μ k = 1 := (h01 k).resolve_left hk
  have hother : ∀ i, i ≠ k → μ i = 0 := fun i hik ↦ by
    have hle : ∑ j ∈ ({k, i} : Finset (Fin d)), μ j ≤ ∑ j, μ j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ hnn j
    rw [Finset.sum_pair (Ne.symm hik), hsum, hk1] at hle
    exact le_antisymm (by linarith) (hnn i)
  have hDk : D = single k k 1 := by
    ext i j
    rw [hD, diagonal_apply, single_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hik : i = k
      · subst hik; simp [hk1]
      · simp [hother i hik, Ne.symm hik]
    · simp [hij]
      intro h1 h2; exact hij (h1.symm.trans h2)
  set A : 𝕄 := star U * Z * U with hA
  have hDAD : D * A * D = A k k • D := by
    rw [hDk, single_mul_mul_single, smul_single, one_mul, mul_one, smul_eq_mul, mul_one]
  have htrPZ : (P * Z).trace = A k k := by
    have e : (P * Z).trace = (D * A).trace := by
      rw [hA, hdec]
      calc (U * D * star U * Z).trace = (U * (D * star U * Z)).trace := by simp only [Matrix.mul_assoc]
        _ = (D * star U * Z * U).trace := by rw [Matrix.trace_mul_comm]
        _ = (D * (star U * Z * U)).trace := by simp only [Matrix.mul_assoc]
    rw [e, hDk, Matrix.trace, Finset.sum_eq_single k]
    · simp [single_mul_apply_same]
    · intro i _ hik; rw [Matrix.diag_apply, single_mul_apply_of_ne (h := hik)]
    · simp
  calc P * Z * P = U * (D * A * D) * star U := by
        conv_lhs => rw [hdec]
        rw [hA]
        simp only [Matrix.mul_assoc]
    _ = (P * Z).trace • P := by
        rw [hDAD, htrPZ, Matrix.mul_smul, Matrix.smul_mul, ← hdec]

/-- The trace of a product of two Hermitian matrices is real. -/
theorem trace_mul_eq_re_of_isHermitian {P Y : 𝕄} (hP : P.IsHermitian) (hY : Y.IsHermitian) :
    (P * Y).trace = (((P * Y).trace.re : ℝ) : ℂ) := by
  have h : star (P * Y).trace = (P * Y).trace := by
    rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hP.eq, hY.eq, Matrix.trace_mul_comm]
  exact (Complex.conj_eq_iff_re.mp h).symm

section Herm

variable {H : ℝ → Matrix (Fin d) (Fin d) ℂ} {S : SimpleSpectrum H} {φ χ : ℝ → ℝ} {w : ℝ}

theorem frameM_isHermitian (h : DriftHyp H S φ χ w) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (frameM H S φ s).IsHermitian := by
  have hφs := h.flat.mapsTo hs
  have hP := S.proj_herm _ hφs
  have hD : (deriv H (φ s)).IsHermitian :=
    isHermitian_deriv_of_herm h.herm (h.smooth.differentiable (by simp)) _
  unfold frameM
  rw [IsHermitian, conjTranspose_sum]
  simp only [conjTranspose_sum, conjTranspose_smul, conjTranspose_mul, (hP _).eq, hD.eq, Complex.star_def,
    Complex.conj_ofReal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [show deriv φ s * (S.lam b (φ s) - S.lam a (φ s)) = -(deriv φ s * (S.lam a (φ s) - S.lam b (φ s))) by ring,
    frameMult_neg, Matrix.mul_assoc]

theorem frameA_isHermitian (h : DriftHyp H S φ χ w) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (frameA H φ s).IsHermitian := by
  rw [frameA_eq h hs]
  exact (isHermitian_real_smul _ (h.herm _)).add (isHermitian_real_smul _ (frameM_isHermitian h hs))

theorem deriv_frameA_isHermitian (h : DriftHyp H S φ χ w) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    (deriv (frameA H φ) s).IsHermitian := by
  by_cases hd : DifferentiableAt ℝ (frameA H φ) s
  · have h1 := hd.hasDerivAt.star
    have hev : (fun t ↦ star (frameA H φ t)) =ᶠ[𝓝 s] frameA H φ :=
      Filter.eventually_of_mem (Icc_mem_nhds hs.1 hs.2) fun t ht ↦ (frameA_isHermitian h ht).eq
    exact (h1.congr_of_eventuallyEq hev.symm).unique hd.hasDerivAt
  · rw [deriv_zero_of_not_differentiableAt hd]
    exact isHermitian_zero

theorem PhiOn_two_isHermitian (h : DriftHyp H S φ χ w) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (PhiOn (Icc 0 1) (Hphi H φ) 2 s).IsHermitian := by
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    h.flat.continuous_deriv.continuousOn
  have hw' : max w 0 * deriv φ s₀ < 2 * π := by
    rcases le_total 0 w with hw | hw
    · rw [max_eq_left hw]; exact h.flat.width s₀ hs₀
    · rw [max_eq_right hw, zero_mul]; positivity
  have hHh : ∀ t ∈ Icc (0 : ℝ) 1, (Hphi H φ t).IsHermitian := fun t _ ↦ isHermitian_Hphi h.herm φ t
  refine PhiOn_isHermitian (Hphi H φ) hHh hw' (fun t ht i j ↦ ?_) 2 s hs
  have hφt := h.flat.mapsTo ht
  have hdec := Hphi_decomp h ht
  obtain ⟨p, hp⟩ := exists_eigenvalue_eq_of_decomp (hHh t ht) _ _ hdec (S.mul_proj _ hφt) (S.sum_proj _ hφt) i
  obtain ⟨q, hq⟩ := exists_eigenvalue_eq_of_decomp (hHh t ht) _ _ hdec (S.mul_proj _ hφt) (S.sum_proj _ hφt) j
  rw [hp, hq, ← mul_sub, abs_mul, abs_of_nonneg (h.flat.deriv_nonneg t ht)]
  calc deriv φ t * |S.lam p (φ t) - S.lam q (φ t)| ≤ deriv φ t * max w 0 :=
        mul_le_mul_of_nonneg_left ((h.width _ hφt p q).trans (le_max_left _ _)) (h.flat.deriv_nonneg t ht)
    _ ≤ deriv φ s₀ * max w 0 := mul_le_mul_of_nonneg_right (hmax ht) (le_max_right _ _)
    _ = max w 0 * deriv φ s₀ := mul_comm _ _

/-- `Y = Φ₂[H_φ] + ½[A,[A,H_φ]] + A' + χH_φ` is Hermitian inside `[0, 1]`. -/
theorem secondGen_isHermitian (h : DriftHyp H S φ χ w) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    (secondGen H φ χ s).IsHermitian := by
  have hs' := Ioo_subset_Icc_self hs
  have hA := frameA_isHermitian h hs'
  have hHs := isHermitian_Hphi h.herm φ s
  have hB : (frameA H φ s * (frameA H φ s * Hphi H φ s - Hphi H φ s * frameA H φ s) -
      (frameA H φ s * Hphi H φ s - Hphi H φ s * frameA H φ s) * frameA H φ s).IsHermitian := by
    unfold IsHermitian
    simp only [conjTranspose_sub, conjTranspose_mul, hA.eq, hHs.eq]
    noncomm_ring
  have hhalf : ((1 / 2 : ℂ) • (frameA H φ s * (frameA H φ s * Hphi H φ s - Hphi H φ s * frameA H φ s) -
      (frameA H φ s * Hphi H φ s - Hphi H φ s * frameA H φ s) * frameA H φ s)).IsHermitian := by
    have := isHermitian_real_smul (1 / 2) hB
    simpa using this
  unfold secondGen
  exact (((PhiOn_two_isHermitian h hs').add hhalf).add (deriv_frameA_isHermitian h hs)).add
    (isHermitian_real_smul _ hHs)

end Herm

section Average

/-- `∂_u U(Tu) = −iT H(u) U(Tu)` on `[0, 1]` for an evolution `U` of `H(t/T)` on `[0, T]`. -/
theorem hasDerivWithinAt_evol_rescale {H : ℝ → 𝕄} (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hHc : ContinuousOn H (Icc 0 1)) {T : ℝ} (hT : 0 < T) {U : ℝ → 𝕄}
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T) :
    ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s ↦ U (T * s)) (-((T : ℂ) * I) • (H s * U (T * s)))
      (Icc 0 1) s := by
  have hmapsT : MapsTo (fun s : ℝ ↦ T * s) (Icc 0 1) (Icc 0 T) := fun s hs ↦
    ⟨mul_nonneg hT.le hs.1, by nlinarith [hs.2]⟩
  have hmaps' : MapsTo (fun t : ℝ ↦ t / T) (Icc 0 T) (Icc 0 1) := fun t ht ↦
    ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩
  have hUd : ∀ t ∈ Icc 0 T, HasDerivWithinAt U (-I • (H (t / T) * U t)) (Icc 0 T) t :=
    hasDerivWithinAt_of_isEvolution hT (fun t ht ↦ hH _ (hmaps' ht))
      (hHc.comp (continuous_id.div_const _).continuousOn hmaps') hU
  intro s hs
  have hl : HasDerivWithinAt (fun s : ℝ ↦ T * s) T (Icc 0 1) s := by
    simpa using (hasDerivWithinAt_id s (Icc (0 : ℝ) 1)).const_mul T
  have h1 := (hUd (T * s) (hmapsT hs)).scomp s hl hmapsT
  refine h1.congr_deriv ?_
  rw [mul_div_cancel_left₀ s hT.ne', ← Complex.coe_smul, smul_smul]
  congr 1
  ring

/-- `norm_integral_conj_sub_le` with the decomposition of `Y` required only inside `[0, 1]`. -/
theorem norm_integral_conj_sub_le_Ioo {W G X X' Yf : ℝ → 𝕄} {y : Fin d → ℝ → ℝ} {P : Fin d → ℝ → 𝕄}
    {P₀ : Fin d → 𝕄} {T a b c m : ℝ} (hT : 0 < T) {S : Set ℝ}
    (hS : S.Countable) (hWc : ContinuousOn W (Icc 0 1))
    (hWu : ∀ s ∈ Icc (0 : ℝ) 1, star (W s) * W s = 1)
    (hWd : ∀ s ∈ Ioo (0 : ℝ) 1, s ∉ S → HasDerivAt W (-((T : ℂ) * I) • (G s * W s)) s)
    (hGc : ContinuousOn G (Icc 0 1)) (hG : ∀ s ∈ Ioo (0 : ℝ) 1, (G s).IsHermitian)
    (hXc : ContinuousOn X (Icc 0 1)) (hX'c : ContinuousOn X' (Icc 0 1))
    (hXd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt X (X' s) s)
    (ha : ∀ s ∈ Icc (0 : ℝ) 1, ‖X s‖ ≤ a) (hb : ∀ s ∈ Icc (0 : ℝ) 1, ‖X' s‖ ≤ b)
    (hyc : ∀ p, ContinuousOn (y p) (Icc 0 1)) (hPc : ∀ p, ContinuousOn (P p) (Icc 0 1))
    (hym : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, |y p s| ≤ m)
    (had : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, ‖W s * P₀ p * star (W s) - P p s‖ ≤ c / T)
    (hY : ∀ s ∈ Ioo (0 : ℝ) 1, Yf s = ∑ p, ((y p s : ℝ) : ℂ) • P p s + (G s * X s - X s * G s)) :
    ‖(∫ s in (0 : ℝ)..1, star (W s) * Yf s * W s) -
        ∑ p, (((∫ s in (0 : ℝ)..1, y p s) : ℝ) : ℂ) • P₀ p‖ ≤
      (2 * a + b) / T + d * (m * (c / T)) := by
  have key := norm_integral_conj_sub_le
    (Yf := fun s ↦ ∑ p, ((y p s : ℝ) : ℂ) • P p s + (G s * X s - X s * G s)) hT hS hWc hWu hWd hGc hG hXc hX'c
    hXd ha hb hyc hPc hym had (fun s _ ↦ rfl)
  have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc (0 : ℝ) 1 → star (W s) * Yf s * W s =
      star (W s) * (∑ p, ((y p s : ℝ) : ℂ) • P p s + (G s * X s - X s * G s)) * W s := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_singleton (1 : ℝ))] with s hs1 hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, lt_of_le_of_ne hs.2 (fun he ↦ hs1 (by simp [he]))⟩
    rw [hY s hs']
  rw [intervalIntegral.integral_congr_ae hae]
  exact key

variable {H : ℝ → Matrix (Fin d) (Fin d) ℂ} {S : SimpleSpectrum H} {φ χ : ℝ → ℝ} {w : ℝ}

/-- `Y` with `A'` taken within `[0, 1]`: equal to `secondGen` inside, continuous on `[0, 1]`. -/
def secondGenW (H : ℝ → Matrix (Fin d) (Fin d) ℂ) (φ χ : ℝ → ℝ) (s : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  PhiOn (Icc 0 1) (Hphi H φ) 2 s + (1 / 2 : ℂ) • (frameA H φ s * (frameA H φ s * Hphi H φ s -
    Hphi H φ s * frameA H φ s) - (frameA H φ s * Hphi H φ s - Hphi H φ s * frameA H φ s) * frameA H φ s) +
    derivWithin (frameA H φ) (Icc 0 1) s + ((χ s : ℝ) : ℂ) • Hphi H φ s

theorem secondGenW_eq {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : secondGenW H φ χ s = secondGen H φ χ s := by
  unfold secondGenW secondGen
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]

theorem Hphi_width (h : DriftHyp H S φ χ w) : ∃ w' : ℝ, w' < 2 * π ∧ ∀ t (_ : t ∈ Icc (0 : ℝ) 1) (i j : Fin d),
    |(isHermitian_Hphi h.herm φ t).eigenvalues i - (isHermitian_Hphi h.herm φ t).eigenvalues j| ≤ w' := by
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    h.flat.continuous_deriv.continuousOn
  refine ⟨max w 0 * deriv φ s₀, ?_, fun t ht i j ↦ ?_⟩
  · rcases le_total 0 w with hw | hw
    · rw [max_eq_left hw]; exact h.flat.width s₀ hs₀
    · rw [max_eq_right hw, zero_mul]; positivity
  have hφt := h.flat.mapsTo ht
  have hdec := Hphi_decomp h ht
  obtain ⟨p, hp⟩ := exists_eigenvalue_eq_of_decomp (isHermitian_Hphi h.herm φ t) _ _ hdec (S.mul_proj _ hφt)
    (S.sum_proj _ hφt) i
  obtain ⟨q, hq⟩ := exists_eigenvalue_eq_of_decomp (isHermitian_Hphi h.herm φ t) _ _ hdec (S.mul_proj _ hφt)
    (S.sum_proj _ hφt) j
  rw [hp, hq, ← mul_sub, abs_mul, abs_of_nonneg (h.flat.deriv_nonneg t ht)]
  calc deriv φ t * |S.lam p (φ t) - S.lam q (φ t)| ≤ deriv φ t * max w 0 :=
        mul_le_mul_of_nonneg_left ((h.width _ hφt p q).trans (le_max_left _ _)) (h.flat.deriv_nonneg t ht)
    _ ≤ deriv φ s₀ * max w 0 := mul_le_mul_of_nonneg_right (hmax ht) (le_max_right _ _)
    _ = max w 0 * deriv φ s₀ := mul_comm _ _

theorem continuousOn_secondGenW [NeZero d] (h : DriftHyp H S φ χ w) :
    ContinuousOn (secondGenW H φ χ) (Icc 0 1) := by
  obtain ⟨w', hw', hwidth⟩ := Hphi_width h
  have hu := uniqueDiffOn_Icc (zero_lt_one' ℝ)
  have hΦ : ContinuousOn (PhiOn (Icc 0 1) (Hphi H φ) 2) (Icc 0 1) :=
    (contDiffOn_PhiOn hu (Hphi H φ) (fun t _ ↦ isHermitian_Hphi h.herm φ t) hw' hwidth
      (contDiff_Hphi h).contDiffOn 2).continuousOn
  have hA := (frameA_contDiffOn h).continuousOn
  have hAd := (frameA_contDiffOn h).continuousOn_derivWithin hu le_rfl
  have hHc : ContinuousOn (Hphi H φ) (Icc 0 1) := (contDiff_Hphi h).continuous.continuousOn
  have hχ : ContinuousOn (fun s ↦ ((χ s : ℝ) : ℂ)) (Icc 0 1) :=
    (Complex.continuous_ofReal.comp h.chi_smooth.continuous).continuousOn
  have hB := (hA.mul hHc).sub (hHc.mul hA)
  exact ((hΦ.add (continuousOn_const.smul ((hA.mul hB).sub (hB.mul hA)))).add hAd).add (hχ.smul hHc)

/-- **The averaging of Theorem `thm:drift`.** For every evolution `U` of `H(t/T)`, with `W(s) = U(Tφ(s))`,
`‖∫₀¹ W⁻¹ Y W − Σ_p ω_p P_p(0)‖ ≤ C/T`: Lemma `lem:offdiag` and the integration by parts for the off-diagonal part,
the first adiabatic theorem and Lemma `lem:diag` for the diagonal part. -/
theorem integral_conj_secondGen (h : DriftHyp H S φ χ w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T → ∀ U : ℝ → Matrix (Fin d) (Fin d) ℂ,
      IsEvolution (fun t ↦ H (t / T)) U 0 T →
      ‖(∫ s in (0 : ℝ)..1, star (U (T * φ s)) * secondGen H φ χ s * U (T * φ s)) -
          ∑ p, ((drift H S φ χ p : ℝ) : ℂ) • S.P p 0‖ ≤ C / T := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    refine ⟨0, le_rfl, fun T _ U _ ↦ ?_⟩
    rw [show ∀ M : Matrix (Fin 0) (Fin 0) ℂ, ‖M‖ = 0 from fun M ↦ by rw [Subsingleton.elim M 0, norm_zero],
      zero_div]
  haveI : NeZero d := ⟨hd.ne'⟩
  have hHh01 : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian := fun s _ ↦ h.herm s
  have hHc : ContinuousOn H (Icc 0 1) := h.smooth.continuous.continuousOn
  have hmap := h.flat.mapsTo
  obtain ⟨X, hXsm, hXeq⟩ := averaging_offdiag h
  have hu := uniqueDiffOn_Icc (zero_lt_one' ℝ)
  have hX'c : ContinuousOn (derivWithin X (Icc 0 1)) (Icc 0 1) := hXsm.continuousOn_derivWithin hu le_rfl
  obtain ⟨a', ha'⟩ := isCompact_Icc.exists_bound_of_continuousOn hXsm.continuousOn
  obtain ⟨b', hb'⟩ := isCompact_Icc.exists_bound_of_continuousOn hX'c
  set y : Fin d → ℝ → ℝ := fun p s ↦ (S.P p (φ s) * secondGenW H φ χ s).trace.re with hy
  have hYc := continuousOn_secondGenW h
  have hPc : ∀ p, ContinuousOn (fun s ↦ S.P p (φ s)) (Icc 0 1) := fun p ↦ S.continuousOn_P_comp h.flat p
  have hyc : ∀ p, ContinuousOn (y p) (Icc 0 1) := fun p ↦
    (trRe d).continuous.comp_continuousOn ((hPc p).mul hYc)
  have hm : ∀ p, ∃ m, ∀ s ∈ Icc (0 : ℝ) 1, ‖y p s‖ ≤ m := fun p ↦
    isCompact_Icc.exists_bound_of_continuousOn (hyc p)
  choose mp hmp using hm
  set m := ∑ p, |mp p| with hmdef
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun p _ ↦ abs_nonneg _
  have hym : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, |y p s| ≤ m := fun p s hs ↦ by
    have := hmp p s hs
    rw [Real.norm_eq_abs] at this
    exact this.trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun q ↦ |mp q|) (fun q _ ↦ abs_nonneg (mp q)) (Finset.mem_univ p)))
  have hadb := fun p ↦ S.adiabatic_first hHh01 hHc p
  choose cp hcp0 hcp using hadb
  set c := ∑ p, cp p with hcdef
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun p _ ↦ hcp0 p
  set a := max a' 0 with hadef
  set b := max b' 0 with hbdef
  have ha0 : 0 ≤ a := le_max_right _ _
  have hb0 : 0 ≤ b := le_max_right _ _
  refine ⟨2 * a + b + d * (m * c), add_nonneg (add_nonneg (mul_nonneg zero_le_two ha0) hb0)
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hm0 hc0)), fun T hT U hU ↦ ?_⟩
  have hVd := hasDerivWithinAt_evol_rescale hHh01 hHc hT hU
  have hmapsT : ∀ r ∈ Icc (0 : ℝ) 1, T * r ∈ Icc 0 T := fun r hr ↦
    ⟨mul_nonneg hT.le hr.1, by nlinarith [hr.2]⟩
  have hφd : ∀ s, HasDerivAt φ (deriv φ s) s := fun s ↦
    (h.flat.smooth.differentiable (by simp) s).hasDerivAt
  have hWd : ∀ s ∈ Ioo (0 : ℝ) 1, s ∉ (∅ : Set ℝ) →
      HasDerivAt (fun s ↦ U (T * φ s)) (-((T : ℂ) * I) • (Hphi H φ s * U (T * φ s))) s := by
    intro s hs _
    have hs' := Ioo_subset_Icc_self hs
    have h1 := (hVd (φ s) (hmap hs')).scomp s (hφd s).hasDerivWithinAt hmap
    have h2 := h1.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    convert h2 using 1
    rw [Hphi, ← Complex.coe_smul, smul_smul, Matrix.smul_mul, smul_smul]
    congr 1
    ring
  have hWc : ContinuousOn (fun s ↦ U (T * φ s)) (Icc 0 1) := fun s hs ↦
    ((hVd (φ s) (hmap hs)).continuousWithinAt).comp h.flat.smooth.continuous.continuousWithinAt hmap
  have hWu : ∀ s ∈ Icc (0 : ℝ) 1, star (U (T * φ s)) * U (T * φ s) = 1 := fun s hs ↦
    hU.2.2.1 _ (hmapsT _ (hmap hs))
  have hGc : ContinuousOn (Hphi H φ) (Icc 0 1) := (contDiff_Hphi h).continuous.continuousOn
  have hXd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt X (derivWithin X (Icc 0 1) s) s := fun s hs ↦
    ((hXsm.differentiableOn one_ne_zero) s (Ioo_subset_Icc_self hs)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)
  have had : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖U (T * φ s) * S.P p 0 * star (U (T * φ s)) - S.P p (φ s)‖ ≤ c / T := fun p s hs ↦
    (hcp p T hT U hU (φ s) (hmap hs)).trans (div_le_div_of_nonneg_right
      (Finset.single_le_sum (f := cp) (fun q _ ↦ hcp0 q) (Finset.mem_univ p)) hT.le)
  have hY : ∀ s ∈ Ioo (0 : ℝ) 1, secondGen H φ χ s = ∑ p, ((y p s : ℝ) : ℂ) • S.P p (φ s) +
      (Hphi H φ s * X s - X s * Hphi H φ s) := by
    intro s hs
    have hs' := Ioo_subset_Icc_self hs
    have hφs := hmap hs'
    have hPYP : ∀ p, S.P p (φ s) * secondGen H φ χ s * S.P p (φ s) = ((y p s : ℝ) : ℂ) • S.P p (φ s) := by
      intro p
      rw [proj_mul_mul_proj_of_trace_one (S.proj_herm _ hφs p) (by rw [S.mul_proj _ hφs, if_pos rfl])
        (S.trace_proj _ hφs p), trace_mul_eq_re_of_isHermitian (S.proj_herm _ hφs p) (secondGen_isHermitian h hs)]
      simp only [hy, secondGenW_eq hs]
    rw [hXeq s hs']
    simp only [hPYP]
    abel
  have key := norm_integral_conj_sub_le_Ioo (W := fun s ↦ U (T * φ s)) (G := Hphi H φ) (X := X)
    (X' := derivWithin X (Icc 0 1)) (Yf := secondGen H φ χ) (y := y) (P := fun p s ↦ S.P p (φ s))
    (P₀ := fun p ↦ S.P p 0) (a := a) (b := b) (c := c) (m := m) hT Set.countable_empty hWc hWu hWd hGc
    (fun s _ ↦ isHermitian_Hphi h.herm φ s) hXsm.continuousOn hX'c hXd
    (fun s hs ↦ (ha' s hs).trans (le_max_left _ _)) (fun s hs ↦ (hb' s hs).trans (le_max_left _ _))
    hyc hPc hym had hY
  have hint : ∀ p, ∫ s in (0 : ℝ)..1, y p s = drift H S φ χ p := by
    intro p
    rw [← diag_integral_eq_drift h p]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_singleton (1 : ℝ))] with s hs1 hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, lt_of_le_of_ne hs.2 (fun he ↦ hs1 (by simp [he]))⟩
    simp only [hy, secondGenW_eq hs']
  simp only [hint] at key
  refine key.trans (le_of_eq ?_)
  field_simp

end Average

end RoundedClocksExt
