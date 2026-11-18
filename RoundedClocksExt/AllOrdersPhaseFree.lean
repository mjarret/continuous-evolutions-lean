/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersNonAliased
public import RoundedClocksExt.AllOrdersEigenstate
public import UnitaryProducts.PaperProof.RotatingFrame

/-!
# Item (14): phase-free (adjoint) forms of Theorem 1

* `norm_conj_sub_conj_le`: `‖V X V* − W X W*‖ ≤ 2 ‖V − W‖ ‖X‖` for contractions `V`, `W`;
* `thm_all_adjoint_of_isUnit`, `thm_all_adjoint_nonaliased`: under non-aliasing,
  `‖Ad_{V(T)} − Ad_{F₁ U_K(T) F₀}‖ ≤ 2 C_K T^{-K}` on matrices with the operator norm;
* `tracelessCorr`, `evolution_tracelessCorr`: replacing `Φₙ` by `Φₙ − (tr Φₙ / d) 1` multiplies the evolution
  `U_K(t)` by a scalar phase `e^{iφ(t)}` (the earlier paper's `scalar_phase_evolution`, cited);
* `endFactors_tracelessCorr`: hence `F₁ U_K(T) F₀` changes by a global phase only and its adjoint action not at all
  (the corrections enter only modulo scalars, the radical of the Killing form).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix MeasureTheory
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- Adjoint actions of contractions are `2‖V − W‖`-close: `V X V* − W X W* = (V − W) X V* + W X (V − W)*`. -/
theorem norm_conj_sub_conj_le {V W : 𝕄} (hV : ‖V‖ ≤ 1) (hW : ‖W‖ ≤ 1) (X : 𝕄) :
    ‖V * X * star V - W * X * star W‖ ≤ 2 * ‖V - W‖ * ‖X‖ := by
  have e : V * X * star V - W * X * star W = (V - W) * X * star V + W * X * star (V - W) := by
    rw [star_sub]; noncomm_ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖(V - W) * X * star V‖ ≤ ‖V - W‖ * ‖X‖ := by
    calc ‖(V - W) * X * star V‖ ≤ ‖V - W‖ * ‖X‖ * ‖star V‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ ‖V - W‖ * ‖X‖ * 1 := by gcongr; rw [norm_star]; exact hV
      _ = ‖V - W‖ * ‖X‖ := mul_one _
  have h2 : ‖W * X * star (V - W)‖ ≤ ‖V - W‖ * ‖X‖ := by
    calc ‖W * X * star (V - W)‖ ≤ ‖W‖ * ‖X‖ * ‖star (V - W)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖X‖ * ‖V - W‖ := by rw [norm_star]; gcongr
      _ = ‖V - W‖ * ‖X‖ := by ring
  linarith

theorem norm_mul_le_one' {A B : 𝕄} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) : ‖A * B‖ ≤ 1 :=
  (norm_mul_le _ _).trans (mul_le_one₀ hA (norm_nonneg _) hB)

/-- The end-factor product `F₁ U(T) F₀` of an evolution is a contraction. -/
theorem norm_endFactors_le {H : ℝ → 𝕄} (hH0 : (H 0).IsHermitian) (hH1 : (H 1).IsHermitian) {G U : ℝ → 𝕄}
    {T : ℝ} (hT : 1 ≤ T) (hU : IsEvolution G U 0 T) :
    ‖(evol (H 1) (1 / 2) * (U (T - 1 / 2) * star (U T))) * U T *
      (star (U (1 / 2)) * evol (H 0) (1 / 2))‖ ≤ 1 := by
  have hu : ∀ t ∈ Icc (0 : ℝ) T, ‖U t‖ ≤ 1 := fun t ht ↦ norm_le_one_of_star_mul_self (hU.2.2.1 t ht)
  have hus : ∀ t ∈ Icc (0 : ℝ) T, ‖star (U t)‖ ≤ 1 := fun t ht ↦ by rw [norm_star]; exact hu t ht
  have m1 : (T - 1 / 2) ∈ Icc (0 : ℝ) T := ⟨by linarith, by linarith⟩
  have m2 : T ∈ Icc (0 : ℝ) T := ⟨by linarith, le_rfl⟩
  have m3 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) T := ⟨by norm_num, by linarith⟩
  exact norm_mul_le_one' (norm_mul_le_one' (norm_mul_le_one' (norm_evol_le hH1 _)
    (norm_mul_le_one' (hu _ m1) (hus _ m2))) (hu _ m2))
    (norm_mul_le_one' (hus _ m3) (norm_evol_le hH0 _))

/-- **Theorem 1, adjoint form, under invertibility of the cell averages.** With the constant `C` of
`thm_all_of_isUnit`, for every `T ≥ 2`, every evolution `U_K` of `t ↦ H_K(t/T)` and every matrix `X`:
`‖V(T) X V(T)* − W X W*‖ ≤ 2 C T^{-K} ‖X‖`, `W = F₁ U_K(T) F₀`; i.e. `‖Ad_V − Ad_W‖ ≤ 2 C_K T^{-K}` in the operator
norm on matrices. -/
theorem thm_all_adjoint_of_isUnit (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s))) (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄,
      IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T → ∀ X : 𝕄,
      ‖roundedClock H T * X * star (roundedClock H T) -
          ((evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T))) * U T *
            (star (U (1 / 2)) * evol (H 0) (1 / 2))) * X *
          star ((evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T))) * U T *
            (star (U (1 / 2)) * evol (H 0) (1 / 2)))‖ ≤ 2 * C / (T : ℝ) ^ K * ‖X‖ := by
  obtain ⟨-, -, -, -, h5⟩ := thm_all_of_isUnit H hH hunit hsm
  obtain ⟨C, hC0, hC⟩ := h5 K
  refine ⟨C, hC0, fun T hT U hU X ↦ ?_⟩
  have hV : ‖roundedClock H T - (evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T))) * U T *
      (star (U (1 / 2)) * evol (H 0) (1 / 2))‖ ≤ C / (T : ℝ) ^ K := (hC T hT U hU).2
  have hVn : ‖roundedClock H T‖ ≤ 1 :=
    norm_le_one_of_star_mul_self (Unitary.star_mul_self_of_mem (roundedClock_mem_unitary H hH (by omega)))
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  have hWn := norm_endFactors_le (hH 0 ⟨le_rfl, zero_le_one⟩) (hH 1 ⟨zero_le_one, le_rfl⟩) hT1 hU
  refine (norm_conj_sub_conj_le hVn hWn X).trans ?_
  calc 2 * ‖roundedClock H T - _‖ * ‖X‖ ≤ 2 * (C / (T : ℝ) ^ K) * ‖X‖ := by gcongr
    _ = 2 * C / (T : ℝ) ^ K * ‖X‖ := by ring

/-- **Theorem 1, adjoint form, under non-aliasing (no width):** `‖Ad_{V(T)} − Ad_{F₁ U_K(T) F₀}‖ ≤ 2 C_K T^{-K}`. -/
theorem thm_all_adjoint_nonaliased (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hna : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), NonAliased (hH s hs)) (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄,
      IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T → ∀ X : 𝕄,
      ‖roundedClock H T * X * star (roundedClock H T) -
          ((evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T))) * U T *
            (star (U (1 / 2)) * evol (H 0) (1 / 2))) * X *
          star ((evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T))) * U T *
            (star (U (1 / 2)) * evol (H 0) (1 / 2)))‖ ≤ 2 * C / (T : ℝ) ^ K * ‖X‖ :=
  thm_all_adjoint_of_isUnit H hH (isUnit_cellAvgL_on_of_nonAliased hH hna) hsm K

/-! ## The corrections enter only modulo scalars -/

/-- The trace-free part `Φₙ − (tr Φₙ / d) 1` of the corrections (with the real part of the trace, which is the
trace for Hermitian `Φₙ`). -/
def tracelessCorr (Φ : ℕ → ℝ → 𝕄) (n : ℕ) (s : ℝ) : 𝕄 :=
  Φ n s - ((((Φ n s).trace).re / d : ℝ) : ℂ) • 1

theorem corrGen_tracelessCorr (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (K : ℕ) (ε s : ℝ) :
    corrGen H (tracelessCorr Φ) K ε s =
      corrGen H Φ K ε s - ((∑ n ∈ Finset.Icc 1 K, ε ^ n * (((Φ n s).trace).re / d) : ℝ) : ℂ) • 1 := by
  have e : ((∑ n ∈ Finset.Icc 1 K, ε ^ n * (((Φ n s).trace).re / d) : ℝ) : ℂ) • (1 : 𝕄) =
      ∑ n ∈ Finset.Icc 1 K, ε ^ n • (((((Φ n s).trace).re / d : ℝ) : ℂ) • (1 : 𝕄)) := by
    rw [Complex.ofReal_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Complex.ofReal_mul, SemigroupAction.mul_smul, Complex.coe_smul]
  rw [e]
  simp only [corrGen, tracelessCorr, smul_sub, Finset.sum_sub_distrib]
  abel

theorem isHermitian_sub_real_smul_one {A : 𝕄} (hA : A.IsHermitian) (r : ℝ) :
    (A - (r : ℂ) • (1 : 𝕄)).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hA.eq, Complex.star_def, Complex.conj_ofReal]

/-- **Scalar parts of the corrections only change a phase.** If `U` and `U'` are evolutions on `[0, T]` of
`t ↦ H_K(t/T)` built from `Φ` and from its trace-free part `tracelessCorr Φ` (`ε = 1/T`), then
`U'(t) = e^{iφ(t)} U(t)` on `[0, T]` for a real `φ` (`φ(t) = ∫₀ᵗ Σₙ T^{-n} tr Φₙ(u/T)/d du`). -/
theorem evolution_tracelessCorr (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hΦsm : ∀ n, ContDiffOn ℝ ∞ (Φ n) (Icc 0 1)) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hΦh : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (Φ n s).IsHermitian) (K : ℕ) {T : ℝ} (hT : 0 < T) {U U' : ℝ → 𝕄}
    (hU : IsEvolution (fun t ↦ corrGen H Φ K (1 / T) (t / T)) U 0 T)
    (hU' : IsEvolution (fun t ↦ corrGen H (tracelessCorr Φ) K (1 / T) (t / T)) U' 0 T) :
    ∃ φ : ℝ → ℝ, ∀ t ∈ Icc (0 : ℝ) T, U' t = Complex.exp ((φ t : ℂ) * I) • U t := by
  have hmaps : MapsTo (fun t : ℝ ↦ t / T) (Icc 0 T) (Icc 0 1) := fun t ht ↦
    ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩
  set f : ℝ → ℝ := fun t ↦ ∑ n ∈ Finset.Icc 1 K, (1 / T) ^ n * (((Φ n (t / T)).trace).re / d) with hfdef
  have hfc : ContinuousOn f (Icc 0 T) := by
    refine continuousOn_finset_sum _ fun n _ ↦ ?_
    refine continuousOn_const.mul (ContinuousOn.div_const ?_ _)
    exact Complex.continuous_re.comp_continuousOn ((continuous_id.matrix_trace).comp_continuousOn
      ((hΦsm n).continuousOn.comp (continuous_id.div_const _).continuousOn hmaps))
  set φ : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, f u with hφdef
  have hφc : ContinuousOn φ (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := T)
      (hfc.integrableOn_compact isCompact_Icc |>.mono_set (by rw [uIcc_of_le hT.le]))
    rwa [uIcc_of_le hT.le] at h
  have hφ0 : φ 0 = 0 := intervalIntegral.integral_same
  have hφd : ∀ t ∈ Ioo (0 : ℝ) T, t ∉ (∅ : Set ℝ) → HasDerivAt φ (f t) t := by
    intro t ht _
    have hii : IntervalIntegrable f volume 0 t :=
      (hfc.mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le
    exact intervalIntegral.integral_hasDerivAt_right hii
      ((hfc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hfc.continuousAt (Icc_mem_nhds ht.1 ht.2))
  have hph := scalar_phase_evolution hU hφc hφ0 ∅ countable_empty hφd
  have hgen : (fun t ↦ corrGen H Φ K (1 / T) (t / T) - (f t : ℂ) • (1 : 𝕄)) =
      fun t ↦ corrGen H (tracelessCorr Φ) K (1 / T) (t / T) := by
    funext t
    rw [corrGen_tracelessCorr]
  rw [hgen] at hph
  have hGh : ∀ t ∈ Icc (0 : ℝ) T, (corrGen H (tracelessCorr Φ) K (1 / T) (t / T)).IsHermitian := by
    intro t ht
    rw [corrGen_tracelessCorr]
    exact isHermitian_sub_real_smul_one (corrGen_isHermitian_on hH hΦh K _ (hmaps ht)) _
  have hGc : ContinuousOn (fun t ↦ corrGen H (tracelessCorr Φ) K (1 / T) (t / T)) (Icc 0 T) := by
    rw [← hgen]
    refine ContinuousOn.sub ?_ ((Complex.continuous_ofReal.comp_continuousOn hfc).smul continuousOn_const)
    exact (continuousOn_corrGen hsm hΦsm K _).comp (continuous_id.div_const _).continuousOn hmaps
  obtain ⟨U₀, -, huniq⟩ := exists_unique_evolution _ T hT hGh
    (UnitaryProducts.Prose.regulated_of_continuousOn hGc)
  exact ⟨φ, fun t ht ↦ (huniq U' hU' ht).trans (huniq _ hph ht).symm⟩

/-- **The end-factor product changes by a global phase only.** In the situation of `evolution_tracelessCorr`
(`T ≥ 1`), `F₁' U'(T) F₀' = z • F₁ U(T) F₀` with `|z| = 1`, `z = e^{iθ}`; hence the adjoint actions agree. -/
theorem endFactors_tracelessCorr (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hΦsm : ∀ n, ContDiffOn ℝ ∞ (Φ n) (Icc 0 1)) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hΦh : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (Φ n s).IsHermitian) (K : ℕ) {T : ℝ} (hT : 1 ≤ T) {U U' : ℝ → 𝕄}
    (hU : IsEvolution (fun t ↦ corrGen H Φ K (1 / T) (t / T)) U 0 T)
    (hU' : IsEvolution (fun t ↦ corrGen H (tracelessCorr Φ) K (1 / T) (t / T)) U' 0 T) :
    ∃ θ : ℝ, (evol (H 1) (1 / 2) * (U' (T - 1 / 2) * star (U' T))) * U' T *
        (star (U' (1 / 2)) * evol (H 0) (1 / 2)) =
      Complex.exp ((θ : ℂ) * I) • ((evol (H 1) (1 / 2) * (U (T - 1 / 2) * star (U T))) * U T *
        (star (U (1 / 2)) * evol (H 0) (1 / 2))) := by
  obtain ⟨φ, hφ⟩ := evolution_tracelessCorr H Φ hsm hΦsm hH hΦh K (by linarith) hU hU'
  have m1 : (T - 1 / 2) ∈ Icc (0 : ℝ) T := ⟨by linarith, by linarith⟩
  have m2 : T ∈ Icc (0 : ℝ) T := ⟨by linarith, le_rfl⟩
  have m3 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) T := ⟨by norm_num, by linarith⟩
  have hst : ∀ x : ℝ, star (Complex.exp ((x : ℂ) * I)) = Complex.exp (((-x : ℝ) : ℂ) * I) := fun x ↦ by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring_nf
  refine ⟨φ (T - 1 / 2) + -φ T + φ T + -φ (1 / 2), ?_⟩
  rw [hφ _ m1, hφ _ m2, hφ _ m3, star_smul, star_smul, hst, hst]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

end RoundedClocksExt
