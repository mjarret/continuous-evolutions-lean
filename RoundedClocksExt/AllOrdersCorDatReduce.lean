/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersCorDatFlat
public import UnitaryProducts.PaperProof.PropTransfer

/-!
# Corollary `dat` (item (10)): the proof of the corollary from Lemma `unif`

`LemUnif d K` is the conclusion of Lemma `lem:unif` of allorders.tex (Section 3) in dimension `d` at order `K`: the
leakage bound of Jansen–Ruskai–Seiler's Theorem 2, uniform over a family of time-dependent Hamiltonians on `ℂ^d` with
uniform `C^{K+2}` bounds, constant on `[0, 1/4]` and on `[3/4, 1]`, and with a common band whose edges keep a uniform
distance from the spectra. The .tex derives it from the cited JRS theorem by one block-diagonal family on
`⨁ ℂ^d`.

`cor_dat_of_lemUnif` is the proof of Corollary `cor:dat` in the .tex, given `LemUnif d K`:
* the band edges keep a distance `η > 0` from the spectrum (`band_dist_pos`), and for `T ≥ T₀` the corrected
  Hamiltonian `H_K = K̃_K` (ε = 1/T) is within `η/2` of `H` (`corrGen_sub_le`), so the band persists with distance
  `η/2` (`band_of_near`);
* `H_K` is flat at the two ends and equals `H` there (`corrGen_flat`, Lemma `lem:flat`), so the slowed family
  `s ↦ H_K(clampHalf s)` is `C^∞` with derivatives bounded uniformly in `T` (`contDiffOn_comp_clampHalf`,
  `corrGen_iteratedDerivWithin_bound`) and constant near the ends, with endpoint projectors `P`, `Q`;
* Lemma `unif` at the time scale `2T` and `evolution_clampHalf` give `‖(1 − Q) Ũ_K(T) P‖ ≤ C (2T)^{-K}`;
* Theorem `all` (`thm_all`) and the flat end half cells (`end_factors_sub_one_le_flat`) give
  `‖V(T) − Ũ_K(T)‖ = O(T^{-K})`, and the transfer of leakage bounds [RC, Proposition 2.4] (`prop_transfer`, cited)
  moves the bound to the product `W_T = e^{-iH((T-1)/T)} ⋯ e^{-iH(0)}`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **The conclusion of Lemma `lem:unif`** (allorders.tex) in dimension `d` at order `K`: for every family `F` of
`C^∞` Hermitian time-dependent Hamiltonians on `ℂ^d` with `sup_i ‖F_i^{(m)}‖_∞ < ∞` for `m ≤ K + 2`, each constant on
`[0, 1/4]` and on `[3/4, 1]`, with a common band `(bm, bp)` ([RC] Def 2.5) whose edges are at distance `≥ η > 0`
from every spectrum, there is `C` with `‖(1 − Q_i) U_i(T) P_i‖ ≤ C T^{-K}` for every member, every integer `T ≥ 1`
and the evolution `U_i` of `F_i(t/T)`. -/
def LemUnif (d K : ℕ) : Prop :=
  ∀ {ι : Type} (F : ι → ℝ → Matrix (Fin d) (Fin d) ℂ),
    (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (F i s).IsHermitian) →
    (∀ i, ContDiffOn ℝ ∞ (F i) (Icc 0 1)) →
    (∀ m ≤ K + 2, ∃ M : ℝ, ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin m (F i) (Icc 0 1) s‖ ≤ M) →
    (∀ i, (∀ s ∈ Icc (0 : ℝ) (1 / 4), F i s = F i 0) ∧ ∀ s ∈ Icc (3 / 4 : ℝ) 1, F i s = F i 1) →
    ∀ {bm bp : ℝ → ℝ}, (∀ i, spectralWindowFamily false (F i) bm bp) →
    ∀ {η : ℝ}, 0 < η →
    (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ spectrum ℂ (F i s), η ≤ ‖z - (bm s : ℂ)‖ ∧ η ≤ ‖z - (bp s : ℂ)‖) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ T : ℕ, 1 ≤ T → ∀ U : ℝ → Matrix (Fin d) (Fin d) ℂ,
      IsEvolution (fun t ↦ F i (t / T)) U 0 T →
      ‖(1 - spectralWindowProjector false (F i 1) (bm 1) (bp 1)) * U T *
          spectralWindowProjector false (F i 0) (bm 0) (bp 0)‖ ≤ C / (T : ℝ) ^ K

/-- Non-aliased form of `cor_dat_continuous`: the width hypothesis is replaced by invertibility of the cell average
`S(ad_{H(s)})` (`cellAvgL`) for every `s`; see `isUnit_cellAvgL_iff_nonAliased`. -/
theorem cor_dat_continuous_of_isUnit (K : ℕ) (hunif : LemUnif d K) (H : ℝ → 𝕄)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s)))
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0)
    {a b : ℝ → ℝ} (hband : spectralWindowFamily false H a b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ T₁ : ℕ, ∀ T : ℕ, T₁ ≤ T → ∀ U : ℝ → 𝕄,
      IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T →
      ‖(1 - spectralWindowProjector false (H 1) (a 1) (b 1)) * U T *
          spectralWindowProjector false (H 0) (a 0) (b 0)‖ ≤ C / (T : ℝ) ^ K := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hH0 : (H 0).IsHermitian := hH 0 h0I
  have hH1 : (H 1).IsHermitian := hH 1 h1I
  have hΦsm := contDiffOn_PhiOn_of_isUnit hD H hunit hsm
  have hΦh := PhiOn_isHermitian_of_isUnit (D := Icc 0 1) H hH hunit
  set P := spectralWindowProjector false (H 0) (a 0) (b 0) with hPdef
  set Q := spectralWindowProjector false (H 1) (a 1) (b 1) with hQdef
  have hP : IsStarProjection P := isStarProjection_spectralWindowProjector_false hH0 _ _
  have hQ : IsStarProjection Q := isStarProjection_spectralWindowProjector_false hH1 _ _
  -- the corrected Hamiltonians
  set HK : ℝ → ℝ → 𝕄 := fun ε ↦ corrGen H (PhiOn (Icc 0 1) H) K ε with hHKdef
  have hHKsm : ∀ ε, ContDiffOn ℝ ∞ (HK ε) (Icc 0 1) := by
    intro ε
    show ContDiffOn ℝ ∞ (corrGen H (PhiOn (Icc 0 1) H) K ε) (Icc 0 1)
    unfold corrGen
    exact hsm.add (ContDiffOn.sum fun n _ ↦ (hΦsm n).const_smul _)
  have hHKh : ∀ ε, ∀ s ∈ Icc (0 : ℝ) 1, (HK ε s).IsHermitian :=
    fun ε s hs ↦ corrGen_isHermitian_on hH hΦh K ε hs
  have hHK0 := fun ε ↦ corrGen_flat_of_isUnit H hH hunit hsm h0I hflat0 K ε
  have hHK1 := fun ε ↦ corrGen_flat_of_isUnit H hH hunit hsm h1I hflat1 K ε
  -- the band edges stay `η` away from the spectrum, and `H_K` is within `η/2` of `H` for `T ≥ T₀`
  obtain ⟨η, hη, hdist⟩ := band_dist_pos H hsm.continuousOn hband
  obtain ⟨M, hM0, hM⟩ := corrGen_sub_le_of_isUnit H hH hunit hsm K
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℕ, 2 * M / η ≤ T₀ := exists_nat_ge _
  set T₁ : ℕ := max T₀ 2 with hT₁
  have hnear : ∀ T : ℕ, T₁ ≤ T → ∀ σ ∈ Icc (0 : ℝ) 1, ‖HK (1 / T) σ - H σ‖ ≤ η / 2 := by
    intro T hT σ hσ
    have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast (le_max_right T₀ 2).trans hT
    have hTT₀ : (T₀ : ℝ) ≤ T := by exact_mod_cast (le_max_left T₀ 2).trans hT
    have hTpos : (0 : ℝ) < T := by linarith
    refine (hM (1 / T) ⟨by positivity, (div_le_one hTpos).mpr (by linarith)⟩ σ hσ).trans ?_
    have h1 : 2 * M ≤ T * η := by
      have := (div_le_iff₀ hη).mp (hT₀.trans hTT₀)
      linarith
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hTpos (by norm_num)]
    linarith
  -- the family of slowed corrected Hamiltonians, indexed by `T ≥ T₁`
  let ι := {T : ℕ // T₁ ≤ T}
  let F : ι → ℝ → 𝕄 := fun i s ↦ HK (1 / (i.1 : ℝ)) (clampHalf s)
  have hslow := fun i : ι ↦ contDiffOn_comp_clampHalf (HK (1 / (i.1 : ℝ))) (hHKsm _) (hHK0 _).2 (hHK1 _).2
  have hFh : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (F i s).IsHermitian := fun i s _ ↦ hHKh _ _ (clampHalf_mem s)
  have hFsm : ∀ i, ContDiffOn ℝ ∞ (F i) (Icc 0 1) := fun i ↦ (hslow i).1
  have hFbd : ∀ m ≤ K + 2, ∃ M : ℝ, ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin m (F i) (Icc 0 1) s‖ ≤ M := by
    intro m _
    obtain ⟨Mm, -, hMm⟩ := corrGen_iteratedDerivWithin_bound_of_isUnit H hH hunit hsm K m
    refine ⟨2 ^ m * Mm, fun i s hs ↦ ?_⟩
    have hi2 : (2 : ℝ) ≤ i.1 := by exact_mod_cast (le_max_right T₀ 2).trans i.2
    rw [(hslow i).2 m s hs, norm_smul, norm_pow, Real.norm_two]
    gcongr
    exact hMm (1 / (i.1 : ℝ)) ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩ _
      (clampHalf_mem s)
  have hFconst : ∀ i, (∀ s ∈ Icc (0 : ℝ) (1 / 4), F i s = F i 0) ∧
      ∀ s ∈ Icc (3 / 4 : ℝ) 1, F i s = F i 1 := by
    intro i
    refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · show HK _ (clampHalf s) = HK _ (clampHalf 0)
      rw [clampHalf_of_le hs.2, clampHalf_of_le (by norm_num)]
    · show HK _ (clampHalf s) = HK _ (clampHalf 1)
      rw [clampHalf_of_ge hs.1, clampHalf_of_ge (by norm_num)]
  have hbandF := fun (i : ι) (s : ℝ) ↦ band_of_near (hHKh (1 / (i.1 : ℝ)) _ (clampHalf_mem s))
    (hband.2.2 _ (clampHalf_mem s)) (hdist _ (clampHalf_mem s)) (hnear i.1 i.2 _ (clampHalf_mem s))
  have hFband : ∀ i, spectralWindowFamily false (F i) (fun s ↦ a (clampHalf s)) (fun s ↦ b (clampHalf s)) :=
    fun i ↦ ⟨hband.1.comp continuous_clampHalf.continuousOn fun s _ ↦ clampHalf_mem s,
      hband.2.1.comp continuous_clampHalf.continuousOn fun s _ ↦ clampHalf_mem s,
      fun s _ ↦ (hbandF i s).1⟩
  have hFdist : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ spectrum ℂ (F i s),
      η / 2 ≤ ‖z - (a (clampHalf s) : ℂ)‖ ∧ η / 2 ≤ ‖z - (b (clampHalf s) : ℂ)‖ :=
    fun i s _ ↦ (hbandF i s).2.1
  obtain ⟨C, hC0, hC⟩ := hunif F hFh hFsm hFbd hFconst hFband (half_pos hη) hFdist
  -- the continuous leakage of `Ũ_K(T)` for `T ≥ T₁`
  have hcont : ∀ T : ℕ, T₁ ≤ T → ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ HK (1 / T) (t / T)) U 0 T →
      ‖(1 - Q) * U T * P‖ ≤ C / (T : ℝ) ^ K := by
    intro T hT U hU
    have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast (le_max_right T₀ 2).trans hT
    have hTpos : (0 : ℝ) < T := by linarith
    let i : ι := ⟨T, hT⟩
    have h2T : ((2 * T : ℕ) : ℝ) = 2 * (T : ℝ) := by push_cast; ring
    have hmaps2 : MapsTo (fun t : ℝ ↦ clampHalf (t / ((2 * T : ℕ) : ℝ))) (Icc 0 ((2 * T : ℕ) : ℝ))
        (Icc 0 1) := fun t _ ↦ clampHalf_mem _
    obtain ⟨Ur, hUr, -⟩ := exists_unique_evolution (fun t ↦ F i (t / ((2 * T : ℕ) : ℝ)))
      ((2 * T : ℕ) : ℝ) (by rw [h2T]; positivity) (fun t _ ↦ hHKh _ _ (clampHalf_mem _))
      (UnitaryProducts.Prose.regulated_of_continuousOn
        (((hHKsm (1 / (T : ℝ))).continuousOn.comp
          (continuous_clampHalf.comp (continuous_id.div_const _)).continuousOn hmaps2)))
    have h := hC i (2 * T) (by omega) Ur hUr
    have hUr' : IsEvolution (fun t ↦ HK (1 / T) (clampHalf (t / (2 * T)))) Ur 0 (2 * T) := by
      rw [h2T] at hUr
      exact hUr
    have e := evolution_clampHalf (HK (1 / T)) (hHKh _) (hHKsm _).continuousOn hTpos hU hUr'
    have hF1 : F i 1 = H 1 := by
      show HK _ (clampHalf 1) = H 1
      rw [clampHalf_of_ge (by norm_num)]
      exact (hHK1 _).1
    have hF0 : F i 0 = H 0 := by
      show HK _ (clampHalf 0) = H 0
      rw [clampHalf_of_le (by norm_num)]
      exact (hHK0 _).1
    have hc1 : clampHalf 1 = 1 := clampHalf_of_ge (by norm_num)
    have hc0 : clampHalf 0 = 0 := clampHalf_of_le (by norm_num)
    have e1 : HK (1 / (T : ℝ)) 1 = H 1 := (hHK1 _).1
    have e0 : HK (1 / (T : ℝ)) 0 = H 0 := (hHK0 _).1
    rw [hF1, hF0, hc1, hc0, h2T, e, e1, e0] at h
    rw [← hPdef, ← hQdef] at h
    set E1 := evol (H 1) ((T : ℝ) / 2)
    set E0 := evol (H 0) ((T : ℝ) / 2)
    have hQc : Q * E1 = E1 * Q := (commute_spectralWindowProjector_evol hH1 (a 1) (b 1) _).eq
    have hPc : P * E0 = E0 * P := (commute_spectralWindowProjector_evol hH0 (a 0) (b 0) _).eq
    have hcomm1 : (1 - Q) * E1 = E1 * (1 - Q) := by rw [sub_mul, mul_sub, one_mul, mul_one, hQc]
    have hrew : (1 - Q) * (E1 * U T * E0) * P = E1 * ((1 - Q) * U T * P) * E0 := by
      calc (1 - Q) * (E1 * U T * E0) * P = ((1 - Q) * E1) * U T * (E0 * P) := by simp only [mul_assoc]
        _ = (E1 * (1 - Q)) * U T * (P * E0) := by rw [hcomm1, hPc]
        _ = E1 * ((1 - Q) * U T * P) * E0 := by simp only [mul_assoc]
    rw [hrew, norm_evol_mul_mul_evol hH1 hH0] at h
    refine h.trans ?_
    gcongr
    · nlinarith
  exact ⟨C, hC0, T₁, hcont⟩

/-- **Proof of Corollary `cor:dat`, the continuous step**: given `LemUnif d K`, for `T ≥ T₁` every evolution
`Ũ_K` of `t ↦ K̃_K(t/T)` (ε = 1/T) leaks at most `C T^{-K}` out of the band. The slowed family
`s ↦ K̃_K(clampHalf s)`, indexed by `T ≥ T₁`, satisfies the hypotheses of Lemma `unif`, which is applied once at
the time scale `2T`. -/
theorem cor_dat_continuous (K : ℕ) (hunif : LemUnif d K) (H : ℝ → 𝕄)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0)
    {a b : ℝ → ℝ} (hband : spectralWindowFamily false H a b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ T₁ : ℕ, ∀ T : ℕ, T₁ ≤ T → ∀ U : ℝ → 𝕄,
      IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T →
      ‖(1 - spectralWindowProjector false (H 1) (a 1) (b 1)) * U T *
          spectralWindowProjector false (H 0) (a 0) (b 0)‖ ≤ C / (T : ℝ) ^ K :=
  cor_dat_continuous_of_isUnit (K := K) (hunif := hunif) (H := H) (hH := hH) (hsm := hsm) (hflat0 := hflat0) (hflat1 := hflat1) (hband := hband)
    (hunit := fun s hs ↦ isUnit_cellAvgL_of_hermitian (hH s hs) hw (hwidth s hs))

/-- Non-aliased form of `cor_dat_discrete`: the width hypothesis is replaced by invertibility of the cell average
`S(ad_{H(s)})` (`cellAvgL`) for every `s`; see `isUnit_cellAvgL_iff_nonAliased`. -/
theorem cor_dat_discrete_of_isUnit (K : ℕ) (H : ℝ → 𝕄)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s)))
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0)
    {a b : ℝ → ℝ} :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄,
      IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T →
      ‖(1 - spectralWindowProjector false (H 1) (a 1) (b 1)) * (unitProduct H T).1 *
          spectralWindowProjector false (H 0) (a 0) (b 0)‖ ≤
        ‖(1 - spectralWindowProjector false (H 1) (a 1) (b 1)) * U T *
          spectralWindowProjector false (H 0) (a 0) (b 0)‖ + C' / (T : ℝ) ^ K := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hH0 : (H 0).IsHermitian := hH 0 h0I
  have hH1 : (H 1).IsHermitian := hH 1 h1I
  have hΦsm := contDiffOn_PhiOn_of_isUnit hD H hunit hsm
  have hΦh := PhiOn_isHermitian_of_isUnit (D := Icc 0 1) H hH hunit
  set P := spectralWindowProjector false (H 0) (a 0) (b 0) with hPdef
  set Q := spectralWindowProjector false (H 1) (a 1) (b 1) with hQdef
  have hP : IsStarProjection P := isStarProjection_spectralWindowProjector_false hH0 _ _
  have hQ : IsStarProjection Q := isStarProjection_spectralWindowProjector_false hH1 _ _
  -- the corrected Hamiltonians
  set HK : ℝ → ℝ → 𝕄 := fun ε ↦ corrGen H (PhiOn (Icc 0 1) H) K ε with hHKdef
  have hHKsm : ∀ ε, ContDiffOn ℝ ∞ (HK ε) (Icc 0 1) := by
    intro ε
    show ContDiffOn ℝ ∞ (corrGen H (PhiOn (Icc 0 1) H) K ε) (Icc 0 1)
    unfold corrGen
    exact hsm.add (ContDiffOn.sum fun n _ ↦ (hΦsm n).const_smul _)
  have hHKh : ∀ ε, ∀ s ∈ Icc (0 : ℝ) 1, (HK ε s).IsHermitian :=
    fun ε s hs ↦ corrGen_isHermitian_on hH hΦh K ε hs
  obtain ⟨-, -, -, -, h5⟩ := thm_all_of_isUnit H hH hunit hsm
  obtain ⟨C1, hC10, hC1⟩ := h5 K
  obtain ⟨C2, hC20, hC2⟩ := end_factors_sub_one_le_flat_of_isUnit H hH hunit hsm hflat0 hflat1 K
  refine ⟨C1 + 2 * C2, by positivity, fun T hT U hU ↦ ?_⟩
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by linarith
  have hTK : (0 : ℝ) < (T : ℝ) ^ K := by positivity
  have hmapsT : MapsTo (fun t : ℝ ↦ t / T) (Icc 0 T) (Icc 0 1) := fun t ht ↦
    ⟨div_nonneg ht.1 hTpos.le, (div_le_one hTpos).mpr ht.2⟩
  have hUu : star (U T) * U T = 1 := hU.2.2.1 T ⟨hTpos.le, le_rfl⟩
  have hUn : ‖U T‖ ≤ 1 := norm_le_one_of_star_mul_self hUu
  -- `‖V(T) − Ũ_K(T)‖ ≤ (C1 + 2 C2) / T^K`
  obtain ⟨-, hV⟩ := hC1 T hT U hU
  obtain ⟨hF0, hF1⟩ := hC2 T hT U hU
  set F0 := star (U (1 / 2)) * evol (H 0) (1 / 2) with hF0def
  set F1 := evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T)) with hF1def
  have hUh : star (U (1 / 2)) * U (1 / 2) = 1 := hU.2.2.1 _ ⟨by norm_num, by linarith⟩
  have hF0n : ‖F0‖ ≤ 1 := by
    refine (norm_mul_le _ _).trans ?_
    have h1 : ‖star (U (1 / 2))‖ ≤ 1 :=
      norm_le_one_of_star_mul_self (by rw [star_star]; exact mul_eq_one_comm.mp hUh)
    have h2 : ‖evol (H 0) (1 / 2)‖ ≤ 1 := norm_le_one_of_star_mul_self (star_evol_mul_self hH0 _)
    calc ‖star (U (1 / 2))‖ * ‖evol (H 0) (1 / 2)‖ ≤ 1 * 1 :=
          mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hpow : (T : ℝ) ^ K ≤ (T : ℝ) ^ (K + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ K)
  have hC2T : C2 / (T : ℝ) ^ (K + 1) ≤ C2 / (T : ℝ) ^ K := div_le_div_of_nonneg_left hC20 hTK hpow
  have hFU : ‖F1 * U T * F0 - U T‖ ≤ 2 * C2 / (T : ℝ) ^ K := by
    have he : F1 * U T * F0 - U T = (F1 - 1) * U T * F0 + U T * (F0 - 1) := by noncomm_ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖(F1 - 1) * U T * F0‖ ≤ C2 / (T : ℝ) ^ K := by
      refine (norm_mul_le _ _).trans ?_
      refine (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_
      calc ‖F1 - 1‖ * ‖U T‖ * ‖F0‖ ≤ (C2 / (T : ℝ) ^ K) * 1 * 1 := by
            gcongr
            exact hF1.trans hC2T
        _ = C2 / (T : ℝ) ^ K := by ring
    have h2 : ‖U T * (F0 - 1)‖ ≤ C2 / (T : ℝ) ^ K := by
      refine (norm_mul_le _ _).trans ?_
      calc ‖U T‖ * ‖F0 - 1‖ ≤ 1 * (C2 / (T : ℝ) ^ K) := by
            gcongr
            exact hF0.trans hC2T
        _ = C2 / (T : ℝ) ^ K := one_mul _
    calc ‖(F1 - 1) * U T * F0‖ + ‖U T * (F0 - 1)‖ ≤ C2 / (T : ℝ) ^ K + C2 / (T : ℝ) ^ K :=
          add_le_add h1 h2
      _ = 2 * C2 / (T : ℝ) ^ K := by ring
  have hVU : ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) - U T‖ ≤
      (C1 + 2 * C2) / (T : ℝ) ^ K := by
    have := norm_sub_le_norm_sub_add_norm_sub
      (evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2))) (F1 * U T * F0) (U T)
    calc _ ≤ _ := this
      _ ≤ C1 / (T : ℝ) ^ K + 2 * C2 / (T : ℝ) ^ K := add_le_add hV hFU
      _ = (C1 + 2 * C2) / (T : ℝ) ^ K := by ring
  -- the transfer of leakage bounds [RC, Proposition 2.4] (cited)
  have htr := prop_transfer (W := (unitProduct H T).1) (U := U T) hP hQ hP hQ
    (evol_mem_unitary hH1 (1 / 2)) (evol_mem_unitary hH0 (-(1 / 2)))
    (commute_spectralWindowProjector_evol hH1 (a 1) (b 1) _).symm
    (commute_spectralWindowProjector_evol hH0 (a 0) (b 0) _).symm
  rw [sub_self, sub_self, norm_zero, add_zero, mul_zero, add_zero] at htr
  have hleak := (abs_sub_le_iff.mp htr).1
  calc ‖(1 - Q) * (unitProduct H T).1 * P‖ ≤ ‖(1 - Q) * U T * P‖ +
        ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) - U T‖ := by linarith
    _ ≤ ‖(1 - Q) * U T * P‖ + (C1 + 2 * C2) / (T : ℝ) ^ K := by linarith

/-- **Proof of Corollary `cor:dat`, the discrete step**: Theorem `all`, the flat end half cells and the
transfer of leakage bounds [RC, Proposition 2.4] (cited) give `C'` with
`‖(1 − Q) W_T P‖ ≤ ‖(1 − Q) Ũ_K(T) P‖ + C' T^{-K}` for every `T ≥ 2` and every evolution `Ũ_K` of
`t ↦ K̃_K(t/T)`. -/
theorem cor_dat_discrete (K : ℕ) (H : ℝ → 𝕄)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0)
    {a b : ℝ → ℝ} :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄,
      IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T →
      ‖(1 - spectralWindowProjector false (H 1) (a 1) (b 1)) * (unitProduct H T).1 *
          spectralWindowProjector false (H 0) (a 0) (b 0)‖ ≤
        ‖(1 - spectralWindowProjector false (H 1) (a 1) (b 1)) * U T *
          spectralWindowProjector false (H 0) (a 0) (b 0)‖ + C' / (T : ℝ) ^ K :=
  cor_dat_discrete_of_isUnit (K := K) (H := H) (hH := hH) (hsm := hsm) (hflat0 := hflat0) (hflat1 := hflat1)
    (hunit := fun s hs ↦ isUnit_cellAvgL_of_hermitian (hH s hs) hw (hwidth s hs))

/-- Non-aliased form of `cor_dat_of_lemUnif`: the width hypothesis is replaced by invertibility of the cell average
`S(ad_{H(s)})` (`cellAvgL`) for every `s`; see `isUnit_cellAvgL_iff_nonAliased`. -/
theorem cor_dat_of_lemUnif_of_isUnit (K : ℕ) (hunif : LemUnif d K) (H : ℝ → 𝕄)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s)))
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0)
    {a b : ℝ → ℝ} (hband : spectralWindowFamily false H a b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T →
      ‖(1 - spectralWindowProjector false (H 1) (a 1) (b 1)) * (unitProduct H T).1 *
          spectralWindowProjector false (H 0) (a 0) (b 0)‖ ≤ C / (T : ℝ) ^ K := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hH0 : (H 0).IsHermitian := hH 0 h0I
  have hH1 : (H 1).IsHermitian := hH 1 h1I
  have hΦsm := contDiffOn_PhiOn_of_isUnit hD H hunit hsm
  have hΦh := PhiOn_isHermitian_of_isUnit (D := Icc 0 1) H hH hunit
  set P := spectralWindowProjector false (H 0) (a 0) (b 0) with hPdef
  set Q := spectralWindowProjector false (H 1) (a 1) (b 1) with hQdef
  have hP : IsStarProjection P := isStarProjection_spectralWindowProjector_false hH0 _ _
  have hQ : IsStarProjection Q := isStarProjection_spectralWindowProjector_false hH1 _ _
  -- the corrected Hamiltonians
  have hPn : ‖P‖ ≤ 1 := norm_le_one_of_isStarProjection hP
  have hQn : ‖1 - Q‖ ≤ 1 := norm_le_one_of_isStarProjection hQ.one_sub
  set HK : ℝ → ℝ → 𝕄 := fun ε ↦ corrGen H (PhiOn (Icc 0 1) H) K ε with hHKdef
  have hHKsm : ∀ ε, ContDiffOn ℝ ∞ (HK ε) (Icc 0 1) := by
    intro ε
    show ContDiffOn ℝ ∞ (corrGen H (PhiOn (Icc 0 1) H) K ε) (Icc 0 1)
    unfold corrGen
    exact hsm.add (ContDiffOn.sum fun n _ ↦ (hΦsm n).const_smul _)
  have hHKh : ∀ ε, ∀ s ∈ Icc (0 : ℝ) 1, (HK ε s).IsHermitian :=
    fun ε s hs ↦ corrGen_isHermitian_on hH hΦh K ε hs
  obtain ⟨C, hC0, T₁, hcont⟩ := cor_dat_continuous_of_isUnit K hunif H hH hunit hsm hflat0 hflat1 hband
  obtain ⟨C', hC'0, hdisc⟩ := cor_dat_discrete_of_isUnit (a := a) (b := b) K H hH hunit hsm hflat0 hflat1
  refine ⟨max C ((T₁ : ℝ) ^ K) + C', by positivity, fun T hT ↦ ?_⟩
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by linarith
  have hTK : (0 : ℝ) < (T : ℝ) ^ K := by positivity
  have hmapsT : MapsTo (fun t : ℝ ↦ t / T) (Icc 0 T) (Icc 0 1) := fun t ht ↦
    ⟨div_nonneg ht.1 hTpos.le, (div_le_one hTpos).mpr ht.2⟩
  obtain ⟨U, hU, -⟩ := exists_unique_evolution (fun t ↦ HK (1 / T) (t / T)) T hTpos
    (fun t ht ↦ hHKh _ _ (hmapsT ht))
    (UnitaryProducts.Prose.regulated_of_continuousOn
      ((hHKsm _).continuousOn.comp (continuous_id.div_const _).continuousOn hmapsT))
  have hUu : star (U T) * U T = 1 := hU.2.2.1 T ⟨hTpos.le, le_rfl⟩
  have hUn : ‖U T‖ ≤ 1 := norm_le_one_of_star_mul_self hUu
  have hcontT : ‖(1 - Q) * U T * P‖ ≤ max C ((T₁ : ℝ) ^ K) / (T : ℝ) ^ K := by
    by_cases hTT : T₁ ≤ T
    · exact (hcont T hTT U hU).trans (div_le_div_of_nonneg_right (le_max_left _ _) hTK.le)
    · have hlt : (T : ℝ) ≤ T₁ := by exact_mod_cast (not_le.mp hTT).le
      have h1 : ‖(1 - Q) * U T * P‖ ≤ 1 := by
        have hA : ‖(1 - Q) * U T‖ ≤ 1 :=
          (norm_mul_le _ _).trans (by simpa using mul_le_mul hQn hUn (norm_nonneg _) zero_le_one)
        exact (norm_mul_le _ _).trans (by simpa using mul_le_mul hA hPn (norm_nonneg _) zero_le_one)
      refine h1.trans ?_
      rw [le_div_iff₀ hTK, one_mul]
      exact (pow_le_pow_left₀ hTpos.le hlt K).trans (le_max_right _ _)
  calc ‖(1 - Q) * (unitProduct H T).1 * P‖ ≤ ‖(1 - Q) * U T * P‖ + C' / (T : ℝ) ^ K := hdisc T hT U hU
    _ ≤ max C ((T₁ : ℝ) ^ K) / (T : ℝ) ^ K + C' / (T : ℝ) ^ K := by linarith
    _ = (max C ((T₁ : ℝ) ^ K) + C') / (T : ℝ) ^ K := by ring

/-- **Corollary `cor:dat` (allorders.tex), from Lemma `unif`.** For `H` `C^∞` on `[0, 1]`, Hermitian of width
`w < 2π`, with all derivatives of order `≥ 1` vanishing at `0` and `1`, and a band `(a, b)` of the family
([RC] Def 2.5) with endpoint projectors `P`, `Q`: given the conclusion `LemUnif d K` of Lemma `unif`, there is `C`
with `‖(1 − Q) W_T P‖ ≤ C T^{-K}` for every integer `T ≥ 2`, where `W_T = (unitProduct H T).1 =
e^{-iH((T-1)/T)} ⋯ e^{-iH(0)}`. No gap hypothesis beyond the band itself. -/
theorem cor_dat_of_lemUnif (K : ℕ) (hunif : LemUnif d K) (H : ℝ → 𝕄)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0)
    {a b : ℝ → ℝ} (hband : spectralWindowFamily false H a b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T →
      ‖(1 - spectralWindowProjector false (H 1) (a 1) (b 1)) * (unitProduct H T).1 *
          spectralWindowProjector false (H 0) (a 0) (b 0)‖ ≤ C / (T : ℝ) ^ K :=
  cor_dat_of_lemUnif_of_isUnit (K := K) (hunif := hunif) (H := H) (hH := hH) (hsm := hsm) (hflat0 := hflat0) (hflat1 := hflat1) (hband := hband)
    (hunit := fun s hs ↦ isUnit_cellAvgL_of_hermitian (hH s hs) hw (hwidth s hs))

end RoundedClocksExt
