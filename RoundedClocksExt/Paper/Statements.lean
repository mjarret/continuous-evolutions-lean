/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module

public import RoundedClocksExt.Paper.Basic
public import RoundedClocksExt.AllOrdersUniquenessGeneral
public import RoundedClocksExt.AllOrdersWalkDeriv
public import RoundedClocksExt.AllOrdersAliasedObstruction
public import RoundedClocksExt.AllOrdersExpGlobal
public import RoundedClocksExt.AllOrdersExpCorrection
public import RoundedClocksExt.AllOrdersExpStepBound
public import RoundedClocksExt.AllOrdersLinearIcc
public import RoundedClocksExt.AllOrdersLinearH2Rec
public import RoundedClocksExt.AllOrdersNormalForm
public import RoundedClocksExt.AllOrdersClosedFormsNA
public import RoundedClocksExt.AllOrdersSamplesNADimFree
public import RoundedClocksExt.AllOrdersLemUnif
public import RoundedClocksExt.AllOrdersEigenstate
public import RoundedClocksExt.AllOrdersResCut
public import RoundedClocksExt.AllOrdersInterval
public import RoundedClocksExt.AllOrdersQuantRegFinite
public import RoundedClocksExt.AllOrdersJetLocality
public import RoundedClocksExt.AllOrdersUniform
public import RoundedClocksExt.AllOrdersCellHub
public import RoundedClocksExt.AllOrdersMajorantsRadius
public import RoundedClocksExt.AllOrdersFoldReg
public import RoundedClocksExt.AllOrdersFoldFlat
public import RoundedClocksExt.AllOrdersFoldRegCont
public import RoundedClocksExt.AllOrdersOsc
public import RoundedClocksExt.AllOrdersCorDatReduce
public import RoundedClocksExt.AllOrdersSamplesAny
public import RoundedClocksExt.Paper.AliasedExample
public import Killing.Width public import RoundedClocksExt.LZHamNorm
public import RoundedClocksExt.LZIcc
public import RoundedClocksExt.AllOrdersVariation

/-!
# The paper's numbered statements

One theorem per numbered statement of `paper/main.tex`, named after the paper, stated in the
vocabulary of `RoundedClocksExt.Paper.Basic`, and proved by the development's declaration(s). The
docstring of each gives the paper's number and label and says, where the two differ, how the Lean
statement relates to the paper's (the full list of differences is
`analysis/autopilot/PAPER-LEAN-DIFF.md`).

Standing setting: `d` is the dimension, `𝕄 = Matrix (Fin d) (Fin d) ℂ`, `H : ℝ → 𝕄` a family on
`[0, 1]`, `T` the number of steps. Hypotheses are bundled as in the paper: `Width H w`,
`NonAliasedFamily H`, `Margin H η`, `FlatEnds H`, `HasBand H a b`, `IsFold H a w F`, `JetBound K b H`, `WidthHyp K w b H`, `MarginHyp K η b H`,
`AnalyticHyp ρ₀ h w H`, `AnalyticCorrection ρ E`, `NonAliasedOn D H`, `IsWalkFold W c w F`. Corrections on a general interval `D` (Appendix A) are
`ΦOn D` (Magnus) and `ΦDysonOn D` (Dyson), bridged by `ΦOn_eq_ΦDysonOn`.

Every numbered statement of the paper is a theorem of this file; `Paper/AliasedExample.lean` holds only the
computations for the concrete family of Example 3.3.

Cited literature theorem: the second adiabatic theorem of Jansen, Ruskai and Seiler enters as the
explicit hypothesis `JRSSecondAdiabatic` (Theorem 6.1, Corollary 6.2, Example 3.3, Lemma B.5).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator ContDiff
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt.Paper

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## §3 Products of unit steps -/

/-- **Theorem 3.1 (`thm:all`), case (i), width.** Let `K ≥ 1`, `0 ≤ w < 2π`, `b ≥ 0`. There is `C`,
depending only on `K, w, b`, such that in every dimension, for every `H ∈ C^{K+1}[0,1]` of width
`≤ w` with `‖H^{(m)}‖_∞ ≤ b` for `1 ≤ m ≤ K+1`, every integer `T ≥ 2` and the evolution `U_K` of
`H_K(t/T)`:
`‖e^{-iH((T-1)/T)} ⋯ e^{-iH(1/T)} − U_K(T−½ ← ½)‖ ≤ C T^{-K}` (eq. `eq:window`).
(Lean: no `K ≥ 1` needed.) -/
theorem theorem_all_width (K : ℕ) {w b : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) (hb0 : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero d] (H : ℝ → Matrix (Fin d) (Fin d) ℂ), WidthHyp K w b H →
      ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → Matrix (Fin d) (Fin d) ℂ, IsEvolutionOf (correctedH H K T) T U →
        ‖bulkProduct H T - propagator U ((T : ℝ) - 1 / 2) (1 / 2)‖ ≤ C / (T : ℝ) ^ K := by
  obtain ⟨C, hC, h⟩ := thm_all_complete_general K hw hw0 hb0
  exact ⟨C, hC, fun d _ H hW T hT U hU ↦
    ((h d H hW.herm hW.width hW.smooth).2.2.2.2.1 hW.bound T hT U
      ((isEvolutionOf_correctedH_iff (hW.toWidth.nonAliasedFamily hw) K T U).1 hU)).1⟩

/-- **Theorem 3.1 (`thm:all`), case (ii), non-aliasing; Theorem A (`introthm:all`).** Let `K ≥ 1` and
let `H ∈ C^∞[0,1]` be non-aliased. There is `C` (depending on `H` and `K`) such that for every
integer `T ≥ 2`, `‖e^{-iH((T-1)/T)} ⋯ e^{-iH(1/T)} − U_K(T−½ ← ½)‖ ≤ C T^{-K}`. -/
theorem theorem_all_nonAliased (K : ℕ) {H : ℝ → 𝕄} (hNA : NonAliasedFamily H)
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄, IsEvolutionOf (correctedH H K T) T U →
      ‖bulkProduct H T - propagator U ((T : ℝ) - 1 / 2) (1 / 2)‖ ≤ C / (T : ℝ) ^ K := by
  obtain ⟨C, hC, h⟩ := (thm_all_nonaliased H hNA.herm hNA.nonAliased hsm).2.2.2.2 K
  exact ⟨C, hC, fun T hT U hU ↦ (h T hT U ((isEvolutionOf_correctedH_iff hNA K T U).1 hU)).1⟩

/-- **Corollary 3.2 (`cor:fold`), products through a fold.** Let `K ≥ 1`, `0 ≤ w < 2π`, `b₀, b ≥ 0`.
There is `C`, depending only on `K, w, b₀, b`, such that in every dimension, for every
`H ∈ C^{K+1}[0,1]` with `‖H‖_∞ ≤ b₀`, `‖H^{(m)}‖_∞ ≤ b` (`1 ≤ m ≤ K+1`) and every fold `F` of `H`
in windows `[a(s), a(s)+w]` (`a` continuous), eq. `eq:window` holds with the corrected evolution of
the fold. Lean states it in the equivalent rounded-clock form
`‖V(T) − e^{-iH(1)/2} Ũ_K(T−½ ← ½) e^{-iH(0)/2}‖ ≤ C T^{-K}` and takes the integer part of the
fold as data `Q` (`H = F + 2πQ`). -/
theorem corollary_fold (K : ℕ) (hK : 1 ≤ K) {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) (b₀ b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero d] (H F Q : ℝ → Matrix (Fin d) (Fin d) ℂ) (a : ℝ → ℝ),
      HermitianFamily H → JetBound K b H → (∀ s ∈ Icc (0 : ℝ) 1, ‖H s‖ ≤ b₀) →
      ContinuousOn a (Icc (0 : ℝ) 1) → IsFold H a w F →
      (∀ s ∈ Icc (0 : ℝ) 1, H s = F s + ((2 * π : ℝ) : ℂ) • Q s) →
      (∀ s ∈ Icc (0 : ℝ) 1, (Q s).IsHermitian) →
      (∀ s ∈ Icc (0 : ℝ) 1, Commute (F s) (Q s)) →
      (∀ s ∈ Icc (0 : ℝ) 1, NormedSpace.exp ((2 * π * I : ℂ) • Q s) = 1) →
      ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → Matrix (Fin d) (Fin d) ℂ, IsEvolutionOf (correctedH F K T) T U →
        ‖clock H T - evol (H 1) (1 / 2) * propagator U ((T : ℝ) - 1 / 2) (1 / 2) * evol (H 0) (1 / 2)‖ ≤
          C / (T : ℝ) ^ K := by
  obtain ⟨C, hC, h⟩ := thm_fold_dimfree_H K hK hw0 hw b₀ b
  exact ⟨C, hC, fun d _ H F Q a hH hJ hR ha hF hQ hQh hFQ hQe T hT U hU ↦
    h d H F Q hH hJ.smooth hR hJ.bound a ha hF.herm hF.window hF.steps hQ hQh hFQ hQe T hT U
      ((isEvolutionOf_correctedH_iff (hF.toWidth.nonAliasedFamily hw) K T U).1 hU)⟩

/-- **The integer part of a fold.** If `F` is a fold of `H` in windows of width `w < 2π`, then
`Q = (H − F)/2π` is Hermitian, commutes with `F`, has `e^{2πiQ} = 1` and `H = F + 2πQ` on `[0,1]`:
the data that `corollary_fold` takes are supplied by the fold itself. (`F(s)` is a function of
`e^{-iH(s)}`, hence commutes with `H(s)`: `commute_of_evol_eq_window`.) -/
theorem IsFold.intPart [NeZero d] {H F : ℝ → 𝕄} {a : ℝ → ℝ} {w : ℝ} (hH : HermitianFamily H)
    (hF : IsFold H a w F) (hw0 : 0 ≤ w) (hw : w < 2 * π) :
    (∀ s ∈ Icc (0 : ℝ) 1, H s = F s + ((2 * π : ℝ) : ℂ) • (((2 * π : ℝ)⁻¹ : ℂ) • (H s - F s))) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, (((2 * π : ℝ)⁻¹ : ℂ) • (H s - F s)).IsHermitian) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, Commute (F s) (((2 * π : ℝ)⁻¹ : ℂ) • (H s - F s))) ∧
    (∀ s ∈ Icc (0 : ℝ) 1,
      NormedSpace.exp ((2 * π * I : ℂ) • (((2 * π : ℝ)⁻¹ : ℂ) • (H s - F s))) = 1) := by
  have hπ : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  have hc : ∀ s ∈ Icc (0 : ℝ) 1, Commute (F s) (H s) := fun s hs ↦
    commute_of_evol_eq_window (hF.herm s hs) (hH s hs) hw0 hw (hF.window s hs) (hF.steps s hs)
  refine ⟨fun s _ ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rw [smul_smul, mul_inv_cancel₀ hπ, one_smul]
    abel
  · have h := ((hH s hs).sub (hF.herm s hs)).eq
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, h]
    congr 1
    simp [Complex.conj_ofReal]
  · exact ((hc s hs).sub_right (Commute.refl _)).smul_right _
  · have hsc : (2 * π * I : ℂ) • (((2 * π : ℝ)⁻¹ : ℂ) • (H s - F s)) = I • H s + (-I) • F s := by
      rw [smul_smul, smul_sub]
      have : (2 * π * I : ℂ) * ((2 * π : ℝ)⁻¹ : ℂ) = I := by
        push_cast; field_simp
      rw [this, sub_eq_add_neg, ← neg_smul, neg_smul]
    letI : NormedAlgebra ℚ 𝕄 := NormedAlgebra.restrictScalars ℚ ℂ 𝕄
    rw [hsc, NormedSpace.exp_add_of_commute (((hc s hs).symm.smul_left I).smul_right (-I))]
    have h1 : NormedSpace.exp ((-I) • F s) = NormedSpace.exp ((-I) • H s) := by
      have := hF.steps s hs
      simpa [evol, one_smul] using this
    rw [h1, ← NormedSpace.exp_add_of_commute (((Commute.refl (H s)).smul_left I).smul_right (-I))]
    simp

/-- **Corollary 3.2 (`cor:fold`) as printed:** the hypotheses are only those of the paper (a fold `F`
of `H` in windows `[a(s), a(s)+w]`, `a` continuous); the integer part `Q = (H − F)/2π` that
`corollary_fold` takes as data is supplied by `IsFold.intPart`. -/
theorem corollary_fold_paper (K : ℕ) (hK : 1 ≤ K) {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) (b₀ b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero d] (H F : ℝ → Matrix (Fin d) (Fin d) ℂ) (a : ℝ → ℝ),
      HermitianFamily H → JetBound K b H → (∀ s ∈ Icc (0 : ℝ) 1, ‖H s‖ ≤ b₀) →
      ContinuousOn a (Icc (0 : ℝ) 1) → IsFold H a w F →
      ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → Matrix (Fin d) (Fin d) ℂ, IsEvolutionOf (correctedH F K T) T U →
        ‖clock H T - evol (H 1) (1 / 2) * propagator U ((T : ℝ) - 1 / 2) (1 / 2) * evol (H 0) (1 / 2)‖ ≤
          C / (T : ℝ) ^ K := by
  obtain ⟨C, hC, h⟩ := corollary_fold K hK hw0 hw b₀ b
  refine ⟨C, hC, fun d _ H F a hH hJ hR ha hF ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hF.intPart hH hw0 hw
  exact h d H F _ a hH hJ hR ha hF h1 h2 h3 h4

/-- **Example 3.3 (`ex:aliased`), aliasing cannot be dropped.** Lean proves the general statement
behind the example: for `H ∈ C^∞[0,1]` Hermitian with flat ends, every unit step trivial
(`e^{-iH(s)} = 1`, all eigenvalue differences in `2πℤ`) and a band with endpoint projectors
`P = bandProj H a b 0`, `Q = bandProj H a b 1` with `[H(1), P] = 0`, for every `K ≥ 1` there is `C`
with `‖V(T) − e^{iθ} U(T)‖ ≥ ‖(1 − Q) P‖ − C T^{-K}` for every integer `T ≥ 1` and real `θ`. The
paper's `H = 2πΠ` has `‖(1 − Q)P‖ = 1`. The second adiabatic theorem of Jansen–Ruskai–Seiler is a
hypothesis (`JRSSecondAdiabatic`, a cited theorem). -/
theorem example_aliased (hJRS : JRSSecondAdiabatic) (K : ℕ) (hK : 1 ≤ K) {H : ℝ → 𝕄}
    (hH : HermitianFamily H) (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) (hflat : FlatEnds H)
    (hstep : ∀ s ∈ Icc (0 : ℝ) 1, evol (H s) 1 = 1)
    {a b : ℝ → ℝ} (hband : HasBand H a b) (hcomm : Commute (H 1) (bandProj H a b 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 1 ≤ T → ∀ U : ℝ → 𝕄, IsEvolutionOf H T U → ∀ θ : ℝ,
      ‖(1 - bandProj H a b 1) * bandProj H a b 0‖ - C / (T : ℝ) ^ K ≤
        ‖clock H T - Complex.exp ((θ : ℂ) * I) • U T‖ :=
  aliased_clock_no_transport hJRS K hK H hH hsm hflat.flat0 hflat.flat1 hstep hband hcomm

/-- **Example 3.3 (`ex:aliased`), concrete.** Let `φ ∈ C^∞[0,1]` with `φ(0) = 0`, `φ(1) = 1` and
`φ^{(m)}(0) = φ^{(m)}(1) = 0` for `m ≥ 1`, `Π(s)` the projection onto `(cos(πφ(s)/2), sin(πφ(s)/2))`
and `H = 2πΠ` (`aliasedH φ`). For every `K ≥ 1` there is `C ≥ 0` with
`‖V(T) − e^{iθ} U(T)‖ ≥ 1 − C T^{-K}` for every integer `T ≥ 1`, every evolution `U` of `H(t/T)` and
every real `θ`. The second adiabatic theorem of Jansen–Ruskai–Seiler is a hypothesis. -/
theorem example_aliased_concrete (hJRS : JRSSecondAdiabatic) (K : ℕ) (hK : 1 ≤ K) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ (Icc 0 1)) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m φ (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m φ (Icc 0 1) 1 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 1 ≤ T → ∀ U : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      IsEvolutionOf (aliasedH φ) T U → ∀ θ : ℝ,
        1 - C / (T : ℝ) ^ K ≤ ‖clock (aliasedH φ) T - Complex.exp ((θ : ℂ) * I) • U T‖ := by
  have hH : HermitianFamily (aliasedH φ) := fun s _ ↦ aliasedG_isHermitian _
  have hsm : ContDiffOn ℝ ∞ (aliasedH φ) (Icc 0 1) := contDiff_aliasedG.comp_contDiffOn hφ
  have hflat : ∀ s₀ ∈ Icc (0 : ℝ) 1, (∀ m, 1 ≤ m → iteratedDerivWithin m φ (Icc 0 1) s₀ = 0) →
      ∀ m, 1 ≤ m → iteratedDerivWithin m (aliasedH φ) (Icc 0 1) s₀ = 0 := by
    intro s₀ hs₀ hf m hm
    exact RoundedClocksExt.iteratedDerivWithin_comp_flat_le (M := m) (G := aliasedG) (J := φ)
      (O := univ) (uniqueDiffOn_Icc zero_lt_one) isOpen_univ
      ((contDiff_infty.mp contDiff_aliasedG m).contDiffOn) (contDiffOn_infty.mp hφ m) (mapsTo_univ _ _)
      hs₀ (fun j hj _ ↦ hf j hj) m hm le_rfl
  have hfl : FlatEnds (aliasedH φ) :=
    ⟨hflat 0 ⟨le_rfl, zero_le_one⟩ hflat0, hflat 1 ⟨zero_le_one, le_rfl⟩ hflat1⟩
  have hstep : ∀ s ∈ Icc (0 : ℝ) 1, evol (aliasedH φ s) 1 = 1 := fun s _ ↦ evol_aliasedG _
  have hband : HasBand (aliasedH φ) (fun _ ↦ -1) (fun _ ↦ 1) := by
    refine ⟨continuousOn_const, continuousOn_const, fun s _ ↦ ?_⟩
    have hspec := ofReal_mem_spectrum_aliasedG (φ s)
    refine ⟨by simpa using aliasedG_isHermitian (φ s), ⟨((0 : ℝ) : ℂ), ?_, ?_⟩,
      ⟨((2 * π : ℝ) : ℂ), ?_, ?_⟩, ?_, ?_⟩
    · exact (hspec 0).mpr (by ring)
    · exact ⟨0, ⟨by norm_num, by norm_num⟩, by simp⟩
    · exact (hspec _).mpr (by ring)
    · rintro ⟨θ, ⟨h1, h2⟩, h3⟩
      have h4 : θ = 2 * π := by
        have h5 : ((θ : ℝ) : ℂ) = ((2 * π : ℝ) : ℂ) := by simp at h3; push_cast; exact h3
        exact_mod_cast h5
      linarith [Real.pi_gt_three]
    · intro h
      have := (hspec (-1)).mp (by simpa using h)
      nlinarith [Real.pi_gt_three]
    · intro h
      have := (hspec 1).mp (by simpa using h)
      nlinarith [Real.pi_gt_three]
  have hP : bandProj (aliasedH φ) (fun _ ↦ -1) (fun _ ↦ 1) 0 = !![(0 : ℂ), 0; 0, 1] := by
    show spectralWindowProjector false (aliasedG (φ 0)) (-1) 1 = _
    rw [hφ0, bandProj_aliasedG, aliasedProj_zero]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hQ : bandProj (aliasedH φ) (fun _ ↦ -1) (fun _ ↦ 1) 1 = !![(1 : ℂ), 0; 0, 0] := by
    show spectralWindowProjector false (aliasedG (φ 1)) (-1) 1 = _
    rw [hφ1, bandProj_aliasedG, aliasedProj_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hcomm : Commute (aliasedH φ 1) (bandProj (aliasedH φ) (fun _ ↦ -1) (fun _ ↦ 1) 0) := by
    rw [hP]
    show Commute (aliasedG (φ 1)) _
    rw [hφ1, aliasedG, aliasedProj_one]
    exact (Commute.refl _).smul_left _
  obtain ⟨C, hC, h⟩ := example_aliased hJRS K hK hH hsm hfl hstep hband hcomm
  refine ⟨C, hC, fun T hT U hU θ ↦ ?_⟩
  have h' := h T hT U hU θ
  have hprod : (1 - !![(1 : ℂ), 0; 0, 0]) * !![(0 : ℂ), 0; 0, 1] = !![(0 : ℂ), 0; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rwa [hP, hQ, hprod, norm_e22] at h'

/-- **Proposition 3.4 (`prop:unique`), uniqueness of the corrections.** Let `K ≥ 1`, let
`H ∈ C^{K+1}[0,1]` have width `≤ w < 2π`, let `X_n ∈ C^{K+1-n}[0,1]` (`1 ≤ n ≤ K`). If there are
`C', T₀` such that for every integer `T ≥ T₀` and every `s` with `[s − 1/(2T), s + 1/(2T)] ⊂ [0,1]`
the evolution `𝒫` of `(H + Σ_{n ≤ K} T^{-n} X_n)(t/T)` over the cell satisfies
`‖𝒫(Ts+½ ← Ts−½) − e^{-iH(s)}‖ ≤ C' T^{-K-1}`, then `X_n = Φ_n` on `[0,1]` for `n ≤ K`. Lean writes
the cell evolution in the cell variable `τ ∈ [−½, ½]`. -/
theorem proposition_unique {H : ℝ → 𝕄} {w : ℝ} (hW : Width H w) (hw : w < 2 * π) (K : ℕ)
    (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1)) (X : ℕ → ℝ → 𝕄)
    (hXsm : ∀ n ∈ Finset.Icc 1 K, ContDiffOn ℝ ((K - n + 1 : ℕ) : WithTop ℕ∞) (X n) (Icc 0 1))
    {C' : ℝ} (T₀ : ℕ)
    (hcell : ∀ s ∈ Icc (0 : ℝ) 1, ∀ T : ℕ, T₀ ≤ T →
      (∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), s + (1 / (T : ℝ)) * τ ∈ Icc (0 : ℝ) 1) →
      ∀ P : ℝ → 𝕄, ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2)) → P (-1 / 2) = 1 →
        (∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
          HasDerivAt P (-I • (trialH H X K T (s + (1 / (T : ℝ)) * τ) * P τ)) τ) →
        ‖P (1 / 2) - evol (H s) 1‖ ≤ C' * (1 / (T : ℝ)) ^ (K + 1)) :
    ∀ n, 1 ≤ n → n ≤ K → EqOn (X n) (Φ H n) (Icc 0 1) :=
  fun n h1 h2 ↦ (eq_PhiOn_of_cell_mismatch_le_general H hW.herm hw hW.width K hsm X hXsm T₀ hcell
    n h1 h2).trans (Φ_eq_ΦDyson (hW.nonAliasedFamily hw) n).symm

/-- **Theorem 3.5 (`thm:exp`), analytic families.** Let `ρ > 0` and let `H` extend analytically to the
strip `[0,1]_ρ` (`stripDom ρ`) with `H(s̄)^† = H(s)`, `‖H'‖ ≤ h` and `‖[H(s),·]‖ ≤ w < 2π` there.
There are `T₀` and `C` such that for every integer `T ≥ T₀` (and `T ≥ 2`) there is `H_* = H + E`,
`E` analytic on `[0,1]_{ρ/4}`, Hermitian on `[0,1]`, `‖E‖ ≤ C/T`, whose evolution `U_*` satisfies
`‖e^{-iH((T-1)/T)} ⋯ e^{-iH(1/T)} − U_*(T−½ ← ½)‖ ≤ C exp(−ρT/(2eM))`, `M = e^{ρh} κ(w)`
(`khatScalar w = κ(w)`). -/
theorem theorem_exp [NeZero d] {ρ₀ h w' : ℝ} (hρ₀ : 0 < ρ₀) (hh : 0 ≤ h) (hw'0 : 0 ≤ w')
    (hw' : w' < 2 * π) {H : ℂ → 𝕄} (hA : AnalyticHyp ρ₀ h w' H) :
    ∃ T₀ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → T₀ ≤ T → ∃ E : ℂ → 𝕄,
      AnalyticCorrection (ρ₀ / 4) E ∧ (∀ z ∈ stripDom (ρ₀ / 4), ‖E z‖ ≤ C / T) ∧
      ∀ U : ℝ → 𝕄, IsEvolutionOf (fun s : ℝ ↦ H s + E s) T U →
        ‖bulkProduct (fun s : ℝ ↦ H s) T - propagator U ((T : ℝ) - 1 / 2) (1 / 2)‖ ≤
          C * Real.exp (-(ρ₀ / (2 * Real.exp 1 * Real.exp (ρ₀ * h) * khatScalar w')) * T) := by
  obtain ⟨T₀, C, hC, h⟩ :=
    exp_remainder_global hρ₀ hh hw'0 hw' hA.analytic hA.real hA.deriv_le hA.width
  refine ⟨T₀, C, hC, fun T hT hT₀ ↦ ?_⟩
  obtain ⟨E, hEan, hEh, hEb, hU⟩ := h T hT hT₀
  exact ⟨E, ⟨hEan, hEh⟩, hEb, hU⟩

/-- **Lemma 3.6 (`lem:anstep`), analytic correction step.** Both clauses of eq. `eq:analytic-step`.
Lean's `E` is the paper's correction `𝒞_i`, `ε = 1/T` is the cell length, `δ > 0` is the Cauchy margin
(the paper's `ε`), `δE = expCorr H E ε` is the update `𝒞_{i+1} − 𝒞_i` and `expDefect H E ε` is the
defect `ℰ_i`, with `d_i ≤ δ₀` on `[0,1]_{ρ−ε/2}`. Then (first clause) `‖𝒞_{i+1} − 𝒞_i‖ ≤ κ(w')δ₀`, and
(second clause) on the strip shrunk by `δ + ε/2` the next defect satisfies
`d_{i+1} ≤ δ₀ (δ₀/2 + 3MV + Mε/(2δ))`, `M = e^{ρ₀h} κ(w')`, for every `V ≥ e^{ρ₀h}(εh/2 + ‖𝒞_i‖ + κ(w')δ₀)`
with `V ≤ 1/4`. This is the paper's `d_{i+1} ≤ d_i(C'/T + M/(2Tε))` with the constant made explicit:
`δ₀/2 + 3MV = O(1/T)` is the term `C'/T` (the paper's `g_*` is `V`), and `Mε/(2δ)` is `M/(2Tε)`. -/
theorem lemma_anstep [NeZero d] {ρ₀ ρ ε h : ℝ} {H E : ℂ → 𝕄} (hε : 0 ≤ ε) (hρ : ρ ≤ ρ₀) (hh : 0 ≤ h)
    (hHan : DifferentiableOn ℂ H (stripDom ρ₀))
    (hHsym : ∀ z ∈ stripDom ρ₀, star (H (starRingEnd ℂ z)) = H z)
    (hH' : ∀ z ∈ stripDom ρ₀, ‖deriv H z‖ ≤ h) {w' : ℝ} (hw'0 : 0 ≤ w') (hw' : w' < 2 * π)
    (hwidth : ∀ z ∈ stripDom ρ₀, ‖adL (H z)‖ ≤ w') (hEan : DifferentiableOn ℂ E (stripDom ρ))
    (hEh : ∀ x : ℝ, (x : ℂ) ∈ stripDom ρ → (E x).IsHermitian)
    {e₀ : ℝ} (he₀ : 0 ≤ e₀) (hE : ∀ z ∈ stripDom ρ, ‖E z‖ ≤ e₀) {δ₀ : ℝ}
    (hD : ∀ z ∈ stripDom (ρ - ε / 2), ‖expDefect H E ε z‖ ≤ δ₀) {δ : ℝ} (hδ : 0 < δ)
    (hρ₁ : 0 < ρ - ε / 2) {V : ℝ}
    (hV : Real.exp (ρ₀ * h) * (ε * h / 2 + (e₀ + khatScalar w' * δ₀)) ≤ V) (hV4 : V ≤ 1 / 4) :
    (∀ z ∈ stripDom (ρ - ε / 2), ‖expCorr H E ε z‖ ≤ khatScalar w' * δ₀) ∧
    ∀ z ∈ stripDom (ρ - ε / 2 - δ - ε / 2),
      ‖expDefect H (E + expCorr H E ε) ε z‖ ≤
        δ₀ * (δ₀ / 2 + 3 * Real.exp (ρ₀ * h) * khatScalar w' * V +
          Real.exp (ρ₀ * h) * khatScalar w' * ε / (2 * δ)) :=
  ⟨fun _ hz ↦ norm_expCorr_le hρ hw' hwidth hε hD hz, fun _ hz ↦
    norm_expDefect_step_le hε hρ hh hHan hHsym hH' hw'0 hw' hwidth hEan hEh he₀ hE hD hδ hρ₁ hV hV4 hz⟩

/-- **Lemma 3.6 (`lem:anstep`), the analytic correction step, as printed.** Let `ρ₀ > 0`, `h ≥ 0`,
`0 ≤ w < 2π`. There are `C′ ≥ 0` and `T₀ > 0`, depending only on `ρ₀, h, w`, such that the following holds for
every real `T ≥ T₀`. Let `H` satisfy the analytic setting `AnalyticHyp ρ₀ h w H` (analytic on `[0,1]_{ρ₀}`, `H(z̄)^† = H(z)`,
`‖H′‖ ≤ h`, `‖ad_{H(z)}‖ ≤ w`); let the correction `E` (the paper's `𝓒_i`) satisfy `AnalyticCorrection ρ E`
(analytic on `[0,1]_ρ`, `ρ ≤ ρ₀`, Hermitian on the reals),
with `‖E‖ ≤ 2κ(w) d₀`, where `d₀ ≤ e^{ρ₀ h} h / T` is the initial defect bound; let the cell defect of `H + E` be
at most `dᵢ ≤ d₀` on `[0,1]_{ρ − 1/(2T)}`, and let `δ > 0` (the Cauchy margin) with `ρ − 1/(2T) > 0`. Then the
update is at most `κ(w) dᵢ` on `[0,1]_{ρ − 1/(2T)}`, and the new defect is at most
`dᵢ (C′/T + M/(2Tδ))`, `M = e^{ρ₀ h} κ(w)`, on `[0,1]_{ρ − 1/T − δ}` (eq. `eq:analytic-step`). -/
theorem lemma_anstep_printed [NeZero d] (ρ₀ : ℝ) {h w : ℝ} (hh : 0 ≤ h) (hw0 : 0 ≤ w) (hw : w < 2 * π) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∃ T₀ : ℝ, 0 < T₀ ∧
    ∀ {ρ T : ℝ} {H E : ℂ → 𝕄}, T₀ ≤ T → ρ ≤ ρ₀ →
    AnalyticHyp ρ₀ h w H → AnalyticCorrection ρ E →
    ∀ {d₀ dᵢ : ℝ}, d₀ ≤ Real.exp (ρ₀ * h) * h / T → dᵢ ≤ d₀ → 0 ≤ dᵢ →
    (∀ z ∈ stripDom ρ, ‖E z‖ ≤ 2 * khatScalar w * d₀) →
    (∀ z ∈ stripDom (ρ - 1 / T / 2), ‖expDefect H E (1 / T) z‖ ≤ dᵢ) →
    ∀ {δ : ℝ}, 0 < δ → 0 < ρ - 1 / T / 2 →
    (∀ z ∈ stripDom (ρ - 1 / T / 2), ‖expCorr H E (1 / T) z‖ ≤ khatScalar w * dᵢ) ∧
    ∀ z ∈ stripDom (ρ - 1 / T / 2 - δ - 1 / T / 2),
      ‖expDefect H (E + expCorr H E (1 / T)) (1 / T) z‖ ≤
        dᵢ * (C' / T + Real.exp (ρ₀ * h) * khatScalar w / (2 * T * δ)) := by
  set A := Real.exp (ρ₀ * h)
  set k := khatScalar w
  have hk : 0 ≤ k := khatScalar_nonneg hw0
  have hA : 0 < A := Real.exp_pos _
  set B := A * (h / 2 + 3 * k * (A * h))
  have hB : 0 ≤ B := by positivity
  refine ⟨A * h / 2 + 3 * A * k * B, by positivity, max 1 (4 * B), lt_max_of_lt_left one_pos, ?_⟩
  intro ρ T H E hT hρ hHA hEC d₀ dᵢ hd₀ hdi hdi0 hE hD δ hδ hρ₁
  have hT0 : 0 < T := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hT)
  have hd₀' : d₀ ≤ A * h / T := hd₀
  have hdi' : dᵢ ≤ A * h / T := hdi.trans hd₀'
  have hε : (0 : ℝ) ≤ 1 / T := by positivity
  have he₀ : 0 ≤ 2 * k * d₀ := by have := hdi0.trans hdi; positivity
  have hV : A * (1 / T * h / 2 + (2 * k * d₀ + k * dᵢ)) ≤ B / T := by
    have h1 : 2 * k * d₀ + k * dᵢ ≤ 3 * k * (A * h / T) := by
      nlinarith [mul_le_mul_of_nonneg_left hd₀' hk, mul_le_mul_of_nonneg_left hdi' hk]
    calc A * (1 / T * h / 2 + (2 * k * d₀ + k * dᵢ)) ≤ A * (1 / T * h / 2 + 3 * k * (A * h / T)) := by gcongr
      _ = B / T := by simp only [B]; field_simp
  have hV4 : B / T ≤ 1 / 4 := by
    rw [div_le_iff₀ hT0]; nlinarith [(le_max_right 1 (4 * B)).trans hT]
  have step := lemma_anstep (ρ₀ := ρ₀) hε hρ hh hHA.analytic hHA.real hHA.deriv_le hw0 hw hHA.width hEC.analytic
    hEC.herm he₀ hE hD hδ hρ₁ hV hV4
  refine ⟨step.1, fun z hz ↦ (step.2 z hz).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hdi0
  have e1 : A * k * (1 / T) / (2 * δ) = A * k / (2 * T * δ) := by field_simp
  have e2 : 3 * A * k * (B / T) = 3 * A * k * B / T := by ring
  have e3 : (A * h / 2 + 3 * A * k * B) / T = A * h / T / 2 + 3 * A * k * B / T := by ring
  rw [e1, e2, e3]
  linarith

/-! ## §4 Explicit corrections -/

/-- **Theorem 4.1 (`thm:linid`), the linear identity, in the cell form.** Let `H ∈ C^∞[0,1]` be
Hermitian and non-aliased on `[0,1]`, with corrections `Φ_n` on `[0,1]`. Then for every `m ≥ 1` and
`s ∈ [0,1]` the difference of the conjugated order-`m` cell generators at `τ = ±½` (`vCoeffOn`,
`conjH`) equals `δ_{m1} κ([H(s),·])⁻¹ H'(s)` (`cellAvg`). `theorem_linid` is the printed form. -/
theorem theorem_linid_cell [NeZero d] {H : ℝ → 𝕄} (hNA : NonAliasedFamily H) (hH : ContDiffOn ℝ ∞ H (Icc 0 1))
    {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    conjH (H s) (vCoeffOn (Icc 0 1) H (Φ H) m s (1 / 2)) (1 / 2)
        - conjH (H s) (vCoeffOn (Icc 0 1) H (Φ H) m s (-1 / 2)) (-1 / 2)
      = if m = 1 then cellAvg (H s) (derivWithin H (Icc 0 1) s) else 0 := by
  have hv : ∀ τ, vCoeffOn (Icc 0 1) H (Φ H) m s τ = vCoeffOn (Icc 0 1) H (ΦDyson H) m s τ := by
    intro τ
    have hunit := hNA.isUnit
    simp only [vCoeffOn]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [iteratedDerivWithin_congr (PhiMagnus_eq_PhiOn_of_isUnit H hunit l) hs]
  rw [hv, hv]
  exact linear_identity_coeff_Icc' hH hNA.herm hNA.isUnit hm hs

/-- **Theorem 4.1 (`thm:linid`), the linear identity eq. `eq:linid`, as printed.** Let
`H ∈ C^∞[0,1]` be Hermitian and non-aliased on `[0,1]`, with corrections `Φ_n` on `[0,1]` and
`Φ_0 = H`. Then for every `m ≥ 1` and `s ∈ [0,1]`
`Σ_{n+j=m} ℓ_j([H(s),·]) Φ_n^{(j)}(s) = δ_{m1} κ([H(s),·])⁻¹ H'(s)`.
The term `n = 0` (`Φ_0 = H`) is written first. The paper assumes `H ∈ C^∞` on `ℝ`; Lean needs it
only on `[0,1]`. -/
theorem theorem_linid [NeZero d] {H : ℝ → 𝕄} (hNA : NonAliasedFamily H) (hH : ContDiffOn ℝ ∞ H (Icc 0 1))
    {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ell (H s) m (iteratedDerivWithin m H (Icc 0 1) s)
        + ∑ n ∈ Finset.Icc 1 m, ell (H s) (m - n) (iteratedDerivWithin (m - n) (Φ H n) (Icc 0 1) s)
      = if m = 1 then cellAverage (H s) (derivWithin H (Icc 0 1) s) else 0 := by
  rw [cellAvgL_apply, ← theorem_linid_cell hNA hH hm hs]
  simp only [ell, vCoeffOn, conjH, Finset.mul_sum, Finset.sum_mul, mul_add, add_mul, smul_mul_assoc,
    mul_smul_comm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

/-- **Theorem 4.2 (`thm:explicit`), local recursion for the corrections; Theorem B
(`introthm:explicit`).** Let `H` be `C^∞`, Hermitian with simple spectrum and non-aliased at every
`s ∈ ℝ`. Then the explicit local recursion of the paper (`H2.psiRec`: the transverse part
`Φ_m^tr` and the diagonal part through `Θ_{m,p}`) computes `Φ_m(0)` (corrections built on `ℝ`). -/
theorem theorem_explicit [NeZero d] {m : ℕ} (hm : 1 ≤ m) {H : ℝ → 𝕄}
    (hH : SimpleNonAliasedFamily H) :
    localRecursion m H = ΦDysonOn univ H m 0 :=
  H2.psiRec_eq_PhiOn hm hH.smooth hH.simpleHerm hH.isUnit

/-- **Theorem 4.2 (`thm:explicit`), the displayed recursion.** Under the hypotheses of
`theorem_explicit`, for `m ≥ 1`: `Φ_m(0) = Φ_m^tr + Σ_p φ_p ψ_pψ_p^†`, where `Φ_m^tr`
(`transitionPart`) and `φ_p` (`diagonalCoeff`) are computed from the recursion at orders `< m`
(`localRecursion l`, `l < m`), and `ψ_pψ_p^†` is the `p`-th eigenprojection of `H(0)`. -/
theorem theorem_explicit_display [NeZero d] {m : ℕ} (hm : 1 ≤ m) {H : ℝ → 𝕄}
    (hH : SimpleNonAliasedFamily H) :
    ΦDysonOn univ H m 0 =
      transitionPart (fun l ↦ if l < m then localRecursion l else fun _ ↦ 0) m H
        + ∑ p, diagonalCoeff (fun l ↦ if l < m then localRecursion l else fun _ ↦ 0) m p H
          • eigProjF (H 0) p := by
  rw [← theorem_explicit hm hH, localRecursion, H2.psiRec, if_neg (by omega),
    H2.psiStep, if_pos ⟨hH.smooth, fun s ↦ ⟨hH.simpleHerm s, hH.isUnit s⟩⟩]
  congr 1 <;> congr 1 <;> funext l <;> split_ifs <;> rfl


/-- **Proposition 4.3 (`prop:closed`), first-order corrections.** Let `H` be Hermitian and
non-aliased on `[0,1]`. Then `Φ₁ = −i[H, 𝒩([H,·])H']` with `𝒩(x) = (1 − (x/2)cot(x/2))/x²`
(`Nfun`), in the eigenbasis of `H(s)` (`adFun`). Lean needs no smoothness. The form
`Φ₁ = −i(κ'/κ)([H,·])H'` is `proposition_closed_kappa`. -/
theorem proposition_closed {H : ℝ → 𝕄} (hNA : NonAliasedFamily H) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    Φ H 1 s = (-I) • (H s * adFun ((hNA.herm s hs).eigenvectorUnitary : 𝕄) (hNA.herm s hs).eigenvalues
      Nfun (derivWithin H (Icc 0 1) s) - adFun ((hNA.herm s hs).eigenvectorUnitary : 𝕄)
        (hNA.herm s hs).eigenvalues Nfun (derivWithin H (Icc 0 1) s) * H s) :=
  (Φ_eq_ΦDyson hNA 1 hs).trans
    (PhiOn_one_eq_commutator_of_nonAliased H hNA.herm hs (hNA.nonAliased s hs))


/-- **Proposition 4.3 (`prop:closed`), `κ'/κ` form.** `Φ₁(s) = −i (κ'/κ)([H(s),·]) H'(s)`, written
`i (S'/S)` with `S = 1/κ` (`cellSinc`), for any eigen-resolution of `H(s)` at none of whose roots
`S` vanishes (that is, `H(s)` non-aliased). -/
theorem proposition_closed_kappa (D : Set ℝ) (H : ℝ → 𝕄) (s : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Killing.Resolution (Fin d) ι) (hR : R.H = H s) (hS : ∀ p q, cellSinc (R.μ p - R.μ q) ≠ 0) :
    ΦDysonOn D H 1 s = R.fAd (fun x ↦ I * (cellSinc' x / cellSinc x)) (derivWithin H D s) :=
  PhiOn_one_eq_fAd_of_ne D H s R hR hS

/-! ## §5 Optimized samples -/

/-- **Theorem 5.1 (`thm:vals`), case (i), width; Theorem C (`introthm:vals`).** Let `K ≥ 1`,
`0 ≤ w < 2π`, `b ≥ 0`. There is `C`, depending only on `K, w, b`, such that in every dimension, for
every `H ∈ C^{K+1}[0,1]` of width `≤ w` with `‖H^{(m)}‖_∞ ≤ b` (`1 ≤ m ≤ K+1`) and every integer
`T ≥ 2`, `‖E₁ e^{-iH♯((T-1)/T)} ⋯ e^{-iH♯(1/T)} E₀ − U(T)‖ ≤ C T^{-K}`, where
`H♯ = H + Σ T^{-n} Ψ_n` (`sampExp H K (1/T) s = e^{-iH♯(s)}`) and `E₀, E₁` are the corrected half
steps (`sampExp` of `H/2` with `1/(2T)`, at `1/(4T)` and `1 − 1/(4T)`). -/
theorem theorem_vals_width (K : ℕ) {w b : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) (hb0 : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero d] (H : ℝ → Matrix (Fin d) (Fin d) ℂ), WidthHyp K w b H →
      ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → Matrix (Fin d) (Fin d) ℂ, IsEvolutionOf H T U →
        ‖sampExp (fun t ↦ ((1 : ℝ) / 2) • H t) K (1 / (2 * T)) (1 - 1 / (4 * T)) *
            orderedProd (T - 1) (fun j : Fin (T - 1) ↦
              sampExp H K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) *
            sampExp (fun t ↦ ((1 : ℝ) / 2) • H t) K (1 / (2 * T)) (1 / (4 * T)) - U T‖ ≤
          C / (T : ℝ) ^ K := by
  obtain ⟨C, hC, h⟩ := samples_global_dimfree K hw0 hw hb0
  exact ⟨C, hC, fun d _ H hW T hT U hU ↦ h d H hW.herm hW.width hW.smooth hW.bound T hT U hU⟩

/-- **Theorem 5.1 (`thm:vals`), case (ii), margin.** Let `K ≥ 1`, `η > 0`, `b ≥ 0`. There is `C`,
depending only on `K, η, b`, such that in every dimension, for every `H ∈ C^{K+1}[0,1]` with margin
`η` and `‖H^{(m)}‖_∞ ≤ b` for `0 ≤ m ≤ K+1`, and every integer `T ≥ 2`, the bound of case (i) holds. -/
theorem theorem_vals_margin (K : ℕ) (b : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) (H : ℝ → Matrix (Fin d) (Fin d) ℂ), MarginHyp K η b H →
      ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → Matrix (Fin d) (Fin d) ℂ, IsEvolutionOf H T U →
        ‖sampExp (fun t ↦ ((1 : ℝ) / 2) • H t) K (1 / (2 * T)) (1 - 1 / (4 * T)) *
            orderedProd (T - 1) (fun j : Fin (T - 1) ↦
              sampExp H K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) *
            sampExp (fun t ↦ ((1 : ℝ) / 2) • H t) K (1 / (2 * T)) (1 / (4 * T)) - U T‖ ≤
          C / (T : ℝ) ^ K := by
  obtain ⟨C, hC, h⟩ := samples_global_nonaliased_dimfree K b hη
  exact ⟨C, hC, fun d H hM T hT U hU ↦ (h d H hM.herm hM.margin hM.smooth hM.bound T hT U hU).2⟩

/-- Choice of the number of steps in `corollary_factor_count`: with `T = max 2 ⌈(C/ε)^{1/K}⌉`,
`C T^{-K} ≤ ε`. -/
theorem factor_count_bound {K : ℕ} (hK : 1 ≤ K) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    C / ((max 2 ⌈(C / ε) ^ ((1 : ℝ) / K)⌉₊ : ℕ) : ℝ) ^ K ≤ ε := by
  set x : ℝ := (C / ε) ^ ((1 : ℝ) / K)
  have hx0 : 0 ≤ x := Real.rpow_nonneg (div_nonneg hC hε.le) _
  have hxK : x ^ K = C / ε := by
    have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
    rw [show x ^ K = x ^ (K : ℝ) from (Real.rpow_natCast x K).symm, ← Real.rpow_mul
      (div_nonneg hC hε.le), one_div, inv_mul_cancel₀ hK0, Real.rpow_one]
  have hxT : x ≤ ((max 2 ⌈x⌉₊ : ℕ) : ℝ) :=
    (Nat.le_ceil x).trans (by exact_mod_cast le_max_right _ _)
  have hTpos : 0 < ((max 2 ⌈x⌉₊ : ℕ) : ℝ) := by
    have : (2 : ℕ) ≤ max 2 ⌈x⌉₊ := le_max_left _ _
    exact_mod_cast (show 0 < max 2 ⌈x⌉₊ by omega)
  have hpow : C / ε ≤ ((max 2 ⌈x⌉₊ : ℕ) : ℝ) ^ K := hxK ▸ pow_le_pow_left₀ hx0 hxT K
  rw [div_le_iff₀ (pow_pos hTpos K)]
  calc C = ε * (C / ε) := by field_simp
    _ ≤ ε * ((max 2 ⌈x⌉₊ : ℕ) : ℝ) ^ K := mul_le_mul_of_nonneg_left hpow hε.le

/-- **Corollary 5.2 (`cor:count`), number of factors, width form (Theorem 5.1 (i)).** Let `K ≥ 1`, `0 ≤ w < 2π`, `b ≥ 0`,
and let `C = C(K, w, b)` be the constant of `theorem_vals_width`. For every `ε > 0`, the integer
`T = max 2 ⌈(C/ε)^{1/K}⌉` gives, in every dimension and for every `H ∈ C^{K+1}[0,1]` of width `≤ w`
with `‖H^{(m)}‖_∞ ≤ b` (`1 ≤ m ≤ K+1`), a product of `T + 1` factors
`E₁ e^{-iH♯((T-1)/T)} ⋯ e^{-iH♯(1/T)} E₀` within `ε` of `U(T)`. -/
theorem corollary_factor_count (K : ℕ) (hK : 1 ≤ K) {w b : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hb0 : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
      let T : ℕ := max 2 ⌈(C / ε) ^ ((1 : ℝ) / K)⌉₊
      ∀ (d : ℕ) [NeZero d] (H : ℝ → Matrix (Fin d) (Fin d) ℂ), WidthHyp K w b H →
      ∀ U : ℝ → Matrix (Fin d) (Fin d) ℂ, IsEvolutionOf H T U →
        ‖sampExp (fun t ↦ ((1 : ℝ) / 2) • H t) K (1 / (2 * T)) (1 - 1 / (4 * T)) *
            orderedProd (T - 1) (fun j : Fin (T - 1) ↦
              sampExp H K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) *
            sampExp (fun t ↦ ((1 : ℝ) / 2) • H t) K (1 / (2 * T)) (1 / (4 * T)) - U T‖ ≤ ε := by
  obtain ⟨C, hC, h⟩ := theorem_vals_width K hw0 hw hb0
  refine ⟨C, hC, fun ε hε d _ H hW U hU ↦ ?_⟩
  exact (h d H hW _ (le_max_left _ _) U hU).trans (factor_count_bound hK hC hε)

/-- **Corollary 5.2 (`cor:count`), number of factors, margin form** (Theorem 5.1 (ii)): the same choice of `T` with the
constant `C = C(K, η, b)` of `theorem_vals_margin`. -/
theorem corollary_factor_count_margin (K : ℕ) (hK : 1 ≤ K) (b : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
      let T : ℕ := max 2 ⌈(C / ε) ^ ((1 : ℝ) / K)⌉₊
      ∀ (d : ℕ) (H : ℝ → Matrix (Fin d) (Fin d) ℂ), MarginHyp K η b H →
      ∀ U : ℝ → Matrix (Fin d) (Fin d) ℂ, IsEvolutionOf H T U →
        ‖sampExp (fun t ↦ ((1 : ℝ) / 2) • H t) K (1 / (2 * T)) (1 - 1 / (4 * T)) *
            orderedProd (T - 1) (fun j : Fin (T - 1) ↦
              sampExp H K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) *
            sampExp (fun t ↦ ((1 : ℝ) / 2) • H t) K (1 / (2 * T)) (1 / (4 * T)) - U T‖ ≤ ε := by
  obtain ⟨C, hC, h⟩ := theorem_vals_margin K b hη
  refine ⟨C, hC, fun ε hε d H hM U hU ↦ ?_⟩
  exact (h d H hM _ (le_max_left _ _) U hU).trans (factor_count_bound hK hC hε)

/-- **Theorem C under a free arc (Theorem 5.3, `thm:anyH`), free-arc clause; Theorem C (`introthm:vals`), last clause.** Let `K ≥ 0`, `0 ≤ w < 2π`, `b ≥ 0`. There is
`C = C(K, w, b)` such that in every dimension `d ≥ 1`, for every Hermitian `H ∈ C^{K+1}[0,1]` with
`‖H^{(m)}‖_∞ ≤ b` (`1 ≤ m ≤ K + 1`; `JetBound K b H`) whose propagators `e^{-iH(s)}` and `e^{-iH(s)/2}` each leave free an arc of
length `2π - w`, there are half logarithms `F(s)`, `F₂(s)` of width `≤ w` such that for every integer `T ≥ 2`
`‖E₁ e^{-iH̃((T-1)/T)} ⋯ e^{-iH̃(1/T)} E₀ − U(T)‖ ≤ C T^{-K}`, with `H̃ = F + Σ_{n ≤ K} T^{-n} γ̃_n` and end
factors built the same way from `H/2` with `1/(2T)`. No width or non-aliasing hypothesis on `H`. -/
theorem theoremC_free_arc (K : ℕ) {w b : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) (hb0 : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero d] (H : ℝ → Matrix (Fin d) (Fin d) ℂ),
      FreeArcFamily H w → JetBound K b H →
      ∃ F S F₂ S₂ : ℝ → Matrix (Fin d) (Fin d) ℂ,
        (∀ s ∈ Icc (0 : ℝ) 1, IsHalfLog (H s) (F s) (S s) ∧ ‖adL (F s)‖ ≤ w) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, IsHalfLog (((1 : ℝ) / 2) • H s) (F₂ s) (S₂ s) ∧ ‖adL (F₂ s)‖ ≤ w) ∧
        ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → Matrix (Fin d) (Fin d) ℂ, IsEvolutionOf H T U →
          ‖sampExpAny (fun t ↦ ((1 : ℝ) / 2) • H t) F₂ S₂ K (1 / (2 * T)) (1 - 1 / (4 * T)) *
              orderedProd (T - 1) (fun j : Fin (T - 1) ↦
                sampExpAny H F S K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) *
              sampExpAny (fun t ↦ ((1 : ℝ) / 2) • H t) F₂ S₂ K (1 / (2 * T)) (1 / (4 * T)) - U T‖ ≤
            C / (T : ℝ) ^ K := by
  obtain ⟨C, hC, h⟩ := samples_global_freeArc K hw0 hw hb0
  refine ⟨C, hC, fun d _ H hH hJ ↦ ?_⟩
  obtain ⟨F, S, F₂, S₂, hF, hF₂, hT⟩ := h d H hH.herm hH.arc hH.halfArc hJ.smooth hJ.bound
  exact ⟨F, S, F₂, S₂, hF, hF₂, fun T hT2 U hU ↦ (hT T hT2 U hU).2⟩

/-- **Theorem 5.3 (`thm:anyH`), corrected samples for any Hamiltonian; Theorem C (`introthm:vals`).** Let `K ≥ 0`, `b ≥ 0`, `d ≥ 1`. There is
`C = C(K, b, d)` such that for every Hermitian `H ∈ C^{K+1}[0,1]` (`d × d`) with `‖H^{(m)}‖_∞ ≤ b`
(`1 ≤ m ≤ K + 1`) — no hypothesis on the spectrum — there are half logarithms `F(s)`, `F₂(s)` of width
`≤ 2πd/(d+1)` such that for every integer `T ≥ 2`, `‖E₁ e^{-iH̃((T-1)/T)} ⋯ e^{-iH̃(1/T)} E₀ − U(T)‖ ≤ C T^{-K}`:
one corrected factor per unit time reaches every order. -/
theorem theoremC_any_hamiltonian (K : ℕ) {b : ℝ} (hb0 : 0 ≤ b) (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (H : ℝ → Matrix (Fin d) (Fin d) ℂ),
      HermitianFamily H → JetBound K b H →
      ∃ F S F₂ S₂ : ℝ → Matrix (Fin d) (Fin d) ℂ,
        (∀ s ∈ Icc (0 : ℝ) 1, IsHalfLog (H s) (F s) (S s) ∧ ‖adL (F s)‖ ≤ 2 * π * d / (d + 1)) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, IsHalfLog (((1 : ℝ) / 2) • H s) (F₂ s) (S₂ s) ∧
          ‖adL (F₂ s)‖ ≤ 2 * π * d / (d + 1)) ∧
        ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → Matrix (Fin d) (Fin d) ℂ, IsEvolutionOf H T U →
          ‖sampExpAny (fun t ↦ ((1 : ℝ) / 2) • H t) F₂ S₂ K (1 / (2 * T)) (1 - 1 / (4 * T)) *
              orderedProd (T - 1) (fun j : Fin (T - 1) ↦
                sampExpAny H F S K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) *
              sampExpAny (fun t ↦ ((1 : ℝ) / 2) • H t) F₂ S₂ K (1 / (2 * T)) (1 / (4 * T)) - U T‖ ≤
            C / (T : ℝ) ^ K := by
  obtain ⟨C, hC, h⟩ := samples_global_any_hamiltonian K hb0 d
  exact ⟨C, hC, fun H hH hJ ↦ h H hH hJ.smooth hJ.bound⟩

/-- **Proposition 5.4 (`prop:ends`) (i), unchanged half steps.** Let `K ≥ 1` and let `H ∈ C^∞[0,1]`
be non-aliased with flat ends. With `H♯ = H + Σ_{n ≤ K} T^{-n} Ψ_n` and
`V♯(T) = e^{-iH♯(1)/2} e^{-iH♯((T-1)/T)} ⋯ e^{-iH♯(1/T)} e^{-iH♯(0)/2}`, there are `T₀, C` with
`‖V♯(T) − U(T)‖ ≤ C T^{-K}` for every integer `T ≥ T₀`. -/
theorem proposition_ends_flat {H : ℝ → 𝕄} (hNA : NonAliasedFamily H)
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) (hflat : FlatEnds H) (K : ℕ) :
    ∃ T₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, T₀ ≤ T → ∀ U : ℝ → 𝕄, IsEvolutionOf H T U →
      ‖evol (sampleFamily H K T 1) (1 / 2) * bulkProduct (sampleFamily H K T) T *
          evol (sampleFamily H K T 0) (1 / 2) - U T‖ ≤ C / (T : ℝ) ^ K :=
  approx_inverse_clock_flat_gamma hsm hNA.herm hNA.nonAliased hflat.flat0 hflat.flat1 K

/-- **Proposition 5.4 (`prop:ends`) (ii).** For `K = 1` and `H ∈ C^∞[0,1]` non-aliased, with no
condition at the ends, `‖V♯(T) − U(T)‖ ≤ C/T` for every integer `T ≥ T₀`. -/
theorem proposition_ends_one {H : ℝ → 𝕄} (hNA : NonAliasedFamily H)
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) :
    ∃ T₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, T₀ ≤ T → ∀ U : ℝ → 𝕄, IsEvolutionOf H T U →
      ‖evol (sampleFamily H 1 T 1) (1 / 2) * bulkProduct (sampleFamily H 1 T) T *
          evol (sampleFamily H 1 T 0) (1 / 2) - U T‖ ≤ C / (T : ℝ) ^ 1 :=
  approx_inverse_clock_one_gamma hsm hNA.herm hNA.nonAliased

/-! ## §6 Adiabatic theorems -/

/-- **Theorem 6.1 (`thm:dat`) (i), the discrete adiabatic theorem at every order.** Let `K ≥ 1` and
let `H ∈ C^∞[0,1]` be Hermitian, non-aliased, with flat ends and a band with endpoint projectors
`P = bandProj H a b 0`, `Q = bandProj H a b 1`. There is `C` with `‖(1 − Q) 𝒲_T P‖ ≤ C T^{-K}` for
every integer `T ≥ 2`. The second adiabatic theorem of Jansen–Ruskai–Seiler is a hypothesis
(`JRSSecondAdiabatic`, a cited theorem). Part (ii) (walks) is `theorem_dat_walk` below. -/
theorem theorem_dat (hJRS : JRSSecondAdiabatic) {H : ℝ → 𝕄} (hNA : NonAliasedFamily H)
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) (hflat : FlatEnds H) {a b : ℝ → ℝ} (hband : HasBand H a b)
    (K : ℕ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T →
      ‖(1 - bandProj H a b 1) * stepProduct H T * bandProj H a b 0‖ ≤ C / (T : ℝ) ^ K :=
  cor_dat_of_isUnit hJRS H hNA.herm hNA.isUnit hsm hflat.flat0 hflat.flat1 hband K hK

/-- **Corollary 6.2 (`cor:eig`), eigenstates and their mixtures.** Let `K ≥ 1` and `H` as in
Theorem 6.1 (i), with bands `j = 1, …, m` whose projections satisfy `Σ_j P_j(0) = 1 = Σ_j P_j(1)`.
There is `C` such that for every integer `T ≥ 2` and every `σ = Σ_j c_j P_j(0)`,
`‖V(T) σ V(T)^† − U(T) σ U(T)^†‖ ≤ C T^{-K} ‖σ‖`. -/
theorem corollary_eig (hJRS : JRSSecondAdiabatic) {H : ℝ → 𝕄} (hNA : NonAliasedFamily H)
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) (hflat : FlatEnds H)
    {m : ℕ} {a b : Fin m → ℝ → ℝ} (hband : ∀ j, HasBand H (a j) (b j))
    (hsum0 : ∑ j, bandProj H (a j) (b j) 0 = 1) (hsum1 : ∑ j, bandProj H (a j) (b j) 1 = 1)
    (K : ℕ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄, IsEvolutionOf H T U → ∀ c : Fin m → ℂ,
      ‖clock H T * (∑ j, c j • bandProj H (a j) (b j) 0) * star (clock H T) -
          U T * (∑ j, c j • bandProj H (a j) (b j) 0) * star (U T)‖ ≤
        C / (T : ℝ) ^ K * ‖∑ j, c j • bandProj H (a j) (b j) 0‖ := by
  obtain ⟨C, hC, h⟩ := eigenstate_agreement_of_isUnit hJRS H hNA.herm hNA.isUnit hsm hflat.flat0
    hflat.flat1 hband hsum0 hsum1 K hK
  exact ⟨C, hC, fun T hT U hU c ↦ (h T hT U hU).2.2.1 c⟩

/-! ## §7 Resonance -/

/-- **Theorem `res` (`thm:res` of the paper, paper/sections/7-resonance.tex, as printed there: the rate `T^{-β}`;
section restored by the owner 2026-11-19), the product against the evolution of `H`.** In the analysis note
resonance.tex the same rate statement is `cor:rates` (= `corollary_rates`) and its `thm:res` is the variation
estimate `theorem_res_variation`; the paper printed the rates form as its theorem. Assumption (R)
(`H ∈ C^N[0,1]`, `N ≥ 2`, Hermitian with simple spectrum, a cut `a` with free arc `2π − w`). Lean
produces the eigenframe data (`W`, projections `P`, eigenvalues `λ`, winding `n ∈ ℤ^d`, the fold
`Ff = W(Σ(λ − 2πn)P)W^†`, Kato's frame `A`) and then: for every `β ≤ 1` such that every gap
`λ_p − λ_q` and every folded gap `λ̃_p − λ̃_q` has its zeros of the kind in the paper with exponent
`β` (`PairZeros`, coupling in Kato's frame), there are `C, T₀` with `‖V(T) − U(T)‖ ≤ C T^{-β}` for
every integer `T ≥ T₀` (stated at `T + 1`). The paper's `β = min(1, min (r+1)/(ν+r+1))` is
the value for which `PairZeros` holds. -/
theorem theorem_res [NeZero d] {N : ℕ} (hN : 2 ≤ N) {H : ℝ → 𝕄}
    (hsm : ContDiffOn ℝ N H (Icc 0 1)) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hsimple : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ p q, p ≠ q →
      (hH s hs).eigenvalues p ≠ (hH s hs).eigenvalues q)
    (a : ℝ → ℝ) (ha : ContinuousOn a (Icc (0 : ℝ) 1)) {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hcut : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ spectrum ℂ (evol (H s) 1),
      ∃ θ ∈ Icc (a s) (a s + w), z = Complex.exp (-I * (θ : ℂ))) :
    ∃ (W : 𝕄) (P P' P'' : Fin d → ℝ → 𝕄) (lam lam' : ℝ → Fin d → ℝ) (n : Fin d → ℤ)
      (Ff : ℝ → 𝕄) (hFf : ∀ s ∈ Icc (0 : ℝ) 1, (Ff s).IsHermitian) (A : ℝ → 𝕄),
      star W * W = 1 ∧ W * star W = 1 ∧
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ p, W * P p s * star W = eigProj (hH s hs) p ∧
        lam s p = (hH s hs).eigenvalues p) ∧
      (∀ p s, HasDerivAt (P p) (P' p s) s) ∧ (∀ p s, HasDerivAt (P' p) (P'' p s) s) ∧
      (∀ p s, HasDerivAt (fun s ↦ lam s p) (lam' s p) s) ∧
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1) i, (hFf s hs).eigenvalues i ∈ Icc (a s) (a s + w)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, evol (Ff s) 1 = evol (H s) 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, Ff s = W * (∑ p, ((lam s p - 2 * π * n p : ℝ) : ℂ) • P p s) * star W) ∧
      A 0 = 1 ∧ (∀ s ∈ Icc (0:ℝ) 1, star (A s) * A s = 1) ∧
      (∀ s ∈ Icc (0:ℝ) 1, ∀ p, P p s * A s = A s * single p p 1) ∧
      ∀ β : ℝ, β ≤ 1 →
        (∀ p q, p ≠ q → PairZeros N β (fun s ↦ lam s p - lam s q)
          (fun s ↦ (star (A s) * (star W * derivWithin H (Icc 0 1) s * W) * A s : 𝕄) p q)) →
        (∀ p q, p ≠ q → PairZeros N β (fun s ↦ (lam s p - 2 * π * n p) - (lam s q - 2 * π * n q))
          (fun s ↦ (star (A s) * (star W * derivWithin H (Icc 0 1) s * W) * A s : 𝕄) p q)) →
        ∃ C T0 : ℝ, ∀ T : ℕ, T0 ≤ ((T + 1 : ℕ) : ℝ) →
          ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ H (t / (T + 1 : ℕ))) U 0 (T + 1 : ℕ) →
            ‖evol (H 1) (1 / 2) * (unitProduct H (T + 1)).1 * evol (H 0) (-(1 / 2)) -
              U ((T + 1 : ℕ) : ℝ)‖ ≤ C * ((T + 1 : ℕ) : ℝ) ^ (-β) :=
  thm_res_rates_cut hN hsm hH hsimple a ha hw0 hw hcut


/-- **Theorem `res` (`thm:res` of resonance.tex), the variation estimate, in the paper's form.** Assumption (R)
(`H ∈ C²[0, 1]` Hermitian with simple spectrum, minimal gap `Γ > 0`, and a cut `a` with free arc `2π − w`). Lean
produces the eigenframe data (`W`, projections `P`, eigenvalues `λ`, the winding `n ∈ ℤ^d`, the fold
`Ff = W(Σ(λ − 2πn)P)W^†` with spectrum in `[a, a + w]`, the fold's derivative `Fd` with Lipschitz constant `L`, Kato's
frame `A`), and then: for every sup bound `Aα` of the frame coupling, every integer `T + 1`, every choice of sublevel
levels `δ_pq > 0` whose sublevel sets `{|λ̃_p − λ̃_q| < δ_pq}` have finitely many components (`SublevelComponents`,
for the aliased pairs `n_p ≠ n_q`), and every evolution `U`, `‖V(T+1) − U(T+1)‖` is at most
`(E_w(fold) + the non-aliased gap constants)/(T+1)` plus, for each aliased pair, the integral of `|α_pq|` over the
sublevel set, the `1/(Tδ_pq)` term and `|α_pq|_∞/T · Var(1/(λ̃_p − λ̃_q))` over the components: the display of
`thm:res`. The rates corollary (`cor:rates`) is `corollary_rates` / `theorem_res`. -/
theorem theorem_res_variation [NeZero d] {H : ℝ → 𝕄} (hsm : ContDiffOn ℝ 2 H (Icc 0 1))
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hsimple : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ p q, p ≠ q →
      (hH s hs).eigenvalues p ≠ (hH s hs).eigenvalues q)
    (a : ℝ → ℝ) (ha : ContinuousOn a (Icc (0 : ℝ) 1)) {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hcut : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ spectrum ℂ (evol (H s) 1),
      ∃ θ ∈ Icc (a s) (a s + w), z = Complex.exp (-I * (θ : ℂ)))
    {Γ : ℝ} (hΓ : 0 < Γ)
    (hgap : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ p q, p ≠ q → Γ ≤ |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q|) :
    ∃ (W : 𝕄) (P P' P'' : Fin d → ℝ → 𝕄) (lam lam' : ℝ → Fin d → ℝ) (n : Fin d → ℤ) (L : ℝ) (Fd : ℝ → 𝕄)
      (Ff : ℝ → 𝕄) (hFf : ∀ s ∈ Icc (0 : ℝ) 1, (Ff s).IsHermitian),
      star W * W = 1 ∧ W * star W = 1 ∧
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ p, W * P p s * star W = eigProj (hH s hs) p ∧
        lam s p = (hH s hs).eigenvalues p) ∧
      (∀ p s, HasDerivAt (P p) (P' p s) s) ∧ (∀ p s, HasDerivAt (P' p) (P'' p s) s) ∧
      (∀ p s, HasDerivAt (fun s ↦ lam s p) (lam' s p) s) ∧
      (∀ p, Continuous (fun s ↦ lam' s p)) ∧
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1) i, (hFf s hs).eigenvalues i ∈ Icc (a s) (a s + w)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, evol (Ff s) 1 = evol (H s) 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, Ff s = W * (∑ p, ((lam s p - 2 * π * n p : ℝ) : ℂ) • P p s) * star W) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s ↦ ∑ p, ((lam s p - 2 * π * n p : ℝ) : ℂ) • P p s) (Fd s)
        (Icc 0 1) s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖Fd t - Fd s‖ ≤ L * |t - s|) ∧
      ∃ A : ℝ → 𝕄, A 0 = 1 ∧ (∀ s ∈ Icc (0:ℝ) 1, HasDerivAt A (katoGen P P' s * A s) s) ∧
        (∀ s, star (katoGen P P' s) = -katoGen P P' s) ∧ (∀ s ∈ Icc (0:ℝ) 1, star (A s) * A s = 1) ∧
        (∀ s ∈ Icc (0:ℝ) 1, ∀ p, P p s * A s = A s * single p p 1) ∧
        ContinuousOn (fun s ↦ (star (A s) * katoGen P P' s * A s : 𝕄)) (Icc 0 1) ∧
        ∀ Aα : Fin d → Fin d → ℝ,
          (∀ p q, ∀ s ∈ Icc (0:ℝ) 1, ‖(star (A s) * katoGen P P' s * A s : 𝕄) p q‖ ≤ Aα p q) →
          ∀ T : ℕ, ∀ (δ : Fin d → Fin d → ℝ) (Nc : Fin d → Fin d → ℕ) (l r : Fin d → Fin d → ℕ → ℝ),
          (∀ p q, p ≠ q → n p ≠ n q → 0 < δ p q ∧
            SublevelComponents (fun s ↦ (lam s p - 2 * π * n p) - (lam s q - 2 * π * n q)) (δ p q) (Nc p q)
              (l p q) (r p q)) →
          ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ H (t / (T + 1 : ℕ))) U 0 (T + 1 : ℕ) →
            ‖evol (H 1) (1 / 2) * (unitProduct H (T + 1)).1 * evol (H 0) (-(1 / 2)) - U ((T + 1 : ℕ) : ℝ)‖ ≤
              (hamiltonianEnergy w L (fun s ↦ ∑ p, ((lam s p - 2 * π * n p : ℝ) : ℂ) • P p s) +
                (∑ p, ∑ q, if p = q then 0 else gapConst P P' P'' A Aα Γ lam lam' p q) +
                (∑ p, ∑ q, if p = q ∨ n p ≠ n q then 0 else
                  gapConst P P' P'' A Aα Γ (fun s p ↦ lam s p - 2 * π * n p) lam' p q)) / (T + 1 : ℕ) +
              ∑ p, ∑ q, if p = q ∨ n p = n q then 0 else
                ((∫ s in {s | s ∈ Icc (0:ℝ) 1 ∧ |(lam s p - 2 * π * n p) - (lam s q - 2 * π * n q)| < δ p q},
                    ‖(star (A s) * katoGen P P' s * A s : 𝕄) p q‖) +
                  (2 * Nc p q * Aα p q +
                      (∫ s in (0:ℝ)..1,
                        ‖(star (A s) * (∑ r, (P'' r s * P r s + P' r s * P' r s)) * A s : 𝕄) p q‖) +
                      Aα p q * ∫ s in (0:ℝ)..1, ‖katoGen P P' s‖) / ((T + 1 : ℕ) * δ p q) +
                  Aα p q / (T + 1 : ℕ) * ∑ k ∈ Finset.range (Nc p q),
                    (eVariationOn (fun s ↦ ((lam s p - 2 * π * n p) - (lam s q - 2 * π * n q))⁻¹)
                      (Icc (l p q k) (r p q k))).toReal) :=
  thm_res_var hsm hH hsimple a ha hw0 hw hcut hΓ hgap

/-- **Corollary `rates` (`cor:rates` of resonance.tex), the rate `T^{-β}`.** The same statement as `theorem_res`
(which carried the label `thm:res` before the variation form `theorem_res_variation` was added), under the name of
the paper's corollary. -/
theorem corollary_rates [NeZero d] {N : ℕ} (hN : 2 ≤ N) {H : ℝ → 𝕄}
    (hsm : ContDiffOn ℝ N H (Icc 0 1)) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hsimple : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ p q, p ≠ q →
      (hH s hs).eigenvalues p ≠ (hH s hs).eigenvalues q)
    (a : ℝ → ℝ) (ha : ContinuousOn a (Icc (0 : ℝ) 1)) {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hcut : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ spectrum ℂ (evol (H s) 1),
      ∃ θ ∈ Icc (a s) (a s + w), z = Complex.exp (-I * (θ : ℂ))) :
    ∃ (W : 𝕄) (P P' P'' : Fin d → ℝ → 𝕄) (lam lam' : ℝ → Fin d → ℝ) (n : Fin d → ℤ)
      (Ff : ℝ → 𝕄) (hFf : ∀ s ∈ Icc (0 : ℝ) 1, (Ff s).IsHermitian) (A : ℝ → 𝕄),
      star W * W = 1 ∧ W * star W = 1 ∧
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ p, W * P p s * star W = eigProj (hH s hs) p ∧
        lam s p = (hH s hs).eigenvalues p) ∧
      (∀ p s, HasDerivAt (P p) (P' p s) s) ∧ (∀ p s, HasDerivAt (P' p) (P'' p s) s) ∧
      (∀ p s, HasDerivAt (fun s ↦ lam s p) (lam' s p) s) ∧
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1) i, (hFf s hs).eigenvalues i ∈ Icc (a s) (a s + w)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, evol (Ff s) 1 = evol (H s) 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, Ff s = W * (∑ p, ((lam s p - 2 * π * n p : ℝ) : ℂ) • P p s) * star W) ∧
      A 0 = 1 ∧ (∀ s ∈ Icc (0:ℝ) 1, star (A s) * A s = 1) ∧
      (∀ s ∈ Icc (0:ℝ) 1, ∀ p, P p s * A s = A s * single p p 1) ∧
      ∀ β : ℝ, β ≤ 1 →
        (∀ p q, p ≠ q → PairZeros N β (fun s ↦ lam s p - lam s q)
          (fun s ↦ (star (A s) * (star W * derivWithin H (Icc 0 1) s * W) * A s : 𝕄) p q)) →
        (∀ p q, p ≠ q → PairZeros N β (fun s ↦ (lam s p - 2 * π * n p) - (lam s q - 2 * π * n q))
          (fun s ↦ (star (A s) * (star W * derivWithin H (Icc 0 1) s * W) * A s : 𝕄) p q)) →
        ∃ C T0 : ℝ, ∀ T : ℕ, T0 ≤ ((T + 1 : ℕ) : ℝ) →
          ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ H (t / (T + 1 : ℕ))) U 0 (T + 1 : ℕ) →
            ‖evol (H 1) (1 / 2) * (unitProduct H (T + 1)).1 * evol (H 0) (-(1 / 2)) -
              U ((T + 1 : ℕ) : ℝ)‖ ≤ C * ((T + 1 : ℕ) : ℝ) ^ (-β) :=
  theorem_res hN hsm hH hsimple a ha hw0 hw hcut

/-! ## Appendix A -/

/-- **Lemma A.1 (`lem:corr`), the guess cancels the cell.** Let `H` be Hermitian and non-aliased on
a set `D` (the paper: a compact interval). Then every `Φ_n` (built with derivatives within `D`) is
Hermitian on `D`, and every cell coefficient `[z^q]` of the mismatch vanishes on `D` (`q ≥ 1`,
eq. `eq:cellcond`). Lean needs no differentiability. -/
theorem lemma_corr {D : Set ℝ} {H : ℝ → 𝕄} (hNA : NonAliasedOn D H) :
    (∀ n, ∀ s ∈ D, (ΦDysonOn D H n s).IsHermitian) ∧
      ∀ q, 1 ≤ q → ∀ s ∈ D, cellCoeffOn D H (ΦDysonOn D H) q s = 0 :=
  ⟨PhiOn_isHermitian_of_isUnit H hNA.herm hNA.isUnit, cellCoeffOn_PhiOn_eq_zero_of_isUnit H hNA.isUnit⟩

/-- **Lemma A.2 (`lem:reg`), the corrections are as smooth as the family.** Let `H` be non-aliased
on `D` (a set with unique differentiability, e.g. a compact interval). If `H ∈ C^N(D)` then
`Φ_n ∈ C^{N-n}(D)` for `n ≤ N`; if `H ∈ C^∞(D)`, every `Φ_n ∈ C^∞(D)`. -/
theorem lemma_reg {D : Set ℝ} (hD : UniqueDiffOn ℝ D) {H : ℝ → 𝕄} (hNA : NonAliasedOn D H) :
    (∀ N : ℕ, ContDiffOn ℝ (N : WithTop ℕ∞) H D →
        ∀ n, n ≤ N → ContDiffOn ℝ ((N - n : ℕ) : WithTop ℕ∞) (ΦDysonOn D H n) D) ∧
      (ContDiffOn ℝ ∞ H D → ∀ n, ContDiffOn ℝ ∞ (ΦDysonOn D H n) D) :=
  ⟨fun N hsm ↦ contDiffOn_PhiOn_finite_of_isUnit hD H hNA.isUnit N hsm,
    fun hsm ↦ contDiffOn_PhiOn_of_isUnit hD H hNA.isUnit hsm⟩


/-- **Lemma A.3 (`lem:jet`), a correction sees only a jet of the family.** Let `H ∈ C^∞(D)`,
`H̃ ∈ C^∞(D̃)` be non-aliased, `s ∈ D ∩ D̃`, and `H^{(k)}(s) = H̃^{(k)}(s)` for `k ≤ N`. Then
`Φ_n[H]^{(k)}(s) = Φ_n[H̃]^{(k)}(s)` for `n + k ≤ N`. -/
theorem lemma_jet {D D' : Set ℝ} (hD : UniqueDiffOn ℝ D) (hD' : UniqueDiffOn ℝ D')
    {H H' : ℝ → 𝕄} (hH : ContDiffOn ℝ ∞ H D) (hH' : ContDiffOn ℝ ∞ H' D')
    (hu : NonAliasedOn D H) (hu' : NonAliasedOn D' H')
    {s : ℝ} (hs : s ∈ D) (hs' : s ∈ D') {N : ℕ}
    (hjet : ∀ k ≤ N, iteratedDerivWithin k H D s = iteratedDerivWithin k H' D' s) :
    ∀ n k, n + k ≤ N →
      iteratedDerivWithin k (ΦDysonOn D H n) D s = iteratedDerivWithin k (ΦDysonOn D' H' n) D' s :=
  PhiOn_jet_locality hD hD' hH hH' hu.isUnit hu'.isUnit hs hs' hjet

/-- **Lemma A.4 (`lem:param`), the corrections depend smoothly on a parameter.** Let `Λ` have
unique differentiability in a finite-dimensional real space and let `(c, s) ↦ H_c(s)` be `C^∞` and
non-aliased on `Λ × [0,1]`. Then `(c, s) ↦ Φ_n[H_c](s)` is `C^∞` on `Λ × [0,1]`. -/
theorem lemma_param {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Λ : Set E} (hΛ : UniqueDiffOn ℝ Λ) {H : E → ℝ → 𝕄}
    (hH : NonAliasedParamFamily Λ H) :
    ∀ n, ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ Φ (H p.1) n p.2) (Λ ×ˢ Icc 0 1) :=
  fun n ↦ (contDiffOn_PhiOn_joint hΛ hH.smooth hH.isUnit n).congr fun p hp ↦
    PhiMagnus_eq_PhiOn_of_isUnit (H p.1) (fun s hs ↦ hH.isUnit (p.1, s) ⟨hp.1, hs⟩) n hp.2

/-- **Lemma A.5 (`lem:cellexp`), a cell is its truncated Dyson series.** Let `A, R ≥ 0`,
`0 ≤ z ≤ ½`, `g_m` continuous with `‖g_m‖ ≤ A` on `[−½, ½]`, and `U` the evolution over `[−½, ½]` of
a continuous generator `u` with `‖u − Σ_{m ≤ K} z^m g_m‖ ≤ R z^{K+1}`. Then
`‖U(½) − Σ_{q ≤ K} z^q [z^q]𝒟_g‖ ≤ c_cell(K, A, R) z^{K+1}` (`cellHubC`, Appendix `app:constants`). -/
theorem lemma_cellexp (K : ℕ) {g : ℕ → ℝ → 𝕄} (hg : ∀ m, Continuous (g m)) {A R : ℝ} (hA0 : 0 ≤ A)
    (hR0 : 0 ≤ R) (hgA : ∀ m, 1 ≤ m → m ≤ K → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖g m τ‖ ≤ A)
    {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 1 / 2) {u : ℝ → 𝕄} (hu : ContinuousOn u (Icc (-1 / 2 : ℝ) (1 / 2)))
    (hrem : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      ‖u τ - ∑ m ∈ Finset.range K, (z ^ (m + 1)) • g (m + 1) τ‖ ≤ R * z ^ (K + 1))
    {U : ℝ → 𝕄} (hUc : ContinuousOn U (Icc (-1 / 2 : ℝ) (1 / 2))) (hU0 : U (-1 / 2) = 1)
    (hU : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt U (-I • (u τ * U τ)) τ) :
    ‖U (1 / 2) - ∑ q ∈ Finset.range (K + 1), (z ^ q) • dysonG g q (1 / 2)‖ ≤
      cellHubC K A R * z ^ (K + 1) :=
  cell_expansion K hg hA0 hR0 hgA hz0 hz hu hrem hUc hU0 hU

/-- The Dyson coefficients `[z^q]𝒟_g` on the cell `[−½, ½]` see only the values of `g_1, …, g_q` there. -/
theorem dysonG_congr_Icc {g g' : ℕ → ℝ → 𝕄} (q : ℕ)
    (hgg : ∀ m, 1 ≤ m → m ≤ q → EqOn (g m) (g' m) (Icc (-1 / 2 : ℝ) (1 / 2))) :
    EqOn (dysonG g q) (dysonG g' q) (Icc (-1 / 2 : ℝ) (1 / 2)) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro τ hτ
    cases q with
    | zero => simp [dysonG_zero]
    | succ q =>
      rw [dysonG, dysonG]
      beta_reduce
      congr 1
      apply intervalIntegral.integral_congr
      intro σ hσ
      have hσ' : σ ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
        rw [uIcc_of_le hτ.1] at hσ
        exact ⟨hσ.1, hσ.2.trans hτ.2⟩
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm' := Finset.mem_range.1 hm
      rw [hgg (m + 1) (by omega) (by omega) hσ',
        ih (q - m) (by omega) (fun n hn1 hn2 ↦ hgg n hn1 (by omega)) hσ']

/-- **Lemma A.5 (`lem:cellexp`) as printed:** `g_1, …, g_K` need only be continuous on the cell
`[−½, ½]` (the paper's hypothesis). Reduced to `lemma_cellexp` by extending each `g_m` continuously
and constantly off the cell (`Set.IccExtend`), which changes neither the hypotheses nor `[z^q]𝒟_g`. -/
theorem lemma_cellexp_on (K : ℕ) {g : ℕ → ℝ → 𝕄}
    (hg : ∀ m, 1 ≤ m → m ≤ K → ContinuousOn (g m) (Icc (-1 / 2 : ℝ) (1 / 2))) {A R : ℝ} (hA0 : 0 ≤ A)
    (hR0 : 0 ≤ R) (hgA : ∀ m, 1 ≤ m → m ≤ K → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖g m τ‖ ≤ A)
    {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 1 / 2) {u : ℝ → 𝕄} (hu : ContinuousOn u (Icc (-1 / 2 : ℝ) (1 / 2)))
    (hrem : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      ‖u τ - ∑ m ∈ Finset.range K, (z ^ (m + 1)) • g (m + 1) τ‖ ≤ R * z ^ (K + 1))
    {U : ℝ → 𝕄} (hUc : ContinuousOn U (Icc (-1 / 2 : ℝ) (1 / 2))) (hU0 : U (-1 / 2) = 1)
    (hU : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt U (-I • (u τ * U τ)) τ) :
    ‖U (1 / 2) - ∑ q ∈ Finset.range (K + 1), (z ^ q) • dysonG g q (1 / 2)‖ ≤
      cellHubC K A R * z ^ (K + 1) := by
  have hab : (-1 / 2 : ℝ) ≤ 1 / 2 := by norm_num
  let e : ℝ → ℝ := fun τ ↦ (projIcc (-1 / 2 : ℝ) (1 / 2) hab τ : ℝ)
  have he : Continuous e := continuous_subtype_val.comp continuous_projIcc
  have heI : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), e τ = τ := fun τ hτ ↦ by
    simp only [e, projIcc_of_mem hab hτ]
  let g' : ℕ → ℝ → 𝕄 := fun m ↦ if 1 ≤ m ∧ m ≤ K then g m ∘ e else 0
  have hg'c : ∀ m, Continuous (g' m) := fun m ↦ by
    by_cases h : 1 ≤ m ∧ m ≤ K
    · simp only [g', if_pos h]
      exact (hg m h.1 h.2).comp_continuous he fun τ ↦ (projIcc _ _ hab τ).2
    · simp only [g', if_neg h]; exact continuous_const
  have hgg : ∀ m, 1 ≤ m → m ≤ K → EqOn (g m) (g' m) (Icc (-1 / 2 : ℝ) (1 / 2)) :=
    fun m h1 h2 τ hτ ↦ by simp only [g', if_pos (And.intro h1 h2), Function.comp_apply, heI τ hτ]
  have hhalf : (1 / 2 : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by norm_num
  have hD : ∀ q ∈ Finset.range (K + 1), (z ^ q) • dysonG g q (1 / 2) = (z ^ q) • dysonG g' q (1 / 2) :=
    fun q hq ↦ by
      rw [dysonG_congr_Icc q (fun m h1 h2 ↦ hgg m h1 (h2.trans (by
        have := Finset.mem_range.1 hq; omega))) hhalf]
  rw [Finset.sum_congr rfl hD]
  refine cell_expansion K hg'c hA0 hR0 (fun m h1 h2 τ hτ ↦ ?_) hz0 hz hu (fun τ hτ ↦ ?_) hUc hU0 hU
  · rw [← hgg m h1 h2 hτ]; exact hgA m h1 h2 τ hτ
  · have : ∑ m ∈ Finset.range K, (z ^ (m + 1)) • g' (m + 1) τ =
        ∑ m ∈ Finset.range K, (z ^ (m + 1)) • g (m + 1) τ :=
      Finset.sum_congr rfl fun m hm ↦ by
        rw [hgg (m + 1) (by omega) (by have := Finset.mem_range.1 hm; omega) hτ]
    rw [this]; exact hrem τ hτ

/-! ## Appendix B -/

/-- **Lemma B.1 (`lem:maj`), majorants.** Let `g = Σ g_n x^n` with `g_n ≥ 0` and radius of
convergence `> w` (here `R > r ≥ ‖[A,·]‖`). Then
`‖∂_{t_1} ⋯ ∂_{t_j} g([A + Σ t_i B_i, ·])Y |_{t=0}‖ ≤ g^{(j)}(r) Π 2‖B_i‖ ‖Y‖`. -/
theorem lemma_maj [NeZero d] {c : ℕ → ℝ} {R : ℝ} (hc : NonnegSeriesRadius c R) (A : 𝕄)
    {j : ℕ} (B : Fin j → 𝕄) (Y : 𝕄) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < R) (hA : ‖adL A‖ ≤ r) :
    ‖iteratedFDeriv ℝ j (fun t : Fin j → ℝ ↦ commutatorSeries c (A + ∑ i, t i • B i) Y) 0
        (fun i ↦ Pi.single i 1)‖ ≤
      iteratedDeriv j (scalarSeries c) r * (∏ i, 2 * ‖B i‖) * ‖Y‖ :=
  lemma_maj_radius hc A B Y hr0 hr hA

/-- **Lemma B.2 (`lem:regbound`), dimension-free correction bounds.** For `n ≥ 1`, `k ≥ 0`,
`0 ≤ w < 2π`, `b ≥ 0` there is `C`, depending only on `n, k, w, b`, such that in every dimension: if
`H ∈ C^{n+k}(D)` is Hermitian of width `≤ w` on the interval `D` (`IntervalWidthFamily`) and
`‖H^{(j)}(s)‖ ≤ b` for `1 ≤ j ≤ n+k` at `s ∈ D`, then `‖Φ_n^{(k)}(s)‖ ≤ C`. -/
theorem lemma_regbound (n k : ℕ) {w b : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero d] (D : Set ℝ) (H : ℝ → Matrix (Fin d) (Fin d) ℂ),
      IntervalWidthFamily (n + k) w D H →
      ∀ s ∈ D, (∀ j, 1 ≤ j → j ≤ n + k → ‖iteratedDerivWithin j H D s‖ ≤ b) →
        ‖iteratedDerivWithin k (ΦDysonOn D H n) D s‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_bound_PhiOn_finite n k w b hw hb
  exact ⟨C, hC, fun d _ D H hH s hs hj ↦ h d D hH.interval H hH.smooth
    (fun x hx ↦ (width_iff_norm_adL (hH.herm x hx) hw0).mp (hH.width x hx)) s hs hj⟩

/-- **Lemma B.3 (`lem:foldreg`), regularity of the fold, first part.** Let `a` be a continuous cut for
the unitary family `W` with free arc `2π − w` (`0 ≤ w < 2π`), and `F` the fold (Hermitian,
`e^{-iF} = W`, spectrum in `[a(s), a(s)+w]`). If `W ∈ C^n[0,1]` then `F ∈ C^n[0,1]`. -/
theorem lemma_foldreg [NeZero d] {n : ℕ} {F W : ℝ → 𝕄} {a : ℝ → ℝ}
    {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) (hF : IsWalkFold W a w F)
    (hW : ContDiffOn ℝ (n : WithTop ℕ∞) W (Icc 0 1)) :
    ContDiffOn ℝ (n : WithTop ℕ∞) F (Icc 0 1) :=
  contDiffOn_log_of_window' hw0 hw hF.cut hW hF.herm hF.steps hF.window

/-- **Lemma B.3 (`lem:foldreg`), regularity of the fold, second part.** In the setting of
`lemma_foldreg` with `W ∈ C^M[0,1]`: if `W^{(j)}(s₀) = 0` for `1 ≤ j ≤ M` then `F^{(j)}(s₀) = 0` for
`1 ≤ j ≤ M`. -/
theorem lemma_foldreg_flat [NeZero d] {M : ℕ} {F W : ℝ → 𝕄} {a : ℝ → ℝ}
    {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) (hF : IsWalkFold W a w F)
    (hW : ContDiffOn ℝ (M : WithTop ℕ∞) W (Icc 0 1))
    {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (hflat : ∀ j, 1 ≤ j → j ≤ M → iteratedDerivWithin j W (Icc 0 1) s₀ = 0) :
    ∀ j, 1 ≤ j → j ≤ M → iteratedDerivWithin j F (Icc 0 1) s₀ = 0 :=
  iteratedDerivWithin_log_of_window_flat hw0 hw hF.cut hW hF.herm hF.steps hF.window hs₀ hflat

/-- **Lemma B.4 (`lem:foldbound`), dimension-free bounds for the fold.** For every `m ≥ 1` there is
`G_m = foldregC m`, continuous on `[0, 2π) × ℝ²`, nonnegative and nondecreasing in each argument, such
that in every dimension: if `H ∈ C^m[0,1]` and `F` is a fold of `H` in windows `[a(s), a(s)+w]`,
then `‖F^{(j)}(s)‖ ≤ G_m(w, ‖H(s)‖, Σ_{i ≤ m} ‖H^{(i)}(s)‖)` for `1 ≤ j ≤ m`. -/
theorem lemma_foldbound (m : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ foldregC m p.1 p.2.1 p.2.2) (Iio (2 * π) ×ˢ univ) ∧
    (∀ w R b, 0 ≤ foldregC m w R b) ∧
    (∀ {w w' R R' b b' : ℝ}, 0 ≤ w → w ≤ w' → w' < 2 * π → R ≤ R' → b ≤ b' →
      foldregC m w R b ≤ foldregC m w' R' b') ∧
    ∀ (d : ℕ) [NeZero d], 1 ≤ m → ∀ (H : ℝ → Matrix (Fin d) (Fin d) ℂ), HermitianFamily H →
      ContDiffOn ℝ m H (Icc 0 1) → ∀ (a : ℝ → ℝ) {w : ℝ}, 0 ≤ w → w < 2 * π →
      ∀ (F : ℝ → Matrix (Fin d) (Fin d) ℂ), IsCutFold H a w F →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, 1 ≤ j → j ≤ m → ‖iteratedDerivWithin j F (Icc 0 1) s‖ ≤
        foldregC m w ‖H s‖ (∑ i ∈ Finset.Icc 1 m, ‖iteratedDerivWithin i H (Icc 0 1) s‖) := by
  refine ⟨(foldreg_iv m).1, (foldreg_iv m).2.1, (foldreg_iv m).2.2.1, ?_⟩
  intro d _ hm H hH hHc a w hw0 hw F hF
  exact (foldreg_iv m).2.2.2 d hm H hH hHc a hF.cut hw0 hw F hF.herm hF.window hF.steps

/-- **Former Lemma B.5 (`lem:osc`; no longer in the paper), oscillatory Duhamel.** In a fixed basis, `Z' = −𝓑Z`, `Z(0) = 1`, `Z`
unitary, with `𝓑_pq = e^{iTΦ_pq} α_pq` (`Φ_pq' = f_pq`), partitions `0 = x_0 ≤ ⋯ ≤ x_M = 1` and good
cells `𝒢_pq` where `|f_pq| ≥ δ_pq`. Then `‖Z(1) − 1‖` is at most the bound of the paper. -/
theorem lemma_osc {T : ℝ} (hT : 0 < T)
    {Φ f f' : Fin d → Fin d → ℝ → ℝ} {α α' : Fin d → Fin d → ℝ → ℂ}
    {δ A : Fin d → Fin d → ℝ} {M : Fin d → Fin d → ℕ} {x : Fin d → Fin d → ℕ → ℝ}
    (good : Fin d → Fin d → Finset ℕ) {Y Z : ℝ → 𝕄}
    (hY : ∀ s ∈ Icc (0:ℝ) 1, Y s = ∑ p, ∑ q,
      if p = q then 0 else (Complex.exp (I * T * Φ p q s) * α p q s) • Matrix.single p q (1:ℂ))
    (hZ : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt Z (-(Y s * Z s)) s) (hZ0 : Z 0 = 1)
    (hZu : ∀ s ∈ Icc (0:ℝ) 1, star (Z s) * Z s = 1)
    (hδ : ∀ p q, p ≠ q → 0 < δ p q)
    (hx0 : ∀ p q, p ≠ q → x p q 0 = 0) (hxM : ∀ p q, p ≠ q → x p q (M p q) = 1)
    (hxm : ∀ p q, p ≠ q → ∀ i < M p q, x p q i ≤ x p q (i + 1))
    (hΦ : ∀ p q, p ≠ q → ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (Φ p q) (f p q s) s)
    (hf : ∀ p q, p ≠ q → ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (f p q) (f' p q s) s)
    (hf'c : ∀ p q, p ≠ q → ContinuousOn (f' p q) (Icc 0 1))
    (hα : ∀ p q, p ≠ q → ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (α p q) (α' p q s) s)
    (hα'c : ∀ p q, p ≠ q → ContinuousOn (α' p q) (Icc 0 1))
    (hfδ : ∀ p q, p ≠ q → ∀ i ∈ good p q, ∀ s ∈ Icc (x p q i) (x p q (i + 1)),
      δ p q ≤ |f p q s|)
    (hαA : ∀ p q, p ≠ q → ∀ s ∈ Icc (0:ℝ) 1, ‖α p q s‖ ≤ A p q) :
    ‖Z 1 - 1‖ ≤ ∑ p, ∑ q, if p = q then 0 else
      ((∑ i ∈ (Finset.range (M p q)).filter (· ∉ good p q),
          ∫ s in x p q i..x p q (i + 1), ‖α p q s‖) +
        (2 * ((Finset.range (M p q)).filter (· ∈ good p q)).card * A p q +
            (∫ s in (0:ℝ)..1, ‖α' p q s‖) + A p q * ∫ s in (0:ℝ)..1, ‖Y s‖) / (T * δ p q) +
        A p q / T * ∑ i ∈ (Finset.range (M p q)).filter (· ∈ good p q),
          ∫ s in x p q i..x p q (i + 1), |f' p q s| / f p q s ^ 2) :=
  lem_osc_unitary hT good hY hZ hZ0 hZu hδ hx0 hxM hxm hΦ hf hf'c hα hα'c hfδ hαA


/-- **Lemma B.5 (`lem:uniform-switching`), uniform switching.** Let `K ≥ 1` and let `H ∈ C^∞[0,1]`
be Hermitian, non-aliased, with flat ends and a band with endpoint projectors `P`, `Q`. There are
`C', T₁` with `‖(1 − Q) U_K(T) P‖ ≤ C' T^{-K}` for every integer `T ≥ T₁` (eq.
`eq:uniform-switching`). The second adiabatic theorem of Jansen–Ruskai–Seiler is a hypothesis. -/
theorem lemma_uniform_switching (hJRS : JRSSecondAdiabatic) (K : ℕ) (hK : 1 ≤ K)
    {H : ℝ → 𝕄} (hNA : NonAliasedFamily H) (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) (hflat : FlatEnds H)
    {a b : ℝ → ℝ} (hband : HasBand H a b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ T₁ : ℕ, ∀ T : ℕ, T₁ ≤ T → ∀ U : ℝ → 𝕄,
      IsEvolutionOf (correctedH H K T) T U →
      ‖(1 - bandProj H a b 1) * U T * bandProj H a b 0‖ ≤ C / (T : ℝ) ^ K :=
  let ⟨C, hC, T₁, h⟩ := cor_dat_continuous_of_isUnit K (jrs_uniform_family hJRS K hK) H hNA.herm
    hNA.isUnit hsm hflat.flat0 hflat.flat1 hband
  ⟨C, hC, T₁, fun T hT U hU ↦ h T hT U ((isEvolutionOf_correctedH_iff hNA K T U).1 hU)⟩

/-! ## Theorem 6.1 (ii): walks with a free arc -/

/-- The unit-step product `e^{-iF((T-1)/T)} ⋯ e^{-iF(0)}` is the ordered product of the samples
`e^{-iF(j/T)}`, `j = 0, …, T - 1` (later factors on the left). -/
theorem stepProduct_eq_orderedProd (F : ℝ → 𝕄) (T : ℕ) :
    stepProduct F T = orderedProd T (fun j : Fin T ↦ evol (F ((j : ℕ) / T)) 1) := by
  have key : ∀ (G : ℕ → 𝕄) (m : ℕ),
      pieceProduct (fun _ ↦ (1 : ℝ)) G m = orderedProd m (fun j : Fin m ↦ evol (G j) 1) := by
    intro G m
    induction m with
    | zero => simp [pieceProduct, orderedProd]
    | succ m ih => simp [pieceProduct, orderedProd, ih]
  exact key (fun j ↦ F (j / T)) T

/-- **Theorem 6.1 (`thm:dat`) (ii), walks with a free arc.** Let `K ≥ 1`, let `W ∈ C^∞[0,1]` with
`W^{(m)}(0) = W^{(m)}(1) = 0` for all `m ≥ 1`, let `c` be a continuous cut with free arc `2π − w > 0`
and `F` its fold: `F(s)` Hermitian, `e^{-iF(s)} = W(s)`, spectrum of `F(s)` in `[c(s), c(s) + w]`
(this forces `W(s)` unitary). If `F` has a band with endpoint projectors `P`, `Q`, there is `C` with
`‖(1 − Q) W((T−1)/T) ⋯ W(1/T) W(0) P‖ ≤ C T^{-K}` for every integer `T ≥ 2`. Proof: the fold is
`C^∞` (Lemma B.3), flat at the ends (Lemma B.3), of width `≤ w < 2π`, hence non-aliased, and its
unit-step product is the walk; apply part (i) to the fold. The second adiabatic theorem of
Jansen–Ruskai–Seiler is a hypothesis. -/
theorem theorem_dat_walk [NeZero d] (hJRS : JRSSecondAdiabatic) {W F : ℝ → 𝕄} {c : ℝ → ℝ} {w : ℝ}
    (hw0 : 0 ≤ w) (hw : w < 2 * π) (hWsm : ContDiffOn ℝ ∞ W (Icc 0 1)) (hWflat : FlatEnds W)
    (hFold : IsWalkFold W c w F) {a b : ℝ → ℝ} (hband : HasBand F a b) (K : ℕ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T →
      ‖(1 - bandProj F a b 1) * orderedProd T (fun j : Fin T ↦ W ((j : ℕ) / T)) *
          bandProj F a b 0‖ ≤ C / (T : ℝ) ^ K := by
  obtain ⟨hc, hF, hFW, hwindow⟩ := hFold
  obtain ⟨hWflat0, hWflat1⟩ := hWflat
  have hFsm : ContDiffOn ℝ ∞ F (Icc 0 1) :=
    contDiffOn_infty.2 fun n ↦ contDiffOn_log_of_window' hw0 hw hc
      (hWsm.of_le (natCast_le_infty n)) hF hFW hwindow
  have hflat : ∀ s₀ ∈ Icc (0 : ℝ) 1, (∀ m, 1 ≤ m → iteratedDerivWithin m W (Icc 0 1) s₀ = 0) →
      ∀ m, 1 ≤ m → iteratedDerivWithin m F (Icc 0 1) s₀ = 0 := fun s₀ hs₀ h m hm ↦
    iteratedDerivWithin_log_of_window_flat (M := m) hw0 hw hc (hWsm.of_le (natCast_le_infty m))
      hF hFW hwindow hs₀ (fun j hj _ ↦ h j hj) m hm le_rfl
  have hWid : Width F w := ⟨hF, fun s hs p q ↦ by
    have hp := hwindow s hs p
    have hq := hwindow s hs q
    rw [abs_le]; constructor <;> linarith [hp.1, hp.2, hq.1, hq.2]⟩
  obtain ⟨C, hC, h⟩ := theorem_dat hJRS (hWid.nonAliasedFamily hw) hFsm
    ⟨hflat 0 (left_mem_Icc.2 zero_le_one) hWflat0, hflat 1 (right_mem_Icc.2 zero_le_one) hWflat1⟩
    hband K hK
  refine ⟨C, hC, fun T hT ↦ ?_⟩
  have hprod : orderedProd T (fun j : Fin T ↦ W ((j : ℕ) / T)) = stepProduct F T := by
    rw [stepProduct_eq_orderedProd]
    congr 1
    funext j
    refine (hFW _ ⟨by positivity, ?_⟩).symm
    rw [div_le_one (by exact_mod_cast (show 0 < T by omega))]
    exact_mod_cast j.isLt.le
  rw [hprod]
  exact h T hT

/-- **Theorem `lz`, selected-fold form with a first-order hypothesis (superseded by `theorem_lz`).** The Landau–Zener
constant at a transversal aliased crossing. Setting: `H = Σ_r λ_r P_r` Hermitian with simple spectrum on `[0, 1]`,
`P_r ∈ C³`, `λ_r ∈ C⁴` (on `ℝ`), `P_r(0) = E_rr`; one aliased crossing `λ_p(s_*) − λ_q(s_*) = 2πk`, `k ≠ 0`,
`s_* ∈ (0, 1)`, transversal (`v = (λ_p − λ_q)'(s_*) ≠ 0`), no other solution on `[0, 1]`, and no other folded gap of
`H̃ = H − 2πk P_p` vanishes on `[0, 1]`. The width of `H̃` enters only through its first-order bound
`FoldFirstOrder H̃ R` (`‖e^{-iH̃(1)/2} Ṽ(T) e^{iH̃(0)/2} − Ũ(T)‖ ≤ R/T`), supplied by
`LZ.foldFirstOrder_of_width` (the earlier paper's Theorem 4.4) when `H̃` has width `< 2π`. With
`L_T = g/(|k|√(2π|v|T))`, `g = |ψ_p^† H' ψ_q|(s_*)` (`ψ_r` the columns of Kato's frame `A`), for every integer `T ≥ 1`
and every evolution `U`: (i) `| |ψ_p(1)^† V(T) ψ_q(0)| − L_T | ≤ C(2 + log T)/T`; (ii) `|ψ_a(1)^† U(T) ψ_b(0)| ≤
C(2 + log T)/T` for `a ≠ b`; (iii) `L_T − ‖V(T) − e^{iθ}U(T)‖ ≤ C(2 + log T)/T` for every `θ` and
`‖V(T) − U(T)‖ ≤ L_T + C(2 + log T)/T`, i.e. the second and third displays of Theorem `lz`. The paper's own fold
and the printed `C/T` are `theorem_lz_cut`. -/
theorem theorem_lz_selected [NeZero d] {P : Fin d → ℝ → 𝕄} {H : ℝ → 𝕄} {lam : ℝ → Fin d → ℝ}
    (hPh : ∀ r s, (P r s).IsHermitian) (hPP : ∀ r r' s, P r s * P r' s = if r = r' then P r s else 0)
    (hsum : ∀ s, ∑ r, P r s = 1) (hP : ∀ r, ContDiff ℝ 3 (P r)) (hP0 : ∀ r, P r 0 = single r r 1)
    (hH : ∀ s, H s = ∑ r, ((lam s r : ℝ) : ℂ) • P r s) (hlam : ∀ r, ContDiff ℝ 4 fun s ↦ lam s r)
    (hsimple : ∀ l m, l ≠ m → ∀ s ∈ Icc (0 : ℝ) 1, lam s l ≠ lam s m)
    {p q : Fin d} (hpq : p ≠ q) {k : ℤ} (hk : k ≠ 0) {sₛ : ℝ} (hs0 : 0 < sₛ) (hs1 : sₛ < 1)
    (hcross : lam sₛ p - lam sₛ q = 2 * π * k)
    (hzero : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ sₛ → lam s p - lam s q ≠ 2 * π * k)
    (hv : deriv (fun s ↦ lam s p - lam s q) sₛ ≠ 0)
    (hother : ∀ l m, l ≠ m → ¬(l = p ∧ m = q) → ¬(l = q ∧ m = p) → ∀ s ∈ Icc (0 : ℝ) 1,
      lam s l - LZ.foldShift p k l ≠ lam s m - LZ.foldShift p k m)
    {R : ℝ} (hR : LZ.FoldFirstOrder (fun s ↦ H s - ((2 * π * k : ℝ) : ℂ) • P p s) R) :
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
            C * (2 + Real.log T) / T :=
  LZ.lz_theorem hPh hPP hsum hP hP0 hH hlam hsimple hpq hk hs0 hs1 hcross hzero hv hother hR

/-- **Theorem `lz` (lz.tex `thm:lz`) in the paper's fold, all three displays, with no first-order hypothesis.** The
paper folds with the whole winding vector `n` of its cut: the folded eigenvalues `λ_r − 2πn_r` lie in a window
`[a(s), a(s) + w]`, `w < 2π`. Setting: `H = Σ_r λ_r P_r` with `P_r` Hermitian, orthogonal, summing to `1`, `C³`,
`P_r(0) = E_rr`, `λ_r ∈ C⁴` (on `ℝ`), simple spectrum on `[0, 1]`; the selected pair has `n_p − n_q = k ≠ 0` and
crosses once, transversally: `λ_p(s_*) − λ_q(s_*) = 2πk`, `s_* ∈ (0, 1)`, `v = (λ_p − λ_q)'(s_*) ≠ 0`; every other
folded gap `(λ_l − 2πn_l) − (λ_m − 2πn_m)` is nonzero on `[0, 1]`. With `L_T = g/(|k|√(2π|v|T))`,
`g = |ψ_p^† H' ψ_q|(s_*)` (`ψ_r` the columns of Kato's frame `A`), there is `C` such that for every integer `T ≥ 1`
and every evolution `U`: (i) `| |ψ_p(1)^† V(T) ψ_q(0)| − L_T | ≤ C(2 + log T)/T`; (ii) `|ψ_a(1)^† U(T) ψ_b(0)| ≤
C/T` for `a ≠ b` (the printed "Moreover"); (iii) `L_T − ‖V(T) − e^{iθ}U(T)‖ ≤ C(2 + log T)/T` for every `θ`, and
`‖V(T) − U(T)‖ ≤ L_T + C(2 + log T)/T`: the second and third displays of Theorem `lz`. Not covered: the spectral
data (`P_r ∈ C³`, `λ_r ∈ C⁴` on `ℝ`, `P_r(0) = E_rr`) are assumed, not built from `H ∈ C⁴[0, 1]`. -/
theorem theorem_lz_cut [NeZero d] {P : Fin d → ℝ → 𝕄} {H : ℝ → 𝕄} {lam : ℝ → Fin d → ℝ}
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
          (∀ a b, a ≠ b → ‖(star (A 1) * U T) a b‖ ≤ C / T) ∧
          (∀ θ : ℝ, ‖(star (A sₛ) * deriv H sₛ * A sₛ) p q‖ /
              (|(k : ℝ)| * √(2 * π * |deriv (fun s ↦ lam s p - lam s q) sₛ| * T)) -
            ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) - cexp (θ * I) • U T‖ ≤
            C * (2 + Real.log T) / T) ∧
          ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) - U T‖ ≤
            ‖(star (A sₛ) * deriv H sₛ * A sₛ) p q‖ /
              (|(k : ℝ)| * √(2 * π * |deriv (fun s ↦ lam s p - lam s q) sₛ| * T)) +
            C * (2 + Real.log T) / T :=
  LZ.lz_theorem_cut_sharp hPh hPP hsum hP hP0 hH hlam hsimple n a hw hcut hpq hk hnk hs0 hs1 hcross hzero hv
    hother

/-- **Theorem `lz` (lz.tex `thm:lz`) under hypothesis (LZ) exactly as printed.** `H ∈ C⁴[0, 1]` Hermitian with simple
spectrum on `[0, 1]`; nothing else is assumed about `H`. Lean builds the eigenframe `W` of `H(0)` and the spectral
data `P, λ` (`W P_r(s) W^† = ψ_r(s)ψ_r(s)^†`, `λ_r(s)` the eigenvalues of `H(s)`, on `[0, 1]`) and proves
`LZ.LZHolds H P λ W`: for every cut (`n ∈ ℤ^d`, `λ_r − 2πn_r ∈ [a(s), a(s) + w]`, `w < 2π`) and every selected pair
`p ≠ q` with `n_p − n_q = k ≠ 0` whose folded gap vanishes exactly once, at `s_* ∈ (0, 1)`, transversally
(`v = (λ_p − λ_q)'(s_*) ≠ 0`), every other folded gap being nonzero on `[0, 1]`, there are Kato's frame `A` and `C`
such that for every integer `T ≥ 1` and every evolution `U` of `H(t/T)`, with `ψ_r(s) = W A(s) e_r`,
`g = |ψ_p^† H' ψ_q|(s_*)` and `L_T = g/(|k|√(2π|v|T))`:
`| |ψ_p(1)^† V(T) ψ_q(0)| − L_T | ≤ C(2 + log T)/T`; `L_T − ‖V(T) − e^{iθ}U(T)‖ ≤ C(2 + log T)/T` for every `θ` and
`‖V(T) − U(T)‖ ≤ L_T + C(2 + log T)/T` (so both norm displays and the infimum over `θ`); and
`|ψ_i(1)^† U(T) ψ_j(0)| ≤ C/T` for `i ≠ j` (the "Moreover"). The rate `C(2 + log T)/T` for `T ≥ 1` is the paper's
`C(1 + log T)/T` for `T ≥ 2` after enlarging `C`. This is the paper's `thm:lz`; the conditional selected-fold form is
`theorem_lz_selected` and the spectral-data form `theorem_lz_cut`. -/
theorem theorem_lz [NeZero d] {H : ℝ → 𝕄} (hsm : ContDiffOn ℝ 4 H (Icc 0 1))
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hsimple : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ p q, p ≠ q →
      (hH s hs).eigenvalues p ≠ (hH s hs).eigenvalues q) :
    ∃ (W : 𝕄) (P : Fin d → ℝ → 𝕄) (lam : ℝ → Fin d → ℝ), star W * W = 1 ∧ W * star W = 1 ∧
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ p, W * P p s * star W = eigProj (hH s hs) p ∧
        lam s p = (hH s hs).eigenvalues p) ∧ LZ.LZHolds H P lam W :=
  LZ.lz_theorem_Icc hsm hH hsimple

/-- Alias of `theorem_lz` (its name before 2026-11-19, driver 16 pass 3). -/
theorem theorem_lz_Icc [NeZero d] {H : ℝ → 𝕄} (hsm : ContDiffOn ℝ 4 H (Icc 0 1))
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hsimple : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ p q, p ≠ q →
      (hH s hs).eigenvalues p ≠ (hH s hs).eigenvalues q) :
    ∃ (W : 𝕄) (P : Fin d → ℝ → 𝕄) (lam : ℝ → Fin d → ℝ), star W * W = 1 ∧ W * star W = 1 ∧
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ p, W * P p s * star W = eigProj (hH s hs) p ∧
        lam s p = (hH s hs).eigenvalues p) ∧ LZ.LZHolds H P lam W :=
  theorem_lz hsm hH hsimple

end RoundedClocksExt.Paper
