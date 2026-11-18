/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersSplit
public import UnitaryProducts.Prose.WalkLogLocal
public import UnitaryProducts.PaperProof.LemWalkLog
public import UnitaryProducts.Prose.UnitStepsWalks

/-!
# Regularity of the fold (resonance.tex, Lemma `foldreg` (iv), qualitative)

The earlier paper's Lemma A.2 (`UnitaryProducts.lem_walk_log`, cited) constructs the Hermitian
logarithm of a `C²` unitary walk with spectrum in a moving window, proves its uniqueness and its `C²`
regularity, through the local representative `μ + i ∫₀¹ (V - 1)(1 + u(V - 1))⁻¹ du` of the
principal logarithm (`exists_local_walkLogIntegral_contDiffOn`). Here:

* `contDiffAt_walkLogIntegral`: the principal-logarithm integral `walkLogIntegral` is `C^∞` near
  every matrix whose chords `1 + u(V - 1)`, `u ∈ [0,1]`, are invertible (bump-function cutoff and the
  parametric-integral lemma of this project).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter Metric
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The principal-logarithm integral of the earlier paper is `C^∞` near every matrix whose chords
`1 + u(V - 1)`, `u ∈ [0, 1]`, are invertible. -/
theorem contDiffAt_walkLogIntegral {V0 : 𝕄}
    (hV0 : ∀ u ∈ Icc (0 : ℝ) 1, IsUnit (1 + u • (V0 - 1))) :
    ContDiffAt ℝ ∞ (walkLogIntegral (d := d)) V0 := by
  set O : Set (𝕄 × ℝ) := {p | IsUnit (1 + p.2 • (p.1 - 1))} with hOdef
  have hlin : Continuous (fun p : 𝕄 × ℝ ↦ 1 + p.2 • (p.1 - 1)) :=
    continuous_const.add (continuous_snd.smul (continuous_fst.sub continuous_const))
  have hO : IsOpen O := Units.isOpen.preimage hlin
  obtain ⟨u, v, hu, hv, hV0u, hIv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := V0))
    isCompact_Icc hO (by
      rintro ⟨V, t⟩ ⟨hV, ht⟩
      rw [mem_singleton_iff] at hV
      subst hV
      exact hV0 t ht)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hu V0 (hV0u rfl)
  obtain ⟨δ, hδ, hthick⟩ := isCompact_Icc.exists_thickening_subset_open hv hIv
  let χ : ContDiffBump V0 := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let ψ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2, 1 / 2 + δ / 2, by norm_num, by linarith⟩
  set φ : 𝕄 × ℝ → 𝕄 := fun p ↦ (p.1 - 1) * Ring.inverse (1 + p.2 • (p.1 - 1)) with hφdef
  set G : 𝕄 × ℝ → 𝕄 := fun p ↦ (χ p.1 * ψ p.2) • φ p with hGdef
  have hχψ : ContDiff ℝ ∞ (fun p : 𝕄 × ℝ ↦ χ p.1 * ψ p.2) :=
    (χ.contDiff.comp contDiff_fst).mul (ψ.contDiff.comp contDiff_snd)
  have hG : ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨V, t⟩
    by_cases hp : V ∈ u ∧ t ∈ v
    · have hunit : IsUnit (1 + t • (V - 1)) := huv (show (V, t) ∈ u ×ˢ v from ⟨hp.1, hp.2⟩)
      obtain ⟨w, hw⟩ := hunit
      have hinv := contDiffAt_ringInverse (𝕜 := ℝ) (n := ∞) w
      rw [hw] at hinv
      have hlin' : ContDiff ℝ ∞ (fun p : 𝕄 × ℝ ↦ 1 + p.2 • (p.1 - 1)) :=
        contDiff_const.add (contDiff_snd.smul (contDiff_fst.sub contDiff_const))
      have hφ : ContDiffAt ℝ ∞ φ (V, t) :=
        (contDiff_fst.sub contDiff_const).contDiffAt.mul
          (ContDiffAt.comp (g := Ring.inverse) (f := fun p : 𝕄 × ℝ ↦ 1 + p.2 • (p.1 - 1)) (V, t)
            hinv hlin'.contDiffAt)
      exact hχψ.contDiffAt.smul hφ
    · apply (contDiffAt_const (c := (0 : 𝕄))).congr_of_eventuallyEq
      have hcases : V ∉ closedBall V0 (r / 2) ∨ t ∉ closedBall (1 / 2 : ℝ) (1 / 2 + δ / 2) := by
        by_contra h
        push_neg at h
        apply hp
        constructor
        · apply hball
          have := h.1
          rw [mem_closedBall] at this
          rw [mem_ball]
          linarith
        · apply hthick
          have ht := h.2
          rw [mem_closedBall, Real.dist_eq, abs_le] at ht
          rw [Metric.mem_thickening_iff]
          refine ⟨max 0 (min 1 t), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ?_⟩
          rw [Real.dist_eq, abs_lt]
          rcases le_or_gt t 0 with h0 | h0
          · have e : max 0 (min 1 t) = 0 := by rw [min_eq_right (by linarith), max_eq_left h0]
            rw [e]; constructor <;> linarith
          · rcases le_or_gt t 1 with h1 | h1
            · have e : max 0 (min 1 t) = t := by rw [min_eq_right h1, max_eq_right h0.le]
              rw [e]; constructor <;> linarith
            · have e : max 0 (min 1 t) = 1 := by rw [min_eq_left h1.le, max_eq_right zero_le_one]
              rw [e]; constructor <;> linarith
      rcases hcases with h | h
      · filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
          (isClosed_closedBall.isOpen_compl.mem_nhds h)] with p hp'
        have h0 : χ p.1 = 0 := by
          apply Function.notMem_support.mp
          rw [χ.support_eq]
          intro hb
          exact hp' (ball_subset_closedBall hb)
        simp only [hGdef, h0, zero_mul, zero_smul]
      · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
          (isClosed_closedBall.isOpen_compl.mem_nhds h)] with p hp'
        have h0 : ψ p.2 = 0 := by
          apply Function.notMem_support.mp
          rw [ψ.support_eq]
          intro hb
          exact hp' (ball_subset_closedBall hb)
        simp only [hGdef, h0, mul_zero, zero_smul]
  have hI : ContDiff ℝ ∞ (fun V ↦ ∫ t in (0 : ℝ)..1, G (V, t)) := contDiff_parametric_integral hG 0 1
  refine hI.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [closedBall_mem_nhds V0 (by positivity : (0 : ℝ) < r / 4)] with V hV
  unfold walkLogIntegral walkLogResolvent
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  have hχ1 : χ V = 1 := χ.one_of_mem_closedBall hV
  have hψ1 : ψ t = 1 := ψ.one_of_mem_closedBall (by
    rw [mem_closedBall, Real.dist_eq, abs_le]
    show -(1 / 2 : ℝ) ≤ t - 1 / 2 ∧ t - 1 / 2 ≤ 1 / 2
    constructor <;> linarith [ht.1, ht.2])
  simp only [hGdef, hφdef, hχ1, hψ1, mul_one, one_smul]

theorem contDiff_evol_one : ContDiff ℝ ∞ (fun X : 𝕄 ↦ evol X 1) := by
  have hexp : ContDiff ℝ ∞ (NormedSpace.exp : 𝕄 → 𝕄) :=
    (contDiff_iff_contDiffAt.2 fun x ↦
      (NormedSpace.exp_analytic (𝕂 := ℂ) x).contDiffAt).restrict_scalars ℝ
  unfold evol
  exact hexp.comp ((contDiff_id.const_smul (-I)).const_smul (1 : ℝ))

/-- `e^{iμ} e^{-iX} = e^{-i(X - μ)}`. -/
theorem exp_smul_evol_one (X : 𝕄) (μ : ℝ) :
    Complex.exp (I * (μ : ℂ)) • evol X 1 = evol (X - (μ : ℂ) • 1) 1 := by
  letI : NormedAlgebra ℚ 𝕄 := NormedAlgebra.restrictScalars ℚ ℂ 𝕄
  have he : (1 : ℝ) • (-I • (X - (μ : ℂ) • 1)) = (1 : ℝ) • (-I • X) + algebraMap ℂ 𝕄 (I * μ) := by
    rw [Algebra.algebraMap_eq_smul_one, one_smul, one_smul, smul_sub, smul_smul, sub_eq_add_neg,
      ← neg_smul]
    congr 2
    ring
  unfold evol
  rw [he, NormedSpace.exp_add_of_commute (Algebra.commutes _ _).symm,
    ← NormedSpace.algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ, Algebra.algebraMap_eq_smul_one,
    mul_smul_comm, mul_one]

/-- **The local representative of the fold, no regularity.** A Hermitian logarithm `F` of `W` with spectrum in a
continuously moving window `[a(s), a(s) + w]`, `w < 2π`, equals `μ + i log(e^{iμ} W(s))` near each `s₀`
(`μ = a(s₀) + w/2`, the earlier paper's principal-logarithm integral), and the chords of `e^{iμ} W(s₀)` are
invertible. The argument of the earlier paper's `exists_local_walkLogIntegral_contDiffOn` (cited lemmas
`eventually_window_in_principal_turn`, `norm_center_lt_pi_of_open_turn`, `walkLogIntegral_evol`), which uses no
regularity of `W` for this identity. -/
theorem eventually_eq_walkLogIntegral [NeZero d] {F W : ℝ → 𝕄} {a : ℝ → ℝ} {w : ℝ} (hw : w < 2 * π)
    (ha : ContinuousOn a (Icc (0 : ℝ) 1)) (hF : ∀ s ∈ Icc (0 : ℝ) 1, (F s).IsHermitian)
    (he : ∀ s ∈ Icc (0 : ℝ) 1, evol (F s) 1 = W s)
    (hwindow : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) i, (hF s hs).eigenvalues i ∈ Icc (a s) (a s + w))
    {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] s₀, F s = ((a s₀ + w / 2 : ℝ) : ℂ) • (1 : 𝕄) +
      I • walkLogIntegral (Complex.exp (I * ((a s₀ + w / 2 : ℝ) : ℂ)) • W s) := by
  have hev := Prose.eventually_window_in_principal_turn (ha s₀ hs₀) (show 0 < 2 * π - w by linarith)
  simp only [sub_sub_cancel] at hev
  filter_upwards [hev, self_mem_nhdsWithin] with s hs hsI
  set μ : ℝ := a s₀ + w / 2 with hμ
  have hnorm : ‖F s - (μ : ℂ) • 1‖ < π := by
    have hn := Prose.norm_center_lt_pi_of_open_turn (hF s hsI) (α := μ - π) (by
      intro i
      have hh := hs.2 _ (hwindow s hsI i)
      constructor <;> linarith [hh.1, hh.2])
    simpa only [sub_add_cancel] using hn
  have hherm : (F s - (μ : ℂ) • 1).IsHermitian := by
    apply (hF s hsI).sub
    change star ((μ : ℂ) • (1 : 𝕄)) = (μ : ℂ) • 1
    simp only [star_smul, star_one, Complex.star_def, Complex.conj_ofReal]
  have hi := walkLogIntegral_evol hherm hnorm
  rw [Prose.evol_sub_scalar_one, he s hsI] at hi
  rw [hi, smul_smul]
  have hI : I * (-I) = (1 : ℂ) := by simp
  rw [hI, one_smul]
  abel

/-- **Lemma `foldreg` (iv), qualitative, every order `n` (including `n = 1`).** A Hermitian logarithm `F` of a `C^n`
walk `W` with spectrum in a continuously moving window `[a(s), a(s) + w]`, `w < 2π`, is `C^n`: near each point it is
`μ + i log(e^{iμ} W)` (`eventually_eq_walkLogIntegral`), and the principal-logarithm integral is `C^∞` where its chords
are invertible. -/
theorem contDiffOn_log_of_window' [NeZero d] {n : ℕ} {F W : ℝ → 𝕄} {a : ℝ → ℝ}
    {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) (ha : ContinuousOn a (Icc (0 : ℝ) 1))
    (hW : ContDiffOn ℝ (n : WithTop ℕ∞) W (Icc 0 1))
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, (F s).IsHermitian)
    (he : ∀ s ∈ Icc (0 : ℝ) 1, evol (F s) 1 = W s)
    (hwindow : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) i, (hF s hs).eigenvalues i ∈ Icc (a s) (a s + w)) :
    ContDiffOn ℝ (n : WithTop ℕ∞) F (Icc 0 1) := by
  intro s0 hs0
  have hK := eventually_eq_walkLogIntegral hw ha hF he hwindow hs0
  set μ : ℝ := a s0 + w / 2 with hμ
  have hcen : ‖F s0 - (μ : ℂ) • 1‖ ≤ w / 2 :=
    norm_sub_smul_one_le_of_eigenvalues (hF s0 hs0) hw0 (hwindow s0 hs0)
  have hcenH : (F s0 - (μ : ℂ) • 1).IsHermitian :=
    (hF s0 hs0).sub (by simpa using isHermitian_real_smul μ (Matrix.isHermitian_one))
  have hV0 : Complex.exp (I * (μ : ℂ)) • W s0 = evol (F s0 - (μ : ℂ) • 1) 1 := by
    rw [← he s0 hs0, exp_smul_evol_one]
  have hchord : ∀ u ∈ Icc (0 : ℝ) 1,
      IsUnit (1 + u • (Complex.exp (I * (μ : ℂ)) • W s0 - 1)) := by
    intro u hu
    rw [hV0]
    exact Prose.isUnit_walkLogChord_of_centered hcenH (by linarith) hu
  have hlog := contDiffAt_walkLogIntegral hchord
  have hVsm : ContDiffWithinAt ℝ (n : WithTop ℕ∞) (fun s ↦ Complex.exp (I * (μ : ℂ)) • W s)
      (Icc 0 1) s0 := (hW s0 hs0).const_smul _
  have hg : ContDiffWithinAt ℝ (n : WithTop ℕ∞)
      (fun s ↦ (μ : ℂ) • (1 : 𝕄) + I • walkLogIntegral (Complex.exp (I * (μ : ℂ)) • W s))
      (Icc 0 1) s0 :=
    contDiffWithinAt_const.add (((hlog.of_le (natCast_le_infty n)).comp_contDiffWithinAt s0
      hVsm).const_smul I)
  exact hg.congr_of_eventuallyEq hK (hK.self_of_nhdsWithin hs0)

/-- **Lemma `foldreg` (iv), qualitative** (stated in the paper for `n ≥ 2`; the bound `n ≥ 2` is not needed, see
`contDiffOn_log_of_window'`). -/
theorem contDiffOn_log_of_window [NeZero d] {n : ℕ} {F W : ℝ → 𝕄} {a : ℝ → ℝ}
    {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) (ha : ContinuousOn a (Icc (0 : ℝ) 1))
    (hW : ContDiffOn ℝ (n : WithTop ℕ∞) W (Icc 0 1))
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, (F s).IsHermitian)
    (he : ∀ s ∈ Icc (0 : ℝ) 1, evol (F s) 1 = W s)
    (hwindow : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) i, (hF s hs).eigenvalues i ∈ Icc (a s) (a s + w)) :
    ContDiffOn ℝ (n : WithTop ℕ∞) F (Icc 0 1) :=
  contDiffOn_log_of_window' hw0 hw ha hW hF he hwindow

section Commute

attribute [local instance] UnitaryProducts.matrixCStarAlgebra

/-- A Hermitian logarithm `F` of `e^{-iH}` with spectrum in a window of width `w < 2π` is a function of
`e^{-iH}` (the earlier paper's branch, `cfc_argBranch_evol`, cited), hence commutes with `H`. -/
theorem commute_of_evol_eq_window [NeZero d] {F H : 𝕄} (hF : F.IsHermitian) (hH : H.IsHermitian)
    {m w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) (hev : ∀ i, hF.eigenvalues i ∈ Icc m (m + w))
    (he : evol F 1 = evol H 1) : Commute F H := by
  letI : NormedAlgebra ℚ 𝕄 := NormedAlgebra.restrictScalars ℚ ℂ 𝕄
  have hn := norm_sub_smul_one_le_of_eigenvalues hF hw0 hev
  have hcfc := cfc_argBranch_evol (α := -(m + w / 2)) (r := w / 2) (by linarith [Real.pi_pos]) hF
    (by simpa only [neg_neg] using hn)
  rw [← hcfc, he]
  have hc : Commute (evol H 1) H := by
    unfold evol
    exact (((Commute.refl H).smul_left (-I)).smul_left (1 : ℝ)).exp_left
  have hc' : Commute (star (evol H 1)) H := by
    rw [star_evol hH]
    unfold evol
    exact (((Commute.refl H).smul_left (-I)).smul_left (-1 : ℝ)).exp_left
  exact Commute.cfc hc hc' _

end Commute

/-- **Lemma `foldreg` (i), the integer shift.** If `F` is a Hermitian logarithm of `e^{-iH}` with
spectrum in a window of width `w < 2π`, then `H = F + 2πQ` with `Q` Hermitian, commuting with `F`,
`e^{2πiQ} = 1` (integer spectrum). -/
theorem fold_decomp [NeZero d] {F H : 𝕄} (hF : F.IsHermitian) (hH : H.IsHermitian)
    {m w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) (hev : ∀ i, hF.eigenvalues i ∈ Icc m (m + w))
    (he : evol F 1 = evol H 1) :
    ∃ Q : 𝕄, H = F + ((2 * π : ℝ) : ℂ) • Q ∧ Q.IsHermitian ∧ Commute F Q ∧
      NormedSpace.exp ((2 * π * I : ℂ) • Q) = 1 := by
  letI : NormedAlgebra ℚ 𝕄 := NormedAlgebra.restrictScalars ℚ ℂ 𝕄
  have hFH := commute_of_evol_eq_window hF hH hw0 hw hev he
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  refine ⟨((((2 * π)⁻¹ : ℝ)) : ℂ) • (H - F), ?_, isHermitian_real_smul _ (hH.sub hF),
    (hFH.sub_right (Commute.refl F)).smul_right _, ?_⟩
  · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h2π, Complex.ofReal_one, one_smul]
    abel
  · have hsc : (2 * π * I : ℂ) • ((((2 * π)⁻¹ : ℝ) : ℂ) • (H - F)) = I • H + (-I) • F := by
      rw [smul_smul]
      have : (2 * π * I : ℂ) * (((2 * π)⁻¹ : ℝ) : ℂ) = I := by
        push_cast
        field_simp
      rw [this, smul_sub, sub_eq_add_neg, ← neg_smul]
    have hcomm : Commute (I • H) ((-I) • F) := (hFH.symm.smul_left I).smul_right (-I)
    have eF : NormedSpace.exp ((-I) • F) = NormedSpace.exp ((-I) • H) := by
      have := he
      unfold evol at this
      simpa only [one_smul] using this
    rw [hsc, NormedSpace.exp_add_of_commute hcomm, eF,
      ← NormedSpace.exp_add_of_commute (((Commute.refl H).smul_left I).smul_right (-I)),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]

/-- **Lemma `foldreg` and Theorem `fold` of resonance.tex, from a cut** (qualitative constant). Let
`H ∈ C^{K+1}([0,1])` (`K ≥ 1`) be Hermitian with a cut: a continuous `a` and `0 ≤ w < 2π` such that
the spectrum of `e^{-iH(s)}` lies on the arc `{e^{-iθ} : θ ∈ [a(s), a(s) + w]}`. Then the fold `F`
exists: `F(s)` Hermitian with spectrum in `[a(s), a(s) + w]`, `e^{-iF(s)} = e^{-iH(s)}`, unique with
these properties (`foldreg` (i), from the earlier paper's Lemma A.2, cited); `F ∈ C^{K+1}([0,1])`
(`foldreg` (iv), qualitative); `H = F + 2πQ` with `Q` Hermitian, commuting with `F`, `e^{2πiQ} = 1`
(`foldreg` (i)–(ii)); and there is `C` such that for every `T ≥ 2` and every evolution `Ũ_K` of
`t ↦ F_K(t/T)`, `‖V(T) - e^{-iH(1)/2} Ũ_K(T-1/2) Ũ_K(1/2)⁻¹ e^{-iH(0)/2}‖ ≤ C/T^K` (Theorem `fold`). -/
theorem thm_fold_of_cut [NeZero d] (K : ℕ) (hK : 1 ≤ K) (H : ℝ → 𝕄)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1)) (a : ℝ → ℝ)
    (ha : ContinuousOn a (Icc (0 : ℝ) 1)) {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hcut : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ spectrum ℂ (evol (H s) 1),
      ∃ θ ∈ Icc (a s) (a s + w), z = Complex.exp (-I * (θ : ℂ))) :
    ∃ (F Q : ℝ → 𝕄) (hF : ∀ s ∈ Icc (0 : ℝ) 1, (F s).IsHermitian),
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1) i, (hF s hs).eigenvalues i ∈ Icc (a s) (a s + w)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, evol (F s) 1 = evol (H s) 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ (B : 𝕄) (hB : B.IsHermitian),
        (∀ i, hB.eigenvalues i ∈ Icc (a s) (a s + w)) → evol B 1 = evol (H s) 1 → B = F s) ∧
      ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) F (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, H s = F s + ((2 * π : ℝ) : ℂ) • Q s ∧ (Q s).IsHermitian ∧
        Commute (F s) (Q s) ∧ NormedSpace.exp ((2 * π * I : ℂ) • Q s) = 1) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄,
        IsEvolution (fun t ↦ corrGen F (PhiOn (Icc 0 1) F) K (1 / T) (t / T)) U 0 T →
        ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) -
          evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U (1 / 2))) * evol (H 0) (1 / 2)‖ ≤
            C / T ^ K := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  set W : ℝ → 𝕄 := fun s ↦ evol (H s) 1 with hWdef
  have hWsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) W (Icc 0 1) :=
    (contDiff_evol_one.of_le (natCast_le_infty _)).comp_contDiffOn hsm
  have hW2 : ContDiffOn ℝ 2 W (Icc (0 : ℝ) 1) := hWsm.of_le (by exact_mod_cast (by omega : 2 ≤ K + 1))
  have hunit : (walk W 1).1 := fun s hs ↦ star_evol_mul_self (hH s hs) 1
  obtain ⟨F, hF, hFwe, huniq, -, -⟩ := lem_walk_log a w hw0 hw W ha hunit hcut hW2
  have hFsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) F (Icc 0 1) :=
    contDiffOn_log_of_window hw0 hw ha hWsm hF (fun s hs ↦ (hFwe s hs).2)
      (fun s hs ↦ (hFwe s hs).1)
  have hdec : ∀ s ∈ Icc (0 : ℝ) 1, ∃ Q : 𝕄, H s = F s + ((2 * π : ℝ) : ℂ) • Q ∧ Q.IsHermitian ∧
      Commute (F s) Q ∧ NormedSpace.exp ((2 * π * I : ℂ) • Q) = 1 := fun s hs ↦
    fold_decomp (hF s hs) (hH s hs) hw0 hw ((hFwe s hs).1) ((hFwe s hs).2)
  choose! Q hQ using hdec
  -- a bound on the derivatives of the fold
  obtain ⟨b, hb0, hb⟩ : ∃ b : ℝ, 0 ≤ b ∧ ∀ j, 1 ≤ j → j ≤ K + 1 → ∀ y ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin j F (Icc 0 1) y‖ ≤ b := by
    have hex : ∀ j : ℕ, ∃ C : ℝ, ∀ y ∈ Icc (0 : ℝ) 1, j ≤ K + 1 →
        ‖iteratedDerivWithin j F (Icc 0 1) y‖ ≤ C := by
      intro j
      by_cases hj : j ≤ K + 1
      · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (hFsm.continuousOn_iteratedDerivWithin (natCast_le_natCast hj) hD)
        exact ⟨C, fun y hy _ ↦ hC y hy⟩
      · exact ⟨0, fun y _ h ↦ absurd h hj⟩
    choose C hC using hex
    refine ⟨∑ j ∈ Finset.range (K + 2), |C j|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _,
      fun j _ hj2 y hy ↦ (hC j y hy hj2).trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun j ↦ |C j|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_range.mpr (by omega))))⟩
  have hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q,
      |(hF s hs).eigenvalues p - (hF s hs).eigenvalues q| ≤ w := by
    intro s hs p q
    have hp := (hFwe s hs).1 p
    have hq := (hFwe s hs).1 q
    rw [abs_le]
    constructor <;> linarith [hp.1, hp.2, hq.1, hq.2]
  obtain ⟨C, hC0, hC⟩ := fold_global_dimfree K hw hw0 hb0
  refine ⟨F, Q, hF, fun s hs ↦ (hFwe s hs).1, fun s hs ↦ (hFwe s hs).2, huniq, hFsm,
    fun s hs ↦ hQ s hs, C, hC0, fun T hT U hU ↦ ?_⟩
  exact hC d H F Q hF hwidth hFsm hb (fun s hs ↦ (hQ s hs).1) (fun s hs ↦ (hQ s hs).2.1)
    (fun s hs ↦ (hQ s hs).2.2.1) (fun s hs ↦ (hQ s hs).2.2.2) T hT U hU

/-- **Lemma `foldreg` (iii).** Along a continuous cut with free arc `f = 2π - w`, each `s₀` has a
neighbourhood on which the fold `F(s)` has its spectrum in the fixed turn
`(a(s₀) - f/2, a(s₀) + 2π - f/2)` and is the unique Hermitian logarithm of `e^{-iH(s)}` with spectrum
there (uniqueness in an open turn: the earlier paper's `eq_of_evol_eq_open_turn`, cited); i.e. `F(s)`
is obtained from `H(s)` by moving every eigenvalue, by a multiple of `2π`, into that fixed turn. -/
theorem foldreg_iii [NeZero d] (a : ℝ → ℝ) (ha : ContinuousOn a (Icc (0 : ℝ) 1)) {w : ℝ}
    (hw : w < 2 * π) (H F : ℝ → 𝕄) (hF : ∀ s ∈ Icc (0 : ℝ) 1, (F s).IsHermitian)
    (hwin : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) i, (hF s hs).eigenvalues i ∈ Icc (a s) (a s + w))
    (he : ∀ s ∈ Icc (0 : ℝ) 1, evol (F s) 1 = evol (H s) 1) {s0 : ℝ} (hs0 : s0 ∈ Icc (0 : ℝ) 1) :
    ∃ ε > 0, ∀ s (hs : s ∈ Icc (0 : ℝ) 1), |s - s0| < ε →
      (∀ i, (hF s hs).eigenvalues i ∈
        Ioo (a s0 - (2 * π - w) / 2) (a s0 + 2 * π - (2 * π - w) / 2)) ∧
      ∀ (B : 𝕄) (hB : B.IsHermitian),
        (∀ i, hB.eigenvalues i ∈ Ioo (a s0 - (2 * π - w) / 2) (a s0 + 2 * π - (2 * π - w) / 2)) →
        evol B 1 = evol (H s) 1 → B = F s := by
  have hf : 0 < 2 * π - w := by linarith
  obtain ⟨ε, hε, hcont⟩ := Metric.continuousWithinAt_iff.mp (ha s0 hs0) ((2 * π - w) / 4)
    (by positivity)
  refine ⟨ε, hε, fun s hs hss ↦ ?_⟩
  have hda : |a s - a s0| < (2 * π - w) / 4 := by
    have := hcont hs (by rwa [Real.dist_eq])
    rwa [Real.dist_eq] at this
  rw [abs_lt] at hda
  have hev : ∀ i, (hF s hs).eigenvalues i ∈
      Ioo (a s0 - (2 * π - w) / 2) (a s0 + 2 * π - (2 * π - w) / 2) := by
    intro i
    have h := hwin s hs i
    constructor <;> linarith [h.1, h.2, hda.1, hda.2]
  refine ⟨hev, fun B hB hBev hBe ↦ ?_⟩
  have e : a s0 - (2 * π - w) / 2 + 2 * π = a s0 + 2 * π - (2 * π - w) / 2 := by ring
  exact Prose.eq_of_evol_eq_open_turn hB (hF s hs) (α := a s0 - (2 * π - w) / 2)
    (by rwa [e]) (by rwa [e]) (hBe.trans (he s hs).symm)

end RoundedClocksExt
