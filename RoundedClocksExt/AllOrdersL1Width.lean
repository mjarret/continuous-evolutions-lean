/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersL1Limsup

/-!
# Theorem `L1`, the limsup clause with the pointwise integrand (resonance.tex)

`thm_L1_limsup` takes the limits `W∞, B∞` of the localized bounds as hypotheses. Here they are identified with the
integrand of resonance.tex: `width H(s)` (`hermWidth`, the eigenvalue spread) and `max_{1 ≤ m ≤ K+1} ‖H^{(m)}(s)‖`
(`derivMax`).

* `hermWidth A = max_{p,q} |λ_p − λ_q|` for Hermitian `A`; `hermWidth_weyl`: `width B ≤ width A + 2‖A − B‖`, by the
  library's Weyl inequality `UnitaryProducts.abs_eigenvalues_sub_le`.
* `modulusOn f δ`: the modulus of continuity of `f` on `[0, 1]`; it tends to `0` along `δ = 1/T`, by Heine–Cantor.
* **`thm_L1_limsup_width`**: for every `ε > 0` and all large `T`,
  `T^K ‖∏ e^{-iH(j/T)} − Ũ_K(T−1/2) Ũ_K(1/2)⁻¹‖ ≤ ∫₀¹ C_K(width H(s), max_m ‖H^{(m)}(s)‖) ds + ε`.
  The localized bounds are `W_T(s) = min(width H(s) + 2 ω_H(1/T), w)` and `B_T(s) = max_m ‖H^{(m)}(s)‖ + ω_B(1/T)`.
  They are continuous on `[0, 1]`, so `C_K(W_T, B_T)` is measurable: `locConstU` factors through the `ℕ`-valued
  `widthIdxU` and `⌊·⌋₊`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff Interval
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The width (eigenvalue spread) `max_{p,q} |λ_p − λ_q|` of a Hermitian matrix; `0` if `A` is not Hermitian. -/
def hermWidth (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  if h : A.IsHermitian then ⨆ p, ⨆ q, |h.eigenvalues p - h.eigenvalues q| else 0

theorem le_hermWidth {A : 𝕄} (h : A.IsHermitian) (p q : Fin d) :
    |h.eigenvalues p - h.eigenvalues q| ≤ hermWidth A := by
  rw [hermWidth, dif_pos h]
  exact le_ciSup_of_le (Finite.bddAbove_range _) p
    (le_ciSup (f := fun q ↦ |h.eigenvalues p - h.eigenvalues q|) (Finite.bddAbove_range _) q)

theorem hermWidth_le [NeZero d] {A : 𝕄} (h : A.IsHermitian) {c : ℝ}
    (hc : ∀ p q, |h.eigenvalues p - h.eigenvalues q| ≤ c) : hermWidth A ≤ c := by
  rw [hermWidth, dif_pos h]
  exact ciSup_le fun p ↦ ciSup_le fun q ↦ hc p q

theorem hermWidth_nonneg [NeZero d] {A : 𝕄} (h : A.IsHermitian) : 0 ≤ hermWidth A :=
  (abs_nonneg _).trans (le_hermWidth h 0 0)

/-- **Weyl for the width**: `width B ≤ width A + 2‖A − B‖`. -/
theorem hermWidth_weyl [NeZero d] {A B : 𝕄} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hermWidth B ≤ hermWidth A + 2 * ‖A - B‖ := by
  refine hermWidth_le hB fun p q ↦ ?_
  have hp := abs_eigenvalues_sub_le hA hB p
  have hq := abs_eigenvalues_sub_le hA hB q
  have hpq := le_hermWidth hA p q
  rw [abs_le] at hp hq hpq ⊢
  constructor <;> linarith [hp.1, hp.2, hq.1, hq.2, hpq.1, hpq.2]

/-- The modulus of continuity of `f` on `[0, 1]` at scale `δ`. -/
def modulusOn {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) (δ : ℝ) : ℝ :=
  sSup {r | ∃ y ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, |y - s| ≤ δ ∧ r = ‖f y - f s‖}

section modulus

variable {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}

theorem modulusOn_bdd (hf : ContinuousOn f (Icc 0 1)) (δ : ℝ) :
    BddAbove {r | ∃ y ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, |y - s| ≤ δ ∧ r = ‖f y - f s‖} := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine ⟨2 * M, ?_⟩
  rintro _ ⟨y, hy, s, hs, -, rfl⟩
  linarith [norm_sub_le (f y) (f s), hM y hy, hM s hs]

theorem le_modulusOn (hf : ContinuousOn f (Icc 0 1)) {δ y s : ℝ} (hy : y ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) (h : |y - s| ≤ δ) : ‖f y - f s‖ ≤ modulusOn f δ :=
  le_csSup (modulusOn_bdd hf δ) ⟨y, hy, s, hs, h, rfl⟩

theorem modulusOn_nonneg (hf : ContinuousOn f (Icc 0 1)) {δ : ℝ} (hδ : 0 ≤ δ) : 0 ≤ modulusOn f δ :=
  (norm_nonneg _).trans (le_modulusOn hf (left_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
    (by rw [sub_self, abs_zero]; exact hδ))

theorem modulusOn_le {δ M : ℝ} (hδ : 0 ≤ δ)
    (hM : ∀ y ∈ Icc (0 : ℝ) 1, ‖f y‖ ≤ M) : modulusOn f δ ≤ 2 * M := by
  refine csSup_le ⟨_, 0, left_mem_Icc.mpr zero_le_one, 0, left_mem_Icc.mpr zero_le_one,
    by rw [sub_self, abs_zero]; exact hδ, rfl⟩ ?_
  rintro _ ⟨y, hy, s, hs, -, rfl⟩
  linarith [norm_sub_le (f y) (f s), hM y hy, hM s hs]

/-- **Heine–Cantor**: `ω_f(1/T) → 0`. -/
theorem tendsto_modulusOn (hf : ContinuousOn f (Icc 0 1)) :
    Tendsto (fun T : ℕ ↦ modulusOn f (1 / (T : ℝ))) atTop (𝓝 0) := by
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hu⟩ := (Metric.uniformContinuousOn_iff_le.mp huc) (ε / 2) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N + 1, fun T hT ↦ ?_⟩
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (Nat.succ_pos N).trans_le hT
  have hTδ : 1 / (T : ℝ) ≤ δ := by
    refine le_trans ?_ hN.le
    rw [one_div_le_one_div hTpos (by positivity)]
    exact_mod_cast hT
  have h0 := modulusOn_nonneg hf (δ := 1 / (T : ℝ)) (by positivity)
  have hle : modulusOn f (1 / (T : ℝ)) ≤ ε / 2 := by
    refine csSup_le ⟨_, 0, left_mem_Icc.mpr zero_le_one, 0, left_mem_Icc.mpr zero_le_one,
      by rw [sub_self, abs_zero]; positivity, rfl⟩ ?_
    rintro _ ⟨y, hy, s, hs, hys, rfl⟩
    have := hu y hy s hs (by rw [Real.dist_eq]; exact hys.trans hTδ)
    rwa [dist_eq_norm] at this
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  linarith

end modulus

/-- `max_{1 ≤ m ≤ K+1} ‖H^{(m)}(s)‖`, the derivatives within `[0, 1]`. -/
def derivMax (K : ℕ) (H : ℝ → Matrix (Fin d) (Fin d) ℂ) (s : ℝ) : ℝ :=
  (Finset.Icc 1 (K + 1)).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    fun m ↦ ‖iteratedDerivWithin m H (Icc 0 1) s‖

theorem le_derivMax (K : ℕ) (H : ℝ → 𝕄) (s : ℝ) {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ K + 1) :
    ‖iteratedDerivWithin m H (Icc 0 1) s‖ ≤ derivMax K H s :=
  Finset.le_sup' (fun m ↦ ‖iteratedDerivWithin m H (Icc 0 1) s‖) (Finset.mem_Icc.mpr ⟨h1, h2⟩)

theorem continuousOn_derivMax (K : ℕ) (H : ℝ → 𝕄)
    (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1)) : ContinuousOn (derivMax K H) (Icc 0 1) := by
  unfold derivMax
  refine ContinuousOn.finset_sup'_apply _ fun m hm ↦ ?_
  exact (hsm.continuousOn_iteratedDerivWithin (by exact_mod_cast (Finset.mem_Icc.mp hm).2)
    (uniqueDiffOn_Icc zero_lt_one)).norm

/-- `locConstU K` is measurable: it factors through the `ℕ`-valued `widthIdxU` and `⌊·⌋₊`. -/
theorem measurable_locConstU (K : ℕ) : Measurable fun p : ℝ × ℝ ↦ locConstU K p.1 p.2 := by
  have h0 : Measurable fun p : ℝ × ℝ ↦ 1 / (1 - p.1 / (2 * π)) := by fun_prop
  have h1 : Measurable fun p : ℝ × ℝ ↦ widthIdxU p.1 := h0.nat_floor
  have h2 : Measurable fun p : ℝ × ℝ ↦ ⌊p.2⌋₊ := measurable_snd.nat_floor
  obtain ⟨F, hF⟩ : ∃ F : ℕ × ℕ → ℝ, F = fun nm ↦
      ∑ i ∈ Finset.range (nm.1 + 1), ∑ k ∈ Finset.range (nm.2 + 2), locConst K (widthGrid i) (k : ℝ) := ⟨_, rfl⟩
  have h3 : Measurable F := measurable_of_countable _
  have e : (fun p : ℝ × ℝ ↦ locConstU K p.1 p.2) = F ∘ fun p ↦ (widthIdxU p.1, ⌊p.2⌋₊) := by
    funext p
    rw [hF]
    rfl
  rw [e]
  exact h3.comp (h1.prodMk h2)

/-- **Theorem `L1`, the limsup clause** of resonance.tex with its integrand:
`limsup_T T^K ‖∏_j e^{-iH(j/T)} − Ũ_K(T−1/2) Ũ_K(1/2)⁻¹‖ ≤ ∫₀¹ C_K(width H(s), max_{1≤m≤K+1} ‖H^{(m)}(s)‖) ds`,
in the form `∀ ε > 0, eventually in T, T^K ‖…‖ ≤ ∫ … + ε`, with `C_K = locConstU K`. -/
theorem thm_L1_limsup_width [NeZero d] (K : ℕ) (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ U : ℝ → 𝕄,
      IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T →
      (T : ℝ) ^ K * ‖orderedProd (T - 1) (fun j ↦ evol (H (cellSample T j)) 1) -
          U ((T : ℝ) - 1 / 2) * star (U (1 / 2))‖ ≤
        (∫ s in (0:ℝ)..1, locConstU K (hermWidth (H s)) (derivMax K H s)) + ε := by
  have hHc : ContinuousOn H (Icc 0 1) := hsm.continuousOn
  set g := derivMax K H with hgdef
  have hg : ContinuousOn g (Icc 0 1) := continuousOn_derivMax K H hsm
  set wf : ℝ → ℝ := fun s ↦ hermWidth (H s) with hwfdef
  -- the width is continuous on `[0, 1]` (Weyl)
  have hwf : ContinuousOn wf (Icc 0 1) := by
    rw [Metric.continuousOn_iff]
    intro s hs ε' hε'
    obtain ⟨δ, hδ, hδH⟩ := Metric.continuousOn_iff.mp hHc s hs (ε' / 3) (by linarith)
    refine ⟨δ, hδ, fun y hy hys ↦ ?_⟩
    have hn := hδH y hy hys
    rw [dist_eq_norm] at hn
    have hn' : ‖H s - H y‖ < ε' / 3 := by rwa [norm_sub_rev]
    have e1 := hermWidth_weyl (hH s hs) (hH y hy)
    have e2 := hermWidth_weyl (hH y hy) (hH s hs)
    rw [Real.dist_eq, abs_lt]
    simp only [hwfdef]
    constructor <;> linarith
  have hwf0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ wf s := fun s hs ↦ hermWidth_nonneg (hH s hs)
  have hwfw : ∀ s ∈ Icc (0 : ℝ) 1, wf s ≤ w := fun s hs ↦ hermWidth_le (hH s hs) (hwidth s hs)
  have hg0 : ∀ s, 0 ≤ g s := fun s ↦ (norm_nonneg _).trans (le_derivMax K H s le_rfl (by omega))
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  -- the localized bounds
  set W : ℕ → ℝ → ℝ := fun T s ↦ min (wf s + 2 * modulusOn H (1 / (T : ℝ))) w with hWdef
  set B : ℕ → ℝ → ℝ := fun T s ↦ g s + modulusOn g (1 / (T : ℝ)) with hBdef
  have hωH : ∀ T : ℕ, 0 ≤ modulusOn H (1 / (T : ℝ)) := fun T ↦ modulusOn_nonneg hHc (by positivity)
  have hωg : ∀ T : ℕ, 0 ≤ modulusOn g (1 / (T : ℝ)) := fun T ↦ modulusOn_nonneg hg (by positivity)
  have hgM : ∀ s ∈ Icc (0 : ℝ) 1, g s ≤ Mg := fun s hs ↦ (le_abs_self _).trans (hMg s hs)
  have hWc : ∀ T, ContinuousOn (W T) (Icc 0 1) := fun T ↦ ContinuousOn.inf (hwf.add continuousOn_const) continuousOn_const
  have hBc : ∀ T, ContinuousOn (B T) (Icc 0 1) := fun T ↦ hg.add continuousOn_const
  have hBmax : ∀ T, 2 ≤ T → ∀ s ∈ Icc (0 : ℝ) 1, B T s ≤ 3 * Mg := fun T _ s hs ↦ by
    have := modulusOn_le (f := g) (δ := 1 / (T : ℝ)) (by positivity) hMg
    simp only [hBdef]; linarith [hgM s hs]
  refine thm_L1_limsup K H hH hw hwidth hsm W B wf g hw (fun T _ s _ ↦ min_le_right _ _) hBmax hwf0
    (fun s _ ↦ hg0 s) (fun T _ s hs ↦ le_min (by linarith [hωH T]) (hwfw s hs))
    (fun T _ s _ ↦ by simp only [hBdef]; linarith [hωg T]) ?_ ?_ ?_ ?_ ?_ hε
  · -- `W_T(s) → width H(s)`
    intro s hs
    have h := ((tendsto_const_nhds (x := wf s)).add ((tendsto_modulusOn hHc).const_mul 2)).min
      (tendsto_const_nhds (x := w))
    rwa [mul_zero, add_zero, min_eq_left (hwfw s hs)] at h
  · -- `B_T(s) → max_m ‖H^{(m)}(s)‖`
    intro s _
    have h := (tendsto_const_nhds (x := g s)).add (tendsto_modulusOn hg)
    rwa [add_zero] at h
  · -- `W_T(s)` bounds the width on `I(s)`
    intro T _ s hs y hy hys p q
    refine le_min ?_ (hwidth y hy p q)
    have h1 := le_hermWidth (hH y hy) p q
    have h2 := hermWidth_weyl (hH s hs) (hH y hy)
    have h3 := le_modulusOn hHc hs hy (by rwa [abs_sub_comm] : |s - y| ≤ 1 / (T : ℝ))
    simp only [hwfdef]
    linarith
  · -- `B_T(s)` bounds the derivatives on `I(s)`
    intro T _ s hs y hy hys m h1 h2
    have e1 := le_derivMax K H y h1 h2
    have e2 := le_modulusOn hg hy hs hys
    rw [Real.norm_eq_abs] at e2
    simp only [hBdef]
    linarith [le_abs_self (g y - g s)]
  · -- integrability: `C_K(W_T, B_T)` is measurable and bounded
    intro T hT
    have hmeas : AEStronglyMeasurable (fun s ↦ locConstU K (W T s) (B T s)) (volume.restrict (Ι (0:ℝ) 1)) := by
      rw [uIoc_of_le zero_le_one]
      have hW' := ((hWc T).mono Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
      have hB' := ((hBc T).mono Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
      exact ((measurable_locConstU K).comp_aemeasurable
        (hW'.aemeasurable.prodMk hB'.aemeasurable)).aestronglyMeasurable
    refine (intervalIntegrable_const (c := locConstU K w (3 * Mg))).mono_fun hmeas ?_
    rw [uIoc_of_le zero_le_one]
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
    have hs' : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
    show ‖locConstU K (W T s) (B T s)‖ ≤ ‖locConstU K w (3 * Mg)‖
    rw [Real.norm_of_nonneg (locConstU_nonneg _ _ _), Real.norm_of_nonneg (locConstU_nonneg _ _ _)]
    exact locConstU_mono K (min_le_right _ _) hw (hBmax T hT s hs')

end RoundedClocksExt
