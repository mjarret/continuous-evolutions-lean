/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDriftRiemann
public import RoundedClocksExt.AllOrdersTunedExact

/-!
# Theorem `thm:drift` from the partial-product step and the untuned expansion (former eq:partial, eq:untuned of samples.tex) (item (11))

`driftExpansion_of_partial`: the conclusion `DriftExpansion` of Theorem `thm:drift` follows from the two estimates of the
untuned clock in samples.tex, Section 4, stated here as `PartialProducts` (former eq:partial: `V_φ(T) = U(T) + O(1/T)` and the
partial products with a half step are `U(Tφ(t_l)) + O(1/T)`) and `UntunedExpansion` (former eq:untuned:
`V_φ(T) = U(T)(1 − (i/T)∫₀¹ W⁻¹ Y₀ W) + O(T⁻²)`). The proof is the paper's: the kicks to first order
(`norm_tunedClock_sub_kickSum_le`), the half steps (`kickSum_eq_sum_halfstep`), the partial products replaced by
`U(Tφ(t_l))`, the Riemann sum (`norm_riemann_conj_sub_le`), and the averaging (`integral_conj_secondGen`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- Replacing `V`, `Q_l` by `U`, `W_l` in `Σ_l (V Q_l⁻¹) k_l Q_l` costs at most `n κ (3ε)`. -/
theorem norm_sum_conj_replace_le {V U : 𝕄} {Q W k : ℕ → 𝕄} {n : ℕ} {κ ε : ℝ} (hU : ‖U‖ ≤ 1)
    (hQ : ∀ l < n, ‖Q l‖ ≤ 1) (hW : ∀ l < n, ‖W l‖ ≤ 1) (hVU : ‖V - U‖ ≤ ε) (hQW : ∀ l < n, ‖Q l - W l‖ ≤ ε)
    (hk : ∀ l < n, ‖k l‖ ≤ κ) :
    ‖∑ l ∈ Finset.range n, (V * star (Q l)) * k l * Q l - ∑ l ∈ Finset.range n, (U * star (W l)) * k l * W l‖ ≤
      n * (κ * (3 * ε)) := by
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ l ∈ Finset.range n, ‖(V * star (Q l)) * k l * Q l - (U * star (W l)) * k l * W l‖ ≤
      κ * (3 * ε) := by
    intro l hl
    have hl' := Finset.mem_range.mp hl
    have hκ : 0 ≤ κ := (norm_nonneg _).trans (hk l hl')
    have hε : 0 ≤ ε := (norm_nonneg _).trans hVU
    have e : (V * star (Q l)) * k l * Q l - (U * star (W l)) * k l * W l =
        (V - U) * star (Q l) * k l * Q l + U * star (Q l - W l) * k l * Q l + U * star (W l) * k l * (Q l - W l) := by
      rw [star_sub]; noncomm_ring
    rw [e]
    have hsQ : ‖star (Q l)‖ ≤ 1 := by rw [norm_star]; exact hQ l hl'
    have hsW : ‖star (W l)‖ ≤ 1 := by rw [norm_star]; exact hW l hl'
    have b4 : ∀ A B C D : 𝕄, ‖A * B * C * D‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ * ‖D‖ := fun A B C D ↦
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) (norm_nonneg _))
    have t1 : ‖(V - U) * star (Q l) * k l * Q l‖ ≤ ε * κ := (b4 _ _ _ _).trans (by
      have := mul_le_mul (mul_le_mul (mul_le_mul hVU hsQ (norm_nonneg _) hε) (hk l hl') (norm_nonneg _)
        (by positivity)) (hQ l hl') (norm_nonneg _) (by positivity)
      simpa using this)
    have t2 : ‖U * star (Q l - W l) * k l * Q l‖ ≤ ε * κ := (b4 _ _ _ _).trans (by
      rw [norm_star]
      have := mul_le_mul (mul_le_mul (mul_le_mul hU (hQW l hl') (norm_nonneg _) zero_le_one) (hk l hl')
        (norm_nonneg _) (by positivity)) (hQ l hl') (norm_nonneg _) (by positivity)
      simpa using this)
    have t3 : ‖U * star (W l) * k l * (Q l - W l)‖ ≤ κ * ε := (b4 _ _ _ _).trans (by
      have := mul_le_mul (mul_le_mul (mul_le_mul hU hsW (norm_nonneg _) zero_le_one) (hk l hl')
        (norm_nonneg _) (by positivity)) (hQW l hl') (norm_nonneg _) (by positivity)
      simpa using this)
    calc _ ≤ ‖(V - U) * star (Q l) * k l * Q l‖ + ‖U * star (Q l - W l) * k l * Q l‖ +
          ‖U * star (W l) * k l * (Q l - W l)‖ := norm_add₃_le
      _ ≤ ε * κ + ε * κ + κ * ε := add_le_add (add_le_add t1 t2) t3
      _ = κ * (3 * ε) := by ring
  calc _ ≤ ∑ l ∈ Finset.range n, κ * (3 * ε) := norm_sum_le_of_le _ hterm
    _ = n * (κ * (3 * ε)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

section Reduce

variable {H : ℝ → Matrix (Fin d) (Fin d) ℂ} {S : SimpleSpectrum H} {φ χ : ℝ → ℝ} {w : ℝ}

/-- The partial product `V_φ(l)` with a half step: `e^{-iH_φ(t_l)/2} Π_{j<l} e^{-iH_φ(t_j)}`. -/
def halfPartial (H : ℝ → Matrix (Fin d) (Fin d) ℂ) (φ : ℝ → ℝ) (T : ℕ) (l : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  evol (Hphi H φ (tickTime T l)) (1 / 2) * orderedProd l (fun j : Fin l ↦ evol (Hphi H φ (tickTime T j)) 1)

/-- the partial-product step (former eq:partial of samples.tex; the current proof of thm:drift absorbs it into its kicked-cell step): `V_φ(T) = U(T) + O(1/T)` and `V_φ(l) = U(Tφ(t_l)) + O(1/T)`. -/
def PartialProducts (H : ℝ → Matrix (Fin d) (Fin d) ℂ) (φ : ℝ → ℝ) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → Matrix (Fin d) (Fin d) ℂ, IsEvolution (fun t ↦ H (t / T)) U 0 T →
    ‖tunedClock H φ (fun _ ↦ 0) T - U T‖ ≤ c / T ∧
      ∀ l < T - 1, ‖halfPartial H φ T l - U (T * φ (tickTime T l))‖ ≤ c / T

/-- the untuned expansion (former eq:untuned of samples.tex; in the current proof the corresponding display is eq:duh): `V_φ(T) = U(T)(1 − (i/T) ∫₀¹ W⁻¹ Y₀ W) + O(T⁻²)`, `W(s) = U(Tφ(s))`. -/
def UntunedExpansion (H : ℝ → Matrix (Fin d) (Fin d) ℂ) (φ : ℝ → ℝ) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → Matrix (Fin d) (Fin d) ℂ, IsEvolution (fun t ↦ H (t / T)) U 0 T →
    ‖tunedClock H φ (fun _ ↦ 0) T - U T * (1 - (((1 / (T : ℝ)) : ℝ) : ℂ) • (I • ∫ s in (0 : ℝ)..1,
        star (U (T * φ s)) * secondGenW H φ (fun _ ↦ 0) s * U (T * φ s)))‖ ≤ c / (T : ℝ) ^ 2

theorem hasDerivAt_evol_comp (h : DriftHyp H S φ χ w) {T : ℝ} (hT : 0 < T) {U : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s ↦ U (T * φ s)) (-((T : ℂ) * I) • (Hphi H φ s * U (T * φ s))) s := by
  have hVd := hasDerivWithinAt_evol_rescale (fun s _ ↦ h.herm s) h.smooth.continuous.continuousOn hT hU
  have hmap := h.flat.mapsTo
  have hs' := Ioo_subset_Icc_self hs
  have h1 := (hVd (φ s) (hmap hs')).scomp s
    ((h.flat.smooth.differentiable (by simp) s).hasDerivAt).hasDerivWithinAt hmap
  have h2 := h1.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  convert h2 using 1
  rw [Hphi, ← Complex.coe_smul, smul_smul, Matrix.smul_mul, smul_smul]
  congr 1
  ring

theorem continuousOn_evol_comp (h : DriftHyp H S φ χ w) {T : ℝ} (hT : 0 < T) {U : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T) : ContinuousOn (fun s ↦ U (T * φ s)) (Icc 0 1) := fun s hs ↦
  ((hasDerivWithinAt_evol_rescale (fun s _ ↦ h.herm s) h.smooth.continuous.continuousOn hT hU (φ s)
    (h.flat.mapsTo hs)).continuousWithinAt).comp h.flat.smooth.continuous.continuousWithinAt h.flat.mapsTo

theorem secondGenW_eq_add (s : ℝ) :
    secondGenW H φ χ s = secondGenW H φ (fun _ ↦ 0) s + ((χ s : ℝ) : ℂ) • Hphi H φ s := by
  unfold secondGenW
  simp only [Complex.ofReal_zero, zero_smul, add_zero]

/-- **Theorem `thm:drift` from the partial-product step and the untuned expansion (former eq:partial, eq:untuned of samples.tex).** -/
theorem driftExpansion_of_partial (h : DriftHyp H S φ χ w) (hP : PartialProducts H φ)
    (hUn : UntunedExpansion H φ) : DriftExpansion H S φ χ := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    refine ⟨0, le_rfl, fun T _ U _ ↦ ?_⟩
    rw [show ∀ M : Matrix (Fin 0) (Fin 0) ℂ, ‖M‖ = 0 from fun M ↦ by rw [Subsingleton.elim M 0, norm_zero],
      zero_div]
  haveI : NeZero d := ⟨hd.ne'⟩
  obtain ⟨cP, hcP0, hcP⟩ := hP
  obtain ⟨cU, hcU0, hcU⟩ := hUn
  obtain ⟨CA, hCA0, hCA⟩ := integral_conj_secondGen h
  have hmap := h.flat.mapsTo
  set K : ℝ → Matrix (Fin d) (Fin d) ℂ := fun s ↦ ((χ s : ℝ) : ℂ) • Hphi H φ s with hKdef
  have hKsm : ContDiff ℝ ∞ K := (Complex.ofRealCLM.contDiff.comp h.chi_smooth).smul (contDiff_Hphi h)
  have hKd' : Continuous (deriv K) := (contDiff_infty_iff_deriv.mp hKsm).2.continuous
  obtain ⟨L', hL'⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hKd'.continuousOn
  have hBc : ContinuousOn (fun s ↦ |χ s| * ‖Hphi H φ s‖) (Icc 0 1) :=
    (h.chi_smooth.continuous.abs.mul (contDiff_Hphi h).continuous.norm).continuousOn
  obtain ⟨B', hB'⟩ := isCompact_Icc.exists_bound_of_continuousOn hBc
  set L := max L' 0 with hLdef
  set B := max B' 0 with hBdef
  have hL0 : 0 ≤ L := le_max_right _ _
  have hB0 : 0 ≤ B := le_max_right _ _
  have hB : ∀ s ∈ Icc (0 : ℝ) 1, |χ s| * ‖Hphi H φ s‖ ≤ B := fun s hs ↦ by
    have := hB' s hs
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_max_left _ _))
  refine ⟨2 * B ^ 2 + B * (3 * cP) + L + cU + CA, add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (by positivity) (mul_nonneg hB0 (by linarith))) hL0) hcU0) hCA0, fun T hT U hU ↦ ?_⟩
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by linarith
  set G : ℕ → Matrix (Fin d) (Fin d) ℂ := fun j ↦ Hphi H φ (tickTime T j) with hGdef
  set E : ℕ → Matrix (Fin d) (Fin d) ℂ := fun j ↦ evol (G j) 1 with hEdef
  set hh : ℕ → Matrix (Fin d) (Fin d) ℂ := fun j ↦ evol (G j) (1 / 2) with hhdef
  set kk : ℕ → Matrix (Fin d) (Fin d) ℂ :=
    fun j ↦ (-(((χ (tickTime T j) / (T : ℝ) ^ 2 : ℝ) : ℂ) * I)) • G j with hkkdef
  have hGh : ∀ j, (G j).IsHermitian := fun j ↦ isHermitian_Hphi h.herm φ _
  have hmapsT : ∀ r ∈ Icc (0 : ℝ) 1, (T : ℝ) * r ∈ Icc 0 (T : ℝ) := fun r hr ↦
    ⟨mul_nonneg hTpos.le hr.1, by nlinarith [hr.2]⟩
  have hWu : ∀ s ∈ Icc (0 : ℝ) 1, star (U (T * φ s)) * U (T * φ s) = 1 := fun s hs ↦
    hU.2.2.1 _ (hmapsT _ (hmap hs))
  have hUT : ‖U T‖ ≤ 1 := norm_le_one_of_star_mul_self (hU.2.2.1 _ ⟨hTpos.le, le_rfl⟩)
  -- (1) the kicks
  have E1 : ‖tunedClock H φ χ T - tunedClock H φ (fun _ ↦ 0) T -
      kickSum (T - 1) (fun j : Fin (T - 1) ↦ E j) (fun j : Fin (T - 1) ↦ kk j)‖ ≤
        B ^ 2 / (T : ℝ) ^ 2 + B ^ 2 / (T : ℝ) ^ 3 :=
    norm_tunedClock_sub_kickSum_le h.herm φ χ hB T (by omega)
  have hV0 : tunedClock H φ (fun _ ↦ 0) T = orderedProd (T - 1) (fun j : Fin (T - 1) ↦ E j) :=
    tunedClock_zero_eq h.herm φ T
  -- (2) the half steps
  have hhalf := kickSum_eq_sum_halfstep E hh kk
    (fun j ↦ by simp only [hEdef, hhdef]; rw [← evol_add]; norm_num)
    (fun j ↦ star_evol_mul_self (hGh j) _)
    (fun j ↦ (commute_evol_right ((Commute.refl (G j)).smul_left _) (1 / 2)).eq.symm) (T - 1)
  -- (3) the partial products replaced by `U(Tφ(t_l))`
  obtain ⟨hVU, hQW⟩ := hcP T hT U hU
  have E2 := norm_sum_conj_replace_le (V := orderedProd (T - 1) (fun j : Fin (T - 1) ↦ E j)) (U := U T)
    (Q := fun l ↦ hh l * orderedProd l (fun j : Fin l ↦ E j)) (W := fun l ↦ U (T * φ (tickTime T l))) (k := kk)
    (n := T - 1) (κ := B / (T : ℝ) ^ 2) (ε := cP / T) hUT
    (fun l _ ↦ (norm_mul_le _ _).trans (mul_le_one₀ (norm_evol_le (hGh l) _) (norm_nonneg _)
      (norm_orderedProd_sub_le norm_one_le' l _ _ (fun j ↦ norm_evol_le (hGh j) 1)
        (fun j ↦ norm_evol_le (hGh j) 1)).2.1))
    (fun l hl ↦ norm_le_one_of_star_mul_self (hWu _ (tickTime_mem hl)))
    (by rw [← hV0]; exact hVU) (fun l hl ↦ hQW l hl)
    (fun l hl ↦ by
      have hb := hB _ (tickTime_mem hl)
      rw [hkkdef, norm_smul, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_div, abs_of_pos (pow_pos hTpos 2), div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hb (pow_pos hTpos 2).le)
  -- (4) the kick sum in Riemann form
  have ht : ∀ l : ℕ, tickTime T l = ((l : ℝ) + 1) / T := fun l ↦ by simp only [tickTime]; push_cast; ring
  have hK1 : K 1 = 0 := by
    simp only [hKdef, Hphi, h.flat.deriv_one, Complex.ofReal_zero, zero_smul, smul_zero]
  set F : ℕ → Matrix (Fin d) (Fin d) ℂ := fun l ↦
    star (U (T * φ (((l : ℝ) + 1) / T))) * K (((l : ℝ) + 1) / T) * U (T * φ (((l : ℝ) + 1) / T)) with hFdef
  set R : Matrix (Fin d) (Fin d) ℂ := (1 / (T : ℝ)) • ∑ l ∈ Finset.range T, F l with hRdef
  have hFlast : F (T - 1) = 0 := by
    have hlast : (((T - 1 : ℕ) : ℝ) + 1) / T = 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; field_simp; ring
    simp only [hFdef, hlast, hK1, Matrix.mul_zero, Matrix.zero_mul]
  have hsumF : ∑ l ∈ Finset.range T, F l = ∑ l ∈ Finset.range (T - 1), F l := by
    have hrange : Finset.range T = Finset.range (T - 1 + 1) := by congr 1; omega
    rw [hrange, Finset.sum_range_succ, hFlast, add_zero]
  have hS4 : ∑ l ∈ Finset.range (T - 1), (U T * star (U (T * φ (tickTime T l)))) * kk l *
      U (T * φ (tickTime T l)) = U T * ((((1 / (T : ℝ)) : ℝ) : ℂ) • (I • (-R))) := by
    rw [hRdef, hsumF, Finset.smul_sum, ← Finset.sum_neg_distrib, Finset.smul_sum, Finset.smul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [hkkdef, hGdef, hFdef, hKdef]
    rw [ht l]
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← Complex.coe_smul, smul_neg, Matrix.mul_neg, smul_smul,
      Matrix.mul_assoc]
    push_cast
    module
  -- (5) the Riemann sum
  have hWc := continuousOn_evol_comp h hTpos hU
  have E3 : ‖R - ∫ s in (0 : ℝ)..1, star (U (T * φ s)) * K s * U (T * φ s)‖ ≤ L / T :=
    norm_riemann_conj_sub_le (W := fun s ↦ U (T * φ s)) (G := Hphi H φ) (K := K) (K' := deriv K)
      (T := (T : ℝ)) (L := L) hWc hWu (fun s hs ↦ hasDerivAt_evol_comp h hTpos hU hs)
      (fun s _ ↦ isHermitian_Hphi h.herm φ s) hKsm.continuous.continuousOn
      (fun s _ ↦ (hKsm.differentiable (by simp) s).hasDerivAt)
      (fun s _ ↦ by simp only [hKdef, Matrix.mul_smul, Matrix.smul_mul, sub_self])
      (fun s hs ↦ (hL' s (Ioo_subset_Icc_self hs)).trans (le_max_left _ _)) T (by omega)
  -- (6), (7) the untuned clock and the averaging
  have E4 := hcU T hT U hU
  have E5 := hCA T hTpos U hU
  -- (8) `Y₀ + χ H_φ = Y`
  have h0 : DriftHyp H S φ (fun _ ↦ 0) w := { h with chi_smooth := contDiff_const }
  set I1 := ∫ s in (0 : ℝ)..1, star (U (T * φ s)) * secondGenW H φ (fun _ ↦ 0) s * U (T * φ s) with hI1
  set I2 := ∫ s in (0 : ℝ)..1, star (U (T * φ s)) * K s * U (T * φ s) with hI2
  set IY := ∫ s in (0 : ℝ)..1, star (U (T * φ s)) * secondGen H φ χ s * U (T * φ s) with hIY
  have hsum : I1 + I2 = IY := by
    have hu : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
    have hc1 : ContinuousOn (fun s ↦ star (U (T * φ s)) * secondGenW H φ (fun _ ↦ 0) s * U (T * φ s))
        (Icc 0 1) := (hWc.star.mul (continuousOn_secondGenW h0)).mul hWc
    have hc2 : ContinuousOn (fun s ↦ star (U (T * φ s)) * K s * U (T * φ s)) (Icc 0 1) :=
      (hWc.star.mul hKsm.continuous.continuousOn).mul hWc
    rw [hI1, hI2, ← intervalIntegral.integral_add ((hc1.mono hu.subset).intervalIntegrable)
      ((hc2.mono hu.subset).intervalIntegrable), hIY]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_singleton (1 : ℝ))] with s hs1 hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, lt_of_le_of_ne hs.2 (fun he ↦ hs1 (by simp [he]))⟩
    rw [← secondGenW_eq hs', secondGenW_eq_add (χ := χ) s, Matrix.mul_add, Matrix.add_mul]
  -- (9) assembly
  set c : ℂ := (((1 / (T : ℝ)) : ℝ) : ℂ) with hc
  set Ksum := kickSum (T - 1) (fun j : Fin (T - 1) ↦ E j) (fun j : Fin (T - 1) ↦ kk j) with hKsum
  have E2' : ‖Ksum - U T * (c • (I • (-R)))‖ ≤ ((T - 1 : ℕ) : ℝ) * (B / (T : ℝ) ^ 2 * (3 * (cP / T))) := by
    rw [hhalf, ← hS4]; exact E2
  have hn : ∀ X : Matrix (Fin d) (Fin d) ℂ, ‖U T * (c • (I • X))‖ ≤ ‖X‖ / T := fun X ↦ by
    refine (norm_mul_le _ _).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_I, one_mul, hc, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    calc ‖U T‖ * (1 / (T : ℝ) * ‖X‖) ≤ 1 * (1 / (T : ℝ) * ‖X‖) :=
          mul_le_mul_of_nonneg_right hUT (by positivity)
      _ = ‖X‖ / T := by ring
  have key : tunedClock H φ χ T - U T * (1 - c • (I • ∑ p, ((drift H S φ χ p : ℝ) : ℂ) • S.P p 0)) =
      (tunedClock H φ χ T - tunedClock H φ (fun _ ↦ 0) T - Ksum) + (Ksum - U T * (c • (I • (-R)))) +
        U T * (c • (I • (I2 - R))) + (tunedClock H φ (fun _ ↦ 0) T - U T * (1 - c • (I • I1))) +
        U T * (c • (I • (∑ p, ((drift H S φ χ p : ℝ) : ℂ) • S.P p 0 - IY))) := by
    rw [← hsum]
    simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_neg, smul_sub, smul_add,
      smul_neg]
    abel
  have b1 : B ^ 2 / (T : ℝ) ^ 2 + B ^ 2 / (T : ℝ) ^ 3 ≤ 2 * B ^ 2 / (T : ℝ) ^ 2 := by
    have : B ^ 2 / (T : ℝ) ^ 3 ≤ B ^ 2 / (T : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg B) (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
    rw [show 2 * B ^ 2 / (T : ℝ) ^ 2 = B ^ 2 / (T : ℝ) ^ 2 + B ^ 2 / (T : ℝ) ^ 2 by ring]
    exact add_le_add le_rfl this
  have b2 : ((T - 1 : ℕ) : ℝ) * (B / (T : ℝ) ^ 2 * (3 * (cP / T))) ≤ B * (3 * cP) / (T : ℝ) ^ 2 := by
    have hT1 : ((T - 1 : ℕ) : ℝ) ≤ T := by exact_mod_cast Nat.sub_le T 1
    calc _ ≤ (T : ℝ) * (B / (T : ℝ) ^ 2 * (3 * (cP / T))) :=
          mul_le_mul_of_nonneg_right hT1 (by positivity)
      _ = B * (3 * cP) / (T : ℝ) ^ 2 := by field_simp
  have b3 : ‖U T * (c • (I • (I2 - R)))‖ ≤ L / (T : ℝ) ^ 2 := by
    refine (hn _).trans ?_
    rw [norm_sub_rev]
    calc ‖R - I2‖ / T ≤ (L / T) / T := div_le_div_of_nonneg_right E3 hTpos.le
      _ = L / (T : ℝ) ^ 2 := by ring
  have b5 : ‖U T * (c • (I • (∑ p, ((drift H S φ χ p : ℝ) : ℂ) • S.P p 0 - IY)))‖ ≤ CA / (T : ℝ) ^ 2 := by
    refine (hn _).trans ?_
    rw [norm_sub_rev]
    calc ‖IY - ∑ p, ((drift H S φ χ p : ℝ) : ℂ) • S.P p 0‖ / T ≤ (CA / T) / T :=
          div_le_div_of_nonneg_right E5 hTpos.le
      _ = CA / (T : ℝ) ^ 2 := by ring
  have hgoal : ‖tunedClock H φ χ T - U T * (1 - c • (I • ∑ p, ((drift H S φ χ p : ℝ) : ℂ) • S.P p 0))‖ ≤
      (2 * B ^ 2 + B * (3 * cP) + L + cU + CA) / (T : ℝ) ^ 2 := by
    rw [key]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    refine (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl).trans ?_
    refine (add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl).trans ?_
    have := add_le_add (add_le_add (add_le_add (add_le_add (E1.trans b1) (E2'.trans b2)) b3) E4) b5
    calc _ ≤ 2 * B ^ 2 / (T : ℝ) ^ 2 + B * (3 * cP) / (T : ℝ) ^ 2 + L / (T : ℝ) ^ 2 + cU / (T : ℝ) ^ 2 +
          CA / (T : ℝ) ^ 2 := this
      _ = _ := by ring
  exact hgoal

end Reduce

end RoundedClocksExt
