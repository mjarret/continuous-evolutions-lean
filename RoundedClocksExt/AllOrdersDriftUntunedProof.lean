/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDriftUntuned
public import RoundedClocksExt.AllOrdersIntervalAnalytic

/-!
# the untuned expansion (former eq:untuned of samples.tex; in the current proof the corresponding display is eq:duh) and Theorem `thm:drift` (item (11))

`untunedExpansion : DriftHyp H S φ χ w → UntunedExpansion H φ`, the paper's proof: [AO] Theorem `all` (`thm_all`, K = 2)
for the fixed `H_φ` gives `V_φ(T) = U₂(T − ½) U₂(½)⁻¹ + O(T⁻²)`; on the two end half-cells the corrected generator is
`O(T⁻²)` (`‖H_φ(s)‖ ≤ C s²` by Taylor, as `H_φ = H_φ' = 0` at the ends, and `Φ₁ = i[A, H_φ]` inherits the factor), so
`V_φ(T) = U₂(T) + O(T⁻²)` (former eq:clock of samples.tex); the frame step `frame_expansion` with `W(s) = U(Tφ(s))`, `Z(s) = U₂(Ts)` gives the
rest. With `partialProducts` and `driftExpansion_of_partial` this proves **Theorem `thm:drift`** (`tunedClock_drift`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

section Untuned

variable {H : ℝ → Matrix (Fin d) (Fin d) ℂ} {S : SimpleSpectrum H} {φ χ : ℝ → ℝ} {w : ℝ}

theorem DriftHyp.zero (h : DriftHyp H S φ χ w) : DriftHyp H S φ (fun _ ↦ 0) w :=
  { h with chi_smooth := contDiff_const }

/-- `‖H_φ(s)‖ ≤ C s²` and `≤ C (1 − s)²` on `[0, 1]` (Taylor; `H_φ` and `H_φ'` vanish at both ends). -/
theorem Hphi_end_bound (h : DriftHyp H S φ χ w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0 : ℝ) 1, ‖Hphi H φ s‖ ≤ C * s ^ 2 ∧ ‖Hphi H φ s‖ ≤ C * (1 - s) ^ 2 := by
  have hsm := contDiff_Hphi h
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hsm.continuous_iteratedDeriv 2 (by exact_mod_cast natCast_le_infty 2)).continuousOn (s := Icc (0 : ℝ) 1))
  have hC' : ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv (1 + 1) (Hphi H φ) y‖ ≤ max C 0 :=
    fun y hy ↦ (hC y hy).trans (le_max_left _ _)
  have hz : ∀ a, deriv φ a = 0 → deriv (deriv φ) a = 0 → Hphi H φ a = 0 ∧ deriv (Hphi H φ) a = 0 := by
    intro a h1 h2
    refine ⟨Hphi_eq_zero_of_deriv h1, ?_⟩
    rw [deriv_Hphi_eq h, h1, h2]
    simp
  obtain ⟨h00, h01⟩ := hz 0 h.flat.deriv_zero h.flat.deriv2_zero
  obtain ⟨h10, h11⟩ := hz 1 h.flat.deriv_one h.flat.deriv2_one
  refine ⟨max C 0, le_max_right _ _, fun s hs ↦ ⟨?_, ?_⟩⟩
  · have := norm_taylor_remainder_le hsm 1 hC' 0 (left_mem_Icc.mpr zero_le_one) s hs
    simpa [Finset.sum_range_succ, h00, h01, iteratedDeriv_one, sq_abs] using this
  · have := norm_taylor_remainder_le hsm 1 hC' 1 (right_mem_Icc.mpr zero_le_one) s hs
    have e : |s - 1| ^ 2 = (1 - s) ^ 2 := by rw [sq_abs]; ring
    simpa [Finset.sum_range_succ, h10, h11, iteratedDeriv_one, e] using this

theorem corrGen_two (G : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (ε t : ℝ) :
    corrGen G Φ 2 ε t = G t + ε • Φ 1 t + (ε ^ 2) • Φ 2 t := by
  rw [corrGen, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by norm_num), pow_one, add_assoc]

/-- A mean-value bound for a solution of `Z' = −iT G Z` with `‖G‖ ≤ g` on `[a, b] ⊆ [0, 1]`. -/
theorem norm_evol_sub_le_of_gen {Z G : ℝ → 𝕄} {T g a b : ℝ} (hT : 0 ≤ T) (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hZd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Z (-((T : ℂ) * I) • (G s * Z s)) (Icc 0 1) s)
    (hZn : ∀ s ∈ Icc (0 : ℝ) 1, ‖Z s‖ ≤ 1) (hG : ∀ s ∈ Icc a b, ‖G s‖ ≤ g) :
    ‖Z b - Z a‖ ≤ T * g * (b - a) := by
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f := Z) (C := T * g)
    (fun x hx ↦ (hZd x (hsub hx)).mono hsub) (fun x hx ↦ by
      have hx' := hsub (Ico_subset_Icc_self hx)
      rw [norm_smul, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hT, Complex.norm_I, mul_one]
      refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) hT
      calc ‖G x‖ * ‖Z x‖ ≤ g * 1 := mul_le_mul (hG x (Ico_subset_Icc_self hx)) (hZn x hx') (norm_nonneg _)
            ((norm_nonneg _).trans (hG x (Ico_subset_Icc_self hx)))
        _ = g := mul_one g) b (right_mem_Icc.mpr hab)
  exact this

/-- **the untuned expansion (former eq:untuned of samples.tex; in the current proof the corresponding display is eq:duh)** (nontrivial dimension). -/
theorem untunedExpansion_of_neZero [NeZero d] (h : DriftHyp H S φ χ w) : UntunedExpansion H φ := by
  have h0 := h.zero
  obtain ⟨w', hw', hwidth'⟩ := Hphi_width h
  have hHφ := contDiff_Hphi h
  obtain ⟨hΦsm, hΦh, -, -, hglob⟩ :=
    thm_all (Hphi H φ) (fun s _ ↦ isHermitian_Hphi h.herm φ s) hw' hwidth' hHφ.contDiffOn
  obtain ⟨C₁, hC₁0, hC₁⟩ := hglob 2
  have hAcd := frameA_contDiffOn h
  have hAc : ContinuousOn (frameA H φ) (Icc 0 1) := hAcd.continuousOn
  have hA'c : ContinuousOn (derivWithin (frameA H φ) (Icc 0 1)) (Icc 0 1) :=
    hAcd.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hHc : ContinuousOn (Hphi H φ) (Icc 0 1) := hHφ.continuous.continuousOn
  have hPc : ContinuousOn (PhiOn (Icc 0 1) (Hphi H φ) 2) (Icc 0 1) := (hΦsm 2).continuousOn
  have hYc : ContinuousOn (secondGenW H φ (fun _ ↦ 0)) (Icc 0 1) := continuousOn_secondGenW h0
  obtain ⟨a, ha⟩ := isCompact_Icc.exists_bound_of_continuousOn hAc
  obtain ⟨a', ha'⟩ := isCompact_Icc.exists_bound_of_continuousOn hA'c
  obtain ⟨hb, hhb⟩ := isCompact_Icc.exists_bound_of_continuousOn hHc
  obtain ⟨p, hp⟩ := isCompact_Icc.exists_bound_of_continuousOn hPc
  obtain ⟨y, hy⟩ := isCompact_Icc.exists_bound_of_continuousOn hYc
  obtain ⟨Ce, hCe0, hCe⟩ := Hphi_end_bound h
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have a0 : 0 ≤ a := (norm_nonneg _).trans (ha 0 h01)
  have p0 : 0 ≤ p := (norm_nonneg _).trans (hp 0 h01)
  have K0 : 0 ≤ Ce + 2 * a * Ce + p := by positivity
  refine ⟨C₁ + 2 * (Ce + 2 * a * Ce + p) +
    |(a * a' + a ^ 3 * hb + a * p + a ^ 2 * p) + y * (a + a ^ 2 + (a * a' + a ^ 3 * hb + a * p + a ^ 2 * p) + y)|,
    by positivity, ?_⟩
  intro T hT U hU
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  have hT0 : (0 : ℝ) < T := by linarith
  have hT2 : (0 : ℝ) < (T : ℝ) ^ 2 := by positivity
  have hGh : ∀ s ∈ Icc (0 : ℝ) 1, (corrGen (Hphi H φ) (PhiOn (Icc 0 1) (Hphi H φ)) 2 (1 / T) s).IsHermitian :=
    fun s hs ↦ corrGen_isHermitian_on (fun t _ ↦ isHermitian_Hphi h.herm φ t) hΦh 2 _ hs
  have hGc : ContinuousOn (corrGen (Hphi H φ) (PhiOn (Icc 0 1) (Hphi H φ)) 2 (1 / T)) (Icc 0 1) :=
    continuousOn_corrGen hHφ.contDiffOn hΦsm 2 _
  have hmapsT : MapsTo (fun t : ℝ ↦ t / T) (Icc 0 T) (Icc 0 1) := fun t ht ↦
    ⟨div_nonneg ht.1 hT0.le, (div_le_one hT0).mpr ht.2⟩
  obtain ⟨U₂, hU₂, -⟩ := exists_unique_evolution
    (fun t ↦ corrGen (Hphi H φ) (PhiOn (Icc 0 1) (Hphi H φ)) 2 (1 / T) (t / T)) T hT0
    (fun t ht ↦ hGh _ (hmapsT ht))
    (UnitaryProducts.Prose.regulated_of_continuousOn (hGc.comp (continuous_id.div_const _).continuousOn hmapsT))
  have hcl : ‖orderedProd (T - 1) (fun j ↦ evol (Hphi H φ (tickTime T j)) 1) -
      U₂ ((T : ℝ) - 1 / 2) * star (U₂ (1 / 2))‖ ≤ C₁ / (T : ℝ) ^ 2 := (hC₁ T hT U₂ hU₂).1
  have hZd := hasDerivWithinAt_evol_rescale hGh hGc hT0 hU₂
  have hmT : ∀ s ∈ Icc (0 : ℝ) 1, T * s ∈ Icc (0 : ℝ) T := fun s hs ↦
    ⟨mul_nonneg hT0.le hs.1, by nlinarith [hs.2]⟩
  have hZn : ∀ s ∈ Icc (0 : ℝ) 1, ‖U₂ (T * s)‖ ≤ 1 := fun s hs ↦
    norm_le_one_of_star_mul_self (hU₂.2.2.1 _ (hmT s hs))
  -- the corrected generator on the end half-cells
  have hGb : ∀ s ∈ Icc (0 : ℝ) 1, ‖corrGen (Hphi H φ) (PhiOn (Icc 0 1) (Hphi H φ)) 2 (1 / T) s‖ ≤
      (1 + 2 * a) * ‖Hphi H φ s‖ + p / T ^ 2 := by
    intro s hs
    rw [corrGen_two, PhiOn_one_eq_frame h s hs]
    have hc : ‖frameA H φ s * Hphi H φ s - Hphi H φ s * frameA H φ s‖ ≤ 2 * a * ‖Hphi H φ s‖ := by
      refine (norm_sub_le _ _).trans ?_
      have e1 := (norm_mul_le (frameA H φ s) (Hphi H φ s)).trans
        (mul_le_mul_of_nonneg_right (ha s hs) (norm_nonneg _))
      have e2 := (norm_mul_le (Hphi H φ s) (frameA H φ s)).trans
        (mul_le_mul_of_nonneg_left (ha s hs) (norm_nonneg _))
      linarith
    have n1 : ‖(1 / (T : ℝ)) • (I • (frameA H φ s * Hphi H φ s - Hphi H φ s * frameA H φ s))‖ ≤
        2 * a * ‖Hphi H φ s‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_smul, Complex.norm_I, one_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by rw [div_le_one hT0]; exact hT1)).trans hc
    have n2 : ‖(1 / (T : ℝ)) ^ 2 • PhiOn (Icc 0 1) (Hphi H φ) 2 s‖ ≤ p / T ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_pow, one_pow, one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hp s hs) hT2.le
    calc _ ≤ ‖Hphi H φ s‖ + ‖(1 / (T : ℝ)) • (I • (frameA H φ s * Hphi H φ s - Hphi H φ s * frameA H φ s))‖ +
          ‖(1 / (T : ℝ)) ^ 2 • PhiOn (Icc 0 1) (Hphi H φ) 2 s‖ := norm_add₃_le
      _ ≤ ‖Hphi H φ s‖ + 2 * a * ‖Hphi H φ s‖ + p / T ^ 2 := by linarith
      _ = _ := by ring
  have hTh : 1 / (2 * (T : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hsq : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / (2 * T) → Ce * x ^ 2 ≤ Ce / T ^ 2 := by
    intro x hx0 hx
    have : x ^ 2 ≤ 1 / T ^ 2 := by
      calc x ^ 2 ≤ (1 / (2 * T)) ^ 2 := pow_le_pow_left₀ hx0 hx 2
        _ ≤ 1 / T ^ 2 := by
          rw [div_pow, one_pow]
          exact one_div_le_one_div_of_le hT2 (by nlinarith)
    calc Ce * x ^ 2 ≤ Ce * (1 / T ^ 2) := mul_le_mul_of_nonneg_left this hCe0
      _ = Ce / T ^ 2 := by ring
  have hGend : ∀ s ∈ Icc (0 : ℝ) 1, (s ≤ 1 / (2 * T) ∨ 1 - 1 / (2 * T) ≤ s) →
      ‖corrGen (Hphi H φ) (PhiOn (Icc 0 1) (Hphi H φ)) 2 (1 / T) s‖ ≤ (Ce + 2 * a * Ce + p) / T ^ 2 := by
    intro s hs hor
    have hH2 : ‖Hphi H φ s‖ ≤ Ce / T ^ 2 := by
      rcases hor with h1 | h1
      · exact (hCe s hs).1.trans (hsq s hs.1 h1)
      · exact (hCe s hs).2.trans (hsq (1 - s) (by linarith [hs.2]) (by linarith))
    calc _ ≤ (1 + 2 * a) * ‖Hphi H φ s‖ + p / T ^ 2 := hGb s hs
      _ ≤ (1 + 2 * a) * (Ce / T ^ 2) + p / T ^ 2 := by gcongr
      _ = (Ce + 2 * a * Ce + p) / T ^ 2 := by ring
  have hend : ∀ a₁ b₁ : ℝ, 0 ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ 1 → b₁ - a₁ = 1 / (2 * T) →
      (∀ s ∈ Icc a₁ b₁, s ≤ 1 / (2 * T) ∨ 1 - 1 / (2 * T) ≤ s) →
      ‖U₂ (T * b₁) - U₂ (T * a₁)‖ ≤ (Ce + 2 * a * Ce + p) / T ^ 2 := by
    intro a₁ b₁ ha₁ hab hb₁ hlen hor
    have := norm_evol_sub_le_of_gen (Z := fun s ↦ U₂ (T * s)) hT0.le hab ha₁ hb₁ hZd hZn
      (fun s hs ↦ hGend s (Icc_subset_Icc ha₁ hb₁ hs) (hor s hs))
    refine this.trans ?_
    rw [hlen]
    have : (T : ℝ) * ((Ce + 2 * a * Ce + p) / T ^ 2) * (1 / (2 * T)) = (Ce + 2 * a * Ce + p) / T ^ 2 / 2 := by
      field_simp
    rw [this]
    have : 0 ≤ (Ce + 2 * a * Ce + p) / T ^ 2 := by positivity
    linarith
  have e1 : (T : ℝ) * (1 / (2 * T)) = 1 / 2 := by field_simp
  have e2 : (T : ℝ) * (1 - 1 / (2 * T)) = T - 1 / 2 := by field_simp
  have hend0 := hend 0 (1 / (2 * T)) le_rfl (by positivity) hTh (by ring) (fun s hs ↦ Or.inl hs.2)
  have hend1 := hend (1 - 1 / (2 * T)) 1 (by linarith) (by linarith [show 0 ≤ 1 / (2 * (T : ℝ)) by positivity])
    le_rfl (by ring) (fun s hs ↦ Or.inr hs.1)
  rw [e1, mul_zero, hU₂.2.1] at hend0
  rw [e2, mul_one] at hend1
  have hhalf : ‖U₂ ((T : ℝ) - 1 / 2) * star (U₂ (1 / 2)) - U₂ T‖ ≤ 2 * (Ce + 2 * a * Ce + p) / T ^ 2 := by
    have e : U₂ ((T : ℝ) - 1 / 2) * star (U₂ (1 / 2)) - U₂ T =
        U₂ ((T : ℝ) - 1 / 2) * star (U₂ (1 / 2) - 1) - (U₂ T - U₂ ((T : ℝ) - 1 / 2)) := by
      rw [star_sub, star_one, mul_sub, mul_one]; abel
    have hn : ‖U₂ ((T : ℝ) - 1 / 2)‖ ≤ 1 := by
      have := hZn (1 - 1 / (2 * T)) ⟨by linarith, by linarith [show 0 ≤ 1 / (2 * (T : ℝ)) by positivity]⟩
      rwa [e2] at this
    rw [e]
    calc _ ≤ ‖U₂ ((T : ℝ) - 1 / 2) * star (U₂ (1 / 2) - 1)‖ + ‖U₂ T - U₂ ((T : ℝ) - 1 / 2)‖ := norm_sub_le _ _
      _ ≤ ‖star (U₂ (1 / 2) - 1)‖ + ‖U₂ T - U₂ ((T : ℝ) - 1 / 2)‖ := by
          gcongr; exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hn)
      _ ≤ (Ce + 2 * a * Ce + p) / T ^ 2 + (Ce + 2 * a * Ce + p) / T ^ 2 := by
          rw [norm_star]; exact add_le_add hend0 hend1
      _ = _ := by ring
  -- the frame step
  have hZd' : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s ↦ U₂ (T * s))
      (-I • (((T : ℂ) • Hphi H φ s + I • (frameA H φ s * Hphi H φ s - Hphi H φ s * frameA H φ s) +
        (T : ℂ)⁻¹ • PhiOn (Icc 0 1) (Hphi H φ) 2 s) * U₂ (T * s))) s := by
    intro s hs
    refine ((hZd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).congr_deriv ?_
    rw [corrGen_two, PhiOn_one_eq_frame h s (Ioo_subset_Icc_self hs)]
    simp only [← Complex.coe_smul]
    have hTc : (T : ℂ) ≠ 0 := by exact_mod_cast hT0.ne'
    simp only [add_mul, Matrix.smul_mul, smul_add, smul_smul]
    push_cast
    match_scalars <;> field_simp <;> ring_nf
  have hAd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (frameA H φ) (derivWithin (frameA H φ) (Icc 0 1) s) s := by
    intro s hs
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
    exact ((hAcd.differentiableOn one_ne_zero s (Ioo_subset_Icc_self hs)).differentiableAt
      (Icc_mem_nhds hs.1 hs.2)).hasDerivAt
  have hfr := frame_expansion (W := fun s ↦ U (T * φ s)) (Z := fun s ↦ U₂ (T * s)) (A := frameA H φ)
    (A' := derivWithin (frameA H φ) (Icc 0 1)) (H := Hphi H φ) (P := PhiOn (Icc 0 1) (Hphi H φ) 2)
    (Y := secondGenW H φ (fun _ ↦ 0)) hT1 (continuousOn_evol_comp h hT0 hU)
    (fun s hs ↦ (hZd s hs).continuousWithinAt) hAc hA'c hHc hPc hYc
    (fun s hs ↦ hasDerivAt_evol_comp h hT0 hU hs) hZd' hAd (fun s _ ↦ isHermitian_Hphi h.herm φ s)
    (fun s hs ↦ hU.2.2.1 _ (hmT _ (h.flat.mapsTo hs))) (fun s hs ↦ hU₂.2.2.1 _ (hmT s hs))
    (by simp only [h.flat.map_zero, mul_zero]; exact hU.2.1) (by simp only [mul_zero]; exact hU₂.2.1)
    (frameA_eq_zero_of_flat h h.flat.deriv_zero h.flat.deriv2_zero)
    (frameA_eq_zero_of_flat h h.flat.deriv_one h.flat.deriv2_one)
    (fun s _ ↦ by simp only [secondGenW, Complex.ofReal_zero, zero_smul, add_zero]) ha ha' hhb hp hy
  simp only [h.flat.map_one, mul_one] at hfr
  -- assembly
  rw [tunedClock_zero_eq h.herm]
  have hUU : U T * star (U T) = 1 := mul_eq_one_comm.mp (hU.2.2.1 T ⟨hT0.le, le_rfl⟩)
  have hUn : ‖U T‖ ≤ 1 := norm_le_one_of_star_mul_self (hU.2.2.1 T ⟨hT0.le, le_rfl⟩)
  set X := ∫ s in (0 : ℝ)..1, star (U (T * φ s)) * secondGenW H φ (fun _ ↦ 0) s * U (T * φ s) with hX
  have key : orderedProd (T - 1) (fun j ↦ evol (Hphi H φ (tickTime T j)) 1) - U T * (1 - (((1 / (T : ℝ)) : ℝ) : ℂ) • (I • X)) =
      (orderedProd (T - 1) (fun j ↦ evol (Hphi H φ (tickTime T j)) 1) - U₂ ((T : ℝ) - 1 / 2) * star (U₂ (1 / 2))) +
        (U₂ ((T : ℝ) - 1 / 2) * star (U₂ (1 / 2)) - U₂ T) +
        U T * (star (U T) * U₂ T - (1 - (((1 / (T : ℝ)) : ℝ) : ℂ) • (I • X))) := by
    rw [mul_sub (U T) (star (U T) * U₂ T), ← Matrix.mul_assoc, hUU, Matrix.one_mul]; abel
  rw [key]
  refine (norm_add₃_le).trans ?_
  have h3 : ‖U T * (star (U T) * U₂ T - (1 - (((1 / (T : ℝ)) : ℝ) : ℂ) • (I • X)))‖ ≤
      |(a * a' + a ^ 3 * hb + a * p + a ^ 2 * p) + y * (a + a ^ 2 + (a * a' + a ^ 3 * hb + a * p + a ^ 2 * p) + y)| /
        T ^ 2 :=
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hUn)).trans (hfr.trans
      (div_le_div_of_nonneg_right (le_abs_self _) hT2.le))
  calc _ ≤ C₁ / T ^ 2 + 2 * (Ce + 2 * a * Ce + p) / T ^ 2 +
        |(a * a' + a ^ 3 * hb + a * p + a ^ 2 * p) + y * (a + a ^ 2 + (a * a' + a ^ 3 * hb + a * p + a ^ 2 * p) + y)| /
          T ^ 2 := add_le_add (add_le_add hcl hhalf) h3
    _ = _ := by ring

/-- **the untuned expansion (former eq:untuned of samples.tex; in the current proof the corresponding display is eq:duh).** -/
theorem untunedExpansion (h : DriftHyp H S φ χ w) : UntunedExpansion H φ := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have h0 : ∀ M : Matrix (Fin 0) (Fin 0) ℂ, ‖M‖ = 0 := fun M ↦ by rw [Subsingleton.elim M 0, norm_zero]
    exact ⟨0, le_refl _, fun T _ U _ ↦ by simp [h0]⟩
  · haveI : NeZero d := ⟨hd.ne'⟩
    exact untunedExpansion_of_neZero h

/-- **Theorem `thm:drift`** (samples.tex; the draft `tunedClock_drift`, verbatim statement):
`V_{φ,χ}(T) = U(T)(1 − (i/T) Σ_p ω_p P_p(0)) + O(T⁻²)` for every `T ≥ 2` and every evolution `U` of `H(t/T)`. -/
theorem tunedClock_drift (h : DriftHyp H S φ χ w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄,
      IsEvolution (fun t ↦ H (t / T)) U 0 T →
      ‖tunedClock H φ χ T -
          U T * (1 - (((1 / (T : ℝ)) : ℝ) : ℂ) • (I • ∑ p, ((drift H S φ χ p : ℝ) : ℂ) • S.P p 0))‖ ≤
        C / (T : ℝ) ^ 2 :=
  driftExpansion_of_partial h (partialProducts h) (untunedExpansion h)

/-- **Corollary `cor:tune` (i)** (draft statement): `O(T⁻²)` modulo a global phase iff all drift numbers are equal. -/
theorem tuned_phase_iff (h : DriftHyp H S φ χ w) (U : ℕ → ℝ → 𝕄)
    (hU : ∀ T : ℕ, IsEvolution (fun t ↦ H (t / T)) (U T) 0 T) :
    (∃ C : ℝ, ∀ᶠ T : ℕ in atTop, (⨅ θ : ℝ, ‖tunedClock H φ χ T - Complex.exp (((θ : ℝ) : ℂ) * I) • U T T‖) ≤
        C / (T : ℝ) ^ 2) ↔
      ∀ p q, drift H S φ χ p = drift H S φ χ q :=
  tuned_phase_iff_of_expansion (tunedClock_drift h) U hU

/-- **Corollary `cor:tune` (i), exact form** (draft statement): `O(T⁻²)` with no phase iff all drift numbers vanish. -/
theorem tuned_exact_iff (h : DriftHyp H S φ χ w) (U : ℕ → ℝ → 𝕄)
    (hU : ∀ T : ℕ, IsEvolution (fun t ↦ H (t / T)) (U T) 0 T) :
    (∃ C : ℝ, ∀ᶠ T : ℕ in atTop, ‖tunedClock H φ χ T - U T T‖ ≤ C / (T : ℝ) ^ 2) ↔
      ∀ p, drift H S φ χ p = 0 :=
  tuned_exact_iff_of_expansion (tunedClock_drift h) U hU

/-- **Corollary `cor:bulk`** (draft statement): for every endpoint-flat `φ`,
`T · min_θ ‖V_φ(T) − e^{iθ} U(T)‖ → ½ (max b − min b) > 0` unless the family commutes. -/
theorem endpointFlat_bulk_obstruction [NeZero d] {φ : ℝ → ℝ} (h : DriftHyp H S φ (fun _ ↦ 0) w)
    (hnc : ∃ r₁ ∈ Icc (0 : ℝ) 1, ∃ r₂ ∈ Icc (0 : ℝ) 1, H r₁ * H r₂ ≠ H r₂ * H r₁)
    (U : ℕ → ℝ → 𝕄) (hU : ∀ T : ℕ, IsEvolution (fun t ↦ H (t / T)) (U T) 0 T) :
    let b := drift H S φ (fun _ ↦ 0)
    0 < Finset.univ.sup' Finset.univ_nonempty b - Finset.univ.inf' Finset.univ_nonempty b ∧
    Tendsto (fun T : ℕ ↦ (T : ℝ) * ⨅ θ : ℝ,
        ‖tunedClock H φ (fun _ ↦ 0) T - Complex.exp (((θ : ℝ) : ℂ) * I) • U T T‖) atTop
      (𝓝 ((Finset.univ.sup' Finset.univ_nonempty b - Finset.univ.inf' Finset.univ_nonempty b) / 2)) :=
  endpointFlat_bulk_obstruction_of_expansion h hnc (tunedClock_drift h) U hU

/-- Companion of `cor:bulk` without the phase: `T ‖V_φ(T) − U(T)‖ → max_p |b_p| > 0`. -/
theorem endpointFlat_exact_limit [NeZero d] {φ : ℝ → ℝ} (h : DriftHyp H S φ (fun _ ↦ 0) w)
    (hnc : ∃ r₁ ∈ Icc (0 : ℝ) 1, ∃ r₂ ∈ Icc (0 : ℝ) 1, H r₁ * H r₂ ≠ H r₂ * H r₁)
    (U : ℕ → ℝ → 𝕄) (hU : ∀ T : ℕ, IsEvolution (fun t ↦ H (t / T)) (U T) 0 T) :
    let b := drift H S φ (fun _ ↦ 0)
    0 < Finset.univ.sup' Finset.univ_nonempty (fun p ↦ |b p|) ∧
    Tendsto (fun T : ℕ ↦ (T : ℝ) * ‖tunedClock H φ (fun _ ↦ 0) T - U T T‖) atTop
      (𝓝 (Finset.univ.sup' Finset.univ_nonempty (fun p ↦ |b p|))) :=
  endpointFlat_exact_limit_of_expansion h hnc (tunedClock_drift h) U hU

end Untuned

end RoundedClocksExt
