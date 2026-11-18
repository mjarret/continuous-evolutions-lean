/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.LZMorse
public import RoundedClocksExt.LZEntryBound

/-!
# The phase hypotheses of the stationary-phase lemma from a simple zero (lz.tex, obligation 1)

`norm_integral_stationary_phase_of_contDiff_Icc` (`LZLocal.lean`) and `lz_chirp_fold` ask three things of the phase
`Φ` of the crossing pair on `[0,1]`: `Φ'[c,s] ≠ 0`, `q(s)/v > 0` with `q = Φ[c,·][c,·]`, and the critical-point bound
`c₀ |s − c| ≤ |Φ'(s)|`; for every other pair they ask a gap `Γ ≤ |Φ'|`. Here all of these are derived from the
hypotheses of (LZ): the folded gap `Φ'` vanishes on `[0,1]` only at `c ∈ [0,1]`, transversally (`Φ''(c) ≠ 0`), and the
other folded gaps have no zero on `[0,1]`.

* `dslope_deriv_ne_zero_Icc`: `Φ'[c,s] ≠ 0` on `[0,1]`;
* `dslope_deriv_div_pos_Icc`: `Φ'[c,s] / v > 0` on `[0,1]` (constant sign, intermediate values);
* `morse_quotient_div_pos_Icc`: `q(s) / v > 0` on `[0,1]` (mean value theorem);
* `exists_crit_bound_of_simple_zero`: some `c₀ > 0` with `c₀ |s − c| ≤ |Φ'(s)|` on `[0,1]`;
* `exists_gap_of_ne_zero`: a continuous function without zero on `[0,1]` has `Γ > 0` with `Γ ≤ |φ|` there;
* `stationary_phase_hyps_of_simple_zero`: the three crossing-pair conditions together.
-/

@[expose] public section

open Set

noncomputable section

namespace RoundedClocksExt.LZ

/-- A continuous function without zero on `[0,1]` is bounded away from zero there. -/
theorem exists_gap_of_ne_zero {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1))
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, φ s ≠ 0) : ∃ Γ > 0, ∀ s ∈ Icc (0 : ℝ) 1, Γ ≤ |φ s| := by
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hφ.abs
  exact ⟨|φ s₀|, abs_pos.2 (hne s₀ hs₀), fun s hs => hmin hs⟩

/-- The divided difference of the folded gap at its zero `c` has no zero on `[0,1]`. -/
theorem dslope_deriv_ne_zero_Icc {Φ : ℝ → ℝ} {c : ℝ} (hc : deriv Φ c = 0)
    (hv : deriv (deriv Φ) c ≠ 0) (hz : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ c → deriv Φ s ≠ 0) :
    ∀ s ∈ Icc (0 : ℝ) 1, dslope (deriv Φ) c s ≠ 0 := by
  intro s hs
  by_cases h : s = c
  · subst h; rw [dslope_same]; exact hv
  · rw [dslope_of_ne _ h, slope_def_field, hc, sub_zero]
    exact div_ne_zero (hz s hs h) (sub_ne_zero.2 h)

/-- The divided difference `Φ'[c,·]` has the sign of `v = Φ''(c)` on `[0,1]`. -/
theorem dslope_deriv_div_pos_Icc {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) {c : ℝ}
    (hcI : c ∈ Icc (0 : ℝ) 1) (hc : deriv Φ c = 0) (hv : deriv (deriv Φ) c ≠ 0)
    (hz : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ c → deriv Φ s ≠ 0) :
    ∀ s ∈ Icc (0 : ℝ) 1, 0 < dslope (deriv Φ) c s / deriv (deriv Φ) c := by
  have hd1 : ContDiff ℝ (0 + 1 : ℕ) (deriv Φ) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) Φ from hΦ)).2.2
  have hdC : Continuous (fun u => dslope (deriv Φ) c u / deriv (deriv Φ) c) :=
    (contDiff_dslope (n := 0) hd1 c).continuous.div_const _
  have hne := dslope_deriv_ne_zero_Icc hc hv hz
  intro s hs
  by_contra hle
  push_neg at hle
  have hsub : uIcc s c ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc hs hcI
  have h0 : (0 : ℝ) ∈ uIcc (dslope (deriv Φ) c s / deriv (deriv Φ) c)
      (dslope (deriv Φ) c c / deriv (deriv Φ) c) := by
    rw [dslope_same, div_self hv]; exact mem_uIcc.2 (Or.inl ⟨hle, zero_le_one⟩)
  obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc hdC.continuousOn h0
  exact hne u (hsub hu) ((div_eq_zero_iff.1 hu0).resolve_right hv)

/-- The Morse quotient `q = Φ[c,·][c,·]` has the sign of `v = Φ''(c)` on `[0,1]`. -/
theorem morse_quotient_div_pos_Icc {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) {c : ℝ}
    (hcI : c ∈ Icc (0 : ℝ) 1) (hc : deriv Φ c = 0) (hv : deriv (deriv Φ) c ≠ 0)
    (hz : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ c → deriv Φ s ≠ 0) :
    ∀ s ∈ Icc (0 : ℝ) 1, 0 < dslope (dslope Φ c) c s / deriv (deriv Φ) c := by
  set v := deriv (deriv Φ) c with hvdef
  obtain ⟨-, hfac, hqc⟩ := morse_factor (n := 0) hΦ hc
  have hpos := dslope_deriv_div_pos_Icc hΦ hcI hc hv hz
  have hD : Differentiable ℝ Φ := hΦ.differentiable (by norm_num)
  -- `Φ'(ξ) = (ξ - c) Φ'[c,ξ]`
  have hfactor : ∀ ξ, deriv Φ ξ = (ξ - c) * dslope (deriv Φ) c ξ := fun ξ => by
    have := sub_smul_dslope (deriv Φ) c ξ
    rw [smul_eq_mul, hc, sub_zero] at this; exact this.symm
  intro s hs
  by_cases h : s = c
  · subst h; rw [hqc, ← hvdef, div_right_comm, div_self hv]; norm_num
  have hsc : (s - c) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 h)
  have hq : dslope (dslope Φ c) c s = (Φ s - Φ c) / (s - c) ^ 2 := by
    rw [eq_div_iff hsc]; linarith [hfac s]
  -- `(Φ s - Φ c) / v > 0` by the mean value theorem
  have hkey : 0 < (Φ s - Φ c) / v := by
    rcases lt_or_gt_of_ne h with hlt | hgt
    · obtain ⟨ξ, hξ, hξd⟩ := exists_deriv_eq_slope Φ hlt hD.continuous.continuousOn
        hD.differentiableOn
      have hξI : ξ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1, hξ.1], by linarith [hcI.2, hξ.2]⟩
      have hcs : 0 < c - s := by linarith
      have e : Φ s - Φ c = (c - s) * (c - ξ) * (dslope (deriv Φ) c ξ / v) * v := by
        rw [mul_assoc _ _ v, div_mul_cancel₀ _ hv]
        have := hfactor ξ; rw [hξd, div_eq_iff hcs.ne'] at this; linear_combination -this
      rw [e, mul_div_assoc, div_self hv, mul_one]
      exact mul_pos (mul_pos hcs (by linarith [hξ.2])) (hpos ξ hξI)
    · obtain ⟨ξ, hξ, hξd⟩ := exists_deriv_eq_slope Φ hgt hD.continuous.continuousOn
        hD.differentiableOn
      have hξI : ξ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hcI.1, hξ.1], by linarith [hs.2, hξ.2]⟩
      have hcs : 0 < s - c := by linarith
      have e : Φ s - Φ c = (s - c) * (ξ - c) * (dslope (deriv Φ) c ξ / v) * v := by
        rw [mul_assoc _ _ v, div_mul_cancel₀ _ hv]
        have := hfactor ξ; rw [hξd, div_eq_iff hcs.ne'] at this; linear_combination this
      rw [e, mul_div_assoc, div_self hv, mul_one]
      exact mul_pos (mul_pos hcs (by linarith [hξ.1])) (hpos ξ hξI)
  rw [hq, div_div, mul_comm, ← div_div]
  exact div_pos hkey (by positivity)

/-- Transversal simple zero gives the critical-point bound `c₀ |s − c| ≤ |Φ'(s)|` on `[0,1]`. -/
theorem exists_crit_bound_of_simple_zero {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) {c : ℝ}
    (hc : deriv Φ c = 0) (hv : deriv (deriv Φ) c ≠ 0)
    (hz : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ c → deriv Φ s ≠ 0) :
    ∃ c₀ > 0, ∀ s ∈ Icc (0 : ℝ) 1, c₀ * |s - c| ≤ |deriv Φ s| := by
  have hd1 : ContDiff ℝ (0 + 1 : ℕ) (deriv Φ) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) Φ from hΦ)).2.2
  obtain ⟨c₀, hc₀, hmin⟩ := exists_gap_of_ne_zero
    (contDiff_dslope (n := 0) hd1 c).continuous.continuousOn (dslope_deriv_ne_zero_Icc hc hv hz)
  refine ⟨c₀, hc₀, fun s hs => ?_⟩
  have e : deriv Φ s = (s - c) * dslope (deriv Φ) c s := by
    have := sub_smul_dslope (deriv Φ) c s
    rw [smul_eq_mul, hc, sub_zero] at this; exact this.symm
  rw [e, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (hmin s hs) (abs_nonneg _)

/-- The crossing-pair hypotheses of `norm_integral_stationary_phase_of_contDiff_Icc` and `lz_chirp_fold`,
from (LZ): the folded gap `Φ'` vanishes on `[0,1]` only at `c ∈ [0,1]`, and `v = Φ''(c) ≠ 0`. -/
theorem stationary_phase_hyps_of_simple_zero {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) {c : ℝ}
    (hcI : c ∈ Icc (0 : ℝ) 1) (hc : deriv Φ c = 0) (hv : deriv (deriv Φ) c ≠ 0)
    (hz : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ c → deriv Φ s ≠ 0) :
    (∀ s ∈ Icc (0 : ℝ) 1, 0 < dslope (dslope Φ c) c s / deriv (deriv Φ) c) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, dslope (deriv Φ) c s ≠ 0) ∧
      ∃ c₀ > 0, ∀ s ∈ Icc (0 : ℝ) 1, c₀ * |s - c| ≤ |deriv Φ s| :=
  ⟨morse_quotient_div_pos_Icc hΦ hcI hc hv hz, dslope_deriv_ne_zero_Icc hc hv hz,
    exists_crit_bound_of_simple_zero hΦ hc hv hz⟩

end RoundedClocksExt.LZ
