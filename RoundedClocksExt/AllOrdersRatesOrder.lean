/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersRates

/-!
# Corollary `rates` from the order of the crossing (resonance.tex)

`crossing_of_order`: Taylor at a zero `s₀` of order `ν` of `f = D₀` (`D_k' = D_{k+1}`, `D_k(s₀) = 0` for `k < ν`,
`D_ν(s₀) ≠ 0`, `D_ν` continuous at `s₀`) gives `c|s - s₀|^ν ≤ |f(s)|` and `|f'(s)| ≤ C|s - s₀|^{ν-1}` near `s₀`.
`away_bound`: if `s₀` is the only zero of `f` on `[0, 1]`, then `|f| ≥ η₀ > 0` at distance `≥ ρ` from `s₀`.
`osc_order_rate`: with these, `osc_crossing_rate` gives the pair term `≤ C T^{-(r+1)/(ν+r+1)}` for all large `T`,
from the hypotheses of the corollary (zero of order `ν`, coupling `O(|s - s₀|^r)`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **Taylor at a zero of order `ν`.** -/
theorem crossing_of_order {D : ℕ → ℝ → ℝ} {ν : ℕ} {s0 : ℝ} (hν : 1 ≤ ν)
    (hD : ∀ k < ν, ∀ s, HasDerivAt (D k) (D (k + 1) s) s) (hDc : ContinuousAt (D ν) s0)
    (hz : ∀ k < ν, D k s0 = 0) (hnz : D ν s0 ≠ 0) :
    ∃ ρ > 0, ∃ c > 0, ∃ C ≥ 0, ∀ s ∈ Icc (s0 - ρ) (s0 + ρ),
      c * |s - s0| ^ ν ≤ |D 0 s| ∧ |D 1 s| ≤ C * |s - s0| ^ (ν - 1) := by
  obtain ⟨a, ha⟩ : ∃ a, a = D ν s0 := ⟨_, rfl⟩
  have ha0 : 0 < |a| := abs_pos.mpr (ha ▸ hnz)
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (2 * ν.factorial) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hDc (ε * |a|) (by positivity)
  have hρ : 0 < δ / 2 := by positivity
  have hmemball : ∀ t, |t - s0| ≤ δ / 2 → |D ν t - a| ≤ ε * |a| := by
    intro t ht
    have := hball (x := t) (by rw [Real.dist_eq]; linarith)
    rw [Real.dist_eq, ← ha] at this
    exact this.le
  have key : ∀ j ≤ ν, ∀ s, |s - s0| ≤ δ / 2 →
      |D (ν - j) s - a * (s - s0) ^ j / j.factorial| ≤ ε * |a| * |s - s0| ^ j := by
    intro j
    induction j with
    | zero => intro _ s hs; simpa using hmemball s hs
    | succ j ih =>
      intro hj s hs
      have hk1 : ν - (j + 1) + 1 = ν - j := by omega
      have hkν : ν - (j + 1) < ν := by omega
      obtain ⟨h, hh⟩ : ∃ h : ℝ → ℝ,
          h = fun t ↦ D (ν - (j + 1)) t - a * (t - s0) ^ (j + 1) / ((j + 1).factorial : ℝ) := ⟨_, rfl⟩
      have hderiv : ∀ t, HasDerivAt h (D (ν - j) t - a * (t - s0) ^ j / j.factorial) t := by
        intro t
        have h1 := hD _ hkν t
        rw [hk1] at h1
        have h2 : HasDerivAt (fun t ↦ a * (t - s0) ^ (j + 1) / ((j + 1).factorial : ℝ))
            (a * (t - s0) ^ j / j.factorial) t := by
          have := ((((hasDerivAt_id t).sub_const s0).pow (j + 1)).const_mul a).div_const
            ((j + 1).factorial : ℝ)
          convert this using 1
          rw [Nat.factorial_succ]
          push_cast
          simp only [id, mul_one]
          field_simp
        rw [hh]
        exact h1.sub h2
      have hseg : ∀ t ∈ uIcc s0 s, |t - s0| ≤ |s - s0| := fun t ht ↦ abs_sub_left_of_mem_uIcc ht
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := h) (s := uIcc s0 s)
        (C := ε * |a| * |s - s0| ^ j) (fun t _ ↦ (hderiv t).hasDerivWithinAt)
        (fun t ht ↦ by
          rw [Real.norm_eq_abs]
          refine (ih (by omega) t ((hseg t ht).trans hs)).trans ?_
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hseg t ht) j) (by positivity))
        (convex_uIcc s0 s) left_mem_uIcc right_mem_uIcc
      have hh0 : h s0 = 0 := by simp [hh, hz _ hkν]
      rw [hh0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      calc |D (ν - (j + 1)) s - a * (s - s0) ^ (j + 1) / ((j + 1).factorial : ℝ)| = |h s| := by rw [hh]
        _ ≤ ε * |a| * |s - s0| ^ j * |s - s0| := hmvt
        _ = ε * |a| * |s - s0| ^ (j + 1) := by ring
  refine ⟨δ / 2, hρ, |a| / (2 * ν.factorial), by positivity, |a| / (ν - 1).factorial + ε * |a|,
    by positivity, fun s hs ↦ ?_⟩
  have hs' : |s - s0| ≤ δ / 2 := abs_sub_le_iff.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
  constructor
  · have h0 := key ν le_rfl s hs'
    rw [Nat.sub_self] at h0
    have habs : |a * (s - s0) ^ ν / ν.factorial| = |a| * |s - s0| ^ ν / ν.factorial := by
      rw [abs_div, abs_mul, abs_pow, Nat.abs_cast]
    have h1 := abs_sub_abs_le_abs_sub (a * (s - s0) ^ ν / ν.factorial) (D 0 s)
    rw [abs_sub_comm (a * (s - s0) ^ ν / ν.factorial), habs] at h1
    have e : |a| / (2 * ν.factorial) * |s - s0| ^ ν =
        |a| * |s - s0| ^ ν / ν.factorial - ε * |a| * |s - s0| ^ ν := by
      rw [hε]; field_simp; ring
    rw [e]
    linarith
  · have h1 := key (ν - 1) (by omega) s hs'
    rw [show ν - (ν - 1) = 1 by omega] at h1
    have habs : |a * (s - s0) ^ (ν - 1) / (ν - 1).factorial| =
        |a| / (ν - 1).factorial * |s - s0| ^ (ν - 1) := by
      rw [abs_div, abs_mul, abs_pow, Nat.abs_cast]; ring
    have h2 := abs_sub_abs_le_abs_sub (D 1 s) (a * (s - s0) ^ (ν - 1) / (ν - 1).factorial)
    rw [habs] at h2
    rw [add_mul]
    linarith

/-- **Away from the only zero**, `|f|` is bounded below (compactness). -/
theorem away_bound {f : ℝ → ℝ} {s0 ρ : ℝ} (hfc : ContinuousOn f (Icc 0 1))
    (hz : ∀ s ∈ Icc (0:ℝ) 1, f s = 0 → s = s0) (hρ : 0 < ρ) :
    ∃ η0 > 0, ∀ s ∈ Icc (0:ℝ) 1, ρ ≤ |s - s0| → η0 ≤ |f s| := by
  have hK : IsCompact (Icc (0:ℝ) 1 ∩ {s | ρ ≤ |s - s0|}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const (continuous_abs.comp (continuous_sub_right s0)))
  rcases (Icc (0:ℝ) 1 ∩ {s | ρ ≤ |s - s0|}).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun s hs hρs ↦ ?_⟩
    have : s ∈ Icc (0:ℝ) 1 ∩ {s | ρ ≤ |s - s0|} := ⟨hs, hρs⟩
    rw [he] at this
    exact absurd this (Set.notMem_empty s)
  · obtain ⟨m, hm, hmin⟩ := hK.exists_isMinOn hne
      (continuous_abs.comp_continuousOn (hfc.mono inter_subset_left))
    have hpos : 0 < |f m| := by
      refine abs_pos.mpr fun h0 ↦ ?_
      have hm0 := hz m hm.1 h0
      have h2 : ρ ≤ |m - s0| := hm.2
      rw [hm0, sub_self, abs_zero] at h2
      linarith
    exact ⟨|f m|, hpos, fun s hs hρs ↦ (isMinOn_iff.mp hmin) s ⟨hs, hρs⟩⟩

/-- **Corollary `rates`, one crossing, from its hypotheses**: `s₀ ∈ [0, 1]` (interior or an end point) the only zero of the folded gap `f = D₀`
on `[0, 1]`, of order `ν` (`D_k' = D_{k+1}`, `D_k(s₀) = 0` for `k < ν`, `D_ν(s₀) ≠ 0`), coupling `‖α‖ ≤ K|s - s₀|^r`
near `s₀`. Then the pair term of Lemma `osc` is `≤ C T^{-(r+1)/(ν+r+1)}` for all `T ≥ T₀`. -/
theorem osc_order_rate {ν : ℕ} {D : ℕ → ℝ → ℝ} {s0 r K ρ' A : ℝ} (hν : 1 ≤ ν)
    (hD : ∀ k < ν, ∀ s, HasDerivAt (D k) (D (k + 1) s) s) (hDc : ContinuousAt (D ν) s0)
    (hz : ∀ k < ν, D k s0 = 0) (hnz : D ν s0 ≠ 0) (hs0 : s0 ∈ Icc (0:ℝ) 1)
    (honly : ∀ s ∈ Icc (0:ℝ) 1, D 0 s = 0 → s = s0) (hf'c : ContinuousOn (D 1) (Icc 0 1))
    (hr : 0 ≤ r) (hK : 0 ≤ K) (hρ' : 0 < ρ')
    {Φ y : ℝ → ℝ} {α α' : ℝ → ℂ}
    (hΦ : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt Φ (D 0 s) s)
    (hα : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt α (α' s) s) (hα'c : ContinuousOn α' (Icc 0 1))
    (hyc : ContinuousOn y (Icc 0 1)) (hαA : ∀ s ∈ Icc (0:ℝ) 1, ‖α s‖ ≤ A)
    (hαK : ∀ s ∈ Icc (s0 - ρ') (s0 + ρ'), s ∈ Icc (0:ℝ) 1 → ‖α s‖ ≤ K * |s - s0| ^ r) :
    ∃ C T0 : ℝ, ∀ T : ℝ, T0 ≤ T → ∀ G G' : ℝ → 𝕄, (∀ s ∈ Icc (0:ℝ) 1, HasDerivAt G (G' s) s) →
      ContinuousOn G' (Icc 0 1) → (∀ s ∈ Icc (0:ℝ) 1, ‖G' s‖ ≤ y s) → (∀ s ∈ Icc (0:ℝ) 1, ‖G s‖ ≤ 1) →
      ‖∫ s in (0:ℝ)..1, (Complex.exp (I * T * Φ s) * α s) • G s‖ ≤
        C * T ^ (-((r + 1) / ((ν:ℝ) + r + 1))) := by
  obtain ⟨ρ1, hρ1, c, hc, C, hC, hcross⟩ := crossing_of_order hν hD hDc hz hnz
  -- room inside `[0, 1]` on each side of `s₀`, unless `s₀` is that end point
  obtain ⟨ρ0, hρ0, hroom⟩ : ∃ ρ0 > 0, ∀ ρ ≤ ρ0, (0 ≤ s0 - ρ ∨ s0 = 0) ∧ (s0 + ρ ≤ 1 ∨ s0 = 1) := by
    by_cases h0 : s0 = 0
    · exact ⟨1, one_pos, fun ρ hρ ↦ ⟨Or.inr h0, Or.inl (by linarith)⟩⟩
    by_cases h1 : s0 = 1
    · exact ⟨1, one_pos, fun ρ hρ ↦ ⟨Or.inl (by linarith), Or.inr h1⟩⟩
    have hl : 0 < s0 := lt_of_le_of_ne hs0.1 (Ne.symm h0)
    have hr : s0 < 1 := lt_of_le_of_ne hs0.2 h1
    refine ⟨min s0 (1 - s0), lt_min hl (by linarith), fun ρ hρ ↦ ⟨Or.inl ?_, Or.inl ?_⟩⟩
    · linarith [min_le_left s0 (1 - s0)]
    · linarith [min_le_right s0 (1 - s0)]
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = min (min ρ1 ρ') ρ0 := ⟨_, rfl⟩
  have hρ : 0 < ρ := by
    rw [hρdef]
    exact lt_min (lt_min hρ1 hρ') hρ0
  have hρ1' : ρ ≤ ρ1 := hρdef ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hρρ' : ρ ≤ ρ' := hρdef ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hρroom := hroom ρ (hρdef ▸ min_le_right _ _)
  have hsub : ∀ ρ2 ≥ ρ, Icc (s0 - ρ) (s0 + ρ) ⊆ Icc (s0 - ρ2) (s0 + ρ2) := fun ρ2 h2 s hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hflow : ∀ s ∈ Icc (s0 - ρ) (s0 + ρ), c * |s - s0| ^ ν ≤ |D 0 s| := fun s hs ↦
    (hcross s (hsub ρ1 hρ1' hs)).1
  have hf'up : ∀ s ∈ Icc (s0 - ρ) (s0 + ρ), |D 1 s| ≤ C * |s - s0| ^ (ν - 1) := fun s hs ↦
    (hcross s (hsub ρ1 hρ1' hs)).2
  have hαK' : ∀ s ∈ Icc (s0 - ρ) (s0 + ρ), s ∈ Icc (0:ℝ) 1 → ‖α s‖ ≤ K * |s - s0| ^ r := fun s hs h01 ↦
    hαK s (hsub ρ' hρρ' hs) h01
  have hfc : ContinuousOn (D 0) (Icc 0 1) := fun s _ ↦ (hD 0 (by omega) s).continuousAt.continuousWithinAt
  obtain ⟨η0, hη0, hfaway⟩ := away_bound hfc honly hρ
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf'c
  have hf'B : ∀ s ∈ Icc (0:ℝ) 1, |D 1 s| ≤ B := fun s hs ↦ by simpa [Real.norm_eq_abs] using hB s hs
  have hγ : 0 < 1 / ((ν:ℝ) + r + 1) := by positivity
  have ht := tendsto_rpow_neg_atTop hγ
  have e1 : ∀ᶠ T : ℝ in atTop, T ^ (-(1 / ((ν:ℝ) + r + 1))) ≤ ρ := ht.eventually (Iic_mem_nhds hρ)
  have e2 : ∀ᶠ T : ℝ in atTop, c * (T ^ (-(1 / ((ν:ℝ) + r + 1)))) ^ ν ≤ η0 := by
    have h2 := (ht.pow ν).const_mul c
    rw [zero_pow (by omega : ν ≠ 0), mul_zero] at h2
    exact h2.eventually (Iic_mem_nhds hη0)
  obtain ⟨T0, hT0⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and (e1.and e2))
  refine ⟨2 * K + (4 * A + (∫ s in (0:ℝ)..1, ‖α' s‖) + A * ∫ s in (0:ℝ)..1, y s) / c +
      2 * A * C / (c ^ 2 * ν) + 2 * A * B / η0 ^ 2, T0, fun T hT G G' hG hG'c hG'y hG1 ↦ ?_⟩
  obtain ⟨hT1, hηρ, hδ⟩ := hT0 T hT
  exact osc_crossing_rate hν hT1 hc hC hK hη0 hr hηρ hρroom.1 hρroom.2 hδ hΦ
    (fun s _ ↦ hD 0 (by omega) s) hf'c hα hα'c hG hG'c hyc hG'y hαA hG1 hflow hf'up hfaway hf'B hαK'

/-- **`osc_order_rate` on an interval `[a, b]`** (affine change of variables `s = a + (b - a)u`, which keeps `T`). -/
theorem osc_order_rate_interval {ν : ℕ} {D : ℕ → ℝ → ℝ} {a b s0 r K ρ' A : ℝ} (hab : a < b) (hν : 1 ≤ ν)
    (hD : ∀ k < ν, ∀ s, HasDerivAt (D k) (D (k + 1) s) s) (hDc : ContinuousAt (D ν) s0)
    (hz : ∀ k < ν, D k s0 = 0) (hnz : D ν s0 ≠ 0) (hs0 : s0 ∈ Icc a b)
    (honly : ∀ s ∈ Icc a b, D 0 s = 0 → s = s0) (hf'c : ContinuousOn (D 1) (Icc a b))
    (hr : 0 ≤ r) (hK : 0 ≤ K) (hρ' : 0 < ρ')
    {Φ y : ℝ → ℝ} {α α' : ℝ → ℂ}
    (hΦ : ∀ s ∈ Icc a b, HasDerivAt Φ (D 0 s) s)
    (hα : ∀ s ∈ Icc a b, HasDerivAt α (α' s) s) (hα'c : ContinuousOn α' (Icc a b))
    (hyc : ContinuousOn y (Icc a b)) (hαA : ∀ s ∈ Icc a b, ‖α s‖ ≤ A)
    (hαK : ∀ s ∈ Icc (s0 - ρ') (s0 + ρ'), s ∈ Icc a b → ‖α s‖ ≤ K * |s - s0| ^ r) :
    ∃ C T0 : ℝ, ∀ T : ℝ, T0 ≤ T → ∀ G G' : ℝ → 𝕄, (∀ s ∈ Icc a b, HasDerivAt G (G' s) s) →
      ContinuousOn G' (Icc a b) → (∀ s ∈ Icc a b, ‖G' s‖ ≤ y s) → (∀ s ∈ Icc a b, ‖G s‖ ≤ 1) →
      ‖∫ s in a..b, (Complex.exp (I * T * Φ s) * α s) • G s‖ ≤
        C * T ^ (-((r + 1) / ((ν:ℝ) + r + 1))) := by
  obtain ⟨L, hL⟩ : ∃ L, L = b - a := ⟨_, rfl⟩
  have hL0 : 0 < L := by rw [hL]; linarith
  have hσ : ∀ u, HasDerivAt (fun u : ℝ ↦ L * u + a) L u := fun u ↦ by
    simpa using ((hasDerivAt_id u).const_mul L).add_const a
  have hmaps : ∀ u ∈ Icc (0:ℝ) 1, L * u + a ∈ Icc a b := fun u hu ↦
    ⟨by nlinarith [hu.1], by rw [hL] at *; nlinarith [hu.2]⟩
  have hσc : Continuous (fun u : ℝ ↦ L * u + a) := by fun_prop
  obtain ⟨u0, hu0⟩ : ∃ u0, u0 = (s0 - a) / L := ⟨_, rfl⟩
  have hσu0 : L * u0 + a = s0 := by rw [hu0]; field_simp; ring
  have hu0m : u0 ∈ Icc (0:ℝ) 1 := by
    rw [hu0, hL]
    exact ⟨div_nonneg (by linarith [hs0.1]) (by linarith), (div_le_one (by linarith)).mpr (by linarith [hs0.2])⟩
  -- the rescaled data
  obtain ⟨Dt, hDt⟩ : ∃ Dt : ℕ → ℝ → ℝ, Dt = fun k u ↦ L ^ (k + 1) * D k (L * u + a) := ⟨_, rfl⟩
  have hDt' : ∀ k < ν, ∀ u, HasDerivAt (Dt k) (Dt (k + 1) u) u := by
    intro k hk u
    rw [hDt]
    refine (((hD k hk (L * u + a)).comp u (hσ u)).const_mul (L ^ (k + 1))).congr_deriv ?_
    ring
  have hDtc : ContinuousAt (Dt ν) u0 := by
    rw [hDt]
    exact continuousAt_const.mul (ContinuousAt.comp_of_eq hDc hσc.continuousAt hσu0)
  have hzt : ∀ k < ν, Dt k u0 = 0 := fun k hk ↦ by simp [hDt, hσu0, hz k hk]
  have hnzt : Dt ν u0 ≠ 0 := by
    simp only [hDt, hσu0]
    exact mul_ne_zero (pow_ne_zero _ hL0.ne') hnz
  have honlyt : ∀ u ∈ Icc (0:ℝ) 1, Dt 0 u = 0 → u = u0 := by
    intro u hu h0
    simp only [hDt, zero_add, pow_one, mul_eq_zero, hL0.ne', false_or] at h0
    have := honly _ (hmaps u hu) h0
    rw [hu0, ← this]
    field_simp
    ring
  have hf'ct : ContinuousOn (Dt 1) (Icc 0 1) := by
    rw [hDt]
    exact continuousOn_const.mul (hf'c.comp hσc.continuousOn hmaps)
  have hΦt : ∀ u ∈ Icc (0:ℝ) 1, HasDerivAt (fun u ↦ Φ (L * u + a)) (Dt 0 u) u := by
    intro u hu
    rw [hDt]
    refine ((hΦ _ (hmaps u hu)).comp u (hσ u)).congr_deriv ?_
    simp only [zero_add, pow_one]
    ring
  have hαt : ∀ u ∈ Icc (0:ℝ) 1, HasDerivAt (fun u ↦ α (L * u + a)) (L • α' (L * u + a)) u :=
    fun u hu ↦ HasDerivAt.scomp (h := fun u : ℝ ↦ L * u + a) u (hα _ (hmaps u hu)) (hσ u)
  have hα'ct : ContinuousOn (fun u ↦ L • α' (L * u + a)) (Icc 0 1) :=
    continuousOn_const.smul (hα'c.comp hσc.continuousOn hmaps)
  have hyct : ContinuousOn (fun u ↦ L * y (L * u + a)) (Icc 0 1) :=
    continuousOn_const.mul (hyc.comp hσc.continuousOn hmaps)
  have hαKt : ∀ u ∈ Icc (u0 - ρ' / L) (u0 + ρ' / L), u ∈ Icc (0:ℝ) 1 →
      ‖α (L * u + a)‖ ≤ (K * L ^ r) * |u - u0| ^ r := by
    intro u hu hu01
    have hmem : L * u + a ∈ Icc (s0 - ρ') (s0 + ρ') := by
      have h1 := hu.1; have h2 := hu.2
      rw [← hσu0]
      constructor
      · have : L * (u0 - ρ' / L) ≤ L * u := mul_le_mul_of_nonneg_left h1 hL0.le
        rw [mul_sub, mul_div_cancel₀ _ hL0.ne'] at this; linarith
      · have : L * u ≤ L * (u0 + ρ' / L) := mul_le_mul_of_nonneg_left h2 hL0.le
        rw [mul_add, mul_div_cancel₀ _ hL0.ne'] at this; linarith
    have e : |L * u + a - s0| = L * |u - u0| := by
      rw [← hσu0, show L * u + a - (L * u0 + a) = L * (u - u0) by ring, abs_mul, abs_of_pos hL0]
    have := hαK _ hmem (hmaps u hu01)
    rw [e, Real.mul_rpow hL0.le (abs_nonneg _)] at this
    linarith
  obtain ⟨C, T0, hCT⟩ := osc_order_rate (D := Dt) (Φ := fun u ↦ Φ (L * u + a)) (y := fun u ↦ L * y (L * u + a))
    (α := fun u ↦ α (L * u + a)) (α' := fun u ↦ L • α' (L * u + a)) (A := A) hν hDt' hDtc hzt hnzt hu0m
    honlyt hf'ct hr (mul_nonneg hK (Real.rpow_nonneg hL0.le r)) (div_pos hρ' hL0) hΦt hαt hα'ct hyct
    (fun u hu ↦ hαA _ (hmaps u hu)) hαKt
  refine ⟨L * C, T0, fun T hT G G' hG hG'c hG'y hG1 ↦ ?_⟩
  have h := hCT T hT (fun u ↦ G (L * u + a)) (fun u ↦ L • G' (L * u + a))
    (fun u hu ↦ HasDerivAt.scomp (h := fun u : ℝ ↦ L * u + a) u (hG _ (hmaps u hu)) (hσ u))
    (continuousOn_const.smul (hG'c.comp hσc.continuousOn hmaps))
    (fun u hu ↦ by
      rw [norm_smul, Real.norm_of_nonneg hL0.le]
      exact mul_le_mul_of_nonneg_left (hG'y _ (hmaps u hu)) hL0.le)
    (fun u hu ↦ hG1 _ (hmaps u hu))
  have hI := intervalIntegral.integral_comp_mul_add (a := 0) (b := 1)
    (f := fun s ↦ (Complex.exp (I * T * Φ s) * α s) • G s) hL0.ne' a
  simp only [mul_zero, zero_add, mul_one] at hI
  rw [show L + a = b by rw [hL]; ring] at hI
  have hI' : ∫ s in a..b, (Complex.exp (I * T * Φ s) * α s) • G s =
      L • ∫ u in (0:ℝ)..1, (Complex.exp (I * T * Φ (L * u + a)) * α (L * u + a)) • G (L * u + a) := by
    rw [hI, smul_smul, mul_inv_cancel₀ hL0.ne', one_smul]
  rw [hI', norm_smul, Real.norm_of_nonneg hL0.le, mul_assoc]
  exact mul_le_mul_of_nonneg_left h hL0.le

/-- **Corollary `rates` for one pair, several crossings**: `0 = x₀ < x₁ < ⋯ < x_m = 1`, and on each piece
`[x_k, x_{k+1}]` the folded gap `f = D₀` has exactly one zero `s₀(k)` (interior or an end point of the piece) of order `ν(k)`, with coupling
`‖α‖ ≤ K(k)|s - s₀(k)|^{r(k)}` near it. For every `β ≤ min_k (r(k)+1)/(ν(k)+r(k)+1)` the pair term of Lemma `osc` is
`≤ C T^{-β}` for all `T ≥ T₀`. -/
theorem osc_crossings_rate {m : ℕ} {x s0 r K ρ' : ℕ → ℝ} {ν : ℕ → ℕ} {D : ℕ → ℝ → ℝ} {A β : ℝ}
    (hx0 : x 0 = 0) (hxm : x m = 1) (hx : ∀ k < m, x k < x (k + 1)) (hν : ∀ k < m, 1 ≤ ν k)
    (hD : ∀ k < m, ∀ j < ν k, ∀ s, HasDerivAt (D j) (D (j + 1) s) s)
    (hDc : ∀ k < m, ContinuousAt (D (ν k)) (s0 k))
    (hz : ∀ k < m, ∀ j < ν k, D j (s0 k) = 0) (hnz : ∀ k < m, D (ν k) (s0 k) ≠ 0)
    (hs0 : ∀ k < m, s0 k ∈ Icc (x k) (x (k + 1)))
    (honly : ∀ k < m, ∀ s ∈ Icc (x k) (x (k + 1)), D 0 s = 0 → s = s0 k)
    (hf'c : ContinuousOn (D 1) (Icc 0 1))
    (hr : ∀ k < m, 0 ≤ r k) (hK : ∀ k < m, 0 ≤ K k) (hρ' : ∀ k < m, 0 < ρ' k)
    {Φ y : ℝ → ℝ} {α α' : ℝ → ℂ}
    (hΦ : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt Φ (D 0 s) s)
    (hα : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt α (α' s) s) (hα'c : ContinuousOn α' (Icc 0 1))
    (hyc : ContinuousOn y (Icc 0 1)) (hαA : ∀ s ∈ Icc (0:ℝ) 1, ‖α s‖ ≤ A)
    (hαK : ∀ k < m, ∀ s ∈ Icc (s0 k - ρ' k) (s0 k + ρ' k), s ∈ Icc (0:ℝ) 1 → ‖α s‖ ≤ K k * |s - s0 k| ^ r k)
    (hβ : ∀ k < m, β ≤ (r k + 1) / ((ν k : ℝ) + r k + 1)) :
    ∃ C T0 : ℝ, ∀ T : ℝ, T0 ≤ T → ∀ G G' : ℝ → 𝕄, (∀ s ∈ Icc (0:ℝ) 1, HasDerivAt G (G' s) s) →
      ContinuousOn G' (Icc 0 1) → (∀ s ∈ Icc (0:ℝ) 1, ‖G' s‖ ≤ y s) → (∀ s ∈ Icc (0:ℝ) 1, ‖G s‖ ≤ 1) →
      ‖∫ s in (0:ℝ)..1, (Complex.exp (I * T * Φ s) * α s) • G s‖ ≤ C * T ^ (-β) := by
  have hmono : ∀ j k, k + j ≤ m → x k ≤ x (k + j) := by
    intro j
    induction j with
    | zero => intro k _; rfl
    | succ j ih => intro k hk; exact (ih k (by omega)).trans (hx (k + j) (by omega)).le
  have hsub : ∀ k < m, Icc (x k) (x (k + 1)) ⊆ Icc 0 1 := by
    intro k hk s hs
    refine ⟨?_, ?_⟩
    · have := hmono k 0 (by omega); rw [hx0, zero_add] at this; linarith [hs.1]
    · have := hmono (m - (k + 1)) (k + 1) (by omega)
      rw [show k + 1 + (m - (k + 1)) = m by omega, hxm] at this; linarith [hs.2]
  have hpiece : ∀ k, ∃ C T0 : ℝ, k < m → ∀ T : ℝ, T0 ≤ T → ∀ G G' : ℝ → 𝕄,
      (∀ s ∈ Icc (x k) (x (k + 1)), HasDerivAt G (G' s) s) → ContinuousOn G' (Icc (x k) (x (k + 1))) →
      (∀ s ∈ Icc (x k) (x (k + 1)), ‖G' s‖ ≤ y s) → (∀ s ∈ Icc (x k) (x (k + 1)), ‖G s‖ ≤ 1) →
      ‖∫ s in x k..x (k + 1), (Complex.exp (I * T * Φ s) * α s) • G s‖ ≤
        C * T ^ (-((r k + 1) / ((ν k : ℝ) + r k + 1))) := by
    intro k
    by_cases hk : k < m
    · obtain ⟨C, T0, h⟩ := osc_order_rate_interval (hx k hk) (hν k hk) (hD k hk) (hDc k hk) (hz k hk)
        (hnz k hk) (hs0 k hk) (honly k hk) (hf'c.mono (hsub k hk)) (hr k hk) (hK k hk) (hρ' k hk)
        (fun s hs ↦ hΦ s (hsub k hk hs)) (fun s hs ↦ hα s (hsub k hk hs)) (hα'c.mono (hsub k hk))
        (hyc.mono (hsub k hk)) (fun s hs ↦ hαA s (hsub k hk hs))
        (fun s hs hp ↦ hαK k hk s hs (hsub k hk hp))
      exact ⟨C, T0, fun _ ↦ h⟩
    · exact ⟨0, 0, fun h ↦ absurd h hk⟩
  choose C T0 hCT using hpiece
  refine ⟨∑ k ∈ Finset.range m, max (C k) 0, 1 + ∑ k ∈ Finset.range m, |T0 k|,
    fun T hT G G' hG hG'c hG'y hG1 ↦ ?_⟩
  have hS : 0 ≤ ∑ k ∈ Finset.range m, |T0 k| := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  have hT1 : 1 ≤ T := by linarith
  have hT0k : ∀ k < m, T0 k ≤ T := fun k hk ↦ by
    have := Finset.single_le_sum (f := fun k ↦ |T0 k|) (fun i _ ↦ abs_nonneg (T0 i))
      (Finset.mem_range.mpr hk)
    linarith [le_abs_self (T0 k)]
  have hΦc : ContinuousOn Φ (Icc 0 1) := fun s hs ↦ (hΦ s hs).continuousAt.continuousWithinAt
  have hαc : ContinuousOn α (Icc 0 1) := fun s hs ↦ (hα s hs).continuousAt.continuousWithinAt
  have hGc : ContinuousOn G (Icc 0 1) := fun s hs ↦ (hG s hs).continuousAt.continuousWithinAt
  have hFc : ContinuousOn (fun s ↦ (Complex.exp (I * T * Φ s) * α s) • G s) (Icc 0 1) :=
    ((continuous_const.mul (Complex.continuous_ofReal)).cexp.comp_continuousOn hΦc |>.mul hαc).smul hGc
  have hint : ∀ k < m, IntervalIntegrable (fun s ↦ (Complex.exp (I * T * Φ s) * α s) • G s) volume
      (x k) (x (k + 1)) := fun k hk ↦
    (hFc.mono (by rw [uIcc_of_le (hx k hk).le]; exact hsub k hk)).intervalIntegrable
  have hsum : ∫ s in (0:ℝ)..1, (Complex.exp (I * T * Φ s) * α s) • G s =
      ∑ k ∈ Finset.range m, ∫ s in x k..x (k + 1), (Complex.exp (I * T * Φ s) * α s) • G s := by
    rw [intervalIntegral.sum_integral_adjacent_intervals hint, hx0, hxm]
  rw [hsum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  have hk' := Finset.mem_range.mp hk
  have h := hCT k hk' T (hT0k k hk') G G' (fun s hs ↦ hG s (hsub k hk' hs)) (hG'c.mono (hsub k hk'))
    (fun s hs ↦ hG'y s (hsub k hk' hs)) (fun s hs ↦ hG1 s (hsub k hk' hs))
  refine h.trans ((mul_le_mul_of_nonneg_right (le_max_left (C k) 0) (Real.rpow_nonneg (by linarith) _)).trans ?_)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT1 (neg_le_neg (hβ k hk')))
    (le_max_right (C k) 0)

end RoundedClocksExt
