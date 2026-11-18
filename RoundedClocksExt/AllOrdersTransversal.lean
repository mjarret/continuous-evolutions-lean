/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersAliased
public import UnitaryProducts.PaperProof.UniformConsequences

/-!
# Corollary `rates` of resonance.tex: a transversal aliased crossing gives `T^{-1/2}`

For `ν = 1` the crossing hypotheses of `osc_crossing_bound` follow from `f(s₀) = 0`, `f'(s₀) ≠ 0` and the
absence of other zeros (`transversal_crossing_data`: mean value theorem near `s₀`, compactness away from
it). With `r = 0` (non-vanishing coupling) the pair term of Lemma `osc` is `O(T^{-1/2})`
(`transversal_rate`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- A slope bound `f' ≥ m` on an interval around a zero gives `m|s - s₀| ≤ |f(s)|`. -/
theorem abs_ge_of_deriv_ge {f f' : ℝ → ℝ} {a b s0 m : ℝ} (hs0 : s0 ∈ Icc a b)
    (hf : ∀ s ∈ Icc a b, HasDerivAt f (f' s) s) (hm : ∀ s ∈ Icc a b, m ≤ f' s) (h0 : f s0 = 0) :
    ∀ s ∈ Icc a b, m * |s - s0| ≤ |f s| := by
  have hc : ContinuousOn f (Icc a b) := fun s hs ↦ (hf s hs).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ f (interior (Icc a b)) := fun s hs ↦
    (hf s (interior_subset hs)).differentiableAt.differentiableWithinAt
  have hge : ∀ x ∈ interior (Icc a b), m ≤ deriv f x := fun x hx ↦ by
    rw [(hf x (interior_subset hx)).deriv]; exact hm x (interior_subset hx)
  have hmv := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hc hd hge
  intro s hs
  rcases le_total s0 s with h | h
  · have := hmv s0 hs0 s hs h
    rw [h0, sub_zero] at this
    rw [abs_of_nonneg (by linarith)]
    exact this.trans (le_abs_self _)
  · have := hmv s hs s0 hs0 h
    rw [h0, zero_sub] at this
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact this.trans (neg_le_abs _)

/-- **The crossing data for `ν = 1`.** A zero `s₀ ∈ (0,1)` with `f'(s₀) ≠ 0`, the only zero on `[0,1]`,
has `c|s - s₀| ≤ |f|` near `s₀` and `|f| ≥ η₀ > 0` farther away. -/
theorem transversal_crossing_data {f f' : ℝ → ℝ} {s0 : ℝ} (hs0 : s0 ∈ Ioo (0:ℝ) 1)
    (hf : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt f (f' s) s) (hf'c : ContinuousOn f' (Icc 0 1))
    (hzero : f s0 = 0) (hf'0 : f' s0 ≠ 0) (huniq : ∀ s ∈ Icc (0:ℝ) 1, f s = 0 → s = s0) :
    ∃ ρ c η0 : ℝ, 0 < ρ ∧ 0 < c ∧ 0 < η0 ∧ 0 ≤ s0 - ρ ∧ s0 + ρ ≤ 1 ∧
      (∀ s ∈ Icc (s0 - ρ) (s0 + ρ), c * |s - s0| ^ 1 ≤ |f s|) ∧
      (∀ s ∈ Icc (0:ℝ) 1, ρ ≤ |s - s0| → η0 ≤ |f s|) := by
  set m := |f' s0| / 2 with hmdef
  have hm : 0 < m := by positivity
  have hcont : ContinuousAt f' s0 := hf'c.continuousAt (Icc_mem_nhds hs0.1 hs0.2)
  obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.mp hcont m hm
  set ρ := min (ε / 2) (min s0 (1 - s0)) with hρdef
  have hρ : 0 < ρ := lt_min (by linarith) (lt_min hs0.1 (by linarith [hs0.2]))
  have hρ1 : ρ ≤ ε / 2 := min_le_left _ _
  have hρ2 : ρ ≤ s0 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ3 : ρ ≤ 1 - s0 := (min_le_right _ _).trans (min_le_right _ _)
  have hsub : Icc (s0 - ρ) (s0 + ρ) ⊆ Icc (0:ℝ) 1 := fun s hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hclose : ∀ s ∈ Icc (s0 - ρ) (s0 + ρ), |f' s - f' s0| < m := by
    intro s hs
    have : dist s s0 < ε := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]
    have h := hball this
    rwa [Real.dist_eq] at h
  have hs0I : s0 ∈ Icc (s0 - ρ) (s0 + ρ) := ⟨by linarith, by linarith⟩
  have hnear : ∀ s ∈ Icc (s0 - ρ) (s0 + ρ), m * |s - s0| ^ 1 ≤ |f s| := by
    simp only [pow_one]
    rcases lt_or_gt_of_ne hf'0 with hneg | hpos
    · -- `f' < 0`: apply the slope bound to `-f`
      have hmv := abs_ge_of_deriv_ge (f := fun s ↦ -f s) (f' := fun s ↦ -f' s) (m := m) hs0I
        (fun s hs ↦ (hf s (hsub hs)).neg)
        (fun s hs ↦ by
          have h := hclose s hs
          rw [abs_lt] at h
          have : |f' s0| = -f' s0 := abs_of_neg hneg
          linarith [h.2])
        (by simp [hzero])
      intro s hs
      simpa only [abs_neg] using hmv s hs
    · have hmv := abs_ge_of_deriv_ge (m := m) hs0I (fun s hs ↦ hf s (hsub hs))
        (fun s hs ↦ by
          have h := hclose s hs
          rw [abs_lt] at h
          have : |f' s0| = f' s0 := abs_of_pos hpos
          linarith [h.1])
        hzero
      exact hmv
  -- away from `s₀`: compactness
  set K := Icc (0:ℝ) 1 ∩ {s | ρ ≤ |s - s0|} with hKdef
  have hKc : IsCompact K := isCompact_Icc.inter_right
    (isClosed_le continuous_const (continuous_abs.comp (continuous_id.sub continuous_const)))
  have hfc : ContinuousOn (fun s ↦ |f s|) K := fun s hs ↦
    (hf s hs.1).continuousAt.continuousWithinAt.abs
  by_cases hKe : K.Nonempty
  · obtain ⟨s1, hs1, hmin⟩ := hKc.exists_isMinOn hKe hfc
    have hne : f s1 ≠ 0 := by
      intro h
      have := huniq s1 hs1.1 h
      have h2 : ρ ≤ |s1 - s0| := hs1.2
      rw [this, sub_self, abs_zero] at h2
      linarith
    refine ⟨ρ, m, |f s1|, hρ, hm, abs_pos.mpr hne, by linarith, by linarith, hnear, ?_⟩
    intro s hs hρs
    exact hmin ⟨hs, hρs⟩
  · refine ⟨ρ, m, 1, hρ, hm, one_pos, by linarith, by linarith, hnear, ?_⟩
    intro s hs hρs
    exact absurd ⟨s, hs, hρs⟩ hKe

/-- **Corollary `rates`, transversal crossing with non-vanishing coupling: `O(T^{-1/2})`.** For a pair
whose gap `f` has a single transversal zero `s₀ ∈ (0,1)` on `[0,1]`, there are `C, T₀` such that for
`T ≥ T₀` the pair term of Lemma `osc` is at most `C T^{-1/2}`. -/
theorem transversal_rate {A B : ℝ} {s0 : ℝ} (hs0 : s0 ∈ Ioo (0:ℝ) 1)
    {f f' y : ℝ → ℝ} {α α' : ℝ → ℂ}
    (hf : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt f (f' s) s) (hf'c : ContinuousOn f' (Icc 0 1))
    (hzero : f s0 = 0) (hf'0 : f' s0 ≠ 0) (huniq : ∀ s ∈ Icc (0:ℝ) 1, f s = 0 → s = s0)
    (hα : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt α (α' s) s) (hα'c : ContinuousOn α' (Icc 0 1))
    (hyc : ContinuousOn y (Icc 0 1))
    (hαA : ∀ s ∈ Icc (0:ℝ) 1, ‖α s‖ ≤ A)
    (hf'B : ∀ s ∈ Icc (0:ℝ) 1, |f' s| ≤ B) :
    ∃ C T0 : ℝ, ∀ (T : ℝ) (Φ : ℝ → ℝ) (G G' : ℝ → 𝕄), T0 ≤ T →
      (∀ s ∈ Icc (0:ℝ) 1, HasDerivAt Φ (f s) s) →
      (∀ s ∈ Icc (0:ℝ) 1, HasDerivAt G (G' s) s) → ContinuousOn G' (Icc 0 1) →
      (∀ s ∈ Icc (0:ℝ) 1, ‖G' s‖ ≤ y s) → (∀ s ∈ Icc (0:ℝ) 1, ‖G s‖ ≤ 1) →
      ‖∫ s in (0:ℝ)..1, (Complex.exp (I * T * Φ s) * α s) • G s‖ ≤ C * T ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨ρ, c, η0, hρ, hc, hη0, hl, hr, hnear, haway⟩ :=
    transversal_crossing_data hs0 hf hf'c hzero hf'0 huniq
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hαA 0 ⟨le_rfl, zero_le_one⟩)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hf'B 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨2 * A + (4 * A + (∫ s in (0:ℝ)..1, ‖α' s‖) + A * ∫ s in (0:ℝ)..1, y s) / c +
      2 * A * B / (c ^ 2 * ((1:ℕ):ℝ)) + 2 * A * B / η0 ^ 2, max 1 (max (1 / ρ ^ 2) ((c / η0) ^ 2)),
      fun T Φ G G' hT hΦ hG hG'c hG'y hG1 ↦ ?_⟩
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT1
  have hTρ : 1 / ρ ^ 2 ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hTc : (c / η0) ^ 2 ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  -- `η = T^{-1/2}`
  have he : -(1 / (((1:ℕ):ℝ) + 0 + 1)) = -(1 / 2 : ℝ) := by norm_num
  have hη : T ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt T := by
    rw [Real.rpow_neg hT0.le, ← Real.sqrt_eq_rpow, one_div]
  have hsq : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT0
  have hηρ : T ^ (-(1 / (((1:ℕ):ℝ) + 0 + 1))) ≤ ρ := by
    rw [he, hη, div_le_iff₀ hsq]
    have : 1 ≤ ρ ^ 2 * T := by
      rw [div_le_iff₀ (by positivity)] at hTρ; linarith
    have h2 : (1:ℝ) ≤ (ρ * Real.sqrt T) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hT0.le]; exact this
    nlinarith [sq_nonneg (ρ * Real.sqrt T - 1), mul_pos hρ hsq]
  have hδη0 : c * (T ^ (-(1 / (((1:ℕ):ℝ) + 0 + 1)))) ^ 1 ≤ η0 := by
    rw [he, hη, pow_one, mul_one_div, div_le_iff₀ hsq]
    have h2 : (c / η0) ^ 2 ≤ (Real.sqrt T) ^ 2 := by rw [Real.sq_sqrt hT0.le]; exact hTc
    have h3 : c / η0 ≤ Real.sqrt T := by
      nlinarith [sq_nonneg (c / η0 - Real.sqrt T), div_pos hc hη0]
    rw [div_le_iff₀ hη0] at h3
    linarith
  have h := osc_crossing_rate (ν := 1) (r := 0) (K := A) (C := B) (s0 := s0) le_rfl hT1 hc hB0 hA0
    hη0 le_rfl hηρ (Or.inl hl) (Or.inl hr) hδη0 hΦ hf hf'c hα hα'c hG hG'c hyc hG'y hαA hG1 hnear
    (fun s hs ↦ by rw [Nat.sub_self, pow_zero, mul_one]; exact hf'B s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    haway hf'B
    (fun s _ hs01 ↦ by rw [Real.rpow_zero, mul_one]; exact hαA s hs01)
  have he2 : -((0 + 1) / (((1:ℕ):ℝ) + 0 + 1)) = -(1 / 2 : ℝ) := by norm_num
  rw [he2] at h
  refine h.trans (le_of_eq ?_)
  ring

/-- **Theorem `res`, the final display (assembly).** `H = F + 2πQ` with `Q = A diag(n) A^†` (`A(0) = 1`), the
rounded clock of `H` is that of `F` up to the fold phases (`roundedClock_fold`), the earlier paper's
product bound for `F` enters as `E` ([RC, Theorem 4.4]: `UnitaryProducts.PaperProof.thm_jumps`,
`thm_unit_steps`), and `U_H(T)`, `U_F(T)` are written in the interaction picture (`res_frame_Z`). Then
`‖V_H(T) - U_H(T)‖ ≤ E + ‖Z̃(1) - 1‖ + ‖Z(1) - 1‖`, the two Lemma-`osc` sides of Theorem `res`. -/
theorem thm_res_assembly {H F Q : ℝ → 𝕄}
    (hHF : ∀ s ∈ Icc (0:ℝ) 1, H s = F s + ((2 * π : ℝ) : ℂ) • Q s)
    (hFQ : ∀ s ∈ Icc (0:ℝ) 1, Commute (F s) (Q s))
    (hQ : ∀ s ∈ Icc (0:ℝ) 1, NormedSpace.exp ((2 * π * I : ℂ) • Q s) = 1) (T : ℕ)
    (A1 Z Zt UH UF : 𝕄) (hA1 : star A1 * A1 = 1) (Λ1 : Fin d → ℝ) (n : Fin d → ℤ)
    (hQ1 : Q 1 = A1 * diagonal (fun p ↦ (n p : ℂ)) * star A1)
    (hQ0 : Q 0 = diagonal (fun p ↦ (n p : ℂ)))
    (hUH : UH = A1 * phaseDiag ((T + 1 : ℕ) : ℝ) (fun p ↦ -Λ1 p) * Z)
    (hUF : UF = A1 * phaseDiag ((T + 1 : ℕ) : ℝ) (fun p ↦ -(Λ1 p - 2 * π * n p)) * Zt)
    (E : ℝ)
    (hRC : ‖evol (F 1) (1 / 2) * (unitProduct F (T + 1)).1 * evol (F 0) (-(1 / 2)) - UF‖ ≤ E) :
    ‖evol (H 1) (1 / 2) * (unitProduct H (T + 1)).1 * evol (H 0) (-(1 / 2)) - UH‖ ≤
      E + (‖Zt - 1‖ + ‖Z - 1‖) := by
  rw [roundedClock_fold hHF hFQ hQ T]
  have hP1 : NormedSpace.exp ((-(π * I)) • Q 1) = A1 * foldPhase n * star A1 := by
    rw [hQ1, exp_fold_phase A1 hA1 n]
  have hP0 : NormedSpace.exp ((-(π * I)) • Q 0) = foldPhase n := by
    have h := exp_fold_phase (1 : 𝕄) (by simp) n
    simp only [one_mul, star_one, mul_one] at h
    rw [hQ0, h]
  rw [hP1, hP0]
  set N := (foldPhase n : 𝕄)
  set VF := evol (F 1) (1 / 2) * (unitProduct F (T + 1)).1 * evol (F 0) (-(1 / 2))
  have hNu : star N * N = 1 := by rw [star_foldPhase, foldPhase_mul_self]
  have hnN : ‖N‖ ≤ 1 := norm_le_one_of_star_mul_self hNu
  have hnA : ‖A1‖ ≤ 1 := norm_le_one_of_star_mul_self hA1
  have hnP : ‖A1 * N * star A1‖ ≤ 1 := by
    calc ‖A1 * N * star A1‖ ≤ ‖A1‖ * ‖N‖ * ‖star A1‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * 1 * 1 := by rw [norm_star]; gcongr
      _ = 1 := by ring
  have hkey := res_key (T + 1) A1 Z Zt UH UF hA1 Λ1 n hUH hUF
  calc ‖A1 * N * star A1 * VF * N - UH‖
      ≤ ‖A1 * N * star A1 * (VF - UF) * N‖ + ‖A1 * N * star A1 * UF * N - UH‖ := by
        rw [show A1 * N * star A1 * VF * N - UH =
          A1 * N * star A1 * (VF - UF) * N + (A1 * N * star A1 * UF * N - UH) by
            simp only [mul_sub, sub_mul]; abel]
        exact norm_add_le _ _
    _ ≤ 1 * ‖VF - UF‖ * 1 + (‖Zt - 1‖ + ‖Z - 1‖) := by
        gcongr
        calc ‖A1 * N * star A1 * (VF - UF) * N‖
            ≤ ‖A1 * N * star A1‖ * ‖VF - UF‖ * ‖N‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ 1 * ‖VF - UF‖ * 1 := by gcongr
    _ ≤ E + (‖Zt - 1‖ + ‖Z - 1‖) := by linarith

open UnitaryProducts.Paper.UnitStepsProse in
/-- The evolution of the rounded-clock generator `F(⌊t + ½⌋/T)` at time `T` is the rounded clock
`e^{-iF(1)/2} e^{-iF((T-1)/T)} ⋯ e^{-iF(1/T)} e^{-iF(0)/2}` (the earlier paper's (2.5), cited as
`UnitaryProducts.Paper.regulated_evolution_rounded`). -/
theorem rounded_evol_eq_product {F V : ℝ → 𝕄} (hF : ∀ s ∈ Icc (0:ℝ) 1, (F s).IsHermitian)
    (T : ℕ) (hT : 1 ≤ T) (hV : IsEvolution (fun t ↦ F (sample T (t / T))) V 0 T) :
    V T = evol (F 1) (1 / 2) * (unitProduct F T).1 * evol (F 0) (-(1 / 2)) := by
  have hT0 : (0:ℝ) < T := by exact_mod_cast hT
  have hgen : (fun t ↦ F (sample T (t / T))) =
      (fun t ↦ F ((⌊(T:ℝ) * t / T + 1 / 2⌋ : ℝ) / T)) := by
    funext t
    simp only [sample, clock, mul_div_assoc]
  rw [hgen] at hV
  have h := UnitaryProducts.Paper.regulated_evolution_rounded.2 F hF T T hT0 hT V hV
  rw [h]
  have e1 : (T:ℝ) / (2 * T) = 1 / 2 := by field_simp
  have e2 : (fun s ↦ ((T:ℝ) / T) • F s) = F := by
    funext s; rw [div_self hT0.ne', one_smul]
  rw [e1, e2]

/-- **Theorem `res`, the final display, citing [RC, Theorem 4.4]** (`UnitaryProducts.PaperProof.thm_jumps`
for the fold `F`): `‖V_H(T) - U_H(T)‖ ≤ E_w(F)/T + ‖Z̃(1) - 1‖ + ‖Z(1) - 1‖`. -/
theorem thm_res_jumps [NeZero d] {H F Q Fd UFe V : ℝ → 𝕄}
    (hF : ∀ s ∈ Icc (0:ℝ) 1, (F s).IsHermitian)
    (hHF : ∀ s ∈ Icc (0:ℝ) 1, H s = F s + ((2 * π : ℝ) : ℂ) • Q s)
    (hFQ : ∀ s ∈ Icc (0:ℝ) 1, Commute (F s) (Q s))
    (hQ : ∀ s ∈ Icc (0:ℝ) 1, NormedSpace.exp ((2 * π * I : ℂ) • Q s) = 1) (T : ℕ)
    (A1 Z Zt UH : 𝕄) (hA1 : star A1 * A1 = 1) (Λ1 : Fin d → ℝ) (n : Fin d → ℤ)
    (hQ1 : Q 1 = A1 * diagonal (fun p ↦ (n p : ℂ)) * star A1)
    (hQ0 : Q 0 = diagonal (fun p ↦ (n p : ℂ)))
    (hUH : UH = A1 * phaseDiag ((T + 1 : ℕ) : ℝ) (fun p ↦ -Λ1 p) * Z)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F (Fd s) (Icc 0 1) s) {L w : ℝ}
    (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖Fd t - Fd s‖ ≤ L * |t - s|)
    (hw : w < 2 * π)
    (hwidth : ∀ j : ℕ, ∀ hj : j ≤ T + 1, ∀ p q,
      |(hF _ (walkCubic_sample hj)).eigenvalues p - (hF _ (walkCubic_sample hj)).eigenvalues q| ≤ w)
    (hUFe : IsEvolution (fun t ↦ F (t / (T + 1 : ℕ))) UFe 0 (T + 1 : ℕ))
    (hV : IsEvolution (fun t ↦ F (UnitaryProducts.Paper.UnitStepsProse.sample (T + 1)
      (t / (T + 1 : ℕ)))) V 0 (T + 1 : ℕ))
    (hUF : UFe ((T + 1 : ℕ) : ℝ) =
      A1 * phaseDiag ((T + 1 : ℕ) : ℝ) (fun p ↦ -(Λ1 p - 2 * π * n p)) * Zt) :
    ‖evol (H 1) (1 / 2) * (unitProduct H (T + 1)).1 * evol (H 0) (-(1 / 2)) - UH‖ ≤
      hamiltonianEnergy w L F / (T + 1 : ℕ) + (‖Zt - 1‖ + ‖Z - 1‖) := by
  have hj := thm_jumps (T := T + 1) (Nat.succ_pos T) F Fd UFe V hF hd hlip hw hwidth hUFe hV
  rw [rounded_evol_eq_product hF (T + 1) (by omega) hV] at hj
  exact thm_res_assembly hHF hFQ hQ T A1 Z Zt UH (UFe ((T + 1 : ℕ) : ℝ)) hA1 Λ1 n hQ1 hQ0 hUH hUF
    _ hj

end RoundedClocksExt
