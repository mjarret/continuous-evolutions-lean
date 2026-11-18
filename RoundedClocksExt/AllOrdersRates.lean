/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersOsc

/-!
# Rates from the order of an aliased crossing (resonance.tex, Corollary `rates`): one crossing

Near a zero `s₀` of order `ν` of the folded gap `f`, with `c|s - s₀|^ν ≤ |f|`, `|f'| ≤ C|s - s₀|^{ν-1}`
and coupling `‖α‖ ≤ K|s - s₀|^r`, the partition `0 ≤ s₀ - η ≤ s₀ + η ≤ 1` with `δ = cη^ν` in Lemma `osc`
gives the sublevel term `2η·Kη^r`, two components, and `Var(1/f) ≲ 1/δ` (`osc_crossing_bound`).
Taking `η = T^{-1/(ν+r+1)}` balances `η^{r+1}` against `1/(Tη^ν)`: both are `T^{-(r+1)/(ν+r+1)}`
(`crossing_rate_exponents`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `∫_η^ρ u^{ν-1}/u^{2ν} du ≤ η^{-ν}/ν`. -/
theorem integral_pow_div_sq_le {η ρ : ℝ} {ν : ℕ} (hν : 1 ≤ ν) (hη : 0 < η) (hηρ : η ≤ ρ) :
    ∫ u in η..ρ, u ^ (ν - 1) / (u ^ ν) ^ 2 ≤ (η ^ ν)⁻¹ / ν := by
  have hν0 : (ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hρ : 0 < ρ := hη.trans_le hηρ
  have hF : ∀ u ∈ uIcc η ρ,
      HasDerivAt (fun u : ℝ ↦ -(u ^ ν)⁻¹ / ν) (u ^ (ν - 1) / (u ^ ν) ^ 2) u := by
    intro u hu
    rw [uIcc_of_le hηρ] at hu
    have hu0 : u ^ ν ≠ 0 := pow_ne_zero _ (by linarith [hu.1])
    have h1 := (((hasDerivAt_pow ν u).fun_inv hu0).neg).div_const (ν : ℝ)
    convert h1 using 1
    field_simp
  have hc : ContinuousOn (fun u : ℝ ↦ u ^ (ν - 1) / (u ^ ν) ^ 2) (Icc η ρ) :=
    (continuous_pow _).continuousOn.div ((continuous_pow ν).pow 2).continuousOn
      (fun u hu ↦ pow_ne_zero _ (pow_ne_zero _ (by linarith [hu.1])))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable_of_Icc hηρ)]
  have h0 : 0 ≤ (ρ ^ ν)⁻¹ / ν := div_nonneg (inv_nonneg.mpr (pow_nonneg hρ.le _)) (Nat.cast_nonneg _)
  have e : -(ρ ^ ν)⁻¹ / (ν : ℝ) - -(η ^ ν)⁻¹ / ν = (η ^ ν)⁻¹ / ν - (ρ ^ ν)⁻¹ / ν := by ring
  rw [e]
  linarith

/-- Pointwise: `|f'|/f² ≤ (C/c²)·u^{ν-1}/u^{2ν}` where `c u^ν ≤ |f|`, `|f'| ≤ C u^{ν-1}`, `u > 0`. -/
theorem abs_div_sq_le_of_crossing {a b u c C : ℝ} {ν : ℕ} (hc : 0 < c) (hu : 0 < u)
    (ha : c * u ^ ν ≤ |a|) (hb : |b| ≤ C * u ^ (ν - 1)) :
    |b| / a ^ 2 ≤ C / c ^ 2 * (u ^ (ν - 1) / (u ^ ν) ^ 2) := by
  have hcu : 0 < c * u ^ ν := mul_pos hc (pow_pos hu _)
  have hsq : (c * u ^ ν) ^ 2 ≤ a ^ 2 := by
    rw [← sq_abs a]; exact pow_le_pow_left₀ hcu.le ha 2
  calc |b| / a ^ 2 ≤ C * u ^ (ν - 1) / (c * u ^ ν) ^ 2 :=
        div_le_div₀ ((abs_nonneg _).trans hb) hb (pow_pos hcu 2) hsq
    _ = C / c ^ 2 * (u ^ (ν - 1) / (u ^ ν) ^ 2) := by
        field_simp

/-- `Var(1/f)` on the right of a crossing: `∫_{s₀+η}^{s₀+ρ} |f'|/f² ≤ (C/c²)·η^{-ν}/ν`. -/
theorem var_right_le {f f' : ℝ → ℝ} {s0 η ρ c C : ℝ} {ν : ℕ} (hν : 1 ≤ ν) (hc : 0 < c)
    (hC : 0 ≤ C) (hη : 0 < η) (hηρ : η ≤ ρ)
    (hflow : ∀ s ∈ Icc (s0 + η) (s0 + ρ), c * |s - s0| ^ ν ≤ |f s|)
    (hf'up : ∀ s ∈ Icc (s0 + η) (s0 + ρ), |f' s| ≤ C * |s - s0| ^ (ν - 1))
    (hint : IntervalIntegrable (fun s ↦ |f' s| / f s ^ 2) volume (s0 + η) (s0 + ρ)) :
    ∫ s in (s0 + η)..(s0 + ρ), |f' s| / f s ^ 2 ≤ C / c ^ 2 * ((η ^ ν)⁻¹ / ν) := by
  have hle : s0 + η ≤ s0 + ρ := by linarith
  have hgc : ContinuousOn (fun u : ℝ ↦ u ^ (ν - 1) / (u ^ ν) ^ 2) (Icc η ρ) :=
    (continuous_pow _).continuousOn.div ((continuous_pow ν).pow 2).continuousOn
      (fun u hu ↦ pow_ne_zero _ (pow_ne_zero _ (by linarith [hu.1])))
  have hgc' : ContinuousOn (fun s : ℝ ↦ C / c ^ 2 * ((s - s0) ^ (ν - 1) / ((s - s0) ^ ν) ^ 2))
      (Icc (s0 + η) (s0 + ρ)) :=
    continuousOn_const.mul (hgc.comp (continuous_sub_right s0).continuousOn
      (fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩))
  calc ∫ s in (s0 + η)..(s0 + ρ), |f' s| / f s ^ 2
      ≤ ∫ s in (s0 + η)..(s0 + ρ), C / c ^ 2 * ((s - s0) ^ (ν - 1) / ((s - s0) ^ ν) ^ 2) := by
        refine intervalIntegral.integral_mono_on hle hint (hgc'.intervalIntegrable_of_Icc hle)
          fun s hs ↦ ?_
        have hu : 0 < s - s0 := by linarith [hs.1]
        have habs : |s - s0| = s - s0 := abs_of_pos hu
        have h1 := hflow s hs
        have h2 := hf'up s hs
        rw [habs] at h1 h2
        exact abs_div_sq_le_of_crossing hc hu h1 h2
    _ = C / c ^ 2 * ∫ u in η..ρ, u ^ (ν - 1) / (u ^ ν) ^ 2 := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ (ν - 1) / (u ^ ν) ^ 2) s0]
        simp only [add_sub_cancel_left]
    _ ≤ C / c ^ 2 * ((η ^ ν)⁻¹ / ν) :=
        mul_le_mul_of_nonneg_left (integral_pow_div_sq_le hν hη hηρ) (by positivity)

/-- `Var(1/f)` on the left of a crossing: `∫_{s₀-ρ}^{s₀-η} |f'|/f² ≤ (C/c²)·η^{-ν}/ν`. -/
theorem var_left_le {f f' : ℝ → ℝ} {s0 η ρ c C : ℝ} {ν : ℕ} (hν : 1 ≤ ν) (hc : 0 < c)
    (hC : 0 ≤ C) (hη : 0 < η) (hηρ : η ≤ ρ)
    (hflow : ∀ s ∈ Icc (s0 - ρ) (s0 - η), c * |s - s0| ^ ν ≤ |f s|)
    (hf'up : ∀ s ∈ Icc (s0 - ρ) (s0 - η), |f' s| ≤ C * |s - s0| ^ (ν - 1))
    (hint : IntervalIntegrable (fun s ↦ |f' s| / f s ^ 2) volume (s0 - ρ) (s0 - η)) :
    ∫ s in (s0 - ρ)..(s0 - η), |f' s| / f s ^ 2 ≤ C / c ^ 2 * ((η ^ ν)⁻¹ / ν) := by
  have hle : s0 - ρ ≤ s0 - η := by linarith
  have hgc : ContinuousOn (fun u : ℝ ↦ u ^ (ν - 1) / (u ^ ν) ^ 2) (Icc η ρ) :=
    (continuous_pow _).continuousOn.div ((continuous_pow ν).pow 2).continuousOn
      (fun u hu ↦ pow_ne_zero _ (pow_ne_zero _ (by linarith [hu.1])))
  have hgc' : ContinuousOn (fun s : ℝ ↦ C / c ^ 2 * ((s0 - s) ^ (ν - 1) / ((s0 - s) ^ ν) ^ 2))
      (Icc (s0 - ρ) (s0 - η)) :=
    continuousOn_const.mul (hgc.comp (continuous_sub_left s0).continuousOn
      (fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩))
  calc ∫ s in (s0 - ρ)..(s0 - η), |f' s| / f s ^ 2
      ≤ ∫ s in (s0 - ρ)..(s0 - η), C / c ^ 2 * ((s0 - s) ^ (ν - 1) / ((s0 - s) ^ ν) ^ 2) := by
        refine intervalIntegral.integral_mono_on hle hint (hgc'.intervalIntegrable_of_Icc hle)
          fun s hs ↦ ?_
        have hu : 0 < s0 - s := by linarith [hs.2]
        have habs : |s - s0| = s0 - s := by rw [abs_sub_comm]; exact abs_of_pos hu
        have h1 := hflow s hs
        have h2 := hf'up s hs
        rw [habs] at h1 h2
        exact abs_div_sq_le_of_crossing hc hu h1 h2
    _ = C / c ^ 2 * ∫ u in η..ρ, u ^ (ν - 1) / (u ^ ν) ^ 2 := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (ν - 1) / (u ^ ν) ^ 2) s0]
        simp only [sub_sub_cancel]
    _ ≤ C / c ^ 2 * ((η ^ ν)⁻¹ / ν) :=
        mul_le_mul_of_nonneg_left (integral_pow_div_sq_le hν hη hηρ) (by positivity)

/-- Away from the crossing: `∫_a^b |f'|/f² ≤ (b - a)·B/η₀²` where `|f'| ≤ B`, `|f| ≥ η₀ > 0`. -/
theorem var_away_le {f f' : ℝ → ℝ} {a b B η0 : ℝ} (hab : a ≤ b) (hη0 : 0 < η0)
    (hB : ∀ s ∈ Icc a b, |f' s| ≤ B) (hf : ∀ s ∈ Icc a b, η0 ≤ |f s|)
    (hint : IntervalIntegrable (fun s ↦ |f' s| / f s ^ 2) volume a b) :
    ∫ s in a..b, |f' s| / f s ^ 2 ≤ (b - a) * (B / η0 ^ 2) := by
  calc ∫ s in a..b, |f' s| / f s ^ 2 ≤ ∫ _ in a..b, B / η0 ^ 2 := by
        refine intervalIntegral.integral_mono_on hab hint intervalIntegrable_const fun s hs ↦ ?_
        have hsq : η0 ^ 2 ≤ f s ^ 2 := by
          rw [← sq_abs (f s)]; exact pow_le_pow_left₀ hη0.le (hf s hs) 2
        exact div_le_div₀ ((abs_nonneg _).trans (hB s hs)) (hB s hs) (pow_pos hη0 2) hsq
    _ = (b - a) * (B / η0 ^ 2) := by rw [intervalIntegral.integral_const, smul_eq_mul]

/-- **Corollary `rates`, one crossing.** A zero `s₀` of order `ν` of `f` (`c|s-s₀|^ν ≤ |f|`,
`|f'| ≤ C|s-s₀|^{ν-1}` on `[s₀-ρ, s₀+ρ] ⊆ [0,1]`, `|f| ≥ η₀` farther away), coupling vanishing to order
`r` (`‖α‖ ≤ K|s-s₀|^r`). With `δ = cη^ν ≤ η₀`, Lemma `osc` on the partition
`0 ≤ s₀-η ≤ s₀+η ≤ 1` gives the sublevel term `2η·Kη^r`, `N = 2`, and `Var(1/f) ≤ 2((C/c²)η^{-ν}/ν + B/η₀²)`. -/
theorem osc_crossing_bound {T A K C c B η0 ρ η r s0 : ℝ} {ν : ℕ} (hν : 1 ≤ ν) (hT : 0 < T)
    (hc : 0 < c) (hC : 0 ≤ C) (hK : 0 ≤ K) (hη0 : 0 < η0) (hη : 0 < η) (hηρ : η ≤ ρ)
    (hr : 0 ≤ r) (hs0l : 0 ≤ s0 - ρ) (hs0r : s0 + ρ ≤ 1) (hδη0 : c * η ^ ν ≤ η0)
    {Φ f f' y : ℝ → ℝ} {α α' : ℝ → ℂ} {G G' : ℝ → 𝕄}
    (hΦ : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt Φ (f s) s)
    (hf : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt f (f' s) s) (hf'c : ContinuousOn f' (Icc 0 1))
    (hα : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt α (α' s) s) (hα'c : ContinuousOn α' (Icc 0 1))
    (hG : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt G (G' s) s) (hG'c : ContinuousOn G' (Icc 0 1))
    (hyc : ContinuousOn y (Icc 0 1)) (hG'y : ∀ s ∈ Icc (0:ℝ) 1, ‖G' s‖ ≤ y s)
    (hαA : ∀ s ∈ Icc (0:ℝ) 1, ‖α s‖ ≤ A) (hG1 : ∀ s ∈ Icc (0:ℝ) 1, ‖G s‖ ≤ 1)
    (hflow : ∀ s ∈ Icc (s0 - ρ) (s0 + ρ), c * |s - s0| ^ ν ≤ |f s|)
    (hf'up : ∀ s ∈ Icc (s0 - ρ) (s0 + ρ), |f' s| ≤ C * |s - s0| ^ (ν - 1))
    (hfaway : ∀ s ∈ Icc (0:ℝ) 1, ρ ≤ |s - s0| → η0 ≤ |f s|)
    (hf'B : ∀ s ∈ Icc (0:ℝ) 1, |f' s| ≤ B)
    (hαK : ∀ s ∈ Icc (s0 - ρ) (s0 + ρ), s ∈ Icc (0:ℝ) 1 → ‖α s‖ ≤ K * |s - s0| ^ r) :
    ‖∫ s in (0:ℝ)..1, (Complex.exp (I * T * Φ s) * α s) • G s‖ ≤
      2 * η * (K * η ^ r) +
      (4 * A + (∫ s in (0:ℝ)..1, ‖α' s‖) + A * ∫ s in (0:ℝ)..1, y s) / (T * (c * η ^ ν)) +
      A / T * ((C / c ^ 2 * ((η ^ ν)⁻¹ / ν) + B / η0 ^ 2) +
        (C / c ^ 2 * ((η ^ ν)⁻¹ / ν) + B / η0 ^ 2)) := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hαA 0 ⟨le_rfl, zero_le_one⟩)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hf'B 0 ⟨le_rfl, zero_le_one⟩)
  have hδ : 0 < c * η ^ ν := mul_pos hc (pow_pos hη _)
  set x : ℕ → ℝ := fun i ↦ if i = 0 then 0 else if i = 1 then s0 - η else
    if i = 2 then s0 + η else 1 with hxdef
  have hx0 : x 0 = 0 := by simp [hxdef]
  have hx1 : x 1 = s0 - η := by simp [hxdef]
  have hx2 : x 2 = s0 + η := by simp [hxdef]
  have hx3 : x 3 = 1 := by simp [hxdef]
  have hxm : ∀ i < 3, x i ≤ x (i + 1) := by
    intro i hi
    interval_cases i
    · rw [hx0, zero_add, hx1]; linarith
    · rw [hx1, hx2]; linarith
    · rw [hx2, hx3]; linarith
  -- `|f| ≥ δ` on the two outer pieces
  have hbig : ∀ s ∈ Icc (0:ℝ) 1, η ≤ |s - s0| → c * η ^ ν ≤ |f s| := by
    intro s hs hηs
    by_cases hρs : ρ ≤ |s - s0|
    · exact hδη0.trans (hfaway s hs hρs)
    · push_neg at hρs
      have hsr : s ∈ Icc (s0 - ρ) (s0 + ρ) := by
        rw [abs_lt] at hρs; exact ⟨by linarith, by linarith⟩
      exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη.le hηs ν) hc.le)
        (hflow s hsr)
  have hfδ : ∀ i ∈ ({0, 2} : Finset ℕ), ∀ s ∈ Icc (x i) (x (i + 1)), c * η ^ ν ≤ |f s| := by
    intro i hi s hs
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [hx0, zero_add, hx1] at hs
      refine hbig s ⟨hs.1, by linarith [hs.2]⟩ ?_
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hs.2])]; linarith [hs.2]
    · rw [Finset.mem_singleton.mp hi, hx2, hx3] at hs
      refine hbig s ⟨by linarith [hs.1], hs.2⟩ ?_
      rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.1]
  have h := osc_pieces_bound hT hδ hx0 hx3 hxm {0, 2} hΦ hf hf'c hα hα'c hG hG'c hyc hG'y
    hfδ hαA hG1
  have hbadset : (Finset.range 3).filter (· ∉ ({0, 2} : Finset ℕ)) = {1} := by decide
  have hgoodset : (Finset.range 3).filter (· ∈ ({0, 2} : Finset ℕ)) = {0, 2} := by decide
  rw [hbadset, hgoodset, Finset.sum_singleton, Finset.sum_pair (by norm_num),
    show ({0, 2} : Finset ℕ).card = 2 by decide] at h
  simp only [Nat.reduceAdd] at h
  rw [hx0, hx1, hx2, hx3] at h
  have e : (2:ℝ) * ((2:ℕ):ℝ) * A = 4 * A := by norm_num
  rw [e] at h
  -- the sublevel piece
  have hbadI : ∫ s in (s0 - η)..(s0 + η), ‖α s‖ ≤ 2 * η * (K * η ^ r) := by
    have hle : s0 - η ≤ s0 + η := by linarith
    calc ∫ s in (s0 - η)..(s0 + η), ‖α s‖ ≤ ∫ _ in (s0 - η)..(s0 + η), K * η ^ r := by
          refine intervalIntegral.integral_mono_on hle ?_ intervalIntegrable_const fun s hs ↦ ?_
          · refine ContinuousOn.intervalIntegrable_of_Icc hle ?_
            exact fun s hs' ↦ ContinuousWithinAt.norm
              (hα s ⟨by linarith [hs'.1], by linarith [hs'.2]⟩).continuousAt.continuousWithinAt
          · have hsr : s ∈ Icc (s0 - ρ) (s0 + ρ) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
            refine (hαK s hsr ⟨by linarith [hs.1], by linarith [hs.2]⟩).trans (mul_le_mul_of_nonneg_left ?_ hK)
            exact Real.rpow_le_rpow (abs_nonneg _)
              (abs_sub_le_iff.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩) hr
      _ = 2 * η * (K * η ^ r) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  -- `Var(1/f)` on the two components
  have hvc : ∀ a b, 0 ≤ a → b ≤ 1 → a ≤ b → (∀ s ∈ Icc a b, f s ≠ 0) →
      IntervalIntegrable (fun s ↦ |f' s| / f s ^ 2) volume a b := by
    intro a b ha hb hab hne
    refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
    have hsub : Icc a b ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ha hb
    have hfc : ContinuousOn f (Icc a b) := fun s hs ↦
      (hf s (hsub hs)).continuousAt.continuousWithinAt
    exact ((hf'c.mono hsub).abs).div (hfc.pow 2) (fun s hs ↦ pow_ne_zero 2 (hne s hs))
  have hne : ∀ s ∈ Icc (0:ℝ) 1, η ≤ |s - s0| → f s ≠ 0 := fun s hs hηs h0 ↦ by
    have := hbig s hs hηs; rw [h0, abs_zero] at this; linarith
  have hv0 : ∫ s in (0:ℝ)..(s0 - η), |f' s| / f s ^ 2 ≤
      C / c ^ 2 * ((η ^ ν)⁻¹ / ν) + B / η0 ^ 2 := by
    have hne0 : ∀ s ∈ Icc (0:ℝ) (s0 - η), f s ≠ 0 := fun s hs ↦
      hne s ⟨hs.1, by linarith [hs.2]⟩
        (by rw [abs_sub_comm, abs_of_nonneg (by linarith [hs.2])]; linarith [hs.2])
    have i1 := hvc 0 (s0 - ρ) le_rfl (by linarith) hs0l
      (fun s hs ↦ hne0 s ⟨hs.1, by linarith [hs.2]⟩)
    have i2 := hvc (s0 - ρ) (s0 - η) hs0l (by linarith) (by linarith)
      (fun s hs ↦ hne0 s ⟨by linarith [hs.1], hs.2⟩)
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
    have hA1 := var_away_le (f := f) (f' := f') (B := B) hs0l hη0
      (fun s hs ↦ hf'B s ⟨hs.1, by linarith [hs.2]⟩)
      (fun s hs ↦ hfaway s ⟨hs.1, by linarith [hs.2]⟩
        (by rw [abs_sub_comm, abs_of_nonneg (by linarith [hs.2])]; linarith [hs.2])) i1
    have hA2 := var_left_le hν hc hC hη hηρ
      (fun s hs ↦ hflow s ⟨hs.1, by linarith [hs.2]⟩)
      (fun s hs ↦ hf'up s ⟨hs.1, by linarith [hs.2]⟩) i2
    have hBη : 0 ≤ B / η0 ^ 2 := div_nonneg hB0 (pow_nonneg hη0.le 2)
    have : (s0 - ρ - 0) * (B / η0 ^ 2) ≤ B / η0 ^ 2 := by
      have : s0 - ρ - 0 ≤ 1 := by linarith
      nlinarith
    linarith
  have hv2 : ∫ s in (s0 + η)..1, |f' s| / f s ^ 2 ≤
      C / c ^ 2 * ((η ^ ν)⁻¹ / ν) + B / η0 ^ 2 := by
    have hne2 : ∀ s ∈ Icc (s0 + η) 1, f s ≠ 0 := fun s hs ↦
      hne s ⟨by linarith [hs.1], hs.2⟩ (by rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.1])
    have i1 := hvc (s0 + η) (s0 + ρ) (by linarith) hs0r (by linarith)
      (fun s hs ↦ hne2 s ⟨hs.1, by linarith [hs.2]⟩)
    have i2 := hvc (s0 + ρ) 1 (by linarith) le_rfl hs0r
      (fun s hs ↦ hne2 s ⟨by linarith [hs.1], hs.2⟩)
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
    have hA1 := var_right_le hν hc hC hη hηρ
      (fun s hs ↦ hflow s ⟨by linarith [hs.1], hs.2⟩)
      (fun s hs ↦ hf'up s ⟨by linarith [hs.1], hs.2⟩) i1
    have hA2 := var_away_le (f := f) (f' := f') (B := B) hs0r hη0
      (fun s hs ↦ hf'B s ⟨by linarith [hs.1], hs.2⟩)
      (fun s hs ↦ hfaway s ⟨by linarith [hs.1], hs.2⟩
        (by rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.1])) i2
    have hBη : 0 ≤ B / η0 ^ 2 := div_nonneg hB0 (pow_nonneg hη0.le 2)
    have : (1 - (s0 + ρ)) * (B / η0 ^ 2) ≤ B / η0 ^ 2 := by
      have : 1 - (s0 + ρ) ≤ 1 := by linarith
      nlinarith
    linarith
  exact h.trans (add_le_add (add_le_add hbadI le_rfl)
    (mul_le_mul_of_nonneg_left (add_le_add hv0 hv2) (div_nonneg hA0 hT.le)))

/-- `osc_crossing_bound` for a crossing at the left end, `s₀ = 0`: the partition `0 ≤ s₀ + η ≤ 1`, one good piece. -/
theorem osc_crossing_bound_left {T A K C c B η0 ρ η r s0 : ℝ} {ν : ℕ} (hν : 1 ≤ ν) (hT : 0 < T)
    (hc : 0 < c) (hC : 0 ≤ C) (hK : 0 ≤ K) (hη0 : 0 < η0) (hη : 0 < η) (hηρ : η ≤ ρ)
    (hr : 0 ≤ r) (hs00 : s0 = 0) (hs0r : s0 + ρ ≤ 1) (hδη0 : c * η ^ ν ≤ η0)
    {Φ f f' y : ℝ → ℝ} {α α' : ℝ → ℂ} {G G' : ℝ → 𝕄}
    (hΦ : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt Φ (f s) s)
    (hf : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt f (f' s) s) (hf'c : ContinuousOn f' (Icc 0 1))
    (hα : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt α (α' s) s) (hα'c : ContinuousOn α' (Icc 0 1))
    (hG : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt G (G' s) s) (hG'c : ContinuousOn G' (Icc 0 1))
    (hyc : ContinuousOn y (Icc 0 1)) (hG'y : ∀ s ∈ Icc (0:ℝ) 1, ‖G' s‖ ≤ y s)
    (hαA : ∀ s ∈ Icc (0:ℝ) 1, ‖α s‖ ≤ A) (hG1 : ∀ s ∈ Icc (0:ℝ) 1, ‖G s‖ ≤ 1)
    (hflow : ∀ s ∈ Icc (s0 - ρ) (s0 + ρ), c * |s - s0| ^ ν ≤ |f s|)
    (hf'up : ∀ s ∈ Icc (s0 - ρ) (s0 + ρ), |f' s| ≤ C * |s - s0| ^ (ν - 1))
    (hfaway : ∀ s ∈ Icc (0:ℝ) 1, ρ ≤ |s - s0| → η0 ≤ |f s|)
    (hf'B : ∀ s ∈ Icc (0:ℝ) 1, |f' s| ≤ B)
    (hαK : ∀ s ∈ Icc (s0 - ρ) (s0 + ρ), s ∈ Icc (0:ℝ) 1 → ‖α s‖ ≤ K * |s - s0| ^ r) :
    ‖∫ s in (0:ℝ)..1, (Complex.exp (I * T * Φ s) * α s) • G s‖ ≤
      2 * η * (K * η ^ r) +
      (4 * A + (∫ s in (0:ℝ)..1, ‖α' s‖) + A * ∫ s in (0:ℝ)..1, y s) / (T * (c * η ^ ν)) +
      A / T * ((C / c ^ 2 * ((η ^ ν)⁻¹ / ν) + B / η0 ^ 2) +
        (C / c ^ 2 * ((η ^ ν)⁻¹ / ν) + B / η0 ^ 2)) := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hαA 0 ⟨le_rfl, zero_le_one⟩)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hf'B 0 ⟨le_rfl, zero_le_one⟩)
  have hδ : 0 < c * η ^ ν := mul_pos hc (pow_pos hη _)
  have hbig : ∀ s ∈ Icc (0:ℝ) 1, η ≤ |s - s0| → c * η ^ ν ≤ |f s| := by
    intro s hs hηs
    by_cases hρs : ρ ≤ |s - s0|
    · exact hδη0.trans (hfaway s hs hρs)
    · push_neg at hρs
      have hsr : s ∈ Icc (s0 - ρ) (s0 + ρ) := by
        rw [abs_lt] at hρs; exact ⟨by linarith, by linarith⟩
      exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη.le hηs ν) hc.le)
        (hflow s hsr)
  have hvc : ∀ a b, 0 ≤ a → b ≤ 1 → a ≤ b → (∀ s ∈ Icc a b, f s ≠ 0) →
      IntervalIntegrable (fun s ↦ |f' s| / f s ^ 2) volume a b := by
    intro a b ha hb hab hne
    refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
    have hsub : Icc a b ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ha hb
    have hfc : ContinuousOn f (Icc a b) := fun s hs ↦
      (hf s (hsub hs)).continuousAt.continuousWithinAt
    exact ((hf'c.mono hsub).abs).div (hfc.pow 2) (fun s hs ↦ pow_ne_zero 2 (hne s hs))
  have hne : ∀ s ∈ Icc (0:ℝ) 1, η ≤ |s - s0| → f s ≠ 0 := fun s hs hηs h0 ↦ by
    have := hbig s hs hηs; rw [h0, abs_zero] at this; linarith
  have hBη : 0 ≤ B / η0 ^ 2 := div_nonneg hB0 (pow_nonneg hη0.le 2)
  have hX : 0 ≤ C / c ^ 2 * ((η ^ ν)⁻¹ / ν) + B / η0 ^ 2 := by
    have : 0 ≤ C / c ^ 2 * ((η ^ ν)⁻¹ / ν) := by positivity
    linarith
  have hKη : 0 ≤ η * (K * η ^ r) := mul_nonneg hη.le (mul_nonneg hK (Real.rpow_nonneg hη.le r))
  have hmid : (2 * A + (∫ s in (0:ℝ)..1, ‖α' s‖) + A * ∫ s in (0:ℝ)..1, y s) / (T * (c * η ^ ν)) ≤
      (4 * A + (∫ s in (0:ℝ)..1, ‖α' s‖) + A * ∫ s in (0:ℝ)..1, y s) / (T * (c * η ^ ν)) :=
    div_le_div_of_nonneg_right (by linarith) (mul_pos hT hδ).le
  have hαc : ∀ a b, 0 ≤ a → b ≤ 1 → a ≤ b → IntervalIntegrable (fun s ↦ ‖α s‖) volume a b := by
    intro a b ha hb hab
    refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
    exact fun s hs' ↦ ContinuousWithinAt.norm
      (hα s ⟨by linarith [hs'.1], by linarith [hs'.2]⟩).continuousAt.continuousWithinAt
  set x : ℕ → ℝ := fun i ↦ if i = 0 then 0 else if i = 1 then s0 + η else 1 with hxdef
  have hx0 : x 0 = 0 := by simp [hxdef]
  have hx1 : x 1 = s0 + η := by simp [hxdef]
  have hx2 : x 2 = 1 := by simp [hxdef]
  have hxm : ∀ i < 2, x i ≤ x (i + 1) := by
    intro i hi
    interval_cases i
    · rw [hx0, zero_add, hx1]; linarith
    · rw [hx1, hx2]; linarith
  have hfδ : ∀ i ∈ ({1} : Finset ℕ), ∀ s ∈ Icc (x i) (x (i + 1)), c * η ^ ν ≤ |f s| := by
    intro i hi s hs
    rw [Finset.mem_singleton.mp hi, hx1, hx2] at hs
    refine hbig s ⟨by linarith [hs.1], hs.2⟩ ?_
    rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.1]
  have h := osc_pieces_bound hT hδ hx0 hx2 hxm {1} hΦ hf hf'c hα hα'c hG hG'c hyc hG'y
    hfδ hαA hG1
  have hbadset : (Finset.range 2).filter (· ∉ ({1} : Finset ℕ)) = {0} := by decide
  have hgoodset : (Finset.range 2).filter (· ∈ ({1} : Finset ℕ)) = {1} := by decide
  rw [hbadset, hgoodset, Finset.sum_singleton, Finset.sum_singleton, Finset.card_singleton] at h
  simp only [Nat.reduceAdd, Nat.cast_one, mul_one] at h
  rw [hx0, hx1, hx2] at h
  have hbadI : ∫ s in (0:ℝ)..(s0 + η), ‖α s‖ ≤ η * (K * η ^ r) := by
    have hle : (0:ℝ) ≤ s0 + η := by linarith
    calc ∫ s in (0:ℝ)..(s0 + η), ‖α s‖ ≤ ∫ _ in (0:ℝ)..(s0 + η), K * η ^ r := by
          refine intervalIntegral.integral_mono_on hle (hαc 0 (s0 + η) le_rfl (by linarith) hle)
            intervalIntegrable_const fun s hs ↦ ?_
          have hsr : s ∈ Icc (s0 - ρ) (s0 + ρ) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
          refine (hαK s hsr ⟨by linarith [hs.1], by linarith [hs.2]⟩).trans (mul_le_mul_of_nonneg_left ?_ hK)
          exact Real.rpow_le_rpow (abs_nonneg _)
            (abs_sub_le_iff.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩) hr
      _ = η * (K * η ^ r) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; rw [hs00]; ring
  have hv2 : ∫ s in (s0 + η)..1, |f' s| / f s ^ 2 ≤
      C / c ^ 2 * ((η ^ ν)⁻¹ / ν) + B / η0 ^ 2 := by
    have hne2 : ∀ s ∈ Icc (s0 + η) 1, f s ≠ 0 := fun s hs ↦
      hne s ⟨by linarith [hs.1], hs.2⟩ (by rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.1])
    have i1 := hvc (s0 + η) (s0 + ρ) (by linarith) hs0r (by linarith)
      (fun s hs ↦ hne2 s ⟨hs.1, by linarith [hs.2]⟩)
    have i2 := hvc (s0 + ρ) 1 (by linarith) le_rfl hs0r
      (fun s hs ↦ hne2 s ⟨by linarith [hs.1], hs.2⟩)
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
    have hA1 := var_right_le hν hc hC hη hηρ
      (fun s hs ↦ hflow s ⟨by linarith [hs.1], hs.2⟩)
      (fun s hs ↦ hf'up s ⟨by linarith [hs.1], hs.2⟩) i1
    have hA2 := var_away_le (f := f) (f' := f') (B := B) hs0r hη0
      (fun s hs ↦ hf'B s ⟨by linarith [hs.1], hs.2⟩)
      (fun s hs ↦ hfaway s ⟨by linarith [hs.1], hs.2⟩
        (by rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.1])) i2
    have : (1 - (s0 + ρ)) * (B / η0 ^ 2) ≤ B / η0 ^ 2 := by
      have : 1 - (s0 + ρ) ≤ 1 := by linarith
      nlinarith
    linarith
  have h3 : A / T * ∫ s in (s0 + η)..1, |f' s| / f s ^ 2 ≤
      A / T * ((C / c ^ 2 * ((η ^ ν)⁻¹ / ν) + B / η0 ^ 2) + (C / c ^ 2 * ((η ^ ν)⁻¹ / ν) + B / η0 ^ 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hA0 hT.le)
  linarith

/-- `osc_crossing_bound` for a crossing at the right end, `s₀ = 1`: the partition `0 ≤ s₀ - η ≤ 1`, one good piece. -/
theorem osc_crossing_bound_right {T A K C c B η0 ρ η r s0 : ℝ} {ν : ℕ} (hν : 1 ≤ ν) (hT : 0 < T)
    (hc : 0 < c) (hC : 0 ≤ C) (hK : 0 ≤ K) (hη0 : 0 < η0) (hη : 0 < η) (hηρ : η ≤ ρ)
    (hr : 0 ≤ r) (hs0l : 0 ≤ s0 - ρ) (hs01 : s0 = 1) (hδη0 : c * η ^ ν ≤ η0)
    {Φ f f' y : ℝ → ℝ} {α α' : ℝ → ℂ} {G G' : ℝ → 𝕄}
    (hΦ : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt Φ (f s) s)
    (hf : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt f (f' s) s) (hf'c : ContinuousOn f' (Icc 0 1))
    (hα : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt α (α' s) s) (hα'c : ContinuousOn α' (Icc 0 1))
    (hG : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt G (G' s) s) (hG'c : ContinuousOn G' (Icc 0 1))
    (hyc : ContinuousOn y (Icc 0 1)) (hG'y : ∀ s ∈ Icc (0:ℝ) 1, ‖G' s‖ ≤ y s)
    (hαA : ∀ s ∈ Icc (0:ℝ) 1, ‖α s‖ ≤ A) (hG1 : ∀ s ∈ Icc (0:ℝ) 1, ‖G s‖ ≤ 1)
    (hflow : ∀ s ∈ Icc (s0 - ρ) (s0 + ρ), c * |s - s0| ^ ν ≤ |f s|)
    (hf'up : ∀ s ∈ Icc (s0 - ρ) (s0 + ρ), |f' s| ≤ C * |s - s0| ^ (ν - 1))
    (hfaway : ∀ s ∈ Icc (0:ℝ) 1, ρ ≤ |s - s0| → η0 ≤ |f s|)
    (hf'B : ∀ s ∈ Icc (0:ℝ) 1, |f' s| ≤ B)
    (hαK : ∀ s ∈ Icc (s0 - ρ) (s0 + ρ), s ∈ Icc (0:ℝ) 1 → ‖α s‖ ≤ K * |s - s0| ^ r) :
    ‖∫ s in (0:ℝ)..1, (Complex.exp (I * T * Φ s) * α s) • G s‖ ≤
      2 * η * (K * η ^ r) +
      (4 * A + (∫ s in (0:ℝ)..1, ‖α' s‖) + A * ∫ s in (0:ℝ)..1, y s) / (T * (c * η ^ ν)) +
      A / T * ((C / c ^ 2 * ((η ^ ν)⁻¹ / ν) + B / η0 ^ 2) +
        (C / c ^ 2 * ((η ^ ν)⁻¹ / ν) + B / η0 ^ 2)) := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hαA 0 ⟨le_rfl, zero_le_one⟩)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hf'B 0 ⟨le_rfl, zero_le_one⟩)
  have hδ : 0 < c * η ^ ν := mul_pos hc (pow_pos hη _)
  have hbig : ∀ s ∈ Icc (0:ℝ) 1, η ≤ |s - s0| → c * η ^ ν ≤ |f s| := by
    intro s hs hηs
    by_cases hρs : ρ ≤ |s - s0|
    · exact hδη0.trans (hfaway s hs hρs)
    · push_neg at hρs
      have hsr : s ∈ Icc (s0 - ρ) (s0 + ρ) := by
        rw [abs_lt] at hρs; exact ⟨by linarith, by linarith⟩
      exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη.le hηs ν) hc.le)
        (hflow s hsr)
  have hvc : ∀ a b, 0 ≤ a → b ≤ 1 → a ≤ b → (∀ s ∈ Icc a b, f s ≠ 0) →
      IntervalIntegrable (fun s ↦ |f' s| / f s ^ 2) volume a b := by
    intro a b ha hb hab hne
    refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
    have hsub : Icc a b ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ha hb
    have hfc : ContinuousOn f (Icc a b) := fun s hs ↦
      (hf s (hsub hs)).continuousAt.continuousWithinAt
    exact ((hf'c.mono hsub).abs).div (hfc.pow 2) (fun s hs ↦ pow_ne_zero 2 (hne s hs))
  have hne : ∀ s ∈ Icc (0:ℝ) 1, η ≤ |s - s0| → f s ≠ 0 := fun s hs hηs h0 ↦ by
    have := hbig s hs hηs; rw [h0, abs_zero] at this; linarith
  have hBη : 0 ≤ B / η0 ^ 2 := div_nonneg hB0 (pow_nonneg hη0.le 2)
  have hX : 0 ≤ C / c ^ 2 * ((η ^ ν)⁻¹ / ν) + B / η0 ^ 2 := by
    have : 0 ≤ C / c ^ 2 * ((η ^ ν)⁻¹ / ν) := by positivity
    linarith
  have hKη : 0 ≤ η * (K * η ^ r) := mul_nonneg hη.le (mul_nonneg hK (Real.rpow_nonneg hη.le r))
  have hmid : (2 * A + (∫ s in (0:ℝ)..1, ‖α' s‖) + A * ∫ s in (0:ℝ)..1, y s) / (T * (c * η ^ ν)) ≤
      (4 * A + (∫ s in (0:ℝ)..1, ‖α' s‖) + A * ∫ s in (0:ℝ)..1, y s) / (T * (c * η ^ ν)) :=
    div_le_div_of_nonneg_right (by linarith) (mul_pos hT hδ).le
  have hαc : ∀ a b, 0 ≤ a → b ≤ 1 → a ≤ b → IntervalIntegrable (fun s ↦ ‖α s‖) volume a b := by
    intro a b ha hb hab
    refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
    exact fun s hs' ↦ ContinuousWithinAt.norm
      (hα s ⟨by linarith [hs'.1], by linarith [hs'.2]⟩).continuousAt.continuousWithinAt
  set x : ℕ → ℝ := fun i ↦ if i = 0 then 0 else if i = 1 then s0 - η else 1 with hxdef
  have hx0 : x 0 = 0 := by simp [hxdef]
  have hx1 : x 1 = s0 - η := by simp [hxdef]
  have hx2 : x 2 = 1 := by simp [hxdef]
  have hxm : ∀ i < 2, x i ≤ x (i + 1) := by
    intro i hi
    interval_cases i
    · rw [hx0, zero_add, hx1]; linarith
    · rw [hx1, hx2]; linarith
  have hfδ : ∀ i ∈ ({0} : Finset ℕ), ∀ s ∈ Icc (x i) (x (i + 1)), c * η ^ ν ≤ |f s| := by
    intro i hi s hs
    rw [Finset.mem_singleton.mp hi, hx0, zero_add, hx1] at hs
    refine hbig s ⟨hs.1, by linarith [hs.2]⟩ ?_
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hs.2])]; linarith [hs.2]
  have h := osc_pieces_bound hT hδ hx0 hx2 hxm {0} hΦ hf hf'c hα hα'c hG hG'c hyc hG'y
    hfδ hαA hG1
  have hbadset : (Finset.range 2).filter (· ∉ ({0} : Finset ℕ)) = {1} := by decide
  have hgoodset : (Finset.range 2).filter (· ∈ ({0} : Finset ℕ)) = {0} := by decide
  rw [hbadset, hgoodset, Finset.sum_singleton, Finset.sum_singleton, Finset.card_singleton] at h
  simp only [Nat.reduceAdd, Nat.cast_one, mul_one, zero_add] at h
  rw [hx0, hx1, hx2] at h
  have hbadI : ∫ s in (s0 - η)..1, ‖α s‖ ≤ η * (K * η ^ r) := by
    have hle : s0 - η ≤ 1 := by linarith
    calc ∫ s in (s0 - η)..1, ‖α s‖ ≤ ∫ _ in (s0 - η)..1, K * η ^ r := by
          refine intervalIntegral.integral_mono_on hle (hαc (s0 - η) 1 (by linarith) le_rfl hle)
            intervalIntegrable_const fun s hs ↦ ?_
          have hsr : s ∈ Icc (s0 - ρ) (s0 + ρ) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
          refine (hαK s hsr ⟨by linarith [hs.1], by linarith [hs.2]⟩).trans (mul_le_mul_of_nonneg_left ?_ hK)
          exact Real.rpow_le_rpow (abs_nonneg _)
            (abs_sub_le_iff.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩) hr
      _ = η * (K * η ^ r) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; rw [hs01]; ring
  have hv0 : ∫ s in (0:ℝ)..(s0 - η), |f' s| / f s ^ 2 ≤
      C / c ^ 2 * ((η ^ ν)⁻¹ / ν) + B / η0 ^ 2 := by
    have hne0 : ∀ s ∈ Icc (0:ℝ) (s0 - η), f s ≠ 0 := fun s hs ↦
      hne s ⟨hs.1, by linarith [hs.2]⟩
        (by rw [abs_sub_comm, abs_of_nonneg (by linarith [hs.2])]; linarith [hs.2])
    have i1 := hvc 0 (s0 - ρ) le_rfl (by linarith) hs0l
      (fun s hs ↦ hne0 s ⟨hs.1, by linarith [hs.2]⟩)
    have i2 := hvc (s0 - ρ) (s0 - η) hs0l (by linarith) (by linarith)
      (fun s hs ↦ hne0 s ⟨by linarith [hs.1], hs.2⟩)
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
    have hA1 := var_away_le (f := f) (f' := f') (B := B) hs0l hη0
      (fun s hs ↦ hf'B s ⟨hs.1, by linarith [hs.2]⟩)
      (fun s hs ↦ hfaway s ⟨hs.1, by linarith [hs.2]⟩
        (by rw [abs_sub_comm, abs_of_nonneg (by linarith [hs.2])]; linarith [hs.2])) i1
    have hA2 := var_left_le hν hc hC hη hηρ
      (fun s hs ↦ hflow s ⟨hs.1, by linarith [hs.2]⟩)
      (fun s hs ↦ hf'up s ⟨hs.1, by linarith [hs.2]⟩) i2
    have : (s0 - ρ - 0) * (B / η0 ^ 2) ≤ B / η0 ^ 2 := by
      have : s0 - ρ - 0 ≤ 1 := by linarith
      nlinarith
    linarith
  have h3 : A / T * ∫ s in (0:ℝ)..(s0 - η), |f' s| / f s ^ 2 ≤
      A / T * ((C / c ^ 2 * ((η ^ ν)⁻¹ / ν) + B / η0 ^ 2) + (C / c ^ 2 * ((η ^ ν)⁻¹ / ν) + B / η0 ^ 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hA0 hT.le)
  linarith

/-- **`osc_crossing_bound` for a crossing anywhere in `[0, 1]`**: either the `ρ`-neighbourhood of `s₀` stays inside
`[0, 1]` on each side, or `s₀` is the corresponding end point. -/
theorem osc_crossing_bound_Icc {T A K C c B η0 ρ η r s0 : ℝ} {ν : ℕ} (hν : 1 ≤ ν) (hT : 0 < T)
    (hc : 0 < c) (hC : 0 ≤ C) (hK : 0 ≤ K) (hη0 : 0 < η0) (hη : 0 < η) (hηρ : η ≤ ρ)
    (hr : 0 ≤ r) (hs0l : 0 ≤ s0 - ρ ∨ s0 = 0) (hs0r : s0 + ρ ≤ 1 ∨ s0 = 1) (hδη0 : c * η ^ ν ≤ η0)
    {Φ f f' y : ℝ → ℝ} {α α' : ℝ → ℂ} {G G' : ℝ → 𝕄}
    (hΦ : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt Φ (f s) s)
    (hf : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt f (f' s) s) (hf'c : ContinuousOn f' (Icc 0 1))
    (hα : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt α (α' s) s) (hα'c : ContinuousOn α' (Icc 0 1))
    (hG : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt G (G' s) s) (hG'c : ContinuousOn G' (Icc 0 1))
    (hyc : ContinuousOn y (Icc 0 1)) (hG'y : ∀ s ∈ Icc (0:ℝ) 1, ‖G' s‖ ≤ y s)
    (hαA : ∀ s ∈ Icc (0:ℝ) 1, ‖α s‖ ≤ A) (hG1 : ∀ s ∈ Icc (0:ℝ) 1, ‖G s‖ ≤ 1)
    (hflow : ∀ s ∈ Icc (s0 - ρ) (s0 + ρ), c * |s - s0| ^ ν ≤ |f s|)
    (hf'up : ∀ s ∈ Icc (s0 - ρ) (s0 + ρ), |f' s| ≤ C * |s - s0| ^ (ν - 1))
    (hfaway : ∀ s ∈ Icc (0:ℝ) 1, ρ ≤ |s - s0| → η0 ≤ |f s|)
    (hf'B : ∀ s ∈ Icc (0:ℝ) 1, |f' s| ≤ B)
    (hαK : ∀ s ∈ Icc (s0 - ρ) (s0 + ρ), s ∈ Icc (0:ℝ) 1 → ‖α s‖ ≤ K * |s - s0| ^ r) :
    ‖∫ s in (0:ℝ)..1, (Complex.exp (I * T * Φ s) * α s) • G s‖ ≤
      2 * η * (K * η ^ r) +
      (4 * A + (∫ s in (0:ℝ)..1, ‖α' s‖) + A * ∫ s in (0:ℝ)..1, y s) / (T * (c * η ^ ν)) +
      A / T * ((C / c ^ 2 * ((η ^ ν)⁻¹ / ν) + B / η0 ^ 2) +
        (C / c ^ 2 * ((η ^ ν)⁻¹ / ν) + B / η0 ^ 2)) := by
  rcases hs0l with hl | hl <;> rcases hs0r with hR | hR
  · exact osc_crossing_bound hν hT hc hC hK hη0 hη hηρ hr hl hR hδη0 hΦ hf hf'c hα hα'c hG hG'c hyc hG'y
      hαA hG1 hflow hf'up hfaway hf'B hαK
  · exact osc_crossing_bound_right hν hT hc hC hK hη0 hη hηρ hr hl hR hδη0 hΦ hf hf'c hα hα'c hG hG'c hyc
      hG'y hαA hG1 hflow hf'up hfaway hf'B hαK
  · exact osc_crossing_bound_left hν hT hc hC hK hη0 hη hηρ hr hl hR hδη0 hΦ hf hf'c hα hα'c hG hG'c hyc
      hG'y hαA hG1 hflow hf'up hfaway hf'B hαK
  · exfalso; rw [hl] at hR; norm_num at hR

/-- **Corollary `rates`, the exponents.** With `η = T^{-1/(ν+r+1)}`, `η^{r+1} = T^{-(r+1)/(ν+r+1)}` and
`1/(T η^ν) = T^{-(r+1)/(ν+r+1)}`; and `1/T ≤ T^{-(r+1)/(ν+r+1)}` for `T ≥ 1`. -/
theorem crossing_rate_exponents {T r : ℝ} {ν : ℕ} (hT : 1 ≤ T) (hr : 0 ≤ r) :
    (T ^ (-(1 / (ν + r + 1))) : ℝ) ^ (r + 1) = T ^ (-((r + 1) / (ν + r + 1))) ∧
    1 / (T * (T ^ (-(1 / (ν + r + 1))) : ℝ) ^ ν) = T ^ (-((r + 1) / (ν + r + 1))) ∧
    1 / T ≤ T ^ (-((r + 1) / (ν + r + 1))) := by
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT
  have hD : 0 < (ν : ℝ) + r + 1 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.rpow_mul hT0.le]
    congr 1
    field_simp
  · have he : (1:ℝ) + -(1 / (ν + r + 1)) * ν = (r + 1) / (ν + r + 1) := by
      field_simp; ring
    have hne : (1:ℝ) + -(1 / (ν + r + 1)) * ν ≠ 0 := by rw [he]; positivity
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le, ← Real.rpow_one_add' hT0.le hne, he,
      one_div, ← Real.rpow_neg hT0.le]
  · rw [one_div, ← Real.rpow_neg_one]
    refine Real.rpow_le_rpow_of_exponent_le hT ?_
    rw [neg_le_neg_iff, div_le_one hD]
    have : (0:ℝ) ≤ ν := Nat.cast_nonneg _
    linarith

/-- **Corollary `rates`, one crossing, the rate.** With `η = T^{-1/(ν+r+1)}` (admissible once
`η ≤ ρ` and `cη^ν ≤ η₀`, i.e. for `T` large), the pair term of Lemma `osc` is
`≤ C' T^{-(r+1)/(ν+r+1)}` with `C' = 2K + (4A + ‖α'‖₁ + A‖y‖₁)/c + 2AC/(c²ν) + 2AB/η₀²`. -/
theorem osc_crossing_rate {T A K C c B η0 ρ r s0 : ℝ} {ν : ℕ} (hν : 1 ≤ ν) (hT : 1 ≤ T)
    (hc : 0 < c) (hC : 0 ≤ C) (hK : 0 ≤ K) (hη0 : 0 < η0) (hr : 0 ≤ r)
    (hηρ : T ^ (-(1 / ((ν:ℝ) + r + 1))) ≤ ρ)
    (hs0l : 0 ≤ s0 - ρ ∨ s0 = 0) (hs0r : s0 + ρ ≤ 1 ∨ s0 = 1)
    (hδη0 : c * (T ^ (-(1 / ((ν:ℝ) + r + 1)))) ^ ν ≤ η0)
    {Φ f f' y : ℝ → ℝ} {α α' : ℝ → ℂ} {G G' : ℝ → 𝕄}
    (hΦ : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt Φ (f s) s)
    (hf : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt f (f' s) s) (hf'c : ContinuousOn f' (Icc 0 1))
    (hα : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt α (α' s) s) (hα'c : ContinuousOn α' (Icc 0 1))
    (hG : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt G (G' s) s) (hG'c : ContinuousOn G' (Icc 0 1))
    (hyc : ContinuousOn y (Icc 0 1)) (hG'y : ∀ s ∈ Icc (0:ℝ) 1, ‖G' s‖ ≤ y s)
    (hαA : ∀ s ∈ Icc (0:ℝ) 1, ‖α s‖ ≤ A) (hG1 : ∀ s ∈ Icc (0:ℝ) 1, ‖G s‖ ≤ 1)
    (hflow : ∀ s ∈ Icc (s0 - ρ) (s0 + ρ), c * |s - s0| ^ ν ≤ |f s|)
    (hf'up : ∀ s ∈ Icc (s0 - ρ) (s0 + ρ), |f' s| ≤ C * |s - s0| ^ (ν - 1))
    (hfaway : ∀ s ∈ Icc (0:ℝ) 1, ρ ≤ |s - s0| → η0 ≤ |f s|)
    (hf'B : ∀ s ∈ Icc (0:ℝ) 1, |f' s| ≤ B)
    (hαK : ∀ s ∈ Icc (s0 - ρ) (s0 + ρ), s ∈ Icc (0:ℝ) 1 → ‖α s‖ ≤ K * |s - s0| ^ r) :
    ‖∫ s in (0:ℝ)..1, (Complex.exp (I * T * Φ s) * α s) • G s‖ ≤
      (2 * K + (4 * A + (∫ s in (0:ℝ)..1, ‖α' s‖) + A * ∫ s in (0:ℝ)..1, y s) / c +
        2 * A * C / (c ^ 2 * ν) + 2 * A * B / η0 ^ 2) * T ^ (-((r + 1) / ((ν:ℝ) + r + 1))) := by
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hαA 0 ⟨le_rfl, zero_le_one⟩)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hf'B 0 ⟨le_rfl, zero_le_one⟩)
  have hν0 : (ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨hE1, hE2, hE3⟩ := crossing_rate_exponents (ν := ν) hT hr
  set η := T ^ (-(1 / ((ν:ℝ) + r + 1))) with hηdef
  set E := T ^ (-((r + 1) / ((ν:ℝ) + r + 1))) with hEdef
  have hη : 0 < η := Real.rpow_pos_of_pos hT0 _
  have hην : η ^ ν ≠ 0 := (pow_pos hη ν).ne'
  have h := osc_crossing_bound_Icc hν hT0 hc hC hK hη0 hη hηρ hr hs0l hs0r hδη0 hΦ hf hf'c hα hα'c
    hG hG'c hyc hG'y hαA hG1 hflow hf'up hfaway hf'B hαK
  set N := 4 * A + (∫ s in (0:ℝ)..1, ‖α' s‖) + A * ∫ s in (0:ℝ)..1, y s with hNdef
  have t1 : 2 * η * (K * η ^ r) = 2 * K * E := by
    rw [← hE1, Real.rpow_add_one hη.ne']; ring
  have t2 : N / (T * (c * η ^ ν)) = N / c * E := by
    rw [← hE2]; field_simp
  have t3 : A / T * ((C / c ^ 2 * ((η ^ ν)⁻¹ / ν) + B / η0 ^ 2) +
      (C / c ^ 2 * ((η ^ ν)⁻¹ / ν) + B / η0 ^ 2)) =
      2 * A * C / (c ^ 2 * ν) * (1 / (T * η ^ ν)) + 2 * A * B / η0 ^ 2 * (1 / T) := by
    field_simp; ring
  rw [t1, t2, t3, hE2] at h
  have h3 : 2 * A * B / η0 ^ 2 * (1 / T) ≤ 2 * A * B / η0 ^ 2 * E :=
    mul_le_mul_of_nonneg_left hE3
      (div_nonneg (mul_nonneg (mul_nonneg zero_le_two hA0) hB0) (sq_nonneg _))
  calc _ ≤ 2 * K * E + N / c * E + (2 * A * C / (c ^ 2 * ν) * E + 2 * A * B / η0 ^ 2 * (1 / T)) := h
    _ ≤ 2 * K * E + N / c * E + (2 * A * C / (c ^ 2 * ν) * E + 2 * A * B / η0 ^ 2 * E) :=
        by linarith [h3]
    _ = _ := by ring

end RoundedClocksExt
