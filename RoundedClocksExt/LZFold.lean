/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.LZChirp

/-!
# The first display of Theorem `lz` for the fold alone

`lz_chirp` bounds the fold's frame propagator `Z̃` together with a companion propagator `Z` (the evolution's frame,
non-stationary off the diagonal). The product's amplitude limit (`lz_product_limit`) needs only the first display,
`||Z̃_pq(1)| − g/(|k|√(2π|v|T))| ≤ C(2 + log T)/T`, which involves `Z̃` alone. `lz_chirp_fold` states it without
the companion `Z`, its non-stationarity bound `Γ` and the signs `σ`.
-/

@[expose] public section

open Real MeasureTheory intervalIntegral Set Complex

noncomputable section

namespace RoundedClocksExt.LZ

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {n : ℕ}

set_option maxHeartbeats 800000 in
/-- **First display of Theorem `lz` (lz.tex) for the fold alone.** Hypotheses of `lz_chirp` restricted to the
fold: frame coupling `α` (`C¹`, zero diagonal, `α_pq ∈ C²`), phases `Φ̃` (`C²`, critical-point bounds
`|Φ̃'| ≥ c|s − s_{lm}|`), `Φ̃_pq ∈ C⁵` with a simple stationary point `s_* ∈ (0,1)`, `Φ̃_pq''(s_*) = v ≠ 0` and the
sign conditions of Lemma `sp`; `Z̃_T' = −Ỹ Z̃_T` on `[0,1]`, `Z̃_T(0) = 1`, entries `≤ 1`, `‖Z̃_T(1)‖ ≤ z`. If
`|α_pq(s_*)| = g/(2π|k|)` then `||Z̃_pq(1)| − g/(|k|√(2π|v|T))| ≤ C(2 + log T)/T` for all `T ≥ 1`. -/
theorem lz_chirp_fold {p q : Fin n} (hpq : p ≠ q)
    {c Mα Mα' M z g k v sₛ : ℝ} (hk : k ≠ 0) (hc : 0 < c)
    {α α' : Fin n → Fin n → ℝ → ℂ} {Φt φt φt' : Fin n → Fin n → ℝ → ℝ}
    {s₀t : Fin n → Fin n → ℝ} (hs₀t : ∀ l m, s₀t l m ∈ Icc (0 : ℝ) 1)
    (hα : ∀ l m s, HasDerivAt (α l m) (α' l m s) s) (hα' : ∀ l m, Continuous (α' l m))
    (hΦt : ∀ l m s, HasDerivAt (Φt l m) (φt l m s) s) (hφt : ∀ l m s, HasDerivAt (φt l m) (φt' l m s) s)
    (hφt' : ∀ l m, Continuous (φt' l m))
    (hcritt : ∀ l m, ∀ s ∈ Icc (0 : ℝ) 1, c * |s - s₀t l m| ≤ |φt l m s|)
    (hMα : ∀ l m, ∀ s ∈ Icc (0 : ℝ) 1, ‖α l m s‖ ≤ Mα)
    (hMα' : ∀ l m, ∀ s ∈ Icc (0 : ℝ) 1, ‖α' l m s‖ ≤ Mα')
    (hMt : ∀ l m, ∀ s ∈ Icc (0 : ℝ) 1, |φt' l m s| ≤ M)
    {Zt : ℝ → ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hZt : ∀ T, 1 ≤ T → ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (Zt T) (-(chirpMat T α Φt s * Zt T s)) s)
    (hZt0 : ∀ T, Zt T 0 = 1)
    (hZtb : ∀ T, 1 ≤ T → ∀ s ∈ Icc (0 : ℝ) 1, ∀ l j, ‖Zt T s l j‖ ≤ 1)
    (hZt1 : ∀ T, 1 ≤ T → ‖Zt T 1‖ ≤ z)
    (hsp : ContDiff ℝ 5 (Φt p q)) (hαsp : ContDiff ℝ 2 (α p q)) (hs0 : 0 < sₛ) (hs1 : sₛ < 1)
    (hcr : deriv (Φt p q) sₛ = 0) (hv : deriv (deriv (Φt p q)) sₛ = v) (hv0 : v ≠ 0)
    (hq : ∀ s ∈ Icc (0 : ℝ) 1, 0 < dslope (dslope (Φt p q) sₛ) sₛ s / deriv (deriv (Φt p q)) sₛ)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, dslope (deriv (Φt p q)) sₛ s ≠ 0)
    (hg : ‖α p q sₛ‖ = g / (2 * π * |k|)) :
    ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T →
      |‖Zt T 1 p q‖ - g / (|k| * √(2 * π * |v| * T))| ≤ C * (2 + Real.log T) / T := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hMα0 : 0 ≤ Mα := (norm_nonneg _).trans (hMα p p 0 h0)
  have hMα'0 : 0 ≤ Mα' := (norm_nonneg _).trans (hMα' p p 0 h0)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hMt p p 0 h0)
  have hz0 : 0 ≤ z := (norm_nonneg _).trans (hZt1 1 le_rfl)
  have hαc : ∀ l m, Continuous (α l m) := fun l m =>
    continuous_iff_continuousAt.2 fun s => (hα l m s).continuousAt
  have hΦtc : ∀ l m, Continuous (Φt l m) := fun l m =>
    continuous_iff_continuousAt.2 fun s => (hΦt l m s).continuousAt
  set A := primConst Mα Mα' M c
  set B := primConst Mα (Mα' + n * Mα ^ 2) M c
  have hA0 : 0 ≤ A := primConst_nonneg hMα0 hMα'0 hM0 hc
  have hB0 : 0 ≤ B := primConst_nonneg hMα0 (by positivity) hM0 hc
  set K₁ := (n * A) ^ 2 * z + ((n * A) * (n ^ 3 * (4 * A * Mα + A * B)) + n ^ 3 * (4 * A * Mα + A * B))
  have hK₁ : 0 ≤ K₁ := by positivity
  obtain ⟨K₄, hK₄⟩ : ∃ K₄ : ℝ, ∀ T : ℝ, 1 ≤ T →
      ‖(∫ s in (0 : ℝ)..1, α p q s * cexp (I * T * Φt p q s)) -
        α p q sₛ * cexp (I * T * Φt p q sₛ) * fresnelValue (T * v / 2)‖ ≤ K₄ / T ∧ 0 ≤ K₄ := by
    have hv' : deriv (deriv (Φt p q)) sₛ ≠ 0 := hv ▸ hv0
    let x := morseVar (Φt p q) sₛ v
    let r : ℝ → ℂ := fun s => (dslope (deriv (Φt p q)) sₛ s)⁻¹ •
      dslope (fun s => α p q s - α p q sₛ * ((deriv x s : ℝ) : ℂ) * cexp (-(x s : ℂ) ^ 2)) sₛ s
    set R := ‖r 0‖ + ‖r 1‖ + ∫ s in (0 : ℝ)..1, ‖deriv r s‖
    set K₅ := ‖α p q sₛ‖ * (1 / (|v / 2| * x 1) + 1 / (|v / 2| * (-x 0)))
    set K₆ := ‖α p q sₛ‖ * (√2 * π / ((v / 2) ^ 2 * √(π / |v / 2|)))
    refine ⟨|K₅| + |R| + |K₆|, fun T hT => ⟨?_, by positivity⟩⟩
    have hT0 : 0 < T := one_pos.trans_le hT
    have h := norm_integral_stationary_phase_of_contDiff_Icc hT0.ne' hsp hαsp hs0 hs1 hcr hv' hq hd
    simp only [hv] at h
    refine h.trans ?_
    have habs : |T * v / 2| = T * |v / 2| := by
      rw [mul_div_assoc, abs_mul, abs_of_pos hT0]
    have e₅ : ‖α p q sₛ‖ * (1 / (|T * v / 2| * x 1) + 1 / (|T * v / 2| * (-x 0))) = K₅ / T := by
      rw [habs]; simp only [K₅]; ring
    have e₆ : ‖α p q sₛ‖ * (√2 * π / ((T * v / 2) ^ 2 * √(π / |T * v / 2|))) ≤ K₆ / T := by
      simp only [K₆]
      exact (mul_le_mul_of_nonneg_left (fresnel_rem_le hT hv0) (norm_nonneg (α p q sₛ))).trans
        (le_of_eq (mul_div_assoc _ _ _).symm)
    rw [abs_of_pos hT0, mul_add, e₅]
    calc K₅ / T + ‖α p q sₛ‖ * (√2 * π / ((T * v / 2) ^ 2 * √(π / |T * v / 2|))) + R / T
        ≤ |K₅| / T + |K₆| / T + |R| / T := by
          gcongr
          · exact le_abs_self _
          · exact e₆.trans (div_le_div_of_nonneg_right (le_abs_self _) hT0.le)
          · exact le_abs_self _
      _ = (|K₅| + |R| + |K₆|) / T := by ring
  have hK₄0 : 0 ≤ K₄ := (hK₄ 1 le_rfl).2
  refine ⟨K₁ + K₄, fun T hT => ?_⟩
  have hT0 : 0 < T := one_pos.trans_le hT
  have hℓ : 1 ≤ 2 + Real.log T := by have := Real.log_nonneg hT; linarith
  set ℓ := 2 + Real.log T
  have h₂ := first_order_chirp hT hc hs₀t hα hΦt hφt hα' hφt' hcritt hMα hMα' hMt (hZt T hT) (hZt0 T)
    (hZtb T hT) (hZt1 T hT)
  have h₂' := h₂.trans (rate_absorb (by positivity) (by positivity) hℓ hT0)
  have hYt := continuous_chirpMat (T := T) hαc hΦtc
  have h₄ : ‖(∫ t in (0 : ℝ)..1, chirpMat T α Φt t) p q -
      α p q sₛ * cexp (((T * Φt p q sₛ : ℝ) : ℂ) * I) * fresnelValue (T * v / 2)‖ ≤ K₄ / T := by
    rw [intervalIntegral_matrix_apply hYt]
    have e : cexp (((T * Φt p q sₛ : ℝ) : ℂ) * I) = cexp (I * T * Φt p q sₛ) := by
      push_cast; ring_nf
    rw [e]
    exact (hK₄ T hT).1
  -- the companion slot of `lz_core` is filled by `Z₁ = 1`, `E₁ = 0`
  have hz1 : ‖(1 : Matrix (Fin n) (Fin n) ℂ) - 1 + 0‖ ≤ 0 := by simp
  have hz3 : ‖(0 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 0 := by simp
  obtain ⟨c₁, -, -⟩ := lz_core (σp := 1) (σq := 1) hpq (by simp) (by simp) hk hv0 hT0 hz1 h₂' hz3 h₄ hg
  have e₄ : K₄ / T ≤ K₄ * ℓ / T :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right hK₄0 hℓ) hT0.le
  have hpos : 0 ≤ ℓ / T := div_nonneg (by linarith) hT0.le
  have r₁ : K₁ * ℓ / T = K₁ * (ℓ / T) := by ring
  have r₄ : K₄ * ℓ / T = K₄ * (ℓ / T) := by ring
  have rC : (K₁ + K₄) * ℓ / T = K₁ * (ℓ / T) + K₄ * (ℓ / T) := by ring
  rw [r₁] at h₂'
  rw [r₄] at e₄
  rw [rC]
  linarith

end RoundedClocksExt.LZ
