/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.LZCore
public import RoundedClocksExt.LZLocal

/-!
# Theorem `lz` of lz.tex at the level of the oscillating matrices

The frame matrices `Z` (evolution) and `Z̃` (fold) solve `Z' = −YZ`, `Z(0) = 1`, with
`Y_{lm} = α_{lm} e^{iTΦ_{lm}}` (`chirpMat`), the same frame coupling `α` and the phases `Φ` (all non-stationary
off the diagonal) resp. `Φ̃` (one simple stationary point `s_*` in the entry `(p,q)`). From these hypotheses alone,
`lz_chirp` gives one constant `C`, independent of `T`, such that for every `T ≥ 1`, with
`L = g/(|k|√(2π|v|T))` and `|α_pq(s_*)| = g/(2π|k|)` (eq:alpha):
`||Z̃_pq(1)| − L| ≤ C(2 + log T)/T`, `||σ_pσ_q Z̃_pq(1) − Z_pq(1)| − L| ≤ C(2 + log T)/T`, `|Z_pq(1)| ≤ C(2 + log T)/T`.
It assembles Lemma `first` (`first_order_chirp`, for `Z` and `Z̃`), Lemma `prim` (`norm_integral_nonstationary_le`,
for `E(1)`), Lemma `sp` (`norm_integral_stationary_phase_of_contDiff_Icc`, for `Ẽ_pq(1)`) and the bookkeeping
`lz_core`. What remains for Theorem `lz` itself is the passage from the Hamiltonian to these hypotheses (Kato frame,
eq:alpha, eq:split).
-/

@[expose] public section

open Real MeasureTheory intervalIntegral Set Complex

noncomputable section

namespace RoundedClocksExt.LZ

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {n : ℕ}

theorem continuous_chirpMat {T : ℝ} {α : Fin n → Fin n → ℝ → ℂ} {Φ : Fin n → Fin n → ℝ → ℝ}
    (hα : ∀ l m, Continuous (α l m)) (hΦ : ∀ l m, Continuous (Φ l m)) : Continuous (chirpMat T α Φ) :=
  continuous_pi fun l => continuous_pi fun m =>
    (hα l m).mul (continuous_const.mul (continuous_ofReal.comp (hΦ l m))).cexp

/-- `(x + yℓ)/T ≤ (x + y)ℓ/T` for `x ≥ 0`, `ℓ ≥ 1`, `T > 0`. -/
theorem rate_absorb {x y ℓ T : ℝ} (hx : 0 ≤ x) (_hy : 0 ≤ y) (hℓ : 1 ≤ ℓ) (hT : 0 < T) :
    (x + y * ℓ) / T ≤ (x + y) * ℓ / T := by
  apply div_le_div_of_nonneg_right _ hT.le
  nlinarith [mul_le_mul_of_nonneg_left hℓ hx]

/-- `K/T ≤ |K| ℓ/T` for `ℓ ≥ 1`, `T > 0`. -/
theorem rate_abs {K ℓ T : ℝ} (hℓ : 1 ≤ ℓ) (hT : 0 < T) : K / T ≤ |K| * ℓ / T := by
  apply div_le_div_of_nonneg_right _ hT.le
  nlinarith [le_abs_self K, abs_nonneg K]

/-- The Fresnel remainder of Lemma `sp` is `O(1/T)`: for `T ≥ 1`, `v ≠ 0`, `w = |v/2|`,
`√2π/((Tv/2)² √(π/|Tv/2|)) ≤ (√2π/((v/2)² √(π/w)))/T`. -/
theorem fresnel_rem_le {T v : ℝ} (hT : 1 ≤ T) (hv : v ≠ 0) :
    √2 * π / ((T * v / 2) ^ 2 * √(π / |T * v / 2|)) ≤
      √2 * π / ((v / 2) ^ 2 * √(π / |v / 2|)) / T := by
  have hT0 : 0 < T := one_pos.trans_le hT
  have hw : 0 < |v / 2| := abs_pos.2 (by positivity)
  have habs : |T * v / 2| = T * |v / 2| := by
    rw [mul_div_assoc, abs_mul, abs_of_pos hT0]
  have hs1 : 0 < √(π / |v / 2|) := Real.sqrt_pos.2 (div_pos pi_pos hw)
  have hv2 : 0 < (v / 2) ^ 2 := by positivity
  -- `√(π/(Tw)) ≥ √(π/w)/T`
  have hsq : √(π / |v / 2|) / T ≤ √(π / |T * v / 2|) := by
    have h1 : √(π / |v / 2|) / T = √(π / |v / 2| / T ^ 2) := by
      rw [Real.sqrt_div' _ (sq_nonneg T), Real.sqrt_sq hT0.le]
    rw [h1, habs]
    apply Real.sqrt_le_sqrt
    rw [div_div]
    apply div_le_div_of_nonneg_left pi_pos.le (by positivity)
    have hTT : T ≤ T ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hTT hw.le]
  have hD : T * ((v / 2) ^ 2 * √(π / |v / 2|)) ≤ (T * v / 2) ^ 2 * √(π / |T * v / 2|) := by
    have e : (T * v / 2) ^ 2 = T ^ 2 * (v / 2) ^ 2 := by ring
    rw [e]
    calc T * ((v / 2) ^ 2 * √(π / |v / 2|)) = T ^ 2 * (v / 2) ^ 2 * (√(π / |v / 2|) / T) := by
          field_simp
      _ ≤ T ^ 2 * (v / 2) ^ 2 * √(π / |T * v / 2|) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
  rw [div_div]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [mul_comm]
  exact hD

set_option maxHeartbeats 800000 in
/-- **Theorem `lz` of lz.tex for the oscillating matrices.** Let `α_{lm} ∈ C¹` with `α_{ll} = 0` and
`α_pq ∈ C²`; `Φ_{lm}, Φ̃_{lm} ∈ C²` with the critical-point bounds of `first_order_chirp`
(`|Φ'| ≥ c|s − s_{lm}|`), `Φ` non-stationary off the diagonal (`|Φ_{lm}'| ≥ Γ`), and `Φ̃_pq ∈ C⁵` with a simple
stationary point `s_* ∈ (0,1)` satisfying the sign conditions of Lemma `sp` on `[0,1]`, `Φ̃_pq''(s_*) = v ≠ 0`;
sup bounds `M_α, M_α', M` on `[0,1]`. For every `T ≥ 1` let `Z_T, Z̃_T` solve `Z' = −YZ`, `Z(0) = 1` with `Y`
built from `(α, Φ)` resp. `(α, Φ̃)`, entries of modulus `≤ 1` on `[0,1]`, `‖Z_T(1)‖, ‖Z̃_T(1)‖ ≤ z`. If
`|α_pq(s_*)| = g/(2π|k|)`, `k ≠ 0`, and `|σ_p| = |σ_q| = 1`, then there is `C` such that for all `T ≥ 1`, with
`L = g/(|k|√(2π|v|T))`: `||Z̃_pq(1)| − L|`, `||σ_pσ_q Z̃_pq(1) − Z_pq(1)| − L|` and `|Z_pq(1)|` are all
`≤ C(2 + log T)/T`. -/
theorem lz_chirp {p q : Fin n} (hpq : p ≠ q) {σp σq : ℝ} (hσp : |σp| = 1) (hσq : |σq| = 1)
    {c Γ Mα Mα' M z g k v sₛ : ℝ} (hk : k ≠ 0) (hc : 0 < c) (hΓ : 0 < Γ)
    {α α' : Fin n → Fin n → ℝ → ℂ} {Φ φ φ' Φt φt φt' : Fin n → Fin n → ℝ → ℝ}
    {s₀ s₀t : Fin n → Fin n → ℝ} (hs₀ : ∀ l m, s₀ l m ∈ Icc (0 : ℝ) 1)
    (hs₀t : ∀ l m, s₀t l m ∈ Icc (0 : ℝ) 1)
    (hα : ∀ l m s, HasDerivAt (α l m) (α' l m s) s) (hα' : ∀ l m, Continuous (α' l m))
    (hdiag : ∀ l s, α l l s = 0)
    (hΦ : ∀ l m s, HasDerivAt (Φ l m) (φ l m s) s) (hφ : ∀ l m s, HasDerivAt (φ l m) (φ' l m s) s)
    (hφ' : ∀ l m, Continuous (φ' l m))
    (hΦt : ∀ l m s, HasDerivAt (Φt l m) (φt l m s) s) (hφt : ∀ l m s, HasDerivAt (φt l m) (φt' l m s) s)
    (hφt' : ∀ l m, Continuous (φt' l m))
    (hcrit : ∀ l m, ∀ s ∈ Icc (0 : ℝ) 1, c * |s - s₀ l m| ≤ |φ l m s|)
    (hcritt : ∀ l m, ∀ s ∈ Icc (0 : ℝ) 1, c * |s - s₀t l m| ≤ |φt l m s|)
    (hgap : ∀ l m, l ≠ m → ∀ s ∈ Icc (0 : ℝ) 1, Γ ≤ |φ l m s|)
    (hMα : ∀ l m, ∀ s ∈ Icc (0 : ℝ) 1, ‖α l m s‖ ≤ Mα)
    (hMα' : ∀ l m, ∀ s ∈ Icc (0 : ℝ) 1, ‖α' l m s‖ ≤ Mα')
    (hM : ∀ l m, ∀ s ∈ Icc (0 : ℝ) 1, |φ' l m s| ≤ M)
    (hMt : ∀ l m, ∀ s ∈ Icc (0 : ℝ) 1, |φt' l m s| ≤ M)
    {Z Zt : ℝ → ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hZ : ∀ T, 1 ≤ T → ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (Z T) (-(chirpMat T α Φ s * Z T s)) s) (hZ0 : ∀ T, Z T 0 = 1)
    (hZb : ∀ T, 1 ≤ T → ∀ s ∈ Icc (0 : ℝ) 1, ∀ l j, ‖Z T s l j‖ ≤ 1) (hZ1 : ∀ T, 1 ≤ T → ‖Z T 1‖ ≤ z)
    (hZt : ∀ T, 1 ≤ T → ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (Zt T) (-(chirpMat T α Φt s * Zt T s)) s) (hZt0 : ∀ T, Zt T 0 = 1)
    (hZtb : ∀ T, 1 ≤ T → ∀ s ∈ Icc (0 : ℝ) 1, ∀ l j, ‖Zt T s l j‖ ≤ 1)
    (hZt1 : ∀ T, 1 ≤ T → ‖Zt T 1‖ ≤ z)
    (hsp : ContDiff ℝ 5 (Φt p q)) (hαsp : ContDiff ℝ 2 (α p q)) (hs0 : 0 < sₛ) (hs1 : sₛ < 1)
    (hcr : deriv (Φt p q) sₛ = 0) (hv : deriv (deriv (Φt p q)) sₛ = v) (hv0 : v ≠ 0)
    (hq : ∀ s ∈ Icc (0 : ℝ) 1, 0 < dslope (dslope (Φt p q) sₛ) sₛ s / deriv (deriv (Φt p q)) sₛ)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, dslope (deriv (Φt p q)) sₛ s ≠ 0)
    (hg : ‖α p q sₛ‖ = g / (2 * π * |k|)) :
    ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T →
      |‖Zt T 1 p q‖ - g / (|k| * √(2 * π * |v| * T))| ≤ C * (2 + Real.log T) / T ∧
      |‖(σp * σq : ℂ) * Zt T 1 p q - Z T 1 p q‖ - g / (|k| * √(2 * π * |v| * T))| ≤
        C * (2 + Real.log T) / T ∧
      ‖Z T 1 p q‖ ≤ C * (2 + Real.log T) / T := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hMα0 : 0 ≤ Mα := (norm_nonneg _).trans (hMα p p 0 h0)
  have hMα'0 : 0 ≤ Mα' := (norm_nonneg _).trans (hMα' p p 0 h0)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM p p 0 h0)
  have hz0 : 0 ≤ z := (norm_nonneg _).trans (hZ1 1 le_rfl)
  have hαc : ∀ l m, Continuous (α l m) := fun l m =>
    continuous_iff_continuousAt.2 fun s => (hα l m s).continuousAt
  have hΦtc : ∀ l m, Continuous (Φt l m) := fun l m =>
    continuous_iff_continuousAt.2 fun s => (hΦt l m s).continuousAt
  have hΦc : ∀ l m, Continuous (Φ l m) := fun l m =>
    continuous_iff_continuousAt.2 fun s => (hΦ l m s).continuousAt
  -- the constant of Lemma `first`
  set A := primConst Mα Mα' M c
  set B := primConst Mα (Mα' + n * Mα ^ 2) M c
  have hA0 : 0 ≤ A := primConst_nonneg hMα0 hMα'0 hM0 hc
  have hB0 : 0 ≤ B := primConst_nonneg hMα0 (by positivity) hM0 hc
  set K₁ := (n * A) ^ 2 * z + ((n * A) * (n ^ 3 * (4 * A * Mα + A * B)) + n ^ 3 * (4 * A * Mα + A * B))
  have hK₁ : 0 ≤ K₁ := by positivity
  -- the constant of Lemma `prim` (non-stationary)
  set K₃ := (n : ℝ) * ((2 * Mα / Γ + (Mα' / Γ + Mα * M / Γ ^ 2)))
  have hK₃ : 0 ≤ K₃ := by positivity
  -- the constants of Lemma `sp`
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
  refine ⟨K₁ + K₁ + K₃ + K₄, fun T hT => ?_⟩
  have hT0 : 0 < T := one_pos.trans_le hT
  have hℓ : 1 ≤ 2 + Real.log T := by have := Real.log_nonneg hT; linarith
  set ℓ := 2 + Real.log T
  -- Lemma `first` for `Z` and `Z̃`
  have h₁ := first_order_chirp hT hc hs₀ hα hΦ hφ hα' hφ' hcrit hMα hMα' hM (hZ T hT) (hZ0 T)
    (hZb T hT) (hZ1 T hT)
  have h₂ := first_order_chirp hT hc hs₀t hα hΦt hφt hα' hφt' hcritt hMα hMα' hMt (hZt T hT) (hZt0 T)
    (hZtb T hT) (hZt1 T hT)
  have h₁' := h₁.trans (rate_absorb (by positivity) (by positivity) hℓ hT0)
  have h₂' := h₂.trans (rate_absorb (by positivity) (by positivity) hℓ hT0)
  -- Lemma `prim` for `E(1)`
  have hY := continuous_chirpMat (T := T) hαc hΦc
  have h₃ : ‖∫ t in (0 : ℝ)..1, chirpMat T α Φ t‖ ≤ K₃ / T := by
    rw [mul_div_assoc]
    refine norm_le_of_entry_le (by positivity) fun l m => ?_
    rw [intervalIntegral_matrix_apply hY]
    by_cases hlm : l = m
    · subst hlm
      simp only [chirpMat, Matrix.of_apply, hdiag, zero_mul, intervalIntegral.integral_zero, norm_zero]
      positivity
    · exact norm_integral_nonstationary_le hT0 hΓ le_rfl zero_le_one le_rfl (fun s _ => hα l m s)
        (fun s _ => hΦ l m s) (fun s _ => hφ l m s) (hα' l m).continuousOn (hφ' l m).continuousOn
        (hgap l m hlm) (hMα l m) (hMα' l m) (hM l m)
  -- Lemma `sp` for `Ẽ_pq(1)`
  have hYt := continuous_chirpMat (T := T) hαc hΦtc
  have h₄ : ‖(∫ t in (0 : ℝ)..1, chirpMat T α Φt t) p q -
      α p q sₛ * cexp (((T * Φt p q sₛ : ℝ) : ℂ) * I) * fresnelValue (T * v / 2)‖ ≤ K₄ / T := by
    rw [intervalIntegral_matrix_apply hYt]
    have e : cexp (((T * Φt p q sₛ : ℝ) : ℂ) * I) = cexp (I * T * Φt p q sₛ) := by
      push_cast; ring_nf
    rw [e]
    exact (hK₄ T hT).1
  obtain ⟨c₁, c₂, c₃⟩ := lz_core hpq hσp hσq hk hv0 hT0 h₁' h₂' h₃ h₄ hg
  have e₃ : K₃ / T ≤ K₃ * ℓ / T := by
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hK₃ hℓ) hT0.le
  have e₄ : K₄ / T ≤ K₄ * ℓ / T := by
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hK₄0 hℓ) hT0.le
  have hpos : 0 ≤ ℓ / T := div_nonneg (by linarith) hT0.le
  have r₁ : K₁ * ℓ / T = K₁ * (ℓ / T) := by ring
  have r₃ : K₃ * ℓ / T = K₃ * (ℓ / T) := by ring
  have r₄ : K₄ * ℓ / T = K₄ * (ℓ / T) := by ring
  have rC : (K₁ + K₁ + K₃ + K₄) * ℓ / T = (K₁ + K₁ + K₃ + K₄) * (ℓ / T) := by ring
  rw [r₁] at h₁' h₂'
  rw [r₃] at e₃
  rw [r₄] at e₄
  rw [rC]
  refine ⟨c₁.trans ?_, c₂.trans ?_, c₃.trans ?_⟩
  · linarith [mul_nonneg hK₁ hpos, mul_nonneg hK₃ hpos, mul_nonneg hK₄0 hpos]
  · linarith [mul_nonneg hK₁ hpos, mul_nonneg hK₃ hpos, mul_nonneg hK₄0 hpos]
  · linarith [mul_nonneg hK₁ hpos, mul_nonneg hK₃ hpos, mul_nonneg hK₄0 hpos]

end RoundedClocksExt.LZ
