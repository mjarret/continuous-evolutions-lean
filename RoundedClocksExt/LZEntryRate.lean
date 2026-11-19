/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.LZHam

/-!
# The entry bound of `first_order_chirp`

`norm_entry_le_rate_chirp`: an off-diagonal entry of the frame propagator is bounded by the first-order rate plus
the scalar oscillatory integral. Stated in the `ℓ^∞` setting of `first_order_chirp` (same instances as `LZFold`).
-/

@[expose] public section

open Real MeasureTheory intervalIntegral Set Complex

noncomputable section

namespace RoundedClocksExt.LZ

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The entry bound in the `ℓ^∞` setting of `first_order_chirp`: from `‖Z − 1 + ∫ Y‖ ≤ K₁ℓ/T` and
`|∫ α_ab e^{iTΨ_ab}| ≤ K₂/T`, `|Z_ab| ≤ (|K₁| + |K₂|)ℓ/T` for `a ≠ b`. -/
theorem norm_entry_le_rate_chirp {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ} {a b : Fin n} (hab : a ≠ b)
    {K₁ K₂ ℓ T : ℝ} (hT : 0 < T) (hℓ : 1 ≤ ℓ) {α : Fin n → Fin n → ℝ → ℂ} {Ψ : Fin n → Fin n → ℝ → ℝ}
    (hα : ∀ l m, Continuous (α l m)) (hΨ : ∀ l m, Continuous (Ψ l m))
    (hfo : ‖Z - 1 + ∫ t in (0 : ℝ)..1, chirpMat T α Ψ t‖ ≤ K₁ * ℓ / T)
    (hns : ‖∫ s in (0 : ℝ)..1, α a b s * cexp (I * T * Ψ a b s)‖ ≤ K₂ / T) :
    ‖Z a b‖ ≤ (|K₁| + |K₂|) * ℓ / T := by
  refine norm_entry_le_rate hab hT hℓ ((norm_entry_le_linfty _ a b).trans hfo) ?_
  rw [intervalIntegral_matrix_apply (continuous_chirpMat (T := T) hα hΨ) 0 1 a b]
  exact hns

/-- **Lemma `sp` with its constant uniform in `T`** (the stationary part of `lz_chirp_fold`, scalar): for
`Φ ∈ C⁵` real, `a ∈ C²`, a simple stationary point `s_* ∈ (0, 1)` with `Φ''(s_*) = v ≠ 0` and the sign conditions on
`[0, 1]`, some `K₄ ≥ 0` bounds `|∫_0^1 a e^{iTΦ} − a(s_*) e^{iTΦ(s_*)} f(Tv/2)|` by `K₄/T` for all `T ≥ 1`. -/
theorem exists_stationary_bound {Φ : ℝ → ℝ} {a : ℝ → ℂ} {v sₛ : ℝ} (hsp : ContDiff ℝ 5 Φ) (hαsp : ContDiff ℝ 2 a)
    (hs0 : 0 < sₛ) (hs1 : sₛ < 1) (hcr : deriv Φ sₛ = 0) (hv : deriv (deriv Φ) sₛ = v) (hv0 : v ≠ 0)
    (hq : ∀ s ∈ Icc (0 : ℝ) 1, 0 < dslope (dslope Φ sₛ) sₛ s / deriv (deriv Φ) sₛ)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, dslope (deriv Φ) sₛ s ≠ 0) :
    ∃ K₄ : ℝ, ∀ T : ℝ, 1 ≤ T →
      ‖(∫ s in (0 : ℝ)..1, a s * cexp (I * T * Φ s)) -
        a sₛ * cexp (I * T * Φ sₛ) * fresnelValue (T * v / 2)‖ ≤ K₄ / T ∧ 0 ≤ K₄ := by
  have hv' : deriv (deriv (Φ)) sₛ ≠ 0 := hv ▸ hv0
  let x := morseVar (Φ) sₛ v
  let r : ℝ → ℂ := fun s => (dslope (deriv (Φ)) sₛ s)⁻¹ •
    dslope (fun s => a s - a sₛ * ((deriv x s : ℝ) : ℂ) * cexp (-(x s : ℂ) ^ 2)) sₛ s
  set R := ‖r 0‖ + ‖r 1‖ + ∫ s in (0 : ℝ)..1, ‖deriv r s‖
  set K₅ := ‖a sₛ‖ * (1 / (|v / 2| * x 1) + 1 / (|v / 2| * (-x 0)))
  set K₆ := ‖a sₛ‖ * (√2 * π / ((v / 2) ^ 2 * √(π / |v / 2|)))
  refine ⟨|K₅| + |R| + |K₆|, fun T hT => ⟨?_, by positivity⟩⟩
  have hT0 : 0 < T := one_pos.trans_le hT
  have h := norm_integral_stationary_phase_of_contDiff_Icc hT0.ne' hsp hαsp hs0 hs1 hcr hv' hq hd
  simp only [hv] at h
  refine h.trans ?_
  have habs : |T * v / 2| = T * |v / 2| := by
    rw [mul_div_assoc, abs_mul, abs_of_pos hT0]
  have e₅ : ‖a sₛ‖ * (1 / (|T * v / 2| * x 1) + 1 / (|T * v / 2| * (-x 0))) = K₅ / T := by
    rw [habs]; simp only [K₅]; ring
  have e₆ : ‖a sₛ‖ * (√2 * π / ((T * v / 2) ^ 2 * √(π / |T * v / 2|))) ≤ K₆ / T := by
    simp only [K₆]
    exact (mul_le_mul_of_nonneg_left (fresnel_rem_le hT hv0) (norm_nonneg (a sₛ))).trans
      (le_of_eq (mul_div_assoc _ _ _).symm)
  rw [abs_of_pos hT0, mul_add, e₅]
  calc K₅ / T + ‖a sₛ‖ * (√2 * π / ((T * v / 2) ^ 2 * √(π / |T * v / 2|))) + R / T
      ≤ |K₅| / T + |K₆| / T + |R| / T := by
        gcongr
        · exact le_abs_self _
        · exact e₆.trans (div_le_div_of_nonneg_right (le_abs_self _) hT0.le)
        · exact le_abs_self _
    _ = (|K₅| + |R| + |K₆|) / T := by ring

/-- The entries of `first_order_chirp` as scalars: from `‖Z − 1 + ∫ Y‖ ≤ x` (`ℓ^∞`), every entry
`|Z_ij − δ_ij + ∫_0^1 α_ij e^{iTΦ_ij}| ≤ x`. -/
theorem entry_of_first_order {n : ℕ} {T x : ℝ} {α : Fin n → Fin n → ℝ → ℂ} {Φ : Fin n → Fin n → ℝ → ℝ}
    {Z : Matrix (Fin n) (Fin n) ℂ} (hα : ∀ l m, Continuous (α l m)) (hΦ : ∀ l m, Continuous (Φ l m))
    (hfo : ‖Z - 1 + ∫ t in (0 : ℝ)..1, chirpMat T α Φ t‖ ≤ x) (i j : Fin n) :
    ‖Z i j - (1 : Matrix (Fin n) (Fin n) ℂ) i j + ∫ s in (0 : ℝ)..1, α i j s * cexp (I * T * Φ i j s)‖ ≤ x := by
  have h := (norm_entry_le_linfty _ i j).trans hfo
  rw [Matrix.add_apply, Matrix.sub_apply, intervalIntegral_matrix_apply (continuous_chirpMat hα hΦ) 0 1 i j] at h
  exact h

end RoundedClocksExt.LZ
