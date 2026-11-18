/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import Killing.GaugeFree

/-!
# The tangent controls leakage

For a unit `v` with its own energy `E = ⟨v, A v⟩` and residual `r = (A − E) v`, let `θ` be the angle between `v` and
the spectral subspace of `A` below `E + D`, where every other eigenvalue lies at transition distance `≥ D` above `E`
(one-sided separation). Then `tan θ ≤ ‖r‖/D` (`tan_le`): leaked weight over retained weight, `S/(1 − S)`, is at most
`‖r‖²/D²`. Equality holds in every two-level system.

If the retained part is a single eigenvalue, the phase-free leakage is bounded for all times by
`sin² 2θ ≤ (2x/(1 + x²))²`, `x = ‖r‖/D ≤ 1` (`survival_one_level_le`). This is again exact for every two-level
system: with `t` the tunnelling element and `Λ` the splitting, `x = |t|/D` and `2x/(1 + x²) = 2|t|/Λ`.
Only the residual, a transition distance, and the phase-free overlap enter.
-/

@[expose] public section

open Matrix Complex

noncomputable section

namespace Killing

/-- Weighted Cauchy–Schwarz on a finset: `(Σ w d)² ≤ (Σ w)(Σ w d²)`. -/
theorem wcs {ι : Type*} (s : Finset ι) (w d : ι → ℝ) (hw : ∀ p, 0 ≤ w p) :
    (∑ p ∈ s, w p * d p) ^ 2 ≤ (∑ p ∈ s, w p) * ∑ p ∈ s, w p * d p ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun p ↦ √(w p)) (fun p ↦ √(w p) * d p)
  have e1 : ∀ p, √(w p) * (√(w p) * d p) = w p * d p := fun p ↦ by
    rw [← mul_assoc, Real.mul_self_sqrt (hw p)]
  have e2 : ∀ p, (√(w p) * d p) ^ 2 = w p * d p ^ 2 := fun p ↦ by rw [mul_pow, Real.sq_sqrt (hw p)]
  simp only [e1, e2, Real.sq_sqrt (hw _)] at h
  exact h

/-- **Scalar tangent bound.** Weights summing to one, deviations `d` of mean zero, `D > 0`. With
`S = Σ_{d_p ≥ D} w_p`: `D² S ≤ (Σ w d²)(1 − S)`. -/
theorem tan_sum_le {ι : Type*} [Fintype ι] (w d : ι → ℝ) (hw : ∀ p, 0 ≤ w p) (hw1 : ∑ p, w p = 1)
    (hd0 : ∑ p, w p * d p = 0) {D : ℝ} (hD : 0 < D) :
    D ^ 2 * ∑ p ∈ Finset.univ.filter (fun p ↦ D ≤ d p), w p ≤
      (∑ p, w p * d p ^ 2) * (1 - ∑ p ∈ Finset.univ.filter (fun p ↦ D ≤ d p), w p) := by
  set F := Finset.univ.filter (fun p ↦ D ≤ d p)
  set Fc := Finset.univ.filter (fun p ↦ ¬ D ≤ d p)
  have hsplit : ∀ f : ι → ℝ, ∑ p ∈ F, f p + ∑ p ∈ Fc, f p = ∑ p, f p :=
    fun f ↦ Finset.sum_filter_add_sum_filter_not _ _ _
  set S := ∑ p ∈ F, w p
  have hS1 : ∑ p ∈ Fc, w p = 1 - S := by linarith [hsplit w]
  set M1 := ∑ p ∈ F, w p * d p
  have hM1c : ∑ p ∈ Fc, w p * d p = -M1 := by linarith [hsplit (fun p ↦ w p * d p)]
  have hR := hsplit (fun p ↦ w p * d p ^ 2)
  set M2 := ∑ p ∈ F, w p * d p ^ 2
  set A2 := ∑ p ∈ Fc, w p * d p ^ 2
  have c1 : M1 ^ 2 ≤ S * M2 := wcs F w d hw
  have c2 := wcs Fc w d hw
  rw [hM1c, hS1, neg_sq] at c2
  have hM1 : D * S ≤ M1 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p hp ↦ by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hp).2 (hw p)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun p _ ↦ hw p
  have hS1' : 0 ≤ 1 - S := hS1 ▸ Finset.sum_nonneg fun p _ ↦ hw p
  have hA2 : 0 ≤ A2 := Finset.sum_nonneg fun p _ ↦ mul_nonneg (hw p) (sq_nonneg _)
  have hM2 : 0 ≤ M2 := Finset.sum_nonneg fun p _ ↦ mul_nonneg (hw p) (sq_nonneg _)
  rw [← hR]
  rcases hS0.eq_or_lt with h0 | hpos
  · rw [← h0]; simp only [mul_zero, sub_zero, mul_one]; positivity
  · have key : S * (D ^ 2 * S) ≤ S * ((M2 + A2) * (1 - S)) := by
      have hDS : 0 ≤ D * S := by positivity
      have e1 : (D * S) ^ 2 ≤ M1 ^ 2 := pow_le_pow_left₀ hDS hM1 2
      nlinarith [mul_le_mul_of_nonneg_left c1 hS1', mul_le_mul_of_nonneg_left c2 hS0]
    exact le_of_mul_le_mul_left key hpos

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Tangent bound.** Unit `v`, energy `E = ⟨v, A v⟩`, `D > 0`. The weight `S` of `v` on eigenvalues at transition
distance `≥ D` above `E` satisfies `D² S ≤ ‖(A − E) v‖² (1 − S)`, i.e. `tan θ ≤ ‖(A − E) v‖/D`. -/
theorem tan_le {A : Matrix n n ℂ} (hA : A.IsHermitian) {v : n → ℂ} (hv : ∑ i, ‖v i‖ ^ 2 = 1) {E D : ℝ}
    (hE : star v ⬝ᵥ A *ᵥ v = (E : ℂ)) (hD : 0 < D) :
    D ^ 2 * ∑ p ∈ Finset.univ.filter (fun p ↦ D ≤ hA.eigenvalues p - E), ‖eigc hA v p‖ ^ 2 ≤
      (∑ i, ‖((A - (E : ℂ) • 1) *ᵥ v) i‖ ^ 2) *
        (1 - ∑ p ∈ Finset.univ.filter (fun p ↦ D ≤ hA.eigenvalues p - E), ‖eigc hA v p‖ ^ 2) := by
  obtain ⟨hw1, hE'⟩ := weights hA hv hE
  have hd0 : ∑ p, ‖eigc hA v p‖ ^ 2 * (hA.eigenvalues p - E) = 0 := by
    rw [sum_dev _ _ hw1 hE']; ring
  have hR : ∑ i, ‖((A - (E : ℂ) • 1) *ᵥ v) i‖ ^ 2 = ∑ p, ‖eigc hA v p‖ ^ 2 * (hA.eigenvalues p - E) ^ 2 := by
    rw [sub_smul_eq hA, norm_conj_diag]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hR]
  exact tan_sum_le _ (fun p ↦ hA.eigenvalues p - E) (fun p ↦ sq_nonneg _) hw1 hd0 hD

/-- **Uniform phase-free leakage from the tangent.** Unit `v` of energy `E`, residual `R² = ‖(A − E) v‖²`. Suppose
every eigenvalue of `A` is either one level `c` or at transition distance `≥ D` above `E`, with `c − E < D`, and
`R ≤ D`. Then for all `T`: `1 − |⟨v, e^{-iTA} v⟩|² ≤ 4R²D²/(D² + R²)² = (2x/(1 + x²))²`, `x = R/D`. -/
theorem survival_one_level_le {A : Matrix n n ℂ} (hA : A.IsHermitian) {v : n → ℂ} (hv : ∑ i, ‖v i‖ ^ 2 = 1)
    {E D c : ℝ} (hE : star v ⬝ᵥ A *ᵥ v = (E : ℂ)) (hD : 0 < D)
    (hJ : ∀ p, hA.eigenvalues p - E < D → hA.eigenvalues p = c)
    (hRD : ∑ i, ‖((A - (E : ℂ) • 1) *ᵥ v) i‖ ^ 2 ≤ D ^ 2) (T : ℝ) :
    1 - ‖star v ⬝ᵥ NormedSpace.exp ((-(T : ℂ) * I) • A) *ᵥ v‖ ^ 2 ≤
      4 * (∑ i, ‖((A - (E : ℂ) • 1) *ᵥ v) i‖ ^ 2) * D ^ 2 /
        (D ^ 2 + ∑ i, ‖((A - (E : ℂ) • 1) *ᵥ v) i‖ ^ 2) ^ 2 := by
  obtain ⟨hw1, -⟩ := weights hA hv hE
  have ht := tan_le hA hv hE hD
  set R2 := ∑ i, ‖((A - (E : ℂ) • 1) *ᵥ v) i‖ ^ 2
  set w := fun p ↦ ‖eigc hA v p‖ ^ 2
  set F := Finset.univ.filter (fun p ↦ D ≤ hA.eigenvalues p - E)
  set Fc := Finset.univ.filter (fun p ↦ ¬ D ≤ hA.eigenvalues p - E)
  set S := ∑ p ∈ F, w p
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun p _ ↦ sq_nonneg _
  have hsplitw : S + ∑ p ∈ Fc, w p = 1 := (Finset.sum_filter_add_sum_filter_not _ _ _).trans hw1
  have hR0 : 0 ≤ R2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hDD : 0 < D ^ 2 + R2 := by positivity
  -- `S ≤ s₀ := R²/(D² + R²) ≤ 1/2`
  have hSs : S * (D ^ 2 + R2) ≤ R2 := by nlinarith
  set s₀ := R2 / (D ^ 2 + R2)
  have hSle : S ≤ s₀ := by rw [le_div_iff₀ hDD]; exact hSs
  have hs₀ : s₀ ≤ 1 / 2 := by rw [div_le_iff₀ hDD]; linarith
  -- the survival amplitude splits into the retained level and the rest
  rw [dot_exp_eq hA]
  set z := fun p ↦ ((w p : ℝ) : ℂ) * Complex.exp (-(T : ℂ) * I * hA.eigenvalues p)
  have hsum : ∑ p, z p = (∑ p ∈ Fc, z p) + ∑ p ∈ F, z p := by
    rw [add_comm]; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hFc : ∑ p ∈ Fc, z p = ((∑ p ∈ Fc, w p : ℝ) : ℂ) * Complex.exp (-(T : ℂ) * I * c) := by
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [z]
    rw [hJ p (lt_of_not_ge (Finset.mem_filter.mp hp).2)]
  have hnFc : ‖∑ p ∈ Fc, z p‖ = 1 - S := by
    rw [hFc, norm_mul, Complex.norm_exp]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (Finset.sum_nonneg fun p _ ↦ sq_nonneg _)]
    simp; linarith
  have hnF : ‖∑ p ∈ F, z p‖ ≤ S := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun p _ ↦ ?_))
    simp only [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    simp [w]
  have hlow : 1 - 2 * S ≤ ‖∑ p, z p‖ := by
    rw [hsum]
    have := norm_sub_norm_le (∑ p ∈ Fc, z p) (-(∑ p ∈ F, z p))
    rw [sub_neg_eq_add, norm_neg] at this
    linarith
  have h12 : 0 ≤ 1 - 2 * S := by linarith
  have hsq : (1 - 2 * S) ^ 2 ≤ ‖∑ p, z p‖ ^ 2 := pow_le_pow_left₀ h12 hlow 2
  have hmono : 4 * S * (1 - S) ≤ 4 * s₀ * (1 - s₀) := by nlinarith
  have hs₀eq : 4 * s₀ * (1 - s₀) = 4 * R2 * D ^ 2 / (D ^ 2 + R2) ^ 2 := by
    simp only [s₀]; field_simp; ring
  show 1 - ‖∑ p, z p‖ ^ 2 ≤ _
  nlinarith

end Killing
