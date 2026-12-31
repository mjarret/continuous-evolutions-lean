/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Adiabatic.Superadiabatic
public import ContinuousEvolutions.Preliminaries.Series

/-!
# Leakage of the full product from transport between half steps
-/

@[expose] public noncomputable section
namespace ContinuousEvolutions
open Set Superadiabatic
local notation "I₀" => Icc (0 : ℝ) 1
variable {A : Type*} [CStarAlgebra A]

/-- Both scaled half-step endpoints belong to the unit interval. -/
theorem half_mem {T : ℕ} (ht : 1 ≤ T) :
    1 / (2 * (T : ℝ)) ∈ I₀ ∧ 1 - 1 / (2 * (T : ℝ)) ∈ I₀ := by
  have h : (1 : ℝ) ≤ T := by exact_mod_cast ht
  have le := (div_le_one (by positivity : 0 < 2 * (T : ℝ))).mpr (by linarith : (1 : ℝ) ≤ 2 * T)
  exact ⟨⟨by positivity, le⟩, sub_nonneg.mpr le, sub_le_self _ (by positivity)⟩

/-- The interior samples all lie in the unit interval. -/
lemma interior_mem {T : ℕ} (ht : 1 ≤ T) (i : Fin (T - 1)) : (i.val + 1 : ℝ) / T ∈ I₀ := by
  have tp : 0 < (T : ℝ) := Nat.cast_pos.mpr ht
  exact ⟨by positivity, (div_le_one tp).mpr (by exact_mod_cast
    (show i.val + 1 ≤ T by have := i.isLt; omega))⟩

/-- A unitary family has unitary interior product. -/
lemma interior_unitary {W : ℝ → A} (unit : IsUnitaryFamily W) {T : ℕ} (ht : 1 ≤ T) :
    interiorProduct W T ∈ unitary A :=
  orderedProd_mem _ fun i ↦ unit _ (interior_mem ht i)

/-- For any pair of orthogonal projections the transport error is at most two. -/
lemma transportError_le_two {X P Q : A} (unit : X ∈ unitary A)
    (p : IsStarProjection P) (q : IsStarProjection Q) : transportError X P Q ≤ 2 := by
  apply (norm_sub_le _ _).trans
  rw [CStarRing.norm_mem_unitary_mul _ unit, CStarRing.norm_mul_mem_unitary _ unit,
    ← one_add_one_eq_two]
  exact add_le_add (norm_le_one_of_projection p) (norm_le_one_of_projection q)

/-- Separate the sample at zero and insert the two carried projections. -/
theorem leakage_le {W : ℝ → A} (unit : IsUnitaryFamily W)
    {T : ℕ} (ht : 1 ≤ T) {P Q : A} (q : IsStarProjection Q)
    (c : Commute (W 0) P) (L R : A) :
    let X := interiorProduct W T
    ‖(1 - Q) * product W T * P‖ ≤ ‖X * L - R * X‖ + ‖L - P‖ + ‖R - Q‖ := by
  intro X
  have prod : product W T = X * W 0 := product_eq_interiorProduct_mul W ht
  have u : X ∈ unitary A := interior_unitary unit ht
  calc
    _ = ‖(1 - Q) * (X * P - Q * X)‖ := by
      rw [prod, ← mul_assoc, mul_assoc _ (W 0), c.eq, ← mul_assoc,
        CStarRing.norm_mul_mem_unitary _ (unit 0 (by simp)), mul_sub,
        ← mul_assoc, ← mul_assoc, q.one_sub_mul_self, zero_mul, sub_zero]
    _ ≤ ‖X * P - Q * X‖ := (norm_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_projection q.one_sub))
    _ = ‖X * L - R * X + X * (P - L) + (R - Q) * X‖ := by
      rw [mul_sub, sub_mul]; congr 1; abel
    _ ≤ _ := by
      apply (norm_add_le _ _).trans
      rw [CStarRing.norm_mul_mem_unitary _ u]
      refine add_le_add ?_ le_rfl
      exact (norm_add_le _ _).trans_eq
        (by rw [CStarRing.norm_mem_unitary_mul _ u, norm_sub_rev P L])

/-- Every operator commutes with its spectral projection. -/
theorem commute_spectralProjection (Y : A) (S : Set ℂ) : Commute Y (spectralProjection Y S) := by
  by_cases h : IsStarNormal Y ∧ ContinuousOn (S.indicator fun _ ↦ (1 : ℂ)) (spectrum ℂ Y)
  · exact (spectralProjection_properties h.1 _ h.2).2
  rw [spectralProjection, cfc_apply_of_not_and Y h]
  exact Commute.zero_right _

end ContinuousEvolutions
end
