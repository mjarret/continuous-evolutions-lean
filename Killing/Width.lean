/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersReparam

/-!
# The width hypothesis is a bound on `ad_H`

Both trees state the width hypothesis entrywise, `|λ_p − λ_q| ≤ w` for all eigenvalue pairs. For Hermitian `H` it is
exactly `‖ad_H‖ ≤ w` (`width_iff_norm_adL`): the width is the operator norm of the adjoint action, a quantity that
does not see the scalars (global phases) and needs no eigenbasis. The two halves already exist in the trees
(`abs_eigenvalues_sub_le_norm_adL`, `norm_sub_smul_one_le_of_eigenvalues`); this file joins them.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Matrix Set
open UnitaryProducts UnitaryProducts.Corrector

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `‖ad_A‖ ≤ 2‖A‖`. -/
theorem norm_adL_le_two_mul (A : 𝕄) : ‖adL A‖ ≤ 2 * ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun E ↦ by
    rw [adL_apply]
    calc ‖A * E - E * A‖ ≤ ‖A‖ * ‖E‖ + ‖E‖ * ‖A‖ := (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _)
            (norm_mul_le _ _))
      _ = 2 * ‖A‖ * ‖E‖ := by ring

/-- `ad` does not see scalars: `ad_{A − c} = ad_A`. -/
theorem adL_sub_smul_one' (A : 𝕄) (c : ℂ) : adL (A - c • 1) = adL A := by
  ext1 E; simp only [adL_apply, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one]; abel

/-- **Width is the norm of `ad`.** For Hermitian `H` and `w ≥ 0`, all eigenvalue differences have modulus at most
`w` exactly when `‖ad_H‖ ≤ w`. -/
theorem width_iff_norm_adL {H : 𝕄} (hH : H.IsHermitian) {w : ℝ} (hw : 0 ≤ w) :
    (∀ p q, |hH.eigenvalues p - hH.eigenvalues q| ≤ w) ↔ ‖adL H‖ ≤ w := by
  refine ⟨fun h ↦ ?_, fun h p q ↦ (abs_eigenvalues_sub_le_norm_adL hH p q).trans h⟩
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exact ContinuousLinearMap.opNorm_le_bound _ hw fun E ↦ by simp [Subsingleton.elim E 0]
  · haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    obtain ⟨p₀, -, hp₀⟩ := Finset.exists_min_image Finset.univ hH.eigenvalues Finset.univ_nonempty
    set m := hH.eigenvalues p₀
    have hev : ∀ i, hH.eigenvalues i ∈ Icc m (m + w) := fun i ↦
      ⟨hp₀ i (Finset.mem_univ _), by linarith [le_abs_self (hH.eigenvalues i - m), h i p₀]⟩
    have hc := norm_sub_smul_one_le_of_eigenvalues hH hw hev
    calc ‖adL H‖ = ‖adL (H - (((m + w / 2 : ℝ)) : ℂ) • (1 : 𝕄))‖ := by rw [adL_sub_smul_one']
      _ ≤ 2 * ‖H - (((m + w / 2 : ℝ)) : ℂ) • 1‖ := norm_adL_le_two_mul _
      _ ≤ w := by linarith

end RoundedClocksExt
