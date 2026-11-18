/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import Killing.Tangent

/-!
# Leakage through a trial path

`trial_path_identity`: for an evolution `U` of `K` and any differentiable matrix path `Y`,
`U(b)⋆ Y(b) − Y(a) = ∫ₐᵇ U⋆ (i K Y + Ẏ)`. Applied to a vector, `Y v` is any trial path, and `i K Y + Ẏ` is its
Schrödinger residual. It is the vendored Theorem 2.2 (`comparison_with_jumps`) with `V = 1` and correction `−i Y`,
minus the plain Duhamel identity.

`leak_le_trial`: if the trial path starts at `v` and ends in the range of a projection `P` (a well), the mass of the
true state outside the well is at most the norm of the integrated residual:
`‖(1 − P) U(b) v‖ ≤ ‖(∫ U⋆ (i K Y + Ẏ)) v‖`. No gap, no reference energy: the phase of the trial path is free, and
the integral is coherent (phases are kept).
-/

@[expose] public section

open Matrix Complex

noncomputable section

namespace Killing

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `‖(1 − P) z‖² ≤ ‖z‖²` for a Hermitian projection `P`. -/
theorem proj_compl_le {P : Matrix n n ℂ} (hP : P.IsHermitian) (hPP : P * P = P) (z : n → ℂ) :
    ∑ i, ‖((1 - P) *ᵥ z) i‖ ^ 2 ≤ ∑ i, ‖z i‖ ^ 2 := by
  have hadj : ∀ (M : Matrix n n ℂ) (a b : n → ℂ), star (M *ᵥ a) ⬝ᵥ b = star a ⬝ᵥ (Mᴴ *ᵥ b) :=
    fun M a b ↦ by rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
  set y := P *ᵥ z
  set w := (1 - P) *ᵥ z
  have hzyw : z = y + w := by simp only [y, w, Matrix.sub_mulVec, Matrix.one_mulVec]; abel
  have hyw : star y ⬝ᵥ w = 0 := by
    rw [hadj, hP.eq, Matrix.mulVec_mulVec, mul_sub, mul_one, hPP, sub_self, Matrix.zero_mulVec, dotProduct_zero]
  have hwy : star w ⬝ᵥ y = 0 := by
    rw [hadj, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.eq, Matrix.mulVec_mulVec, sub_mul, one_mul,
      hPP, sub_self, Matrix.zero_mulVec, dotProduct_zero]
  have h : star z ⬝ᵥ z = star y ⬝ᵥ y + star w ⬝ᵥ w := by
    conv_lhs => rw [hzyw]
    simp only [star_add, add_dotProduct, dotProduct_add, hyw, hwy]; ring
  rw [star_dotProduct_self, star_dotProduct_self, star_dotProduct_self] at h
  have h' : (∑ i, ‖z i‖ ^ 2) = (∑ i, ‖y i‖ ^ 2) + (∑ i, ‖w i‖ ^ 2) := by exact_mod_cast h
  have : 0 ≤ ∑ i, ‖y i‖ ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  linarith

section Trial

open scoped Matrix.Norms.L2Operator
open Set MeasureTheory UnitaryProducts.Paper

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **Trial-path identity.** `U(b)⋆ Y(b) − Y(a) = ∫ₐᵇ U⋆ (i K Y + Ẏ)` for an evolution `U` of a regulated `K` and a
differentiable matrix path `Y` with integrable derivative. -/
theorem trial_path_identity {a b : ℝ} (hab : a ≤ b) {K U Y Yd : ℝ → 𝕄}
    (hKr : IsRegulated K a b) (hU : IsEvolution K U a b)
    (hYc : ContinuousOn Y (Icc a b)) {S : Set ℝ} (hS : S.Countable)
    (hYd : ∀ t ∈ Ioo a b, t ∉ S → HasDerivAt Y (Yd t) t)
    (hYdi : IntervalIntegrable Yd volume a b) :
    star (U b) * Y b - Y a = ∫ t in a..b, star (U t) * (I • (K t * Y t) + Yd t) := by
  have h0r : IsRegulated (fun _ : ℝ ↦ (0 : 𝕄)) a b :=
    UnitaryProducts.Prose.regulated_of_continuousOn continuousOn_const
  have hV : IsEvolution (fun _ : ℝ ↦ (0 : 𝕄)) (fun _ : ℝ ↦ (1 : 𝕄)) a b :=
    ⟨continuousOn_const, rfl, fun _ _ ↦ by simp, ∅, countable_empty, fun t _ _ ↦ by
      simpa using hasDerivWithinAt_const t (Icc a b) (1 : 𝕄)⟩
  have hUc : ContinuousOn (fun t ↦ star (U t)) (uIcc a b) := by
    rw [uIcc_of_le hab]; exact hU.1.star
  have hYc' : ContinuousOn Y (uIcc a b) := by rw [uIcc_of_le hab]; exact hYc
  have hKi := hKr.intervalIntegrable_on hab
  have hRi : IntervalIntegrable (fun t ↦ K t - K t * Y t + I • Yd t) volume a b :=
    (hKi.sub (hKi.mul_continuousOn hYc')).add (hYdi.smul I)
  have hp : Monotone (fun j : ℕ ↦ if j = 0 then a else b) := by
    intro i j hij
    dsimp only
    split_ifs <;> first | exact le_rfl | exact hab | omega
  have h1 := comparison_with_jumps 0 (fun j ↦ if j = 0 then a else b) hp (by simp) (by simp)
    K (fun _ ↦ 0) U (fun _ ↦ 1) (fun t ↦ K t - K t * Y t + I • Yd t) (fun _ t ↦ -I • Y t) S hS
    hU hV hRi
    (by
      intro j hj
      obtain rfl := Nat.le_zero.mp hj
      simpa using hYc.const_smul (-I))
    (by
      intro j hj t ht htS
      obtain rfl := Nat.le_zero.mp hj
      have ht' : t ∈ Ioo a b := by simpa using ht
      convert (hYd t ht' htS).const_smul (-I) using 1
      dsimp only
      rw [mul_zero, sub_zero, sub_zero, Matrix.mul_smul, smul_smul,
        show I * -I = (1 : ℂ) by rw [mul_neg, I_mul_I, neg_neg], one_smul, neg_smul]
      abel)
  have h0 := UnitaryProducts.PaperProof.duhamel_integral_identity hab hKr h0r hU hV
  simp only [Finset.range_zero, Finset.sum_empty, smul_zero, sub_zero, mul_one] at h1 h0
  have hf : IntervalIntegrable (fun t ↦ I • (star (U t) * (K t - K t * Y t + I • Yd t))) volume a b :=
    (hRi.continuousOn_mul hUc).smul I
  have hg : IntervalIntegrable (fun t ↦ I • (star (U t) * K t)) volume a b := (hKi.continuousOn_mul hUc).smul I
  have hdiff : (∫ t in a..b, I • (star (U t) * (K t - K t * Y t + I • Yd t))) -
      (∫ t in a..b, I • (star (U t) * K t)) = -∫ t in a..b, star (U t) * (I • (K t * Y t) + Yd t) := by
    rw [← intervalIntegral.integral_sub hf hg, ← intervalIntegral.integral_neg]
    congr 1
    funext t
    rw [mul_add, mul_sub, mul_add, mul_smul_comm, mul_smul_comm, smul_add, smul_sub, smul_smul,
      show I * I = (-1 : ℂ) from I_mul_I, neg_one_smul]
    abel
  have hbd : I • (star (U b) * (-I • Y b) - -I • Y a) = star (U b) * Y b - Y a := by
    rw [mul_smul_comm, ← smul_sub, smul_smul, show I * -I = (1 : ℂ) by rw [mul_neg, I_mul_I, neg_neg], one_smul]
  rw [hbd] at h1
  have e := eq_sub_of_add_eq' (h1.symm.trans h0)
  rw [e, ← neg_sub, hdiff, neg_neg]

/-- **Leakage through a trial path.** `U` an evolution of a regulated `K`, `P` a Hermitian projection (a well),
`Y` a differentiable matrix path with `Y(a) v = v` and `Y(b) v ∈ ran P`. Then
`‖(1 − P) U(b) v‖² ≤ ‖(∫ₐᵇ U⋆ (i K Y + Ẏ)) v‖²`. -/
theorem leak_le_trial {a b : ℝ} (hab : a ≤ b) {K U Y Yd : ℝ → 𝕄}
    (hKr : IsRegulated K a b) (hU : IsEvolution K U a b)
    (hYc : ContinuousOn Y (Icc a b)) {S : Set ℝ} (hS : S.Countable)
    (hYd : ∀ t ∈ Ioo a b, t ∉ S → HasDerivAt Y (Yd t) t)
    (hYdi : IntervalIntegrable Yd volume a b) {P : 𝕄} (hP : P.IsHermitian) (hPP : P * P = P)
    {v : Fin d → ℂ} (hYa : Y a *ᵥ v = v) (hYb : P *ᵥ (Y b *ᵥ v) = Y b *ᵥ v) :
    ∑ i, ‖((1 - P) *ᵥ (U b *ᵥ v)) i‖ ^ 2 ≤
      ∑ i, ‖((∫ t in a..b, star (U t) * (I • (K t * Y t) + Yd t)) *ᵥ v) i‖ ^ 2 := by
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hUu : star (U b) * U b = 1 := hU.2.2.1 b hb
  have hUu' : U b * star (U b) = 1 := mul_eq_one_comm.mp hUu
  set J := ∫ t in a..b, star (U t) * (I • (K t * Y t) + Yd t)
  have hid := trial_path_identity hab hKr hU hYc hS hYd hYdi
  have hcomp : (1 - P) *ᵥ (U b *ᵥ v) = (1 - P) *ᵥ (U b *ᵥ v - Y b *ᵥ v) := by
    rw [Matrix.mulVec_sub, Matrix.sub_mulVec (1 : 𝕄) P (Y b *ᵥ v), Matrix.one_mulVec, hYb, sub_self, sub_zero]
  have hz : U b *ᵥ v - Y b *ᵥ v = -(U b *ᵥ (J *ᵥ v)) := by
    rw [show J = star (U b) * Y b - Y a from hid.symm, Matrix.sub_mulVec, hYa, Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hUu',
      Matrix.one_mul]
    abel
  rw [hcomp]
  refine (proj_compl_le hP hPP _).trans (le_of_eq ?_)
  rw [hz]
  simp only [Pi.neg_apply, norm_neg]
  exact sum_norm_sq_mulVec hUu _

end Trial

end Killing
