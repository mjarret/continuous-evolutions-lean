/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersNonAliased
public import RoundedClocksExt.AllOrdersEigenstate

/-!
# Item (13b): only coupled transitions matter

Let `P₁, …, P_r` be orthogonal projections with `Σᵢ Pᵢ = 1` that commute with every `H(s)` (a fixed block
decomposition, `H(s) = W (⊕_b H_b(s)) W†`). Every ingredient of the corrections (derivatives of `H` and of the lower
corrections, products, `e^{±iτH(s)}`, integrals in `τ`) commutes with the `Pᵢ` (`BlockComm`), so the cell equation
`S(ad_{H(s)})(iΦₙ) = cₙ` only has to be solved on the block-diagonal algebra. We solve it with the inverse of
`L_B = S(ad_H) ∘ Π + (1 − Π)` (`cellAvgLB`, `Π X = Σᵢ Pᵢ X Pᵢ` the pinching), which is invertible iff `S(ad_H)` is
injective on block-diagonal matrices (non-aliasing on the transitions within the blocks only;
`isUnit_cellAvgLB_of_resolution`). The corrections `PhiOnB` are `C^∞`, Hermitian, block diagonal and solve the cell
condition at every order, and Theorem 1 holds for them (`thm_all_coupled`), through the abstract analytic chain
(`all_orders_global_on_abs`, `all_orders_global_halfstep_on_abs`, `end_factors_sub_one_le_abs`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d r : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## Block-diagonal matrices -/

/-- `X` commutes with every block projection `Pᵢ` (is block diagonal). -/
def BlockComm (P : Fin r → 𝕄) (X : 𝕄) : Prop := ∀ i, P i * X = X * P i

namespace BlockComm

theorem zero {P : Fin r → 𝕄} : BlockComm P 0 := fun i ↦ by rw [mul_zero, zero_mul]

theorem one {P : Fin r → 𝕄} : BlockComm P 1 := fun i ↦ by rw [mul_one, one_mul]

theorem add {P : Fin r → 𝕄} {X Y : 𝕄} (hX : BlockComm P X) (hY : BlockComm P Y) : BlockComm P (X + Y) := fun i ↦ by
  rw [mul_add, add_mul, hX i, hY i]

theorem sub {P : Fin r → 𝕄} {X Y : 𝕄} (hX : BlockComm P X) (hY : BlockComm P Y) : BlockComm P (X - Y) := fun i ↦ by
  rw [mul_sub, sub_mul, hX i, hY i]

theorem smul {P : Fin r → 𝕄} {X : 𝕄} (c : ℂ) (hX : BlockComm P X) : BlockComm P (c • X) := fun i ↦ by
  rw [mul_smul_comm, smul_mul_assoc, hX i]

theorem mul {P : Fin r → 𝕄} {X Y : 𝕄} (hX : BlockComm P X) (hY : BlockComm P Y) : BlockComm P (X * Y) := fun i ↦ by
  rw [← mul_assoc, hX i, mul_assoc, hY i, mul_assoc]

theorem sum {P : Fin r → 𝕄} {ι : Type*} {s : Finset ι} {X : ι → 𝕄} (h : ∀ j ∈ s, BlockComm P (X j)) :
    BlockComm P (∑ j ∈ s, X j) := fun i ↦ by
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j hj ↦ h j hj i

theorem evol {P : Fin r → 𝕄} {G : 𝕄} (hG : BlockComm P G) (u : ℝ) : BlockComm P (UnitaryProducts.evol G u) := fun i ↦
  (commute_evol_right (hG i) u).eq

theorem conjH {P : Fin r → 𝕄} {G X : 𝕄} (hG : BlockComm P G) (hX : BlockComm P X) (τ : ℝ) :
    BlockComm P (RoundedClocksExt.conjH G X τ) :=
  ((hG.evol _).mul hX).mul (hG.evol _)

theorem intervalIntegral {P : Fin r → 𝕄} {f : ℝ → 𝕄} (hf : Continuous f) (h : ∀ σ, BlockComm P (f σ)) (a b : ℝ) :
    BlockComm P (∫ σ in a..b, f σ) := fun i ↦ by
  have hl := ((ContinuousLinearMap.mul ℝ 𝕄) (P i)).intervalIntegral_comp_comm
    (hf.intervalIntegrable (μ := MeasureTheory.volume) a b)
  have hr := ((ContinuousLinearMap.mul ℝ 𝕄).flip (P i)).intervalIntegral_comp_comm
    (hf.intervalIntegrable (μ := MeasureTheory.volume) a b)
  simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply] at hl hr
  rw [← hl, ← hr]
  exact intervalIntegral.integral_congr fun σ _ ↦ h σ i

theorem star {P : Fin r → 𝕄} {X : 𝕄} (hP : ∀ i, IsStarProjection (P i)) (hX : BlockComm P X) :
    BlockComm P (Star.star X) :=
  fun i ↦ by
    have h := congrArg Star.star (hX i)
    rw [StarMul.star_mul, StarMul.star_mul, (hP i).isSelfAdjoint.star_eq] at h
    exact h.symm

end BlockComm

/-- Iterated derivatives within `D` of a smooth block-diagonal function are block diagonal. -/
theorem blockComm_iteratedDerivWithin {P : Fin r → 𝕄} {D : Set ℝ} (hD : UniqueDiffOn ℝ D) {f : ℝ → 𝕄}
    (hf : ContDiffOn ℝ ∞ f D) (hc : ∀ s ∈ D, BlockComm P (f s)) (k : ℕ) {s : ℝ} (hs : s ∈ D) :
    BlockComm P (iteratedDerivWithin k f D s) := fun i ↦ by
  set L : 𝕄 →L[ℝ] 𝕄 := (ContinuousLinearMap.mul ℝ 𝕄) (P i) - (ContinuousLinearMap.mul ℝ 𝕄).flip (P i) with hL
  have hLx : ∀ X, L X = P i * X - X * P i := fun X ↦ by
    simp [hL, ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply]
  have h1 := iteratedDerivWithin_clm_comp_flat hD L (hf s hs) hs k
  have h0 : EqOn (L ∘ f) (fun _ ↦ (0 : 𝕄)) D := fun x hx ↦ by
    simp only [Function.comp_apply, hLx, hc x hx i, sub_self]
  rw [iteratedDerivWithin_congr h0 hs, iteratedDerivWithin_zero_fun_flat, hLx] at h1
  exact (sub_eq_zero.mp h1.symm)

/-- The cell coefficients of block-diagonal smooth data are block diagonal. -/
theorem blockComm_cellCoeffOn {P : Fin r → 𝕄} {D : Set ℝ} (hD : UniqueDiffOn ℝ D) {H : ℝ → 𝕄}
    {Φ : ℕ → ℝ → 𝕄} (hsm : ContDiffOn ℝ ∞ H D) (hΦsm : ∀ l, ContDiffOn ℝ ∞ (Φ l) D)
    (hHc : ∀ s ∈ D, BlockComm P (H s)) (hΦc : ∀ l, ∀ s ∈ D, BlockComm P (Φ l s)) {s : ℝ} (hs : s ∈ D) :
    ∀ q τ, BlockComm P (dysonOn D H Φ s q τ) := by
  have hv : ∀ m τ, BlockComm P (vCoeffOn D H Φ m s τ) := fun m τ ↦
    (BlockComm.smul _ (blockComm_iteratedDerivWithin hD hsm hHc m hs)).add
      (BlockComm.sum fun l _ ↦ BlockComm.smul _ (blockComm_iteratedDerivWithin hD (hΦsm l) (hΦc l) _ hs))
  have hu : ∀ m τ, BlockComm P (uCoeffOn D H Φ m s τ) := fun m τ ↦
    BlockComm.conjH (hHc s hs) (hv m τ) τ
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro τ
    cases q with
    | zero => rw [dysonOn_zero]; exact BlockComm.one
    | succ q =>
      rw [dysonOn_succ]
      refine BlockComm.smul _ (BlockComm.intervalIntegral (continuous_dysonOnIntegrand D H Φ s q)
        (fun σ ↦ BlockComm.sum fun m hm ↦ (hu _ σ).mul (ih _ (by
          have := Finset.mem_range.mp hm; omega) σ)) _ _)

/-! ## The pinching and the block-restricted cell average -/

/-- The pinching `Π X = Σᵢ Pᵢ X Pᵢ`. -/
def pinchL (P : Fin r → 𝕄) : 𝕄 →L[ℝ] 𝕄 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ ∑ i, P i * X * P i
      map_add' := fun X Y ↦ by simp only [mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c X ↦ by
        simp only [RingHom.id_apply, Finset.smul_sum, mul_smul_comm, smul_mul_assoc] }

theorem pinchL_apply (P : Fin r → 𝕄) (X : 𝕄) : pinchL P X = ∑ i, P i * X * P i := rfl

/-- `L_B = S(ad_H) ∘ Π + (1 − Π)`: the cell average on block-diagonal matrices, the identity off them. -/
def cellAvgLB (P : Fin r → 𝕄) (H : 𝕄) : 𝕄 →L[ℝ] 𝕄 := (cellAvgL H).comp (pinchL P) + (1 - pinchL P)

/-- Its inverse (`Ring.inverse`; genuine when `S(ad_H)` is injective on block-diagonal matrices). -/
def cellAvgInvB (P : Fin r → 𝕄) (H : 𝕄) : 𝕄 →L[ℝ] 𝕄 := Ring.inverse (cellAvgLB P H)

theorem cellAvgLB_apply (P : Fin r → 𝕄) (H X : 𝕄) :
    cellAvgLB P H X = cellAvg H (pinchL P X) + (X - pinchL P X) := by
  simp [cellAvgLB, cellAvgL_apply]


theorem pinchL_of_blockComm {P : Fin r → 𝕄} (hP : ∀ i, IsStarProjection (P i)) (hPs : ∑ i, P i = 1)
    {X : 𝕄} (hX : BlockComm P X) : pinchL P X = X := by
  rw [pinchL_apply]
  calc ∑ i, P i * X * P i = ∑ i, X * (P i * P i) := Finset.sum_congr rfl fun i _ ↦ by
        rw [hX i, mul_assoc]
    _ = X := by simp only [fun i ↦ (hP i).isIdempotentElem.eq, ← Finset.mul_sum, hPs, mul_one]

theorem mul_pinchL {P : Fin r → 𝕄} (hP : ∀ i, IsStarProjection (P i)) (hPs : ∑ i, P i = 1)
    (i : Fin r) (X : 𝕄) : P i * pinchL P X = P i * X * P i := by
  rw [pinchL_apply, Finset.mul_sum, Finset.sum_eq_single i (fun j _ hji ↦ by
    rw [← mul_assoc, ← mul_assoc, IsStarProjection.mul_eq_zero_of_sum_eq_one hP hPs (Ne.symm hji), zero_mul,
      zero_mul]) (fun h ↦ absurd (Finset.mem_univ i) h)]
  simp only [← mul_assoc, (hP i).isIdempotentElem.eq]

theorem pinchL_mul {P : Fin r → 𝕄} (hP : ∀ i, IsStarProjection (P i)) (hPs : ∑ i, P i = 1)
    (i : Fin r) (X : 𝕄) : pinchL P X * P i = P i * X * P i := by
  rw [pinchL_apply, Finset.sum_mul, Finset.sum_eq_single i (fun j _ hji ↦ by
    rw [mul_assoc, IsStarProjection.mul_eq_zero_of_sum_eq_one hP hPs hji, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ i) h), mul_assoc, (hP i).isIdempotentElem.eq]

theorem blockComm_pinchL {P : Fin r → 𝕄} (hP : ∀ i, IsStarProjection (P i)) (hPs : ∑ i, P i = 1)
    (X : 𝕄) : BlockComm P (pinchL P X) := fun i ↦ by
  rw [mul_pinchL hP hPs, pinchL_mul hP hPs]

theorem blockComm_cellAvg {P : Fin r → 𝕄}
    {H Z : 𝕄} (hH : BlockComm P H) (hZ : BlockComm P Z) : BlockComm P (cellAvg H Z) :=
  BlockComm.intervalIntegral (continuous_conjH H Z) (fun τ ↦ BlockComm.conjH hH hZ τ) _ _

/-- `L_B` leaves the commutator with every `Pᵢ` unchanged: `[Pᵢ, L_B X] = [Pᵢ, X]`. -/
theorem comm_cellAvgLB {P : Fin r → 𝕄} (hP : ∀ i, IsStarProjection (P i)) (hPs : ∑ i, P i = 1)
    {H : 𝕄} (hH : BlockComm P H) (i : Fin r) (X : 𝕄) :
    P i * cellAvgLB P H X - cellAvgLB P H X * P i = P i * X - X * P i := by
  have h1 := blockComm_cellAvg hH (blockComm_pinchL hP hPs X) i
  have h2 := blockComm_pinchL hP hPs X i
  rw [cellAvgLB_apply, mul_add, add_mul, mul_sub, sub_mul, h1, h2]
  abel

theorem blockComm_cellAvgInvB {P : Fin r → 𝕄} (hP : ∀ i, IsStarProjection (P i)) (hPs : ∑ i, P i = 1)
    {H : 𝕄} (hH : BlockComm P H) (hu : IsUnit (cellAvgLB P H)) {Y : 𝕄}
    (hY : BlockComm P Y) : BlockComm P (cellAvgInvB P H Y) := fun i ↦ by
  have hLL : cellAvgLB P H (cellAvgInvB P H Y) = Y := by
    have := congrArg (fun L : 𝕄 →L[ℝ] 𝕄 ↦ L Y) (Ring.mul_inverse_cancel _ hu)
    simpa [cellAvgInvB] using this
  have h := comm_cellAvgLB hP hPs hH i (cellAvgInvB P H Y)
  rw [hLL, hY i, sub_self] at h
  exact sub_eq_zero.mp h.symm

/-- On block-diagonal matrices the block inverse inverts the cell average. -/
theorem cellAvgL_cellAvgInvB {P : Fin r → 𝕄} (hP : ∀ i, IsStarProjection (P i)) (hPs : ∑ i, P i = 1)
    {H : 𝕄} (hH : BlockComm P H) (hu : IsUnit (cellAvgLB P H)) {Y : 𝕄}
    (hY : BlockComm P Y) : cellAvgL H (cellAvgInvB P H Y) = Y := by
  have hLL : cellAvgLB P H (cellAvgInvB P H Y) = Y := by
    have := congrArg (fun L : 𝕄 →L[ℝ] 𝕄 ↦ L Y) (Ring.mul_inverse_cancel _ hu)
    simpa [cellAvgInvB] using this
  rw [cellAvgLB_apply, pinchL_of_blockComm hP hPs (blockComm_cellAvgInvB hP hPs hH hu hY), sub_self,
    add_zero] at hLL
  rw [cellAvgL_apply, hLL]

theorem pinchL_star {P : Fin r → 𝕄} (hP : ∀ i, IsStarProjection (P i))
    (X : 𝕄) : pinchL P (star X) = star (pinchL P X) := by
  rw [pinchL_apply, pinchL_apply, star_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [StarMul.star_mul, StarMul.star_mul, (hP i).isSelfAdjoint.star_eq, mul_assoc]

theorem cellAvgInvB_star {P : Fin r → 𝕄} (hP : ∀ i, IsStarProjection (P i))
    {H : 𝕄} (hHh : H.IsHermitian) (hu : IsUnit (cellAvgLB P H)) (Y : 𝕄) :
    cellAvgInvB P H (star Y) = star (cellAvgInvB P H Y) := by
  have hLs : ∀ X, cellAvgLB P H (star X) = star (cellAvgLB P H X) := fun X ↦ by
    rw [cellAvgLB_apply, cellAvgLB_apply, pinchL_star hP, cellAvg_star hHh, star_add, star_sub]
  have hLL : cellAvgLB P H (cellAvgInvB P H Y) = Y := by
    have := congrArg (fun L : 𝕄 →L[ℝ] 𝕄 ↦ L Y) (Ring.mul_inverse_cancel _ hu)
    simpa [cellAvgInvB] using this
  have hIL : ∀ X, cellAvgInvB P H (cellAvgLB P H X) = X := fun X ↦ by
    have := congrArg (fun L : 𝕄 →L[ℝ] 𝕄 ↦ L X) (Ring.inverse_mul_cancel _ hu)
    simpa [cellAvgInvB] using this
  conv_lhs => rw [← hLL, ← hLs]
  exact hIL _


/-- `L_B` depends smoothly on the matrix. -/
theorem contDiff_cellAvgLB (P : Fin r → 𝕄) : ContDiff ℝ ∞ (fun X : 𝕄 ↦ cellAvgLB P X) := by
  have hL : ContDiff ℝ ∞ (fun L : 𝕄 →L[ℝ] 𝕄 ↦ L.comp (pinchL P)) :=
    ((ContinuousLinearMap.compL ℝ 𝕄 𝕄 𝕄).flip (pinchL P)).contDiff
  exact (hL.comp contDiff_cellAvgL_mat).add contDiff_const

theorem contDiffWithinAt_cellAvgInvB_on (P : Fin r → 𝕄) {D : Set ℝ} {H : ℝ → 𝕄} (hH : ContDiffOn ℝ ∞ H D)
    {s : ℝ} (hs : s ∈ D) (hunit : IsUnit (cellAvgLB P (H s))) :
    ContDiffWithinAt ℝ ∞ (fun s ↦ cellAvgInvB P (H s)) D s := by
  have h1 := contDiffAt_ringInverse (𝕜 := ℝ) (R := 𝕄 →L[ℝ] 𝕄) (n := ∞) hunit.unit
  have h2 : ContDiffOn ℝ ∞ (fun s ↦ cellAvgLB P (H s)) D := (contDiff_cellAvgLB P).comp_contDiffOn hH
  exact h1.comp_contDiffWithinAt s (h2 s hs)

/-! ## The block-diagonal corrections -/

/-- **The corrections for coupled transitions**: Definition 1 with `κ(ad_H) = S(ad_H)⁻¹` taken on block-diagonal
matrices (`cellAvgInvB`). -/
def PhiOnB (P : Fin r → 𝕄) (D : Set ℝ) (H : ℝ → 𝕄) : ℕ → ℝ → 𝕄
  | 0 => fun _ ↦ 0
  | n + 1 => fun s ↦ (-I) • cellAvgInvB P (H s)
      (dysonOn D H (fun l ↦ if _h : l < n + 1 then PhiOnB P D H l else 0) s (n + 1) (1 / 2))
decreasing_by all_goals omega

/-- The first `n` block corrections. -/
def truncPhiOnB (P : Fin r → 𝕄) (D : Set ℝ) (H : ℝ → 𝕄) (n : ℕ) : ℕ → ℝ → 𝕄 :=
  fun l ↦ if l < n then PhiOnB P D H l else 0

theorem PhiOnB_zero (P : Fin r → 𝕄) (D : Set ℝ) (H : ℝ → 𝕄) (s : ℝ) : PhiOnB P D H 0 s = 0 := by
  rw [PhiOnB]

theorem PhiOnB_succ (P : Fin r → 𝕄) (D : Set ℝ) (H : ℝ → 𝕄) (n : ℕ) (s : ℝ) :
    PhiOnB P D H (n + 1) s =
      (-I) • cellAvgInvB P (H s) (cellCoeffOn D H (truncPhiOnB P D H (n + 1)) (n + 1) s) := by
  rw [PhiOnB]
  rfl

theorem truncPhiOnB_eq (P : Fin r → 𝕄) (D : Set ℝ) (H : ℝ → 𝕄) {n l : ℕ} (hl : l < n) :
    truncPhiOnB P D H n l = PhiOnB P D H l := by
  rw [truncPhiOnB, if_pos hl]

/-- Regularity: the block corrections are `C^∞` on `D`. -/
theorem contDiffOn_PhiOnB (P : Fin r → 𝕄) {D : Set ℝ} (hD : UniqueDiffOn ℝ D) (H : ℝ → 𝕄)
    (hunit : ∀ s ∈ D, IsUnit (cellAvgLB P (H s))) (hsm : ContDiffOn ℝ ∞ H D) :
    ∀ n, ContDiffOn ℝ ∞ (PhiOnB P D H n) D := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      have : PhiOnB P D H 0 = fun _ ↦ 0 := funext fun s ↦ PhiOnB_zero P D H s
      rw [this]; exact contDiffOn_const
    | succ n =>
      have hΦ : ∀ l, ContDiffOn ℝ ∞ (truncPhiOnB P D H (n + 1) l) D := fun l ↦ by
        unfold truncPhiOnB
        split_ifs with h
        · exact ih l h
        · exact contDiffOn_const
      have hc : ContDiffOn ℝ ∞ (cellCoeffOn D H (truncPhiOnB P D H (n + 1)) (n + 1)) D :=
        contDiffOn_cellCoeffOn hD hsm hΦ (n + 1)
      have : PhiOnB P D H (n + 1) =
          fun s ↦ (-I) • cellAvgInvB P (H s) (cellCoeffOn D H (truncPhiOnB P D H (n + 1)) (n + 1) s) :=
        funext fun s ↦ PhiOnB_succ P D H n s
      rw [this]
      intro s hs
      exact ((contDiffWithinAt_cellAvgInvB_on P hsm hs (hunit s hs)).clm_apply (hc s hs)).const_smul (-I)


/-- The block corrections are block diagonal. -/
theorem blockComm_PhiOnB {P : Fin r → 𝕄} (hP : ∀ i, IsStarProjection (P i)) (hPs : ∑ i, P i = 1)
    {D : Set ℝ} (hD : UniqueDiffOn ℝ D) (H : ℝ → 𝕄)
    (hunit : ∀ s ∈ D, IsUnit (cellAvgLB P (H s))) (hsm : ContDiffOn ℝ ∞ H D)
    (hHc : ∀ s ∈ D, BlockComm P (H s)) : ∀ n, ∀ s ∈ D, BlockComm P (PhiOnB P D H n s) := by
  have hsmΦ := contDiffOn_PhiOnB P hD H hunit hsm
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hs
    cases n with
    | zero => rw [PhiOnB_zero]; exact BlockComm.zero
    | succ n =>
      have htsm : ∀ l, ContDiffOn ℝ ∞ (truncPhiOnB P D H (n + 1) l) D := fun l ↦ by
        unfold truncPhiOnB; split_ifs with h
        · exact hsmΦ l
        · exact contDiffOn_const
      have htc : ∀ l, ∀ x ∈ D, BlockComm P (truncPhiOnB P D H (n + 1) l x) := fun l x hx ↦ by
        unfold truncPhiOnB; split_ifs with h
        · exact ih l h x hx
        · exact BlockComm.zero
      rw [PhiOnB_succ]
      exact BlockComm.smul _ (blockComm_cellAvgInvB hP hPs (hHc s hs) (hunit s hs)
        (blockComm_cellCoeffOn hD hsm htsm hHc htc hs _ _))

/-- **The cell condition at every order** for the block corrections. -/
theorem cellCoeffOn_PhiOnB_eq_zero {P : Fin r → 𝕄} (hP : ∀ i, IsStarProjection (P i)) (hPs : ∑ i, P i = 1)
    {D : Set ℝ} (hD : UniqueDiffOn ℝ D) (H : ℝ → 𝕄)
    (hunit : ∀ s ∈ D, IsUnit (cellAvgLB P (H s))) (hsm : ContDiffOn ℝ ∞ H D)
    (hHc : ∀ s ∈ D, BlockComm P (H s)) : ∀ q, 1 ≤ q → ∀ s ∈ D, cellCoeffOn D H (PhiOnB P D H) q s = 0 := by
  intro q hq s hs
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  have hsmΦ := contDiffOn_PhiOnB P hD H hunit hsm
  have hcΦ := blockComm_PhiOnB hP hPs hD H hunit hsm hHc
  have htsm : ∀ l, ContDiffOn ℝ ∞ (truncPhiOnB P D H (n + 1) l) D := fun l ↦ by
    unfold truncPhiOnB; split_ifs with h
    · exact hsmΦ l
    · exact contDiffOn_const
  have htc : ∀ l, ∀ x ∈ D, BlockComm P (truncPhiOnB P D H (n + 1) l x) := fun l x hx ↦ by
    unfold truncPhiOnB; split_ifs with h
    · exact hcΦ l x hx
    · exact BlockComm.zero
  have hagree : ∀ l, 1 ≤ l → l ≤ n + 1 →
      EqOn (Function.update (PhiOnB P D H) (n + 1) 0 l) (truncPhiOnB P D H (n + 1) l) D := by
    intro l hl1 hl2
    rcases eq_or_lt_of_le hl2 with rfl | hlt
    · intro x _
      simp [truncPhiOnB]
    · rw [Function.update_of_ne hlt.ne, truncPhiOnB, if_pos hlt]
      exact fun _ _ ↦ rfl
  set c := cellCoeffOn D H (truncPhiOnB P D H (n + 1)) (n + 1) s with hcdef
  have hc : BlockComm P c := blockComm_cellCoeffOn hD hsm htsm hHc htc hs _ _
  have hsplit : cellCoeffOn D H (PhiOnB P D H) (n + 1) s = c - I • cellAvgL (H s) (PhiOnB P D H (n + 1) s) := by
    unfold cellCoeffOn
    rw [dysonOn_succ_split H _ hs, dysonOn_congr H hs (n + 1) hagree, cellAvgL_apply]
    rfl
  rw [hsplit, PhiOnB_succ, ← hcdef, cellAvgL_smul, cellAvgL_cellAvgInvB hP hPs (hHc s hs) (hunit s hs) hc,
    smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, sub_self]

/-- The block corrections are Hermitian. -/
theorem PhiOnB_isHermitian {P : Fin r → 𝕄} (hP : ∀ i, IsStarProjection (P i)) (hPs : ∑ i, P i = 1)
    {D : Set ℝ} (hD : UniqueDiffOn ℝ D) (H : ℝ → 𝕄)
    (hH : ∀ s ∈ D, (H s).IsHermitian) (hunit : ∀ s ∈ D, IsUnit (cellAvgLB P (H s))) (hsm : ContDiffOn ℝ ∞ H D)
    (hHc : ∀ s ∈ D, BlockComm P (H s)) : ∀ n, ∀ s ∈ D, (PhiOnB P D H n s).IsHermitian := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hs
    cases n with
    | zero => rw [PhiOnB_zero]; exact Matrix.isHermitian_zero
    | succ n =>
      have hΦ : ∀ l, ∀ x ∈ D, (truncPhiOnB P D H (n + 1) l x).IsHermitian := fun l x hx ↦ by
        unfold truncPhiOnB
        split_ifs with h
        · exact ih l h x hx
        · exact Matrix.isHermitian_zero
      have hu : ∀ m τ, (uCoeffOn D H (truncPhiOnB P D H (n + 1)) m s τ).IsHermitian :=
        fun m τ ↦ uCoeffOn_isHermitian hH hΦ m hs τ
      have hlow : ∀ l, 1 ≤ l → l ≤ n → cellCoeffOn D H (truncPhiOnB P D H (n + 1)) l s = 0 := by
        intro l hl1 hl2
        rw [cellCoeffOn, dysonOn_congr H hs l
          (fun k _ hk x _ ↦ by rw [truncPhiOnB_eq P D H (by omega)])]
        exact cellCoeffOn_PhiOnB_eq_zero hP hPs hD H hunit hsm hHc l hl1 s hs
      have hc := cellCoeffOn_add_star hu n hlow
      rw [PhiOnB_succ]
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_smul, ← Matrix.star_eq_conjTranspose,
        ← cellAvgInvB_star hP (hH s hs) (hunit s hs), eq_neg_of_add_eq_zero_right hc, map_neg, smul_neg,
        star_neg, Complex.star_def, Complex.conj_I, neg_neg, neg_smul]


/-! ## When is `L_B` invertible: non-aliasing on the transitions within the blocks -/

/-- `L_B` is invertible as soon as `S(ad_H)` is injective on block-diagonal matrices. -/
theorem isUnit_cellAvgLB_of_injOn {P : Fin r → 𝕄} (hP : ∀ i, IsStarProjection (P i)) (hPs : ∑ i, P i = 1)
    {H : 𝕄} (hH : BlockComm P H)
    (hinj : ∀ Y, BlockComm P Y → cellAvg H Y = 0 → Y = 0) : IsUnit (cellAvgLB P H) := by
  have hinjL : Function.Injective (cellAvgLB P H) := by
    refine (injective_iff_map_eq_zero (cellAvgLB P H)).mpr fun X hX ↦ ?_
    have hX' : cellAvg H (pinchL P X) + (X - pinchL P X) = 0 := by rw [← cellAvgLB_apply]; exact hX
    -- apply the pinching: `Π (S(ΠX)) = S(ΠX)` and `Π (X − ΠX) = 0`
    have hpin := congrArg (pinchL P) hX'
    rw [map_add, map_sub, pinchL_of_blockComm hP hPs (blockComm_cellAvg hH (blockComm_pinchL hP hPs X)),
      pinchL_of_blockComm hP hPs (blockComm_pinchL hP hPs X), sub_self, add_zero, map_zero] at hpin
    have hzero := hinj _ (blockComm_pinchL hP hPs X) hpin
    rw [hpin, hzero, zero_add, sub_zero] at hX'
    exact hX'
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨hinjL, (LinearMap.injective_iff_surjective (f := (cellAvgLB P H : 𝕄 →ₗ[ℝ] 𝕄))).mp hinjL⟩

/-- **Non-aliasing on coupled transitions suffices.** If `H` has a resolution `R` (spectral projections `R.P p`,
eigenvalues `R.μ p`) whose projections commute with the blocks, and `S(μ_p − μ_q) ≠ 0` whenever both `R.P p` and
`R.P q` meet a common block (`Pᵢ R.P p ≠ 0 ≠ Pᵢ R.P q`), then `L_B` is invertible: only differences of eigenvalues
within the same block matter. -/
theorem isUnit_cellAvgLB_of_resolution {P : Fin r → 𝕄} (hP : ∀ i, IsStarProjection (P i)) (hPs : ∑ i, P i = 1)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Killing.Resolution (Fin d) ι) {H : 𝕄} (hR : R.H = H) (hRc : ∀ p i, P i * R.P p = R.P p * P i)
    (hS : ∀ p q, (∃ i, P i * R.P p ≠ 0 ∧ P i * R.P q ≠ 0) → cellSinc (R.μ p - R.μ q) ≠ 0) :
    IsUnit (cellAvgLB P H) := by
  have hH : BlockComm P H := fun i ↦ by
    rw [← hR, Killing.Resolution.H, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [mul_smul_comm, smul_mul_assoc, hRc p i]
  refine isUnit_cellAvgLB_of_injOn hP hPs hH fun Y hY hSY ↦ ?_
  rw [cellAvg_eq_fAd R hR] at hSY
  have hblock : ∀ p q, R.P p * Y * R.P q = 0 := by
    intro p q
    by_cases hpq : ∃ i, P i * R.P p ≠ 0 ∧ P i * R.P q ≠ 0
    · have h := R.block_fAd cellSinc Y p q
      rw [hSY, Matrix.mul_zero, Matrix.zero_mul] at h
      exact (smul_eq_zero.mp h.symm).resolve_left (hS p q hpq)
    · push_neg at hpq
      have hsum : R.P p * Y * R.P q = ∑ i, (P i * R.P p) * Y * (P i * R.P q) := by
        have e : ∀ i, (P i * R.P p) * Y * (P i * R.P q) = R.P p * (P i * Y) * R.P q := fun i ↦ by
          calc P i * R.P p * Y * (P i * R.P q) = R.P p * P i * (Y * P i) * R.P q := by
                rw [hRc p i]; simp only [mul_assoc]
            _ = R.P p * P i * (P i * Y) * R.P q := by rw [hY i]
            _ = R.P p * (P i * P i) * Y * R.P q := by simp only [mul_assoc]
            _ = R.P p * (P i * Y) * R.P q := by rw [(hP i).isIdempotentElem.eq]; simp only [mul_assoc]
        simp only [e, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, hPs, one_mul]
      rw [hsum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases h1 : P i * R.P p = 0
      · rw [h1, zero_mul, zero_mul]
      · rw [hpq i h1, mul_zero]
  rw [← R.sum_block Y]
  exact Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ hblock p q

/-- Full non-aliasing gives non-aliasing on the blocks: the width / non-aliased theorems are special cases. -/
theorem isUnit_cellAvgLB_of_isUnit {P : Fin r → 𝕄} (hP : ∀ i, IsStarProjection (P i)) (hPs : ∑ i, P i = 1)
    {H : 𝕄} (hH : BlockComm P H) (hu : IsUnit (cellAvgL H)) :
    IsUnit (cellAvgLB P H) :=
  isUnit_cellAvgLB_of_injOn hP hPs hH fun Y _ hY ↦ by
    have hinj := (ContinuousLinearMap.isUnit_iff_bijective.mp hu).1
    exact hinj (by rw [cellAvgL_apply, hY, map_zero])

/-! ## Theorem 1 for coupled transitions -/

/-- **Theorem 1 with non-aliasing only on the coupled transitions (item 13b).** Let `P₁, …, P_r` be orthogonal
projections with `Σᵢ Pᵢ = 1` commuting with `H(s)` for every `s ∈ [0, 1]`, `H` Hermitian and `C^∞` on `[0, 1]`, and
suppose `S(ad_{H(s)})` is invertible on block-diagonal matrices for every `s` (`IsUnit (cellAvgLB P (H s))`; e.g.
`isUnit_cellAvgLB_of_resolution`: `λ_p(s) − λ_q(s) ∉ 2πℤ ∖ {0}` for eigenvalues of the same block; transitions
between different blocks may alias). Then the block corrections `Φ = PhiOnB P (Icc 0 1) H` are `C^∞`, Hermitian and
block diagonal on `[0, 1]`, solve the cell condition at every order there, and for every `K` there is `C_K` with the two
global bounds of Theorem 1 and the end-factor bounds, for every `T ≥ 2` and every evolution `U_K` of `t ↦ H_K(t/T)`. -/
theorem thm_all_coupled {P : Fin r → 𝕄} (hP : ∀ i, IsStarProjection (P i)) (hPs : ∑ i, P i = 1)
    (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hHc : ∀ s ∈ Icc (0 : ℝ) 1, BlockComm P (H s))
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgLB P (H s))) (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) :
    (∀ n, ContDiffOn ℝ ∞ (PhiOnB P (Icc 0 1) H n) (Icc 0 1)) ∧
      (∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (PhiOnB P (Icc 0 1) H n s).IsHermitian) ∧
      (∀ n, ∀ s ∈ Icc (0 : ℝ) 1, BlockComm P (PhiOnB P (Icc 0 1) H n s)) ∧
      (∀ q, 1 ≤ q → ∀ s ∈ Icc (0 : ℝ) 1, cellCoeffOn (Icc 0 1) H (PhiOnB P (Icc 0 1) H) q s = 0) ∧
      (∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄,
        IsEvolution (fun t ↦ corrGen H (PhiOnB P (Icc 0 1) H) K (1 / T) (t / T)) U 0 T →
        ‖orderedProd (T - 1) (fun j ↦ evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) -
          U ((T : ℝ) - 1 / 2) * star (U (1 / 2))‖ ≤ C / T ^ K ∧
        ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) -
          (evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T))) * U T *
            (star (U (1 / 2)) * evol (H 0) (1 / 2))‖ ≤ C / T ^ K ∧
        ‖star (U (1 / 2)) * evol (H 0) (1 / 2) - 1‖ ≤ C / T ∧
        ‖evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T)) - 1‖ ≤ C / T) := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hsmΦ := contDiffOn_PhiOnB P hD H hunit hsm
  have hhΦ := PhiOnB_isHermitian hP hPs hD H hH hunit hsm hHc
  have hcellΦ := cellCoeffOn_PhiOnB_eq_zero hP hPs hD H hunit hsm hHc
  refine ⟨hsmΦ, hhΦ, blockComm_PhiOnB hP hPs hD H hunit hsm hHc, hcellΦ, fun K ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := all_orders_global_on_abs H hH hsmΦ hhΦ hcellΦ hsm K
  obtain ⟨C', hC0', hC'⟩ := all_orders_global_halfstep_on_abs H hH hsmΦ hhΦ hcellΦ hsm K
  obtain ⟨C'', hC0'', hC''⟩ := end_factors_sub_one_le_abs H hH hsmΦ hhΦ hcellΦ hsm K
  refine ⟨C + C' + C'', by positivity, fun T hT U hU ↦ ?_⟩
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  obtain ⟨hF0, hF1⟩ := hC'' T hT U hU
  refine ⟨(hC T hT U hU).trans ?_, (hC' T hT U hU).trans ?_, hF0.trans ?_, hF1.trans ?_⟩
  all_goals gcongr; linarith

end RoundedClocksExt
