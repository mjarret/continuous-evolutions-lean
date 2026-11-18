/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersNormalFormTune
public import RoundedClocksExt.AllOrdersNormalFormGenerator

/-!
# Target C (item 15a): the Cayley unitarization of a nearly unitary gauge

For a matrix `V` close to `1` put `K = (1 + V)⁻¹`, `A = K − K⋆` (anti-Hermitian) and the Cayley transform
`W = (1 − A)(1 + A)⁻¹`. Then `W` is exactly unitary, `W = V` when `V` is unitary, and in general
`W − V = −(1 + V) σ (1 + A)⁻¹` with `σ = K⋆ (V⋆V − 1) K`. So `W` differs from `V` by the defect `V⋆V − 1`,
and for a differentiable family the derivatives differ by the defect and its derivative.

* `cay_spec`: unitarity of `W`, the error formula, and the norm bounds, for `‖V − 1‖ ≤ 1/8`;
* `cay_deriv`: for a family `V(t)` with `‖V − 1‖ ≤ 1/8`, `‖V'‖ ≤ b`, `‖V⋆V − 1‖ ≤ r` and `‖(V⋆V)'‖ ≤ r`:
  `‖W − V‖ ≤ 6r` and `‖W' − V'‖ ≤ (38b + 6)r`.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem norm_one_le_one : ‖(1 : 𝕄)‖ ≤ 1 := norm_le_one_of_star_mul_self (by rw [star_one, Matrix.one_mul])

/-- `(1 + V)⁻¹`, written through the Neumann-invertible `1 + (V − 1)/2`. -/
def cayK (V : 𝕄) : 𝕄 := (2⁻¹ : ℝ) • Ring.inverse (1 + (2⁻¹ : ℝ) • (V - 1))

/-- `A = K − K⋆`. -/
def cayA (V : 𝕄) : 𝕄 := cayK V - star (cayK V)

/-- The Cayley unitarization `W = (1 − A)(1 + A)⁻¹`. -/
def cayW (V : 𝕄) : 𝕄 := (1 - cayA V) * Ring.inverse (1 + cayA V)

theorem norm_half_smul (X : 𝕄) : ‖(2⁻¹ : ℝ) • X‖ = 2⁻¹ * ‖X‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]

theorem cayK_spec {V : 𝕄} (hV : ‖V - 1‖ ≤ 1 / 8) :
    IsUnit (1 + (2⁻¹ : ℝ) • (V - 1)) ∧ ‖Ring.inverse (1 + (2⁻¹ : ℝ) • (V - 1))‖ ≤ 2 ∧
      (1 + V) * cayK V = 1 ∧ cayK V * (1 + V) = 1 ∧ ‖cayK V‖ ≤ 1 := by
  set y : 𝕄 := 1 + (2⁻¹ : ℝ) • (V - 1) with hy
  have ht : ‖(2⁻¹ : ℝ) • (V - 1)‖ ≤ 1 / 2 := by rw [norm_half_smul]; linarith
  obtain ⟨hu, hinv⟩ := inverse_one_add_le _ ht
  have hinv2 : ‖Ring.inverse y‖ ≤ 2 := hinv.trans (by linarith [norm_one_le_one (d := d)])
  have h1V : 1 + V = (2 : ℝ) • y := by
    rw [hy, smul_add, smul_smul]; norm_num; rw [two_smul]; abel
  refine ⟨hu, hinv2, ?_, ?_, ?_⟩
  · rw [h1V, cayK, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Ring.mul_inverse_cancel _ hu]; norm_num
  · rw [h1V, cayK, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Ring.inverse_mul_cancel _ hu]; norm_num
  · rw [cayK, norm_half_smul]; linarith [hinv, norm_one_le_one (d := d)]

/-- **The Cayley unitarization.** For `‖V − 1‖ ≤ 1/8`: `1 + A` is invertible with `‖(1 + A)⁻¹‖ ≤ 2`,
`‖A‖ ≤ 1/8`, `W⋆W = 1`, and `W − V = −(1 + V) σ (1 + A)⁻¹` with `σ = K⋆ (V⋆V − 1) K`. -/
theorem cay_spec {V : 𝕄} (hV : ‖V - 1‖ ≤ 1 / 8) :
    IsUnit (1 + cayA V) ∧ ‖Ring.inverse (1 + cayA V)‖ ≤ 2 ∧ ‖cayA V‖ ≤ 1 / 8 ∧
      star (cayW V) * cayW V = 1 ∧
      cayW V - V = -((1 + V) * (star (cayK V) * (star V * V - 1) * cayK V) * Ring.inverse (1 + cayA V)) := by
  obtain ⟨-, -, hK1, hK2, hKn⟩ := cayK_spec hV
  set K := cayK V with hKdef
  set A := cayA V with hAdef
  have hVK : V * K = 1 - K := by
    have h := hK1; rw [Matrix.add_mul, Matrix.one_mul] at h; rw [← h]; abel
  have hKV : K * V = 1 - K := by
    have h := hK2; rw [Matrix.mul_add, Matrix.mul_one] at h; rw [← h]; abel
  have hKsV : star K * star V = 1 - star K := by
    rw [← StarMul.star_mul, hVK, star_sub, star_one]
  -- `A` is small
  set E : 𝕄 := K - (2⁻¹ : ℝ) • (1 : 𝕄) with hE
  have hE' : E = (2⁻¹ : ℝ) • (K * (1 - V)) := by
    rw [Matrix.mul_sub, Matrix.mul_one, hKV, hE]; module
  have hEn : ‖E‖ ≤ 1 / 16 := by
    rw [hE', norm_half_smul]
    have := norm_mul_le K (1 - V)
    rw [norm_sub_rev] at this
    nlinarith [norm_nonneg K, norm_nonneg (V - 1)]
  have hAE : A = E - star E := by
    rw [hAdef, cayA, ← hKdef, hE, star_sub, star_smul, star_one, star_trivial (2⁻¹ : ℝ)]; abel
  have hAn : ‖A‖ ≤ 1 / 8 := by
    rw [hAE]; refine (norm_sub_le _ _).trans ?_; rw [norm_star]; linarith
  obtain ⟨hu, hinv⟩ := inverse_one_add_le A (by linarith)
  have hM2 : ‖Ring.inverse (1 + A)‖ ≤ 2 := hinv.trans (by linarith [norm_one_le_one (d := d)])
  set M := Ring.inverse (1 + A) with hMdef
  have hM1 : (1 + A) * M = 1 := Ring.mul_inverse_cancel _ hu
  have hstarA : star A = -A := by rw [hAdef, cayA, star_sub, star_star, neg_sub]
  have hMs : star M * (1 - A) = 1 := by
    have h := congrArg star hM1
    rwa [StarMul.star_mul, star_add, star_one, hstarA, ← sub_eq_add_neg] at h
  have hstarW : star (cayW V) = star M * (1 + A) := by
    rw [cayW, StarMul.star_mul, star_sub, star_one, ← hAdef, hstarA, sub_neg_eq_add]
  have hunit : star (cayW V) * cayW V = 1 := by
    have hc : (1 + A) * (1 - A) = (1 - A) * (1 + A) := by noncomm_ring
    calc star (cayW V) * cayW V = star M * ((1 + A) * (1 - A)) * M := by
          rw [hstarW, cayW, ← hAdef, ← hMdef]; noncomm_ring
      _ = (star M * (1 - A)) * ((1 + A) * M) := by rw [hc]; noncomm_ring
      _ = 1 := by rw [hMs, hM1, Matrix.one_mul]
  -- the error formula
  have hσ : star K * (star V * V - 1) * K = 1 - K - star K := by
    calc star K * (star V * V - 1) * K = (star K * star V) * (V * K) - star K * K := by noncomm_ring
      _ = (1 - star K) * (1 - K) - star K * K := by rw [hKsV, hVK]
      _ = 1 - K - star K := by noncomm_ring
  have hkey : V * (1 + A) - (1 + V) * (star K * (star V * V - 1) * K) = 1 - A := by
    rw [hσ, hAdef, cayA, ← hKdef]
    have : V * (1 + (K - star K)) - (1 + V) * (1 - K - star K) = V * K + V * K - 1 + K + star K := by
      noncomm_ring
    rw [this, hVK]; abel
  refine ⟨hu, hM2, hAn, hunit, ?_⟩
  rw [cayW, ← hAdef, ← hMdef, ← hkey, Matrix.sub_mul, Matrix.mul_assoc V, hM1, Matrix.mul_one]
  abel

/-- The derivative of `t ↦ (f t)⁻¹` at a unit. -/
theorem hasDerivWithinAt_ringInverse {f : ℝ → 𝕄} {f' : 𝕄} {S : Set ℝ} {s : ℝ}
    (hf : HasDerivWithinAt f f' S s) (hu : IsUnit (f s)) :
    HasDerivWithinAt (fun t ↦ Ring.inverse (f t)) (-(Ring.inverse (f s) * f' * Ring.inverse (f s))) S s := by
  obtain ⟨u, hu⟩ := hu
  have hl : HasFDerivAt Ring.inverse (-(ContinuousLinearMap.mulLeftRight ℝ 𝕄 ↑u⁻¹ ↑u⁻¹)) (f s) :=
    hu ▸ hasFDerivAt_ringInverse u
  have h := hl.comp_hasDerivWithinAt s hf
  rw [← hu]
  simpa [Ring.inverse_unit, ContinuousLinearMap.mulLeftRight_apply, Function.comp_def] using h

/-- **Derivative of the Cayley unitarization.** Let `V` have derivative `V' s` at `s` within `S`, with
`‖V t − 1‖ ≤ 1/8` on `S`, `‖V' s‖ ≤ b`, `‖V(s)⋆V(s) − 1‖ ≤ r` and `‖V'(s)⋆V(s) + V(s)⋆V'(s)‖ ≤ r`. Then
`t ↦ cayW (V t)` has a derivative `W'` at `s` within `S` with `‖W' − V' s‖ ≤ (38 b + 6) r`, and
`‖cayW (V s) − V s‖ ≤ 6 r`. -/
theorem cay_deriv {V : ℝ → 𝕄} {V' : 𝕄} {S : Set ℝ} {s : ℝ} (hs : s ∈ S) (hV : HasDerivWithinAt V V' S s)
    (h1 : ∀ t ∈ S, ‖V t - 1‖ ≤ 1 / 8) {b r : ℝ} (hb : ‖V'‖ ≤ b)
    (hr : ‖star (V s) * V s - 1‖ ≤ r) (hr' : ‖star V' * V s + star (V s) * V'‖ ≤ r) :
    ‖cayW (V s) - V s‖ ≤ 6 * r ∧
      ∃ W' : 𝕄, HasDerivWithinAt (fun t ↦ cayW (V t)) W' S s ∧ ‖W' - V'‖ ≤ (38 * b + 6) * r := by
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hb
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hr
  obtain ⟨hyu, hyn, -, -, hKn⟩ := cayK_spec (h1 s hs)
  obtain ⟨hAu, hMn, -, -, hWV⟩ := cay_spec (h1 s hs)
  set K : ℝ → 𝕄 := fun t ↦ cayK (V t) with hKdef
  set A : ℝ → 𝕄 := fun t ↦ cayA (V t) with hAdef
  set M : ℝ → 𝕄 := fun t ↦ Ring.inverse (1 + A t) with hMdef
  set R : ℝ → 𝕄 := fun t ↦ star (V t) * V t - 1 with hRdef
  set σ : ℝ → 𝕄 := fun t ↦ star (K t) * R t * K t with hσdef
  -- derivatives of the pieces
  set yi := Ring.inverse (1 + (2⁻¹ : ℝ) • (V s - 1)) with hyi
  set K' : 𝕄 := (2⁻¹ : ℝ) • (-(yi * ((2⁻¹ : ℝ) • V') * yi)) with hK'
  have hK : HasDerivWithinAt K K' S s := by
    have hy : HasDerivWithinAt (fun t ↦ 1 + (2⁻¹ : ℝ) • (V t - 1)) ((2⁻¹ : ℝ) • V') S s :=
      ((hV.sub_const 1).const_smul (2⁻¹ : ℝ)).const_add 1
    exact (hasDerivWithinAt_ringInverse hy hyu).const_smul (2⁻¹ : ℝ)
  have hyi : ‖yi‖ ≤ 2 := hyn
  have hKs : ‖K s‖ ≤ 1 := hKn
  have hK'n : ‖K'‖ ≤ b := by
    have h3 : ‖yi * ((2⁻¹ : ℝ) • V') * yi‖ ≤ ‖yi‖ * (2⁻¹ * ‖V'‖) * ‖yi‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
        (by rw [norm_half_smul])) (norm_nonneg _))
    have : ‖yi‖ * (2⁻¹ * ‖V'‖) * ‖yi‖ ≤ 2 * (2⁻¹ * b) * 2 := by gcongr
    rw [hK', norm_half_smul, norm_neg]; linarith
  set A' : 𝕄 := K' - star K' with hA'
  have hA : HasDerivWithinAt A A' S s := hK.sub hK.star
  have hA'n : ‖A'‖ ≤ 2 * b := by
    rw [hA']; refine (norm_sub_le _ _).trans ?_; rw [norm_star]; linarith
  set M' : 𝕄 := -(M s * A' * M s) with hM'
  have hM : HasDerivWithinAt M M' S s := hasDerivWithinAt_ringInverse (hA.const_add 1) hAu
  have hMs : ‖M s‖ ≤ 2 := hMn
  have hM'n : ‖M'‖ ≤ 8 * b := by
    rw [hM', norm_neg]
    have h := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le (M s) A') (norm_nonneg (M s)))
    have : ‖M s‖ * ‖A'‖ * ‖M s‖ ≤ 2 * (2 * b) * 2 := by gcongr
    linarith
  set R' : 𝕄 := star V' * V s + star (V s) * V' with hR'
  have hR : HasDerivWithinAt R R' S s := (hV.star.mul hV).sub_const 1
  set σ' : 𝕄 := star K' * R s * K s + star (K s) * R' * K s + star (K s) * R s * K' with hσ'
  have hσd : HasDerivWithinAt σ σ' S s := by
    have := (hK.star.mul hR).mul hK
    convert this using 1
    rw [hσ']; simp only [Pi.mul_apply]; noncomm_ring
  have hσn : ‖σ s‖ ≤ r := by
    have h := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le (star (K s)) (R s)) (norm_nonneg (K s)))
    rw [norm_star] at h
    have : ‖K s‖ * ‖R s‖ * ‖K s‖ ≤ 1 * r * 1 := by gcongr
    linarith
  have hσ'n : ‖σ'‖ ≤ 2 * b * r + r := by
    rw [hσ']
    have t1 : ‖star K' * R s * K s‖ ≤ b * r * 1 := by
      refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_)
      rw [norm_star]; gcongr
    have t2 : ‖star (K s) * R' * K s‖ ≤ 1 * r * 1 := by
      refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_)
      rw [norm_star]; gcongr
    have t3 : ‖star (K s) * R s * K'‖ ≤ 1 * r * b := by
      refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_)
      rw [norm_star]; gcongr
    refine norm_add₃_le.trans ?_
    linarith
  have h1Vn : ‖1 + V s‖ ≤ 3 := by
    have : 1 + V s = (1 + 1) + (V s - 1) := by abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    have := norm_add_le (1 : 𝕄) 1
    linarith [norm_one_le_one (d := d), h1 s hs]
  -- `W = V − (1 + V) σ M` on `S`
  set F : ℝ → 𝕄 := fun t ↦ V t - (1 + V t) * σ t * M t with hF
  have hEq : EqOn (fun t ↦ cayW (V t)) F S := fun t ht ↦ by
    have h := (cay_spec (h1 t ht)).2.2.2.2
    show cayW (V t) = V t - (1 + V t) * (star (cayK (V t)) * (star (V t) * V t - 1) * cayK (V t)) *
      Ring.inverse (1 + cayA (V t))
    rw [sub_eq_iff_eq_add] at h; rw [h]; abel
  set P' : 𝕄 := V' * σ s * M s + (1 + V s) * σ' * M s + (1 + V s) * σ s * M' with hP'
  have hP : HasDerivWithinAt (fun t ↦ (1 + V t) * σ t * M t) P' S s := by
    have := ((hV.const_add 1).mul hσd).mul hM
    convert this using 1
    rw [hP']; simp only [Pi.mul_apply]; noncomm_ring
  refine ⟨?_, V' - P', (hV.sub hP).congr_of_mem (fun t ht ↦ hEq ht) hs, ?_⟩
  · rw [hWV, norm_neg]
    show ‖(1 + V s) * σ s * M s‖ ≤ 6 * r
    have h := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le (1 + V s) (σ s)) (norm_nonneg (M s)))
    have : ‖1 + V s‖ * ‖σ s‖ * ‖M s‖ ≤ 3 * r * 2 := by gcongr
    linarith
  · rw [sub_sub_cancel_left, norm_neg, hP']
    have t1 : ‖V' * σ s * M s‖ ≤ b * r * 2 := by
      refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_)
      gcongr
    have t2 : ‖(1 + V s) * σ' * M s‖ ≤ 3 * (2 * b * r + r) * 2 := by
      refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_)
      gcongr
    have t3 : ‖(1 + V s) * σ s * M'‖ ≤ 3 * r * (8 * b) := by
      refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_)
      gcongr
    have e : b * r * 2 + 3 * (2 * b * r + r) * 2 + 3 * r * (8 * b) = (38 * b + 6) * r := by ring
    refine norm_add₃_le.trans ?_
    linarith

/-- The Hermitian part `(X + X⋆)/2`. -/
def hermHalf (X : 𝕄) : 𝕄 := (2⁻¹ : ℝ) • (X + star X)

theorem norm_hermHalf_le (X : 𝕄) : ‖hermHalf X‖ ≤ ‖X‖ := by
  rw [hermHalf, norm_half_smul]
  have := norm_add_le X (star X)
  rw [norm_star] at this
  linarith

theorem hermHalf_sub (X Y : 𝕄) : hermHalf (X - Y) = hermHalf X - hermHalf Y := by
  simp only [hermHalf, star_sub]; module

theorem hermHalf_of_star_eq {X : 𝕄} (h : star X = X) : hermHalf X = X := by
  rw [hermHalf, h]; module

/-- **From a nearly unitary intertwiner to a unitary normal form (pointwise).** Let `V` be differentiable within
`S` at `s ∈ S` (derivative `V'`), `‖V t − 1‖ ≤ 1/8` on `S`, `‖V'‖ ≤ b`, `‖V⋆V − 1‖ ≤ r`, `‖(V⋆V)'‖ ≤ r`, and
suppose `V` intertwines a matrix `L` with `𝒟` up to `e`: `‖L V − iεV' − V𝒟‖ ≤ e`, with `‖L‖, ‖𝒟‖ ≤ ℓ`, `0 ≤ ε`.
Then the Cayley unitarization `W = cayW ∘ V` is unitary, has a derivative `W'` at `s`, and
`‖L W − iεW' − W𝒟‖ ≤ e + 12ℓr + ε(38b + 6)r`; if moreover `L` is Hermitian and `S` has unique derivatives at `s`,
the gauged generator `W⋆LW − iεW⋆W'` is within the same bound of the Hermitian part of `𝒟`. -/
theorem cay_intertwine {V : ℝ → 𝕄} {V' L 𝒟 : 𝕄} {S : Set ℝ} {s : ℝ} (hs : s ∈ S)
    (hV : HasDerivWithinAt V V' S s) (h1 : ∀ t ∈ S, ‖V t - 1‖ ≤ 1 / 8) {b r e ℓ ε : ℝ} (hε : 0 ≤ ε)
    (hb : ‖V'‖ ≤ b) (hr : ‖star (V s) * V s - 1‖ ≤ r) (hr' : ‖star V' * V s + star (V s) * V'‖ ≤ r)
    (he : ‖L * V s - I • (ε • V') - V s * 𝒟‖ ≤ e) (hL : ‖L‖ ≤ ℓ) (h𝒟 : ‖𝒟‖ ≤ ℓ) :
    ∃ W' : 𝕄, HasDerivWithinAt (fun t ↦ cayW (V t)) W' S s ∧ star (cayW (V s)) * cayW (V s) = 1 ∧
      ‖cayW (V s) - V s‖ ≤ 6 * r ∧
      ‖L * cayW (V s) - I • (ε • W') - cayW (V s) * 𝒟‖ ≤ e + 12 * ℓ * r + ε * ((38 * b + 6) * r) ∧
      (star L = L → UniqueDiffWithinAt ℝ S s →
        ‖star (cayW (V s)) * (L * cayW (V s)) - I • (ε • (star (cayW (V s)) * W')) - hermHalf 𝒟‖ ≤
          e + 12 * ℓ * r + ε * ((38 * b + 6) * r)) := by
  obtain ⟨hWV, W', hW, hW'⟩ := cay_deriv hs hV h1 hb hr hr'
  have hℓ : 0 ≤ ℓ := (norm_nonneg _).trans hL
  have hunit : ∀ t ∈ S, star (cayW (V t)) * cayW (V t) = 1 := fun t ht ↦ (cay_spec (h1 t ht)).2.2.2.1
  set W := cayW (V s) with hWdef
  have hWn : ‖W‖ ≤ 1 := norm_le_one_of_star_mul_self (hunit s hs)
  have hWs : ‖star W‖ ≤ 1 := by rw [norm_star]; exact hWn
  have hint : ‖L * W - I • (ε • W') - W * 𝒟‖ ≤ e + 12 * ℓ * r + ε * ((38 * b + 6) * r) := by
    have hdecomp : L * W - I • (ε • W') - W * 𝒟 = (L * V s - I • (ε • V') - V s * 𝒟) + L * (W - V s) -
        I • (ε • (W' - V')) - (W - V s) * 𝒟 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, smul_sub, smul_sub]; abel
    rw [hdecomp]
    have t2 : ‖L * (W - V s)‖ ≤ ℓ * (6 * r) := (norm_mul_le _ _).trans (mul_le_mul hL hWV (norm_nonneg _) hℓ)
    have t3 : ‖I • (ε • (W' - V'))‖ ≤ ε * ((38 * b + 6) * r) := by
      rw [norm_smul, Complex.norm_I, one_mul, norm_smul, Real.norm_of_nonneg hε]
      exact mul_le_mul_of_nonneg_left hW' hε
    have t4 : ‖(W - V s) * 𝒟‖ ≤ 6 * r * ℓ := (norm_mul_le _ _).trans (mul_le_mul hWV h𝒟 (norm_nonneg _)
      ((norm_nonneg _).trans hWV))
    have := norm_sub_le ((L * V s - I • (ε • V') - V s * 𝒟) + L * (W - V s) - I • (ε • (W' - V')))
      ((W - V s) * 𝒟)
    have := norm_sub_le ((L * V s - I • (ε • V') - V s * 𝒟) + L * (W - V s)) (I • (ε • (W' - V')))
    have := norm_add_le (L * V s - I • (ε • V') - V s * 𝒟) (L * (W - V s))
    nlinarith
  refine ⟨W', hW, hunit s hs, hWV, hint, fun hLh huniq ↦ ?_⟩
  -- the gauged generator is Hermitian
  have hskew : star W' * W + star W * W' = 0 := by
    have h1' : HasDerivWithinAt (fun t ↦ star (cayW (V t)) * cayW (V t)) (star W' * W + star W * W') S s :=
      hW.star.mul hW
    have h0 : HasDerivWithinAt (fun t ↦ star (cayW (V t)) * cayW (V t)) 0 S s :=
      (hasDerivWithinAt_const s S (1 : 𝕄)).congr_of_mem (fun t ht ↦ hunit t ht) hs
    exact huniq.eq_deriv _ h1' h0
  set N := star W * (L * W) - I • (ε • (star W * W')) with hN
  have hsk : star W' * W = -(star W * W') := eq_neg_of_add_eq_zero_left hskew
  have e1 : star (star W * (L * W)) = star W * (L * W) := by
    rw [StarMul.star_mul, StarMul.star_mul, star_star, hLh, Matrix.mul_assoc]
  have e2 : star (I • (ε • (star W * W'))) = I • (ε • (star W * W')) := by
    rw [star_smul, star_smul, star_trivial ε, Complex.star_def, Complex.conj_I, StarMul.star_mul, star_star, hsk,
      neg_smul, smul_neg, smul_neg, neg_neg]
  have hNh : star N = N := by rw [hN, star_sub, e1, e2]
  have hND : N - 𝒟 = star W * (L * W - I • (ε • W') - W * 𝒟) := by
    rw [hN, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc (star W) W,
      hunit s hs, Matrix.one_mul]
  have : N - hermHalf 𝒟 = hermHalf (N - 𝒟) := by rw [hermHalf_sub, hermHalf_of_star_eq hNh]
  rw [this]
  refine (norm_hermHalf_le _).trans ?_
  rw [hND]
  exact (norm_mul_le _ _).trans ((mul_le_mul hWs hint (norm_nonneg _) zero_le_one).trans (by rw [one_mul]))

end RoundedClocksExt
