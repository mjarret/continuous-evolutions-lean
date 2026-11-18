/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import Killing.Riccati

/-!
# Smooth branches: the Riccati frame depends smoothly on time

* `contDiff_branch`: a branch `g` of solutions of `f (t, g t) = 0` with `f` of class `Cⁿ`, injective partial
  derivative along the branch, and local uniqueness in a ball around each point, is of class `Cⁿ`
  (implicit function theorem, Mathlib `IsContDiffImplicitAt`, plus uniqueness to glue the local branches).
* `riccati_branch`: under the separation hypotheses of `riccati_exists` at every time, with `A, P` of class `Cⁿ`,
  the Riccati solution `X(t)` (`‖X‖ ≤ 2γ/δ`) is of class `Cⁿ`. The partial derivative of the Riccati map is the
  Sylvester operator of the blocks `Q (A − m) Q − X P A Q` and `P (A − m) P + P A X`, separated by
  `δ − 2γ‖X‖ > 0`.
-/

@[expose] public section

open Matrix Complex Filter Topology

noncomputable section

namespace Killing

open scoped Matrix.Norms.L2Operator
open Set

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **Smooth branch of an implicit equation.** -/
theorem contDiff_branch {n : WithTop ℕ∞} (hn : n ≠ 0) {f : ℝ × 𝕄 → 𝕄} (hf : ContDiff ℝ n f)
    {g : ℝ → 𝕄} (hfg : ∀ t, f (t, g t) = 0)
    (hinj : ∀ t, Function.Injective (fderiv ℝ (fun Y ↦ f (t, Y)) (g t)))
    (huniq : ∀ t₀, ∃ R, ‖g t₀‖ < R ∧ ∀ t Y, f (t, Y) = 0 → ‖Y‖ < R → Y = g t) :
    ContDiff ℝ n g := by
  rw [contDiff_iff_contDiffAt]
  intro t₀
  set u : ℝ × 𝕄 := (t₀, g t₀)
  have hf' : HasFDerivAt f (fderiv ℝ f u) u := ((hf.differentiable hn) u).hasFDerivAt
  set L := (fderiv ℝ f u).comp (ContinuousLinearMap.inr ℝ ℝ 𝕄)
  have hpart : HasFDerivAt (fun Y ↦ f (t₀, Y)) L (g t₀) :=
    hf'.comp (g t₀) (hasFDerivAt_prodMk_right t₀ (g t₀))
  have hinj' : Function.Injective L := by rw [← hpart.fderiv]; exact hinj t₀
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective (f := (L : 𝕄 →ₗ[ℝ] 𝕄))).mp hinj'
  have hI : IsContDiffImplicitAt n f (fderiv ℝ f u) u := ⟨hf', hf.contDiffAt, ⟨hinj', hsurj⟩, hn⟩
  obtain ⟨R, hR, hU⟩ := huniq t₀
  have hφ0 : hI.implicitFunction t₀ = g t₀ :=
    hI.eventually_implicitFunction_apply_eq.self_of_nhds rfl
  have hφc : ContinuousAt hI.implicitFunction t₀ := hI.contDiffAt_implicitFunction.continuousAt
  have h1 : ∀ᶠ t in 𝓝 t₀, f (t, hI.implicitFunction t) = 0 := by
    filter_upwards [hI.apply_implicitFunction] with t ht
    rw [ht]; exact hfg t₀
  have h2 : ∀ᶠ t in 𝓝 t₀, ‖hI.implicitFunction t‖ < R := by
    have : Tendsto (fun t ↦ ‖hI.implicitFunction t‖) (𝓝 t₀) (𝓝 ‖g t₀‖) := by
      rw [← hφ0]; exact hφc.norm
    exact this.eventually_lt_const hR
  have h3 : g =ᶠ[𝓝 t₀] hI.implicitFunction := by
    filter_upwards [h1, h2] with t ht1 ht2
    exact (hU t _ ht1 ht2).symm
  exact hI.contDiffAt_implicitFunction.congr_of_eventuallyEq h3

/-- A derivative is determined by its values along lines. -/
theorem fderiv_apply_of_line {g : 𝕄 → 𝕄} {Y₀ W L : 𝕄} (hg : DifferentiableAt ℝ g Y₀)
    (hL : HasDerivAt (fun s : ℝ ↦ g (Y₀ + s • W)) L 0) : fderiv ℝ g Y₀ W = L := by
  have hline : HasDerivAt (fun s : ℝ ↦ Y₀ + s • W) W 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const W).const_add Y₀
  exact (hg.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).unique hL

theorem hasDerivAt_quad (α β γ : 𝕄) : HasDerivAt (fun s : ℝ ↦ α + s • β + s ^ 2 • γ) β 0 := by
  have h := ((hasDerivAt_const (0 : ℝ) α).add ((hasDerivAt_id (0 : ℝ)).smul_const β)).add
    ((hasDerivAt_pow 2 (0 : ℝ)).smul_const γ)
  simpa using h

theorem absorb_r {A B C : 𝕄} (h : A * B = C) (M : 𝕄) : A * (B * M) = C * M := by
  rw [← Matrix.mul_assoc, h]

/-- The Riccati residual `Q A P + Q A X − X A P − X A X`. -/
def ric (A P Q X : 𝕄) : 𝕄 := Q * A * P + Q * A * X - X * A * P - X * A * X

/-- The implicit equation of the Riccati branch: zero exactly on block solutions (`ricMap_eq_zero`). -/
def ricMap (A P : ℝ → 𝕄) (p : ℝ × 𝕄) : 𝕄 :=
  (1 - P p.1) * ric (A p.1) (P p.1) (1 - P p.1) ((1 - P p.1) * p.2 * P p.1) * P p.1 +
    (p.2 - (1 - P p.1) * p.2 * P p.1)

theorem ric_blk {A P Q X : 𝕄} (hQQ : Q * Q = Q) (hPP : P * P = P) (hQX : Q * X = X) (hXP : X * P = X) :
    Q * ric A P Q X * P = ric A P Q X := by
  unfold ric
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hPP, hQQ,
    absorb_r hQQ, hXP, absorb_r hXP, absorb_r hQX]

theorem sand_blk {P Q M : 𝕄} (hQQ : Q * Q = Q) (hPP : P * P = P) : Q * (Q * M * P) * P = Q * M * P := by
  simp only [Matrix.mul_assoc, absorb_r hQQ, hPP]

theorem blk_eq_zero_iff {A P Q Y : 𝕄} (hQQ : Q * Q = Q) (hPP : P * P = P) :
    Q * ric A P Q (Q * Y * P) * P + (Y - Q * Y * P) = 0 ↔ Q * Y * P = Y ∧ ric A P Q Y = 0 := by
  have hb1 : Q * (Q * Y * P) = Q * Y * P := by simp only [Matrix.mul_assoc, absorb_r hQQ]
  have hb2 : Q * Y * P * P = Q * Y * P := by simp only [Matrix.mul_assoc, hPP]
  constructor
  · intro h
    have hS : Q * (Q * ric A P Q (Q * Y * P) * P + (Y - Q * Y * P)) * P =
        Q * ric A P Q (Q * Y * P) * P := by
      rw [Matrix.mul_add, Matrix.add_mul, sand_blk hQQ hPP, Matrix.mul_sub, Matrix.sub_mul, sand_blk hQQ hPP,
        sub_self, add_zero]
    rw [h, Matrix.mul_zero, Matrix.zero_mul] at hS
    rw [← hS, zero_add, sub_eq_zero] at h
    refine ⟨h.symm, ?_⟩
    rw [ric_blk hQQ hPP hb1 hb2, ← h] at hS
    exact hS.symm
  · rintro ⟨hb, hr⟩
    rw [hb, hr, Matrix.mul_zero, Matrix.zero_mul, sub_self, add_zero]

theorem one_sub_idem {P : 𝕄} (hPP : P * P = P) : (1 - P) * (1 - P) = 1 - P := by
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hPP]
  abel

theorem ricMap_eq_zero {A P : ℝ → 𝕄} (hPP : ∀ t, P t * P t = P t) (t : ℝ) (Y : 𝕄) :
    ricMap A P (t, Y) = 0 ↔ (1 - P t) * Y * P t = Y ∧ ric (A t) (P t) (1 - P t) Y = 0 :=
  blk_eq_zero_iff (one_sub_idem (hPP t)) (hPP t)

theorem contDiff_ricMap {n : WithTop ℕ∞} {A P : ℝ → 𝕄} (hA : ContDiff ℝ n A) (hP : ContDiff ℝ n P) :
    ContDiff ℝ n (ricMap A P) := by
  unfold ricMap ric
  fun_prop

/-- Riccati residual in Sylvester form, for block `X`: `C X − X B − (X Γ' X − Γ) = ric`. -/
theorem ric_sylv {A P Q X : 𝕄} (m : ℂ) (hQX : Q * X = X) (hXP : X * P = X) :
    Q * (A - m • 1) * Q * X - X * (P * (A - m • 1) * P) - (X * (P * A * Q) * X - Q * A * P) = ric A P Q X := by
  unfold ric
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_assoc, hQX, absorb_r hQX, hXP, absorb_r hXP]
  module

theorem norm_quad_sub_le (X Y G : 𝕄) {γ : ℝ} (hG : ‖G‖ ≤ γ) :
    ‖X * G * X - Y * G * Y‖ ≤ (‖X‖ + ‖Y‖) * γ * ‖X - Y‖ := by
  have e : X * G * X - Y * G * Y = (X - Y) * G * X + Y * G * (X - Y) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖(X - Y) * G * X‖ ≤ ‖X - Y‖ * γ * ‖X‖ :=
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans
      (by gcongr)
  have h2 : ‖Y * G * (X - Y)‖ ≤ ‖Y‖ * γ * ‖X - Y‖ :=
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans
      (by gcongr)
  nlinarith [h1, h2]

/-- **Uniqueness of small Riccati solutions.** -/
theorem ric_unique {A P Q X Y : 𝕄} (m : ℂ) {w δ γ : ℝ} (hδ : 0 < δ) (hB : ‖P * (A - m • 1) * P‖ ≤ w)
    (hC : ∀ u, Q *ᵥ u = u → (w + δ) * en u ≤ en ((Q * (A - m • 1) * Q) *ᵥ u)) (hΓ' : ‖P * A * Q‖ ≤ γ)
    (hQX : Q * X = X) (hXP : X * P = X) (hQY : Q * Y = Y) (hYP : Y * P = Y)
    (hX : ric A P Q X = 0) (hY : ric A P Q Y = 0) (hXY : (‖X‖ + ‖Y‖) * γ < δ) : X = Y := by
  have h1 := ric_sylv (A := A) m hQX hXP
  have h2 := ric_sylv (A := A) m hQY hYP
  rw [hX, sub_eq_zero] at h1
  rw [hY, sub_eq_zero] at h2
  have hd : Q * (A - m • 1) * Q * (X - Y) - (X - Y) * (P * (A - m • 1) * P) =
      X * (P * A * Q) * X - Y * (P * A * Q) * Y := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    calc _ = (Q * (A - m • 1) * Q * X - X * (P * (A - m • 1) * P)) -
          (Q * (A - m • 1) * Q * Y - Y * (P * (A - m • 1) * P)) := by abel
      _ = _ := by rw [h1, h2]; abel
  have hQd : Q * (X - Y) = X - Y := by rw [Matrix.mul_sub, hQX, hQY]
  have hn := sylvester_bound hδ hB hC hQd hd
  have hq := norm_quad_sub_le X Y (P * A * Q) hΓ'
  rw [le_div_iff₀ hδ] at hn
  have : ‖X - Y‖ * (δ - (‖X‖ + ‖Y‖) * γ) ≤ 0 := by nlinarith
  have h0 : ‖X - Y‖ ≤ 0 := by
    by_contra hc
    push_neg at hc
    have := mul_pos hc (sub_pos.mpr hXY)
    linarith
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

/-- The Riccati map along a line `X + s W` is quadratic in `s`. -/
theorem ric_line {A P Q X W : 𝕄} (hblk : Q * X * P = X) (s : ℝ) :
    Q * ric A P Q (Q * (X + s • W) * P) * P + ((X + s • W) - Q * (X + s • W) * P) =
      Q * ric A P Q X * P +
        s • (Q * (Q * A * (Q * W * P) - (Q * W * P) * A * P - (Q * W * P) * A * X - X * A * (Q * W * P)) * P +
          (W - Q * W * P)) +
        s ^ 2 • (-(Q * ((Q * W * P) * A * (Q * W * P)) * P)) := by
  have hZ : Q * (X + s • W) * P = X + s • (Q * W * P) := by
    rw [Matrix.mul_add, Matrix.add_mul, hblk, Matrix.mul_smul, Matrix.smul_mul]
  rw [hZ]
  unfold ric
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_add, smul_sub, Matrix.mul_assoc, smul_smul, smul_neg]
  module

/-- The partial derivative of the Riccati map at a block solution, compressed: `Q β(W) P = C₁ W̃ − W̃ B₁`. -/
theorem ric_lin_sand {A P Q X W : 𝕄} (m : ℂ) (hQQ : Q * Q = Q) (hPP : P * P = P) (hQX : Q * X = X)
    (hXP : X * P = X) :
    Q * (Q * (Q * A * (Q * W * P) - (Q * W * P) * A * P - (Q * W * P) * A * X - X * A * (Q * W * P)) * P +
      (W - Q * W * P)) * P =
    (Q * (A - m • 1) * Q - X * (P * A * Q)) * (Q * W * P) - (Q * W * P) * (P * (A - m • 1) * P + P * A * X) := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, hQQ, absorb_r hQQ, hPP, absorb_r hPP, hQX, absorb_r hQX,
    hXP, absorb_r hXP]
  module

/-- **The Riccati frame is smooth in time.** -/
theorem riccati_branch {n : WithTop ℕ∞} (hn : n ≠ 0) {A P : ℝ → 𝕄} (hA : ContDiff ℝ n A)
    (hP : ContDiff ℝ n P) (hPh : ∀ t, (P t).IsHermitian) (hPP : ∀ t, P t * P t = P t) (m : ℝ → ℂ)
    {w δ γ : ℝ} (hγδ : 2 * γ < δ) (hB : ∀ t, ‖P t * (A t - m t • 1) * P t‖ ≤ w)
    (hC : ∀ t u, (1 - P t) *ᵥ u = u →
      (w + δ) * en u ≤ en (((1 - P t) * (A t - m t • 1) * (1 - P t)) *ᵥ u))
    (hΓ : ∀ t, ‖(1 - P t) * A t * P t‖ ≤ γ) (hΓ' : ∀ t, ‖P t * A t * (1 - P t)‖ ≤ γ) :
    ∃ X : ℝ → 𝕄, ContDiff ℝ n X ∧ ∀ t, (1 - P t) * X t * P t = X t ∧ ‖X t‖ ≤ 2 * γ / δ ∧
      ric (A t) (P t) (1 - P t) (X t) = 0 := by
  have hγ : 0 ≤ γ := (norm_nonneg _).trans (hΓ 0)
  have hδ : 0 < δ := by linarith
  have hr1 : 2 * γ / δ < 1 := by rw [div_lt_one hδ]; exact hγδ
  have hex := fun t ↦ riccati_exists (hPh t) (hPP t) (m t) hγδ (hB t) (hC t) (hΓ t) (hΓ' t)
  set X : ℝ → 𝕄 := fun t ↦ Classical.choose (hex t)
  have hXs : ∀ t, (1 - P t) * X t * P t = X t ∧ ‖X t‖ ≤ 2 * γ / δ ∧
      δ * ‖X t‖ ≤ γ * (1 + ‖X t‖ ^ 2) ∧ ric (A t) (P t) (1 - P t) (X t) = 0 := fun t ↦
    Classical.choose_spec (hex t)
  have hQQ : ∀ t, (1 - P t) * (1 - P t) = 1 - P t := fun t ↦ one_sub_idem (hPP t)
  have hbl : ∀ t (Z : 𝕄), (1 - P t) * Z * P t = Z → (1 - P t) * Z = Z ∧ Z * P t = Z := fun t Z h ↦
    ⟨by rw [← h]; simp only [Matrix.mul_assoc, absorb_r (hQQ t)],
     by rw [← h]; simp only [Matrix.mul_assoc, hPP t]⟩
  refine ⟨X, ?_, fun t ↦ ⟨(hXs t).1, (hXs t).2.1, (hXs t).2.2.2⟩⟩
  have hfC := contDiff_ricMap hA hP
  refine contDiff_branch hn hfC (fun t ↦ (ricMap_eq_zero hPP t (X t)).mpr ⟨(hXs t).1, (hXs t).2.2.2⟩)
    (fun t ↦ ?_) (fun t₀ ↦ ⟨1, lt_of_le_of_lt (hXs t₀).2.1 hr1, fun t Y hY hYn ↦ ?_⟩)
  · -- injectivity of the partial derivative
    obtain ⟨hb, hXn, -, -⟩ := hXs t
    obtain ⟨hQX, hXP⟩ := hbl t _ hb
    have hdiff : DifferentiableAt ℝ (fun Y ↦ ricMap A P (t, Y)) (X t) :=
      ((hfC.comp (contDiff_const.prodMk contDiff_id)).differentiable hn) _
    have hval : ∀ W, fderiv ℝ (fun Y ↦ ricMap A P (t, Y)) (X t) W =
        (1 - P t) * ((1 - P t) * A t * ((1 - P t) * W * P t) - ((1 - P t) * W * P t) * A t * P t -
          ((1 - P t) * W * P t) * A t * X t - X t * A t * ((1 - P t) * W * P t)) * P t +
          (W - (1 - P t) * W * P t) := fun W ↦ by
      refine fderiv_apply_of_line hdiff ?_
      have hfun : (fun s : ℝ ↦ ricMap A P (t, X t + s • W)) = fun s : ℝ ↦ _ :=
        funext fun s ↦ ric_line (A := A t) (W := W) hb s
      rw [hfun]
      exact hasDerivAt_quad _ _ _
    intro W₁ W₂ hW
    rw [← sub_eq_zero, ← map_sub] at hW
    set W := W₁ - W₂
    rw [hval] at hW
    set Wt := (1 - P t) * W * P t
    have hsand := ric_lin_sand (A := A t) (W := W) (m t) (hQQ t) (hPP t) hQX hXP
    rw [hW, Matrix.mul_zero, Matrix.zero_mul] at hsand
    have hδ1 : 0 < δ - 2 * γ * ‖X t‖ := by
      have : 2 * γ * ‖X t‖ ≤ 2 * γ * (2 * γ / δ) := by gcongr
      have h4 : 2 * γ * (2 * γ / δ) < δ := by
        rw [mul_div_assoc', div_lt_iff₀ hδ]; nlinarith
      linarith
    have hB1 : ‖P t * (A t - m t • 1) * P t + P t * A t * X t‖ ≤ w + γ * ‖X t‖ := by
      refine (norm_add_le _ _).trans (add_le_add (hB t) ?_)
      rw [show P t * A t * X t = P t * A t * (1 - P t) * X t by rw [Matrix.mul_assoc _ (1 - P t), hQX]]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hΓ' t) (norm_nonneg _))
    have hC1 : ∀ u, (1 - P t) *ᵥ u = u → (w + γ * ‖X t‖ + (δ - 2 * γ * ‖X t‖)) * en u ≤
        en (((1 - P t) * (A t - m t • 1) * (1 - P t) - X t * (P t * A t * (1 - P t))) *ᵥ u) := by
      intro u hu
      rw [Matrix.sub_mulVec]
      have h1 := hC t u hu
      have h2 : en ((X t * (P t * A t * (1 - P t))) *ᵥ u) ≤ ‖X t‖ * γ * en u :=
        (en_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (hΓ' t) (norm_nonneg _))) (en_nonneg _))
      have h3 : en (((1 - P t) * (A t - m t • 1) * (1 - P t)) *ᵥ u) ≤
          en (((1 - P t) * (A t - m t • 1) * (1 - P t)) *ᵥ u - (X t * (P t * A t * (1 - P t))) *ᵥ u) +
            en ((X t * (P t * A t * (1 - P t))) *ᵥ u) := by
        have := en_add_le (((1 - P t) * (A t - m t • 1) * (1 - P t)) *ᵥ u -
          (X t * (P t * A t * (1 - P t))) *ᵥ u) ((X t * (P t * A t * (1 - P t))) *ᵥ u)
        rwa [sub_add_cancel] at this
      nlinarith [en_nonneg u]
    have hQWt : (1 - P t) * Wt = Wt := (hbl t _ (sand_blk (hQQ t) (hPP t))).1
    have hn0 := sylvester_bound hδ1 hB1 hC1 hQWt hsand.symm
    rw [norm_zero, zero_div] at hn0
    have hWt : Wt = 0 := norm_le_zero_iff.mp hn0
    rw [hWt] at hW
    exact sub_eq_zero.mp (by simpa using hW)
  · -- uniqueness in the unit ball
    obtain ⟨hYb, hYr⟩ := (ricMap_eq_zero hPP t Y).mp hY
    obtain ⟨hQY, hYP⟩ := hbl t _ hYb
    obtain ⟨hb, hXn, -, hXr⟩ := hXs t
    obtain ⟨hQX, hXP⟩ := hbl t _ hb
    refine ric_unique (m t) hδ (hB t) (hC t) (hΓ' t) hQY hYP hQX hXP hYr hXr ?_
    have : ‖Y‖ + ‖X t‖ ≤ 2 := by linarith
    nlinarith

end Killing
