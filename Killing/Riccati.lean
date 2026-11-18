/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import Killing.Cluster

/-!
# The cluster frame exists: Sylvester bound, Riccati solution, norm conservation

Spectral separation is stated without eigenvalues, relative to a free centre `m` (only differences enter):
the cluster block is within `w` of `m`, `‖P (A − m) P‖ ≤ w`; the rest is at least `w + δ` from `m`,
`(w + δ) ‖u‖ ≤ ‖Q (A − m) Q u‖` on `ran Q`.

* `sylvester_bound`: `C X − X B = Y`, `Q X = X`, `‖B‖ ≤ w`, `‖C u‖ ≥ (w + δ)‖u‖` on `ran Q` ⟹ `‖X‖ ≤ ‖Y‖ / δ`
  (the disc case of Bhatia–Davis–McIntosh; constant `1`).
* `sylvester_exists`: the equation is solvable in the block `Q X P = X` for any `Y = Q Y P` (injective ⟹ surjective).
* `riccati_exists`: if `2γ < δ` with `γ` bounding both coupling blocks, there is `X = Q X P` with
  `‖X‖ ≤ 2γ/δ`, `δ ‖X‖ ≤ γ (1 + ‖X‖²)`, solving the Riccati equation `Q A P + Q A X − X A P − X A X = 0`
  (Banach fixed point). Then `A (P + X) = (P + X)(P A P + P A X)`: `ran (P + X)` is invariant (`riccati_invariant`).
* `frame_norm_const`: if `A Ξ = Ξ H`, `A` Hermitian, and `D = Ξ̇ − i Ξ K` has `Ξ⋆ D + D⋆ Ξ = 0`, then `‖Ξ c‖` is
  constant along `ċ = −i (T H + K) c`; with `en_le_frame`, `‖c‖ ≤ ‖(P + X) c‖` for `c ∈ ran P`.
-/

@[expose] public section

open Matrix Complex

noncomputable section

namespace Killing

open scoped Matrix.Norms.L2Operator NNReal
open Set MeasureTheory UnitaryProducts.Paper

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem en_mulVec_le (X : 𝕄) (v : Fin d → ℂ) : en (X *ᵥ v) ≤ ‖X‖ * en v := by
  have h := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) X) (WithLp.toLp 2 v)
  rw [Matrix.l2_opNorm_toEuclideanCLM] at h
  simpa [en] using h

theorem norm_le_of_en {X : 𝕄} {c : ℝ} (hc : 0 ≤ c) (h : ∀ v, en (X *ᵥ v) ≤ c * en v) : ‖X‖ ≤ c := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x ↦ ?_
  simpa [en] using h (WithLp.ofLp x)

theorem norm_proj_le {P : 𝕄} (hP : P.IsHermitian) (hPP : P * P = P) : ‖P‖ ≤ 1 :=
  norm_le_of_en zero_le_one fun v ↦ by rw [one_mul]; exact en_proj_le hP hPP v

theorem norm_sandwich_le {P Q : 𝕄} (hP : P.IsHermitian) (hPP : P * P = P) (hQ : Q.IsHermitian)
    (hQQ : Q * Q = Q) (M : 𝕄) : ‖Q * M * P‖ ≤ ‖M‖ :=
  calc ‖Q * M * P‖ ≤ ‖Q‖ * ‖M‖ * ‖P‖ := by
        refine (Matrix.l2_opNorm_mul _ _).trans ?_
        exact mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ 1 * ‖M‖ * 1 := by gcongr <;> [exact norm_proj_le hQ hQQ; exact norm_proj_le hP hPP]
    _ = ‖M‖ := by ring

/-- **Sylvester bound (disc separation).** -/
theorem sylvester_bound {B C Q X Y : 𝕄} {w δ : ℝ} (hδ : 0 < δ) (hB : ‖B‖ ≤ w)
    (hC : ∀ u, Q *ᵥ u = u → (w + δ) * en u ≤ en (C *ᵥ u)) (hQX : Q * X = X) (hY : C * X - X * B = Y) :
    ‖X‖ ≤ ‖Y‖ / δ := by
  have hw : 0 ≤ w := (norm_nonneg B).trans hB
  have hX : ‖X‖ ≤ (‖Y‖ + w * ‖X‖) / (w + δ) := by
    refine norm_le_of_en (by positivity) fun v ↦ ?_
    have hu : Q *ᵥ (X *ᵥ v) = X *ᵥ v := by rw [Matrix.mulVec_mulVec, hQX]
    have h1 := hC _ hu
    have e : C *ᵥ (X *ᵥ v) = Y *ᵥ v + X *ᵥ (B *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hY, Matrix.sub_mulVec]; abel
    rw [e] at h1
    have h2 : en (Y *ᵥ v + X *ᵥ (B *ᵥ v)) ≤ (‖Y‖ + w * ‖X‖) * en v := by
      refine (en_add_le _ _).trans ?_
      have h3 := en_mulVec_le X (B *ᵥ v)
      have h4 := en_mulVec_le B v
      have h5 := en_mulVec_le Y v
      have := en_nonneg v
      nlinarith [norm_nonneg X, mul_le_mul_of_nonneg_left (h4.trans
        (mul_le_mul_of_nonneg_right hB this)) (norm_nonneg X)]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  rw [le_div_iff₀ hδ]
  rw [le_div_iff₀ (by positivity)] at hX
  nlinarith

/-- **Sylvester solvability** in the block `Q X P = X`. -/
theorem sylvester_exists {B C P Q : 𝕄} {w δ : ℝ} (hδ : 0 < δ) (hB : ‖B‖ ≤ w)
    (hC : ∀ u, Q *ᵥ u = u → (w + δ) * en u ≤ en (C *ᵥ u)) (hPP : P * P = P) (hQQ : Q * Q = Q)
    (hQC : Q * C = C) (hBP : B * P = B) (Y : 𝕄) (hY : Q * Y * P = Y) :
    ∃ X, Q * X * P = X ∧ C * X - X * B = Y := by
  have hblk : ∀ X : 𝕄, Q * (Q * X * P) * P = Q * X * P := fun X ↦ by
    simp only [← Matrix.mul_assoc, hQQ]; rw [Matrix.mul_assoc _ P P, hPP]
  have hsand : ∀ X : 𝕄, Q * (C * (Q * X * P) - Q * X * P * B + (X - Q * X * P)) * P =
      C * (Q * X * P) - Q * X * P * B := fun X ↦ by
    have e1 : Q * (C * (Q * X * P)) * P = C * (Q * X * P) := by
      simp only [← Matrix.mul_assoc, hQC]; rw [Matrix.mul_assoc _ P P, hPP]
    have e2 : Q * (Q * X * P * B) * P = Q * X * P * B := by
      simp only [← Matrix.mul_assoc, hQQ]; rw [Matrix.mul_assoc _ B P, hBP]
    have e3 : Q * (X - Q * X * P) * P = 0 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hblk, sub_self]
    rw [Matrix.mul_add, Matrix.add_mul, e3, add_zero, Matrix.mul_sub, Matrix.sub_mul, e1, e2]
  let L : 𝕄 →ₗ[ℂ] 𝕄 :=
    { toFun := fun X ↦ C * (Q * X * P) - Q * X * P * B + (X - Q * X * P)
      map_add' := fun X Y ↦ by
        simp only [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun c X ↦ by
        simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_add, smul_sub] }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro X hX
    have h0 : C * (Q * X * P) - Q * X * P * B = 0 := by
      have := congrArg (fun M ↦ Q * M * P) hX
      simp only [Matrix.mul_zero, Matrix.zero_mul] at this
      rw [← hsand X]; exact this
    have hQ : Q * (Q * X * P) = Q * X * P := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQQ]
    have hn := sylvester_bound hδ hB hC hQ h0
    rw [norm_zero, zero_div] at hn
    have hz : Q * X * P = 0 := norm_le_zero_iff.mp hn
    have : L X = X := by
      show C * (Q * X * P) - Q * X * P * B + (X - Q * X * P) = X
      rw [hz]; simp
    rw [← this]; exact hX
  obtain ⟨X, hX⟩ := (LinearMap.injective_iff_surjective.mp hinj) Y
  refine ⟨Q * X * P, hblk X, ?_⟩
  rw [← hsand X]
  show Q * L X * P = Y
  rw [hX, hY]

/-- **Riccati solution (Banach fixed point).** -/
theorem riccati_exists {A P : 𝕄} (hP : P.IsHermitian) (hPP : P * P = P) (m : ℂ) {w δ γ : ℝ}
    (hγδ : 2 * γ < δ) (hB : ‖P * (A - m • 1) * P‖ ≤ w)
    (hC : ∀ u, (1 - P) *ᵥ u = u → (w + δ) * en u ≤ en (((1 - P) * (A - m • 1) * (1 - P)) *ᵥ u))
    (hΓ : ‖(1 - P) * A * P‖ ≤ γ) (hΓ' : ‖P * A * (1 - P)‖ ≤ γ) :
    ∃ X : 𝕄, (1 - P) * X * P = X ∧ ‖X‖ ≤ 2 * γ / δ ∧ δ * ‖X‖ ≤ γ * (1 + ‖X‖ ^ 2) ∧
      (1 - P) * A * P + (1 - P) * A * X - X * A * P - X * A * X = 0 := by
  have hγ : 0 ≤ γ := (norm_nonneg _).trans hΓ
  have hδ : 0 < δ := by linarith
  set Q : 𝕄 := 1 - P with hQdef
  have hQ : Q.IsHermitian := Matrix.isHermitian_one.sub hP
  have hQQ : Q * Q = Q := by
    rw [hQdef, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hPP]
    abel
  set B : 𝕄 := P * (A - m • 1) * P
  set C : 𝕄 := Q * (A - m • 1) * Q
  have hQC : Q * C = C := by simp only [C, ← Matrix.mul_assoc, hQQ]
  have hBP : B * P = B := by simp only [B, Matrix.mul_assoc, hPP]
  set Γ : 𝕄 := Q * A * P
  set Γ' : 𝕄 := P * A * Q
  have hblk : ∀ M : 𝕄, Q * (Q * M * P) * P = Q * M * P := fun M ↦ by
    simp only [← Matrix.mul_assoc, hQQ]; rw [Matrix.mul_assoc _ P P, hPP]
  have hS := fun M : 𝕄 ↦ sylvester_exists hδ hB hC hPP hQQ hQC hBP (Q * M * P) (hblk M)
  let F : 𝕄 → 𝕄 := fun X ↦ Classical.choose (hS (X * Γ' * X - Γ))
  have hF1 : ∀ X, Q * F X * P = F X := fun X ↦ (Classical.choose_spec (hS (X * Γ' * X - Γ))).1
  have hF2 : ∀ X, C * F X - F X * B = Q * (X * Γ' * X - Γ) * P := fun X ↦
    (Classical.choose_spec (hS (X * Γ' * X - Γ))).2
  have hFQ : ∀ X, Q * F X = F X := fun X ↦ by
    rw [← hF1 X]; simp only [← Matrix.mul_assoc, hQQ]
  have hsand : ∀ M : 𝕄, ‖Q * M * P‖ ≤ ‖M‖ := norm_sandwich_le hP hPP hQ hQQ
  have hFn : ∀ X, ‖F X‖ ≤ ‖X * Γ' * X - Γ‖ / δ := fun X ↦
    (sylvester_bound hδ hB hC (hFQ X) (hF2 X)).trans (by gcongr; exact hsand _)
  have hFd : ∀ X Y, ‖F X - F Y‖ ≤ ‖X * Γ' * X - Y * Γ' * Y‖ / δ := by
    intro X Y
    have hQd : Q * (F X - F Y) = F X - F Y := by rw [Matrix.mul_sub, hFQ, hFQ]
    have hd : C * (F X - F Y) - (F X - F Y) * B = Q * (X * Γ' * X - Y * Γ' * Y) * P := by
      calc C * (F X - F Y) - (F X - F Y) * B = (C * F X - F X * B) - (C * F Y - F Y * B) := by
            rw [Matrix.mul_sub, Matrix.sub_mul]; abel
        _ = _ := by rw [hF2, hF2, ← Matrix.sub_mul, ← Matrix.mul_sub, sub_sub_sub_cancel_right]
    exact (sylvester_bound hδ hB hC hQd hd).trans (by gcongr; exact hsand _)
  have hq1 : ∀ X : 𝕄, ‖X * Γ' * X - Γ‖ ≤ γ * ‖X‖ ^ 2 + γ := fun X ↦ by
    refine (norm_sub_le _ _).trans (add_le_add ?_ hΓ)
    calc ‖X * Γ' * X‖ ≤ ‖X‖ * ‖Γ'‖ * ‖X‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ ‖X‖ * γ * ‖X‖ := by gcongr
      _ = γ * ‖X‖ ^ 2 := by ring
  have hq2 : ∀ X Y : 𝕄, ‖X * Γ' * X - Y * Γ' * Y‖ ≤ (‖X‖ + ‖Y‖) * γ * ‖X - Y‖ := fun X Y ↦ by
    have e : X * Γ' * X - Y * Γ' * Y = (X - Y) * Γ' * X + Y * Γ' * (X - Y) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖(X - Y) * Γ' * X‖ ≤ ‖X - Y‖ * γ * ‖X‖ :=
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans
        (by gcongr)
    have h2 : ‖Y * Γ' * (X - Y)‖ ≤ ‖Y‖ * γ * ‖X - Y‖ :=
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans
        (by gcongr)
    nlinarith [h1, h2]
  set r : ℝ := 2 * γ / δ with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one hδ]; exact hγδ
  have hrδ : r * δ = 2 * γ := by rw [hr]; field_simp
  set s : Set 𝕄 := Metric.closedBall 0 r
  have hsf : MapsTo F s s := fun X hX ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hX ⊢
    refine (hFn X).trans ((div_le_div_of_nonneg_right (hq1 X) hδ.le).trans ?_)
    rw [div_le_iff₀ hδ, hrδ]
    have : ‖X‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg X]
    nlinarith
  set K : ℝ≥0 := ⟨2 * r * γ / δ, by positivity⟩
  have hK : K < 1 := by
    rw [← NNReal.coe_lt_coe]
    show 2 * r * γ / δ < 1
    rw [div_lt_one hδ]; nlinarith
  have hcon : ContractingWith K (hsf.restrict F s s) := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun X Y ↦ ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, MapsTo.val_restrict_apply, MapsTo.val_restrict_apply, dist_eq_norm,
      dist_eq_norm]
    have hX := X.2; have hY := Y.2
    simp only [s, Metric.mem_closedBall, dist_zero_right] at hX hY
    refine (hFd X Y).trans ((div_le_div_of_nonneg_right (hq2 X Y) hδ.le).trans ?_)
    show (‖(X : 𝕄)‖ + ‖(Y : 𝕄)‖) * γ * ‖(X : 𝕄) - Y‖ / δ ≤ 2 * r * γ / δ * ‖(X : 𝕄) - Y‖
    rw [div_mul_eq_mul_div]
    gcongr
    nlinarith [norm_nonneg ((X : 𝕄) - Y)]
  obtain ⟨X, hXs, hfix, -⟩ := hcon.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hsf
    (Metric.mem_closedBall_self hr0) (edist_ne_top _ _)
  have hfx : F X = X := hfix
  have hXn : ‖X‖ ≤ r := by simpa [s, Metric.mem_closedBall, dist_zero_right] using hXs
  have hblkX : Q * X * P = X := by rw [← hfx]; exact hF1 X
  have hQX : Q * X = X := by rw [← hfx]; exact hFQ X
  have hXP : X * P = X := by rw [← hblkX, Matrix.mul_assoc, hPP]
  refine ⟨X, hblkX, hXn, ?_, ?_⟩
  · have := (hFn X).trans (div_le_div_of_nonneg_right (hq1 X) hδ.le)
    rw [hfx, le_div_iff₀ hδ] at this
    nlinarith
  · have h := hF2 X
    rw [hfx] at h
    have h1 : X * Γ' * X = X * A * X := by
      rw [show X * Γ' * X = (X * P) * A * (Q * X) by simp only [Γ', Matrix.mul_assoc], hXP, hQX]
    have h2 : Q * (X * A * X) * P = X * A * X := by
      rw [show Q * (X * A * X) * P = (Q * X) * A * (X * P) by simp only [Matrix.mul_assoc], hQX, hXP]
    have h3 : Q * Γ * P = Γ := hblk A
    have eC : C * X = Q * A * X - m • X := by
      simp only [C]
      rw [Matrix.mul_assoc, hQX, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, hQX]
    have eB : X * B = X * A * P - m • X := by
      simp only [B]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hXP, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.mul_one, Matrix.smul_mul, hXP]
    rw [h1, Matrix.mul_sub, Matrix.sub_mul, h2, h3, eC, eB, sub_sub_sub_cancel_right] at h
    have e : Q * A * P + Q * A * X - X * A * P - X * A * X = (Q * A * X - X * A * P) - (X * A * X - Γ) := by
      simp only [Γ]; abel
    rw [e, h, sub_self]

/-- With the Riccati solution, `ran (P + X)` is invariant: `A (P + X) = (P + X)(P A P + P A X)`. -/
theorem riccati_invariant (A P X : 𝕄) (hPP : P * P = P) (hXP : X * P = X)
    (hR : (1 - P) * A * P + (1 - P) * A * X - X * A * P - X * A * X = 0) :
    A * (P + X) = (P + X) * (P * A * P + P * A * X) := by
  rw [← sub_eq_zero, graph_residual A P X hPP hXP]; exact hR

theorem star_mulVec_dotProduct (M : 𝕄) (v w : Fin d → ℂ) : star (M *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ (star M *ᵥ w) := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.star_eq_conjTranspose]

theorem en_sq_re (x : Fin d → ℂ) : en x ^ 2 = (star x ⬝ᵥ x).re := by
  rw [en_sq, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
  norm_cast

/-- **Norm conservation in the cluster frame.** -/
theorem frame_norm_const {a b : ℝ} (hab : a ≤ b) {A Ξ Ξd H K : ℝ → 𝕄} {T : ℝ} {c : ℝ → Fin d → ℂ}
    (hA : ∀ t, (A t).IsHermitian) (hint : ∀ t, A t * Ξ t = Ξ t * H t)
    (hD : ∀ t, star (Ξ t) * (Ξd t - I • (Ξ t * K t)) + star (Ξd t - I • (Ξ t * K t)) * Ξ t = 0)
    (hΞc : ContinuousOn Ξ (Icc a b)) (hcc : ContinuousOn c (Icc a b))
    (hΞd : ∀ t ∈ Ioo a b, HasDerivAt Ξ (Ξd t) t)
    (hcd : ∀ t ∈ Ioo a b, HasDerivAt c (-(I * T) • (H t *ᵥ c t) - I • (K t *ᵥ c t)) t) :
    en (Ξ b *ᵥ c b) = en (Ξ a *ᵥ c a) := by
  have hen : Continuous (en : (Fin d → ℂ) → ℝ) := continuous_norm.comp (PiLp.continuous_toLp 2 fun _ ↦ ℂ)
  set y : ℝ → Fin d → ℂ := fun t ↦ Ξ t *ᵥ c t
  set D : ℝ → 𝕄 := fun t ↦ Ξd t - I • (Ξ t * K t)
  set g : ℝ → ℝ := fun t ↦ en (y t) ^ 2
  have hg : ∀ t ∈ Ioo a b, HasDerivAt g 0 t := by
    intro t ht
    set yd := D t *ᵥ c t - (I * T) • (A t *ᵥ y t)
    have hAy : A t *ᵥ (Ξ t *ᵥ c t) = Ξ t *ᵥ (H t *ᵥ c t) := by
      rw [Matrix.mulVec_mulVec, hint, ← Matrix.mulVec_mulVec]
    have hy : HasDerivAt y yd t := by
      convert hasDerivAt_mulVec (hΞd t ht) (hcd t ht) using 1
      simp only [yd, y, D, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul,
        ← Matrix.mulVec_mulVec, hAy]
      module
    have hc : HasDerivAt (fun s ↦ star (y s) ⬝ᵥ y s) (star yd ⬝ᵥ y t + star (y t) ⬝ᵥ yd) t := by
      simp only [dotProduct, Pi.star_apply, ← Finset.sum_add_distrib]
      exact HasDerivAt.fun_sum fun i _ ↦ ((hasDerivAt_pi.mp hy i).star).mul (hasDerivAt_pi.mp hy i)
    have hz : star yd ⬝ᵥ y t + star (y t) ⬝ᵥ yd = 0 := by
      have hr : star (c t) ⬝ᵥ ((star (D t) * Ξ t) *ᵥ c t) + star (c t) ⬝ᵥ ((star (Ξ t) * D t) *ᵥ c t) = 0 := by
        rw [← dotProduct_add, ← Matrix.add_mulVec, add_comm, hD t, Matrix.zero_mulVec, dotProduct_zero]
      have e1 : star (D t *ᵥ c t) ⬝ᵥ y t = star (c t) ⬝ᵥ ((star (D t) * Ξ t) *ᵥ c t) := by
        simp only [y]; rw [star_mulVec_dotProduct, Matrix.mulVec_mulVec]
      have e2 : star (y t) ⬝ᵥ (D t *ᵥ c t) = star (c t) ⬝ᵥ ((star (Ξ t) * D t) *ᵥ c t) := by
        simp only [y]; rw [star_mulVec_dotProduct, Matrix.mulVec_mulVec]
      have e3 : star (A t *ᵥ y t) ⬝ᵥ y t = star (y t) ⬝ᵥ (A t *ᵥ y t) := by
        rw [star_mulVec_dotProduct, Matrix.star_eq_conjTranspose, (hA t).eq]
      have hs : star (I * (T : ℂ)) = -(I * T) := by
        rw [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]; ring
      rw [show yd = D t *ᵥ c t - (I * T) • (A t *ᵥ y t) from rfl, star_sub, star_smul, sub_dotProduct,
        smul_dotProduct, dotProduct_sub, dotProduct_smul, e1, e2, e3, hs, smul_eq_mul, smul_eq_mul]
      linear_combination hr
    have := (Complex.reCLM.hasFDerivAt).comp_hasDerivAt t hc
    rw [hz, map_zero] at this
    convert this using 1
    funext s
    simp only [g, Function.comp_apply, Complex.reCLM_apply, en_sq_re]
  have hgc : ContinuousOn g (Icc a b) :=
    (hen.comp_continuousOn (continuousOn_mulVec hΞc hcc)).pow 2
  have hgab : g b = g a := by
    rcases hab.eq_or_lt with h | h
    · rw [h]
    obtain ⟨x, hx, hx'⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ (0 : ℝ)) h hgc hg
    have : g b - g a = 0 := by
      have hba : b - a ≠ 0 := by linarith
      field_simp at hx'; linarith
    linarith
  exact (pow_left_inj₀ (en_nonneg _) (en_nonneg _) two_ne_zero).mp hgab

/-- `‖c‖ ≤ ‖(P + X) c‖` for `c ∈ ran P` and `P X = 0`. -/
theorem en_le_frame {P X : 𝕄} (hP : P.IsHermitian) (hPP : P * P = P) (hPX : P * X = 0) {c : Fin d → ℂ}
    (hPc : P *ᵥ c = c) : en c ≤ en ((P + X) *ᵥ c) := by
  have e : P *ᵥ ((P + X) *ᵥ c) = c := by rw [Matrix.mulVec_mulVec, Matrix.mul_add, hPP, hPX, add_zero, hPc]
  calc en c = en (P *ᵥ ((P + X) *ᵥ c)) := by rw [e]
    _ ≤ _ := en_proj_le hP hPP _

end Killing
