/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import Killing.Hierarchy

/-!
# Leakage out of a well: exit flux plus adiabatic error inside the region

`P` is the region within transition distance `k − 1` of the first well (layers `Q₀, …, Q_{k−1}`), `U` the evolution
of `K`, and `Y` any trial propagator that lives in the region (`P Y = Y`) and starts at `v`. Then (`well_leak`)

  `‖P^⊥ U(b) v‖ ≤ ∫ₐᵇ ‖(1 − P) K Y v‖ + ‖(∫ₐᵇ U⋆ (i P K Y + Ẏ)) v‖`.

The first term is the exit flux of the trial: one transition out of the last layer. The second is the residual of
`Y` for the *compressed* generator `P K P` (as `P K Y = P K P Y`): the adiabatic error inside the region. Nothing
about the far side of the barrier enters. With layer inequalities for `Y v` (Combes–Thomas form, as in
`tunnel_static`), `well_leak_layers` turns the exit flux into `∫ J r^{k−1} ‖Q₀ Y v‖`.

For `K = T A(s)` and the superadiabatic dressing of the compressed generator (`superadiabatic`), the second term is
`O(T^{-n})` and the first is `T ∫ J r^{k−1}`.
-/

@[expose] public section

open Matrix Complex

noncomputable section

namespace Killing

open scoped Matrix.Norms.L2Operator
open Set MeasureTheory UnitaryProducts.Paper

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The evaluation map `M ↦ M v` as a continuous linear map into Euclidean space. -/
def evalL (v : Fin d → ℂ) : 𝕄 →L[ℂ] EuclideanSpace ℂ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ WithLp.toLp 2 (M *ᵥ v)
      map_add' := fun M N ↦ by simp [Matrix.add_mulVec]
      map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec] }

/-- `‖(∫ M) v‖ ≤ ∫ ‖M v‖`. -/
theorem en_integral_le {a b : ℝ} (hab : a ≤ b) {M : ℝ → 𝕄} (hM : IntervalIntegrable M volume a b)
    (v : Fin d → ℂ) : en ((∫ t in a..b, M t) *ᵥ v) ≤ ∫ t in a..b, en (M t *ᵥ v) := by
  have h := (evalL v).intervalIntegral_comp_comm hM
  have e : en ((∫ t in a..b, M t) *ᵥ v) = ‖evalL v (∫ t in a..b, M t)‖ := rfl
  rw [e, ← h]
  exact intervalIntegral.norm_integral_le_integral_norm hab

theorem en_smul_I (x : Fin d → ℂ) : en (I • x) = en x := by
  have := norm_smul I (WithLp.toLp 2 x : EuclideanSpace ℂ (Fin d))
  rw [Complex.norm_I, one_mul] at this
  exact this

/-- **Well leakage = exit flux + compressed residual.** -/
theorem well_leak {a b : ℝ} (hab : a ≤ b) {K U Y Yd : ℝ → 𝕄}
    (hKr : IsRegulated K a b) (hU : IsEvolution K U a b)
    (hYc : ContinuousOn Y (Icc a b)) {S : Set ℝ} (hS : S.Countable)
    (hYd : ∀ t ∈ Ioo a b, t ∉ S → HasDerivAt Y (Yd t) t)
    (hYdi : IntervalIntegrable Yd volume a b) {P : 𝕄} (hP : P.IsHermitian) (hPP : P * P = P)
    (hPY : ∀ t, P * Y t = Y t) {v : Fin d → ℂ} (hYa : Y a *ᵥ v = v) :
    en ((1 - P) *ᵥ (U b *ᵥ v)) ≤
      (∫ t in a..b, en (((1 - P) * K t * Y t) *ᵥ v)) +
        en ((∫ t in a..b, star (U t) * (I • (P * K t * Y t) + Yd t)) *ᵥ v) := by
  have hYb : P *ᵥ (Y b *ᵥ v) = Y b *ᵥ v := by rw [Matrix.mulVec_mulVec, hPY]
  have h0 := leak_le_trial hab hKr hU hYc hS hYd hYdi hP hPP hYa hYb
  rw [← en_sq, ← en_sq] at h0
  have h1 : en ((1 - P) *ᵥ (U b *ᵥ v)) ≤
      en ((∫ t in a..b, star (U t) * (I • (K t * Y t) + Yd t)) *ᵥ v) := by
    exact (pow_le_pow_iff_left₀ (en_nonneg _) (en_nonneg _) two_ne_zero).mp h0
  have hUc : ContinuousOn (fun t ↦ star (U t)) (uIcc a b) := by rw [uIcc_of_le hab]; exact hU.1.star
  have hYc' : ContinuousOn Y (uIcc a b) := by rw [uIcc_of_le hab]; exact hYc
  have hKi := hKr.intervalIntegrable_on hab
  have hA : IntervalIntegrable (fun t ↦ star (U t) * (I • ((1 - P) * K t * Y t))) volume a b := by
    have : IntervalIntegrable (fun t ↦ (1 - P) * K t * Y t) volume a b :=
      (hKi.continuousOn_mul (continuousOn_const (c := 1 - P))).mul_continuousOn hYc'
    exact (this.smul I).continuousOn_mul hUc
  have hB : IntervalIntegrable (fun t ↦ star (U t) * (I • (P * K t * Y t) + Yd t)) volume a b := by
    have : IntervalIntegrable (fun t ↦ P * K t * Y t) volume a b :=
      (hKi.continuousOn_mul (continuousOn_const (c := P))).mul_continuousOn hYc'
    exact ((this.smul I).add hYdi).continuousOn_mul hUc
  have hsplit : (∫ t in a..b, star (U t) * (I • (K t * Y t) + Yd t)) =
      (∫ t in a..b, star (U t) * (I • ((1 - P) * K t * Y t))) +
        ∫ t in a..b, star (U t) * (I • (P * K t * Y t) + Yd t) := by
    rw [← intervalIntegral.integral_add hA hB]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← Matrix.mul_add]
    congr 1
    have e : K t * Y t = (1 - P) * K t * Y t + P * K t * Y t := by
      rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul]; abel
    rw [e, smul_add]; abel
  have hflux : en ((∫ t in a..b, star (U t) * (I • ((1 - P) * K t * Y t))) *ᵥ v) ≤
      ∫ t in a..b, en (((1 - P) * K t * Y t) *ᵥ v) := by
    refine (en_integral_le hab hA v).trans (le_of_eq ?_)
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hab] at ht
    have hUu : star (star (U t)) * star (U t) = 1 := by
      rw [star_star]; exact mul_eq_one_comm.mp (hU.2.2.1 t ht)
    rw [← Matrix.mulVec_mulVec, en_unitary hUu, Matrix.smul_mulVec, en_smul_I]
  rw [hsplit, Matrix.add_mulVec] at h1
  exact h1.trans ((en_add_le _ _).trans (add_le_add hflux le_rfl))

/-- **Exit flux through the layers.** If at each time the trial state `ψ(t) = Y(t) v` satisfies the layer
inequalities of `tunnel_static` (hopping `J`, barrier offset `δ`, `x = J/δ < 1/2`, `x(1 + r²) ≤ r`, nothing at
layer `k`, exit `‖(1 − P) K ψ‖ ≤ J ‖Q_{k−1} ψ‖`), the exit flux is at most `∫ J r^{k−1} ‖Q₀ ψ‖`. -/
theorem exit_layers_le {k : ℕ} (hk1 : 1 ≤ k) (Q : ℕ → 𝕄) {M : 𝕄} {ψ : Fin d → ℂ} {δ J r : ℝ}
    (hδ : 0 < δ) (hJ : 0 ≤ J) (hx2 : 2 * (J / δ) < 1) (hr : 0 ≤ r) (hxr : J / δ * (1 + r ^ 2) ≤ r)
    (hQk : Q k *ᵥ ψ = 0) (hexit : en (M *ᵥ ψ) ≤ J * en (Q (k - 1) *ᵥ ψ))
    (hlayer : ∀ j, 1 ≤ j → j < k → δ * en (Q j *ᵥ ψ) ≤ J * (en (Q (j - 1) *ᵥ ψ) + en (Q (j + 1) *ᵥ ψ))) :
    en (M *ᵥ ψ) ≤ J * (r ^ (k - 1) * en (Q 0 *ᵥ ψ)) := by
  set a : ℕ → ℝ := fun j ↦ en (Q j *ᵥ ψ)
  have hdec := layer_decay a (k := k) (x := J / δ) (r := r) (fun j ↦ en_nonneg _) (div_nonneg hJ hδ.le) hx2 hr
    hxr (by simp only [a, hQk]; simp [en])
    (fun j h1 h2 ↦ by
      have := hlayer j h1 h2
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      simp only [a]; linarith)
  have htail : en (Q (k - 1) *ᵥ ψ) ≤ r ^ (k - 1) * en (Q 0 *ᵥ ψ) := by
    have := hdec (k - 1) (by omega)
    simp only [a] at this; linarith
  exact hexit.trans (mul_le_mul_of_nonneg_left htail hJ)

/-- **Well leakage through a barrier of `k` layers.** `well_leak` with the exit flux bounded layer by layer at every
time: `‖P^⊥ U(b) v‖ ≤ ∫ J r^{k−1} ‖Q₀ Y v‖ + ‖(∫ U⋆ (i P K Y + Ẏ)) v‖`. -/
theorem well_leak_layers {a b : ℝ} (hab : a ≤ b) {K U Y Yd : ℝ → 𝕄}
    (hKr : IsRegulated K a b) (hU : IsEvolution K U a b)
    (hYc : ContinuousOn Y (Icc a b)) {S : Set ℝ} (hS : S.Countable)
    (hYd : ∀ t ∈ Ioo a b, t ∉ S → HasDerivAt Y (Yd t) t)
    (hYdi : IntervalIntegrable Yd volume a b) {P : 𝕄} (hP : P.IsHermitian) (hPP : P * P = P)
    (hPY : ∀ t, P * Y t = Y t) {v : Fin d → ℂ} (hYa : Y a *ᵥ v = v)
    {k : ℕ} (hk1 : 1 ≤ k) (Q : ℕ → 𝕄) {δ J : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hδ : ∀ t, 0 < δ t) (hJ : ∀ t, 0 ≤ J t) (hx2 : ∀ t, 2 * (J t / δ t) < 1)
    (hxr : ∀ t, J t / δ t * (1 + r ^ 2) ≤ r)
    (hQk : ∀ t, Q k *ᵥ (Y t *ᵥ v) = 0)
    (hexit : ∀ t, en (((1 - P) * K t) *ᵥ (Y t *ᵥ v)) ≤ J t * en (Q (k - 1) *ᵥ (Y t *ᵥ v)))
    (hlayer : ∀ t j, 1 ≤ j → j < k → δ t * en (Q j *ᵥ (Y t *ᵥ v)) ≤
      J t * (en (Q (j - 1) *ᵥ (Y t *ᵥ v)) + en (Q (j + 1) *ᵥ (Y t *ᵥ v))))
    (hint : IntervalIntegrable (fun t ↦ en (((1 - P) * K t * Y t) *ᵥ v)) volume a b)
    (hint' : IntervalIntegrable (fun t ↦ J t * (r ^ (k - 1) * en (Q 0 *ᵥ (Y t *ᵥ v)))) volume a b) :
    en ((1 - P) *ᵥ (U b *ᵥ v)) ≤
      (∫ t in a..b, J t * (r ^ (k - 1) * en (Q 0 *ᵥ (Y t *ᵥ v)))) +
        en ((∫ t in a..b, star (U t) * (I • (P * K t * Y t) + Yd t)) *ᵥ v) := by
  refine (well_leak hab hKr hU hYc hS hYd hYdi hP hPP hPY hYa).trans (add_le_add ?_ le_rfl)
  refine intervalIntegral.integral_mono_on hab hint hint' fun t _ ↦ ?_
  rw [← Matrix.mulVec_mulVec]
  exact exit_layers_le hk1 Q (hδ t) (hJ t) (hx2 t) hr (hxr t) (hQk t) (hexit t) (hlayer t)

end Killing
