/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import Killing.Rates
public import Killing.WellLeak

/-!
# The cluster theorem in transition distance

The cluster of `cluster_adiabatic_explicit` is built from the two wells' Dirichlet states, not from eigenstates of
the full problem. `G` is the region within transition distance `k − 1` of the first well (layers `Q 0, …, Q (k−1)`),
`φ ∈ ran G` its ground state (`G A G φ = ν φ`), `ρ ∈ ran G^⊥` the resonant state of the second well
(`G^⊥ A G^⊥ ρ = ν' ρ`), and `P` the orthogonal projection onto `span {φ, ρ}`.

* `dirichlet_split`: `A φ = ν φ + G^⊥ A φ`. A Dirichlet eigenvector leaves its region only through the boundary.
* `coupling_pair`: `‖(1 − P) A P‖ ≤ ‖G^⊥ A φ‖ + ‖G A ρ‖`. The coupling `γ` of the cluster to everything else is
  the sum of the two exits.
* `tunnel_element_le`: `|⟨ρ|A|φ⟩| ≤ ‖G^⊥ A φ‖`.
* `coupling_pair_layers`, `tunnel_element_layers`: with the layer decay of `exit_layers_le` on each side of the
  barrier, `γ ≤ J r^{k−1} ‖Q₀ φ‖ + J' r'^{k'−1} ‖Q'₀ ρ‖` and `|⟨ρ|A|φ⟩| ≤ J r^{k−1} ‖Q₀ φ‖`: exponentially small in
  the transition distance, whatever the spectral distance of the two wells.
* `cluster_leak_layers`: `cluster_leak_explicit` with `γ` supplied by the layers. The tilt `4γ/δ` and the frame
  factor `κ − 1 ≤ 4γ²/δ²` are exponentially small in the transition distance; only the `1/T` adiabatic term carries
  a gap.
* `cluster_leak_dressed`: measured with the dressed projection `Π` (from `v ∈ ran Π(a)`), the leakage is the `1/T`
  term alone: no tilt at all.
-/

@[expose] public section

open Matrix Complex

noncomputable section

namespace Killing

open scoped Matrix.Norms.L2Operator
open Set MeasureTheory UnitaryProducts.Paper

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem en_cmul (c : ℂ) (x : Fin d → ℂ) : en (c • x) = ‖c‖ * en x := by
  simp only [en, WithLp.toLp_smul, norm_smul]

/-- Cauchy–Schwarz for the coordinate inner product. -/
theorem norm_star_dot_le (φ x : Fin d → ℂ) : ‖star φ ⬝ᵥ x‖ ≤ en φ * en x := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 φ : EuclideanSpace ℂ (Fin d)) (WithLp.toLp 2 x)
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] at h
  exact h

/-- **A Dirichlet eigenvector leaves only through the boundary.** `G φ = φ`, `G A G φ = ν φ` give
`A φ = ν φ + G^⊥ A φ`. -/
theorem dirichlet_split {A G : 𝕄} {φ : Fin d → ℂ} {ν : ℂ} (hGφ : G *ᵥ φ = φ)
    (hν : (G * A * G) *ᵥ φ = ν • φ) : A *ᵥ φ = ν • φ + ((1 - G) * A) *ᵥ φ := by
  have h : (G * A) *ᵥ φ = ν • φ := by rw [← hν, ← Matrix.mulVec_mulVec φ (G * A) G, hGφ]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mulVec, h]
  abel

/-- States of complementary regions are orthogonal. -/
theorem dot_regions {G : 𝕄} (hGh : G.IsHermitian) (hGG : G * G = G) {φ ρ : Fin d → ℂ} (hGφ : G *ᵥ φ = φ)
    (hGρ : (1 - G) *ᵥ ρ = ρ) : star ρ ⬝ᵥ φ = 0 ∧ star φ ⬝ᵥ ρ = 0 := by
  have hGs : star G = G := star_of_herm hGh
  constructor
  · have h := dot_orth (M := 1 - G) (N := G) (by rw [star_sub, star_one, hGs])
      (by rw [Matrix.sub_mul, Matrix.one_mul, hGG, sub_self]) ρ φ
    rwa [hGρ, hGφ] at h
  · have h := dot_orth (M := G) (N := 1 - G) hGs (by rw [Matrix.mul_sub, Matrix.mul_one, hGG, sub_self]) φ ρ
    rwa [hGρ, hGφ] at h

/-- **The coupling of a Dirichlet pair.** `P` the orthogonal projection onto `span {φ, ρ}` (unit vectors), `φ` a
Dirichlet eigenvector of the region `G`, `ρ` one of `G^⊥`. Then `‖(1 − P) A P‖ ≤ ‖G^⊥ A φ‖ + ‖G A ρ‖`. -/
theorem coupling_pair {A G P : 𝕄} (hGh : G.IsHermitian) (hGG : G * G = G) (hPh : P.IsHermitian)
    (hPP : P * P = P) {φ ρ : Fin d → ℂ} (hφ : star φ ⬝ᵥ φ = 1) (hρ : star ρ ⬝ᵥ ρ = 1)
    (hP : ∀ x, P *ᵥ x = (star φ ⬝ᵥ x) • φ + (star ρ ⬝ᵥ x) • ρ)
    (hGφ : G *ᵥ φ = φ) (hGρ : (1 - G) *ᵥ ρ = ρ) {ν ν' : ℂ}
    (hν : (G * A * G) *ᵥ φ = ν • φ) (hν' : ((1 - G) * A * (1 - G)) *ᵥ ρ = ν' • ρ) :
    ‖(1 - P) * A * P‖ ≤ en (((1 - G) * A) *ᵥ φ) + en ((G * A) *ᵥ ρ) := by
  obtain ⟨hρφ, hφρ⟩ := dot_regions hGh hGG hGφ hGρ
  have hQφ : (1 - P) *ᵥ φ = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hP, hφ, hρφ, one_smul, zero_smul, add_zero, sub_self]
  have hQρ : (1 - P) *ᵥ ρ = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hP, hφρ, hρ, zero_smul, one_smul, zero_add, sub_self]
  have hQh : (1 - P).IsHermitian := Matrix.isHermitian_one.sub hPh
  have hQQ : (1 - P) * (1 - P) = 1 - P := one_sub_idem hPP
  have eφ : (1 - P) *ᵥ (A *ᵥ φ) = (1 - P) *ᵥ (((1 - G) * A) *ᵥ φ) := by
    rw [dirichlet_split hGφ hν, Matrix.mulVec_add, Matrix.mulVec_smul, hQφ, smul_zero, zero_add]
  have eρ : (1 - P) *ᵥ (A *ᵥ ρ) = (1 - P) *ᵥ ((G * A) *ᵥ ρ) := by
    have h := dirichlet_split hGρ hν'
    rw [sub_sub_cancel] at h
    rw [h, Matrix.mulVec_add, Matrix.mulVec_smul, hQρ, smul_zero, zero_add]
  refine norm_le_of_en (add_nonneg (en_nonneg _) (en_nonneg _)) fun x ↦ ?_
  have ex : ((1 - P) * A * P) *ᵥ x = (star φ ⬝ᵥ x) • ((1 - P) *ᵥ (((1 - G) * A) *ᵥ φ)) +
      (star ρ ⬝ᵥ x) • ((1 - P) *ᵥ ((G * A) *ᵥ ρ)) := by
    rw [← Matrix.mulVec_mulVec x ((1 - P) * A) P, ← Matrix.mulVec_mulVec _ (1 - P) A, hP]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [eφ, eρ]
  have hb : ∀ y u : Fin d → ℂ, star u ⬝ᵥ u = 1 →
      en ((star u ⬝ᵥ x) • ((1 - P) *ᵥ y)) ≤ en x * en y := by
    intro y u hu
    rw [en_cmul]
    have h := norm_star_dot_le u x
    rw [en_unit hu, one_mul] at h
    exact mul_le_mul h (en_proj_le hQh hQQ y) (en_nonneg _) (en_nonneg _)
  rw [ex]
  calc _ ≤ _ := en_add_le _ _
    _ ≤ en x * en (((1 - G) * A) *ᵥ φ) + en x * en ((G * A) *ᵥ ρ) := add_le_add (hb _ φ hφ) (hb _ ρ hρ)
    _ = _ := by ring

/-- **The bare tunnelling element.** `|⟨ρ|A|φ⟩| ≤ ‖G^⊥ A φ‖`: it is carried by the exit of `φ` alone. -/
theorem tunnel_element_le {A G : 𝕄} (hGh : G.IsHermitian) (hGG : G * G = G) {φ ρ : Fin d → ℂ}
    (hρ : star ρ ⬝ᵥ ρ = 1) (hGφ : G *ᵥ φ = φ) (hGρ : (1 - G) *ᵥ ρ = ρ) {ν : ℂ}
    (hν : (G * A * G) *ᵥ φ = ν • φ) : ‖star ρ ⬝ᵥ (A *ᵥ φ)‖ ≤ en (((1 - G) * A) *ᵥ φ) := by
  rw [dirichlet_split hGφ hν, dotProduct_add, dotProduct_smul, (dot_regions hGh hGG hGφ hGρ).1, smul_zero,
    zero_add]
  have h := norm_star_dot_le ρ (((1 - G) * A) *ᵥ φ)
  rwa [en_unit hρ, one_mul] at h

/-- **The coupling of a Dirichlet pair across `k` layers.** `coupling_pair` with each exit bounded by the layer
decay (`exit_layers_le`): layers `Q` from the first well (hopping `J`, barrier offset `D`, rate `r`), layers `Q'`
from the second (`J'`, `D'`, `r'`). Then
`‖(1 − P) A P‖ ≤ J r^{k−1} ‖Q₀ φ‖ + J' r'^{k'−1} ‖Q'₀ ρ‖`. -/
theorem coupling_pair_layers {A G P : 𝕄} (hGh : G.IsHermitian) (hGG : G * G = G) (hPh : P.IsHermitian)
    (hPP : P * P = P) {φ ρ : Fin d → ℂ} (hφ : star φ ⬝ᵥ φ = 1) (hρ : star ρ ⬝ᵥ ρ = 1)
    (hP : ∀ x, P *ᵥ x = (star φ ⬝ᵥ x) • φ + (star ρ ⬝ᵥ x) • ρ)
    (hGφ : G *ᵥ φ = φ) (hGρ : (1 - G) *ᵥ ρ = ρ) {ν ν' : ℂ}
    (hν : (G * A * G) *ᵥ φ = ν • φ) (hν' : ((1 - G) * A * (1 - G)) *ᵥ ρ = ν' • ρ)
    (Q : ℕ → 𝕄) {k : ℕ} (hk1 : 1 ≤ k) {D J r : ℝ} (hD : 0 < D) (hJ : 0 ≤ J) (hx2 : 2 * (J / D) < 1)
    (hr : 0 ≤ r) (hxr : J / D * (1 + r ^ 2) ≤ r) (hQk : Q k *ᵥ φ = 0)
    (hexit : en (((1 - G) * A) *ᵥ φ) ≤ J * en (Q (k - 1) *ᵥ φ))
    (hlayer : ∀ j, 1 ≤ j → j < k → D * en (Q j *ᵥ φ) ≤ J * (en (Q (j - 1) *ᵥ φ) + en (Q (j + 1) *ᵥ φ)))
    (Q' : ℕ → 𝕄) {k' : ℕ} (hk1' : 1 ≤ k') {D' J' r' : ℝ} (hD' : 0 < D') (hJ' : 0 ≤ J')
    (hx2' : 2 * (J' / D') < 1) (hr' : 0 ≤ r') (hxr' : J' / D' * (1 + r' ^ 2) ≤ r') (hQk' : Q' k' *ᵥ ρ = 0)
    (hexit' : en ((G * A) *ᵥ ρ) ≤ J' * en (Q' (k' - 1) *ᵥ ρ))
    (hlayer' : ∀ j, 1 ≤ j → j < k' →
      D' * en (Q' j *ᵥ ρ) ≤ J' * (en (Q' (j - 1) *ᵥ ρ) + en (Q' (j + 1) *ᵥ ρ))) :
    ‖(1 - P) * A * P‖ ≤ J * (r ^ (k - 1) * en (Q 0 *ᵥ φ)) + J' * (r' ^ (k' - 1) * en (Q' 0 *ᵥ ρ)) :=
  (coupling_pair hGh hGG hPh hPP hφ hρ hP hGφ hGρ hν hν').trans
    (add_le_add (exit_layers_le hk1 Q hD hJ hx2 hr hxr hQk hexit hlayer)
      (exit_layers_le hk1' Q' hD' hJ' hx2' hr' hxr' hQk' hexit' hlayer'))

/-- **The bare tunnelling element across `k` layers.** `|⟨ρ|A|φ⟩| ≤ J r^{k−1} ‖Q₀ φ‖`. -/
theorem tunnel_element_layers {A G : 𝕄} (hGh : G.IsHermitian) (hGG : G * G = G) {φ ρ : Fin d → ℂ}
    (hρ : star ρ ⬝ᵥ ρ = 1) (hGφ : G *ᵥ φ = φ) (hGρ : (1 - G) *ᵥ ρ = ρ) {ν : ℂ}
    (hν : (G * A * G) *ᵥ φ = ν • φ)
    (Q : ℕ → 𝕄) {k : ℕ} (hk1 : 1 ≤ k) {D J r : ℝ} (hD : 0 < D) (hJ : 0 ≤ J) (hx2 : 2 * (J / D) < 1)
    (hr : 0 ≤ r) (hxr : J / D * (1 + r ^ 2) ≤ r) (hQk : Q k *ᵥ φ = 0)
    (hexit : en (((1 - G) * A) *ᵥ φ) ≤ J * en (Q (k - 1) *ᵥ φ))
    (hlayer : ∀ j, 1 ≤ j → j < k → D * en (Q j *ᵥ φ) ≤ J * (en (Q (j - 1) *ᵥ φ) + en (Q (j + 1) *ᵥ φ))) :
    ‖star ρ ⬝ᵥ (A *ᵥ φ)‖ ≤ J * (r ^ (k - 1) * en (Q 0 *ᵥ φ)) :=
  (tunnel_element_le hGh hGG hρ hGφ hGρ hν).trans (exit_layers_le hk1 Q hD hJ hx2 hr hxr hQk hexit hlayer)

/-- **Leakage out of the cluster, in transition distance.** `cluster_leak_explicit` for the cluster
`P(t) = span {φ(t), ρ(t)}` of two Dirichlet states, with the coupling supplied by the layers at every time:
`γ ≥ J r^{k−1} + J' r'^{k'−1}`. For a unit `v ∈ ran P(a)`,
`‖(1 − P(b)) U(b) v‖ ≤ 4γ/δ + (κ² (‖Ȧ(a)‖ + ‖Ȧ(b)‖)/g² + ∫ (κ² ‖Ä‖/g² + 7 κ³ ‖Ȧ‖²/g³)) / T`.
The tilt `4γ/δ` and `κ − 1` are exponentially small in the transition distances `k`, `k'`; no spectral distance
between the wells enters, and only the `1/T` term carries the cluster's separation. -/
theorem cluster_leak_layers {A P : ℝ → 𝕄} (hA : ContDiff ℝ 2 A) (hP : ContDiff ℝ 2 P)
    (hAh : ∀ t, (A t).IsHermitian) (hPh : ∀ t, (P t).IsHermitian) (hPP : ∀ t, P t * P t = P t)
    (m : ℝ → ℂ) {w δ γ : ℝ} (hγδ : 2 * γ < δ) (hB : ∀ t, ‖P t * (A t - m t • 1) * P t‖ ≤ w)
    (hC : ∀ t u, (1 - P t) *ᵥ u = u →
      (w + δ) * en u ≤ en (((1 - P t) * (A t - m t • 1) * (1 - P t)) *ᵥ u))
    -- the Dirichlet pair and the region, at every time
    {G : ℝ → 𝕄} (hGh : ∀ t, (G t).IsHermitian) (hGG : ∀ t, G t * G t = G t) {φ ρ : ℝ → Fin d → ℂ}
    (hφ : ∀ t, star (φ t) ⬝ᵥ φ t = 1) (hρ : ∀ t, star (ρ t) ⬝ᵥ ρ t = 1)
    (hPx : ∀ t x, P t *ᵥ x = (star (φ t) ⬝ᵥ x) • φ t + (star (ρ t) ⬝ᵥ x) • ρ t)
    (hGφ : ∀ t, G t *ᵥ φ t = φ t) (hGρ : ∀ t, (1 - G t) *ᵥ ρ t = ρ t) {ν ν' : ℝ → ℂ}
    (hν : ∀ t, (G t * A t * G t) *ᵥ φ t = ν t • φ t)
    (hν' : ∀ t, ((1 - G t) * A t * (1 - G t)) *ᵥ ρ t = ν' t • ρ t)
    -- layers from the first well
    (Q : ℝ → ℕ → 𝕄) {k : ℕ} (hk1 : 1 ≤ k) {D J r : ℝ} (hD : 0 < D) (hJ : 0 ≤ J) (hx2 : 2 * (J / D) < 1)
    (hr : 0 ≤ r) (hxr : J / D * (1 + r ^ 2) ≤ r) (hQk : ∀ t, Q t k *ᵥ φ t = 0)
    (hQ0 : ∀ t, en (Q t 0 *ᵥ φ t) ≤ 1)
    (hexit : ∀ t, en (((1 - G t) * A t) *ᵥ φ t) ≤ J * en (Q t (k - 1) *ᵥ φ t))
    (hlayer : ∀ t j, 1 ≤ j → j < k →
      D * en (Q t j *ᵥ φ t) ≤ J * (en (Q t (j - 1) *ᵥ φ t) + en (Q t (j + 1) *ᵥ φ t)))
    -- layers from the second well
    (Q' : ℝ → ℕ → 𝕄) {k' : ℕ} (hk1' : 1 ≤ k') {D' J' r' : ℝ} (hD' : 0 < D') (hJ' : 0 ≤ J')
    (hx2' : 2 * (J' / D') < 1) (hr' : 0 ≤ r') (hxr' : J' / D' * (1 + r' ^ 2) ≤ r')
    (hQk' : ∀ t, Q' t k' *ᵥ ρ t = 0) (hQ0' : ∀ t, en (Q' t 0 *ᵥ ρ t) ≤ 1)
    (hexit' : ∀ t, en ((G t * A t) *ᵥ ρ t) ≤ J' * en (Q' t (k' - 1) *ᵥ ρ t))
    (hlayer' : ∀ t j, 1 ≤ j → j < k' →
      D' * en (Q' t j *ᵥ ρ t) ≤ J' * (en (Q' t (j - 1) *ᵥ ρ t) + en (Q' t (j + 1) *ᵥ ρ t)))
    (hγ : J * r ^ (k - 1) + J' * r' ^ (k' - 1) ≤ γ)
    {κ g : ℝ} (hκ : 1 + (2 * γ / δ) ^ 2 ≤ κ) (hg : 0 < g)
    (hgδ : g ≤ δ - 4 * γ ^ 2 / δ) {a b T : ℝ} (hab : a ≤ b) (hT : 0 < T) {U : ℝ → 𝕄}
    (hU : IsEvolution (fun t ↦ (T : ℂ) • A t) U a b) {v : Fin d → ℂ} (hv : star v ⬝ᵥ v = 1)
    (hPv : P a *ᵥ v = v) :
    en ((1 - P b) *ᵥ (U b *ᵥ v)) ≤ 4 * γ / δ +
      (κ ^ 2 * (‖deriv A a‖ + ‖deriv A b‖) / g ^ 2 +
        ∫ t in a..b, (κ ^ 2 * ‖deriv (deriv A) t‖ / g ^ 2 + 7 * κ ^ 3 * ‖deriv A t‖ ^ 2 / g ^ 3)) / T := by
  have hΓ : ∀ t, ‖(1 - P t) * A t * P t‖ ≤ γ := fun t ↦ by
    have h := coupling_pair_layers (hGh t) (hGG t) (hPh t) (hPP t) (hφ t) (hρ t) (hPx t) (hGφ t) (hGρ t)
      (hν t) (hν' t) (Q t) hk1 hD hJ hx2 hr hxr (hQk t) (hexit t) (hlayer t)
      (Q' t) hk1' hD' hJ' hx2' hr' hxr' (hQk' t) (hexit' t) (hlayer' t)
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hQ0 t) (pow_nonneg hr (k - 1))) hJ
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hQ0' t) (pow_nonneg hr' (k' - 1))) hJ'
    rw [mul_one] at h1 h2
    linarith
  exact cluster_leak_explicit hA hP hAh hPh hPP m hγδ hB hC hΓ hκ hg hgδ hab hT hU hv hPv

/-- **Leakage out of the dressed cluster.** Under the hypotheses of `cluster_adiabatic_explicit` there are the
Riccati frame `X` and the dressed projection `Π` onto `ran (P + X)`, commuting with `A`, such that for a unit
`v ∈ ran Π(a)`: `‖(1 − Π(b)) U(b) v‖ ≤ (κ² (‖Ȧ(a)‖ + ‖Ȧ(b)‖)/g² + ∫ (κ² ‖Ä‖/g² + 7 κ³ ‖Ȧ‖²/g³)) / T`.
No tilt term: measured with the dressed cluster, only the adiabatic `1/T` term remains. -/
theorem cluster_leak_dressed {A P : ℝ → 𝕄} (hA : ContDiff ℝ 2 A) (hP : ContDiff ℝ 2 P)
    (hAh : ∀ t, (A t).IsHermitian) (hPh : ∀ t, (P t).IsHermitian) (hPP : ∀ t, P t * P t = P t)
    (m : ℝ → ℂ) {w δ γ : ℝ} (hγδ : 2 * γ < δ) (hB : ∀ t, ‖P t * (A t - m t • 1) * P t‖ ≤ w)
    (hC : ∀ t u, (1 - P t) *ᵥ u = u →
      (w + δ) * en u ≤ en (((1 - P t) * (A t - m t • 1) * (1 - P t)) *ᵥ u))
    (hΓ : ∀ t, ‖(1 - P t) * A t * P t‖ ≤ γ) {κ g : ℝ} (hκ : 1 + (2 * γ / δ) ^ 2 ≤ κ) (hg : 0 < g)
    (hgδ : g ≤ δ - 4 * γ ^ 2 / δ) {a b T : ℝ} (hab : a ≤ b) (hT : 0 < T) {U : ℝ → 𝕄}
    (hU : IsEvolution (fun t ↦ (T : ℂ) • A t) U a b) :
    ∃ X Pi : ℝ → 𝕄,
      (∀ t, (1 - P t) * X t * P t = X t ∧ ‖X t‖ ≤ 2 * γ / δ ∧ star (Pi t) = Pi t ∧ Pi t * Pi t = Pi t ∧
        Pi t * (P t + X t) = P t + X t ∧ (P t + X t) * Pi t = Pi t ∧ A t * Pi t = Pi t * A t) ∧
      ∀ v : Fin d → ℂ, star v ⬝ᵥ v = 1 → Pi a *ᵥ v = v →
        en ((1 - Pi b) *ᵥ (U b *ᵥ v)) ≤
          (κ ^ 2 * (‖deriv A a‖ + ‖deriv A b‖) / g ^ 2 +
            ∫ t in a..b, (κ ^ 2 * ‖deriv (deriv A) t‖ / g ^ 2 + 7 * κ ^ 3 * ‖deriv A t‖ ^ 2 / g ^ 3)) / T := by
  obtain ⟨X, Pi, UK, hXs, -, hPis, -, hint, hcmp⟩ :=
    cluster_adiabatic_explicit hA hP hAh hPh hPP m hγδ hB hC hΓ hκ hg hgδ hab hT hU
  refine ⟨X, Pi, fun t ↦ ⟨(hXs t).1, (hXs t).2.1, (hPis t).1, (hPis t).2.1, (hPis t).2.2.1,
    (hPis t).2.2.2.1, (hPis t).2.2.2.2.1⟩, fun v hv hPv ↦ ?_⟩
  have hz : (1 - Pi b) *ᵥ (UK b *ᵥ v) = 0 := by
    rw [← hPv]
    simp only [Matrix.mulVec_mulVec]
    rw [hint, ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, (hPis b).2.1, sub_self, Matrix.zero_mul,
      Matrix.zero_mulVec]
  have e1 : (1 - Pi b) *ᵥ (U b *ᵥ v) = (1 - Pi b) *ᵥ (U b *ᵥ v - UK b *ᵥ v) := by
    rw [Matrix.mulVec_sub, hz, sub_zero]
  have hQh : (1 - Pi b).IsHermitian := Matrix.isHermitian_one.sub (herm_of_star (hPis b).1)
  rw [e1]
  exact (en_proj_le hQh (one_sub_idem (hPis b).2.1) _).trans (hcmp v hv)

end Killing
