/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import Killing.Layers

/-!
# Transfer out of a well: linear at resonance, saturating off resonance

`φ` is the first well's Dirichlet state (`G A G φ = ν φ`, `G` the region within transition distance `k − 1`).
The transfer out of the region is `‖G^⊥ U φ‖`. Two bounds, both carried by the exit rate `J r^{k−1}`:

* linear in `T`, with no gap at all (`tunnel_static`): `‖G^⊥ e^{-iTA} φ‖ ≤ T J r^{k−1}`;
* bounded in `T` when `ν` is detuned by `δ` from the rest of the spectrum (`transfer_detuned`, the rank-one case of
  the cluster theorem): `‖G^⊥ U(b) φ(a)‖ ≤ 4 J r^{k−1}/δ + R/T`.

Together (`transfer_static`): `‖G^⊥ e^{-iTA} φ‖ ≤ min (T γ, 4γ/δ)` with `γ ≥ J r^{k−1}`, the Rabi shape
`min (|t| T, 2|t|/Ω)` up to the constant `4` in place of `2`. Phases do not enter: these are populations.

* `coupling_single`: `‖(1 − P) A P‖ ≤ ‖G^⊥ A φ‖` for `P = |φ⟩⟨φ|`.
* `center_single`: `P (A − ν) P = 0`; the rank-one cluster has width `0` about the centre `ν`.
-/

@[expose] public section

open Matrix Complex

noncomputable section

namespace Killing

open scoped Matrix.Norms.L2Operator
open Set MeasureTheory UnitaryProducts.Paper

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **The coupling of a single Dirichlet state.** `P = |φ⟩⟨φ|`: `‖(1 − P) A P‖ ≤ ‖G^⊥ A φ‖`. -/
theorem coupling_single {A G P : 𝕄} (hPh : P.IsHermitian) (hPP : P * P = P) {φ : Fin d → ℂ}
    (hφ : star φ ⬝ᵥ φ = 1) (hPx : ∀ x, P *ᵥ x = (star φ ⬝ᵥ x) • φ) (hGφ : G *ᵥ φ = φ) {ν : ℂ}
    (hν : (G * A * G) *ᵥ φ = ν • φ) :
    ‖(1 - P) * A * P‖ ≤ en (((1 - G) * A) *ᵥ φ) := by
  have hQφ : (1 - P) *ᵥ φ = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hPx, hφ, one_smul, sub_self]
  have hQh : (1 - P).IsHermitian := Matrix.isHermitian_one.sub hPh
  have hQQ : (1 - P) * (1 - P) = 1 - P := one_sub_idem hPP
  refine norm_le_of_en (en_nonneg _) fun x ↦ ?_
  rw [← Matrix.mulVec_mulVec x ((1 - P) * A) P, ← Matrix.mulVec_mulVec _ (1 - P) A, hPx,
    Matrix.mulVec_smul, Matrix.mulVec_smul, dirichlet_split hGφ hν, Matrix.mulVec_add, Matrix.mulVec_smul, hQφ,
    smul_zero, zero_add, en_cmul]
  have h := norm_star_dot_le φ x
  rw [en_unit hφ, one_mul] at h
  calc _ ≤ en x * en (((1 - G) * A) *ᵥ φ) := mul_le_mul h (en_proj_le hQh hQQ _) (en_nonneg _) (en_nonneg _)
    _ = _ := by ring

/-- **The rank-one cluster has width `0`.** `P = |φ⟩⟨φ|` with `φ` a Dirichlet eigenvector: `P (A − ν) P = 0`. -/
theorem center_single {A G P : 𝕄} (hGh : G.IsHermitian) (hGG : G * G = G) {φ : Fin d → ℂ}
    (hPx : ∀ x, P *ᵥ x = (star φ ⬝ᵥ x) • φ) (hGφ : G *ᵥ φ = φ) {ν : ℂ}
    (hν : (G * A * G) *ᵥ φ = ν • φ) : ‖P * (A - ν • 1) * P‖ ≤ 0 := by
  have h0 : star φ ⬝ᵥ (((1 - G) * A) *ᵥ φ) = 0 := by
    have h := dot_orth (M := G) (N := 1 - G) (star_of_herm hGh)
      (by rw [Matrix.mul_sub, Matrix.mul_one, hGG, sub_self]) φ (A *ᵥ φ)
    rwa [hGφ, Matrix.mulVec_mulVec] at h
  have hd : (A - ν • 1) *ᵥ φ = ((1 - G) * A) *ᵥ φ := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dirichlet_split hGφ hν]
    abel
  refine norm_le_of_en le_rfl fun x ↦ ?_
  rw [zero_mul, ← Matrix.mulVec_mulVec x (P * (A - ν • 1)) P, ← Matrix.mulVec_mulVec _ P (A - ν • 1), hPx x,
    Matrix.mulVec_smul, hd, Matrix.mulVec_smul, hPx, h0, zero_smul, smul_zero]
  simp [en]

/-- **Transfer out of a well, detuned (time-dependent).** `φ(t)` the first well's Dirichlet state, `P = |φ⟩⟨φ|`
(`C²`), `ν(t)` its Dirichlet energy, separated by `δ` from the rest:
`δ ‖u‖ ≤ ‖P^⊥ (A − ν) P^⊥ u‖` on `ran P^⊥`. The exit is bounded by the layers (`γ ≥ J r^{k−1}`). Then
`‖G^⊥(b) U(b) φ(a)‖ ≤ 4γ/δ + (κ² (‖Ȧ(a)‖ + ‖Ȧ(b)‖)/g² + ∫ (κ² ‖Ä‖/g² + 7 κ³ ‖Ȧ‖²/g³)) / T`.
Nothing grows with `T`. `δ` is the detuning of `ν` from the second well and the first well's own excitation gap,
whichever is smaller. -/
theorem transfer_detuned {A P G : ℝ → 𝕄} (hA : ContDiff ℝ 2 A) (hP : ContDiff ℝ 2 P)
    (hAh : ∀ t, (A t).IsHermitian) (hPh : ∀ t, (P t).IsHermitian) (hPP : ∀ t, P t * P t = P t)
    (hGh : ∀ t, (G t).IsHermitian) (hGG : ∀ t, G t * G t = G t) {φ : ℝ → Fin d → ℂ}
    (hφ : ∀ t, star (φ t) ⬝ᵥ φ t = 1) (hPx : ∀ t x, P t *ᵥ x = (star (φ t) ⬝ᵥ x) • φ t)
    (hGφ : ∀ t, G t *ᵥ φ t = φ t) {ν : ℝ → ℝ} (hν : ∀ t, (G t * A t * G t) *ᵥ φ t = (ν t : ℂ) • φ t)
    {δ : ℝ} (hC : ∀ t u, (1 - P t) *ᵥ u = u →
      δ * en u ≤ en (((1 - P t) * (A t - (ν t : ℂ) • 1) * (1 - P t)) *ᵥ u))
    (Q : ℝ → ℕ → 𝕄) {k : ℕ} (hk1 : 1 ≤ k) {D J r : ℝ} (hD : 0 < D) (hJ : 0 ≤ J) (hx2 : 2 * (J / D) < 1)
    (hr : 0 ≤ r) (hxr : J / D * (1 + r ^ 2) ≤ r) (hQk : ∀ t, Q t k *ᵥ φ t = 0)
    (hQ0 : ∀ t, en (Q t 0 *ᵥ φ t) ≤ 1)
    (hexit : ∀ t, en (((1 - G t) * A t) *ᵥ φ t) ≤ J * en (Q t (k - 1) *ᵥ φ t))
    (hlayer : ∀ t j, 1 ≤ j → j < k →
      D * en (Q t j *ᵥ φ t) ≤ J * (en (Q t (j - 1) *ᵥ φ t) + en (Q t (j + 1) *ᵥ φ t)))
    {γ : ℝ} (hγ : J * r ^ (k - 1) ≤ γ) (hγδ : 2 * γ < δ)
    {κ g : ℝ} (hκ : 1 + (2 * γ / δ) ^ 2 ≤ κ) (hg : 0 < g)
    (hgδ : g ≤ δ - 4 * γ ^ 2 / δ) {a b T : ℝ} (hab : a ≤ b) (hT : 0 < T) {U : ℝ → 𝕄}
    (hU : IsEvolution (fun t ↦ (T : ℂ) • A t) U a b) :
    en ((1 - G b) *ᵥ (U b *ᵥ φ a)) ≤ 4 * γ / δ +
      (κ ^ 2 * (‖deriv A a‖ + ‖deriv A b‖) / g ^ 2 +
        ∫ t in a..b, (κ ^ 2 * ‖deriv (deriv A) t‖ / g ^ 2 + 7 * κ ^ 3 * ‖deriv A t‖ ^ 2 / g ^ 3)) / T := by
  have hB : ∀ t, ‖P t * (A t - ((ν t : ℂ)) • 1) * P t‖ ≤ 0 := fun t ↦
    center_single (hGh t) (hGG t) (hPx t) (hGφ t) (hν t)
  have hC' : ∀ t u, (1 - P t) *ᵥ u = u →
      (0 + δ) * en u ≤ en (((1 - P t) * (A t - (ν t : ℂ) • 1) * (1 - P t)) *ᵥ u) := fun t u hu ↦ by
    rw [zero_add]; exact hC t u hu
  have hΓ : ∀ t, ‖(1 - P t) * A t * P t‖ ≤ γ := fun t ↦ by
    have h1 := (coupling_single (hPh t) (hPP t) (hφ t) (hPx t) (hGφ t) (hν t)).trans
      (exit_layers_le hk1 (Q t) hD hJ hx2 hr hxr (hQk t) (hexit t) (hlayer t))
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hQ0 t) (pow_nonneg hr (k - 1))) hJ
    rw [mul_one] at h2
    linarith
  have hPa : P a *ᵥ φ a = φ a := by rw [hPx, hφ, one_smul]
  have hleak := cluster_leak_explicit hA hP hAh hPh hPP (fun t ↦ (ν t : ℂ)) hγδ hB hC' hΓ hκ hg hgδ hab hT hU
    (hφ a) hPa
  -- `G^⊥ P = 0`, so the transfer out of the region is at most the leak out of the cluster
  set y := U b *ᵥ φ a
  have hz : (1 - G b) *ᵥ (P b *ᵥ y) = 0 := by
    rw [hPx, Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.one_mulVec, hGφ, sub_self, smul_zero]
  have he : (1 - G b) *ᵥ y = (1 - G b) *ᵥ ((1 - P b) *ᵥ y) := by
    rw [Matrix.sub_mulVec (1 : 𝕄) (P b) y, Matrix.one_mulVec, Matrix.mulVec_sub, hz, sub_zero]
  rw [he]
  exact (en_proj_le (Matrix.isHermitian_one.sub (hGh b)) (one_sub_idem (hGG b)) _).trans hleak

/-- **Transfer out of a well (static): the Rabi shape.** `A` constant, `φ` the first well's Dirichlet state, exit
bounded by the layers, `γ ≥ J r^{k−1}`. For every `T > 0`:
* `‖G^⊥ e^{-iTA} φ‖ ≤ T γ` (no gap, no detuning: resonance allowed);
* if `ν` is separated by `δ > 2γ` from the rest (`δ ‖u‖ ≤ ‖P^⊥ (A − ν) P^⊥ u‖` on `ran P^⊥`, `P = |φ⟩⟨φ|`), then
  also `‖G^⊥ e^{-iTA} φ‖ ≤ 4γ/δ`, for all `T`.
So the transfer is at most `min (T γ, 4γ/δ)`, with `γ` exponentially small in the transition distance. -/
theorem transfer_static {A G P : 𝕄} (hAh : A.IsHermitian) (hPh : P.IsHermitian) (hPP : P * P = P)
    (hGh : G.IsHermitian) (hGG : G * G = G) {φ : Fin d → ℂ} (hφ : star φ ⬝ᵥ φ = 1)
    (hPx : ∀ x, P *ᵥ x = (star φ ⬝ᵥ x) • φ) (hGφ : G *ᵥ φ = φ) {ν : ℝ}
    (hν : (G * A * G) *ᵥ φ = (ν : ℂ) • φ)
    (Q : ℕ → 𝕄) {k : ℕ} (hk1 : 1 ≤ k) {D J r : ℝ} (hD : 0 < D) (hJ : 0 ≤ J) (hx2 : 2 * (J / D) < 1)
    (hr : 0 ≤ r) (hxr : J / D * (1 + r ^ 2) ≤ r) (hQk : Q k *ᵥ φ = 0) (hQ0 : en (Q 0 *ᵥ φ) ≤ 1)
    (hexit : en (((1 - G) * A) *ᵥ φ) ≤ J * en (Q (k - 1) *ᵥ φ))
    (hlayer : ∀ j, 1 ≤ j → j < k → D * en (Q j *ᵥ φ) ≤ J * (en (Q (j - 1) *ᵥ φ) + en (Q (j + 1) *ᵥ φ)))
    {γ : ℝ} (hγ : J * r ^ (k - 1) ≤ γ) {T : ℝ} (hT : 0 < T) :
    en ((1 - G) *ᵥ (NormedSpace.exp ((-(T : ℂ) * I) • A) *ᵥ φ)) ≤ T * γ ∧
      ∀ δ : ℝ, 2 * γ < δ → (∀ u, (1 - P) *ᵥ u = u →
        δ * en u ≤ en (((1 - P) * (A - (ν : ℂ) • 1) * (1 - P)) *ᵥ u)) →
        en ((1 - G) *ᵥ (NormedSpace.exp ((-(T : ℂ) * I) • A) *ᵥ φ)) ≤ 4 * γ / δ := by
  have hγ0 : 0 ≤ γ := (mul_nonneg hJ (pow_nonneg hr _)).trans hγ
  refine ⟨?_, fun δ hγδ hC ↦ ?_⟩
  · have h := tunnel_static hAh hGh hGG hGφ hν Q hk1 hQk hD hJ hx2 hr hxr hexit hlayer T
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ0 (pow_nonneg hr (k - 1))) hJ
    rw [mul_one] at h2
    rw [abs_of_pos hT] at h
    calc _ ≤ T * (J * (r ^ (k - 1) * en (Q 0 *ᵥ φ))) := h
      _ ≤ T * γ := mul_le_mul_of_nonneg_left (h2.trans hγ) hT.le
  · have hδ : 0 < δ := by linarith
    have hgpos : 0 < δ - 4 * γ ^ 2 / δ := by
      have : 4 * γ ^ 2 / δ < δ := by rw [div_lt_iff₀ hδ]; nlinarith
      linarith
    have hTA : ((T : ℂ) • A).IsHermitian :=
      herm_of_star (by rw [star_smul, star_of_herm hAh, Complex.star_def, Complex.conj_ofReal])
    have hU : IsEvolution (fun _ ↦ (T : ℂ) • A) (UnitaryProducts.evol ((T : ℂ) • A)) 0 1 :=
      ⟨(continuous_iff_continuousAt.mpr fun t ↦
          (UnitaryProducts.hasDerivAt_evol _ t).continuousAt).continuousOn,
        UnitaryProducts.evol_zero _, fun t _ ↦ UnitaryProducts.star_evol_mul_self hTA t, ∅,
        Set.countable_empty, fun t ht _ ↦ UnitaryProducts.solvesSchrodinger_evol _ 0 1 t ht⟩
    have h := transfer_detuned (A := fun _ ↦ A) (P := fun _ ↦ P) (G := fun _ ↦ G) (φ := fun _ ↦ φ)
      (ν := fun _ ↦ ν) contDiff_const contDiff_const (fun _ ↦ hAh) (fun _ ↦ hPh) (fun _ ↦ hPP)
      (fun _ ↦ hGh) (fun _ ↦ hGG) (fun _ ↦ hφ) (fun _ ↦ hPx) (fun _ ↦ hGφ) (fun _ ↦ hν)
      (fun _ ↦ hC) (fun _ ↦ Q) hk1 hD hJ hx2 hr hxr (fun _ ↦ hQk) (fun _ ↦ hQ0) (fun _ ↦ hexit)
      (fun _ ↦ hlayer) hγ hγδ le_rfl hgpos le_rfl zero_le_one hT hU
    have hexp : UnitaryProducts.evol ((T : ℂ) • A) 1 = NormedSpace.exp ((-(T : ℂ) * I) • A) := by
      simp only [UnitaryProducts.evol, one_smul, smul_smul]
      rw [show -I * (T : ℂ) = -(T : ℂ) * I by ring]
    rw [hexp] at h
    simpa using h

end Killing
