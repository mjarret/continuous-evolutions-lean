/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import Killing.Localized

/-!
# Quasimodes and the layered Schur product

* `quasimode_tracking`: for *any* trial vector `ξ(s)` and first-order correction `χ(s)`, with generator `T A` and the
  phase of a real `ν(s)`:
  `‖U(b) v − e(b) ξ(b)‖ ≤ ‖v − ξ(a)‖ + (‖χ(a)‖ + ‖χ(b)‖)/T + T ∫ ‖(A − ν) ξ‖ + ∫ ‖i (A − ν) χ + ξ̇‖ + ∫ ‖χ̇‖ / T`.
  The only term linear in `T` is the quasimode residual `‖(A − ν) ξ‖`. Choosing `ξ = φ − y` with `y` the outside
  tail of the well state (`y = (A_O − ν)^{-1} Γ φ` on the off-resonant part) cancels the exit flux exactly: amplitude
  that leaves off-resonance returns with destructive phase and is carried by the bounded tail `y`; only the resonant
  part of the exit accumulates.
* `schur_layers`: the exact layered Schur complement (renormalized perturbation expansion). If the eigenvector of the
  compressed generator has nothing at layer `k`, then `φ_j = G_j t_j φ_{j−1}` for `1 ≤ j < k`, with
  `G_j (ν − H_j − Σ_j) = 1` on `φ_j`, `Σ_j = t_{j+1}⋆ G_{j+1} t_{j+1}`, `G_k = 0`. So the exit is the product
  `t_k G_{k−1} t_{k−1} ⋯ G_1 t_1 φ_0` along the path through the barrier.
-/

@[expose] public section

open Matrix Complex

noncomputable section

namespace Killing

open scoped Matrix.Norms.L2Operator
open Set MeasureTheory UnitaryProducts.Paper

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **Quasimode tracking.** -/
theorem quasimode_tracking {a b : ℝ} (hab : a ≤ b) {A U : ℝ → 𝕄} {T : ℝ} (hT : 0 < T)
    (hAc : ContinuousOn A (Icc a b)) (hU : IsEvolution (fun t ↦ (T : ℂ) • A t) U a b)
    {ξ ξd χ χd : ℝ → Fin d → ℂ} {ν : ℝ → ℝ} (hνc : Continuous ν)
    (hξc : ContinuousOn ξ (Icc a b)) (hξdc : ContinuousOn ξd (Icc a b))
    (hχc : ContinuousOn χ (Icc a b)) (hχdc : ContinuousOn χd (Icc a b))
    (hξd : ∀ t ∈ Ioo a b, HasDerivAt ξ (ξd t) t) (hχd : ∀ t ∈ Ioo a b, HasDerivAt χ (χd t) t)
    {v : Fin d → ℂ} (hv : star v ⬝ᵥ v = 1) :
    en (U b *ᵥ v - exp (-(I * T) * ∫ s in a..b, (ν s : ℂ)) • ξ b) ≤
      en (v - ξ a) + (en (χ a) + en (χ b)) / T +
        T * (∫ t in a..b, en (A t *ᵥ ξ t - (ν t : ℂ) • ξ t)) +
        (∫ t in a..b, en (I • (A t *ᵥ χ t - (ν t : ℂ) • χ t) + ξd t)) +
        (∫ t in a..b, en (χd t)) / T := by
  have hen : Continuous (en : (Fin d → ℂ) → ℝ) := continuous_norm.comp (PiLp.continuous_toLp 2 fun _ ↦ ℂ)
  have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  set c : ℂ := -(I * T)
  set F : ℝ → ℂ := fun t ↦ ∫ s in a..t, (ν s : ℂ)
  have hνc' : Continuous fun s ↦ (ν s : ℂ) := continuous_ofReal.comp hνc
  have hF : ∀ t, HasDerivAt F (ν t : ℂ) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hνc'.intervalIntegrable _ _)
      (hνc'.stronglyMeasurableAtFilter _ _) hνc'.continuousAt
  set e : ℝ → ℂ := fun t ↦ exp (c * F t)
  have he : ∀ t, HasDerivAt e (e t * (c * ν t)) t := fun t ↦ ((hF t).const_mul c).cexp
  have hec : Continuous e := continuous_iff_continuousAt.2 fun t ↦ (he t).continuousAt
  have hFr : ∀ t, F t = ((∫ s in a..t, ν s : ℝ) : ℂ) := fun t ↦ intervalIntegral.integral_ofReal
  have he1 : ∀ t, ‖e t‖ = 1 := fun t ↦ by
    show ‖exp (-(I * T) * F t)‖ = 1
    rw [hFr, show -(I * T) * ((∫ s in a..t, ν s : ℝ) : ℂ) = ((-(T * ∫ s in a..t, ν s) : ℝ) : ℂ) * I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hen_e : ∀ t (x : Fin d → ℂ), en (e t • x) = en x := fun t x ↦ by
    have := norm_smul (e t) (WithLp.toLp 2 x : EuclideanSpace ℂ (Fin d))
    rw [he1, one_mul] at this; exact this
  have hen_inv : ∀ x : Fin d → ℂ, en ((T : ℂ)⁻¹ • x) = en x / T := fun x ↦ by
    have := norm_smul ((T : ℂ)⁻¹) (WithLp.toLp 2 x : EuclideanSpace ℂ (Fin d))
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hT.le] at this
    show _ = _; rw [div_eq_inv_mul]; exact this
  set ψ : ℝ → Fin d → ℂ := fun t ↦ e t • (ξ t + (T : ℂ)⁻¹ • χ t)
  set ψd : ℝ → Fin d → ℂ := fun t ↦ e t • (ξd t + (T : ℂ)⁻¹ • χd t) + (e t * (c * ν t)) • (ξ t + (T : ℂ)⁻¹ • χ t)
  have hψd : ∀ t ∈ Ioo a b, HasDerivAt ψ (ψd t) t := fun t ht ↦
    (he t).smul ((hξd t ht).add ((hχd t ht).fun_const_smul _))
  have hψc : ContinuousOn ψ (Icc a b) :=
    hec.continuousOn.smul (hξc.add (hχc.const_smul _))
  have hψdc : ContinuousOn ψd (Icc a b) :=
    (hec.continuousOn.smul (hξdc.add (hχdc.const_smul _))).add
      ((hec.continuousOn.mul (continuousOn_const.mul hνc'.continuousOn)).smul (hξc.add (hχc.const_smul _)))
  have hKc : ContinuousOn (fun t ↦ (T : ℂ) • A t) (Icc a b) := hAc.const_smul _
  have htr := vec_trial hab (UnitaryProducts.Prose.regulated_of_continuousOn hKc) hU hψc hψdc hψd hv
  have hFa : F a = 0 := intervalIntegral.integral_same
  have hea : e a = 1 := by show exp (c * F a) = 1; rw [hFa, mul_zero, exp_zero]
  have hψa : en (v - ψ a) ≤ en (v - ξ a) + en (χ a) / T := by
    rw [show v - ψ a = (v - ξ a) + -((T : ℂ)⁻¹ • χ a) by simp only [ψ, hea, one_smul]; abel]
    exact (en_add_le _ _).trans (by rw [en_neg, hen_inv])
  have hψb : en (ψ b - e b • ξ b) = en (χ b) / T := by
    rw [show ψ b - e b • ξ b = e b • ((T : ℂ)⁻¹ • χ b) by simp only [ψ, smul_add]; abel, hen_e, hen_inv]
  have hpt : ∀ t ∈ Icc a b, en (I • (((T : ℂ) • A t) *ᵥ ψ t) + ψd t) ≤
      T * en (A t *ᵥ ξ t - (ν t : ℂ) • ξ t) + en (I • (A t *ᵥ χ t - (ν t : ℂ) • χ t) + ξd t) +
        en (χd t) / T := by
    intro t _
    have hTT : (T : ℂ) * (T : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hT0
    have key : I • (((T : ℂ) • A t) *ᵥ ψ t) + ψd t = e t • ((I * T) • (A t *ᵥ ξ t - (ν t : ℂ) • ξ t) +
        (I • (A t *ᵥ χ t - (ν t : ℂ) • χ t) + ξd t) + (T : ℂ)⁻¹ • χd t) := by
      simp only [ψ, ψd, c, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_add]
      linear_combination (norm := module) hTT • ((I * e t) • (A t *ᵥ χ t) - (I * e t * ν t) • χ t)
    rw [key, hen_e]
    refine (en_add_le _ _).trans ?_
    refine add_le_add ((en_add_le _ _).trans (add_le_add ?_ le_rfl)) (le_of_eq (hen_inv _))
    have := norm_smul ((I * T : ℂ)) (WithLp.toLp 2 (A t *ᵥ ξ t - (ν t : ℂ) • ξ t) : EuclideanSpace ℂ (Fin d))
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hT.le] at this
    exact le_of_eq this
  have hmv : ∀ {M : ℝ → 𝕄} {x : ℝ → Fin d → ℂ}, ContinuousOn M (Icc a b) → ContinuousOn x (Icc a b) →
      ContinuousOn (fun t ↦ M t *ᵥ x t) (Icc a b) := fun hM hx ↦
    (continuous_fst.matrix_mulVec continuous_snd).comp_continuousOn (hM.prodMk hx)
  have hνC : ContinuousOn (fun t ↦ (ν t : ℂ)) (Icc a b) := hνc'.continuousOn
  have hc1 : ContinuousOn (fun t ↦ en (A t *ᵥ ξ t - (ν t : ℂ) • ξ t)) (Icc a b) :=
    hen.comp_continuousOn ((hmv hAc hξc).sub (hνC.smul hξc))
  have hc2 : ContinuousOn (fun t ↦ en (I • (A t *ᵥ χ t - (ν t : ℂ) • χ t) + ξd t)) (Icc a b) :=
    hen.comp_continuousOn ((((hmv hAc hχc).sub (hνC.smul hχc)).const_smul I).add hξdc)
  have hc3 : ContinuousOn (fun t ↦ en (χd t)) (Icc a b) := hen.comp_continuousOn hχdc
  have hcl : ContinuousOn (fun t ↦ en (I • (((T : ℂ) • A t) *ᵥ ψ t) + ψd t)) (Icc a b) :=
    hen.comp_continuousOn (((hmv hKc hψc).const_smul I).add hψdc)
  have i1 := hc1.intervalIntegrable_of_Icc (μ := volume) hab
  have i2 := hc2.intervalIntegrable_of_Icc (μ := volume) hab
  have i3 := hc3.intervalIntegrable_of_Icc (μ := volume) hab
  have hmono := intervalIntegral.integral_mono_on hab (hcl.intervalIntegrable_of_Icc (μ := volume) hab)
    (((i1.const_mul T).add i2).add (i3.div_const T)) hpt
  rw [intervalIntegral.integral_add ((i1.const_mul T).add i2) (i3.div_const T),
    intervalIntegral.integral_add (i1.const_mul T) i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_div] at hmono
  have htri : en (U b *ᵥ v - e b • ξ b) ≤ en (U b *ᵥ v - ψ b) + en (ψ b - e b • ξ b) := by
    rw [show U b *ᵥ v - e b • ξ b = (U b *ᵥ v - ψ b) + (ψ b - e b • ξ b) by abel]
    exact en_add_le _ _
  show en (U b *ᵥ v - e b • ξ b) ≤ _
  rw [hψb] at htri
  have : (en (χ a) + en (χ b)) / T = en (χ a) / T + en (χ b) / T := by ring
  rw [this]
  linarith

/-- **Layered Schur complement (exact).** Layer components `φ j` of an eigenvector of the compressed generator,
with layer blocks `H j`, inward hops `t j` (layer `j − 1 → j`), nothing at layer `k`, and `G j` inverting
`ν − H_j − Σ_j` on `φ j`, `Σ_j = t_{j+1}⋆ G_{j+1} t_{j+1}`, `G k = 0`. Then `φ_j = G_j t_j φ_{j−1}` for
`1 ≤ j ≤ k`. -/
theorem schur_layers {n : Type*} [Fintype n] (φ : ℕ → n → ℂ) (H t G : ℕ → Matrix n n ℂ) (ν : ℂ) {k : ℕ}
    (hlayer : ∀ j, 1 ≤ j → j < k →
      ν • φ j = H j *ᵥ φ j + t j *ᵥ φ (j - 1) + star (t (j + 1)) *ᵥ φ (j + 1))
    (hk : φ k = 0) (hGk : G k = 0)
    (hG : ∀ j, 1 ≤ j → j < k → G j *ᵥ (ν • φ j - H j *ᵥ φ j -
      (star (t (j + 1)) * G (j + 1) * t (j + 1)) *ᵥ φ j) = φ j) :
    ∀ j, 1 ≤ j → j ≤ k → φ j = G j *ᵥ (t j *ᵥ φ (j - 1)) := by
  have main : ∀ m j, j + m = k → 1 ≤ j → φ j = G j *ᵥ (t j *ᵥ φ (j - 1)) := by
    intro m
    induction m with
    | zero => intro j hj _; rw [add_zero] at hj; subst hj; rw [hk, hGk, Matrix.zero_mulVec]
    | succ m ih =>
      intro j hj h1
      have hnext := ih (j + 1) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at hnext
      have hl := hlayer j h1 (by omega)
      have e : ν • φ j - H j *ᵥ φ j - (star (t (j + 1)) * G (j + 1) * t (j + 1)) *ᵥ φ j =
          t j *ᵥ φ (j - 1) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hnext, hl]; abel
      rw [← e, hG j h1 (by omega)]
  intro j h1 h2
  exact main (k - j) j (by omega) h1

/-- The exit through the barrier as a product along the path:
`φ_j = (G_j t_j)(G_{j−1} t_{j−1}) ⋯ (G_1 t_1) φ_0` for `j ≤ k`. -/
def layerProd {n : Type*} [Fintype n] [DecidableEq n] (t G : ℕ → Matrix n n ℂ) : ℕ → Matrix n n ℂ
  | 0 => 1
  | j + 1 => G (j + 1) * t (j + 1) * layerProd t G j

theorem schur_product {n : Type*} [Fintype n] [DecidableEq n] (φ : ℕ → n → ℂ) (t G : ℕ → Matrix n n ℂ) {k : ℕ}
    (h : ∀ j, 1 ≤ j → j ≤ k → φ j = G j *ᵥ (t j *ᵥ φ (j - 1))) :
    ∀ j, j ≤ k → φ j = layerProd t G j *ᵥ φ 0 := by
  intro j
  induction j with
  | zero => intro _; simp [layerProd]
  | succ j ih =>
    intro hj
    rw [h (j + 1) (by omega) hj, Nat.add_sub_cancel, ih (by omega), layerProd, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- **Residual of the dressed well state.** For `φ ∈ ran P` with `P A P φ = ν φ` and an outside tail `y ∈ ran P^⊥`:
`(A − ν)(φ − y) = [(1 − P) A φ − ((1 − P) A (1 − P) − ν) y] − P A y`. The bracket is the part of the exit flux that
the tail does not absorb (zero for `y = (A_O − ν)^{-1} Γ φ`); `P A y` is the return flux, second order. -/
theorem dressed_residual (A P : 𝕄) {φ y : Fin d → ℂ} {ν : ℂ} (hPφ : P *ᵥ φ = φ)
    (hν : (P * A * P) *ᵥ φ = ν • φ) (hPy : P *ᵥ y = 0) :
    A *ᵥ (φ - y) - ν • (φ - y) =
      (((1 - P) * A) *ᵥ φ - (((1 - P) * A * (1 - P)) *ᵥ y - ν • y)) - (P * A) *ᵥ y := by
  have h1 : (P * A) *ᵥ φ = ν • φ := by
    have e : (P * A * P) *ᵥ φ = (P * A) *ᵥ φ := by rw [← Matrix.mulVec_mulVec, hPφ]
    rw [← e, hν]
  have h2 : ((1 - P) * A * (1 - P)) *ᵥ y = ((1 - P) * A) *ᵥ y := by
    rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hPy, sub_zero]
  rw [h2]
  simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mulVec, Matrix.mulVec_sub, smul_sub]
  rw [h1]
  abel

/-- **Leakage of the dressed well state.** With `ξ = φ − y` (`φ ∈ ran P`, `y ∈ ran P^⊥`), the leak is the tail plus the
tracking error: `‖P^⊥ U(b) v‖ ≤ ‖y(b)‖ + ‖U(b) v − e ξ(b)‖`. Combined with `quasimode_tracking` and
`dressed_residual`, the off-resonant exit no longer accumulates in `T`. -/
theorem dressed_leak {P : 𝕄} (hP : P.IsHermitian) (hPP : P * P = P) {w φ y : Fin d → ℂ} (c : ℂ) (hc : ‖c‖ = 1)
    (hPφ : P *ᵥ φ = φ) (hPy : P *ᵥ y = 0) :
    en ((1 - P) *ᵥ w) ≤ en y + en (w - c • (φ - y)) := by
  have hQ : (1 - P).IsHermitian := Matrix.isHermitian_one.sub hP
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hPP]
    abel
  have e1 : (1 - P) *ᵥ (c • (φ - y)) = -(c • y) := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.one_mulVec, hPφ, hPy]
    simp
  have e2 : (1 - P) *ᵥ w = (1 - P) *ᵥ (w - c • (φ - y)) + -(c • y) := by
    rw [← e1, ← Matrix.mulVec_add, sub_add_cancel]
  rw [e2]
  refine (en_add_le _ _).trans ?_
  rw [en_neg, add_comm]
  refine add_le_add (le_of_eq ?_) (en_proj_le hQ hQQ _)
  have := norm_smul c (WithLp.toLp 2 y : EuclideanSpace ℂ (Fin d))
  rw [hc, one_mul] at this
  exact this

end Killing
