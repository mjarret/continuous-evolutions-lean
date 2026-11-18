/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import Killing.Quasimode

/-!
# Cluster tracking: the return flux resummed

`quasimode_tracking` follows one vector with one energy `ν`; its dressed form leaves the return flux `T ∫ ‖P A y‖`.
Here the state is followed on a *cluster* (the well state together with the outside levels resonant with it) by an
arbitrary effective generator `H` on the cluster, so no reference energy is chosen: only the commutator-type residual
`A Ξ − Ξ H` enters, which is invariant under `A ↦ A + c`, `H ↦ H + c`.

* `cluster_tracking`: for any frame `Ξ(s)`, first-order correction `Χ(s)`, effective generator `H(s)`, connection
  `K(s)`, and `c(s)` solving `ċ = −i (T H + K) c`, the trial `ψ = Ξ c + T⁻¹ Χ c` satisfies
  `‖U(b) v − ψ(b)‖ ≤ ‖v − ψ(a)‖ + T ∫ ‖(A Ξ − Ξ H) c‖ + ∫ ‖(i (A Χ − Χ H) + Ξ̇ − i Ξ K) c‖ + ∫ ‖(Χ̇ − i Χ K) c‖ / T`.
* `graph_residual`: for the graph frame `Ξ = P' + X` (`X P' = X`) and `H = P' A P' + P' A X`,
  `A Ξ − Ξ H = [(1 − P') A P' + (1 − P') A X − X A P'] − X A X`.
  The bracket is the Sylvester (first-order) equation, the whole right side is the Riccati equation; on its solution
  `ran (P' + X)` is invariant and the residual vanishes. All round trips out of the cluster and back are summed in `X`.
* `sylvester_residual`: with `X` solving only the Sylvester equation, the residual is `−X A X`, third order in the
  cluster–rest coupling.
* `cluster_leak`: `‖Q w‖ ≤ ‖Q ψ‖ + ‖w − ψ‖` for an orthogonal projection `Q`.
-/

@[expose] public section

open Matrix Complex

noncomputable section

namespace Killing

open scoped Matrix.Norms.L2Operator
open Set MeasureTheory UnitaryProducts.Paper

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem hasDerivAt_mulVec {M : ℝ → 𝕄} {Md : 𝕄} {x : ℝ → Fin d → ℂ} {xd : Fin d → ℂ} {t : ℝ}
    (hM : HasDerivAt M Md t) (hx : HasDerivAt x xd t) :
    HasDerivAt (fun s ↦ M s *ᵥ x s) (Md *ᵥ x t + M t *ᵥ xd) t := by
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  have h := (hasDerivAt_entry hM i j).mul (hasDerivAt_pi.mp hx j)
  convert h using 1

theorem continuousOn_mulVec {s : Set ℝ} {M : ℝ → 𝕄} {x : ℝ → Fin d → ℂ} (hM : ContinuousOn M s)
    (hx : ContinuousOn x s) : ContinuousOn (fun t ↦ M t *ᵥ x t) s :=
  (continuous_fst.matrix_mulVec continuous_snd).comp_continuousOn (hM.prodMk hx)

/-- **Cluster tracking.** -/
theorem cluster_tracking {a b : ℝ} (hab : a ≤ b) {A U : ℝ → 𝕄} {T : ℝ} (hT : 0 < T)
    (hAc : ContinuousOn A (Icc a b)) (hU : IsEvolution (fun t ↦ (T : ℂ) • A t) U a b)
    {Ξ Ξd Χ Χd H K : ℝ → 𝕄} {c : ℝ → Fin d → ℂ}
    (hΞc : ContinuousOn Ξ (Icc a b)) (hΞdc : ContinuousOn Ξd (Icc a b))
    (hΧc : ContinuousOn Χ (Icc a b)) (hΧdc : ContinuousOn Χd (Icc a b))
    (hHc : ContinuousOn H (Icc a b)) (hKc : ContinuousOn K (Icc a b)) (hcc : ContinuousOn c (Icc a b))
    (hΞd : ∀ t ∈ Ioo a b, HasDerivAt Ξ (Ξd t) t) (hΧd : ∀ t ∈ Ioo a b, HasDerivAt Χ (Χd t) t)
    (hcd : ∀ t ∈ Ioo a b, HasDerivAt c (-(I * T) • (H t *ᵥ c t) - I • (K t *ᵥ c t)) t)
    {v : Fin d → ℂ} (hv : star v ⬝ᵥ v = 1) :
    en (U b *ᵥ v - (Ξ b *ᵥ c b + (T : ℂ)⁻¹ • (Χ b *ᵥ c b))) ≤
      en (v - (Ξ a *ᵥ c a + (T : ℂ)⁻¹ • (Χ a *ᵥ c a))) +
        T * (∫ t in a..b, en ((A t * Ξ t - Ξ t * H t) *ᵥ c t)) +
        (∫ t in a..b, en ((I • (A t * Χ t - Χ t * H t) + Ξd t - I • (Ξ t * K t)) *ᵥ c t)) +
        (∫ t in a..b, en ((Χd t - I • (Χ t * K t)) *ᵥ c t)) / T := by
  have hen : Continuous (en : (Fin d → ℂ) → ℝ) := continuous_norm.comp (PiLp.continuous_toLp 2 fun _ ↦ ℂ)
  have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have hen_inv : ∀ x : Fin d → ℂ, en ((T : ℂ)⁻¹ • x) = en x / T := fun x ↦ by
    have := norm_smul ((T : ℂ)⁻¹) (WithLp.toLp 2 x : EuclideanSpace ℂ (Fin d))
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hT.le] at this
    show _ = _; rw [div_eq_inv_mul]; exact this
  set cd' : ℝ → Fin d → ℂ := fun t ↦ -(I * T) • (H t *ᵥ c t) - I • (K t *ᵥ c t)
  set ψ : ℝ → Fin d → ℂ := fun t ↦ Ξ t *ᵥ c t + (T : ℂ)⁻¹ • (Χ t *ᵥ c t)
  set ψd : ℝ → Fin d → ℂ := fun t ↦
    (Ξd t *ᵥ c t + Ξ t *ᵥ cd' t) + (T : ℂ)⁻¹ • (Χd t *ᵥ c t + Χ t *ᵥ cd' t)
  have hψd : ∀ t ∈ Ioo a b, HasDerivAt ψ (ψd t) t := fun t ht ↦
    (hasDerivAt_mulVec (hΞd t ht) (hcd t ht)).add
      ((hasDerivAt_mulVec (hΧd t ht) (hcd t ht)).fun_const_smul _)
  have hcd'c : ContinuousOn cd' (Icc a b) :=
    ((continuousOn_mulVec hHc hcc).const_smul _).sub ((continuousOn_mulVec hKc hcc).const_smul _)
  have hψc : ContinuousOn ψ (Icc a b) :=
    (continuousOn_mulVec hΞc hcc).add ((continuousOn_mulVec hΧc hcc).const_smul _)
  have hψdc : ContinuousOn ψd (Icc a b) :=
    ((continuousOn_mulVec hΞdc hcc).add (continuousOn_mulVec hΞc hcd'c)).add
      (((continuousOn_mulVec hΧdc hcc).add (continuousOn_mulVec hΧc hcd'c)).const_smul _)
  have hKTc : ContinuousOn (fun t ↦ (T : ℂ) • A t) (Icc a b) := hAc.const_smul _
  have htr := vec_trial hab (UnitaryProducts.Prose.regulated_of_continuousOn hKTc) hU hψc hψdc hψd hv
  set r1 : ℝ → Fin d → ℂ := fun t ↦ (A t * Ξ t - Ξ t * H t) *ᵥ c t
  set r2 : ℝ → Fin d → ℂ := fun t ↦ (I • (A t * Χ t - Χ t * H t) + Ξd t - I • (Ξ t * K t)) *ᵥ c t
  set r3 : ℝ → Fin d → ℂ := fun t ↦ (Χd t - I • (Χ t * K t)) *ᵥ c t
  have hpt : ∀ t ∈ Icc a b, en (I • (((T : ℂ) • A t) *ᵥ ψ t) + ψd t) ≤ T * en (r1 t) + en (r2 t) + en (r3 t) / T := by
    intro t _
    have hTT : (T : ℂ) * (T : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hT0
    have key : I • (((T : ℂ) • A t) *ᵥ ψ t) + ψd t = (I * T) • r1 t + r2 t + (T : ℂ)⁻¹ • r3 t := by
      simp only [ψ, ψd, cd', r1, r2, r3, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_add,
        Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
      linear_combination (norm := module)
        hTT • (I • (A t *ᵥ (Χ t *ᵥ c t)) - I • (Χ t *ᵥ (H t *ᵥ c t)))
    rw [key]
    refine (en_add_le _ _).trans ?_
    refine add_le_add ((en_add_le _ _).trans (add_le_add ?_ le_rfl)) (le_of_eq (hen_inv _))
    have := norm_smul ((I * T : ℂ)) (WithLp.toLp 2 (r1 t) : EuclideanSpace ℂ (Fin d))
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hT.le] at this
    exact le_of_eq this
  have hmm : ∀ {M N : ℝ → 𝕄}, ContinuousOn M (Icc a b) → ContinuousOn N (Icc a b) →
      ContinuousOn (fun t ↦ M t * N t) (Icc a b) := fun hM hN ↦ hM.mul hN
  have hc1 : ContinuousOn (fun t ↦ en (r1 t)) (Icc a b) :=
    hen.comp_continuousOn (continuousOn_mulVec ((hmm hAc hΞc).sub (hmm hΞc hHc)) hcc)
  have hc2 : ContinuousOn (fun t ↦ en (r2 t)) (Icc a b) :=
    hen.comp_continuousOn (continuousOn_mulVec
      (((((hmm hAc hΧc).sub (hmm hΧc hHc)).const_smul I).add hΞdc).sub ((hmm hΞc hKc).const_smul I)) hcc)
  have hc3 : ContinuousOn (fun t ↦ en (r3 t)) (Icc a b) :=
    hen.comp_continuousOn (continuousOn_mulVec (hΧdc.sub ((hmm hΧc hKc).const_smul I)) hcc)
  have hcl : ContinuousOn (fun t ↦ en (I • (((T : ℂ) • A t) *ᵥ ψ t) + ψd t)) (Icc a b) :=
    hen.comp_continuousOn (((continuousOn_mulVec hKTc hψc).const_smul I).add hψdc)
  have i1 := hc1.intervalIntegrable_of_Icc (μ := volume) hab
  have i2 := hc2.intervalIntegrable_of_Icc (μ := volume) hab
  have i3 := hc3.intervalIntegrable_of_Icc (μ := volume) hab
  have hmono := intervalIntegral.integral_mono_on hab (hcl.intervalIntegrable_of_Icc (μ := volume) hab)
    (((i1.const_mul T).add i2).add (i3.div_const T)) hpt
  rw [intervalIntegral.integral_add ((i1.const_mul T).add i2) (i3.div_const T),
    intervalIntegral.integral_add (i1.const_mul T) i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_div] at hmono
  show en (U b *ᵥ v - ψ b) ≤ en (v - ψ a) + _ + _ + _
  linarith

/-- **Residual of the graph frame.** For `Ξ = P' + X` with `X P' = X` and `H = P' A P' + P' A X`:
`A Ξ − Ξ H = [(1 − P') A P' + (1 − P') A X − X A P'] − X A X`. Riccati: residual `0`; Sylvester: residual `−X A X`. -/
theorem graph_residual (A P' X : 𝕄) (hPP : P' * P' = P') (hXP : X * P' = X) :
    A * (P' + X) - (P' + X) * (P' * A * P' + P' * A * X) =
      ((1 - P') * A * P' + (1 - P') * A * X - X * A * P') - X * A * X := by
  have e1 : X * (P' * A * P') = X * A * P' := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hXP]
  have e2 : X * (P' * A * X) = X * A * X := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hXP]
  have e3 : P' * (P' * A * P') = P' * A * P' := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP]
  have e4 : P' * (P' * A * X) = P' * A * X := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, e1, e2, e3, e4]
  simp only [Matrix.sub_mul, Matrix.one_mul]
  abel

/-- With `X` solving the Sylvester equation `(1 − P') A P' + (1 − P') A X = X A P'`, the residual of the graph frame
is `−X A X`. -/
theorem sylvester_residual (A P' X : 𝕄) (hPP : P' * P' = P') (hXP : X * P' = X)
    (hS : (1 - P') * A * P' + (1 - P') * A * X - X * A * P' = 0) :
    A * (P' + X) - (P' + X) * (P' * A * P' + P' * A * X) = -(X * A * X) := by
  rw [graph_residual A P' X hPP hXP, hS, zero_sub]

/-- **Leakage from the tracked trial.** `‖Q w‖ ≤ ‖Q ψ‖ + ‖w − ψ‖` for an orthogonal projection `Q`. -/
theorem cluster_leak {Q : 𝕄} (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) (w ψ : Fin d → ℂ) :
    en (Q *ᵥ w) ≤ en (Q *ᵥ ψ) + en (w - ψ) := by
  rw [show Q *ᵥ w = Q *ᵥ ψ + Q *ᵥ (w - ψ) by rw [← Matrix.mulVec_add, add_sub_cancel]]
  exact (en_add_le _ _).trans (add_le_add le_rfl (en_proj_le hQ hQQ _))

end Killing
