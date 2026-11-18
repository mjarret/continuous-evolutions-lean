/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersResFrame
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The limit form of Theorem `lz` of lz.tex

`lz_chirp` gives the frame entries up to `C(2 + log T)/T`, and `lz_split` transports them to the product `V` up to
the rounded-clock error `R/T` of the fold. This file turns these rates into the limits of Theorem `lz`:

* `tendsto_sqrt_mul_of_rate`: if `|a_T − L/√T| ≤ B(2 + log T)/T` for integers `T ≥ 1`, then `√T a_T → L`.
* `lz_amplitude_limit`: `√T |(A(1)^†V)_pq| → g/(|k|√(2π|v|))` (the transition amplitude of the product between the
  aliased pair; with `A(1)e_p = ψ_p(1)`, `e_q = ψ_q(0)` it is `⟨ψ_p(1), V ψ_q(0)⟩`).
* `lz_evolution_limit`: `√T |Z(1)_pq| → 0` (the evolution makes no transition at this order).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Complex Real Matrix Filter Topology

noncomputable section

namespace RoundedClocksExt.LZ

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem tendsto_two_add_log_div_sqrt : Tendsto (fun x : ℝ ↦ (2 + Real.log x) / √x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 / (2 : ℝ))) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num)).tendsto_div_nhds_zero
  have h2 : Tendsto (fun x : ℝ ↦ 2 / x ^ (1 / (2 : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
  refine (h2.add h1).congr' (Eventually.of_forall fun x ↦ ?_) |>.trans (by rw [add_zero])
  simp only [Real.sqrt_eq_rpow, add_div]

/-- If `|a_T − L/√T| ≤ B(2 + log T)/T` for all integers `T ≥ 1`, then `√T a_T → L`. -/
theorem tendsto_sqrt_mul_of_rate {a : ℕ → ℝ} {L B : ℝ}
    (h : ∀ T : ℕ, 1 ≤ T → |a T - L / √(T : ℝ)| ≤ B * (2 + Real.log T) / T) :
    Tendsto (fun T : ℕ ↦ √(T : ℝ) * a T) atTop (𝓝 L) := by
  have he : Tendsto (fun T : ℕ ↦ |B| * ((2 + Real.log T) / √(T : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_two_add_log_div_sqrt.comp tendsto_natCast_atTop_atTop).const_mul |B|
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ he
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hs : 0 < √(T : ℝ) := Real.sqrt_pos.2 hT0
  have hX : 0 ≤ 2 + Real.log T := by linarith [Real.log_nonneg hT1]
  have hsplit : √(T : ℝ) * a T - L = √(T : ℝ) * (a T - L / √(T : ℝ)) := by
    field_simp
  have hdiv : √(T : ℝ) * (B * (2 + Real.log T) / T) = B * (2 + Real.log T) / √(T : ℝ) := by
    calc √(T : ℝ) * (B * (2 + Real.log T) / T)
        = √(T : ℝ) * (B * (2 + Real.log T)) / (√(T : ℝ) * √(T : ℝ)) := by
          rw [Real.mul_self_sqrt hT0.le]; ring
      _ = B * (2 + Real.log T) / √(T : ℝ) := mul_div_mul_left _ _ hs.ne'
  calc ‖√(T : ℝ) * a T - L‖ = √(T : ℝ) * |a T - L / √(T : ℝ)| := by
        rw [hsplit, Real.norm_eq_abs, abs_mul, abs_of_pos hs]
    _ ≤ √(T : ℝ) * (B * (2 + Real.log T) / T) := mul_le_mul_of_nonneg_left (h T hT) hs.le
    _ = B * (2 + Real.log T) / √(T : ℝ) := hdiv
    _ ≤ |B| * ((2 + Real.log T) / √(T : ℝ)) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (le_abs_self B) (div_nonneg hX hs.le)

theorem norm_foldPhase_apply (n : Fin d → ℤ) (p : Fin d) : ‖foldPhase n p p‖ = 1 := by
  rw [foldPhase, diagonal_apply_eq,
    show -(π * I * (n p : ℂ)) = ((-(π * n p) : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- **Theorem `lz` of lz.tex, limit form of the transition amplitude.** Along integer `T`, let `A(1)_T`, `V_T`,
`Z̃_T` be the frame, the product and the fold's frame matrix. If the product's `(p,q)` amplitude in the frame is
within `R/T` of `|N_pp N_qq Z̃_T(1)_pq|` (`lz_split` with the fold's rounded-clock error `R/T`), and
`|Z̃_T(1)_pq|` is within `C(2 + log T)/T` of `g/(|k|√(2π|v|T))` (`lz_chirp`), then
`√T |(A(1)_T^† V_T)_pq| → g/(|k|√(2π|v|))`. -/
theorem lz_amplitude_limit {p q : Fin d} {g k v C R : ℝ} (n : Fin d → ℤ) (A1 V Zt : ℕ → 𝕄)
    (hV : ∀ T : ℕ, 1 ≤ T →
      |‖(star (A1 T) * V T) p q‖ - ‖foldPhase n p p * foldPhase n q q * Zt T p q‖| ≤ R / T)
    (hZt : ∀ T : ℕ, 1 ≤ T →
      |‖Zt T p q‖ - g / (|k| * √(2 * π * |v| * T))| ≤ C * (2 + Real.log T) / T) :
    Tendsto (fun T : ℕ ↦ √(T : ℝ) * ‖(star (A1 T) * V T) p q‖) atTop
      (𝓝 (g / (|k| * √(2 * π * |v|)))) := by
  refine tendsto_sqrt_mul_of_rate (B := C + |R|) fun T hT ↦ ?_
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hX : 1 ≤ 2 + Real.log T := by linarith [Real.log_nonneg hT1]
  have hL : g / (|k| * √(2 * π * |v|)) / √(T : ℝ) = g / (|k| * √(2 * π * |v| * T)) := by
    rw [Real.sqrt_mul (by positivity) (T : ℝ), div_div, mul_assoc]
  have hN : ‖foldPhase n p p * foldPhase n q q * Zt T p q‖ = ‖Zt T p q‖ := by
    rw [norm_mul, norm_mul, norm_foldPhase_apply, norm_foldPhase_apply, one_mul, one_mul]
  have h1 := hV T hT
  rw [hN] at h1
  have h2 := hZt T hT
  have hR : R / T ≤ |R| * (2 + Real.log T) / T := by
    apply div_le_div_of_nonneg_right _ hT0.le
    nlinarith [le_abs_self R, abs_nonneg R]
  rw [hL]
  calc |‖(star (A1 T) * V T) p q‖ - g / (|k| * √(2 * π * |v| * T))|
      ≤ |‖(star (A1 T) * V T) p q‖ - ‖Zt T p q‖| + |‖Zt T p q‖ - g / (|k| * √(2 * π * |v| * T))| :=
        abs_sub_le _ _ _
    _ ≤ |R| * (2 + Real.log T) / T + C * (2 + Real.log T) / T := add_le_add (h1.trans hR) h2
    _ = (C + |R|) * (2 + Real.log T) / T := by ring

/-- **The evolution makes no transition at order `T^{-1/2}`.** If `|Z_T(1)_pq| ≤ C(2 + log T)/T` (`lz_chirp`), then
`√T |Z_T(1)_pq| → 0`; by `lz_split` this is `√T |(A(1)^†X(1))_pq| → 0`. -/
theorem lz_evolution_limit {p q : Fin d} {C : ℝ} (Z : ℕ → 𝕄)
    (hZ : ∀ T : ℕ, 1 ≤ T → ‖Z T p q‖ ≤ C * (2 + Real.log T) / T) :
    Tendsto (fun T : ℕ ↦ √(T : ℝ) * ‖Z T p q‖) atTop (𝓝 0) :=
  tendsto_sqrt_mul_of_rate fun T hT ↦ by
    rw [zero_div, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact hZ T hT

end RoundedClocksExt.LZ
