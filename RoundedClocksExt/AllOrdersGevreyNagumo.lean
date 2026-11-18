/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersExpTools

/-!
# Gevrey bounds for the corrections: Nagumo's lemma on the domains `D(ρ)`

Item (7) of the campaign asks for the growth of the corrections `Φₙ` (`‖Φₙ‖ ≲ C Aⁿ n!`, Gevrey-1; see
`analysis/higher-order/allorders.tex`, Section `exp`: "`‖Φₙ‖` grows roughly like `n!`"). The tool for such bounds
on formal solutions is a weighted sup norm, *Nagumo's norm*: on `D(ρ) = {z : dist(z,[0,1]) < ρ}` (`stripDom ρ`)
with the distance to the boundary `δ(z) = ρ - dist(z, [0,1])` (`nagDist ρ z`),
`‖f‖_p = sup_{D(ρ)} ‖f(z)‖ δ(z)^p`. Two facts make it work:

* products add weights (`‖fg‖_{p+q} ≤ ‖f‖_p ‖g‖_q`, immediate), and
* **Nagumo's lemma** (`norm_deriv_mul_nagDist_le`): a derivative costs one weight and a factor `e(p+1)`,
  `‖f'‖_{p+1} ≤ e (p+1) ‖f‖_p`. Proof: Cauchy's estimate on the circle of radius `δ(z)/(p+1)` around `z`,
  where `δ ≥ δ(z) p/(p+1)`, and `(1 + 1/p)^p ≤ e`.

Iterating (`norm_iteratedDeriv_mul_nagDist_le`): `‖f^{(j)}‖_{p+j} ≤ e^j (p+j)!/p! ‖f‖_p`. On `[0,1]` the weight is
`δ = ρ` (`nagDist_ofReal`), so `‖f^{(j)}(s)‖ ≤ e^j (p+j)!/p! ‖f‖_p ρ^{-(p+j)}` there.
-/

@[expose] public section

open scoped Topology
open Set Metric Filter

noncomputable section

namespace RoundedClocksExt

/-- Nagumo's weight on `D(ρ)`: the distance `ρ - dist(z, [0,1])` from `z` to the boundary of `D(ρ)`. -/
def nagDist (ρ : ℝ) (z : ℂ) : ℝ := ρ - infDist z unitSegment

theorem nagDist_pos {ρ : ℝ} {z : ℂ} (hz : z ∈ stripDom ρ) : 0 < nagDist ρ z := by
  have := mem_stripDom.mp hz
  rw [nagDist]
  linarith

theorem nagDist_le (ρ : ℝ) (z : ℂ) : nagDist ρ z ≤ ρ := by
  have := infDist_nonneg (x := z) (s := unitSegment)
  rw [nagDist]
  linarith

theorem nagDist_ofReal (ρ : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : nagDist ρ x = ρ := by
  rw [nagDist, infDist_zero_of_mem (show (x : ℂ) ∈ unitSegment from mem_image_of_mem _ hx), sub_zero]

/-- `(1 + 1/p)^p ≤ e`. -/
theorem one_add_inv_pow_le_exp (p : ℕ) : ((p + 1 : ℝ) / p) ^ p ≤ Real.exp 1 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [Nat.cast_zero, pow_zero]
    exact Real.one_le_exp zero_le_one
  · have hp0 : (p : ℝ) ≠ 0 := by positivity
    have h1 : (p + 1 : ℝ) / p = 1 / p + 1 := by rw [div_add_one hp0, add_comm (1 : ℝ) p]
    rw [h1]
    calc (1 / (p : ℝ) + 1) ^ p ≤ (Real.exp (1 / p)) ^ p :=
          pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) p
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul, mul_one_div_cancel hp0]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Cauchy's estimate at `z` on every circle of radius `r < δ(z)`, with the Nagumo weight. -/
theorem norm_deriv_le_nagDist_radius {ρ M : ℝ} {p : ℕ} {f : ℂ → F}
    (hf : DifferentiableOn ℂ f (stripDom ρ))
    (hb : ∀ z ∈ stripDom ρ, ‖f z‖ * nagDist ρ z ^ p ≤ M) {z : ℂ} {r : ℝ} (hr0 : 0 < r)
    (hrδ : r < nagDist ρ z) : ‖deriv f z‖ ≤ M / (nagDist ρ z - r) ^ p / r := by
  have hsub : closedBall z r ⊆ stripDom ρ := by
    intro w hw
    rw [mem_stripDom]
    have h1 : infDist w unitSegment ≤ infDist z unitSegment + dist w z := infDist_le_infDist_add_dist
    have h2 : dist w z ≤ r := mem_closedBall.mp hw
    have h3 : nagDist ρ z = ρ - infDist z unitSegment := rfl
    linarith
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr0 (hf.diffContOnCl_ball hsub)
    fun w hw ↦ ?_
  have hw' : w ∈ stripDom ρ := hsub (sphere_subset_closedBall hw)
  have hnd : nagDist ρ z - r ≤ nagDist ρ w := by
    have h1 : infDist w unitSegment ≤ infDist z unitSegment + dist w z := infDist_le_infDist_add_dist
    have h2 : dist w z = r := mem_sphere.mp hw
    simp only [nagDist]
    linarith
  have hpos : 0 < nagDist ρ z - r := by linarith
  rw [le_div_iff₀ (pow_pos hpos p)]
  calc ‖f w‖ * (nagDist ρ z - r) ^ p ≤ ‖f w‖ * nagDist ρ w ^ p := by gcongr
    _ ≤ M := hb w hw'

/-- **Nagumo's lemma.** If `f` is analytic on `D(ρ)` with `‖f(z)‖ δ(z)^p ≤ M`, then
`‖f'(z)‖ δ(z)^{p+1} ≤ e (p+1) M` on `D(ρ)`. -/
theorem norm_deriv_mul_nagDist_le {ρ M : ℝ} {p : ℕ} {f : ℂ → F}
    (hf : DifferentiableOn ℂ f (stripDom ρ)) (hM : 0 ≤ M)
    (hb : ∀ z ∈ stripDom ρ, ‖f z‖ * nagDist ρ z ^ p ≤ M) {z : ℂ} (hz : z ∈ stripDom ρ) :
    ‖deriv f z‖ * nagDist ρ z ^ (p + 1) ≤ Real.exp 1 * (p + 1) * M := by
  have hδ : 0 < nagDist ρ z := nagDist_pos hz
  set δ := nagDist ρ z with hδdef
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · -- `p = 0`: the limit `r → δ⁻`
    have hlim : Tendsto (fun r : ℝ ↦ M / (δ - r) ^ 0 / r) (𝓝[<] δ) (𝓝 (M / δ)) := by
      simp only [pow_zero, div_one]
      exact (tendsto_const_nhds.div tendsto_id hδ.ne').mono_left nhdsWithin_le_nhds
    have h1 : ‖deriv f z‖ ≤ M / δ := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT (half_lt_self hδ)] with r hr'
      exact norm_deriv_le_nagDist_radius hf hb (by linarith [hr'.1]) hr'.2
    rw [le_div_iff₀ hδ] at h1
    simp only [Nat.cast_zero, zero_add, pow_one, mul_one]
    nlinarith
  · -- `p ≥ 1`: the circle of radius `δ/(p+1)`
    have hp1 : (0 : ℝ) < p + 1 := by positivity
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    have hp1' : (1 : ℝ) ≤ p := by exact_mod_cast hp
    set r := δ / (p + 1) with hrdef
    have hr0 : 0 < r := by positivity
    have hrδ : r < δ := by
      rw [hrdef, div_lt_iff₀ hp1]
      nlinarith
    have h1 := norm_deriv_le_nagDist_radius hf hb hr0 hrδ
    have hδr : δ - r = δ * (p / (p + 1)) := by rw [hrdef]; field_simp; ring
    calc ‖deriv f z‖ * δ ^ (p + 1) ≤ M / (δ - r) ^ p / r * δ ^ (p + 1) := by gcongr
      _ = M * ((p + 1) * ((p + 1 : ℝ) / p) ^ p) := by
          rw [hδr, hrdef, ← inv_div (p : ℝ)]
          have ha : (p : ℝ) / (p + 1) ≠ 0 := by positivity
          set a := (p : ℝ) / (p + 1)
          have hδ0 : δ ≠ 0 := hδ.ne'
          have hp10 : (p : ℝ) + 1 ≠ 0 := hp1.ne'
          rw [mul_pow, inv_pow, pow_succ]
          field_simp
      _ ≤ M * ((p + 1) * Real.exp 1) := by gcongr; exact one_add_inv_pow_le_exp p
      _ = Real.exp 1 * (p + 1) * M := by ring

theorem differentiableOn_iteratedDeriv_stripDom [CompleteSpace F] {ρ : ℝ} {f : ℂ → F}
    (hf : DifferentiableOn ℂ f (stripDom ρ)) (j : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv j f) (stripDom ρ) := by
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv (isOpen_stripDom ρ)

/-- **Nagumo's lemma, iterated:** `‖f^{(j)}(z)‖ δ(z)^{p+j} ≤ e^j (p+j)!/p! M`. -/
theorem norm_iteratedDeriv_mul_nagDist_le [CompleteSpace F] {ρ M : ℝ} {p : ℕ} {f : ℂ → F}
    (hf : DifferentiableOn ℂ f (stripDom ρ)) (hM : 0 ≤ M)
    (hb : ∀ z ∈ stripDom ρ, ‖f z‖ * nagDist ρ z ^ p ≤ M) (j : ℕ) {z : ℂ} (hz : z ∈ stripDom ρ) :
    ‖iteratedDeriv j f z‖ * nagDist ρ z ^ (p + j) ≤
      Real.exp 1 ^ j * ((p + j).factorial / p.factorial : ℝ) * M := by
  induction j generalizing z with
  | zero =>
    simp only [iteratedDeriv_zero, add_zero, pow_zero, one_mul]
    rw [div_self (by positivity), one_mul]
    exact hb z hz
  | succ j ih =>
    have hMj : 0 ≤ Real.exp 1 ^ j * ((p + j).factorial / p.factorial : ℝ) * M := by positivity
    have h := norm_deriv_mul_nagDist_le (p := p + j) (differentiableOn_iteratedDeriv_stripDom hf j)
      hMj (fun w hw ↦ ih hw) hz
    rw [iteratedDeriv_succ, show p + (j + 1) = p + j + 1 by ring]
    refine h.trans (le_of_eq ?_)
    rw [Nat.factorial_succ]
    push_cast
    ring

/-- At the points of `[0,1]`: `‖f^{(j)}(s)‖ ρ^{p+j} ≤ e^j (p+j)!/p! M`. -/
theorem norm_iteratedDeriv_ofReal_le [CompleteSpace F] {ρ M : ℝ} (hρ : 0 < ρ) {p : ℕ} {f : ℂ → F}
    (hf : DifferentiableOn ℂ f (stripDom ρ)) (hM : 0 ≤ M)
    (hb : ∀ z ∈ stripDom ρ, ‖f z‖ * nagDist ρ z ^ p ≤ M) (j : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖iteratedDeriv j f x‖ * ρ ^ (p + j) ≤
      Real.exp 1 ^ j * ((p + j).factorial / p.factorial : ℝ) * M := by
  have := norm_iteratedDeriv_mul_nagDist_le hf hM hb j (ofReal_mem_stripDom hρ hx)
  rwa [nagDist_ofReal ρ hx] at this

end RoundedClocksExt
