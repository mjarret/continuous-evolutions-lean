/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.AbsMax

/-!
# A Schwarz lemma for functions vanishing to order `K + 1`

`norm_le_of_vanishing_order`: if `f` is holomorphic and bounded by `M` on the disk `|z| < R`, and
`‖f(ε)‖ ≤ C ε^{K+1}` for small real `ε > 0`, then `‖f(z)‖ ≤ M (|z|/r)^{K+1}` for `|z| ≤ r < R`.

This is the step of the optimal-truncation estimate that turns the formal statement "the cell defect vanishes
to order `K + 1` in `ε = 1/T`" (Theorem `all`) into a bound with an explicit `K`-dependence, given analyticity
in a complex disk of `ε`. Proof: `g_j = dslope^j f` (`iterDslope`) is holomorphic, `g_j(z) = z^{-j} f(z)` for
`z ≠ 0` as long as `g_i(0) = 0` for `i < j` (`iterDslope_eq`), the real bound forces `g_j(0) = 0` for `j ≤ K`
(`iterDslope_zero_of_le`), and the maximum modulus principle bounds `g_{K+1}` on the disk of radius `r`.
-/

@[expose] public section

open scoped Topology
open Set Metric Filter

noncomputable section

namespace RoundedClocksExt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Iterated `dslope` at `0`: `g₀ = f`, `g_{j+1} = dslope g_j 0`. -/
def iterDslope (f : ℂ → E) : ℕ → ℂ → E
  | 0 => f
  | j + 1 => dslope (iterDslope f j) 0

omit [CompleteSpace E] in
theorem iterDslope_zero' (f : ℂ → E) : iterDslope f 0 = f := rfl

omit [CompleteSpace E] in
theorem iterDslope_succ (f : ℂ → E) (j : ℕ) : iterDslope f (j + 1) = dslope (iterDslope f j) 0 := rfl

theorem differentiableOn_iterDslope {R : ℝ} (hR : 0 < R) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (ball 0 R)) : ∀ j, DifferentiableOn ℂ (iterDslope f j) (ball 0 R) := by
  intro j
  induction j with
  | zero => exact hf
  | succ j ih => exact (Complex.differentiableOn_dslope (ball_mem_nhds 0 hR)).mpr ih

omit [CompleteSpace E] in
theorem iterDslope_eq {f : ℂ → E} {j : ℕ} (hvan : ∀ i < j, iterDslope f i 0 = 0) {z : ℂ}
    (hz : z ≠ 0) : iterDslope f j z = (z ^ j)⁻¹ • f z := by
  induction j with
  | zero => simp [iterDslope_zero']
  | succ j ih =>
    rw [iterDslope_succ, dslope_of_ne _ hz, slope_def_module, hvan j (by omega), sub_zero, sub_zero,
      ih (fun i hi ↦ hvan i (by omega)), smul_smul, pow_succ, mul_inv, mul_comm]

theorem iterDslope_zero_of_le {R : ℝ} (hR : 0 < R) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (ball 0 R)) {K : ℕ} {ε₀ C : ℝ} (hε₀ : 0 < ε₀)
    (hC : ∀ ε : ℝ, 0 < ε → ε < ε₀ → ‖f ε‖ ≤ C * ε ^ (K + 1)) :
    ∀ j ≤ K, iterDslope f j 0 = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have hvan : ∀ i < j, iterDslope f i 0 = 0 := fun i hi ↦ ih i hi (by omega)
    set g := iterDslope f j
    have hg : ContinuousAt g 0 :=
      ((differentiableOn_iterDslope hR hf j) 0 (mem_ball_self hR)).continuousWithinAt.continuousAt
        (ball_mem_nhds 0 hR)
    -- along `ε → 0⁺`, `g(ε) → g(0)`
    have hlim1 : Tendsto (fun ε : ℝ ↦ g ε) (𝓝[>] 0) (𝓝 (g 0)) := by
      have h1 : Tendsto (fun ε : ℝ ↦ (ε : ℂ)) (𝓝[>] 0) (𝓝 0) := by
        have := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using this
      exact hg.tendsto.comp h1
    -- and `‖g(ε)‖ = ε^{-j} ‖f(ε)‖ ≤ C ε^{K+1-j} → 0`
    have hlim2 : Tendsto (fun ε : ℝ ↦ g ε) (𝓝[>] 0) (𝓝 0) := by
      have hb : Tendsto (fun ε : ℝ ↦ C * ε ^ (K + 1 - j)) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun ε : ℝ ↦ C * ε ^ (K + 1 - j)) := by fun_prop
        have h0 : C * (0 : ℝ) ^ (K + 1 - j) = 0 := by rw [zero_pow (by omega), mul_zero]
        have := hc.tendsto 0
        rw [h0] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hb
      filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
      have hε0 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.1.ne'
      rw [show g ε = iterDslope f j ε from rfl, iterDslope_eq hvan hε0, norm_smul, norm_inv,
        norm_pow, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
      have hpow : (0 : ℝ) < ε ^ j := pow_pos hε.1 j
      rw [inv_mul_le_iff₀ hpow]
      calc ‖f ε‖ ≤ C * ε ^ (K + 1) := hC ε hε.1 hε.2
        _ = ε ^ j * (C * ε ^ (K + 1 - j)) := by
            rw [mul_left_comm, ← pow_add, show j + (K + 1 - j) = K + 1 by omega]
    exact tendsto_nhds_unique hlim1 hlim2

/-- **Schwarz lemma for vanishing to order `K + 1`.** -/
theorem norm_le_of_vanishing_order {R : ℝ} (hR : 0 < R) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (ball 0 R)) {M : ℝ} (hM : ∀ z ∈ ball (0 : ℂ) R, ‖f z‖ ≤ M) {K : ℕ}
    {ε₀ C : ℝ} (hε₀ : 0 < ε₀) (hC : ∀ ε : ℝ, 0 < ε → ε < ε₀ → ‖f ε‖ ≤ C * ε ^ (K + 1))
    {r : ℝ} (hr0 : 0 < r) (hrR : r < R) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖f z‖ ≤ M * (‖z‖ / r) ^ (K + 1) := by
  have hvan := iterDslope_zero_of_le hR hf hε₀ hC
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_ball_self hR))
  set g := iterDslope f (K + 1)
  have hgd : DiffContOnCl ℂ g (ball 0 r) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball 0 hr0.ne']
    exact (differentiableOn_iterDslope hR hf (K + 1)).mono (closedBall_subset_ball hrR)
  have hvan' : ∀ i < K + 1, iterDslope f i 0 = 0 := fun i hi ↦ hvan i (by omega)
  have hgb : ∀ w ∈ frontier (ball (0 : ℂ) r), ‖g w‖ ≤ M / r ^ (K + 1) := by
    intro w hw
    rw [frontier_ball 0 hr0.ne', mem_sphere_zero_iff_norm] at hw
    have hw0 : w ≠ 0 := by rintro rfl; rw [norm_zero] at hw; exact hr0.ne' hw.symm
    rw [show g w = iterDslope f (K + 1) w from rfl, iterDslope_eq hvan' hw0, norm_smul, norm_inv,
      norm_pow, hw, inv_mul_eq_div]
    gcongr
    exact hM w (mem_ball_zero_iff.mpr (hw ▸ hrR))
  have hgz := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hgd hgb
    (by rw [closure_ball 0 hr0.ne']; exact mem_closedBall_zero_iff.mpr hz)
  rcases eq_or_ne z 0 with rfl | hz0
  · have : f 0 = 0 := hvan 0 (Nat.zero_le _)
    rw [this, norm_zero]
    exact mul_nonneg hM0 (pow_nonneg (by positivity) _)
  · have hfz : f z = z ^ (K + 1) • g z := by
      rw [show g z = iterDslope f (K + 1) z from rfl, iterDslope_eq hvan' hz0, smul_smul,
        mul_inv_cancel₀ (pow_ne_zero _ hz0), one_smul]
    rw [hfz, norm_smul, norm_pow, div_pow]
    have hr' : 0 < r ^ (K + 1) := pow_pos hr0 _
    calc ‖z‖ ^ (K + 1) * ‖g z‖ ≤ ‖z‖ ^ (K + 1) * (M / r ^ (K + 1)) := by gcongr
      _ = M * (‖z‖ ^ (K + 1) / r ^ (K + 1)) := by ring

end RoundedClocksExt
