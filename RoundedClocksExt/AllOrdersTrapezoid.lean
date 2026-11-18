/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersCell
public import Mathlib.NumberTheory.ZetaValues

/-!
# The trapezoidal rule for end-flat functions (Euler–Maclaurin; towards samples.tex, Corollary `comm`)

For `f ∈ C^{K+1}([0, 1])` (values in any real Banach space) whose derivatives of order `< K` vanish at
both ends, the Riemann sum `Σ_{j<T} f(j/T)` is within `C/T^K` of `T ∫_0^1 f`
(`norm_sum_sub_integral_le_of_flat`). The proof is the Euler–Maclaurin argument with the Bernoulli
kernels of the cells `[j/T, (j+1)/T]`: `p_k(x) = h^k/k! B_k((x - a)/h)` (`bernKernel`), `p_{k+1}' = p_k`
(`hasDerivAt_bernKernel`), one integration by parts per order (`integral_bernKernel_cell`); the end
terms telescope and vanish by flatness, and the last remainder is `O(h^{K+1})` per unit length.
-/

@[expose] public section

open scoped BigOperators Topology Interval
open Set Real MeasureTheory Filter

noncomputable section

namespace RoundedClocksExt

section Trapezoid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The Bernoulli kernel of the cell `[a, a + h]`: `p_k(x) = h^k/k! B_k((x - a)/h)`. -/
def bernKernel (k : ℕ) (a h x : ℝ) : ℝ := h ^ k / k.factorial * bernoulliFun k ((x - a) / h)

theorem continuous_bernKernel (k : ℕ) (a h : ℝ) : Continuous (bernKernel k a h) := by
  unfold bernKernel
  exact continuous_const.mul ((continuous_bernoulliFun k).comp
    ((continuous_id.sub continuous_const).div_const h))

theorem hasDerivAt_bernKernel (k : ℕ) (a : ℝ) {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    HasDerivAt (bernKernel (k + 1) a h) (bernKernel k a h x) x := by
  have h1 : HasDerivAt (fun x ↦ (x - a) / h) (1 / h) x :=
    ((hasDerivAt_id x).sub_const a).div_const h
  have h3 := ((hasDerivAt_bernoulliFun (k + 1) ((x - a) / h)).comp x h1).const_mul
    (h ^ (k + 1) / ((k + 1).factorial : ℝ))
  unfold bernKernel
  convert h3 using 1
  simp only [Nat.add_sub_cancel]
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem bernKernel_zero (a h x : ℝ) : bernKernel 0 a h x = 1 := by simp [bernKernel]

theorem bernKernel_left (k : ℕ) (a h : ℝ) :
    bernKernel k a h a = h ^ k / k.factorial * bernoulliFun k 0 := by
  simp [bernKernel]

theorem bernKernel_right (k : ℕ) (a : ℝ) {h : ℝ} (hh : h ≠ 0) :
    bernKernel k a h (a + h) = h ^ k / k.factorial * bernoulliFun k 1 := by
  simp [bernKernel, hh]

/-- **One integration by parts on a cell:**
`∫_a^{a+h} p_k g_k = p_{k+1}(a+h) g_k(a+h) - p_{k+1}(a) g_k(a) - ∫_a^{a+h} p_{k+1} g_{k+1}`. -/
theorem integral_bernKernel_cell {g : ℕ → ℝ → E} {a h : ℝ} (hh : 0 < h) {k : ℕ}
    (hc : ContinuousOn (g k) (Icc a (a + h))) (hc' : ContinuousOn (g (k + 1)) (Icc a (a + h)))
    (hd : ∀ x ∈ Ioo a (a + h), HasDerivAt (g k) (g (k + 1) x) x) :
    ∫ x in a..a + h, bernKernel k a h x • g k x =
      bernKernel (k + 1) a h (a + h) • g k (a + h) - bernKernel (k + 1) a h a • g k a -
        ∫ x in a..a + h, bernKernel (k + 1) a h x • g (k + 1) x := by
  have hab : a ≤ a + h := by linarith
  have hint1 : IntervalIntegrable (fun x ↦ bernKernel k a h x • g k x) volume a (a + h) :=
    ((continuous_bernKernel k a h).continuousOn.smul hc).intervalIntegrable_of_Icc hab
  have hint2 : IntervalIntegrable (fun x ↦ bernKernel (k + 1) a h x • g (k + 1) x) volume a
      (a + h) :=
    ((continuous_bernKernel (k + 1) a h).continuousOn.smul hc').intervalIntegrable_of_Icc hab
  have hF : ∀ x ∈ Ioo a (a + h), HasDerivAt (fun x ↦ bernKernel (k + 1) a h x • g k x)
      (bernKernel (k + 1) a h x • g (k + 1) x + bernKernel k a h x • g k x) x := fun x hx ↦
    (hasDerivAt_bernKernel k a hh.ne' x).smul (hd x hx)
  have hftc : (∫ x in a..a + h, bernKernel (k + 1) a h x • g (k + 1) x) +
      (∫ x in a..a + h, bernKernel k a h x • g k x) =
      bernKernel (k + 1) a h (a + h) • g k (a + h) - bernKernel (k + 1) a h a • g k a := by
    rw [← intervalIntegral.integral_add hint2 hint1]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      ((continuous_bernKernel (k + 1) a h).continuousOn.smul hc) hF (hint2.add hint1)
  rw [← hftc]
  abel

/-- The `k`-th remainder summed over the `T` cells `[j/T, j/T + 1/T]`. -/
def cellRem (g : ℕ → ℝ → E) (T k : ℕ) : E :=
  ∑ j ∈ Finset.range T,
    ∫ x in ((j : ℝ) / T)..((j : ℝ) / T + 1 / T), bernKernel k ((j : ℝ) / T) (1 / T) x • g k x

theorem cell_subset {T j : ℕ} (hT : 0 < T) (hj : j < T) :
    Icc ((j : ℝ) / T) ((j : ℝ) / T + 1 / T) ⊆ Icc 0 1 := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hjr : (j : ℝ) + 1 ≤ T := by exact_mod_cast hj
  intro x hx
  refine ⟨le_trans (by positivity) hx.1, hx.2.trans ?_⟩
  rw [div_add_div_same, div_le_one hTr]; exact hjr

theorem cell_subset_Ioo {T j : ℕ} (hT : 0 < T) (hj : j < T) :
    Ioo ((j : ℝ) / T) ((j : ℝ) / T + 1 / T) ⊆ Ioo 0 1 := by
  intro x hx
  have h := cell_subset hT hj (Ioo_subset_Icc_self hx)
  refine ⟨lt_of_le_of_lt (by positivity) hx.1, lt_of_lt_of_le hx.2 ?_⟩
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hjr : (j : ℝ) + 1 ≤ T := by exact_mod_cast hj
  rw [div_add_div_same, div_le_one hTr]; exact hjr

theorem cell_right (T j : ℕ) : (j : ℝ) / T + 1 / T = ((j + 1 : ℕ) : ℝ) / T := by
  push_cast; ring

variable {g : ℕ → ℝ → E} {K : ℕ}

/-- One order of the Euler–Maclaurin recursion, summed over the cells (`k ≥ 1`):
`R_k = h^{k+1}/(k+1)! B_{k+1}(0) (g_k(1) - g_k(0)) - R_{k+1}`. -/
theorem cellRem_succ {T : ℕ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k)
    (hc : ContinuousOn (g k) (Icc 0 1)) (hc' : ContinuousOn (g (k + 1)) (Icc 0 1))
    (hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (g k) (g (k + 1) x) x) :
    cellRem g T k = ((1 / (T : ℝ)) ^ (k + 1) / (k + 1).factorial * bernoulliFun (k + 1) 0) •
      (g k 1 - g k 0) - cellRem g T (k + 1) := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hh : (0 : ℝ) < 1 / T := by positivity
  set c : ℝ := (1 / (T : ℝ)) ^ (k + 1) / (k + 1).factorial * bernoulliFun (k + 1) 0 with hcdef
  have hcell : ∀ j ∈ Finset.range T,
      (∫ x in ((j : ℝ) / T)..((j : ℝ) / T + 1 / T), bernKernel k ((j : ℝ) / T) (1 / T) x • g k x) =
        (c • g k (((j + 1 : ℕ) : ℝ) / T) - c • g k ((j : ℝ) / T)) -
        ∫ x in ((j : ℝ) / T)..((j : ℝ) / T + 1 / T),
          bernKernel (k + 1) ((j : ℝ) / T) (1 / T) x • g (k + 1) x := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [integral_bernKernel_cell hh (hc.mono (cell_subset hT hj')) (hc'.mono (cell_subset hT hj'))
      (fun x hx ↦ hd x (cell_subset_Ioo hT hj' hx)), bernKernel_right _ _ hh.ne', bernKernel_left,
      bernoulliFun_endpoints_eq_of_ne_one (show k + 1 ≠ 1 by omega), cell_right]
  rw [cellRem, Finset.sum_congr rfl hcell, Finset.sum_sub_distrib]
  congr 1
  simp_rw [← smul_sub]
  rw [← Finset.smul_sum, Finset.sum_range_sub (fun j : ℕ ↦ g k ((j : ℝ) / T))]
  simp only [Nat.cast_zero, zero_div, div_self hTr.ne']

/-- The base step: `∫_0^1 g₀ = Σ_j (h/2)(g₀(a_{j+1}) + g₀(a_j)) - R₁`, `h = 1/T`, `a_j = j/T`. -/
theorem integral_eq_trapezoid_sub_cellRem {T : ℕ} (hT : 0 < T)
    (hc : ContinuousOn (g 0) (Icc 0 1)) (hc' : ContinuousOn (g 1) (Icc 0 1))
    (hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (g 0) (g 1 x) x) :
    ∫ x in (0 : ℝ)..1, g 0 x = (∑ j ∈ Finset.range T,
      ((1 / (2 * (T : ℝ))) • g 0 (((j + 1 : ℕ) : ℝ) / T) + (1 / (2 * (T : ℝ))) • g 0 ((j : ℝ) / T))) -
      cellRem g T 1 := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hh : (0 : ℝ) < 1 / T := by positivity
  have hcell : ∀ j ∈ Finset.range T,
      (∫ x in ((j : ℝ) / T)..(((j + 1 : ℕ) : ℝ) / T), g 0 x) =
        ((1 / (2 * (T : ℝ))) • g 0 (((j + 1 : ℕ) : ℝ) / T) + (1 / (2 * (T : ℝ))) • g 0 ((j : ℝ) / T)) -
        ∫ x in ((j : ℝ) / T)..((j : ℝ) / T + 1 / T),
          bernKernel 1 ((j : ℝ) / T) (1 / T) x • g 1 x := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have h := integral_bernKernel_cell (g := g) (k := 0) hh (hc.mono (cell_subset hT hj'))
      (hc'.mono (cell_subset hT hj')) (fun x hx ↦ hd x (cell_subset_Ioo hT hj' hx))
    simp only [bernKernel_zero, one_smul, zero_add] at h
    rw [← cell_right, h, bernKernel_right _ _ hh.ne', bernKernel_left]
    simp only [bernoulliFun_one]
    congr 1
    rw [sub_eq_add_neg, ← neg_smul]
    congr 2 <;> field_simp <;> ring
  have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := g 0)
    (a := fun j : ℕ ↦ (j : ℝ) / T) (n := T) (fun j hj ↦ by
      have hcj := hc.mono (cell_subset hT hj)
      rw [cell_right] at hcj
      exact hcj.intervalIntegrable_of_Icc (by
        rw [div_le_div_iff_of_pos_right hTr]; push_cast; linarith))
  simp only [Nat.cast_zero, zero_div, div_self hTr.ne'] at hadj
  rw [← hadj, Finset.sum_congr rfl hcell, Finset.sum_sub_distrib, cellRem]

omit [CompleteSpace E] in
/-- The last remainder is `O(h^k)`: `‖R_k‖ ≤ h^k/k! · max|B_k| · max‖g_k‖`. -/
theorem norm_cellRem_le {T : ℕ} (hT : 0 < T) {k : ℕ} {Bm M : ℝ}
    (hB : ∀ y ∈ Icc (0 : ℝ) 1, |bernoulliFun k y| ≤ Bm) (hM : ∀ x ∈ Icc (0 : ℝ) 1, ‖g k x‖ ≤ M) :
    ‖cellRem g T k‖ ≤ (1 / (T : ℝ)) ^ k / k.factorial * Bm * M := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hh : (0 : ℝ) < 1 / T := by positivity
  have hB0 : 0 ≤ Bm := (abs_nonneg _).trans (hB 0 (by norm_num))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by norm_num))
  set C' : ℝ := (1 / (T : ℝ)) ^ k / k.factorial * Bm * M with hC'
  have hcell : ∀ j ∈ Finset.range T,
      ‖∫ x in ((j : ℝ) / T)..((j : ℝ) / T + 1 / T), bernKernel k ((j : ℝ) / T) (1 / T) x • g k x‖ ≤
        C' * (1 / T) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (j : ℝ) / T)
      (b := (j : ℝ) / T + 1 / T) (C := C')
      (f := fun x ↦ bernKernel k ((j : ℝ) / T) (1 / T) x • g k x) fun x hx ↦ by
        rw [uIoc_of_le (by linarith)] at hx
        have hxI : x ∈ Icc (0 : ℝ) 1 := cell_subset hT hj' (Ioc_subset_Icc_self hx)
        have hy : (x - (j : ℝ) / T) / (1 / T) ∈ Icc (0 : ℝ) 1 := by
          constructor
          · exact div_nonneg (by linarith [hx.1]) hh.le
          · rw [div_le_one hh]; linarith [hx.2]
        rw [norm_smul, Real.norm_eq_abs, bernKernel, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / (T : ℝ)) ^ k / k.factorial)]
        calc (1 / (T : ℝ)) ^ k / k.factorial * |bernoulliFun k ((x - (j : ℝ) / T) / (1 / T))| *
              ‖g k x‖ ≤ (1 / (T : ℝ)) ^ k / k.factorial * Bm * M := by
              gcongr
              · exact hB _ hy
              · exact hM x hxI
          _ = C' := rfl
    refine this.trans (le_of_eq ?_)
    rw [show (j : ℝ) / T + 1 / T - (j : ℝ) / T = 1 / T by ring, abs_of_pos hh]
  rw [cellRem]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hcell).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

/-- **The trapezoidal rule for end-flat functions.** If `f ∈ C^{K+1}([0, 1])`, `K ≥ 1`, and
`f^{(i)}(0) = f^{(i)}(1) = 0` for `i < K` (derivatives within `[0, 1]`), then
`‖Σ_{j<T} f(j/T) - T ∫_0^1 f‖ ≤ C/T^K` for every `T ≥ 1` (Euler–Maclaurin). -/
theorem norm_sum_sub_integral_le_of_flat {f : ℝ → E} {K : ℕ} (hK : 1 ≤ K)
    (hf : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) f (Icc 0 1))
    (hflat : ∀ i < K, iteratedDerivWithin i f (Icc 0 1) 0 = 0 ∧
      iteratedDerivWithin i f (Icc 0 1) 1 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 0 < T →
      ‖∑ j ∈ Finset.range T, f ((j : ℝ) / T) - (T : ℝ) • ∫ x in (0 : ℝ)..1, f x‖ ≤ C / T ^ K := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  set g : ℕ → ℝ → E := fun k ↦ iteratedDerivWithin k f (Icc 0 1) with hg
  have hg0 : g 0 = f := by simp [hg]
  have hcont : ∀ k ≤ K + 1, ContinuousOn (g k) (Icc 0 1) := fun k hk ↦
    hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hk) hD
  have hder : ∀ k ≤ K, ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (g k) (g (k + 1) x) x := by
    intro k hk x hx
    have hdiff := hf.differentiableOn_iteratedDerivWithin (m := k) (by exact_mod_cast (show k < K + 1 by omega)) hD
    have h := ((hdiff x (Ioo_subset_Icc_self hx)).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)
    rw [hg]
    simp only
    rw [iteratedDerivWithin_succ]
    exact h
  obtain ⟨Bm, hBm⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_bernoulliFun (K + 1)).continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont (K + 1) le_rfl)
  have hB0 : 0 ≤ Bm := (norm_nonneg _).trans (hBm 0 (by norm_num))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by norm_num))
  set X : ℝ := |bernoulliFun (K + 1) 0| * ‖g K 1 - g K 0‖ + Bm * M with hX
  refine ⟨X / (K + 1).factorial, by positivity, fun T hT ↦ ?_⟩
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  -- the remainders of order `1 .. K` have equal norms
  have heq : ∀ k, 1 ≤ k → k ≤ K → ‖cellRem g T 1‖ = ‖cellRem g T k‖ := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _ hk
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rfl
      · rw [ih hk0 (by omega)]
        have h := cellRem_succ (g := g) hT hk0 (hcont k (by omega)) (hcont (k + 1) (by omega))
          (hder k (by omega))
        have hk0' : g k 0 = 0 := (hflat k (by omega)).1
        have hk1' : g k 1 = 0 := (hflat k (by omega)).2
        rw [hk0', hk1', sub_self, smul_zero, zero_sub] at h
        rw [h, norm_neg]
  have hlast := cellRem_succ (g := g) hT hK (hcont K (by omega)) (hcont (K + 1) le_rfl)
    (hder K le_rfl)
  have hR := norm_cellRem_le (g := g) hT (k := K + 1) (Bm := Bm) (M := M)
    (fun y hy ↦ by rw [← Real.norm_eq_abs]; exact hBm y hy) hM
  have hRK : ‖cellRem g T K‖ ≤ (1 / (T : ℝ)) ^ (K + 1) / (K + 1).factorial * X := by
    rw [hlast]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity :
      (0 : ℝ) ≤ (1 / (T : ℝ)) ^ (K + 1) / (K + 1).factorial)]
    have : (1 / (T : ℝ)) ^ (K + 1) / (K + 1).factorial * X =
        (1 / (T : ℝ)) ^ (K + 1) / (K + 1).factorial * |bernoulliFun (K + 1) 0| * ‖g K 1 - g K 0‖ +
          (1 / (T : ℝ)) ^ (K + 1) / (K + 1).factorial * Bm * M := by rw [hX]; ring
    rw [this]
    exact add_le_add le_rfl hR
  -- the base step
  have hbase := integral_eq_trapezoid_sub_cellRem (g := g) hT (hcont 0 (by omega))
    (hcont 1 (by omega)) (hder 0 (by omega))
  have hf0 : g 0 0 = 0 := (hflat 0 hK).1
  have hf1 : g 0 1 = 0 := (hflat 0 hK).2
  have hshift : ∑ j ∈ Finset.range T, g 0 (((j + 1 : ℕ) : ℝ) / T) =
      ∑ j ∈ Finset.range T, g 0 ((j : ℝ) / T) := by
    have h1 := Finset.sum_range_succ (fun j : ℕ ↦ g 0 ((j : ℝ) / T)) T
    have h2 := Finset.sum_range_succ' (fun j : ℕ ↦ g 0 ((j : ℝ) / T)) T
    simp only [Nat.cast_zero, zero_div, div_self hTr.ne', hf0, hf1, add_zero] at h1 h2
    rw [← h2, h1]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hshift, ← add_smul] at hbase
  have hhalf : 1 / (2 * (T : ℝ)) + 1 / (2 * (T : ℝ)) = 1 / T := by field_simp; ring
  rw [hhalf] at hbase
  rw [hg0] at hbase
  have hkey : ∑ j ∈ Finset.range T, f ((j : ℝ) / T) - (T : ℝ) • ∫ x in (0 : ℝ)..1, f x =
      (T : ℝ) • cellRem g T 1 := by
    rw [hbase, smul_sub, smul_smul, mul_one_div_cancel hTr.ne', one_smul]
    abel
  rw [hkey, norm_smul, Real.norm_eq_abs, abs_of_pos hTr, heq K hK le_rfl]
  calc (T : ℝ) * ‖cellRem g T K‖ ≤ (T : ℝ) * ((1 / (T : ℝ)) ^ (K + 1) / (K + 1).factorial * X) :=
        mul_le_mul_of_nonneg_left hRK hTr.le
    _ = X / (K + 1).factorial / T ^ K := by
        rw [one_div_pow, pow_succ]
        field_simp

end Trapezoid

end RoundedClocksExt
