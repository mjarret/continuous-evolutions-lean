/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import Killing.Window

/-!
# Gauge-free leakage

Every bound here is invariant under `A ↦ A + c` and under a change of comparison phase: it is stated through
differences of eigenvalues of `A` (the roots of `ad_A`, i.e. transition distances), transition elements, and the
phase-free overlap `|⟨x, y⟩|`. No ground energy and no absolute energy enters.

* `survival_le`: `1 − |⟨v, e^{-iTA} v⟩|² ≤ |T| · g_v`, where
  `g_v = Σ_{p,q} w_p w_q |λ_p − λ_q| = ⟨P_v, |ad_A| P_v⟩_HS` (`mtd`) is the mean transition distance of `v`.
  Exact form: `survival_sum_eq`.
* `survival_le_sq`: `1 − |⟨v, e^{-iTA} v⟩|² ≤ T² ‖(A − E) v‖²`, `E = ⟨v, A v⟩`. For a Dirichlet eigenvector,
  `(A − μ) u = Δ u`: one transition.
* `cut_le`: the mass outside any projection `P` containing `u` is at most `1 − |⟨u, x⟩|²`.
* `mtd_le`: `g_v ≤ 2(E − λ₀)`, so the gauge-free rate is never worse than the earlier bounds.
* `cluster_le`: on a spectral cluster `[a, b]` of `A`, the transition element of `(A − (a+b)/2)` is at most
  `(b − a)/2` times the weight of `v` in the cluster: half the width of the cluster, a transition distance.
* `overlap_duhamel_gauge_le`: the Duhamel split for the phase-free overlap `1 − |⟨U v, V v⟩|²`, with an arbitrary
  real gauge `c(t)` subtracted from `K − G`.
-/

@[expose] public section

open Matrix Complex

noncomputable section

namespace Killing

/-! ### Scalar cores -/

/-- `‖e^{-iTa} − e^{-iTb}‖ = ‖e^{-iT(a−b)} − 1‖`. -/
theorem norm_exp_sub_exp (T a b : ℝ) :
    ‖Complex.exp (-(T : ℂ) * I * a) - Complex.exp (-(T : ℂ) * I * b)‖ =
      ‖Complex.exp (-(T : ℂ) * I * ((a - b : ℝ) : ℂ)) - 1‖ := by
  have h : Complex.exp (-(T : ℂ) * I * a) - Complex.exp (-(T : ℂ) * I * b) =
      Complex.exp (-(T : ℂ) * I * b) * (Complex.exp (-(T : ℂ) * I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [h, norm_mul, Complex.norm_exp]
  simp

/-- **Survival in pair form.** Weights summing to one, unimodular `z`:
`2(1 − |Σ w_p z_p|²) = Σ_{p,q} w_p w_q |z_p − z_q|²`. -/
theorem survival_sum_eq {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw1 : ∑ p, w p = 1) (z : ι → ℂ)
    (hz : ∀ p, ‖z p‖ = 1) :
    2 * (1 - ‖∑ p, (w p : ℂ) * z p‖ ^ 2) = ∑ p, ∑ q, w p * w q * ‖z p - z q‖ ^ 2 := by
  have e : ∀ x : ℂ, ‖x‖ ^ 2 = (x * (starRingEnd ℂ) x).re := fun x ↦ by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  set X : ι → ι → ℝ := fun p q ↦ (z p * (starRingEnd ℂ) (z q)).re
  have hS : ‖∑ p, (w p : ℂ) * z p‖ ^ 2 = ∑ p, ∑ q, w p * w q * X p q := by
    rw [e, map_sum, Finset.sum_mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal,
      show (w p : ℂ) * z p * ((w q : ℂ) * (starRingEnd ℂ) (z q)) =
        ((w p * w q : ℝ) : ℂ) * (z p * (starRingEnd ℂ) (z q)) by push_cast; ring,
      Complex.re_ofReal_mul]
  have hd : ∀ p q, ‖z p - z q‖ ^ 2 = 2 - 2 * X p q := fun p q ↦ by
    rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm, ← Complex.sq_norm, hz, hz]; ring
  have h1 : ∑ p, ∑ q, w p * w q = 1 := by rw [← Finset.sum_mul_sum, hw1, one_mul]
  have h2 : ∀ p q, w p * w q * (2 - 2 * X p q) = 2 * (w p * w q) - 2 * (w p * w q * X p q) :=
    fun _ _ ↦ by ring
  rw [hS]
  simp only [hd, h2, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, hw1, mul_one]
  ring

/-- `Σ_{p,q} w_p w_q (λ_p − λ_q)² = 2 Σ_p w_p (λ_p − E)²`. -/
theorem sum_sum_sq_sub {ι : Type*} [Fintype ι] (w lam : ι → ℝ) (hw1 : ∑ p, w p = 1) {E : ℝ}
    (hE : ∑ p, w p * lam p = E) :
    ∑ p, ∑ q, w p * w q * (lam p - lam q) ^ 2 = 2 * ∑ p, w p * (lam p - E) ^ 2 := by
  have hd : ∑ p, w p * (lam p - E) = 0 := by rw [sum_dev w lam hw1 hE]; ring
  have e1 : ∑ p, ∑ q, w q * (w p * (lam p - E) ^ 2) = ∑ p, w p * (lam p - E) ^ 2 :=
    Finset.sum_congr rfl fun p _ ↦ by rw [← Finset.sum_mul, hw1, one_mul]
  have e2 : ∑ p, ∑ q, w p * (w q * (lam q - E) ^ 2) = ∑ q, w q * (lam q - E) ^ 2 := by
    rw [← Finset.sum_mul_sum, hw1, one_mul]
  have e3 : ∑ p, ∑ q, 2 * ((w p * (lam p - E)) * (w q * (lam q - E))) = 0 := by
    have : ∀ p, ∑ q, 2 * ((w p * (lam p - E)) * (w q * (lam q - E))) =
        2 * (w p * (lam p - E)) * ∑ q, w q * (lam q - E) := fun p ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
    simp only [this, hd, mul_zero, Finset.sum_const_zero]
  calc ∑ p, ∑ q, w p * w q * (lam p - lam q) ^ 2 =
        ∑ p, ∑ q, (w q * (w p * (lam p - E) ^ 2) + w p * (w q * (lam q - E) ^ 2) -
          2 * ((w p * (lam p - E)) * (w q * (lam q - E)))) :=
        Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [e1, e2, e3]; ring

/-- **Scalar survival bounds.** `1 − |Σ w_p e^{-iTλ_p}|²` is at most `|T| Σ_{p,q} w_p w_q |λ_p − λ_q|` and at most
`T² Σ w_p (λ_p − E)²`. Only differences of the `λ_p` enter. -/
theorem survival_sum_le {ι : Type*} [Fintype ι] (w lam : ι → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hw1 : ∑ p, w p = 1) (T : ℝ) :
    1 - ‖∑ p, (w p : ℂ) * Complex.exp (-(T : ℂ) * I * lam p)‖ ^ 2 ≤
        |T| * ∑ p, ∑ q, w p * w q * |lam p - lam q| ∧
      ∀ {E : ℝ}, ∑ p, w p * lam p = E →
        1 - ‖∑ p, (w p : ℂ) * Complex.exp (-(T : ℂ) * I * lam p)‖ ^ 2 ≤ T ^ 2 * ∑ p, w p * (lam p - E) ^ 2 := by
  have h := survival_sum_eq w hw1 (fun p ↦ Complex.exp (-(T : ℂ) * I * lam p))
    (fun p ↦ by simp [Complex.norm_exp])
  simp only [norm_exp_sub_exp] at h
  constructor
  · have hpt : ∀ p q, w p * w q * ‖Complex.exp (-(T : ℂ) * I * ((lam p - lam q : ℝ) : ℂ)) - 1‖ ^ 2 ≤
        2 * (|T| * (w p * w q * |lam p - lam q|)) := fun p q ↦ by
      have hw2 : 0 ≤ w p * w q := mul_nonneg (hw p) (hw q)
      calc _ ≤ w p * w q * (2 * |T * (lam p - lam q)|) :=
            mul_le_mul_of_nonneg_left (norm_exp_sub_one_sq_le_abs T _) hw2
        _ = _ := by rw [abs_mul]; ring
    have hs := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦
      Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) ↦ hpt p q
    simp only [← Finset.mul_sum] at hs
    linarith
  · intro E hE
    have hpt : ∀ p q, w p * w q * ‖Complex.exp (-(T : ℂ) * I * ((lam p - lam q : ℝ) : ℂ)) - 1‖ ^ 2 ≤
        T ^ 2 * (w p * w q * (lam p - lam q) ^ 2) := fun p q ↦ by
      have hw2 : 0 ≤ w p * w q := mul_nonneg (hw p) (hw q)
      calc _ ≤ w p * w q * (T ^ 2 * (lam p - lam q) ^ 2) :=
            mul_le_mul_of_nonneg_left (norm_exp_sub_one_sq_le T _).1 hw2
        _ = _ := by ring
    have hs := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦
      Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) ↦ hpt p q
    simp only [← Finset.mul_sum] at hs
    rw [sum_sum_sq_sub w lam hw1 hE] at hs
    linarith

/-! ### Matrix statements -/

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem exp_smul_eq {A : Matrix n n ℂ} (hA : A.IsHermitian) (z : ℂ) :
    NormedSpace.exp (z • A) = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun p ↦ Complex.exp (z * hA.eigenvalues p)) * star (hA.eigenvectorUnitary : Matrix n n ℂ) := by
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)
  have hU1 : star U * U = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  have hU2 : U * star U = 1 := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
  let u : (Matrix n n ℂ)ˣ := ⟨U, star U, hU2, hU1⟩
  have h : z • A = (u : Matrix n n ℂ) * (z • diagonal (fun p ↦ (hA.eigenvalues p : ℂ))) *
      ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
    conv_lhs => rw [spec_eq hA]
    simp only [mul_smul_comm, smul_mul_assoc]; rfl
  have hd : NormedSpace.exp (z • fun p ↦ (hA.eigenvalues p : ℂ)) =
      fun p ↦ Complex.exp (z * hA.eigenvalues p) := by
    funext p
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Pi.smul_apply, smul_eq_mul]
  rw [h, Matrix.exp_units_conj, ← Matrix.diagonal_smul, Matrix.exp_diagonal, hd]
  rfl

/-- The survival amplitude in eigen-coordinates: `⟨v, e^{-iTA} v⟩ = Σ_p w_p e^{-iTλ_p}`. -/
theorem dot_exp_eq {A : Matrix n n ℂ} (hA : A.IsHermitian) (v : n → ℂ) (T : ℝ) :
    star v ⬝ᵥ NormedSpace.exp ((-(T : ℂ) * I) • A) *ᵥ v =
      ∑ p, ((‖eigc hA v p‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(T : ℂ) * I * hA.eigenvalues p) := by
  rw [exp_smul_eq hA, dot_conj_diag]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [show star (eigc hA v p) * Complex.exp (-(T : ℂ) * I * hA.eigenvalues p) * eigc hA v p =
      Complex.exp (-(T : ℂ) * I * hA.eigenvalues p) * (star (eigc hA v p) * eigc hA v p) by ring,
    RCLike.star_def, Complex.conj_mul']
  push_cast; ring

/-- The **mean transition distance** of `v`: `g_v = Σ_{p,q} w_p w_q |λ_p − λ_q| = ⟨P_v, |ad_A| P_v⟩_HS`,
`w_p = |⟨φ_p, v⟩|²`. Invariant under `A ↦ A + c`. -/
def mtd {A : Matrix n n ℂ} (hA : A.IsHermitian) (v : n → ℂ) : ℝ :=
  ∑ p, ∑ q, ‖eigc hA v p‖ ^ 2 * ‖eigc hA v q‖ ^ 2 * |hA.eigenvalues p - hA.eigenvalues q|

/-- **Gauge-free speed limit.** `1 − |⟨v, e^{-iTA} v⟩|² ≤ |T| g_v`. -/
theorem survival_le {A : Matrix n n ℂ} (hA : A.IsHermitian) {v : n → ℂ} (hv : ∑ i, ‖v i‖ ^ 2 = 1) (T : ℝ) :
    1 - ‖star v ⬝ᵥ NormedSpace.exp ((-(T : ℂ) * I) • A) *ᵥ v‖ ^ 2 ≤ |T| * mtd hA v := by
  rw [dot_exp_eq]
  exact (survival_sum_le _ _ (fun p ↦ sq_nonneg _) ((sum_eigc hA v).trans hv) T).1

/-- **One transition.** `1 − |⟨v, e^{-iTA} v⟩|² ≤ T² ‖(A − E) v‖²`, `E = ⟨v, A v⟩`. -/
theorem survival_le_sq {A : Matrix n n ℂ} (hA : A.IsHermitian) {v : n → ℂ} (hv : ∑ i, ‖v i‖ ^ 2 = 1)
    {E : ℝ} (hE : star v ⬝ᵥ A *ᵥ v = (E : ℂ)) (T : ℝ) :
    1 - ‖star v ⬝ᵥ NormedSpace.exp ((-(T : ℂ) * I) • A) *ᵥ v‖ ^ 2 ≤
      T ^ 2 * ∑ i, ‖((A - (E : ℂ) • 1) *ᵥ v) i‖ ^ 2 := by
  obtain ⟨hw1, hE'⟩ := weights hA hv hE
  rw [dot_exp_eq, sub_smul_eq hA, norm_conj_diag]
  have h : ∀ p, ‖eigc hA v p‖ ^ 2 * ‖((hA.eigenvalues p : ℂ) - (E : ℂ))‖ ^ 2 =
      ‖eigc hA v p‖ ^ 2 * (hA.eigenvalues p - E) ^ 2 := fun p ↦ by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [h]
  exact (survival_sum_le _ _ (fun p ↦ sq_nonneg _) hw1 T).2 hE'

/-- **The rate never exceeds the gauge-dependent one.** With spectrum `≥ λ₀`: `g_v ≤ 2(E − λ₀)`. -/
theorem mtd_le {A : Matrix n n ℂ} (hA : A.IsHermitian) {v : n → ℂ} (hv : ∑ i, ‖v i‖ ^ 2 = 1) {E l₀ : ℝ}
    (hE : star v ⬝ᵥ A *ᵥ v = (E : ℂ)) (hlow : ∀ p, l₀ ≤ hA.eigenvalues p) :
    mtd hA v ≤ 2 * (E - l₀) := by
  obtain ⟨hw1, hE'⟩ := weights hA hv hE
  have hdev := sum_dev _ _ hw1 (l₀ := l₀) hE'
  set w := fun p ↦ ‖eigc hA v p‖ ^ 2
  have hpt : ∀ p q, w p * w q * |hA.eigenvalues p - hA.eigenvalues q| ≤
      w q * (w p * (hA.eigenvalues p - l₀)) + w p * (w q * (hA.eigenvalues q - l₀)) := fun p q ↦ by
    have h1 := hlow p
    have h2 := hlow q
    have : |hA.eigenvalues p - hA.eigenvalues q| ≤ (hA.eigenvalues p - l₀) + (hA.eigenvalues q - l₀) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hw2 : 0 ≤ w p * w q := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left this hw2]
  calc mtd hA v ≤ ∑ p, ∑ q, (w q * (w p * (hA.eigenvalues p - l₀)) +
        w p * (w q * (hA.eigenvalues q - l₀))) :=
        Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ hpt p q
    _ = 2 * (E - l₀) := by
        simp only [Finset.sum_add_distrib]
        rw [Finset.sum_congr rfl fun p _ ↦ by rw [← Finset.sum_mul, hw1, one_mul], ← Finset.sum_mul_sum, hw1,
          one_mul, hdev]
        ring

/-- **Mass across a cut.** `P` a Hermitian projection with `P u = u`, `u, x` unit vectors:
`‖(1 − P) x‖² ≤ 1 − |⟨u, x⟩|²`. -/
theorem cut_le {P : Matrix n n ℂ} (hP : P.IsHermitian) (hPP : P * P = P) {u x : n → ℂ}
    (hu : ∑ i, ‖u i‖ ^ 2 = 1) (hPu : P *ᵥ u = u) (hx : ∑ i, ‖x i‖ ^ 2 = 1) :
    ∑ i, ‖((1 - P) *ᵥ x) i‖ ^ 2 ≤ 1 - ‖star u ⬝ᵥ x‖ ^ 2 := by
  have hadj : ∀ (M : Matrix n n ℂ) (a b : n → ℂ), star (M *ᵥ a) ⬝ᵥ b = star a ⬝ᵥ (Mᴴ *ᵥ b) :=
    fun M a b ↦ by rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
  set y := P *ᵥ x
  set z := (1 - P) *ᵥ x
  have hxyz : x = y + z := by simp only [y, z, Matrix.sub_mulVec, Matrix.one_mulVec]; abel
  have hyz : star y ⬝ᵥ z = 0 := by
    rw [hadj, hP.eq, Matrix.mulVec_mulVec, mul_sub, mul_one, hPP, sub_self, Matrix.zero_mulVec, dotProduct_zero]
  have hzy : star z ⬝ᵥ y = 0 := by
    rw [hadj, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.eq, Matrix.mulVec_mulVec, sub_mul, one_mul,
      hPP, sub_self, Matrix.zero_mulVec, dotProduct_zero]
  have hnorm : (∑ i, ‖x i‖ ^ 2) = (∑ i, ‖y i‖ ^ 2) + (∑ i, ‖z i‖ ^ 2) := by
    have h : star x ⬝ᵥ x = star y ⬝ᵥ y + star z ⬝ᵥ z := by
      conv_lhs => rw [hxyz]
      simp only [star_add, add_dotProduct, dotProduct_add, hyz, hzy]; ring
    rw [star_dotProduct_self, star_dotProduct_self, star_dotProduct_self] at h
    exact_mod_cast h
  have hux : star u ⬝ᵥ x = star u ⬝ᵥ y := by
    calc star u ⬝ᵥ x = star (P *ᵥ u) ⬝ᵥ x := by rw [hPu]
      _ = star u ⬝ᵥ y := by rw [hadj, hP.eq]
  have hcs : ‖star u ⬝ᵥ y‖ ^ 2 ≤ ∑ i, ‖y i‖ ^ 2 := by
    have h := norm_sum_sq_le (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) u y
    simp only [Complex.ofReal_one, mul_one, one_mul, hu] at h
    simpa [dotProduct] using h
  rw [hux]
  linarith

/-- **Half the width of a cluster.** For `x` supported on eigenvalues in `[a, b]`:
`|⟨x, (A − (a+b)/2) v⟩|² ≤ ‖x‖² · w_{[a,b]}(v) · ((b − a)/2)²`, with `w_{[a,b]}(v)` the weight of `v` on the cluster.
Only the width `b − a` (a transition distance) and the gauge-free midpoint shift enter. -/
theorem cluster_le {A : Matrix n n ℂ} (hA : A.IsHermitian) (v : n → ℂ) {a b : ℝ} {x : n → ℂ}
    (hx : ∀ p, hA.eigenvalues p ∉ Set.Icc a b → eigc hA x p = 0) :
    ‖star x ⬝ᵥ (A - (((a + b) / 2 : ℝ) : ℂ) • 1) *ᵥ v‖ ^ 2 ≤
      (∑ i, ‖x i‖ ^ 2) * ((∑ p ∈ Finset.univ.filter (fun p ↦ hA.eigenvalues p ∈ Set.Icc a b),
        ‖eigc hA v p‖ ^ 2) * ((b - a) / 2) ^ 2) := by
  set m : ℝ := (a + b) / 2
  set y := (A - (m : ℂ) • 1) *ᵥ v
  set k : n → ℝ := fun p ↦ if hA.eigenvalues p ∈ Set.Icc a b then 1 else 0
  have hk0 : ∀ p, 0 ≤ k p := fun p ↦ by simp only [k]; split_ifs <;> norm_num
  have hsum : star x ⬝ᵥ y = ∑ p, star (eigc hA x p) * (k p : ℂ) * eigc hA y p := by
    rw [dot_eigc hA]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [k]
    split_ifs with h
    · simp
    · rw [hx p h]; simp
  have h1 : ∑ p, k p * ‖eigc hA x p‖ ^ 2 ≤ ∑ i, ‖x i‖ ^ 2 := by
    rw [← sum_eigc hA x]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    simp only [k]
    split_ifs
    · simp
    · simp only [zero_mul]; positivity
  have h2 : ∑ p, k p * ‖eigc hA y p‖ ^ 2 ≤
      (∑ p ∈ Finset.univ.filter (fun p ↦ hA.eigenvalues p ∈ Set.Icc a b), ‖eigc hA v p‖ ^ 2) *
        ((b - a) / 2) ^ 2 := by
    rw [Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    simp only [k, y]
    split_ifs with h
    · rw [eigc_sub_smul, norm_mul, mul_pow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        one_mul, mul_comm]
      have hp : (hA.eigenvalues p - m) ^ 2 ≤ ((b - a) / 2) ^ 2 := by
        obtain ⟨h1, h2⟩ := h
        exact sq_le_sq' (by simp only [m]; linarith) (by simp only [m]; linarith)
      exact mul_le_mul_of_nonneg_left hp (sq_nonneg _)
    · simp
  have h0 : 0 ≤ ∑ p, k p * ‖eigc hA y p‖ ^ 2 :=
    Finset.sum_nonneg fun p _ ↦ mul_nonneg (hk0 p) (sq_nonneg _)
  rw [hsum]
  refine (norm_sum_sq_le k hk0 _ _).trans ?_
  calc _ ≤ (∑ i, ‖x i‖ ^ 2) * ∑ p, k p * ‖eigc hA y p‖ ^ 2 := mul_le_mul_of_nonneg_right h1 h0
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

/-! ### Phase-free Duhamel -/

section Gauge

open scoped Matrix.Norms.L2Operator
open Set MeasureTheory UnitaryProducts.Paper

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **Phase-free overlap–Duhamel with a gauge.** As `overlap_duhamel_split_le`, for the phase-free leakage
`1 − |⟨U(b) v, V(b) v⟩|²`, and with an arbitrary continuous real gauge `c(t)` subtracted from `K − G`
(`C` an antiderivative of `c`, `C(a) = 0`). -/
theorem overlap_duhamel_gauge_le {a b : ℝ} (hab : a ≤ b) {K G U V Q Qd : ℝ → 𝕄} {C c : ℝ → ℝ}
    (hKr : IsRegulated K a b) (hGr : IsRegulated G a b)
    (hU : IsEvolution K U a b) (hV : IsEvolution G V a b)
    (hQc : ContinuousOn Q (Icc a b)) (hQd : ∀ t ∈ Ioo a b, HasDerivAt Q (Qd t) t)
    (hQdi : IntervalIntegrable Qd volume a b) (hKQ : ∀ t ∈ Ioo a b, K t * Q t = Q t * K t)
    (hcc : ContinuousOn c (Icc a b)) (hC : ∀ t ∈ Icc a b, HasDerivWithinAt C (c t) (Icc a b) t)
    (hCa : C a = 0) {v : Fin d → ℂ} (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    1 - ‖star (U b *ᵥ v) ⬝ᵥ (V b *ᵥ v)‖ ^ 2 ≤
      2 * ((∫ t in a..b, ‖star (U t *ᵥ v) ⬝ᵥ ((1 - Q t) * (K t - G t - (c t : ℂ) • 1)) *ᵥ (V t *ᵥ v)‖) +
        (∫ t in a..b, ‖star (U t *ᵥ v) ⬝ᵥ Qd t *ᵥ (V t *ᵥ v)‖) +
        ‖star (U b *ᵥ v) ⬝ᵥ Q b *ᵥ (V b *ᵥ v)‖ + ‖star v ⬝ᵥ Q a *ᵥ v‖) := by
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  set e : ℝ → ℂ := fun t ↦ Complex.exp (-I * (C t : ℂ))
  set V' : ℝ → 𝕄 := fun t ↦ e t • V t
  set G' : ℝ → 𝕄 := fun t ↦ G t + (c t : ℂ) • (1 : 𝕄)
  have he : ∀ t, ‖e t‖ = 1 := fun t ↦ by simp [e, Complex.norm_exp]
  have hCc : ContinuousOn C (Icc a b) := fun t ht ↦ (hC t ht).continuousWithinAt
  have hec : ContinuousOn e (Icc a b) :=
    Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hCc))
  have hG'r : IsRegulated G' a b :=
    UnitaryProducts.Prose.regulated_map₂ hGr
      (UnitaryProducts.Prose.regulated_of_continuousOn
        ((Complex.continuous_ofReal.comp_continuousOn hcc).smul continuousOn_const))
      (fun p ↦ p.1 + p.2) (continuous_fst.add continuous_snd)
  have hV' : IsEvolution G' V' a b := by
    obtain ⟨hVc, hVa, hVu, S, hS, hVd⟩ := hV
    refine ⟨hec.smul hVc, ?_, fun t ht ↦ ?_, S, hS, fun t ht htS ↦ ?_⟩
    · simp [V', e, hCa, hVa]
    · simp only [V']
      rw [star_smul, smul_mul_smul_comm, hVu t ht, RCLike.star_def, Complex.conj_mul', he]
      simp
    · have h1 := hVd t ht htS
      have h0 : HasDerivWithinAt (fun s ↦ (C s : ℂ)) (c t : ℂ) (Icc a b) t := by
        simpa using (Complex.ofRealCLM.hasFDerivAt (x := C t)).comp_hasDerivWithinAt t (hC t ht)
      have h2 : HasDerivWithinAt e (Complex.exp (-I * (C t : ℂ)) * (-I * (c t : ℂ))) (Icc a b) t :=
        (h0.const_mul (-I)).cexp
      convert h2.smul h1 using 1
      simp only [G', V', e, add_mul, smul_mul_assoc, one_mul, mul_smul_comm]
      module
  have hmain := overlap_duhamel_split_le hab hKr hG'r hU hV' hQc hQd hQdi hKQ hv
  have hph : ∀ t (M : 𝕄), ‖star (U t *ᵥ v) ⬝ᵥ M *ᵥ (V' t *ᵥ v)‖ = ‖star (U t *ᵥ v) ⬝ᵥ M *ᵥ (V t *ᵥ v)‖ :=
    fun t M ↦ by
      simp only [V']
      rw [Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, norm_mul, he, one_mul]
  have hKG : ∀ t, K t - G' t = K t - G t - (c t : ℂ) • 1 := fun t ↦ by simp only [G']; abel
  simp only [hph, hKG] at hmain
  -- the phase-free overlap is controlled by the phase-fixed distance
  have hdist := dist_sq_eq (hU.2.2.1 b hb) (hV'.2.2.1 b hb) hv
  have hz : expect v (star (U b) * V' b) = e b * (star (U b *ᵥ v) ⬝ᵥ (V b *ᵥ v)) := by
    rw [show star (U b) * V' b = star (U b) * 1 * V' b by rw [mul_one], expect_sandwich, Matrix.one_mulVec]
    simp only [V']
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  set z := expect v (star (U b) * V' b)
  have hzn : ‖z‖ = ‖star (U b *ᵥ v) ⬝ᵥ (V b *ᵥ v)‖ := by rw [hz, norm_mul, he, one_mul]
  have hq : 1 - ‖z‖ ^ 2 ≤ 2 - 2 * z.re := by
    have h0 := Complex.normSq_nonneg (1 - z)
    rw [Complex.normSq_sub, Complex.normSq_one, one_mul, ← Complex.sq_norm] at h0
    simp only [Complex.conj_re] at h0
    linarith
  rw [← hzn]
  linarith

end Gauge

end Killing
