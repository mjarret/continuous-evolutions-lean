/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import Killing.TrialPath

/-!
# Leakage across a long transition distance

Layers `Q₀, Q₁, …` are the states at transition distance `0, 1, …` from the first well: the generator couples only
neighbouring layers (`Q_j A Q_i = 0` for `|i − j| ≥ 2`), so `⟨i|A^m|j⟩ = 0` below the transition distance. The
region `P = Q₀ + ⋯ + Q_{k−1}` is everything within transition distance `k − 1` of the first well; the second well
lies at transition distance `≥ k`.

* `exit_static`: if `P A P φ = ν φ`, then `‖P^⊥ e^{-iTA} φ‖ ≤ |T| ‖P^⊥ A φ‖` for all `T`. The only exit is one
  transition out of the last layer.
* `layer_ineq`, `layer_decay`: across barrier layers (`‖(Q_j A Q_j − ν) ψ‖ ≥ d ‖Q_j ψ‖`, hopping `≤ J`), the
  amplitude obeys `d a_j ≤ J (a_{j−1} + a_{j+1})`, hence `a_j ≤ a₀ r^j` for any `r` with `x(1 + r²) ≤ r`,
  `x = J/d < 1/2`. The minimal such `r` is `(1 − √(1 − 4x²))/(2x)` (equality for a uniform chain); `r = x/(1 − x)`
  is always admissible.
* `tunnel_static`: together, `‖P^⊥ e^{-iTA} φ‖ ≤ |T| J r^{k−1} ‖Q₀ φ‖`. No hypothesis on the second well at all:
  its levels may be exactly degenerate with `ν`.
* `exit_flux`: time-dependent and exact. With `W` the evolution of the compressed generator `P K P`,
  `‖P^⊥ U(b) v‖ ≤ ‖(∫ U⋆ · i (1 − P) K P W P) v‖`: the leak is the coherent flux out of the last layer, driven by
  the evolution confined to the region.
-/

@[expose] public section

open Matrix Complex

noncomputable section

namespace Killing

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Euclidean norm of coordinate vectors -/

/-- The Euclidean norm of a coordinate vector. -/
def en (x : n → ℂ) : ℝ := ‖(WithLp.toLp 2 x : EuclideanSpace ℂ n)‖

theorem en_sq (x : n → ℂ) : en x ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  rw [en, EuclideanSpace.norm_sq_eq]

theorem en_nonneg (x : n → ℂ) : 0 ≤ en x := norm_nonneg _

theorem en_add_le (x y : n → ℂ) : en (x + y) ≤ en x + en y := by
  simp only [en, WithLp.toLp_add]; exact norm_add_le _ _

theorem en_neg (x : n → ℂ) : en (-x) = en x := by
  simp only [en, WithLp.toLp_neg, norm_neg]

theorem en_le_of_sq_le {x y : n → ℂ} {c : ℝ} (hc : 0 ≤ c) (h : ∑ i, ‖x i‖ ^ 2 ≤ c ^ 2 * ∑ i, ‖y i‖ ^ 2) :
    en x ≤ c * en y := by
  rw [← en_sq, ← en_sq, ← mul_pow] at h
  exact (pow_le_pow_iff_left₀ (en_nonneg x) (mul_nonneg hc (en_nonneg y)) two_ne_zero).mp h

/-! ### The transition-distance decay -/

/-- **Decay across layers (maximum principle).** `a ≥ 0`, `a_k = 0`, `a_j ≤ x (a_{j−1} + a_{j+1})` for
`1 ≤ j < k`, `0 ≤ x`, `2x < 1`, and `r ≥ 0` with `x(1 + r²) ≤ r`. Then `a_j ≤ a₀ r^j` for `j ≤ k`. -/
theorem layer_decay (a : ℕ → ℝ) {k : ℕ} {x r : ℝ} (ha : ∀ j, 0 ≤ a j) (hx : 0 ≤ x) (hx2 : 2 * x < 1)
    (hr : 0 ≤ r) (hxr : x * (1 + r ^ 2) ≤ r) (hk : a k = 0)
    (hrec : ∀ j, 1 ≤ j → j < k → a j ≤ x * (a (j - 1) + a (j + 1))) :
    ∀ j ≤ k, a j ≤ a 0 * r ^ j := by
  set b : ℕ → ℝ := fun j ↦ a j - a 0 * r ^ j
  have hsup : ∀ j, 1 ≤ j → j < k → b j ≤ x * (b (j - 1) + b (j + 1)) := by
    intro j h1 h2
    have hj := hrec j h1 h2
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    simp only [b, Nat.add_sub_cancel] at hj ⊢
    have hp : 0 ≤ a 0 * r ^ m := mul_nonneg (ha 0) (pow_nonneg hr m)
    have e1 : a 0 * r ^ (m + 1) = (a 0 * r ^ m) * r := by ring
    have e2 : a 0 * r ^ (m + 1 + 1) = (a 0 * r ^ m) * r ^ 2 := by ring
    have : x * (a 0 * r ^ m + a 0 * r ^ (m + 1 + 1)) ≤ a 0 * r ^ (m + 1) := by
      rw [e1, e2]; nlinarith [mul_le_mul_of_nonneg_left hxr hp]
    linarith
  obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image (Finset.range (k + 1)) b ⟨0, by simp⟩
  have hb0 : b 0 = 0 := by simp [b]
  have hbk : b k ≤ 0 := by
    simp only [b, hk]; nlinarith [mul_nonneg (ha 0) (pow_nonneg hr k)]
  have hneg : b j₀ ≤ 0 := by
    by_contra hpos
    push_neg at hpos
    have hj₀k : j₀ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₀)
    have h1 : 1 ≤ j₀ := by
      rcases Nat.eq_zero_or_pos j₀ with h | h
      · rw [h, hb0] at hpos; exact absurd hpos (lt_irrefl 0)
      · exact h
    have h2 : j₀ < k := lt_of_le_of_ne hj₀k (fun h ↦ by rw [h] at hpos; linarith)
    have hm1 := hmax (j₀ - 1) (Finset.mem_range.mpr (by omega))
    have hp1 := hmax (j₀ + 1) (Finset.mem_range.mpr (by omega))
    have hs := hsup j₀ h1 h2
    nlinarith [mul_le_mul_of_nonneg_left hm1 hx, mul_le_mul_of_nonneg_left hp1 hx]
  intro j hj
  have hbj := hmax j (Finset.mem_range.mpr (by omega))
  have : b j ≤ 0 := hbj.trans hneg
  simp only [b] at this
  linarith

/-- **The layer inequality.** `M φ = ν φ`; layers `Q 0, …, Q k` with `Σ_{i ≤ k} Q i φ = φ`, `M` tridiagonal
(`Q j M Q i = 0` for `|i − j| ≥ 2`); at a barrier layer `1 ≤ j < k`, `‖(Q j M Q j − ν Q j) ψ‖ ≥ d ‖Q j ψ‖` and the
hopping into it is `≤ J`. Then `d ‖Q j φ‖ ≤ J (‖Q (j−1) φ‖ + ‖Q (j+1) φ‖)`. -/
theorem layer_ineq {M : Matrix n n ℂ} {φ : n → ℂ} {ν : ℂ} (hφ : M *ᵥ φ = ν • φ) (Q : ℕ → Matrix n n ℂ)
    {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j < k) (hsum : ∑ i ∈ Finset.range (k + 1), Q i *ᵥ φ = φ)
    (htri : ∀ i, (i + 2 ≤ j ∨ j + 2 ≤ i) → Q j * M * Q i = 0)
    (hQQ : ∀ i, i ≠ j → Q j * Q i = 0) (hjj : Q j * Q j = Q j) {d J : ℝ}
    (hbar : ∀ ψ, d * en (Q j *ᵥ ψ) ≤ en ((Q j * M * Q j - ν • Q j) *ᵥ ψ))
    (hJm : en ((Q j * M * Q (j - 1)) *ᵥ φ) ≤ J * en (Q (j - 1) *ᵥ φ))
    (hJp : en ((Q j * M * Q (j + 1)) *ᵥ φ) ≤ J * en (Q (j + 1) *ᵥ φ)) :
    d * en (Q j *ᵥ φ) ≤ J * (en (Q (j - 1) *ᵥ φ) + en (Q (j + 1) *ᵥ φ)) := by
  -- `Q j M φ` has only three terms
  have hthree : ∀ N : Matrix n n ℂ, (∀ i, (i + 2 ≤ j ∨ j + 2 ≤ i) → Q j * N * Q i = 0) →
      (Q j * N) *ᵥ φ = (Q j * N * Q (j - 1)) *ᵥ φ + (Q j * N * Q j) *ᵥ φ + (Q j * N * Q (j + 1)) *ᵥ φ := by
    intro N hN
    have hsub : ({j - 1, j, j + 1} : Finset ℕ) ⊆ Finset.range (k + 1) := by
      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [Finset.mem_range]; omega
    calc (Q j * N) *ᵥ φ = (Q j * N) *ᵥ ∑ i ∈ Finset.range (k + 1), Q i *ᵥ φ := by rw [hsum]
      _ = ∑ i ∈ Finset.range (k + 1), (Q j * N * Q i) *ᵥ φ := by
          rw [Matrix.mulVec_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mulVec_mulVec]
      _ = ∑ i ∈ ({j - 1, j, j + 1} : Finset ℕ), (Q j * N * Q i) *ᵥ φ := by
          refine (Finset.sum_subset hsub fun i _ hi ↦ ?_).symm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rw [hN i (by omega), Matrix.zero_mulVec]
      _ = _ := by
          rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), Finset.sum_singleton, add_assoc]
  have hM := hthree M htri
  have hI : ∀ i, (i + 2 ≤ j ∨ j + 2 ≤ i) → Q j * 1 * Q i = 0 := fun i hi ↦ by
    rw [Matrix.mul_one]; exact hQQ i (by omega)
  have h1 := hthree 1 hI
  simp only [Matrix.mul_one] at h1
  rw [hQQ (j - 1) (by omega), hQQ (j + 1) (by omega), hjj, Matrix.zero_mulVec,
    zero_add, add_zero] at h1
  -- `Q j (M − ν) φ = 0`
  have hz : (Q j * M) *ᵥ φ = ν • (Q j *ᵥ φ) := by
    rw [← Matrix.mulVec_mulVec, hφ, Matrix.mulVec_smul]
  have hkey : (Q j * M * Q j - ν • Q j) *ᵥ φ =
      -((Q j * M * Q (j - 1)) *ᵥ φ + (Q j * M * Q (j + 1)) *ᵥ φ) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, ← h1, ← hz, hM]
    abel
  have := hbar φ
  rw [hkey, en_neg] at this
  calc d * en (Q j *ᵥ φ) ≤ _ := this
    _ ≤ en ((Q j * M * Q (j - 1)) *ᵥ φ) + en ((Q j * M * Q (j + 1)) *ᵥ φ) := en_add_le _ _
    _ ≤ _ := by linarith

/-- **One exit transition.** `A` Hermitian, `P` a Hermitian projection, `φ ∈ ran P` with `P A P φ = ν φ`. Then for
all `T`: `‖P^⊥ e^{-iTA} φ‖² ≤ T² ‖P^⊥ A φ‖²`. -/
theorem exit_static {A : Matrix n n ℂ} (hA : A.IsHermitian) {P : Matrix n n ℂ} (hP : P.IsHermitian)
    (hPP : P * P = P) {φ : n → ℂ} (hPφ : P *ᵥ φ = φ) {ν : ℝ} (hν : (P * A * P) *ᵥ φ = (ν : ℂ) • φ) (T : ℝ) :
    ∑ i, ‖((1 - P) *ᵥ (NormedSpace.exp ((-(T : ℂ) * I) • A) *ᵥ φ)) i‖ ^ 2 ≤
      T ^ 2 * ∑ i, ‖(((1 - P) * A) *ᵥ φ) i‖ ^ 2 := by
  -- `(A − ν) φ = P^⊥ A φ`
  have hres : (A - (ν : ℂ) • 1) *ᵥ φ = ((1 - P) * A) *ᵥ φ := by
    have : (P * A * P) *ᵥ φ = (P * A) *ᵥ φ := by rw [← Matrix.mulVec_mulVec, hPφ]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← hν, this, Matrix.sub_mul, Matrix.one_mul,
      Matrix.sub_mulVec]
  -- the compressed eigenvector dephases at rate `‖(A − ν) φ‖`
  have hdeph : ∑ i, ‖((NormedSpace.exp ((-(T : ℂ) * I) • A) - Complex.exp (-(T : ℂ) * I * ν) • 1) *ᵥ φ) i‖ ^ 2
      ≤ T ^ 2 * ∑ i, ‖((A - (ν : ℂ) • 1) *ᵥ φ) i‖ ^ 2 := by
    rw [dephase_eq hA, sub_smul_eq hA, norm_conj_diag, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have h := (norm_exp_sub_one_sq_le T (hA.eigenvalues p - ν)).1
    rw [show ‖(hA.eigenvalues p : ℂ) - (ν : ℂ)‖ ^ 2 = (hA.eigenvalues p - ν) ^ 2 by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]]
    calc _ ≤ ‖eigc hA φ p‖ ^ 2 * (T ^ 2 * (hA.eigenvalues p - ν) ^ 2) :=
          mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = _ := by ring
  have hcomp : (1 - P) *ᵥ (NormedSpace.exp ((-(T : ℂ) * I) • A) *ᵥ φ) = (1 - P) *ᵥ
      ((NormedSpace.exp ((-(T : ℂ) * I) • A) - Complex.exp (-(T : ℂ) * I * ν) • 1) *ᵥ φ) := by
    have h0 : (1 - P) *ᵥ φ = 0 := by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hPφ, sub_self]
    rw [Matrix.sub_mulVec (NormedSpace.exp ((-(T : ℂ) * I) • A)) (Complex.exp (-(T : ℂ) * I * ν) • 1) φ,
      Matrix.mulVec_sub, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, h0, smul_zero, sub_zero]
  rw [hcomp, ← hres]
  exact (proj_compl_le hP hPP _).trans hdeph

/-- **Tunnelling across a long transition distance (static).** Hypotheses of `exit_static`, layers as in
`layer_ineq` with `Q k φ = 0`, the exit only from the last layer (`‖P^⊥ A φ‖ ≤ J ‖Q (k−1) φ‖`), and the layer
inequality at every barrier layer with `x = J/d`, `2x < 1`, `x(1 + r²) ≤ r`. Then for all `T`:
`‖P^⊥ e^{-iTA} φ‖ ≤ |T| J r^{k−1} ‖Q 0 φ‖`. -/
theorem tunnel_static {A : Matrix n n ℂ} (hA : A.IsHermitian) {P : Matrix n n ℂ} (hP : P.IsHermitian)
    (hPP : P * P = P) {φ : n → ℂ} (hPφ : P *ᵥ φ = φ) {ν : ℝ} (hν : (P * A * P) *ᵥ φ = (ν : ℂ) • φ)
    (Q : ℕ → Matrix n n ℂ) {k : ℕ} (hk1 : 1 ≤ k) (hQk : Q k *ᵥ φ = 0) {d J r : ℝ} (hd : 0 < d) (hJ : 0 ≤ J)
    (hx2 : 2 * (J / d) < 1) (hr : 0 ≤ r) (hxr : J / d * (1 + r ^ 2) ≤ r)
    (hexit : en (((1 - P) * A) *ᵥ φ) ≤ J * en (Q (k - 1) *ᵥ φ))
    (hlayer : ∀ j, 1 ≤ j → j < k → d * en (Q j *ᵥ φ) ≤ J * (en (Q (j - 1) *ᵥ φ) + en (Q (j + 1) *ᵥ φ)))
    (T : ℝ) :
    en ((1 - P) *ᵥ (NormedSpace.exp ((-(T : ℂ) * I) • A) *ᵥ φ)) ≤ |T| * (J * (r ^ (k - 1) * en (Q 0 *ᵥ φ))) := by
  set a : ℕ → ℝ := fun j ↦ en (Q j *ᵥ φ)
  have hdec := layer_decay a (k := k) (x := J / d) (r := r) (fun j ↦ en_nonneg _) (div_nonneg hJ hd.le) hx2 hr
    hxr (by simp only [a, hQk]; simp [en])
    (fun j h1 h2 ↦ by
      have := hlayer j h1 h2
      rw [div_mul_eq_mul_div, le_div_iff₀ hd]
      simp only [a]; linarith)
  have htail : en (Q (k - 1) *ᵥ φ) ≤ r ^ (k - 1) * en (Q 0 *ᵥ φ) := by
    have := hdec (k - 1) (by omega)
    simp only [a] at this; linarith
  have hst := exit_static hA hP hPP hPφ hν T
  rw [← sq_abs T] at hst
  have hst' := en_le_of_sq_le (abs_nonneg T) hst
  calc _ ≤ |T| * en (((1 - P) * A) *ᵥ φ) := hst'
    _ ≤ |T| * (J * en (Q (k - 1) *ᵥ φ)) := mul_le_mul_of_nonneg_left hexit (abs_nonneg T)
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htail hJ) (abs_nonneg T)

/-! ### Time-dependent: the exact exit flux -/

section Flux

open scoped Matrix.Norms.L2Operator
open Set MeasureTheory UnitaryProducts.Paper

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **Exit flux (exact).** `U` the evolution of a regulated `K`, `P` a Hermitian projection (the region within
transition distance `k − 1`), `W` the evolution of the compressed generator `P K P`, and `v ∈ ran P`. Then
`‖P^⊥ U(b) v‖² ≤ ‖(∫ₐᵇ U⋆ · i (1 − P) K P W P) v‖²`. The integrand is the flux out of the region carried by the
confined evolution; for a tridiagonal `K` only the last layer contributes, `(1 − P) K P = (1 − P) K Q_{k−1}`. -/
theorem exit_flux {a b : ℝ} (hab : a ≤ b) {K U W : ℝ → 𝕄} (hKr : IsRegulated K a b)
    (hU : IsEvolution K U a b) {P : 𝕄} (hP : P.IsHermitian) (hPP : P * P = P)
    (hW : IsEvolution (fun t ↦ P * K t * P) W a b) {v : Fin d → ℂ} (hv : P *ᵥ v = v) :
    ∑ i, ‖((1 - P) *ᵥ (U b *ᵥ v)) i‖ ^ 2 ≤
      ∑ i, ‖((∫ t in a..b, star (U t) * (I • ((1 - P) * K t * P * W t * P))) *ᵥ v) i‖ ^ 2 := by
  obtain ⟨hWc, hWa, -, S, hS, hWd⟩ := hW
  have hYc : ContinuousOn (fun t ↦ P * W t * P) (Icc a b) :=
    (continuousOn_const.mul hWc).mul continuousOn_const
  have hYd : ∀ t ∈ Ioo a b, t ∉ S →
      HasDerivAt (fun t ↦ P * W t * P) (P * (-I • (P * K t * P * W t)) * P) t := fun t ht htS ↦ by
    have h := (hWd t (Ioo_subset_Icc_self ht) htS).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    exact (h.const_mul P).mul_const P
  have hKi := hKr.intervalIntegrable_on hab
  have hWc' : ContinuousOn W (uIcc a b) := by rw [uIcc_of_le hab]; exact hWc
  have hYdi : IntervalIntegrable (fun t ↦ P * (-I • (P * K t * P * W t)) * P) volume a b :=
    ((((((hKi.continuousOn_mul (continuousOn_const (c := P))).mul_continuousOn
      (continuousOn_const (c := P))).mul_continuousOn hWc').smul (-I)).continuousOn_mul
      (continuousOn_const (c := P))).mul_continuousOn (continuousOn_const (c := P)))
  have hYa : (P * W a * P) *ᵥ v = v := by rw [hWa, Matrix.mul_one, ← Matrix.mulVec_mulVec, hv, hv]
  have hYb : P *ᵥ ((P * W b * P) *ᵥ v) = (P * W b * P) *ᵥ v := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP]
  have h := leak_le_trial hab hKr hU hYc hS hYd hYdi hP hPP hYa hYb
  convert h using 5
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  dsimp only
  have e1 : P * (-I • (P * K t * P * W t)) * P = -I • (P * K t * P * W t * P) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
    simp only [← Matrix.mul_assoc]
    rw [hPP]
  have e : I • (K t * (P * W t * P)) + P * (-I • (P * K t * P * W t)) * P =
      I • ((1 - P) * K t * P * W t * P) := by
    rw [e1, neg_smul, ← sub_eq_add_neg, ← smul_sub]
    congr 1
    simp only [Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc]
  rw [e]

end Flux

end Killing
