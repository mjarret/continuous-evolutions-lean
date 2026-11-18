/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import Killing.OverlapDuhamel

/-!
# The resonant window

Two refinements of the transition-distance leakage argument (`analysis/killing/METASTABLE.md`).

* `window_sum_le`, `window_le`, `sector_window_le` (**windowed Bhatia–Davis**). For a unit `v` of energy `E` and
  `α = E − λ₀`, the part of `(A − E) v` on eigenvalues `≤ λ₀ + W` has squared norm at most `α · max(α, W − α)`.
  For a Dirichlet ground state (`H u = μ u`, `⟨u, Δ u⟩ = 0`) this is the part of the leak `Δ u` that lands in the
  low window. With `W ≤ α + β` it is at most `α · max(α, β)`: the geometric mean of the two transition distances,
  not their maximum. Equality holds for `A = [[α, √(αβ)], [√(αβ), β]]`, `u = e₁`, `x = e₂`.
* `overlap_duhamel_split_le` (**Duhamel split along a commuting family**). For any differentiable `Q` commuting
  with the generator `K`, the overlap–Duhamel bound holds with `K − G` replaced by `(1 − Q)(K − G)`, at the price of
  `∫ |⟨U v, Q̇ V v⟩|` and two endpoint terms. For `Q` the spectral projection above a gapped window the price carries
  no factor of the total time: only the window contributes linearly in time. It is the vendored Theorem 2.2
  (`comparison_with_jumps`) with one piece and correction `−i Q`.
* `deriv_proj`: the derivative of a projection family is off-diagonal, `Ṗ = Ṗ P + P Ṗ`.
-/

@[expose] public section

open Matrix Complex

noncomputable section

namespace Killing

/-! ### Windowed Bhatia–Davis -/

/-- **Windowed Bhatia–Davis.** Weights `w ≥ 0` summing to one, values `λ_p ≥ λ₀` with mean `E`, `α = E − λ₀`.
On the window `λ_p ≤ λ₀ + W`: `Σ w_p (λ_p − E)² ≤ α · max(α, W − α)`. -/
theorem window_sum_le {ι : Type*} [Fintype ι] (w lam : ι → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hw1 : ∑ p, w p = 1) {E l₀ W : ℝ} (hE : ∑ p, w p * lam p = E) (hlow : ∀ p, l₀ ≤ lam p) :
    ∑ p ∈ Finset.univ.filter (fun p ↦ lam p ≤ l₀ + W), w p * (lam p - E) ^ 2 ≤
      (E - l₀) * max (E - l₀) (W - (E - l₀)) := by
  set F := Finset.univ.filter (fun p ↦ lam p ≤ l₀ + W)
  have hdev := sum_dev w lam hw1 (l₀ := l₀) hE
  -- the chord of `k ↦ (k − α)²` over `[0, W]`
  have hpt : ∀ p ∈ F, w p * (lam p - E) ^ 2 ≤
      (E - l₀) ^ 2 * w p + (W - 2 * (E - l₀)) * (w p * (lam p - l₀)) := by
    intro p hp
    have h1 := (Finset.mem_filter.mp hp).2
    have h0 := hlow p
    have hc : (lam p - E) ^ 2 ≤ (E - l₀) ^ 2 + (lam p - l₀) * (W - 2 * (E - l₀)) := by
      have : 0 ≤ (lam p - l₀) * (l₀ + W - lam p) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    calc w p * (lam p - E) ^ 2 ≤ w p * ((E - l₀) ^ 2 + (lam p - l₀) * (W - 2 * (E - l₀))) :=
          mul_le_mul_of_nonneg_left hc (hw p)
      _ = _ := by ring
  have ha1 : ∑ p ∈ F, w p ≤ 1 :=
    hw1 ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ ↦ hw p
  have hb1 : ∑ p ∈ F, w p * (lam p - l₀) ≤ E - l₀ :=
    hdev ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun p _ _ ↦ mul_nonneg (hw p) (by linarith [hlow p])
  have hb0 : 0 ≤ ∑ p ∈ F, w p * (lam p - l₀) :=
    Finset.sum_nonneg fun p _ ↦ mul_nonneg (hw p) (by linarith [hlow p])
  have hα : 0 ≤ E - l₀ := hb0.trans hb1
  have hsq := mul_le_mul_of_nonneg_left ha1 (sq_nonneg (E - l₀))
  calc _ ≤ ∑ p ∈ F, ((E - l₀) ^ 2 * w p + (W - 2 * (E - l₀)) * (w p * (lam p - l₀))) :=
        Finset.sum_le_sum hpt
    _ = (E - l₀) ^ 2 * ∑ p ∈ F, w p + (W - 2 * (E - l₀)) * ∑ p ∈ F, w p * (lam p - l₀) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by
        rcases le_total (E - l₀) (W - (E - l₀)) with h | h
        · rw [max_eq_right h]
          nlinarith [mul_le_mul_of_nonneg_left hb1 (by linarith : (0 : ℝ) ≤ W - 2 * (E - l₀))]
        · rw [max_eq_left h]
          nlinarith [mul_nonneg hb0 (by linarith : (0 : ℝ) ≤ 2 * (E - l₀) - W)]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Eigen-coordinates of `(A − c) v`. -/
theorem eigc_sub_smul {A : Matrix n n ℂ} (hA : A.IsHermitian) (c : ℂ) (v : n → ℂ) (p : n) :
    eigc hA ((A - c • 1) *ᵥ v) p = ((hA.eigenvalues p : ℂ) - c) * eigc hA v p := by
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)
  set D := diagonal (fun p ↦ (hA.eigenvalues p : ℂ) - c)
  have hU1 : star U * U = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  have h : eigc hA ((A - c • 1) *ᵥ v) = D *ᵥ eigc hA v := by
    calc eigc hA ((A - c • 1) *ᵥ v) = star U *ᵥ ((U * D * star U) *ᵥ v) := by rw [sub_smul_eq hA c]; rfl
      _ = (star U * U) *ᵥ (D *ᵥ (star U *ᵥ v)) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = D *ᵥ eigc hA v := by rw [hU1, Matrix.one_mulVec]; rfl
  rw [h, Matrix.mulVec_diagonal]

/-- Inner products in eigen-coordinates. -/
theorem dot_eigc {A : Matrix n n ℂ} (hA : A.IsHermitian) (x y : n → ℂ) :
    star x ⬝ᵥ y = ∑ p, star (eigc hA x p) * eigc hA y p := by
  have h := dot_conj_diag hA (fun _ ↦ 1) x y
  rw [Matrix.diagonal_one, Matrix.mul_one, Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2,
    Matrix.one_mulVec] at h
  simpa using h

/-- **The resonant window.** Hermitian `A` with spectrum `≥ λ₀`, unit `v` of energy `E`, `α = E − λ₀`. For every
`x` supported on eigenvalues `≤ λ₀ + W`: `|⟨x, (A − E) v⟩|² ≤ ‖x‖² · α · max(α, W − α)`. -/
theorem window_le {A : Matrix n n ℂ} (hA : A.IsHermitian) {v : n → ℂ} (hv : ∑ i, ‖v i‖ ^ 2 = 1)
    {E l₀ W : ℝ} (hE : star v ⬝ᵥ A *ᵥ v = (E : ℂ)) (hlow : ∀ p, l₀ ≤ hA.eigenvalues p) {x : n → ℂ}
    (hx : ∀ p, l₀ + W < hA.eigenvalues p → eigc hA x p = 0) :
    ‖star x ⬝ᵥ (A - (E : ℂ) • 1) *ᵥ v‖ ^ 2 ≤
      (∑ i, ‖x i‖ ^ 2) * ((E - l₀) * max (E - l₀) (W - (E - l₀))) := by
  obtain ⟨hw1, hE'⟩ := weights hA hv hE
  set y := (A - (E : ℂ) • 1) *ᵥ v
  set k : n → ℝ := fun p ↦ if hA.eigenvalues p ≤ l₀ + W then 1 else 0
  have hk0 : ∀ p, 0 ≤ k p := fun p ↦ by simp only [k]; split_ifs <;> norm_num
  have hsum : star x ⬝ᵥ y = ∑ p, star (eigc hA x p) * (k p : ℂ) * eigc hA y p := by
    rw [dot_eigc hA]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [k]
    split_ifs with h
    · simp
    · rw [hx p (lt_of_not_ge h)]; simp
  have h1 : ∑ p, k p * ‖eigc hA x p‖ ^ 2 ≤ ∑ i, ‖x i‖ ^ 2 := by
    rw [← sum_eigc hA x]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    simp only [k]
    split_ifs
    · simp
    · simp only [zero_mul]; positivity
  have h2 : ∑ p, k p * ‖eigc hA y p‖ ^ 2 =
      ∑ p ∈ Finset.univ.filter (fun p ↦ hA.eigenvalues p ≤ l₀ + W),
        ‖eigc hA v p‖ ^ 2 * (hA.eigenvalues p - E) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [k, y]
    split_ifs
    · rw [eigc_sub_smul, norm_mul, mul_pow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        sq_abs]
      ring
    · simp
  have h3 := window_sum_le _ _ (fun p ↦ sq_nonneg _) hw1 hE' hlow (W := W)
  have h0 : 0 ≤ ∑ p, k p * ‖eigc hA y p‖ ^ 2 :=
    Finset.sum_nonneg fun p _ ↦ mul_nonneg (hk0 p) (sq_nonneg _)
  rw [hsum]
  refine (norm_sum_sq_le k hk0 _ _).trans ?_
  calc _ ≤ (∑ i, ‖x i‖ ^ 2) * ∑ p, k p * ‖eigc hA y p‖ ^ 2 := mul_le_mul_of_nonneg_right h1 h0
    _ ≤ _ := by
        rw [h2]
        exact mul_le_mul_of_nonneg_left h3 (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

/-- **The resonant part of the leak.** `A = H + Δ` Hermitian with spectrum `≥ λ₀`, `u` a unit eigenvector of `H`
(`H u = μ u`) with `⟨u, Δ u⟩ = 0`, `α = μ − λ₀`. For every `x` supported on eigenvalues `≤ λ₀ + W`:
`|⟨x, Δ u⟩|² ≤ ‖x‖² · α · max(α, W − α)`. With `W − α ≤ β` this is `‖x‖² · α · max(α, β)`. -/
theorem sector_window_le {H Δ : Matrix n n ℂ} (hA : (H + Δ).IsHermitian) {u : n → ℂ}
    (hu : ∑ i, ‖u i‖ ^ 2 = 1) {μ l₀ W : ℝ} (hHu : H *ᵥ u = (μ : ℂ) • u) (hΔu : star u ⬝ᵥ Δ *ᵥ u = 0)
    (hlow : ∀ p, l₀ ≤ hA.eigenvalues p) {x : n → ℂ}
    (hx : ∀ p, l₀ + W < hA.eigenvalues p → eigc hA x p = 0) :
    ‖star x ⬝ᵥ Δ *ᵥ u‖ ^ 2 ≤ (∑ i, ‖x i‖ ^ 2) * ((μ - l₀) * max (μ - l₀) (W - (μ - l₀))) := by
  have hΔ : Δ *ᵥ u = (H + Δ - (μ : ℂ) • 1) *ᵥ u := by
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, hHu, Matrix.smul_mulVec, Matrix.one_mulVec]; abel
  have hE : star u ⬝ᵥ (H + Δ) *ᵥ u = (μ : ℂ) := by
    rw [Matrix.add_mulVec, dotProduct_add, hΔu, add_zero, hHu, dotProduct_smul, star_dotProduct_self, hu]
    simp
  rw [hΔ]
  exact window_le hA hu hE hlow hx

/-! ### Duhamel split along a commuting family -/

section Split

open scoped Matrix.Norms.L2Operator
open Set MeasureTheory UnitaryProducts.Paper

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **Overlap–Duhamel split along a commuting family.** Evolutions `U, V` of regulated generators `K, G` on
`[a, b]`, a unit vector `v`, and a differentiable family `Q` commuting with `K`. Then
`‖(U(b) − V(b)) v‖² ≤ 2 (∫ |⟨U v, (1 − Q)(K − G) V v⟩| + ∫ |⟨U v, Q̇ V v⟩| + |⟨U(b) v, Q(b) V(b) v⟩| + |⟨v, Q(a) v⟩|)`.
`Q = 0` is `overlap_duhamel_le`. -/
theorem overlap_duhamel_split_le {a b : ℝ} (hab : a ≤ b) {K G U V Q Qd : ℝ → 𝕄}
    (hKr : IsRegulated K a b) (hGr : IsRegulated G a b)
    (hU : IsEvolution K U a b) (hV : IsEvolution G V a b)
    (hQc : ContinuousOn Q (Icc a b)) (hQd : ∀ t ∈ Ioo a b, HasDerivAt Q (Qd t) t)
    (hQdi : IntervalIntegrable Qd volume a b) (hKQ : ∀ t ∈ Ioo a b, K t * Q t = Q t * K t)
    {v : Fin d → ℂ} (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    ∑ i, ‖((U b - V b) *ᵥ v) i‖ ^ 2 ≤
      2 * ((∫ t in a..b, ‖star (U t *ᵥ v) ⬝ᵥ ((1 - Q t) * (K t - G t)) *ᵥ (V t *ᵥ v)‖) +
        (∫ t in a..b, ‖star (U t *ᵥ v) ⬝ᵥ Qd t *ᵥ (V t *ᵥ v)‖) +
        ‖star (U b *ᵥ v) ⬝ᵥ Q b *ᵥ (V b *ᵥ v)‖ + ‖star v ⬝ᵥ Q a *ᵥ v‖) := by
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  rw [dist_sq_eq (hU.2.2.1 b hb) (hV.2.2.1 b hb) hv]
  have hUc : ContinuousOn (fun t ↦ star (U t)) (uIcc a b) := by
    rw [uIcc_of_le hab]; exact hU.1.star
  have hVc : ContinuousOn V (uIcc a b) := by rw [uIcc_of_le hab]; exact hV.1
  have hQc' : ContinuousOn (fun t ↦ 1 - Q t) (uIcc a b) := by
    rw [uIcc_of_le hab]; exact continuousOn_const.sub hQc
  have hR1 : IntervalIntegrable (fun t ↦ (1 - Q t) * (K t - G t)) volume a b :=
    ((hKr.intervalIntegrable_on hab).sub (hGr.intervalIntegrable_on hab)).continuousOn_mul hQc'
  have hR2 : IntervalIntegrable (fun t ↦ I • Qd t) volume a b := hQdi.smul I
  -- Theorem 2.2 with one piece and correction `−i Q`.
  have hp : Monotone (fun j : ℕ ↦ if j = 0 then a else b) := by
    intro i j hij
    dsimp only
    split_ifs <;> first | exact le_rfl | exact hab | omega
  have hid := comparison_with_jumps 0 (fun j ↦ if j = 0 then a else b) hp (by simp) (by simp)
    K G U V (fun t ↦ (1 - Q t) * (K t - G t) + I • Qd t) (fun _ t ↦ -I • Q t) ∅ countable_empty hU hV
    (hR1.add hR2)
    (by
      intro j hj
      obtain rfl := Nat.le_zero.mp hj
      simpa using hQc.const_smul (-I))
    (by
      intro j hj t ht _
      obtain rfl := Nat.le_zero.mp hj
      have ht' : t ∈ Ioo a b := by simpa using ht
      convert (hQd t ht').const_smul (-I) using 1
      dsimp only
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul,
        show I * -I = (1 : ℂ) by rw [mul_neg, I_mul_I, neg_neg], one_smul, hKQ t ht', sub_mul, one_mul,
        mul_sub, neg_smul]
      abel)
  simp only [Finset.range_zero, Finset.sum_empty, smul_zero, sub_zero] at hid
  -- Split the integral and evaluate on `v`.
  set F₁ := fun t ↦ I • (star (U t) * ((1 - Q t) * (K t - G t)) * V t)
  set F₂ := fun t ↦ I • (star (U t) * (I • Qd t) * V t)
  have hF₁ : IntervalIntegrable F₁ volume a b := ((hR1.continuousOn_mul hUc).mul_continuousOn hVc).smul I
  have hF₂ : IntervalIntegrable F₂ volume a b := ((hR2.continuousOn_mul hUc).mul_continuousOn hVc).smul I
  have hsplit : (∫ t in a..b, I • (star (U t) * ((1 - Q t) * (K t - G t) + I • Qd t) * V t)) =
      (∫ t in a..b, F₁ t) + ∫ t in a..b, F₂ t := by
    rw [← intervalIntegral.integral_add hF₁ hF₂]
    congr 1
    funext t
    simp only [F₁, F₂, mul_add, add_mul, smul_add]
  have hbd : I • (star (U b) * (-I • Q b) * V b - -I • Q a) = star (U b) * Q b * V b - Q a := by
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul,
      show I * -I = (1 : ℂ) by rw [mul_neg, I_mul_I, neg_neg], one_smul]
  rw [hsplit, hbd] at hid
  have hz : expect v (star (U b) * V b) - 1 = (∫ t in a..b, expect v (F₁ t)) +
      (∫ t in a..b, expect v (F₂ t)) +
      (star (U b *ᵥ v) ⬝ᵥ Q b *ᵥ (V b *ᵥ v) - star v ⬝ᵥ Q a *ᵥ v) := by
    have h := congrArg (expect v) hid
    rw [map_sub, map_add, map_add, map_sub, ← (expect v).intervalIntegral_comp_comm hF₁,
      ← (expect v).intervalIntegral_comp_comm hF₂, expect_sandwich, expect_apply v (Q a),
      expect_apply v 1, Matrix.one_mulVec, star_dotProduct_self, hv, Complex.ofReal_one] at h
    exact h
  have hn₁ : ∀ t, ‖expect v (F₁ t)‖ = ‖star (U t *ᵥ v) ⬝ᵥ ((1 - Q t) * (K t - G t)) *ᵥ (V t *ᵥ v)‖ :=
    fun t ↦ by simp only [F₁]; rw [map_smul, expect_sandwich, norm_smul, Complex.norm_I, one_mul]
  have hn₂ : ∀ t, ‖expect v (F₂ t)‖ = ‖star (U t *ᵥ v) ⬝ᵥ Qd t *ᵥ (V t *ᵥ v)‖ := fun t ↦ by
    simp only [F₂]
    rw [map_smul, expect_sandwich, norm_smul, Complex.norm_I, one_mul, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, norm_mul, Complex.norm_I, one_mul]
  have i₁ := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun t ↦ expect v (F₁ t)) hab
  have i₂ := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun t ↦ expect v (F₂ t)) hab
  simp only [hn₁, hn₂] at i₁ i₂
  have hnorm : ‖expect v (star (U b) * V b) - 1‖ ≤
      (∫ t in a..b, ‖star (U t *ᵥ v) ⬝ᵥ ((1 - Q t) * (K t - G t)) *ᵥ (V t *ᵥ v)‖) +
        (∫ t in a..b, ‖star (U t *ᵥ v) ⬝ᵥ Qd t *ᵥ (V t *ᵥ v)‖) +
        ‖star (U b *ᵥ v) ⬝ᵥ Q b *ᵥ (V b *ᵥ v)‖ + ‖star v ⬝ᵥ Q a *ᵥ v‖ := by
    rw [hz]
    refine (norm_add_le _ _).trans ?_
    have := norm_sub_le (star (U b *ᵥ v) ⬝ᵥ Q b *ᵥ (V b *ᵥ v)) (star v ⬝ᵥ Q a *ᵥ v)
    have := norm_add_le (∫ t in a..b, expect v (F₁ t)) (∫ t in a..b, expect v (F₂ t))
    linarith
  have hre : -(expect v (star (U b) * V b) - 1).re ≤ ‖expect v (star (U b) * V b) - 1‖ :=
    (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  have h5 : (expect v (star (U b) * V b)).re = 1 + (expect v (star (U b) * V b) - 1).re := by simp
  rw [h5]
  linarith

/-- **Projection families have off-diagonal derivative.** If `P(s)² = P(s)` near `t` and `P` has derivative `Ṗ`
at `t`, then `Ṗ = Ṗ P(t) + P(t) Ṗ`. Hence `⟨x, Ṗ y⟩ = ⟨x, Ṗ P y⟩ + ⟨P x, Ṗ y⟩` for Hermitian `P`, so the price
`∫ |⟨U v, Q̇ V v⟩|` in `overlap_duhamel_split_le` is at most `∫ ‖Q̇‖ (‖Q U v‖ + ‖Q V v‖)`. -/
theorem deriv_proj {P : ℝ → 𝕄} {Pd : 𝕄} {t : ℝ} (hP : HasDerivAt P Pd t)
    (hPP : ∀ᶠ s in nhds t, P s * P s = P s) : Pd = Pd * P t + P t * Pd :=
  hP.unique ((hP.mul hP).congr_of_eventuallyEq (hPP.mono fun _ hs ↦ hs.symm))

end Split

end Killing
