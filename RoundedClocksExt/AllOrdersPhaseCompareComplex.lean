/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersPhaseCompare

/-!
# Target G3: comparing phase expansions with complex coefficients

`phase_frame_compare` compares two expansions with real coefficients. The continuous normal form of the clock
(`nf_clock_explicit`) carries coefficients `∫(Γ⁰_n)_pp` that are not known to be real a priori. Here:

* `phase_coeff_unique_complex`: if `|exp(i Σ_{j≤n} a_j N^{-j}) − 1| ≤ C N^{-(n+1)}` for all large `N` with complex
  `a_j`, then every `a_j` is real, `exp(i a_0) = 1` and `a_j = 0` for `1 ≤ j ≤ n`. The imaginary parts are forced
  to vanish because `|exp(iz)| = e^{−Im z}` must tend to `1` at the same rate;
* `phase_frame_compare_complex`: the comparison of two expansions of one matrix in unitary frames, one with
  complex and one with real coefficients;
* `eigenframe_diag_phase`: two unitary eigenframes of one matrix with simple spectrum, same eigenvalue order, differ
  by a diagonal unitary.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator
open Filter Topology Complex Matrix

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `|y| ≤ 2 |e^{−y} − 1|` for `|y| ≤ 1`. -/
theorem abs_le_two_abs_exp_neg_sub_one {y : ℝ} (hy : |y| ≤ 1) : |y| ≤ 2 * |Real.exp (-y) - 1| := by
  rcases le_total 0 y with h0 | h0
  · have h1 := Real.add_one_le_exp y
    have hpos : 0 < Real.exp y := Real.exp_pos y
    have he : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
    have hy1 : y ≤ 1 := (abs_le.mp hy).2
    have hle : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [abs_of_nonneg h0, abs_of_nonpos (by linarith)]
    nlinarith [Real.exp_pos (-y)]
  · have h1 := Real.add_one_le_exp (-y)
    rw [abs_of_nonpos h0, abs_of_nonneg (by linarith)]
    linarith

/-- **Uniqueness of asymptotic phases, complex coefficients.** -/
theorem phase_coeff_unique_complex {n : ℕ} (a : ℕ → ℂ) (C : ℝ) (N₀ : ℕ)
    (h : ∀ N : ℕ, N₀ ≤ N →
      ‖Complex.exp (I * ∑ j ∈ Finset.range (n + 1), a j * ((((N : ℝ)⁻¹) ^ j : ℝ) : ℂ)) - 1‖ ≤
        C * ((N : ℝ)⁻¹) ^ (n + 1)) :
    Complex.exp (I * a 0) = 1 ∧ ∀ j, 1 ≤ j → j < n + 1 → a j = 0 := by
  set y : ℕ → ℝ := fun N ↦ ∑ j ∈ Finset.range (n + 1), (a j).im * ((N : ℝ)⁻¹) ^ j with hy
  have him : ∀ N : ℕ, (∑ j ∈ Finset.range (n + 1), a j * ((((N : ℝ)⁻¹) ^ j : ℝ) : ℂ)).im = y N := by
    intro N
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hnorm : ∀ N : ℕ, |Real.exp (-y N) - 1| ≤
      ‖Complex.exp (I * ∑ j ∈ Finset.range (n + 1), a j * ((((N : ℝ)⁻¹) ^ j : ℝ) : ℂ)) - 1‖ := by
    intro N
    have h1 := abs_norm_sub_norm_le
      (Complex.exp (I * ∑ j ∈ Finset.range (n + 1), a j * ((((N : ℝ)⁻¹) ^ j : ℝ) : ℂ))) 1
    rw [Complex.norm_exp, norm_one] at h1
    have hre : (I * ∑ j ∈ Finset.range (n + 1), a j * ((((N : ℝ)⁻¹) ^ j : ℝ) : ℂ)).re = -y N := by
      rw [Complex.mul_re, Complex.I_re, Complex.I_im, him N]; ring
    rwa [hre] at h1
  have hb : Tendsto (fun N : ℕ ↦ C * ((N : ℝ)⁻¹) ^ (n + 1)) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_nhds_zero_nat.pow (n + 1)).const_mul C
    simpa using this
  -- the constant imaginary part vanishes
  have hyt : Tendsto y atTop (𝓝 (a 0).im) := tendsto_poly_inv_nat n (fun j ↦ (a j).im)
  have h0 : (a 0).im = 0 := by
    have hc : Continuous (fun t : ℝ ↦ |Real.exp (-t) - 1|) := by fun_prop
    have hlim := (hc.tendsto _).comp hyt
    have hle : |Real.exp (-(a 0).im) - 1| ≤ 0 :=
      le_of_tendsto_of_tendsto hlim hb (eventually_atTop.2 ⟨N₀, fun N hN ↦ (hnorm N).trans (h N hN)⟩)
    have he : Real.exp (-(a 0).im) = 1 := by linarith [abs_nonneg (Real.exp (-(a 0).im) - 1), abs_nonpos_iff.1 hle]
    have := Real.exp_eq_one_iff _ |>.mp he
    linarith
  -- all imaginary parts vanish
  have hyt0 : Tendsto y atTop (𝓝 0) := h0 ▸ hyt
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hyt0.eventually (Metric.closedBall_mem_nhds (0 : ℝ) one_pos))
  have hall : ∀ j < n + 1, (a j).im = 0 := by
    refine poly_coeff_eq_zero (n + 1) (fun j ↦ (a j).im) (2 * C) (max N₀ N₁) fun N hN ↦ ?_
    have hy1 : |y N| ≤ 1 := by simpa [Real.dist_eq] using hN₁ N (le_of_max_le_right hN)
    have := (abs_le_two_abs_exp_neg_sub_one hy1).trans
      (mul_le_mul_of_nonneg_left ((hnorm N).trans (h N (le_of_max_le_left hN))) zero_le_two)
    simpa [hy, mul_assoc] using this
  -- the coefficients are real; apply the real uniqueness
  have hreal : ∀ j < n + 1, a j = ((a j).re : ℂ) := fun j hj ↦ Complex.ext (by simp) (by simp [hall j hj])
  have hsum : ∀ N : ℕ, ∑ j ∈ Finset.range (n + 1), a j * ((((N : ℝ)⁻¹) ^ j : ℝ) : ℂ) =
      ((∑ j ∈ Finset.range (n + 1), (a j).re * ((N : ℝ)⁻¹) ^ j : ℝ) : ℂ) := by
    intro N
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    conv_lhs => rw [hreal j (Finset.mem_range.mp hj)]
    push_cast
    ring
  obtain ⟨he, hj⟩ := phase_coeff_unique (n := n) (fun j ↦ (a j).re) C N₀ fun N hN ↦ by
    rw [← hsum N]; exact h N hN
  refine ⟨by rw [hreal 0 (by omega)]; exact he, fun j hj1 hjn ↦ ?_⟩
  rw [hreal j hjn, hj j hj1 hjn, Complex.ofReal_zero]

/-- **Comparison of two phase expansions in unitary frames, complex coefficients on one side.** -/
theorem phase_frame_compare_complex {X Y : 𝕄} (hX : Xᴴ * X = 1) (hY : Y * Yᴴ = 1) {W : ℕ → 𝕄}
    {w : ℕ → Fin d → ℂ} (hw : ∀ N p, ‖w N p‖ = 1) {a : ℕ → Fin d → ℂ} {b : ℕ → Fin d → ℝ} {n : ℕ}
    {C C' : ℝ} {N₀ N₁ : ℕ}
    (ha : ∀ N : ℕ, N₀ ≤ N → ‖W N - X * diagonal (fun p ↦ w N p *
        Complex.exp (I * ∑ j ∈ Finset.range (n + 1), a j p * ((((N : ℝ)⁻¹) ^ j : ℝ) : ℂ))) * Y‖ ≤
        C * ((N : ℝ)⁻¹) ^ (n + 1))
    (hb : ∀ N : ℕ, N₁ ≤ N → ‖W N - X * diagonal (fun p ↦ w N p *
        Complex.exp (I * ((∑ j ∈ Finset.range (n + 1), b j p * ((N : ℝ)⁻¹) ^ j : ℝ) : ℂ))) * Y‖ ≤
        C' * ((N : ℝ)⁻¹) ^ (n + 1)) (p : Fin d) :
    Complex.exp (I * (a 0 p - b 0 p)) = 1 ∧ ∀ j, 1 ≤ j → j < n + 1 → a j p = b j p := by
  set c : ℕ → ℂ := fun j ↦ a j p - b j p with hc
  have key : ∀ N : ℕ, max N₀ N₁ ≤ N →
      ‖Complex.exp (I * ∑ j ∈ Finset.range (n + 1), c j * ((((N : ℝ)⁻¹) ^ j : ℝ) : ℂ)) - 1‖ ≤
        (C + C') * ((N : ℝ)⁻¹) ^ (n + 1) := by
    intro N hN
    set α : ℂ := ∑ j ∈ Finset.range (n + 1), a j p * ((((N : ℝ)⁻¹) ^ j : ℝ) : ℂ)
    set β : ℝ := ∑ j ∈ Finset.range (n + 1), b j p * ((N : ℝ)⁻¹) ^ j
    set u : Fin d → ℂ := fun q ↦ w N q *
      Complex.exp (I * ∑ j ∈ Finset.range (n + 1), a j q * ((((N : ℝ)⁻¹) ^ j : ℝ) : ℂ))
    set v : Fin d → ℂ := fun q ↦ w N q *
      Complex.exp (I * ((∑ j ∈ Finset.range (n + 1), b j q * ((N : ℝ)⁻¹) ^ j : ℝ) : ℂ))
    have huv : ‖u p - v p‖ ≤ (C + C') * ((N : ℝ)⁻¹) ^ (n + 1) := by
      have h1 : ‖u p - v p‖ ≤ ‖X * diagonal (fun q ↦ u q - v q) * Y‖ :=
        (norm_le_norm_diagonal (fun q ↦ u q - v q) p).trans (norm_diag_le_of_frames hX hY _)
      have h2 : X * diagonal (fun q ↦ u q - v q) * Y =
          (W N - X * diagonal v * Y) - (W N - X * diagonal u * Y) := by
        rw [← diagonal_sub, Matrix.mul_sub, Matrix.sub_mul]
        abel
      rw [h2] at h1
      refine h1.trans ((norm_sub_le _ _).trans ?_)
      rw [add_mul, add_comm (C * _)]
      exact add_le_add (hb N (le_of_max_le_right hN)) (ha N (le_of_max_le_left hN))
    have hcs : ∑ j ∈ Finset.range (n + 1), c j * ((((N : ℝ)⁻¹) ^ j : ℝ) : ℂ) = α - (β : ℂ) := by
      simp only [hc, α, β, sub_mul, Finset.sum_sub_distrib]
      push_cast
      rfl
    have hvu : u p - v p = w N p * Complex.exp (I * (β : ℂ)) *
        (Complex.exp (I * (α - (β : ℂ))) - 1) := by
      show w N p * Complex.exp (I * α) - w N p * Complex.exp (I * (β : ℂ)) = _
      have e : Complex.exp (I * α) = Complex.exp (I * (β : ℂ)) * Complex.exp (I * (α - (β : ℂ))) := by
        rw [← Complex.exp_add]; ring_nf
      rw [e]
      ring
    have hβ : ‖Complex.exp (I * (β : ℂ))‖ = 1 := Complex.norm_exp_I_mul_ofReal _
    rw [hvu, norm_mul, norm_mul, hw, hβ, one_mul, one_mul] at huv
    rw [hcs]
    exact huv
  obtain ⟨h0, hj⟩ := phase_coeff_unique_complex c (C + C') (max N₀ N₁) key
  exact ⟨h0, fun j hj1 hjn ↦ sub_eq_zero.mp (hj j hj1 hjn)⟩

/-- **Two eigenframes differ by a diagonal unitary.** If `H B = B diag(λ)` and `B' diag(λ) B'† = H` with `B`,
`B'` unitary and `λ` injective, then `B' = B diag(g)` with `|g_p| = 1`. -/
theorem eigenframe_diag_phase {H B B' : 𝕄} {lam : Fin d → ℝ} (hlam : Function.Injective lam)
    (hBu : star B * B = 1) (hBu' : B * star B = 1) (hB'u : B'ᴴ * B' = 1)
    (hHB : H * B = B * diagonal (fun p ↦ (lam p : ℂ)))
    (hHB' : B' * diagonal (fun p ↦ (lam p : ℂ)) * B'ᴴ = H) :
    ∃ g : Fin d → ℂ, (∀ p, ‖g p‖ = 1) ∧ B' = B * diagonal g := by
  set Λ : 𝕄 := diagonal (fun p ↦ (lam p : ℂ))
  set M : 𝕄 := star B * B' with hM
  have hB'M : B' = B * M := by rw [hM, ← Matrix.mul_assoc, hBu', Matrix.one_mul]
  have h1 : star B * H = Λ * star B := by
    have := congrArg (fun Z ↦ star B * Z * star B) hHB
    simp only [Matrix.mul_assoc, hBu', Matrix.mul_one] at this
    rw [← Matrix.mul_assoc, hBu, Matrix.one_mul] at this
    exact this
  have h2 : H * B' = B' * Λ := by
    rw [← hHB', Matrix.mul_assoc, Matrix.mul_assoc, hB'u, Matrix.mul_one]
  have hcomm : Λ * M = M * Λ := by
    calc Λ * M = star B * H * B' := by rw [h1, hM, Matrix.mul_assoc]
      _ = M * Λ := by rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc]
  have hdiag : M = diagonal (fun p ↦ M p p) := by
    ext p q
    by_cases hpq : p = q
    · subst hpq; simp
    · have := congrFun (congrFun hcomm p) q
      simp only [Λ, diagonal_mul, mul_diagonal] at this
      have hne : (lam p : ℂ) - lam q ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast fun h ↦ hpq (hlam h))
      rw [diagonal_apply_ne _ hpq]
      have : ((lam p : ℂ) - lam q) * M p q = 0 := by rw [sub_mul]; rw [this]; ring
      exact (mul_eq_zero.mp this).resolve_left hne
  have hMu : star M * M = 1 := by
    rw [hM, Matrix.star_mul, star_star, Matrix.mul_assoc, ← Matrix.mul_assoc B (star B), hBu', Matrix.one_mul,
      Matrix.star_eq_conjTranspose]
    exact hB'u
  refine ⟨fun p ↦ M p p, fun p ↦ ?_, by rw [hB'M, ← hdiag]⟩
  have := congrFun (congrFun hMu p) p
  rw [hdiag, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_apply_eq,
    one_apply_eq] at this
  have hn : ‖M p p‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_inj, Complex.normSq_eq_conj_mul_self]
    simpa using this
  have h0 : 0 ≤ ‖M p p‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖M p p‖ - 1)]

end RoundedClocksExt
