/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDriftTwoFrame

/-!
# (F2e) at order two: a bound on `ω^{(2)}` with no gap and no dimension

normalform.tex prop:gapfree2. The kernel `𝒩(x)/x` of `ω^{(2)}` has a pole `1/(12x)` at `x = 0`, so the obvious bound
needs a gap. The pole is removed exactly by second-order perturbation theory: in the frame,
`((h₁)_pp)' = (h₂)_pp + 2 Σ_{q≠p} (h₁)_pq (h₁)_qp / x_pq` (`hasDerivWithinAt_frame_diag`), and at flat ends the left side
integrates to zero. What is left is the bounded kernel `𝒩(x)/x − 1/(12x)`.

* `driftKernelN_div_sub_bound`: for `η > 0` there is `C` with `|𝒩(x)/x − 1/(12x)| ≤ C` whenever `x ≠ 0` and
  `|x − 2πk| ≥ η` for every integer `k ≠ 0` (aliasing margin `η`; no lower bound on `|x|`).
* `nfDrift_two_bound_gapfree`: `|ω_p^{(2)}| ≤ M/24 + C(η) M²` when the `p`-th row and column of `h₁ = A⋆H'A` have
  `ℓ²` norm `≤ M` and `|(h₂)_pp| ≤ M`; `C` depends on `η` only (chosen before `d`, `H`, the frame and the spectrum).
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff Interval
open Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

/-- `|sin (r/2)| ≥ |r|/π` for `|r| ≤ π`. -/
theorem abs_sin_half_ge {r : ℝ} (hr : |r| ≤ π) : |r| / π ≤ |sin (r / 2)| := by
  have hπ := pi_pos
  rcases le_total 0 r with h | h
  · have := mul_le_sin (x := r / 2) (by linarith) (by rw [abs_of_nonneg h] at hr; linarith)
    have h0 : 0 ≤ 2 / π * (r / 2) := mul_nonneg (by positivity) (by linarith)
    rw [abs_of_nonneg h, abs_of_nonneg (h0.trans this)]
    calc r / π = 2 / π * (r / 2) := by field_simp
      _ ≤ _ := this
  · have := mul_le_sin (x := -r / 2) (by linarith) (by rw [abs_of_nonpos h] at hr; linarith)
    have hs : sin (-r / 2) = -sin (r / 2) := by rw [neg_div, sin_neg]
    rw [hs] at this
    have h0 : 0 ≤ 2 / π * (-r / 2) := mul_nonneg (by positivity) (by linarith)
    rw [abs_of_nonpos h, abs_of_nonpos (by linarith : sin (r / 2) ≤ 0)]
    calc -r / π = 2 / π * (-r / 2) := by field_simp
      _ ≤ _ := this

/-- **The kernel of `ω^{(2)}` minus its pole is bounded under an aliasing margin alone.** -/
theorem driftKernelN_div_sub_bound {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, x ≠ 0 → (∀ k : ℤ, k ≠ 0 → η ≤ |x - 2 * π * k|) →
      |driftKernelN x / x - 1 / (12 * x)| ≤ C := by
  have hπ := pi_pos
  set η' := min η 2 with hη'
  have hη'0 : 0 < η' := lt_min hη (by norm_num)
  refine ⟨1 + π / η', by positivity, fun x hx hm ↦ ?_⟩
  rcases le_or_gt |x| 2 with hx2 | hx2
  · -- small `x`: Taylor bounds for `sin`, `cos` at `y = x/2`
    set y := x / 2 with hy
    have hy0 : y ≠ 0 := by simp [y, hx]
    have hy1 : |y| ≤ 1 := by rw [hy, abs_div]; norm_num; linarith
    have hya : 0 < |y| := abs_pos.mpr hy0
    have es := sin_bound hy1
    have ec := cos_bound hy1
    have hy3 : |y ^ 3| = |y| ^ 3 := abs_pow y 3
    have hy4 : |y| ^ 4 ≤ |y| ^ 3 := pow_le_pow_of_le_one (abs_nonneg _) hy1 (by norm_num)
    have hy5 : |y| ^ 5 ≤ |y| ^ 4 := pow_le_pow_of_le_one (abs_nonneg _) hy1 (by norm_num)
    have hy2 : |y| ^ 2 ≤ |y| := by nlinarith
    -- `|sin y| ≥ |y|/2`
    have hsl : |y| / 2 ≤ |sin y| := by
      have h1 : |y - y ^ 3 / 6| ≥ |y| - |y| ^ 3 / 6 := by
        have := abs_sub_abs_le_abs_sub y (y ^ 3 / 6)
        have e3 : |y ^ 3 / 6| = |y| ^ 3 / 6 := by rw [abs_div, hy3]; norm_num
        rw [e3] at this; linarith
      have h2 := abs_sub_abs_le_abs_sub (y - y ^ 3 / 6) (sin y)
      rw [abs_sub_comm (y - y ^ 3 / 6)] at h2
      nlinarith [pow_le_pow_of_le_one (abs_nonneg y) hy1 (show 2 ≤ 3 by norm_num)]
    have hs0 : sin y ≠ 0 := by
      intro h; rw [h, abs_zero] at hsl; linarith
    set E := sin y - y * cos y - y ^ 2 / 3 * sin y with hE
    have hkey : driftKernelN x / x - 1 / (12 * x) = E / (8 * y ^ 3 * sin y) := by
      have hx' : x = 2 * y := by simp [y]; ring
      rw [driftKernelN, hx', show 2 * y / 2 = y by ring]
      field_simp
      ring
    have hEb : |E| ≤ |y| ^ 4 / 4 := by
      have e : E = (sin y - (y - y ^ 3 / 6)) * (1 - y ^ 2 / 3) - y * (cos y - (1 - y ^ 2 / 2)) + y ^ 5 / 18 := by
        simp only [hE]; ring
      rw [e]
      have a1 : |(sin y - (y - y ^ 3 / 6)) * (1 - y ^ 2 / 3)| ≤ |y| ^ 4 * (5 / 96) := by
        rw [abs_mul]
        have : |1 - y ^ 2 / 3| ≤ 1 := by
          rw [abs_le]; constructor <;> nlinarith [sq_abs y, sq_nonneg y]
        calc _ ≤ |y| ^ 4 * (5 / 96) * 1 := mul_le_mul es this (abs_nonneg _) (by positivity)
          _ = _ := by ring
      have a2 : |y * (cos y - (1 - y ^ 2 / 2))| ≤ |y| ^ 4 * (5 / 96) := by
        rw [abs_mul]
        calc _ ≤ 1 * (|y| ^ 4 * (5 / 96)) := mul_le_mul hy1 ec (abs_nonneg _) (by norm_num)
          _ = _ := by ring
      have a3 : |y ^ 5 / 18| ≤ |y| ^ 4 / 18 := by
        rw [abs_div, abs_pow]; norm_num; linarith
      calc _ ≤ |(sin y - (y - y ^ 3 / 6)) * (1 - y ^ 2 / 3) - y * (cos y - (1 - y ^ 2 / 2))| + |y ^ 5 / 18| :=
            abs_add_le _ _
        _ ≤ |(sin y - (y - y ^ 3 / 6)) * (1 - y ^ 2 / 3)| + |y * (cos y - (1 - y ^ 2 / 2))| + |y ^ 5 / 18| := by
            gcongr; exact abs_sub _ _
        _ ≤ _ := by nlinarith [pow_pos hya 4]
    rw [hkey, abs_div, div_le_iff₀ (abs_pos.mpr (by positivity))]
    have hd : |8 * y ^ 3 * sin y| = 8 * |y| ^ 3 * |sin y| := by
      rw [abs_mul, abs_mul, abs_pow]; norm_num
    rw [hd]
    have h8 : |y| ^ 4 / 4 ≤ 8 * |y| ^ 3 * |sin y| / 16 := by
      have := mul_le_mul_of_nonneg_left hsl (by positivity : (0 : ℝ) ≤ 8 * |y| ^ 3)
      nlinarith
    have hC : (1 : ℝ) / 16 ≤ 1 + π / η' := by
      have : 0 ≤ π / η' := by positivity
      linarith
    calc |E| ≤ 8 * |y| ^ 3 * |sin y| / 16 := hEb.trans h8
      _ = 1 / 16 * (8 * |y| ^ 3 * |sin y|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC (by positivity)
  · -- large `x`: reduce mod `2π`, use the margin
    set k : ℤ := round (x / (2 * π)) with hk
    set r := x - 2 * π * k with hr
    have hrπ : |r| ≤ π := by
      have h := abs_sub_round (x / (2 * π))
      have e : r = 2 * π * (x / (2 * π) - round (x / (2 * π))) := by simp only [hr, hk]; field_simp
      rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      nlinarith
    have hrη : η' ≤ |r| := by
      by_cases hk0 : k = 0
      · have : r = x := by simp [hr, hk0]
        rw [this]; exact (min_le_right _ _).trans hx2.le
      · exact (min_le_left _ _).trans (hm k hk0)
    have hsx : |sin (x / 2)| = |sin (r / 2)| := by
      have : x / 2 = r / 2 + k * π := by simp only [hr]; ring
      rw [this, sin_add_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]
    have hsl : η' / π ≤ |sin (x / 2)| := by
      rw [hsx]; exact (div_le_div_of_nonneg_right hrη hπ.le).trans (abs_sin_half_ge hrπ)
    have hsp : 0 < |sin (x / 2)| := lt_of_lt_of_le (by positivity) hsl
    have hct : |cos (x / 2) / sin (x / 2)| ≤ π / η' := by
      rw [abs_div, div_le_iff₀ hsp]
      calc |cos (x / 2)| ≤ 1 := abs_cos_le_one _
        _ = π / η' * (η' / π) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hsl (by positivity)
    set t := cos (x / 2) / sin (x / 2)
    set u := |x|⁻¹ with hu
    have hu0 : 0 < u := by positivity
    have hu2 : u ≤ 1 / 2 := by rw [hu]; rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num; linarith
    have e : driftKernelN x / x - 1 / (12 * x) = x⁻¹ ^ 3 - t / 2 * x⁻¹ ^ 2 - 1 / 12 * x⁻¹ := by
      rw [driftKernelN]; field_simp; ring
    rw [e]
    have hxi : |x⁻¹| = u := by rw [abs_inv]
    calc |x⁻¹ ^ 3 - t / 2 * x⁻¹ ^ 2 - 1 / 12 * x⁻¹|
        ≤ |x⁻¹ ^ 3| + |t / 2 * x⁻¹ ^ 2| + |1 / 12 * x⁻¹| := by
          refine (abs_sub _ _).trans ?_; gcongr; exact abs_sub _ _
      _ = u ^ 3 + |t| / 2 * u ^ 2 + 1 / 12 * u := by
          rw [abs_pow, abs_mul, abs_mul, abs_div, abs_pow, hxi]; norm_num
      _ ≤ 1 / 8 + π / η' / 2 * (1 / 4) + 1 / 12 * (1 / 2) := by
          have h3 : u ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ hu0.le hu2 3
          have h2 : u ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ hu0.le hu2 2
          have ht0 : 0 ≤ |t| := abs_nonneg _
          have h2' : u ^ 2 ≤ 1 / 4 := by norm_num at h2; linarith
          have h3' : u ^ 3 ≤ 1 / 8 := by norm_num at h3; linarith
          have ht2 : |t| / 2 ≤ π / η' / 2 := by linarith
          have : |t| / 2 * u ^ 2 ≤ π / η' / 2 * (1 / 4) :=
            mul_le_mul ht2 h2' (by positivity) (by positivity)
          linarith
      _ ≤ 1 + π / η' := by
          have : 0 ≤ π / η' := by positivity
          linarith

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **(F2e) at order two, gap-free and dimension-free (normalform.tex prop:gapfree2).** Fix an aliasing margin
`η > 0`. There is `C = C(η)` such that for every dimension `d`, every family satisfying the hypotheses of
`nfDrift_two_eq` (smooth unitary eigenframe, simple spectrum, non-aliasing, `H'(0) = H'(1) = 0`) whose transitions out
of `p` keep the margin `|λ_p − λ_q − 2πk| ≥ η` (`k ≠ 0`), and whose frame data satisfy `Σ_q |(h₁)_pq|² ≤ M²`,
`Σ_q |(h₁)_qp|² ≤ M²` (i.e. `‖H'ψ_p‖, ‖ψ_p⋆H'‖ ≤ M`) and `|(h₂)_pp| ≤ M` on `[0,1]`:
`|ω_p^{(2)}| ≤ M/24 + C M²`. No lower bound on the gaps `|λ_p − λ_q|` is assumed. -/
theorem nfDrift_two_bound_gapfree {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) (H A : ℝ → Matrix (Fin d) (Fin d) ℂ) (lam : Fin d → ℝ → ℝ) (M : ℝ) (p : Fin d),
      ContDiffOn ℝ ∞ H (Icc 0 1) → ContDiffOn ℝ ∞ A (Icc 0 1) → (∀ q, ContDiffOn ℝ ∞ (lam q) (Icc 0 1)) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ a b, a ≠ b → lam a s ≠ lam b s) →
      (∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1) → (∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1) →
      (∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun q ↦ ((lam q s : ℝ) : ℂ))) →
      (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s))) →
      derivWithin H (Icc 0 1) 0 = 0 → derivWithin H (Icc 0 1) 1 = 0 →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ q, q ≠ p → ∀ k : ℤ, k ≠ 0 → η ≤ |lam p s - lam q s - 2 * π * k|) →
      0 ≤ M →
      (∀ s ∈ Icc (0 : ℝ) 1, ∑ q, ‖(star (A s) * derivWithin H (Icc 0 1) s * A s) p q‖ ^ 2 ≤ M ^ 2) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∑ q, ‖(star (A s) * derivWithin H (Icc 0 1) s * A s) q p‖ ^ 2 ≤ M ^ 2) →
      (∀ s ∈ Icc (0 : ℝ) 1, ‖(star (A s) * iteratedDerivWithin 2 H (Icc 0 1) s * A s) p p‖ ≤ M) →
      ‖nfDrift lam A (PhiOn (Icc 0 1) H) p 2‖ ≤ M / 24 + C * M ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := driftKernelN_div_sub_bound hη
  refine ⟨C, hC0, fun d H A lam M p hHs hAs hlam hsep hAu hAu' hHA hunit hflat0 hflat1 hmar hM hrow hcol hM2 ↦ ?_⟩
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hbd : 0 ≤ M / 24 + C * M ^ 2 := by positivity
  set F : ℝ → ℂ := fun t ↦ (star (A t) * derivWithin H (Icc 0 1) t * A t) p p with hFdef
  set f : ℝ → ℂ := fun s ↦ (star (A s) * iteratedDerivWithin 2 H (Icc 0 1) s * A s) p p +
    ∑ q, (if q = p then 0 else 2 * ((star (A s) * derivWithin H (Icc 0 1) s * A s) p q *
      (star (A s) * derivWithin H (Icc 0 1) s * A s) q p) / ((lam p s - lam q s : ℝ) : ℂ)) with hfdef
  set g : ℝ → ℂ := fun s ↦ ∑ q, (if q = p then 0 else
      (star (A s) * derivWithin H (Icc 0 1) s * A s) p q * (star (A s) * derivWithin H (Icc 0 1) s * A s) q p *
        ((driftKernelN (lam p s - lam q s) / (lam p s - lam q s) : ℝ) : ℂ)) with hgdef
  have hFd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F (f s) (Icc 0 1) s := fun s hs ↦
    hasDerivWithinAt_frame_diag hHs hAs hAu hAu' hHA hs (hsep s hs) p
  have hFs : ContDiffOn ℝ ∞ F (Icc 0 1) := by
    have hH' : ContDiffOn ℝ ∞ (derivWithin H (Icc 0 1)) (Icc 0 1) := hHs.derivWithin hD (by simp)
    exact ((entryCLM p p).restrictScalars ℝ).contDiff.comp_contDiffOn (((contDiffOn_star' hAs).mul hH').mul hAs)
  have hfc : ContinuousOn f (Icc 0 1) := by
    have hc := (hFs.derivWithin hD (m := 0) (by simp)).continuousOn
    refine hc.congr fun s hs ↦ ?_
    exact ((hFd s hs).derivWithin (hD s hs)).symm
  have hint : (∫ s in (0 : ℝ)..1, f s) = 0 := by
    rw [← antideriv_one_eq_integral hfc (by simp [F, hflat0]) hFd]
    simp [F, hflat1]
  have hω : nfDrift lam A (PhiOn (Icc 0 1) H) p 2 = -∫ s in (0 : ℝ)..1, g s :=
    nfDrift_two_eq hHs hAs hlam hsep hAu hAu' hHA hunit hflat0 hflat1 p
  rw [hω, norm_neg]
  by_cases hgi : IntervalIntegrable g volume 0 1
  swap
  · rw [intervalIntegral.integral_undef hgi, norm_zero]; exact hbd
  have hfi : IntervalIntegrable f volume 0 1 := hfc.intervalIntegrable_of_Icc zero_le_one
  have hsplit : (∫ s in (0 : ℝ)..1, g s) = ∫ s in (0 : ℝ)..1, (g s - (1 / 24 : ℂ) * f s) := by
    rw [intervalIntegral.integral_sub hgi (hfi.const_mul _), intervalIntegral.integral_const_mul, hint, mul_zero,
      sub_zero]
  rw [hsplit]
  have hpt : ∀ s ∈ Ι (0 : ℝ) 1, ‖g s - (1 / 24 : ℂ) * f s‖ ≤ M / 24 + C * M ^ 2 := by
    intro s hs'
    have hs : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (by simpa using hs')
    set h1 := star (A s) * derivWithin H (Icc 0 1) s * A s
    have e : g s - (1 / 24 : ℂ) * f s = -(1 / 24 : ℂ) * (star (A s) * iteratedDerivWithin 2 H (Icc 0 1) s * A s) p p +
        ∑ q, (if q = p then 0 else h1 p q * h1 q p *
          ((driftKernelN (lam p s - lam q s) / (lam p s - lam q s) - 1 / (12 * (lam p s - lam q s)) : ℝ) : ℂ)) := by
      have hterm : ∀ q, (if q = p then (0 : ℂ) else h1 p q * h1 q p *
          ((driftKernelN (lam p s - lam q s) / (lam p s - lam q s) - 1 / (12 * (lam p s - lam q s)) : ℝ) : ℂ)) =
          (if q = p then 0 else h1 p q * h1 q p * ((driftKernelN (lam p s - lam q s) / (lam p s - lam q s) : ℝ) : ℂ)) -
          (1 / 24 : ℂ) * (if q = p then 0 else 2 * (h1 p q * h1 q p) / ((lam p s - lam q s : ℝ) : ℂ)) := by
        intro q
        by_cases hqp : q = p
        · simp [hqp]
        have hx : lam p s - lam q s ≠ 0 := sub_ne_zero.mpr (hsep s hs p q (Ne.symm hqp))
        have hxC : ((lam p s - lam q s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
        simp only [if_neg hqp]
        push_cast
        field_simp
        ring
      rw [Finset.sum_congr rfl fun q _ ↦ hterm q, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [g, f, h1]
      ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have t1 : ‖-(1 / 24 : ℂ) * (star (A s) * iteratedDerivWithin 2 H (Icc 0 1) s * A s) p p‖ ≤ M / 24 := by
      rw [norm_mul, norm_neg]
      have : ‖(1 / 24 : ℂ)‖ = 1 / 24 := by norm_num
      rw [this]; linarith [hM2 s hs]
    have t2 : ‖∑ q, (if q = p then 0 else h1 p q * h1 q p *
          ((driftKernelN (lam p s - lam q s) / (lam p s - lam q s) - 1 / (12 * (lam p s - lam q s)) : ℝ) : ℂ))‖ ≤
        C * M ^ 2 := by
      refine (norm_sum_le _ _).trans ?_
      have hq : ∀ q, ‖(if q = p then 0 else h1 p q * h1 q p *
          ((driftKernelN (lam p s - lam q s) / (lam p s - lam q s) - 1 / (12 * (lam p s - lam q s)) : ℝ) : ℂ))‖ ≤
          C * ((‖h1 p q‖ ^ 2 + ‖h1 q p‖ ^ 2) / 2) := by
        intro q
        by_cases hqp : q = p
        · simp only [if_pos hqp, norm_zero]; positivity
        have hx : lam p s - lam q s ≠ 0 := sub_ne_zero.mpr (hsep s hs p q (Ne.symm hqp))
        have hk : ∀ k : ℤ, k ≠ 0 → η ≤ |lam p s - lam q s - 2 * π * k| := hmar s hs q hqp
        rw [if_neg hqp, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hb := hC _ hx hk
        have hab : ‖h1 p q‖ * ‖h1 q p‖ ≤ (‖h1 p q‖ ^ 2 + ‖h1 q p‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖h1 p q‖ - ‖h1 q p‖)]
        calc ‖h1 p q‖ * ‖h1 q p‖ * |_| ≤ (‖h1 p q‖ ^ 2 + ‖h1 q p‖ ^ 2) / 2 * C :=
              mul_le_mul hab hb (abs_nonneg _) (by positivity)
          _ = _ := by ring
      refine (Finset.sum_le_sum fun q _ ↦ hq q).trans ?_
      rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
      have := hrow s hs
      have := hcol s hs
      have : (∑ q, ‖h1 p q‖ ^ 2 + ∑ q, ‖h1 q p‖ ^ 2) / 2 ≤ M ^ 2 := by linarith
      exact mul_le_mul_of_nonneg_left this hC0
    linarith
  have := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  simpa using this

end RoundedClocksExt
