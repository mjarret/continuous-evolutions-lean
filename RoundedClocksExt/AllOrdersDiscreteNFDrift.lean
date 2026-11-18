/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDiscreteNFLog

/-!
# Target G3: the drift phases as integrals (Riemann-sum step)

`dnf_clock_log` writes the clock as the eigenframe times `diag(∏_k e^{−iλ_p(k/N)} e^{i Im Σ_m N^{−m} ℓ_{m,p}(k/N)})`
up to `C N^{−K}`. When each coefficient `ℓ_{m,p}` is smooth with `ℓ(1) = ℓ(0)` and its derivatives of orders
`1..K` agree at `0` and `1` (flat ends), the Riemann sums are integrals up to `C N^{−K}` (`riemann_flat`), so the
phase accumulated by the `p`-th eigenvector is

  `∏_k e^{−iλ_p(k/N)} · exp(i Σ_{m ≤ K} N^{1−m} Im ∫₀¹ ℓ_{m,p})`,

an explicit expression: the `m`-th drift number of the discrete normal form is `Im ∫₀¹ ℓ_{m,p}`.

* `riemann_flat_family`: the Riemann step for `Σ_m N^{−m} f_m`;
* `prod_phase_riemann`: the corresponding statement for the products of phases;
* `dnf_clock_drift`: the clock estimate with integrated drift phases.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators
open Complex Set
open scoped ContDiff

noncomputable section

namespace RoundedClocksExt

/-- The Riemann-sum step for a finite family weighted by `N^{−m}`. -/
theorem riemann_flat_family (K : ℕ) (f : ℕ → ℝ → ℂ) (hf : ∀ m ∈ Finset.range (K + 1), ContDiff ℝ ∞ (f m))
    (h0 : ∀ m ∈ Finset.range (K + 1), f m 1 = f m 0)
    (hflat : ∀ m ∈ Finset.range (K + 1), ∀ j, 1 ≤ j → j ≤ K → iteratedDeriv j (f m) 1 = iteratedDeriv j (f m) 0) :
    ∃ C, ∀ N : ℕ, 0 < N →
      ‖∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (K + 1), ((1 / N : ℝ) : ℂ) ^ m * f m ((k : ℝ) / N) -
        ∑ m ∈ Finset.range (K + 1), ((1 / N : ℝ) : ℂ) ^ m * ((N : ℂ) * ∫ x in (0 : ℝ)..1, f m x)‖ ≤
        C / (N : ℝ) ^ K := by
  have hR : ∀ m ∈ Finset.range (K + 1), ∃ C, ∀ N : ℕ, 0 < N →
      ‖∑ k ∈ Finset.range N, f m ((k : ℝ) / N) - (N : ℂ) * ∫ x in (0 : ℝ)..1, f m x‖ ≤ C / (N : ℝ) ^ K :=
    fun m hm ↦ riemann_flat (hf m hm) K (h0 m hm) (hflat m hm)
  choose! C hC using hR
  refine ⟨∑ m ∈ Finset.range (K + 1), max (C m) 0, fun N hN ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have e : ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (K + 1), ((1 / N : ℝ) : ℂ) ^ m * f m ((k : ℝ) / N) -
      ∑ m ∈ Finset.range (K + 1), ((1 / N : ℝ) : ℂ) ^ m * ((N : ℂ) * ∫ x in (0 : ℝ)..1, f m x) =
      ∑ m ∈ Finset.range (K + 1), ((1 / N : ℝ) : ℂ) ^ m *
        (∑ k ∈ Finset.range N, f m ((k : ℝ) / N) - (N : ℂ) * ∫ x in (0 : ℝ)..1, f m x) := by
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_sub, Finset.mul_sum]
  rw [e, Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hp : (1 / N : ℝ) ^ m ≤ 1 := pow_le_one₀ (by positivity) (by rw [div_le_one hNpos]; exact_mod_cast hN)
  have hb := hC m hm N hN
  have hb' : C m / (N : ℝ) ^ K ≤ max (C m) 0 / (N : ℝ) ^ K :=
    div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  calc (1 / N : ℝ) ^ m * ‖_‖ ≤ 1 * (max (C m) 0 / (N : ℝ) ^ K) :=
        mul_le_mul hp (hb.trans hb') (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- **Phases as integrals.** Under the hypotheses of `riemann_flat_family`, for any phases `e_k` of modulus one,
`∏_k e_k e^{i Im Σ_m N^{−m} f_m(k/N)} = (∏_k e_k) exp(i Im Σ_m N^{1−m} ∫₀¹ f_m)` up to `C N^{−K}`. -/
theorem prod_phase_riemann (K : ℕ) (f : ℕ → ℝ → ℂ) (hf : ∀ m ∈ Finset.range (K + 1), ContDiff ℝ ∞ (f m))
    (h0 : ∀ m ∈ Finset.range (K + 1), f m 1 = f m 0)
    (hflat : ∀ m ∈ Finset.range (K + 1), ∀ j, 1 ≤ j → j ≤ K → iteratedDeriv j (f m) 1 = iteratedDeriv j (f m) 0) :
    ∃ C, ∀ N : ℕ, 0 < N → ∀ e : ℕ → ℂ, (∀ k, ‖e k‖ = 1) →
      ‖∏ k ∈ Finset.range N, (e k * exp (I * ((∑ m ∈ Finset.range (K + 1),
            ((1 / N : ℝ) : ℂ) ^ m * f m ((k : ℝ) / N)).im : ℂ))) -
        (∏ k ∈ Finset.range N, e k) * exp (I * ((∑ m ∈ Finset.range (K + 1),
            ((1 / N : ℝ) : ℂ) ^ m * ((N : ℂ) * ∫ x in (0 : ℝ)..1, f m x)).im : ℂ))‖ ≤ C / (N : ℝ) ^ K := by
  obtain ⟨C, hC⟩ := riemann_flat_family K f hf h0 hflat
  refine ⟨C, fun N hN e he ↦ ?_⟩
  set a := ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (K + 1), ((1 / N : ℝ) : ℂ) ^ m * f m ((k : ℝ) / N)
  set b := ∑ m ∈ Finset.range (K + 1), ((1 / N : ℝ) : ℂ) ^ m * ((N : ℂ) * ∫ x in (0 : ℝ)..1, f m x)
  have hprod : ∏ k ∈ Finset.range N, (e k * exp (I * ((∑ m ∈ Finset.range (K + 1),
      ((1 / N : ℝ) : ℂ) ^ m * f m ((k : ℝ) / N)).im : ℂ))) =
      (∏ k ∈ Finset.range N, e k) * exp (I * (a.im : ℂ)) := by
    rw [Finset.prod_mul_distrib, Complex.im_sum, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  rw [hprod, ← mul_sub, norm_mul, norm_prod, Finset.prod_eq_one (fun k _ ↦ he k), one_mul]
  refine (norm_exp_I_sub_exp_I_le _ _).trans ?_
  rw [← Complex.sub_im]
  exact (Complex.abs_im_le_norm _).trans (hC N hN)

section Clock

open scoped Matrix.Norms.L2Operator
open Matrix

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **The clock with integrated drift phases.** Hypotheses of `dnf_clock_log`, and for every `p` and `m ≤ K`
the explicit coefficient `ℓ_{m,p}(s)` (`logCoef` of `a_l = (D_l(s))_pp`) is smooth with equal values and equal
derivatives of orders `1..K` at `0` and `1`. Then for all large `N`
`‖V_N A(0) B̃_0 − A(1) B̃_N diag(∏_k e^{−iλ_p(k/N)} · exp(i Im Σ_{m≤K} N^{1−m} ∫₀¹ ℓ_{m,p}))‖ ≤ C N^{−K}`. -/
theorem dnf_clock_drift (lam : Fin d → ℝ → ℝ) (hlam : ∀ p, Continuous (lam p)) {A : ℝ → 𝕄} {K : ℕ}
    (hAu : ∀ s, (A s)ᴴ * A s = 1) (hA : ContDiff ℝ (K + 1) A)
    (hY : ∀ k ∈ Finset.range (K + 1), ContDiff ℝ (K + 1) (dnfY lam (dnfOverlap A) k))
    (hNA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1)
    (hℓ : ∀ p, ∀ m ∈ Finset.range (K + 1), ContDiff ℝ ∞ (fun s ↦ logCoef (fun l ↦ dnfD lam (dnfOverlap A) l s p p) K m))
    (hℓ0 : ∀ p, ∀ m ∈ Finset.range (K + 1),
      logCoef (fun l ↦ dnfD lam (dnfOverlap A) l 1 p p) K m = logCoef (fun l ↦ dnfD lam (dnfOverlap A) l 0 p p) K m)
    (hℓflat : ∀ p, ∀ m ∈ Finset.range (K + 1), ∀ j, 1 ≤ j → j ≤ K →
      iteratedDeriv j (fun s ↦ logCoef (fun l ↦ dnfD lam (dnfOverlap A) l s p p) K m) 1 =
        iteratedDeriv j (fun s ↦ logCoef (fun l ↦ dnfD lam (dnfOverlap A) l s p p) K m) 0) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ‖stepProd (fun k ↦ A ((k : ℝ) / N) * diagonal (fun p ↦ Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ))) *
            (A ((k : ℝ) / N))ᴴ) N *
          (A 0 * colNormalize (dnfGauge lam A K (1 / N) 0)) -
        A 1 * colNormalize (dnfGauge lam A K (1 / N) 1) *
          diagonal (fun p ↦ (∏ k ∈ Finset.range N, Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ))) *
            exp (I * ((∑ m ∈ Finset.range (K + 1), ((1 / N : ℝ) : ℂ) ^ m * ((N : ℂ) *
              ∫ x in (0 : ℝ)..1, logCoef (fun l ↦ dnfD lam (dnfOverlap A) l x p p) K m)).im : ℂ)))‖ ≤
        C / (N : ℝ) ^ K := by
  obtain ⟨C1, N1, h1⟩ := dnf_clock_log lam hlam hAu hA hY hNA
  have hR : ∀ p, ∃ C, ∀ N : ℕ, 0 < N → ∀ e : ℕ → ℂ, (∀ k, ‖e k‖ = 1) →
      ‖∏ k ∈ Finset.range N, (e k * exp (I * ((∑ m ∈ Finset.range (K + 1),
            ((1 / N : ℝ) : ℂ) ^ m * logCoef (fun l ↦ dnfD lam (dnfOverlap A) l ((k : ℝ) / N) p p) K m).im : ℂ))) -
        (∏ k ∈ Finset.range N, e k) * exp (I * ((∑ m ∈ Finset.range (K + 1),
            ((1 / N : ℝ) : ℂ) ^ m * ((N : ℂ) * ∫ x in (0 : ℝ)..1,
              logCoef (fun l ↦ dnfD lam (dnfOverlap A) l x p p) K m)).im : ℂ))‖ ≤ C / (N : ℝ) ^ K :=
    fun p ↦ prod_phase_riemann K (fun m s ↦ logCoef (fun l ↦ dnfD lam (dnfOverlap A) l s p p) K m)
      (hℓ p) (hℓ0 p) (hℓflat p)
  choose C2 hC2 using hR
  obtain ⟨M, hM⟩ := dnfGauge_sub_one_le hY
  set C3 := ∑ p, max (C2 p) 0
  refine ⟨C1 + 3 * C3, max N1 (⌈2 * M⌉₊ + 1), fun N hN ↦ ?_⟩
  have hN1 : N1 ≤ N := le_trans (le_max_left _ _) hN
  have hN3 : ⌈2 * M⌉₊ + 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : 0 < N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  have hN2M : 2 * M ≤ N := by
    have := Nat.le_ceil (2 * M)
    have : ((⌈2 * M⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN3
    push_cast at this; linarith
  have hε1 : (1 / N : ℝ) ≤ 1 := by rw [div_le_one hNpos]; exact_mod_cast (show 1 ≤ N by omega)
  have hB : ‖dnfGauge lam A K (1 / N) 1 - 1‖ ≤ 1 / 2 := by
    refine (hM 1 ⟨zero_le_one, le_rfl⟩ (1 / N) (by positivity) hε1).trans ?_
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hNpos]; linarith
  have hA1 : ‖A 1‖ ≤ 1 := norm_le_one_of_unitary (mul_eq_one_comm.mp (hAu 1))
  have hB1 : ‖colNormalize (dnfGauge lam A K (1 / N) 1)‖ ≤ 3 := norm_colNormalize_le hB
  set e : ℕ → Fin d → ℂ := fun k p ↦ Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ))
  have he : ∀ p k, ‖e k p‖ = 1 := by
    intro p k; simp only [e]; rw [Complex.norm_exp]; simp
  set v : Fin d → ℂ := fun p ↦ ∏ k ∈ Finset.range N, (e k p *
      exp (I * ((∑ m ∈ Finset.range (K + 1), ((1 / N : ℝ) : ℂ) ^ m *
        logCoef (fun l ↦ dnfD lam (dnfOverlap A) l ((k : ℝ) / N) p p) K m).im : ℂ)))
  set w : Fin d → ℂ := fun p ↦ (∏ k ∈ Finset.range N, e k p) *
      exp (I * ((∑ m ∈ Finset.range (K + 1), ((1 / N : ℝ) : ℂ) ^ m * ((N : ℂ) *
        ∫ x in (0 : ℝ)..1, logCoef (fun l ↦ dnfD lam (dnfOverlap A) l x p p) K m)).im : ℂ))
  have hvw : ∀ p, ‖v p - w p‖ ≤ C3 / (N : ℝ) ^ K := by
    intro p
    refine (hC2 p N hN0 (fun k ↦ e k p) (he p)).trans ?_
    refine div_le_div_of_nonneg_right ((le_max_left (C2 p) 0).trans ?_) (by positivity)
    exact Finset.single_le_sum (f := fun p ↦ max (C2 p) 0) (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ p)
  have hdiag : ‖diagonal v - diagonal w‖ ≤ C3 / (N : ℝ) ^ K := by
    rw [Matrix.diagonal_sub]
    exact norm_diagonal_le _ (by positivity) hvw
  set X := stepProd (fun k ↦ A ((k : ℝ) / N) * diagonal (fun p ↦ Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ))) *
    (A ((k : ℝ) / N))ᴴ) N * (A 0 * colNormalize (dnfGauge lam A K (1 / N) 0))
  set Y := A 1 * colNormalize (dnfGauge lam A K (1 / N) 1)
  have h1' : ‖X - Y * diagonal v‖ ≤ C1 / (N : ℝ) ^ K := h1 N hN1
  have hsplit : X - Y * diagonal w = (X - Y * diagonal v) + Y * (diagonal v - diagonal w) := by
    rw [Matrix.mul_sub]; abel
  change ‖X - Y * diagonal w‖ ≤ _
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have hY' : ‖Y * (diagonal v - diagonal w)‖ ≤ 3 * (C3 / (N : ℝ) ^ K) := by
    refine (norm_mul_le _ _).trans ?_
    refine mul_le_mul ((norm_mul_le _ _).trans ?_) hdiag (norm_nonneg _) (by norm_num)
    nlinarith [norm_nonneg (A 1), norm_nonneg (colNormalize (dnfGauge lam A K (1 / N) 1))]
  calc _ ≤ C1 / (N : ℝ) ^ K + 3 * (C3 / (N : ℝ) ^ K) := add_le_add h1' hY'
    _ = (C1 + 3 * C3) / (N : ℝ) ^ K := by ring

end Clock

end RoundedClocksExt
