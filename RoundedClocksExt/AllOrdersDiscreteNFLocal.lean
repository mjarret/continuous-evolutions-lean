/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDiscreteNFSmooth

/-!
# Target G3: non-aliasing on `[0,1]` only

`dnf_unitProduct_smooth` asks for non-aliasing at every `s ∈ ℝ`, because the gauge coefficients are global functions.
Here non-aliasing is asked only on `[0,1]`. Non-aliasing is an open condition, so it holds on some `[−δ, 1+δ]`;
a smooth map `ψ` equal to the identity on `[0,1]` with values in `[−δ, 1+δ]` reparametrizes the data so that the
reparametrized data is non-aliased everywhere and still diagonalizes `H` on `[0,1]`.

* `exists_smooth_clamp`: the map `ψ`;
* `exists_na_cthickening`: non-aliasing on `[0,1]` spreads to `[−δ, 1+δ]`;
* `dnf_unitProduct_localNA`: the unit-step clock estimate under non-aliasing on `[0,1]` only.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- A smooth map that is the identity on `[0,1]` and takes values in `[−δ, 1+δ]`. -/
theorem exists_smooth_clamp {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ s ∈ Icc (0 : ℝ) 1, ψ s = s) ∧ ∀ s, ψ s ∈ Icc (-δ) (1 + δ) := by
  set χ : ℝ → ℝ := fun s ↦ smoothTransition ((s + δ) / δ) * smoothTransition ((1 + δ - s) / δ) with hχ
  refine ⟨fun s ↦ s * χ s, ?_, ?_, ?_⟩
  · have h1 : ContDiff ℝ ∞ fun s : ℝ ↦ smoothTransition ((s + δ) / δ) :=
      (Real.smoothTransition.contDiff (n := ⊤)).comp ((contDiff_id.add contDiff_const).div_const δ)
    have h2 : ContDiff ℝ ∞ fun s : ℝ ↦ smoothTransition ((1 + δ - s) / δ) :=
      (Real.smoothTransition.contDiff (n := ⊤)).comp ((contDiff_const.sub contDiff_id).div_const δ)
    exact contDiff_id.mul (h1.mul h2)
  · intro s ⟨h0, h1⟩
    have a : 1 ≤ (s + δ) / δ := by rw [le_div_iff₀ hδ]; linarith
    have b : 1 ≤ (1 + δ - s) / δ := by rw [le_div_iff₀ hδ]; linarith
    simp only [hχ, Real.smoothTransition.one_of_one_le a, Real.smoothTransition.one_of_one_le b, mul_one]
  · intro s
    have c0 : 0 ≤ χ s := mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
    have c1 : χ s ≤ 1 := mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
    by_cases hs : s ∈ Icc (-δ) (1 + δ)
    · obtain ⟨hs0, hs1⟩ := hs
      constructor
      · rcases le_total 0 s with h | h <;> nlinarith
      · rcases le_total 0 s with h | h <;> nlinarith
    · have hz : χ s = 0 := by
        simp only [mem_Icc, not_and_or, not_le] at hs
        rcases hs with h | h
        · simp only [hχ]
          rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le), zero_mul]
        · have e : (1 + δ - s) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
          simp only [hχ]
          rw [Real.smoothTransition.zero_of_nonpos e, mul_zero]
      simp only [hz, mul_zero]
      exact ⟨by linarith, by linarith⟩

/-- Non-aliasing is open: if it holds on `[0,1]` for continuous eigenvalues, it holds on some `[−δ, 1+δ]`. -/
theorem exists_na_cthickening {lam : Fin d → ℝ → ℝ} (hlam : ∀ p, Continuous (lam p))
    (hNA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1) :
    ∃ δ > 0, ∀ s ∈ Icc (-δ) (1 + δ), ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1 := by
  set G : Set ℝ := ⋂ p : Fin d, ⋂ q : Fin d, {s | p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1}
  have hG : IsOpen G := by
    refine isOpen_iInter_of_finite fun p ↦ isOpen_iInter_of_finite fun q ↦ ?_
    by_cases h : p = q
    · simp only [h, ne_eq, not_true_eq_false, false_implies, setOf_true, isOpen_univ]
    · simp only [ne_eq, h, not_false_eq_true, true_implies]
      exact isOpen_ne_fun (Complex.continuous_exp.comp (continuous_const.mul
        ((Complex.continuous_ofReal.comp (hlam p)).sub (Complex.continuous_ofReal.comp (hlam q)))))
        continuous_const
  have hsub : Icc (0 : ℝ) 1 ⊆ G := fun s hs ↦ by
    simp only [G, mem_iInter, mem_setOf_eq]; exact hNA s hs
  obtain ⟨δ, hδ, hδG⟩ := isCompact_Icc.exists_cthickening_subset_open hG hsub
  refine ⟨δ, hδ, fun s hs ↦ ?_⟩
  have hm : s ∈ Metric.cthickening δ (Icc (0 : ℝ) 1) := by
    obtain ⟨h0, h1⟩ := hs
    by_cases a : s < 0
    · refine Metric.mem_cthickening_of_dist_le s 0 δ _ ⟨le_rfl, zero_le_one⟩ ?_
      rw [Real.dist_eq, abs_le]; constructor <;> linarith
    by_cases b : 1 < s
    · refine Metric.mem_cthickening_of_dist_le s 1 δ _ ⟨zero_le_one, le_rfl⟩ ?_
      rw [Real.dist_eq, abs_le]; constructor <;> linarith
    exact Metric.self_subset_cthickening _ ⟨not_lt.mp a, not_lt.mp b⟩
  have := hδG hm
  simp only [G, mem_iInter, mem_setOf_eq] at this
  exact this

/-- **The unit-step clock estimate under non-aliasing on `[0,1]` only.** For smooth eigenvalues and a smooth unitary
frame with `H = A Λ A†` on `[0,1]` and no aliased transition at any `s ∈ [0,1]`, there is a smooth `ψ` equal to the
identity on `[0,1]` such that the estimate of `dnf_unitProduct_smooth` holds for the gauge built from the
reparametrized data `λ ∘ ψ`, `A ∘ ψ`, for every `K`. -/
theorem dnf_unitProduct_localNA (H : ℝ → 𝕄) (lam : Fin d → ℝ → ℝ) (hlam : ∀ p, ContDiff ℝ ∞ (lam p))
    {A : ℝ → 𝕄}
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s = A s * diagonal (fun p ↦ (lam p s : ℂ)) * (A s)ᴴ)
    (hAu : ∀ s, (A s)ᴴ * A s = 1) (hA : ContDiff ℝ ∞ A)
    (hNA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ s ∈ Icc (0 : ℝ) 1, ψ s = s) ∧ ∀ K : ℕ,
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ‖(unitProduct H N).1 * (A 0 * colNormalize (dnfGauge (fun p s ↦ lam p (ψ s)) (fun s ↦ A (ψ s)) K (1 / N) 0)) -
        A 1 * colNormalize (dnfGauge (fun p s ↦ lam p (ψ s)) (fun s ↦ A (ψ s)) K (1 / N) 1) *
          diagonal (fun p ↦ ∏ k ∈ Finset.range N,
            (Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ)) *
              unitPhase (dnfPhase (fun p s ↦ lam p (ψ s)) (fun s ↦ A (ψ s)) K (1 / N) ((k : ℝ) / N) p p *
                colNorm (dnfGauge (fun p s ↦ lam p (ψ s)) (fun s ↦ A (ψ s)) K (1 / N) (((k + 1 : ℕ) : ℝ) / N)) p /
                colNorm (dnfGauge (fun p s ↦ lam p (ψ s)) (fun s ↦ A (ψ s)) K (1 / N) ((k : ℝ) / N)) p)))‖
        ≤ 8 * C / (N : ℝ) ^ K := by
  obtain ⟨δ, hδ, hNAδ⟩ := exists_na_cthickening (fun p ↦ (hlam p).continuous) hNA
  obtain ⟨ψ, hψ, hψid, hψr⟩ := exists_smooth_clamp hδ
  refine ⟨ψ, hψ, hψid, fun K ↦ ?_⟩
  have h0 : ψ 0 = 0 := hψid 0 ⟨le_rfl, zero_le_one⟩
  have h1 : ψ 1 = 1 := hψid 1 ⟨zero_le_one, le_rfl⟩
  have key := dnf_unitProduct_smooth H (fun p s ↦ lam p (ψ s)) (fun p ↦ (hlam p).comp hψ)
    (A := fun s ↦ A (ψ s)) K
    (fun s hs ↦ by simp only [hψid s hs]; exact hHA s hs) (fun s ↦ hAu _) (hA.comp hψ)
    (fun s ↦ hNAδ (ψ s) (hψr s))
  obtain ⟨C, N₀, hC⟩ := key
  refine ⟨C, N₀, fun N hN ↦ ?_⟩
  have e := hC N hN
  simp only [h0, h1] at e
  convert e using 5
  funext p
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hmem : ((k : ℝ) / N) ∈ Icc (0 : ℝ) 1 := by
    have hk' := Finset.mem_range.mp hk
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    exact ⟨by positivity, by rw [div_le_one hNpos]; exact_mod_cast hk'.le⟩
  rw [hψid _ hmem]

end RoundedClocksExt
