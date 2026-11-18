/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersFoldReg

/-!
# Lemma `foldreg` (iv), quantitative, orders 1 and 2 (resonance.tex)

The fold `F` of a cut with free arc `2π − w` is the Hermitian logarithm of `W(s) = e^{-iH(s)}` with spectrum in the
window `[a(s), a(s) + w]`. The earlier paper's Lemma A.2 (`UnitaryProducts.PaperProof.lem_walk_log`, cited, not
re-proved) bounds the first two derivatives of that logarithm by those of `W`, dimension-free:
`‖F'‖ ≤ S(w) ‖W'‖` and `‖F''‖ ≤ S(w) ‖W''‖ + ‖W'‖² / cos²(w/4)`, with `S(w) = (w/2)/sin(w/2)`.

* `norm_evol_sub_evol_le`: `‖e^{-iA} − e^{-iB}‖ ≤ ‖A − B‖` for Hermitian `A, B` (the library's Duhamel identity
  `evol_sub_evol`).
* `norm_derivWithin_le_of_norm_sub_le`: a pointwise comparison of increments passes to the derivatives.
* **`foldreg_iv_quant`**: for `H ∈ C²[0, 1]` and every `s`, `‖F'(s)‖ ≤ S(w) ‖H'(s)‖`. This is (iv) at `m = 1` in the
  form of the .tex: an explicit, continuous, monotone function of the free arc and `‖H'(s)‖`, independent of `d` and
  even of `‖H(s)‖`. The order-2 bound is in terms of `W', W''`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `‖e^{-iA} − e^{-iB}‖ ≤ ‖A − B‖` for Hermitian `A, B`. -/
theorem norm_evol_sub_evol_le {A B : 𝕄} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ‖evol A 1 - evol B 1‖ ≤ ‖A - B‖ := by
  rw [evol_sub_evol, norm_smul, norm_neg, Complex.norm_I, one_mul]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1) (C := ‖A - B‖)
    (f := fun u ↦ evol A (1 - u) * (A - B) * evol B u) (fun u _ ↦ by
      calc ‖evol A (1 - u) * (A - B) * evol B u‖ ≤ ‖evol A (1 - u)‖ * ‖A - B‖ * ‖evol B u‖ := norm_mul₃_le
        _ ≤ 1 * ‖A - B‖ * 1 := by gcongr; exacts [norm_evol_le hA _, norm_evol_le hB u]
        _ = ‖A - B‖ := by ring)
  simpa using h

/-- If `‖f y − f s‖ ≤ ‖g y − g s‖` on `[0, 1]`, then `‖f'(s)‖ ≤ ‖g'(s)‖` (derivatives within `[0, 1]`). -/
theorem norm_derivWithin_le_of_norm_sub_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : ℝ → F} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hf : DifferentiableWithinAt ℝ f (Icc 0 1) s) (hg : DifferentiableWithinAt ℝ g (Icc 0 1) s)
    (hfg : ∀ y ∈ Icc (0 : ℝ) 1, ‖f y - f s‖ ≤ ‖g y - g s‖) :
    ‖derivWithin f (Icc 0 1) s‖ ≤ ‖derivWithin g (Icc 0 1) s‖ := by
  have hF := (hasDerivWithinAt_iff_tendsto_slope.mp hf.hasDerivWithinAt).norm
  have hG := (hasDerivWithinAt_iff_tendsto_slope.mp hg.hasDerivWithinAt).norm
  haveI : (𝓝[Icc (0 : ℝ) 1 \ {s}] s).NeBot := by
    rcases lt_or_ge s 1 with h1 | h1
    · have hsub : Ioo s 1 ⊆ Icc (0 : ℝ) 1 \ {s} := fun y hy ↦
        ⟨⟨hs.1.trans hy.1.le, hy.2.le⟩, fun h ↦ (ne_of_gt hy.1) (mem_singleton_iff.mp h)⟩
      have : 𝓝[>] s ≤ 𝓝[Icc (0 : ℝ) 1 \ {s}] s :=
        (nhdsWithin_le_of_mem (Ioo_mem_nhdsGT h1)).trans (nhdsWithin_mono _ hsub)
      exact Filter.NeBot.mono inferInstance this
    · have hs0 : 0 < s := by linarith
      have hsub : Ioo 0 s ⊆ Icc (0 : ℝ) 1 \ {s} := fun y hy ↦
        ⟨⟨hy.1.le, hy.2.le.trans hs.2⟩, fun h ↦ (ne_of_lt hy.2) (mem_singleton_iff.mp h)⟩
      have : 𝓝[<] s ≤ 𝓝[Icc (0 : ℝ) 1 \ {s}] s :=
        (nhdsWithin_le_of_mem (Ioo_mem_nhdsLT hs0)).trans (nhdsWithin_mono _ hsub)
      exact Filter.NeBot.mono inferInstance this
  refine le_of_tendsto_of_tendsto hF hG ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  simp only [slope_def_module, norm_smul]
  exact mul_le_mul_of_nonneg_left (hfg y hy.1) (norm_nonneg _)

/-- **Lemma `foldreg` (iv), quantitative, orders 1 and 2.** Let `H ∈ C²[0, 1]` be Hermitian with a cut `a`: the
spectrum of `W(s) = e^{-iH(s)}` lies on the arc `{e^{-iθ} : θ ∈ [a(s), a(s) + w]}`, `0 ≤ w < 2π` (free arc
`2π − w`). Let `F` be the fold: `F(s)` Hermitian with spectrum in `[a(s), a(s) + w]` and `e^{-iF(s)} = W(s)`. Then,
with `S(w) = (w/2)/sin(w/2)` (`S(0) = 1`), for every `s ∈ [0, 1]` (derivatives within `[0, 1]`):
`‖F'(s)‖ ≤ S(w) ‖H'(s)‖`, `‖F'(s)‖ ≤ S(w) ‖W'(s)‖` and `‖F''(s)‖ ≤ S(w) ‖W''(s)‖ + ‖W'(s)‖² / cos²(w/4)`. The order-2
bounds are the earlier paper's Lemma A.2 (cited). -/
theorem foldreg_iv_quant [NeZero d] (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hsm : ContDiffOn ℝ 2 H (Icc 0 1)) (a : ℝ → ℝ) (ha : ContinuousOn a (Icc (0 : ℝ) 1)) {w : ℝ}
    (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hcut : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ spectrum ℂ (evol (H s) 1),
      ∃ θ ∈ Icc (a s) (a s + w), z = Complex.exp (-I * (θ : ℂ)))
    (F : ℝ → 𝕄) (hF : ∀ s ∈ Icc (0 : ℝ) 1, (F s).IsHermitian)
    (hwin : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) i, (hF s hs).eigenvalues i ∈ Icc (a s) (a s + w))
    (he : ∀ s ∈ Icc (0 : ℝ) 1, evol (F s) 1 = evol (H s) 1) :
    let S : ℝ := if w = 0 then 1 else (w / 2) / Real.sin (w / 2)
    let W : ℝ → 𝕄 := fun s ↦ evol (H s) 1
    ∀ s ∈ Icc (0 : ℝ) 1,
      ‖derivWithin F (Icc 0 1) s‖ ≤ S * ‖derivWithin H (Icc 0 1) s‖ ∧
      ‖derivWithin F (Icc 0 1) s‖ ≤ S * ‖derivWithin W (Icc 0 1) s‖ ∧
      ‖derivWithin (derivWithin F (Icc 0 1)) (Icc 0 1) s‖ ≤
        S * ‖derivWithin (derivWithin W (Icc 0 1)) (Icc 0 1) s‖ +
          ‖derivWithin W (Icc 0 1) s‖ ^ 2 / Real.cos (w / 4) ^ 2 := by
  intro S W s hs
  have hS0 : 0 ≤ S := by
    simp only [S]
    split_ifs
    · exact zero_le_one
    · exact div_nonneg (by linarith) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  have hW2 : ContDiffOn ℝ 2 W (Icc (0 : ℝ) 1) := fun y hy ↦
    ((contDiffAt_evol_one (H y)).restrict_scalars ℝ).comp_contDiffWithinAt y (hsm y hy)
  have hunit : (walk W 1).1 := fun y hy ↦ star_evol_mul_self (hH y hy) 1
  have hL := lem_walk_log a w hw0 hw W ha hunit hcut hW2
  obtain ⟨G, hG, hGwe, huniq, -, hbd⟩ := hL
  have hFG : EqOn F G (Icc 0 1) := fun y hy ↦
    huniq y hy (F y) (hF y hy) (hwin y hy) (he y hy)
  have hd1 : derivWithin F (Icc 0 1) s = derivWithin G (Icc 0 1) s := derivWithin_congr hFG (hFG hs)
  have hd1' : EqOn (derivWithin F (Icc 0 1)) (derivWithin G (Icc 0 1)) (Icc 0 1) := fun y hy ↦
    derivWithin_congr hFG (hFG hy)
  have hd2 : derivWithin (derivWithin F (Icc 0 1)) (Icc 0 1) s =
      derivWithin (derivWithin G (Icc 0 1)) (Icc 0 1) s := derivWithin_congr hd1' (hd1' hs)
  obtain ⟨b1, b2⟩ := hbd s hs
  have hWH : ‖derivWithin W (Icc 0 1) s‖ ≤ ‖derivWithin H (Icc 0 1) s‖ :=
    norm_derivWithin_le_of_norm_sub_le hs ((hW2.differentiableOn (by norm_num)) s hs)
      ((hsm.differentiableOn (by norm_num)) s hs) fun y hy ↦ norm_evol_sub_evol_le (hH y hy) (hH s hs)
  rw [hd1, hd2]
  exact ⟨b1.trans (mul_le_mul_of_nonneg_left hWH hS0), b1, b2⟩

end RoundedClocksExt
