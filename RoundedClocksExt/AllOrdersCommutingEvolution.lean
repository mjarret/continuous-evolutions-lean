/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersReparam

/-!
# Evolutions of commuting families (towards samples.tex, Corollary `comm`)

* `hasDerivAt_exp_of_commute` — `d/ds e^{A(s)} = e^{A(t)} A'(t)` at `t` when `A(s)` commutes with `A(t)`
  for `s` near `t` (no commutativity of the algebra; via `e^{A(s)} = e^{A(t)} e^{A(s) - A(t)}` and the
  derivative of `exp` at `0`).
* `commute_intervalIntegral_of_commuteOn` — `∫_0^t f` commutes with `Z` if `f` does on `[0, T]`.
* `isEvolution_eq_exp_integral_of_commute` — every evolution of a continuous Hermitian family `G` on
  `[0, T]` whose values commute is `U(t) = exp(-i ∫_0^t G)`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff Interval
open Complex Set Real MeasureTheory Matrix Filter NormedSpace
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **The derivative of `e^{A(s)}` for a locally commuting curve:** if `A(s)` commutes with `A(t)` for
`s` near `t`, then `d/ds e^{A(s)}|_{s=t} = e^{A(t)} A'(t)`. -/
theorem hasDerivAt_exp_of_commute {A : ℝ → 𝕄} {A' : 𝕄} {t : ℝ} (hA : HasDerivAt A A' t)
    (hc : ∀ᶠ s in 𝓝 t, Commute (A t) (A s)) :
    HasDerivAt (fun s ↦ exp (A s)) (exp (A t) * A') t := by
  have h0 := (hasFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := 𝕄)).restrictScalars ℝ
  have hB : HasDerivAt (fun s ↦ A s - A t) A' t := hA.sub_const (A t)
  have hcomp := h0.comp_hasDerivAt_of_eq t hB (by simp)
  have hcomp' : HasDerivAt (fun s ↦ exp (A s - A t)) A' t := by
    simpa using hcomp
  have hmul := hcomp'.const_mul (exp (A t))
  refine hmul.congr_of_eventuallyEq ?_
  filter_upwards [hc] with s hs
  letI : NormedAlgebra ℚ 𝕄 := NormedAlgebra.restrictScalars ℚ ℂ 𝕄
  rw [← exp_add_of_commute (hs.sub_right (Commute.refl _))]
  congr 1
  abel

/-- `∫_0^t f` commutes with `Z` when `f` is continuous on `[0, T]` and commutes with `Z` there,
`t ∈ [0, T]`. -/
theorem commute_intervalIntegral_of_commuteOn {f : ℝ → 𝕄} {Z : 𝕄} {T t : ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hc : ∀ s ∈ Icc (0 : ℝ) T, Commute (f s) Z)
    (ht : t ∈ Icc (0 : ℝ) T) : Commute (∫ s in (0 : ℝ)..t, f s) Z := by
  set L : 𝕄 →L[ℂ] 𝕄 :=
    ContinuousLinearMap.mulLeftRight ℂ 𝕄 1 Z - ContinuousLinearMap.mulLeftRight ℂ 𝕄 Z 1 with hL
  have hLx : ∀ X : 𝕄, L X = X * Z - Z * X := fun X ↦ by
    simp [hL, ContinuousLinearMap.mulLeftRight_apply]
  have hint : IntervalIntegrable f volume 0 t :=
    (hf.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  have h := L.intervalIntegral_comp_comm (μ := volume) hint
  have hz : (∫ s in (0 : ℝ)..t, L (f s)) = 0 := by
    rw [← intervalIntegral.integral_zero (a := (0 : ℝ)) (b := t) (μ := volume) (E := 𝕄)]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    rw [hLx, (hc s ⟨hs.1, hs.2.trans ht.2⟩).eq, sub_self]
  rw [hz, hLx] at h
  exact sub_eq_zero.mp h.symm

/-- **Evolutions of commuting families.** If `G` is continuous and Hermitian on `[0, T]` and its values
commute, every evolution of `G` on `[0, T]` is `U(t) = exp(-i ∫_0^t G)`. -/
theorem isEvolution_eq_exp_integral_of_commute {G U : ℝ → 𝕄} {T : ℝ} (hT : 0 < T)
    (hG : ∀ t ∈ Icc 0 T, (G t).IsHermitian) (hGc : ContinuousOn G (Icc 0 T))
    (hcomm : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, Commute (G s) (G t))
    (hU : IsEvolution G U 0 T) :
    ∀ t ∈ Icc (0 : ℝ) T, U t = exp (-I • ∫ s in (0 : ℝ)..t, G s) := by
  letI : NormedAlgebra ℚ 𝕄 := NormedAlgebra.restrictScalars ℚ ℂ 𝕄
  set A : ℝ → 𝕄 := fun t ↦ -I • ∫ s in (0 : ℝ)..t, G s with hAdef
  have hUd := hasDerivAt_of_isEvolution hT hG hGc hU
  have hAc : ContinuousOn A (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := (0 : ℝ)) (b := T)
      (f := G) (hGc.integrableOn_Icc.mono_set (by rw [uIcc_of_le hT.le]))
    rw [uIcc_of_le hT.le] at h
    exact h.const_smul _
  have hVc : ContinuousOn (fun t ↦ exp (A t)) (Icc 0 T) :=
    NormedSpace.exp_continuous.comp_continuousOn hAc
  -- the integrals commute with the generator and with each other
  have hcI : ∀ t ∈ Icc (0 : ℝ) T, ∀ r ∈ Icc (0 : ℝ) T, Commute (A t) (G r) := fun t ht r hr ↦
    (commute_intervalIntegral_of_commuteOn hGc (fun s hs ↦ hcomm s hs r hr) ht).smul_left _
  have hcAA : ∀ t ∈ Icc (0 : ℝ) T, ∀ r ∈ Icc (0 : ℝ) T, Commute (A t) (A r) := by
    intro t ht r hr
    have h1 : Commute (∫ s in (0 : ℝ)..r, G s) (A t) :=
      commute_intervalIntegral_of_commuteOn hGc (fun s hs ↦ (hcI t ht s hs).symm) hr
    exact (h1.smul_left (-I)).symm
  have hV' : ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt (fun t ↦ exp (A t)) (-I • (G t * exp (A t))) t := by
    intro t ht
    have htI : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self ht
    have hGt : ContinuousAt G t := hGc.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hA : HasDerivAt A (-I • G t) t := by
      have h := intervalIntegral.integral_hasDerivAt_right
        ((hGc.mono (Icc_subset_Icc le_rfl htI.2)).intervalIntegrable_of_Icc htI.1)
        ((hGc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht) hGt
      exact h.const_smul (-I)
    have hc : ∀ᶠ s in 𝓝 t, Commute (A t) (A s) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hcAA t htI s (Ioo_subset_Icc_self hs)
    have h := hasDerivAt_exp_of_commute hA hc
    convert h using 1
    letI : NormedAlgebra ℚ 𝕄 := NormedAlgebra.restrictScalars ℚ ℂ 𝕄
    have hcom : Commute (G t) (exp (A t)) := ((hcI t htI t htI).symm).exp_right
    rw [mul_smul_comm, hcom.eq]
  intro t ht
  exact eq_of_hasDerivAt hT.le hGc hU.1 hUd hVc hV' (by rw [hU.2.1]; simp [hAdef]) t ht

end RoundedClocksExt
