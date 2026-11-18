/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDysonSeries
public import Mathlib.Analysis.ODE.Gronwall

/-!
# Theorem `exp`: the cell propagator of a continuous (not necessarily Hermitian) generator

The proof of Theorem `exp` (`analysis/higher-order/allorders.tex`, Section 3) works with the propagator
`U_E(z)` over the cell `[-1/2, 1/2]` of the generator `-i u_E(z, τ)`, where `u_E` is a *complex*
(non-Hermitian for non-real `z`) continuous matrix function of `τ`. This file provides that propagator and
its elementary theory, for an arbitrary generator `K` continuous on the closed cell:

* `cellProp K` — the propagator: `P(-1/2) = 1`, `P' = -i K P` in the open cell, continuous on the closed
  cell (`cellProp_start`, `hasDerivAt_cellProp`, `continuousOn_cellProp`). It is the Dyson series of pass 1
  (`dysonSeries`) for the one-term generator family `g₁ = 2K`, `ε = 1/2`;
* **a priori bounds** (Grönwall): any solution `X` of `X' = -i K X` on `[a, b]` with `X(a) = 1` and
  `‖K‖ ≤ V` has `‖X(τ)‖ ≤ e^{V(τ - a)}` and `‖X(τ) - 1‖ ≤ e^{V(τ - a)} - 1`
  (`norm_le_exp_of_hasDerivAt`, `norm_sub_one_le_of_hasDerivAt`), in particular the note's
  `d₀ ≤ e^{V₀} - 1` (`norm_cellProp_sub_one_le`);
* **uniqueness** (`eq_of_hasDerivAt`, `cellProp_unique`): any continuous solution of `P' = -i K P` from
  `P(-1/2) = 1` is `cellProp K` on the cell;
* **the inverse and the two-time propagator**: `cellPropInv K` solves `Q' = i Q K`, `Q(-1/2) = 1`, and
  `Q(τ) P(τ) = P(τ) Q(τ) = 1` on the cell (`cellPropInv_mul_cellProp`, `cellProp_mul_cellPropInv`), so
  `U(τ ← σ) = P(τ) Q(σ)` is the two-time propagator, with `‖U(τ ← σ) - 1‖ ≤ e^{V(τ - σ)} - 1`
  (`norm_cellProp_mul_cellPropInv_sub_one_le`);
* **Duhamel's formula** (`duhamel`): for two generators `K₁, K₂`,
  `P₂(1/2) - P₁(1/2) = -i ∫_{-1/2}^{1/2} U₂(1/2 ← σ) (K₂(σ) - K₁(σ)) P₁(σ) dσ`, the identity
  "By Duhamel, `U_{E+δE} - U_E = -i ∫ U_{E+δE}(½ ← τ) e^{iτH} δE e^{-iτH} U_E(τ ← -½) dτ`" of the note
  (there `K₂ - K₁ = e^{iτH} δE(z + ετ) e^{-iτH}`);
* for a Hermitian generator the propagator is unitary: `star (cellProp K τ) = cellPropInv K τ`
  (`star_cellProp_eq_cellPropInv`), the note's "for real `z`, `U_E` is unitary".

The one-sided derivative at the left end of an interval, needed to feed Mathlib's Grönwall lemmas (which ask
for right derivatives on `Ico a b`) from derivatives in the open interval, is `hasDerivWithinAt_Ici_of_Ioo`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

/-! ## The one-sided derivative at the left end -/

section Endpoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A function continuous on `[a, b]` whose derivative `f'` in the open interval extends continuously to
`[a, b]` has the right derivative `f' a` at `a` (and hence right derivatives on all of `Ico a b`). -/
theorem hasDerivWithinAt_Ici_of_Ioo {f f' : ℝ → E} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hf' : ContinuousOn f' (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) :
    ∀ x ∈ Ico a b, HasDerivWithinAt f (f' x) (Ici x) x := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · -- the fundamental theorem of calculus on `[a, u]`
    have hftc : ∀ u ∈ Icc a b, f u = f a + ∫ t in a..u, f' t := by
      intro u hu
      rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hu.1
        (hf.mono (Icc_subset_Icc le_rfl hu.2))
        (fun y hy ↦ (hd y ⟨hy.1, hy.2.trans_le hu.2⟩).hasDerivWithinAt)
        ((hf'.mono (Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu.1)]
      abel
    have hmeas : StronglyMeasurableAtFilter f' (𝓝[>] a) volume := by
      rw [← nhdsWithin_Ioc_eq_nhdsGT hab]
      exact (hf'.mono Ioc_subset_Icc_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioc a
    have hcont : ContinuousWithinAt f' (Ioi a) a :=
      (hf'.continuousWithinAt ⟨le_rfl, hab.le⟩).mono_of_mem_nhdsWithin
        (mem_of_superset (Ioc_mem_nhdsGT hab) Ioc_subset_Icc_self)
    have hg : HasDerivWithinAt (fun u ↦ f a + ∫ t in a..u, f' t) (f' a) (Ici a) a :=
      (intervalIntegral.integral_hasDerivWithinAt_right (IntervalIntegrable.refl)
        (s := Ici a) (t := Ioi a) hmeas hcont).const_add _
    have hg' : HasDerivWithinAt f (f' a) (Icc a b) a :=
      (hg.mono Icc_subset_Ici_self).congr (fun u hu ↦ hftc u hu) (hftc a ⟨le_rfl, hab.le⟩)
    exact hg'.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hab)
  · exact (hd x ⟨hax, hx.2⟩).hasDerivWithinAt

end Endpoint

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## A priori bounds and uniqueness for `X' = -i K X` -/

section Bounds

/-- The continuity of the right-hand side `τ ↦ -i K(τ) X(τ)`. -/
theorem continuousOn_rhs {K X : ℝ → 𝕄} {s : Set ℝ} (hK : ContinuousOn K s) (hX : ContinuousOn X s) :
    ContinuousOn (fun τ ↦ -I • (K τ * X τ)) s :=
  (hK.mul hX).const_smul (-I)

/-- **Grönwall:** a solution of `X' = -i K X` on `[a, b]` with `‖K‖ ≤ V` satisfies
`‖X(τ)‖ ≤ ‖X(a)‖ e^{V(τ - a)}`. -/
theorem norm_le_exp_of_hasDerivAt {K X : ℝ → 𝕄} {a b V : ℝ} (hab : a ≤ b)
    (hKc : ContinuousOn K (Icc a b)) (hK : ∀ τ ∈ Icc a b, ‖K τ‖ ≤ V)
    (hXc : ContinuousOn X (Icc a b))
    (hX : ∀ τ ∈ Ioo a b, HasDerivAt X (-I • (K τ * X τ)) τ) :
    ∀ τ ∈ Icc a b, ‖X τ‖ ≤ ‖X a‖ * Real.exp (V * (τ - a)) := by
  intro τ hτ
  rcases eq_or_lt_of_le hab with rfl | hab'
  · obtain rfl : τ = a := le_antisymm hτ.2 hτ.1
    simp
  have hd := hasDerivWithinAt_Ici_of_Ioo hab' hXc (continuousOn_rhs hKc hXc) hX
  have hb : ∀ x ∈ Ico a b, ‖-I • (K x * X x)‖ ≤ V * ‖X x‖ + 0 := by
    intro x hx
    rw [norm_smul, norm_neg, norm_I, one_mul, add_zero]
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hK x (Ico_subset_Icc_self hx)) (norm_nonneg _))
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hXc hd le_rfl hb τ hτ
  rwa [gronwallBound_ε0] at h

/-- **Grönwall, the defect form:** a solution of `X' = -i K X` on `[a, b]` with `X(a) = 1` and `‖K‖ ≤ V`
satisfies `‖X(τ) - 1‖ ≤ e^{V(τ - a)} - 1` (the note's `d₀ ≤ e^{V₀} - 1`). -/
theorem norm_sub_one_le_of_hasDerivAt {K X : ℝ → 𝕄} {a b V : ℝ} (hab : a ≤ b) (hV : 0 ≤ V)
    (hKc : ContinuousOn K (Icc a b)) (hK : ∀ τ ∈ Icc a b, ‖K τ‖ ≤ V)
    (hXc : ContinuousOn X (Icc a b)) (hXa : X a = 1)
    (hX : ∀ τ ∈ Ioo a b, HasDerivAt X (-I • (K τ * X τ)) τ) :
    ∀ τ ∈ Icc a b, ‖X τ - 1‖ ≤ Real.exp (V * (τ - a)) - 1 := by
  intro τ hτ
  rcases eq_or_lt_of_le hab with rfl | hab'
  · obtain rfl : τ = a := le_antisymm hτ.2 hτ.1
    simp [hXa]
  have hXc' : ContinuousOn (fun τ ↦ X τ - 1) (Icc a b) := hXc.sub continuousOn_const
  have hX' : ∀ τ ∈ Ioo a b, HasDerivAt (fun τ ↦ X τ - 1) (-I • (K τ * X τ)) τ :=
    fun τ hτ ↦ (hX τ hτ).sub_const 1
  have hd := hasDerivWithinAt_Ici_of_Ioo hab' hXc' (continuousOn_rhs hKc hXc) hX'
  have hb : ∀ x ∈ Ico a b, ‖-I • (K x * X x)‖ ≤ V * ‖X x - 1‖ + V := by
    intro x hx
    rw [norm_smul, norm_neg, norm_I, one_mul]
    have h1 : ‖K x * X x‖ ≤ V * ‖X x‖ :=
      (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (hK x (Ico_subset_Icc_self hx)) (norm_nonneg _))
    have h2 : ‖X x‖ ≤ ‖X x - 1‖ + 1 := by
      calc ‖X x‖ = ‖(X x - 1) + 1‖ := by simp
        _ ≤ ‖X x - 1‖ + ‖(1 : 𝕄)‖ := norm_add_le _ _
        _ ≤ ‖X x - 1‖ + 1 := by linarith [norm_one_le' (d := d)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hV]
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun τ ↦ X τ - 1) (δ := 0) (K := V)
    (ε := V) hXc' hd (by simp [hXa]) hb τ hτ
  refine h.trans (le_of_eq ?_)
  by_cases hV0 : V = 0
  · subst hV0
    simp [gronwallBound_K0]
  · rw [gronwallBound_of_K_ne_0 hV0]
    simp only [zero_mul, zero_add, div_self hV0, one_mul]

/-- **Uniqueness:** two continuous solutions of `X' = -i K X` on `[a, b]` with the same value at `a`
agree on `[a, b]`. -/
theorem eq_of_hasDerivAt {K X Y : ℝ → 𝕄} {a b : ℝ} (hab : a ≤ b)
    (hKc : ContinuousOn K (Icc a b))
    (hXc : ContinuousOn X (Icc a b)) (hX : ∀ τ ∈ Ioo a b, HasDerivAt X (-I • (K τ * X τ)) τ)
    (hYc : ContinuousOn Y (Icc a b)) (hY : ∀ τ ∈ Ioo a b, HasDerivAt Y (-I • (K τ * Y τ)) τ)
    (hXY : X a = Y a) : ∀ τ ∈ Icc a b, X τ = Y τ := by
  obtain ⟨V, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hKc
  have h := norm_le_exp_of_hasDerivAt (X := fun τ ↦ X τ - Y τ) hab hKc hK (hXc.sub hYc)
    (fun τ hτ ↦ by
      have := (hX τ hτ).sub (hY τ hτ)
      convert this using 1
      rw [mul_sub, smul_sub])
  intro τ hτ
  have := h τ hτ
  simp only [hXY, sub_self, norm_zero, zero_mul] at this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

end Bounds

/-! ## The cell propagator -/

/-- The generator family with the single member `g₁ = 2 K ∘ projIcc` (`gₘ = 0` for `m ≠ 1`): the Dyson
series of pass 1 at `ε = 1/2` is then the propagator of `-i K`. -/
def singleGen (K : ℝ → 𝕄) (m : ℕ) (τ : ℝ) : 𝕄 :=
  if m = 1 then (2 : ℝ) • K (projIcc (-1 / 2 : ℝ) (1 / 2) (by norm_num) τ) else 0

theorem singleGen_one (K : ℝ → 𝕄) {τ : ℝ} (hτ : τ ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    singleGen K 1 τ = (2 : ℝ) • K τ := by
  rw [singleGen, if_pos rfl, projIcc_of_mem (by norm_num) hτ]

theorem singleGen_of_ne (K : ℝ → 𝕄) {m : ℕ} (hm : m ≠ 1) : singleGen K m = 0 := by
  funext τ
  simp only [singleGen, if_neg hm, Pi.zero_apply]

theorem continuous_singleGen {K : ℝ → 𝕄} (hK : ContinuousOn K (Icc (-1 / 2 : ℝ) (1 / 2))) (m : ℕ) :
    Continuous (singleGen K m) := by
  by_cases hm : m = 1
  · subst hm
    have h : Continuous (fun τ ↦ K (projIcc (-1 / 2 : ℝ) (1 / 2) (by norm_num) τ)) :=
      hK.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun τ ↦ Subtype.prop _
    have e : singleGen K 1 = fun τ ↦ (2 : ℝ) • K (projIcc (-1 / 2 : ℝ) (1 / 2) (by norm_num) τ) :=
      funext fun τ ↦ if_pos rfl
    rw [e]
    exact h.const_smul _
  · rw [singleGen_of_ne K hm]
    exact continuous_const

/-- The majorant data of `singleGen K` for `‖K‖ ≤ V` on the cell: `M₁ = 2V`, `B = 2V`. -/
theorem singleGen_bounds {K : ℝ → 𝕄} {V : ℝ} (hV : 0 ≤ V)
    (hK : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖K τ‖ ≤ V) :
    (∀ m, 1 ≤ m → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
        ‖singleGen K m τ‖ ≤ (fun m ↦ if m = 1 then 2 * V else 0) m) ∧
      ∀ q, ∑ m ∈ Finset.range q, (fun m ↦ if m = 1 then 2 * V else 0) (m + 1) ≤ 2 * V := by
  refine ⟨fun m hm τ hτ ↦ ?_, fun q ↦ ?_⟩
  · by_cases hm1 : m = 1
    · subst hm1
      simp only [if_true, singleGen_one K hτ, norm_smul, Real.norm_eq_abs]
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (hK τ hτ) (by norm_num)
    · simp only [singleGen_of_ne K hm1, Pi.zero_apply, norm_zero, if_neg hm1, le_refl]
  · cases q with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      positivity
    | succ q =>
      rw [Finset.sum_range_succ', Finset.sum_eq_zero (fun m _ ↦ if_neg (by omega)), zero_add]
      simp

/-- **The cell propagator** of the generator `-i K(τ)`: the solution of `P' = -i K P`, `P(-1/2) = 1`,
on the cell `[-1/2, 1/2]` (defined as the Dyson series of the one-term family `singleGen K` at `ε = 1/2`). -/
def cellProp (K : ℝ → 𝕄) (τ : ℝ) : 𝕄 := dysonSeries (singleGen K) (1 / 2) τ

theorem cellProp_start (K : ℝ → 𝕄) : cellProp K (-1 / 2) = 1 := dysonSeries_start _ _

theorem continuousOn_cellProp {K : ℝ → 𝕄} (hK : ContinuousOn K (Icc (-1 / 2 : ℝ) (1 / 2))) :
    ContinuousOn (cellProp K) (Icc (-1 / 2 : ℝ) (1 / 2)) := by
  obtain ⟨V, hV⟩ := isCompact_Icc.exists_bound_of_continuousOn hK
  have hV0 : 0 ≤ max V 0 := le_max_right _ _
  obtain ⟨hM, hMB⟩ := singleGen_bounds hV0 (K := K) fun τ hτ ↦ (hV τ hτ).trans (le_max_left _ _)
  exact continuousOn_dysonSeries (continuous_singleGen hK) (by positivity) hM hMB
    (by norm_num) (by norm_num)

/-- `P' = -i K P` in the open cell. -/
theorem hasDerivAt_cellProp {K : ℝ → 𝕄} (hK : ContinuousOn K (Icc (-1 / 2 : ℝ) (1 / 2))) {τ : ℝ}
    (hτ : τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    HasDerivAt (cellProp K) (-I • (K τ * cellProp K τ)) τ := by
  obtain ⟨V, hV⟩ := isCompact_Icc.exists_bound_of_continuousOn hK
  have hV0 : 0 ≤ max V 0 := le_max_right _ _
  obtain ⟨hM, hMB⟩ := singleGen_bounds hV0 (K := K) fun τ hτ ↦ (hV τ hτ).trans (le_max_left _ _)
  have h := hasDerivAt_dysonSeries (continuous_singleGen hK) (by positivity) hM hMB
    (ε := 1 / 2) (by norm_num) (by norm_num) (K := 1) (fun m hm ↦ singleGen_of_ne K (by omega)) hτ
  have htrunc : truncGen (singleGen K) 1 (1 / 2) τ = K τ := by
    simp only [truncGen, Finset.sum_range_one, zero_add, pow_one,
      singleGen_one K (Ioo_subset_Icc_self hτ), smul_smul]
    norm_num
  rw [htrunc] at h
  exact h

/-- `‖P(τ)‖ ≤ e^{V(τ + 1/2)}` for `‖K‖ ≤ V`. -/
theorem norm_cellProp_le {K : ℝ → 𝕄} (hK : ContinuousOn K (Icc (-1 / 2 : ℝ) (1 / 2))) {V : ℝ}
    (hKb : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖K τ‖ ≤ V) :
    ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖cellProp K τ‖ ≤ Real.exp (V * (τ + 1 / 2)) := by
  intro τ hτ
  have h := norm_le_exp_of_hasDerivAt (by norm_num) hK hKb (continuousOn_cellProp hK)
    (fun τ hτ ↦ hasDerivAt_cellProp hK hτ) τ hτ
  have e : τ - (-1 / 2 : ℝ) = τ + 1 / 2 := by ring
  rw [cellProp_start, e] at h
  refine h.trans ?_
  calc ‖(1 : 𝕄)‖ * Real.exp (V * (τ + 1 / 2)) ≤ 1 * Real.exp (V * (τ + 1 / 2)) :=
        mul_le_mul_of_nonneg_right norm_one_le' (Real.exp_pos _).le
    _ = _ := one_mul _

/-- `‖P(τ) - 1‖ ≤ e^{V(τ + 1/2)} - 1` for `‖K‖ ≤ V` (the note's `d₀ ≤ e^{V₀} - 1` at `τ = 1/2`). -/
theorem norm_cellProp_sub_one_le {K : ℝ → 𝕄} (hK : ContinuousOn K (Icc (-1 / 2 : ℝ) (1 / 2))) {V : ℝ}
    (hV : 0 ≤ V) (hKb : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖K τ‖ ≤ V) :
    ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖cellProp K τ - 1‖ ≤ Real.exp (V * (τ + 1 / 2)) - 1 := by
  intro τ hτ
  have h := norm_sub_one_le_of_hasDerivAt (by norm_num) hV hK hKb (continuousOn_cellProp hK)
    (cellProp_start K) (fun τ hτ ↦ hasDerivAt_cellProp hK hτ) τ hτ
  have e : τ - (-1 / 2 : ℝ) = τ + 1 / 2 := by ring
  rwa [e] at h

/-- **Uniqueness of the cell propagator.** -/
theorem cellProp_unique {K : ℝ → 𝕄} (hK : ContinuousOn K (Icc (-1 / 2 : ℝ) (1 / 2))) {P : ℝ → 𝕄}
    (hPc : ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2))) (hP0 : P (-1 / 2) = 1)
    (hP : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt P (-I • (K τ * P τ)) τ) :
    ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), P τ = cellProp K τ :=
  eq_of_hasDerivAt (by norm_num) hK hPc hP (continuousOn_cellProp hK)
    (fun τ hτ ↦ hasDerivAt_cellProp hK hτ) (by rw [hP0, cellProp_start])

/-! ## The inverse propagator and the two-time propagator -/

/-- The transpose as a continuous linear map. -/
def transposeCLM : 𝕄 →L[ℂ] 𝕄 :=
  LinearMap.toContinuousLinearMap (Matrix.transposeLinearEquiv (Fin d) (Fin d) ℂ ℂ).toLinearMap

theorem hasDerivAt_transpose {f : ℝ → 𝕄} {f' : 𝕄} {τ : ℝ} (hf : HasDerivAt f f' τ) :
    HasDerivAt (fun τ ↦ (f τ)ᵀ) f'ᵀ τ :=
  ((transposeCLM (d := d)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt τ hf

theorem continuousOn_transpose {f : ℝ → 𝕄} {s : Set ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun τ ↦ (f τ)ᵀ) s :=
  (transposeCLM (d := d)).continuous.comp_continuousOn hf

/-- **The inverse propagator** `Q`: the solution of `Q' = i Q K`, `Q(-1/2) = 1` (the transpose of the
propagator of `-Kᵀ`). -/
def cellPropInv (K : ℝ → 𝕄) (τ : ℝ) : 𝕄 := (cellProp (fun σ ↦ -(K σ)ᵀ) τ)ᵀ

theorem cellPropInv_start (K : ℝ → 𝕄) : cellPropInv K (-1 / 2) = 1 := by
  rw [cellPropInv, cellProp_start, Matrix.transpose_one]

theorem continuousOn_neg_transpose {K : ℝ → 𝕄} {s : Set ℝ} (hK : ContinuousOn K s) :
    ContinuousOn (fun σ ↦ -(K σ)ᵀ) s :=
  (continuousOn_transpose hK).neg

theorem continuousOn_cellPropInv {K : ℝ → 𝕄} (hK : ContinuousOn K (Icc (-1 / 2 : ℝ) (1 / 2))) :
    ContinuousOn (cellPropInv K) (Icc (-1 / 2 : ℝ) (1 / 2)) :=
  continuousOn_transpose (continuousOn_cellProp (continuousOn_neg_transpose hK))

/-- `Q' = i Q K` in the open cell. -/
theorem hasDerivAt_cellPropInv {K : ℝ → 𝕄} (hK : ContinuousOn K (Icc (-1 / 2 : ℝ) (1 / 2))) {τ : ℝ}
    (hτ : τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    HasDerivAt (cellPropInv K) (I • (cellPropInv K τ * K τ)) τ := by
  have h := hasDerivAt_transpose (hasDerivAt_cellProp (continuousOn_neg_transpose hK) hτ)
  convert h using 1
  simp only [cellPropInv, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_neg,
    Matrix.transpose_transpose, mul_neg, smul_neg, neg_smul, neg_neg]

/-- `Q(τ) P(τ) = 1` on the cell. -/
theorem cellPropInv_mul_cellProp {K : ℝ → 𝕄} (hK : ContinuousOn K (Icc (-1 / 2 : ℝ) (1 / 2))) :
    ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), cellPropInv K τ * cellProp K τ = 1 := by
  have hFc : ContinuousOn (fun τ ↦ cellPropInv K τ * cellProp K τ) (Icc (-1 / 2 : ℝ) (1 / 2)) :=
    (continuousOn_cellPropInv hK).mul (continuousOn_cellProp hK)
  have hF' : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt (fun τ ↦ cellPropInv K τ * cellProp K τ) ((0 : ℝ → 𝕄) τ) τ := by
    intro τ hτ
    have := (hasDerivAt_cellPropInv hK hτ).mul (hasDerivAt_cellProp hK hτ)
    convert this using 1
    simp only [Pi.zero_apply, smul_mul_assoc, mul_neg, mul_smul_comm, neg_smul, mul_assoc,
      add_neg_cancel]
  have hd := hasDerivWithinAt_Ici_of_Ioo (by norm_num) hFc continuousOn_const hF'
  intro τ hτ
  have := constant_of_has_deriv_right_zero hFc (fun x hx ↦ hd x hx) τ hτ
  rw [this, cellPropInv_start, cellProp_start, one_mul]

/-- `P(τ) Q(τ) = 1` on the cell. -/
theorem cellProp_mul_cellPropInv {K : ℝ → 𝕄} (hK : ContinuousOn K (Icc (-1 / 2 : ℝ) (1 / 2))) :
    ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), cellProp K τ * cellPropInv K τ = 1 := fun τ hτ ↦
  mul_eq_one_comm.mp (cellPropInv_mul_cellProp hK τ hτ)

/-- **The two-time propagator** `U(τ ← σ) = P(τ) Q(σ)` satisfies `‖U(τ ← σ) - 1‖ ≤ e^{V(τ - σ)} - 1`
for `σ ≤ τ` in the cell and `‖K‖ ≤ V`. -/
theorem norm_cellProp_mul_cellPropInv_sub_one_le {K : ℝ → 𝕄}
    (hK : ContinuousOn K (Icc (-1 / 2 : ℝ) (1 / 2))) {V : ℝ} (hV : 0 ≤ V)
    (hKb : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖K τ‖ ≤ V) {σ τ : ℝ}
    (hσ : σ ∈ Icc (-1 / 2 : ℝ) (1 / 2)) (hτ : τ ∈ Icc (-1 / 2 : ℝ) (1 / 2)) (hστ : σ ≤ τ) :
    ‖cellProp K τ * cellPropInv K σ - 1‖ ≤ Real.exp (V * (τ - σ)) - 1 := by
  have hsub : Icc σ τ ⊆ Icc (-1 / 2 : ℝ) (1 / 2) := Icc_subset_Icc hσ.1 hτ.2
  refine norm_sub_one_le_of_hasDerivAt (X := fun ρ ↦ cellProp K ρ * cellPropInv K σ) hστ hV
    (hK.mono hsub) (fun ρ hρ ↦ hKb ρ (hsub hρ))
    (((continuousOn_cellProp hK).mono hsub).mul continuousOn_const)
    (cellProp_mul_cellPropInv hK σ hσ) (fun ρ hρ ↦ ?_) τ ⟨hστ, le_rfl⟩
  have := (hasDerivAt_cellProp hK ⟨hσ.1.trans_lt hρ.1, hρ.2.trans_le hτ.2⟩).mul_const
    (cellPropInv K σ)
  convert this using 1
  rw [smul_mul_assoc, mul_assoc]

/-! ## Duhamel's formula -/

/-- **Duhamel's formula:** for two generators `K₁, K₂` continuous on the cell,
`P₂(1/2) - P₁(1/2) = -i ∫_{-1/2}^{1/2} P₂(1/2) Q₂(σ) (K₂(σ) - K₁(σ)) P₁(σ) dσ`. -/
theorem duhamel {K₁ K₂ : ℝ → 𝕄} (hK₁ : ContinuousOn K₁ (Icc (-1 / 2 : ℝ) (1 / 2)))
    (hK₂ : ContinuousOn K₂ (Icc (-1 / 2 : ℝ) (1 / 2))) :
    cellProp K₂ (1 / 2) - cellProp K₁ (1 / 2) = (-I) • ∫ σ in (-1 / 2 : ℝ)..(1 / 2),
      cellProp K₂ (1 / 2) * cellPropInv K₂ σ * (K₂ σ - K₁ σ) * cellProp K₁ σ := by
  set F : ℝ → 𝕄 := fun σ ↦ cellProp K₂ (1 / 2) * cellPropInv K₂ σ * cellProp K₁ σ with hFdef
  set G : ℝ → 𝕄 := fun σ ↦ cellProp K₂ (1 / 2) * cellPropInv K₂ σ * (K₂ σ - K₁ σ) * cellProp K₁ σ
    with hGdef
  have hFc : ContinuousOn F (Icc (-1 / 2 : ℝ) (1 / 2)) :=
    ((continuousOn_const.mul (continuousOn_cellPropInv hK₂)).mul (continuousOn_cellProp hK₁))
  have hGc : ContinuousOn G (Icc (-1 / 2 : ℝ) (1 / 2)) :=
    (((continuousOn_const.mul (continuousOn_cellPropInv hK₂)).mul (hK₂.sub hK₁)).mul
      (continuousOn_cellProp hK₁))
  have hF' : ∀ σ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt F (I • G σ) σ := by
    intro σ hσ
    have := ((hasDerivAt_cellPropInv hK₂ hσ).const_mul (cellProp K₂ (1 / 2))).mul
      (hasDerivAt_cellProp hK₁ hσ)
    convert this using 1
    simp only [hGdef, mul_sub, sub_mul, smul_sub, mul_neg, mul_smul_comm, smul_mul_assoc, neg_smul,
      mul_assoc]
    abel
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (by norm_num) hFc
    (fun σ hσ ↦ (hF' σ hσ).hasDerivWithinAt)
    ((hGc.const_smul I).intervalIntegrable_of_Icc (by norm_num))
  rw [intervalIntegral.integral_smul] at hftc
  have hF1 : F (1 / 2) = cellProp K₁ (1 / 2) := by
    simp only [hFdef]
    rw [cellProp_mul_cellPropInv hK₂ _ (by norm_num), one_mul]
  have hF0 : F (-1 / 2) = cellProp K₂ (1 / 2) := by
    simp only [hFdef]
    rw [cellPropInv_start, cellProp_start, mul_one, mul_one]
  rw [hF1, hF0] at hftc
  calc cellProp K₂ (1 / 2) - cellProp K₁ (1 / 2)
      = -(I • ∫ σ in (-1 / 2 : ℝ)..(1 / 2), G σ) := by rw [hftc]; abel
    _ = (-I) • ∫ σ in (-1 / 2 : ℝ)..(1 / 2), G σ := by rw [neg_smul]

/-! ## Hermitian generators: unitarity -/

/-- The conjugate transpose is real-differentiable: `(P†)' = (P')†`. -/
theorem hasDerivAt_star_real {f : ℝ → 𝕄} {f' : 𝕄} {τ : ℝ} (hf : HasDerivAt f f' τ) :
    HasDerivAt (fun τ ↦ star (f τ)) (star f') τ :=
  ((starL' ℝ : 𝕄 ≃L[ℝ] 𝕄) : 𝕄 →L[ℝ] 𝕄).hasFDerivAt.comp_hasDerivAt τ hf

/-- For a Hermitian generator the propagator is unitary: `P(τ)† = Q(τ) = P(τ)⁻¹` on the cell
("for real `z`, `U_E` is unitary"). -/
theorem star_cellProp_eq_cellPropInv {K : ℝ → 𝕄} (hK : ContinuousOn K (Icc (-1 / 2 : ℝ) (1 / 2)))
    (hherm : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), (K τ).IsHermitian) :
    ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), star (cellProp K τ) = cellPropInv K τ := by
  -- both `(star ∘ P)ᵀ` and `Qᵀ` solve `Y' = -i (-Kᵀ) Y` from `Y(-1/2) = 1`
  have hKT := continuousOn_neg_transpose hK
  have hstar : ContinuousOn (fun τ ↦ star (cellProp K τ)) (Icc (-1 / 2 : ℝ) (1 / 2)) :=
    (continuousOn_cellProp hK).star
  have hY : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt (fun τ ↦ (star (cellProp K τ))ᵀ) (-I • (-(K τ)ᵀ * (star (cellProp K τ))ᵀ)) τ := by
    intro τ hτ
    have h := hasDerivAt_transpose (hasDerivAt_star_real (hasDerivAt_cellProp hK hτ))
    convert h using 1
    have hH : star (K τ) = K τ := (hherm τ (Ioo_subset_Icc_self hτ)).eq
    simp only [star_smul, Matrix.star_mul, star_neg, Complex.star_def, Complex.conj_I, hH,
      Matrix.transpose_smul, Matrix.transpose_mul, neg_mul, smul_neg, neg_smul, neg_neg]
  have heq := eq_of_hasDerivAt (by norm_num) hKT (continuousOn_transpose hstar) hY
    (continuousOn_cellProp hKT) (fun τ hτ ↦ hasDerivAt_cellProp hKT hτ)
    (by simp only [cellProp_start, star_one, Matrix.transpose_one])
  intro τ hτ
  have := heq τ hτ
  rw [cellPropInv, ← this, Matrix.transpose_transpose]

end RoundedClocksExt
