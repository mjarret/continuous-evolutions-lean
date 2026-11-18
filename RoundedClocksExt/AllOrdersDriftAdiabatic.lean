/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDriftAverage

/-!
# The first adiabatic theorem for finite matrices (item (11), the input [JRS, Theorem 1] of `thm:drift`)

The proof of Theorem `thm:drift` (samples.tex, Section 4) uses the first adiabatic theorem of Jansen–Ruskai–Seiler for the
eigenprojectors of `H`: `‖U(Tr) P_p(0) U(Tr)⁻¹ − P_p(r)‖ = O(1/T)` uniformly in `r ∈ [0, 1]`. For finite matrices it
follows by the integration by parts of `norm_integral_conj_comm_le`, so it is proved here rather than assumed.
`norm_conj_sub_le_of_comm` is the abstract step: if `[H, P] = 0` and `P' = [H, X]` with `X ∈ C¹`, then
`‖V(r) P(0) V(r)⁻¹ − P(r)‖ ≤ (2‖X‖_∞ + ‖X'‖_∞)/T` for `∂_u V = −iT H V`, `V(0) = 1`, `V` unitary.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **The abstract adiabatic step.** If `∂_u V = −iT H V` off a countable set, `V(0) = 1`, `V` unitary, `H` Hermitian,
`[H, P] = 0` and `P' = [H, X]` with `‖X‖ ≤ a`, `‖X'‖ ≤ b`, then `‖V(r) P(0) V(r)⁻¹ − P(r)‖ ≤ (2a + b)/T`
for every `r ∈ [0, 1]`. -/
theorem norm_conj_sub_le_of_comm {V H P P' X X' : ℝ → 𝕄} {T a b r : ℝ} (hT : 0 < T) (hb0 : 0 ≤ b)
    (hr : r ∈ Icc (0 : ℝ) 1) {S : Set ℝ} (hS : S.Countable)
    (hVc : ContinuousOn V (Icc 0 1)) (hV0 : V 0 = 1) (hVu : ∀ u ∈ Icc (0 : ℝ) 1, star (V u) * V u = 1)
    (hVd : ∀ u ∈ Ioo (0 : ℝ) 1, u ∉ S → HasDerivAt V (-((T : ℂ) * I) • (H u * V u)) u)
    (hH : ∀ u ∈ Ioo (0 : ℝ) 1, (H u).IsHermitian)
    (hPc : ContinuousOn P (Icc 0 1)) (hPd : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt P (P' u) u)
    (hHP : ∀ u ∈ Ioo (0 : ℝ) 1, H u * P u - P u * H u = 0)
    (hP' : ∀ u ∈ Ioo (0 : ℝ) 1, P' u = H u * X u - X u * H u)
    (hXc : ContinuousOn X (Icc 0 1)) (hXd : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt X (X' u) u)
    (ha : ∀ u ∈ Icc (0 : ℝ) 1, ‖X u‖ ≤ a) (hb : ∀ u ∈ Ioo (0 : ℝ) 1, ‖X' u‖ ≤ b) :
    ‖V r * P 0 * star (V r) - P r‖ ≤ (2 * a + b) / T := by
  have hc0 : ((T : ℂ) * I) ≠ 0 := mul_ne_zero (by exact_mod_cast hT.ne') I_ne_zero
  set f : ℝ → 𝕄 := fun u ↦ star (V u) * P u * V u with hf
  set g : ℝ → 𝕄 := fun u ↦ star (V u) * X u * V u with hg
  set h : ℝ → 𝕄 := fun u ↦ f u - ((T : ℂ) * I)⁻¹ • g u with hh
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1, u ∉ S →
      HasDerivAt h (-(((T : ℂ) * I)⁻¹ • (star (V u) * X' u * V u))) u := by
    intro u hu huS
    have h1 := hasDerivAt_conj_evol (hVd u hu huS) (hH u hu) (hPd u hu)
    have h2 := hasDerivAt_conj_evol (hVd u hu huS) (hH u hu) (hXd u hu)
    have h3 := h1.sub (h2.const_smul ((T : ℂ) * I)⁻¹)
    convert h3 using 1
    rw [hHP u hu, hP' u hu, smul_add, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, add_zero]
    abel
  have hWsc : ContinuousOn (fun u ↦ star (V u)) (Icc 0 1) := hVc.star
  have hhc : ContinuousOn h (Icc 0 1) :=
    ((hWsc.mul hPc).mul hVc).sub (((hWsc.mul hXc).mul hVc).const_smul _)
  have hsub : Icc 0 r ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hr.2
  have hnc : ‖((T : ℂ) * I)⁻¹‖ = T⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
  have hmvt := norm_sub_le_integral_off_countable (f := h) (B := fun _ ↦ b / T) S hS hr.1 (hhc.mono hsub)
    (fun t ht htS ↦ (hderiv t ⟨ht.1, ht.2.trans_le hr.2⟩ htS).differentiableAt)
    (fun t ht htS ↦ by
      have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_le hr.2⟩
      rw [(hderiv t ht' htS).deriv, norm_neg, norm_smul, hnc, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right
        ((norm_star_mul_mul_le (hVu t (Ioo_subset_Icc_self ht'))).trans (hb t ht')) hT.le)
    intervalIntegrable_const
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmvt
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hf0 : f 0 = P 0 := by simp only [hf, hV0, star_one, Matrix.one_mul, Matrix.mul_one]
  have hgr : ‖g r‖ ≤ a := (norm_star_mul_mul_le (hVu r hr)).trans (ha r hr)
  have hg0 : ‖g 0‖ ≤ a := (norm_star_mul_mul_le (hVu 0 h0)).trans (ha 0 h0)
  have hfr : ‖f r - P 0‖ ≤ (2 * a + b) / T := by
    have e : f r - P 0 = (h r - h 0) + ((T : ℂ) * I)⁻¹ • (g r - g 0) := by
      rw [← hf0]; simp only [hh, smul_sub]; abel
    rw [e]
    calc ‖(h r - h 0) + ((T : ℂ) * I)⁻¹ • (g r - g 0)‖ ≤ r * (b / T) + T⁻¹ * (a + a) := by
          refine (norm_add_le _ _).trans (add_le_add hmvt ?_)
          rw [norm_smul, hnc]
          exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hgr hg0)) (inv_nonneg.mpr hT.le)
      _ ≤ 1 * (b / T) + T⁻¹ * (a + a) := by
          gcongr
          exact hr.2
      _ = (2 * a + b) / T := by field_simp; ring
  have hVr' : V r * star (V r) = 1 := mul_eq_one_comm.mp (hVu r hr)
  have e2 : V r * P 0 * star (V r) - P r = star (star (V r)) * (P 0 - f r) * star (V r) := by
    rw [star_star]
    simp only [hf, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, hVr', Matrix.one_mul]
    rw [Matrix.mul_assoc (P r), hVr', Matrix.mul_one]
  have hss : star (star (V r)) * star (V r) = 1 := by rw [star_star]; exact hVr'
  rw [e2]
  refine (norm_star_mul_mul_le hss).trans ?_
  rw [norm_sub_rev]
  exact hfr

section Spectral

variable {H : ℝ → Matrix (Fin d) (Fin d) ℂ}

/-- The `C¹` solution `X_p = Σ_{q ≠ p} (P_q P_p' P_p − P_p P_p' P_q)/(λ_q − λ_p)` of `P_p' = [H, X_p]`. -/
def adiabX (S : SimpleSpectrum H) (p : Fin d) (u : ℝ) : 𝕄 :=
  ∑ q ∈ Finset.univ.erase p, (((S.lam q u - S.lam p u)⁻¹ : ℝ) : ℂ) •
    (S.P q u * derivWithin (S.P p) (Icc 0 1) u * S.P p u - S.P p u * derivWithin (S.P p) (Icc 0 1) u * S.P q u)

theorem SimpleSpectrum.comm_proj (S : SimpleSpectrum H) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (p : Fin d) :
    H u * S.P p u - S.P p u * H u = 0 := by
  rw [S.mul_proj_eq hu, S.proj_mul_eq hu, sub_self]

theorem SimpleSpectrum.hasDerivAt_P (S : SimpleSpectrum H) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (p : Fin d) :
    HasDerivAt (S.P p) (derivWithin (S.P p) (Icc 0 1) u) u :=
  (((S.P_contDiff p).differentiableOn (by simp)) u (Ioo_subset_Icc_self hu)).hasDerivWithinAt.hasDerivAt
    (Icc_mem_nhds hu.1 hu.2)

/-- `P_p' = [H, X_p]` inside `[0, 1]`. -/
theorem SimpleSpectrum.deriv_P_eq_comm (S : SimpleSpectrum H) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (p : Fin d) :
    derivWithin (S.P p) (Icc 0 1) u = H u * adiabX S p u - adiabX S p u * H u := by
  have hu' := Ioo_subset_Icc_self hu
  rw [S.derivP_eq_sum p hu']
  set D := derivWithin (S.P p) (Icc 0 1) u
  -- `ad_H` on the blocks of `D`, in the resolution of `H u` by `S`
  have hR : ∀ q r, H u * (S.P q u * D * S.P r u) - S.P q u * D * S.P r u * H u =
      ((S.lam q u - S.lam r u : ℝ) : ℂ) • (S.P q u * D * S.P r u) := fun q r ↦ by
    simpa only [S.res_H, S.res_P, S.res_μ] using (S.res hu').ad_block D q r
  simp only [adiabX, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hne : S.lam q u - S.lam p u ≠ 0 :=
    sub_ne_zero.mpr fun he ↦ Finset.ne_of_mem_erase hq ((S.lam_strictMono u hu').injective he)
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Matrix.mul_sub, Matrix.sub_mul, sub_sub_sub_comm, hR, hR,
    ← neg_sub (S.lam q u), Complex.ofReal_neg, neg_smul, sub_neg_eq_add, ← smul_add, smul_smul,
    ← Complex.ofReal_mul, inv_mul_cancel₀ hne, Complex.ofReal_one, one_smul]

theorem SimpleSpectrum.contDiffOn_adiabX (S : SimpleSpectrum H) (p : Fin d) :
    ContDiffOn ℝ ∞ (adiabX S p) (Icc 0 1) := by
  have hu := uniqueDiffOn_Icc (zero_lt_one' ℝ)
  have hD : ContDiffOn ℝ ∞ (derivWithin (S.P p) (Icc 0 1)) (Icc 0 1) :=
    (S.P_contDiff p).derivWithin hu (m := ∞) (by simp)
  have hterm : ∀ q ∈ Finset.univ.erase p, ContDiffOn ℝ ∞ (fun u ↦ (((S.lam q u - S.lam p u)⁻¹ : ℝ) : ℂ) •
      (S.P q u * derivWithin (S.P p) (Icc 0 1) u * S.P p u -
        S.P p u * derivWithin (S.P p) (Icc 0 1) u * S.P q u)) (Icc 0 1) := by
    intro q hq
    have hqp : q ≠ p := Finset.ne_of_mem_erase hq
    have hinv : ContDiffOn ℝ ∞ (fun u ↦ (S.lam q u - S.lam p u)⁻¹) (Icc 0 1) :=
      ((S.lam_contDiff q).sub (S.lam_contDiff p)).inv fun u hu ↦
        sub_ne_zero.mpr fun he ↦ hqp ((S.lam_strictMono u hu).injective he)
    have h1 : ContDiffOn ℝ ∞ (fun u ↦ ((((S.lam q u - S.lam p u)⁻¹ : ℝ)) : ℂ)) (Icc 0 1) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn hinv
    have h2 : ContDiffOn ℝ ∞ (fun u ↦ S.P q u * derivWithin (S.P p) (Icc 0 1) u * S.P p u -
        S.P p u * derivWithin (S.P p) (Icc 0 1) u * S.P q u) (Icc 0 1) :=
      (((S.P_contDiff q).mul hD).mul (S.P_contDiff p)).sub (((S.P_contDiff p).mul hD).mul (S.P_contDiff q))
    exact h1.smul h2
  exact ContDiffOn.sum hterm

/-- **The first adiabatic theorem** ([JRS, Theorem 1] for the eigenprojectors of a finite Hermitian family with simple
spectrum, proved by integration by parts): `‖U(Tr) P_p(0) U(Tr)⁻¹ − P_p(r)‖ ≤ c/T` uniformly in `r ∈ [0, 1]`, for every
evolution `U` of `H(t/T)` on `[0, T]`. -/
theorem SimpleSpectrum.adiabatic_first (S : SimpleSpectrum H) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hHc : ContinuousOn H (Icc 0 1)) (p : Fin d) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ T : ℝ, 0 < T → ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ H (t / T)) U 0 T →
      ∀ r ∈ Icc (0 : ℝ) 1, ‖U (T * r) * S.P p 0 * star (U (T * r)) - S.P p r‖ ≤ c / T := by
  have hX := S.contDiffOn_adiabX p
  have hu := uniqueDiffOn_Icc (zero_lt_one' ℝ)
  have hX'c : ContinuousOn (derivWithin (adiabX S p) (Icc 0 1)) (Icc 0 1) :=
    hX.continuousOn_derivWithin hu (by simp)
  obtain ⟨a', ha'⟩ := isCompact_Icc.exists_bound_of_continuousOn hX.continuousOn
  obtain ⟨b', hb'⟩ := isCompact_Icc.exists_bound_of_continuousOn hX'c
  set a := max a' 0
  set b := max b' 0
  refine ⟨2 * a + b, by positivity, fun T hT U hU r hr ↦ ?_⟩
  have hmapsT : MapsTo (fun s : ℝ ↦ T * s) (Icc 0 1) (Icc 0 T) := fun s hs ↦
    ⟨mul_nonneg hT.le hs.1, by nlinarith [hs.2]⟩
  have hmaps' : MapsTo (fun t : ℝ ↦ t / T) (Icc 0 T) (Icc 0 1) := fun t ht ↦
    ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩
  have hUd : ∀ t ∈ Icc 0 T, HasDerivWithinAt U (-I • (H (t / T) * U t)) (Icc 0 T) t :=
    hasDerivWithinAt_of_isEvolution hT (fun t ht ↦ hH _ (hmaps' ht))
      (hHc.comp (continuous_id.div_const _).continuousOn hmaps') hU
  set V : ℝ → 𝕄 := fun s ↦ U (T * s) with hVdef
  have hV : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt V (-((T : ℂ) * I) • (H s * V s)) (Icc 0 1) s := by
    intro s hs
    have hl : HasDerivWithinAt (fun s : ℝ ↦ T * s) T (Icc 0 1) s := by
      simpa using (hasDerivWithinAt_id s (Icc (0 : ℝ) 1)).const_mul T
    have h1 := (hUd (T * s) (hmapsT hs)).scomp s hl hmapsT
    refine h1.congr_deriv ?_
    rw [mul_div_cancel_left₀ s hT.ne', ← Complex.coe_smul, smul_smul]
    congr 1
    ring
  have hVc : ContinuousOn V (Icc 0 1) := fun s hs ↦ (hV s hs).continuousWithinAt
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hV0 : V 0 = 1 := by simp only [hVdef, mul_zero]; exact hU.2.1
  have hVu : ∀ u ∈ Icc (0 : ℝ) 1, star (V u) * V u = 1 := fun u hu ↦ hU.2.2.1 _ (hmapsT hu)
  exact norm_conj_sub_le_of_comm (V := V) (H := H) (P := S.P p) (X := adiabX S p)
    (P' := fun u ↦ derivWithin (S.P p) (Icc 0 1) u) (X' := derivWithin (adiabX S p) (Icc 0 1)) (a := a) (b := b) hT (le_max_right _ _) hr Set.countable_empty hVc hV0 hVu
    (fun u hu _ ↦ (hV u (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2))
    (fun u hu ↦ hH u (Ioo_subset_Icc_self hu)) (S.P_contDiff p).continuousOn (fun u hu ↦ S.hasDerivAt_P hu p)
    (fun u hu ↦ S.comm_proj (Ioo_subset_Icc_self hu) p) (fun u hu ↦ S.deriv_P_eq_comm hu p) hX.continuousOn
    (fun u hu ↦ ((hX.differentiableOn (by simp)) u (Ioo_subset_Icc_self hu)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hu.1 hu.2))
    (fun u hu ↦ (ha' u hu).trans (le_max_left _ _))
    (fun u hu ↦ (hb' u (Ioo_subset_Icc_self hu)).trans (le_max_left _ _))

end Spectral

end RoundedClocksExt
