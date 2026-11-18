/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersIntervalAnalytic

/-!
# Theorem `all`: the end factors are `1 + O(1/T)`

Theorem `all` of `analysis/higher-order/allorders.tex` writes, for the product with half-step phases
`V(T) = e^{-iH(1)/2} e^{-iH((T-1)/T)} ⋯ e^{-iH(0)} e^{iH(0)/2}`,
`‖V(T) - F₁ Ũ_K(T ← 0) F₀‖ ≤ C_K/T^K` with the end factors
`F₀ = Ũ_K(1/2 ← 0)⁻¹ e^{-iH(0)/2}` and `F₁ = e^{-iH(1)/2} Ũ_K(T ← T - 1/2)⁻¹`, "where
`F₀, F₁ = 1 + O(1/T)` are the inverse interaction-picture propagators of the two end half-cells".
The inequality is `all_orders_global_halfstep_on`; this file proves the clause `F₀, F₁ = 1 + O(1/T)`
(`end_factors_sub_one_le`): `‖F₀ - 1‖ ≤ C/T` and `‖F₁ - 1‖ ≤ C/T` for every `T ≥ 2` and every
evolution `Ũ_K` of `t ↦ K̃_K(t/T)` on `[0, T]`, with `C` depending on `H` and `K` only.

Proof, as in the note: in the interaction picture around `H(0)`, `Ũ_K(1/2 ← 0) = e^{-iH(0)/2} 𝒯(-i∫₀^{1/2} u)`
and `𝒯(-i∫₀^{1/2} u) = 1 + O(ε)`. Here this is the library's Duhamel inequality
`‖U(b) - V(b)‖ ≤ ∫ₐᵇ ‖K - G‖` (`UnitaryProducts.Paper.duhamel`) for the evolution `Ũ_K` of
`K̃_K(t/T)` and the evolution `e^{-itH(0)}` of the constant generator `H(0)` on `[0, 1/2]`: on that half
cell `‖K̃_K(t/T) - H(0)‖ ≤ (L/2 + Σₙ ‖Φₙ‖_∞)/T` (`L` a Lipschitz constant of `H` on `[0, 1]`), so
`‖Ũ_K(1/2) - e^{-iH(0)/2}‖ ≤ C/T`, and `‖F₀ - 1‖ = ‖Ũ_K(1/2)⁻¹ (e^{-iH(0)/2} - Ũ_K(1/2))‖` is the same
quantity; likewise for `F₁` on `[T - 1/2, T]` with the evolution restarted at `T - 1/2`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## Restricting and restarting evolutions -/

/-- An evolution on `[a, b]` is an evolution on `[a, c]` for `c ≤ b`. -/
theorem IsEvolution.restrict {G U : ℝ → 𝕄} {a b c : ℝ} (hU : IsEvolution G U a b) (hc : c ≤ b) :
    IsEvolution G U a c := by
  obtain ⟨hcont, h0, hunit, S, hS, hder⟩ := hU
  have hsub : Icc a c ⊆ Icc a b := Icc_subset_Icc le_rfl hc
  exact ⟨hcont.mono hsub, h0, fun t ht ↦ hunit t (hsub ht), S, hS,
    fun t ht hts ↦ (hder t (hsub ht) hts).mono hsub⟩

/-- An evolution on `[0, T]` restarted at `a`: `t ↦ U(t) U(a)⁻¹` is an evolution of the same
generator on `[a, b]` for `0 ≤ a ≤ b ≤ T`. -/
theorem IsEvolution.restart {G U : ℝ → 𝕄} {T a b : ℝ} (hU : IsEvolution G U 0 T) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ T) : IsEvolution G (fun t ↦ U t * star (U a)) a b := by
  obtain ⟨hcont, -, hunit, S, hS, hder⟩ := hU
  have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
  have haT : a ∈ Icc 0 T := ⟨ha, hab.trans hb⟩
  have hUa : U a * star (U a) = 1 := mul_eq_one_comm.mp (hunit a haT)
  refine ⟨(hcont.mono hsub).mul continuousOn_const, hUa, fun t ht ↦ ?_, S, hS,
    fun t ht hts ↦ ?_⟩
  · show star (U t * star (U a)) * (U t * star (U a)) = 1
    rw [StarMul.star_mul, star_star, mul_assoc, ← mul_assoc (star (U t)), hunit t (hsub ht), one_mul, hUa]
  · have h := ((hder t (hsub ht) hts).mono hsub).mul_const (star (U a))
    refine h.congr_deriv ?_
    simp only [smul_mul_assoc, mul_assoc]

/-- The constant generator `G` generates `t ↦ e^{-i(t-a)G}` on `[a, b]`. -/
theorem isEvolution_evol_sub {G : 𝕄} (hG : G.IsHermitian) (a b : ℝ) :
    IsEvolution (fun _ ↦ G) (fun t ↦ evol G (t - a)) a b := by
  refine ⟨((continuous_evol' G).comp (continuous_id.sub continuous_const)).continuousOn,
    by simp [evol_zero], fun t _ ↦ star_evol_mul_self hG _, ∅, countable_empty, fun t _ _ ↦ ?_⟩
  have h := (hasDerivAt_evol G (t - a)).comp_sub_const t a
  refine h.hasDerivWithinAt.congr_deriv ?_
  simp only [smul_mul_assoc]

/-! ## The end factors -/

/-- `end_factors_sub_one_le_abs` with the constant explicit: from a bound `L` on `H'` and bounds `M n` on
the corrections over `[0, 1]`, the end factors are within `(L/2 + Σ_{n ≤ K} M n)/2 / T` of `1`. -/
theorem end_factors_sub_one_le_of_bound (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    {Φ : ℕ → ℝ → 𝕄} (hΦsm : ∀ n, ContDiffOn ℝ ∞ (Φ n) (Icc 0 1))
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) (K : ℕ) {L : ℝ}
    (hL : ∀ y ∈ Icc (0 : ℝ) 1, ‖derivWithin H (Icc 0 1) y‖ ≤ L) {M : ℕ → ℝ}
    (hM : ∀ n ∈ Finset.Icc 1 K, ∀ y ∈ Icc (0 : ℝ) 1, ‖Φ n y‖ ≤ M n) :
    ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄,
      IsEvolution (fun t ↦ corrGen H (Φ) K (1 / T) (t / T)) U 0 T →
      ‖star (U (1 / 2)) * evol (H 0) (1 / 2) - 1‖ ≤ (L / 2 + ∑ n ∈ Finset.Icc 1 K, M n) / 2 / T ∧
      ‖evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T)) - 1‖ ≤
        (L / 2 + ∑ n ∈ Finset.Icc 1 K, M n) / 2 / T := by
  -- a Lipschitz constant of `H` on `[0, 1]`
  have hdiff : DifferentiableOn ℝ H (Icc 0 1) := hsm.differentiableOn (by simp)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 ⟨le_rfl, zero_le_one⟩)
  have hLip : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ‖H y - H x‖ ≤ L * ‖y - x‖ :=
    fun x hx y hy ↦ (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_derivWithin_le hdiff hL hx hy
  -- bounds on the corrections
  have hM0 : ∀ n ∈ Finset.Icc 1 K, 0 ≤ M n := fun n hn ↦
    (norm_nonneg _).trans (hM n hn 0 ⟨le_rfl, zero_le_one⟩)
  set Mtot : ℝ := ∑ n ∈ Finset.Icc 1 K, M n with hMtot
  have hMtot0 : 0 ≤ Mtot := Finset.sum_nonneg fun n hn ↦ hM0 n hn
  set B : ℝ := L / 2 + Mtot with hB
  have hB0 : 0 ≤ B := by positivity
  intro T hT U hU
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  set G : ℝ → 𝕄 := fun t ↦ corrGen H (Φ) K (1 / T) (t / T) with hGdef
  have hmaps : MapsTo (fun t : ℝ ↦ t / T) (Icc 0 T) (Icc 0 1) := fun t ht ↦
    ⟨div_nonneg ht.1 hTpos.le, (div_le_one hTpos).mpr ht.2⟩
  have hGc : ContinuousOn G (Icc 0 T) :=
    (continuousOn_corrGen hsm hΦsm K _).comp
      (continuous_id.div_const _).continuousOn hmaps
  -- the generator is within `B/T` of `H(s₀)` on a half cell around `s₀`
  have hgen : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s₀ ∈ Icc (0 : ℝ) 1, ‖s - s₀‖ ≤ 1 / (2 * T) →
      ‖corrGen H (Φ) K (1 / T) s - H s₀‖ ≤ B / T := by
    intro s hs s₀ hs₀ hd
    unfold corrGen
    rw [add_sub_right_comm]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖H s - H s₀‖ ≤ L * (1 / (2 * T)) :=
      (hLip s₀ hs₀ s hs).trans (mul_le_mul_of_nonneg_left hd hL0)
    have h2 : ‖∑ n ∈ Finset.Icc 1 K, (1 / (T : ℝ)) ^ n • Φ n s‖ ≤ Mtot / T := by
      refine (norm_sum_le _ _).trans ?_
      rw [hMtot, Finset.sum_div]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hpow : (1 / (T : ℝ)) ^ n ≤ (1 / (T : ℝ)) ^ 1 :=
        pow_le_pow_of_le_one (by positivity) ((div_le_one hTpos).mpr hT1) hn1
      calc (1 / (T : ℝ)) ^ n * ‖Φ n s‖ ≤ (1 / (T : ℝ)) ^ 1 * M n :=
            mul_le_mul hpow (hM n hn s hs) (norm_nonneg _) (by positivity)
        _ = M n / T := by rw [pow_one]; ring
    calc ‖H s - H s₀‖ + ‖∑ n ∈ Finset.Icc 1 K, (1 / (T : ℝ)) ^ n • Φ n s‖
        ≤ L * (1 / (2 * T)) + Mtot / T := add_le_add h1 h2
      _ = B / T := by rw [hB]; field_simp
  -- the Duhamel bound on a half cell `[a, a + 1/2]`
  have hhalf : ∀ (a : ℝ) (s₀ : ℝ), 0 ≤ a → a + 1 / 2 ≤ T → s₀ ∈ Icc (0 : ℝ) 1 →
      (∀ t ∈ Icc a (a + 1 / 2), ‖t / T - s₀‖ ≤ 1 / (2 * T)) →
      ‖U (a + 1 / 2) * star (U a) - evol (H s₀) (1 / 2)‖ ≤ B / 2 / T := by
    intro a s₀ ha haT hs₀ hclose
    have hV : IsEvolution G (fun t ↦ U t * star (U a)) a (a + 1 / 2) :=
      IsEvolution.restart hU ha (by linarith) haT
    have hW : IsEvolution (fun _ ↦ H s₀) (fun t ↦ evol (H s₀) (t - a)) a (a + 1 / 2) :=
      isEvolution_evol_sub (hH s₀ hs₀) a (a + 1 / 2)
    have hsub : Icc a (a + 1 / 2) ⊆ Icc 0 T := Icc_subset_Icc ha haT
    have hdu := duhamel (by linarith : a ≤ a + 1 / 2)
      (UnitaryProducts.Prose.regulated_of_continuousOn (hGc.mono hsub))
      (UnitaryProducts.Prose.regulated_of_continuousOn (continuousOn_const (c := H s₀))) hV hW
    simp only [add_sub_cancel_left] at hdu
    refine hdu.trans ?_
    have hint : (∫ t in a..a + 1 / 2, ‖G t - H s₀‖) ≤ B / T * |a + 1 / 2 - a| := by
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
      rw [uIoc_of_le (by linarith)] at ht
      rw [norm_norm]
      exact hgen (t / T) (hmaps (hsub ⟨ht.1.le, ht.2⟩)) s₀ hs₀ (hclose t ⟨ht.1.le, ht.2⟩)
    refine hint.trans (le_of_eq ?_)
    rw [show a + 1 / 2 - a = (1 / 2 : ℝ) by ring, abs_of_pos (by norm_num)]
    ring
  constructor
  · -- `F₀`
    have hU0 : U 0 = 1 := hU.2.1
    have h := hhalf 0 0 le_rfl (by linarith) ⟨le_rfl, zero_le_one⟩ (fun t ht ↦ by
      rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ht.1 hTpos.le)]
      rw [div_le_div_iff₀ hTpos (by positivity)]
      have := mul_le_mul_of_nonneg_right ht.2 hTpos.le
      linarith)
    rw [hU0, star_one, mul_one, zero_add] at h
    have hUhalf : star (U (1 / 2)) * U (1 / 2) = 1 := hU.2.2.1 _ ⟨by norm_num, by linarith⟩
    have hF0 : star (U (1 / 2)) * evol (H 0) (1 / 2) - 1 =
        star (U (1 / 2)) * (evol (H 0) (1 / 2) - U (1 / 2)) := by
      rw [mul_sub, hUhalf]
    rw [hF0]
    calc ‖star (U (1 / 2)) * (evol (H 0) (1 / 2) - U (1 / 2))‖
        ≤ ‖star (U (1 / 2))‖ * ‖evol (H 0) (1 / 2) - U (1 / 2)‖ := norm_mul_le _ _
      _ ≤ 1 * ‖evol (H 0) (1 / 2) - U (1 / 2)‖ := by
          gcongr
          exact norm_le_one_of_star_mul_self (by rw [star_star]; exact mul_eq_one_comm.mp hUhalf)
      _ ≤ B / 2 / T := by rw [one_mul, norm_sub_rev]; exact h
  · -- `F₁`
    have h := hhalf ((T : ℝ) - 1 / 2) 1 (by linarith) (by linarith) ⟨zero_le_one, le_rfl⟩
      (fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_sub_comm,
          abs_of_nonneg (by rw [sub_nonneg, div_le_one hTpos]; linarith [ht.2])]
        rw [show (1 : ℝ) - t / T = (T - t) / T by field_simp, div_le_div_iff₀ hTpos (by positivity)]
        have := mul_le_mul_of_nonneg_right (show (T : ℝ) - t ≤ 1 / 2 by linarith [ht.1]) hTpos.le
        linarith)
    rw [show (T : ℝ) - 1 / 2 + 1 / 2 = T by ring] at h
    set Z : 𝕄 := U T * star (U ((T : ℝ) - 1 / 2)) with hZ
    have hZZ : star Z * Z = 1 :=
      (IsEvolution.restart hU (a := (T : ℝ) - 1 / 2) (b := T) (by linarith) (by linarith)
        le_rfl).2.2.1 T
        ⟨by linarith, le_rfl⟩
    have hZZ' : Z * star Z = 1 := mul_eq_one_comm.mp hZZ
    have hstarZ : U ((T : ℝ) - 1 / 2) * star (U T) = star Z := by rw [hZ, StarMul.star_mul, star_star]
    have hF1 : evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T)) - 1 =
        (evol (H 1) (1 / 2) - Z) * star Z := by
      rw [hstarZ, sub_mul, hZZ']
    rw [hF1]
    calc ‖(evol (H 1) (1 / 2) - Z) * star Z‖ ≤ ‖evol (H 1) (1 / 2) - Z‖ * ‖star Z‖ := norm_mul_le _ _
      _ ≤ ‖evol (H 1) (1 / 2) - Z‖ * 1 := by
          gcongr
          exact norm_le_one_of_star_mul_self (by rw [star_star]; exact hZZ')
      _ ≤ B / 2 / T := by rw [mul_one, norm_sub_rev]; exact h

/-- `end_factors_sub_one_le`, abstract form: for any correction family `Φ` that is `C^∞` and Hermitian on `[0, 1]` and solves the
cell condition there at every order. -/
theorem end_factors_sub_one_le_abs (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) {Φ : ℕ → ℝ → 𝕄} (hΦsm : ∀ n, ContDiffOn ℝ ∞ (Φ n) (Icc 0 1))
    (hΦh : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (Φ n s).IsHermitian)
    (hΦcell : ∀ q, 1 ≤ q → ∀ s ∈ Icc (0 : ℝ) 1, cellCoeffOn (Icc 0 1) H Φ q s = 0)
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄,
      IsEvolution (fun t ↦ corrGen H (Φ) K (1 / T) (t / T)) U 0 T →
      ‖star (U (1 / 2)) * evol (H 0) (1 / 2) - 1‖ ≤ C / T ∧
      ‖evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T)) - 1‖ ≤ C / T := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hsm.continuousOn_derivWithin hD (by exact_mod_cast le_top))
  choose M hM using fun n ↦ isCompact_Icc.exists_bound_of_continuousOn (hΦsm n).continuousOn
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 ⟨le_rfl, zero_le_one⟩)
  have hM0 : ∀ n, 0 ≤ M n := fun n ↦ (norm_nonneg _).trans (hM n 0 ⟨le_rfl, zero_le_one⟩)
  have : 0 ≤ ∑ n ∈ Finset.Icc 1 K, M n := Finset.sum_nonneg fun n _ ↦ hM0 n
  exact ⟨_, by positivity, end_factors_sub_one_le_of_bound H hH hΦsm hsm K hL fun n _ ↦ hM n⟩


/-- Non-aliased form of `end_factors_sub_one_le`: the width hypothesis is replaced by invertibility of the cell average
`S(ad_{H(s)})` (`cellAvgL`) for every `s`; see `isUnit_cellAvgL_iff_nonAliased`. -/
theorem end_factors_sub_one_le_of_isUnit (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s)))
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄,
      IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T →
      ‖star (U (1 / 2)) * evol (H 0) (1 / 2) - 1‖ ≤ C / T ∧
      ‖evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T)) - 1‖ ≤ C / T :=
  end_factors_sub_one_le_abs (H := H) (hH := hH) (hsm := hsm) (K := K)
    (hΦsm := contDiffOn_PhiOn_of_isUnit (uniqueDiffOn_Icc zero_lt_one) H hunit hsm)
    (hΦh := PhiOn_isHermitian_of_isUnit H hH hunit) (hΦcell := cellCoeffOn_PhiOn_eq_zero_of_isUnit H hunit)

/-- **Theorem `all` (allorders.tex), the end factors `F₀, F₁ = 1 + O(1/T)`.** For `H` Hermitian,
`C^∞` and of width `w < 2π` on `[0, 1]`, with the corrections `Φ = PhiOn (Icc 0 1) H`, there is `C`
such that for every `T ≥ 2` and every evolution `Ũ_K` of `t ↦ K̃_K(t/T)` on `[0, T]` the end factors
`F₀ = Ũ_K(1/2 ← 0)⁻¹ e^{-iH(0)/2} = Ũ_K(1/2)⋆ e^{-iH(0)/2}` and
`F₁ = e^{-iH(1)/2} Ũ_K(T ← T - 1/2)⁻¹ = e^{-iH(1)/2} Ũ_K(T - 1/2) Ũ_K(T)⋆` of
`all_orders_global_halfstep_on` satisfy `‖F₀ - 1‖ ≤ C/T` and `‖F₁ - 1‖ ≤ C/T`. -/
theorem end_factors_sub_one_le (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) {w : ℝ}
    (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄,
      IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T →
      ‖star (U (1 / 2)) * evol (H 0) (1 / 2) - 1‖ ≤ C / T ∧
      ‖evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T)) - 1‖ ≤ C / T :=
  end_factors_sub_one_le_of_isUnit (H := H) (hH := hH) (hsm := hsm) (K := K)
    (hunit := fun s hs ↦ isUnit_cellAvgL_of_hermitian (hH s hs) hw (hwidth s hs))

/-! ## Theorem `all`, bundled with the end-factor clause -/

/-- Non-aliased form of `thm_all_full`: the width hypothesis is replaced by invertibility of the cell average
`S(ad_{H(s)})` (`cellAvgL`) for every `s`; see `isUnit_cellAvgL_iff_nonAliased`. -/
theorem thm_all_full_of_isUnit (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s)))
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) :
    (∀ n, ContDiffOn ℝ ∞ (PhiOn (Icc 0 1) H n) (Icc 0 1)) ∧
      (∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (PhiOn (Icc 0 1) H n s).IsHermitian) ∧
      (∀ q, 1 ≤ q → ∀ s ∈ Icc (0 : ℝ) 1, cellCoeffOn (Icc 0 1) H (PhiOn (Icc 0 1) H) q s = 0) ∧
      (∀ (Ψ : ℕ → ℝ → 𝕄) (K : ℕ),
        (∀ n, 1 ≤ n → n ≤ K → ∀ s ∈ Icc (0 : ℝ) 1, cellCoeffOn (Icc 0 1) H Ψ n s = 0) →
        ∀ n, 1 ≤ n → n ≤ K → EqOn (Ψ n) (PhiOn (Icc 0 1) H n) (Icc 0 1)) ∧
      (∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄,
        IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T →
        ‖orderedProd (T - 1) (fun j ↦ evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) -
          U ((T : ℝ) - 1 / 2) * star (U (1 / 2))‖ ≤ C / T ^ K ∧
        ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) -
          (evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T))) * U T *
            (star (U (1 / 2)) * evol (H 0) (1 / 2))‖ ≤ C / T ^ K ∧
        ‖star (U (1 / 2)) * evol (H 0) (1 / 2) - 1‖ ≤ C / T ∧
        ‖evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T)) - 1‖ ≤ C / T) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := thm_all_of_isUnit H hH hunit hsm
  refine ⟨h1, h2, h3, h4, fun K ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := h5 K
  obtain ⟨C', hC0', hC'⟩ := end_factors_sub_one_le_of_isUnit H hH hunit hsm K
  refine ⟨C + C', by positivity, fun T hT U hU ↦ ?_⟩
  obtain ⟨hA, hB⟩ := hC T hT U hU
  obtain ⟨hF0, hF1⟩ := hC' T hT U hU
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  refine ⟨hA.trans ?_, hB.trans ?_, hF0.trans ?_, hF1.trans ?_⟩
  · gcongr; linarith
  · gcongr; linarith
  · gcongr; linarith
  · gcongr; linarith

/-- **Theorem `all` of `allorders.tex`, bundled, hypotheses only on `[0, 1]`, with the end-factor
clause.** The five clauses of `thm_all` (regularity, Hermiticity, vanishing cell coefficients,
uniqueness as solutions of the cell condition, and the two global `C_K/T^K` bounds), with the same
constant also bounding the end factors: `‖F₀ - 1‖ ≤ C/T` and `‖F₁ - 1‖ ≤ C/T` (the note's
"`F₀, F₁ = 1 + O(1/T)`"), for every `T ≥ 2` and every evolution `Ũ_K` of `t ↦ K̃_K(t/T)` on `[0, T]`. -/
theorem thm_all_full (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) {w : ℝ}
    (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) :
    (∀ n, ContDiffOn ℝ ∞ (PhiOn (Icc 0 1) H n) (Icc 0 1)) ∧
      (∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (PhiOn (Icc 0 1) H n s).IsHermitian) ∧
      (∀ q, 1 ≤ q → ∀ s ∈ Icc (0 : ℝ) 1, cellCoeffOn (Icc 0 1) H (PhiOn (Icc 0 1) H) q s = 0) ∧
      (∀ (Ψ : ℕ → ℝ → 𝕄) (K : ℕ),
        (∀ n, 1 ≤ n → n ≤ K → ∀ s ∈ Icc (0 : ℝ) 1, cellCoeffOn (Icc 0 1) H Ψ n s = 0) →
        ∀ n, 1 ≤ n → n ≤ K → EqOn (Ψ n) (PhiOn (Icc 0 1) H n) (Icc 0 1)) ∧
      (∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄,
        IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T →
        ‖orderedProd (T - 1) (fun j ↦ evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) -
          U ((T : ℝ) - 1 / 2) * star (U (1 / 2))‖ ≤ C / T ^ K ∧
        ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) -
          (evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T))) * U T *
            (star (U (1 / 2)) * evol (H 0) (1 / 2))‖ ≤ C / T ^ K ∧
        ‖star (U (1 / 2)) * evol (H 0) (1 / 2) - 1‖ ≤ C / T ∧
        ‖evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T)) - 1‖ ≤ C / T) :=
  thm_all_full_of_isUnit (H := H) (hH := hH) (hsm := hsm)
    (hunit := fun s hs ↦ isUnit_cellAvgL_of_hermitian (hH s hs) hw (hwidth s hs))

end RoundedClocksExt
