/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersQuantGlobal
public import RoundedClocksExt.AllOrdersEndFactors

/-!
# Theorem `all` with dimension-free constants (smooth class)

Fourteenth brick of the dimension-free constants (FORKS F17), closing the global clause of Theorem `all`
in the smooth class: for every `K`, every width `0 ≤ w < 2π` and every `b ≥ 0` there is ONE constant
`C_K = C_K(K, w, b)` such that for every dimension `d` and every `H ∈ C^∞([0, 1])` Hermitian of width
`≤ w` with `‖H^{(m)}‖ ≤ b` on `[0, 1]` for `1 ≤ m ≤ K+1`, both global bounds of the note hold with
`C_K/T^K` and the end factors satisfy `‖F₀ - 1‖, ‖F₁ - 1‖ ≤ C_K/T` (`thm_all_dimfree`). The half-step
form and the end-factor bounds are the proofs of `all_orders_global_halfstep_on` and
`end_factors_sub_one_le` with the compactness constants replaced by `b` (the Lipschitz constant of `H`)
and by the constants of the quantitative Lemma `reg` (`exists_bound_PhiOn`, `k = 0`, the bounds on
`‖Φₙ‖`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

/-- **Theorem `all`, half-step form, dimension-free constant.** -/
theorem all_orders_global_halfstep_dimfree (K : ℕ) {w : ℝ} (hw : w < 2 * π) (hw0 : 0 ≤ w) {b : ℝ}
    (hb0 : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero d] (H : ℝ → Matrix (Fin d) (Fin d) ℂ)
      (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian),
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w) →
      ContDiffOn ℝ ∞ H (Icc 0 1) →
      (∀ j, 1 ≤ j → j ≤ K + 1 → ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin j H (Icc 0 1) y‖ ≤ b) →
      ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → Matrix (Fin d) (Fin d) ℂ,
      IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T →
      ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) -
        (evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T))) * U T *
          (star (U (1 / 2)) * evol (H 0) (1 / 2))‖ ≤ C / T ^ K := by
  obtain ⟨C, hC0, hC⟩ := all_orders_global_dimfree K hw hw0 hb0
  refine ⟨C, hC0, ?_⟩
  intro d _ H hH hwidth hsm hb T hT U hU
  have h := hC d H hH hwidth hsm hb T hT U hU
  have hH1 : (H 1).IsHermitian := hH 1 (by norm_num)
  have hH0 : (H 0).IsHermitian := hH 0 (by norm_num)
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  rw [unitProduct_eq_orderedProd, Nat.add_sub_cancel] at *
  have hUT : star (U ((T' + 1 : ℕ) : ℝ)) * U ((T' + 1 : ℕ) : ℝ) = 1 :=
    hU.2.2.1 _ ⟨by positivity, le_rfl⟩
  have e0 : evol (H 0) 1 * evol (H 0) (-(1 / 2)) = evol (H 0) (1 / 2) := by
    rw [← evol_add]; norm_num
  have hexpr : evol (H 1) (1 / 2) *
        (orderedProd T' (fun j ↦ evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / (T' + 1 : ℕ))) 1) *
          evol (H 0) 1) * evol (H 0) (-(1 / 2)) -
      (evol (H 1) (1 / 2) * (U (((T' + 1 : ℕ) : ℝ) - 1 / 2) * star (U ((T' + 1 : ℕ) : ℝ)))) *
        U ((T' + 1 : ℕ) : ℝ) * (star (U (1 / 2)) * evol (H 0) (1 / 2)) =
      evol (H 1) (1 / 2) *
        (orderedProd T' (fun j ↦ evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / (T' + 1 : ℕ))) 1) -
          U (((T' + 1 : ℕ) : ℝ) - 1 / 2) * star (U (1 / 2))) * evol (H 0) (1 / 2) := by
    rw [mul_sub, sub_mul]
    congr 1
    · simp only [mul_assoc, e0]
    · simp only [mul_assoc]
      congr 2
      rw [← mul_assoc (star (U _)), hUT, one_mul]
  rw [hexpr, norm_evol_mul_mul_evol hH1 hH0]
  exact h

/-- **The end factors are `1 + O(1/T)` with a dimension-free constant.** -/
theorem end_factors_sub_one_le_dimfree (K : ℕ) {w : ℝ} (hw : w < 2 * π) (hw0 : 0 ≤ w) {b : ℝ}
    (hb0 : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero d] (H : ℝ → Matrix (Fin d) (Fin d) ℂ)
      (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian),
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w) →
      ContDiffOn ℝ ∞ H (Icc 0 1) →
      (∀ j, 1 ≤ j → j ≤ K + 1 → ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin j H (Icc 0 1) y‖ ≤ b) →
      ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → Matrix (Fin d) (Fin d) ℂ,
      IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T →
      ‖star (U (1 / 2)) * evol (H 0) (1 / 2) - 1‖ ≤ C / T ∧
      ‖evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T)) - 1‖ ≤ C / T := by
  -- the dimension-free bounds on the corrections (`k = 0`)
  have hC := fun n ↦ exists_bound_PhiOn n 0 w b hw hb0
  choose M hM0 hMall using hC
  set Mtot : ℝ := ∑ n ∈ Finset.Icc 1 K, M n with hMtot
  have hMtot0 : 0 ≤ Mtot := Finset.sum_nonneg fun n _ ↦ hM0 n
  set B : ℝ := b / 2 + Mtot with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨B / 2, by positivity, ?_⟩
  intro d _ H hH hwidth hsm hb T hT U hU
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hwD : ∀ x ∈ Icc (0 : ℝ) 1, ‖adL (H x)‖ ≤ w := fun x hx ↦
    norm_adL_le_of_eigenvalues (hH x hx) hw0 (hwidth x hx)
  -- the Lipschitz constant `b` of `H` on `[0, 1]`
  have hdiff : DifferentiableOn ℝ H (Icc 0 1) := hsm.differentiableOn (by simp)
  have hL : ∀ x ∈ Icc (0 : ℝ) 1, ‖derivWithin H (Icc 0 1) x‖ ≤ b := by
    intro x hx
    have := hb 1 le_rfl (by omega) x hx
    rwa [iteratedDerivWithin_one] at this
  have hLip : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ‖H y - H x‖ ≤ b * ‖y - x‖ :=
    fun x hx y hy ↦ (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_derivWithin_le hdiff hL hx hy
  -- bounds on the corrections
  have hM : ∀ n, n ≤ K → ∀ s ∈ Icc (0 : ℝ) 1, ‖PhiOn (Icc 0 1) H n s‖ ≤ M n := by
    intro n hn s hs
    have := hMall n d (Icc 0 1) hD H hsm hwD s hs fun j hj1 hj ↦ hb j hj1 (by omega) s hs
    rwa [iteratedDerivWithin_zero] at this
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  set G : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)
    with hGdef
  have hmaps : MapsTo (fun t : ℝ ↦ t / T) (Icc 0 T) (Icc 0 1) := fun t ht ↦
    ⟨div_nonneg ht.1 hTpos.le, (div_le_one hTpos).mpr ht.2⟩
  have hGc : ContinuousOn G (Icc 0 T) :=
    (continuousOn_corrGen hsm (contDiffOn_PhiOn hD H hH hw hwidth hsm) K _).comp
      (continuous_id.div_const _).continuousOn hmaps
  -- the generator is within `B/T` of `H(s₀)` on a half cell around `s₀`
  have hgen : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s₀ ∈ Icc (0 : ℝ) 1, ‖s - s₀‖ ≤ 1 / (2 * T) →
      ‖corrGen H (PhiOn (Icc 0 1) H) K (1 / T) s - H s₀‖ ≤ B / T := by
    intro s hs s₀ hs₀ hd
    unfold corrGen
    rw [add_sub_right_comm]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖H s - H s₀‖ ≤ b * (1 / (2 * T)) :=
      (hLip s₀ hs₀ s hs).trans (mul_le_mul_of_nonneg_left hd hb0)
    have h2 : ‖∑ n ∈ Finset.Icc 1 K, (1 / (T : ℝ)) ^ n • PhiOn (Icc 0 1) H n s‖ ≤ Mtot / T := by
      refine (norm_sum_le _ _).trans ?_
      rw [hMtot, Finset.sum_div]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hpow : (1 / (T : ℝ)) ^ n ≤ (1 / (T : ℝ)) ^ 1 :=
        pow_le_pow_of_le_one (by positivity) ((div_le_one hTpos).mpr hT1) hn1
      calc (1 / (T : ℝ)) ^ n * ‖PhiOn (Icc 0 1) H n s‖ ≤ (1 / (T : ℝ)) ^ 1 * M n :=
            mul_le_mul hpow (hM n (Finset.mem_Icc.mp hn).2 s hs) (norm_nonneg _) (by positivity)
        _ = M n / T := by rw [pow_one]; ring
    calc ‖H s - H s₀‖ + ‖∑ n ∈ Finset.Icc 1 K, (1 / (T : ℝ)) ^ n • PhiOn (Icc 0 1) H n s‖
        ≤ b * (1 / (2 * T)) + Mtot / T := add_le_add h1 h2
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
    have hdu := UnitaryProducts.Paper.duhamel (by linarith : a ≤ a + 1 / 2)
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
    set Z : Matrix (Fin d) (Fin d) ℂ := U T * star (U ((T : ℝ) - 1 / 2)) with hZ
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

/-- **Theorem `all` of `allorders.tex` with dimension-free constants (smooth class):** for every `K`,
every width `0 ≤ w < 2π` and every `b ≥ 0` there is `C_K ≥ 0` such that for EVERY dimension `d`, every
`H ∈ C^∞([0, 1])` Hermitian on `[0, 1]` with eigenvalue width `≤ w` and `‖H^{(m)}‖ ≤ b` on `[0, 1]` for
`1 ≤ m ≤ K + 1`, every `T ≥ 2` and every evolution `Ũ_K` of `t ↦ K̃_K(t/T)` on `[0, T]`:
`‖∏_{j=1}^{T-1} e^{-iH(j/T)} - Ũ_K(T - 1/2) Ũ_K(1/2)⁻¹‖ ≤ C_K/T^K`, `‖V(T) - F₁ Ũ_K(T) F₀‖ ≤ C_K/T^K`,
`‖F₀ - 1‖ ≤ C_K/T`, `‖F₁ - 1‖ ≤ C_K/T`. The constant depends only on `K`, `w` and `b` — "not on the
dimension". The algebraic clauses of Theorem `all` are `thm_all`/`thm_all_full`. -/
theorem thm_all_dimfree (K : ℕ) {w : ℝ} (hw : w < 2 * π) (hw0 : 0 ≤ w) {b : ℝ} (hb0 : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero d] (H : ℝ → Matrix (Fin d) (Fin d) ℂ)
      (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian),
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w) →
      ContDiffOn ℝ ∞ H (Icc 0 1) →
      (∀ j, 1 ≤ j → j ≤ K + 1 → ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin j H (Icc 0 1) y‖ ≤ b) →
      ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → Matrix (Fin d) (Fin d) ℂ,
      IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T →
      ‖orderedProd (T - 1) (fun j ↦ evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) -
        U ((T : ℝ) - 1 / 2) * star (U (1 / 2))‖ ≤ C / T ^ K ∧
      ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) -
        (evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T))) * U T *
          (star (U (1 / 2)) * evol (H 0) (1 / 2))‖ ≤ C / T ^ K ∧
      ‖star (U (1 / 2)) * evol (H 0) (1 / 2) - 1‖ ≤ C / T ∧
      ‖evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T)) - 1‖ ≤ C / T := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := all_orders_global_dimfree K hw hw0 hb0
  obtain ⟨C₂, hC₂0, hC₂⟩ := all_orders_global_halfstep_dimfree K hw hw0 hb0
  obtain ⟨C₃, hC₃0, hC₃⟩ := end_factors_sub_one_le_dimfree K hw hw0 hb0
  refine ⟨C₁ + C₂ + C₃, by positivity, ?_⟩
  intro d _ H hH hwidth hsm hb T hT U hU
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  obtain ⟨hF0, hF1⟩ := hC₃ d H hH hwidth hsm hb T hT U hU
  refine ⟨(hC₁ d H hH hwidth hsm hb T hT U hU).trans ?_, (hC₂ d H hH hwidth hsm hb T hT U hU).trans ?_,
    hF0.trans ?_, hF1.trans ?_⟩
  · gcongr; linarith
  · gcongr; linarith
  · gcongr; linarith
  · gcongr; linarith

end RoundedClocksExt
