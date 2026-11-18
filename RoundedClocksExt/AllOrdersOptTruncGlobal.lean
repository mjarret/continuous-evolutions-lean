/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersOptTrunc
public import RoundedClocksExt.AllOrdersExpGlobal

/-!
# Optimal truncation of the corrected Hamiltonian: exponentially small remainders

* `opt_cell_exp`: at the optimal order `K = ⌊c/(eε)⌋` the one-cell error of `H_K = H + Σ_{n≤K} εⁿ Φₙ` is
  `≤ C e^{-c/(eε)}`.
* `opt_global`: for integer `T ≥ max(2, e/c)` and `K = ⌊cT/e⌋`, every evolution `U` of `t ↦ H_K(t/T)` (with
  `ε = 1/T`) on `[0, T]` satisfies
  `‖∏_{j=1}^{T-1} e^{-iH(j/T)} - U(T - ½) U(½)^†‖ ≤ C' e^{-cT/(2e)}`,
  with `c, C'` depending only on `ρ, h, w'` (`analysis/higher-order/allorders.tex`, Section `exp`: the
  truncated series `Σ T^{-n} Φₙ` at optimal order; Theorem `exp` proves the same rate class for a resummed
  `H_*`, and the remark there leaves the comparison with `H_K` open).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix Filter Metric
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

/-- **Optimal truncation, one cell, exponential form.** -/
theorem opt_cell_exp {ρ h w' : ℝ} (hρ : 0 < ρ) (hh : 0 ≤ h) (hw'0 : 0 ≤ w') (hw' : w' < 2 * π) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {d : ℕ} [NeZero d] (H : ℂ → Matrix (Fin d) (Fin d) ℂ),
      DifferentiableOn ℂ H (stripDom ρ) →
      (∀ z ∈ stripDom ρ, star (H (starRingEnd ℂ z)) = H z) →
      (∀ z ∈ stripDom ρ, ‖deriv H z‖ ≤ h) → (∀ z ∈ stripDom ρ, ‖adL (H z)‖ ≤ w') →
      ∀ s e : ℝ, 0 < e → e ≤ c / Real.exp 1 →
      (∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), s + e * τ ∈ Icc (0 : ℝ) 1) →
      ∀ P : ℝ → Matrix (Fin d) (Fin d) ℂ, ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2)) →
      P (-1 / 2) = 1 →
      (∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt P (-I • (corrGen (fun t : ℝ ↦ H t)
        (PhiOn (Icc 0 1) (fun t : ℝ ↦ H t)) ⌊c / (Real.exp 1 * e)⌋₊ e (s + e * τ) * P τ)) τ) →
      ‖P (1 / 2) - evol (H s) 1‖ ≤ C * Real.exp (-(c / (Real.exp 1 * e))) := by
  obtain ⟨c, C, hc, hC, hmain⟩ := opt_cell hρ hh hw'0 hw'
  refine ⟨c, C, hc, hC, ?_⟩
  intro d _ H hHan hHsym hH' hwidth s e he0 hec hcell P hPc hP0 hP
  have he1 : 0 < Real.exp 1 := Real.exp_pos 1
  set a := c / (Real.exp 1 * e) with hadef
  have ha1 : 1 ≤ a := by
    rw [hadef, le_div_iff₀ (by positivity), one_mul]
    rw [le_div_iff₀ he1] at hec; linarith
  set K := ⌊a⌋₊ with hKdef
  have hK1 : 1 ≤ K := Nat.le_floor (by exact_mod_cast ha1)
  have hKa : (K : ℝ) ≤ a := Nat.floor_le (by linarith)
  have haK : a < K + 1 := Nat.lt_floor_add_one a
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
  -- `K e ≤ c/e ≤ c`
  have hKe : (K : ℝ) * e ≤ c / Real.exp 1 := by
    calc (K : ℝ) * e ≤ a * e := mul_le_mul_of_nonneg_right hKa he0.le
      _ = c / Real.exp 1 := by rw [hadef]; field_simp
  have heK : e ≤ c / K := by
    rw [le_div_iff₀ hK0, mul_comm]
    refine hKe.trans ?_
    rw [div_le_iff₀ he1]
    nlinarith [Real.add_one_le_exp (1 : ℝ)]
  have h := hmain H hHan hHsym hH' hwidth K hK1 s e he0 heK hcell P hPc hP0 hP
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hC)
  -- `(Ke/c)^{K+1} ≤ e^{-(K+1)} ≤ e^{-a}`
  have hq0 : 0 ≤ (K : ℝ) * e / c := by positivity
  have hq : (K : ℝ) * e / c ≤ Real.exp (-1) := by
    rw [Real.exp_neg, div_le_iff₀ hc]
    calc (K : ℝ) * e ≤ c / Real.exp 1 := hKe
      _ = (Real.exp 1)⁻¹ * c := by rw [div_eq_inv_mul]
  calc ((K : ℝ) * e / c) ^ (K + 1) ≤ Real.exp (-1) ^ (K + 1) := pow_le_pow_left₀ hq0 hq _
    _ = Real.exp (-((K : ℝ) + 1)) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
    _ ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)

/-- `y e^{-2y} ≤ e^{-y}` for every real `y`, in the form `T e^{-aT} ≤ (2/a) e^{-aT/2}`. -/
theorem mul_exp_neg_le {a T : ℝ} (ha : 0 < a) :
    T * Real.exp (-(a * T)) ≤ (2 / a) * Real.exp (-(a * T / 2)) := by
  have h1 : a * T / 2 ≤ Real.exp (a * T / 2) := by
    have := Real.add_one_le_exp (a * T / 2); linarith
  have h2 : Real.exp (-(a * T)) = Real.exp (-(a * T / 2)) * Real.exp (-(a * T / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (a * T / 2) * Real.exp (-(a * T / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  have hE := Real.exp_pos (-(a * T / 2))
  rw [h2]
  set E := Real.exp (-(a * T / 2)) with hEdef
  have hTE : T * (E * E) = (2 / a) * ((a * T / 2) * E) * E := by field_simp
  calc T * (E * E)
      = (2 / a) * ((a * T / 2) * E) * E := hTE
    _ ≤ (2 / a) * (Real.exp (a * T / 2) * E) * E := by
        gcongr
    _ = (2 / a) * E := by rw [h3, mul_one]

/-- **Optimal truncation, global.** For `T ≥ max(2, e/c)` and the truncation order `K = ⌊cT/e⌋`, every
evolution `U` of `t ↦ H_K(t/T)` on `[0, T]` (`H_K = H + Σ_{n≤K} T^{-n} Φₙ`) reproduces the product of the
samples `e^{-iH(j/T)}` up to `C' e^{-cT/(2e)}`. -/
theorem opt_global {ρ h w' : ℝ} (hρ : 0 < ρ) (hh : 0 ≤ h) (hw'0 : 0 ≤ w') (hw' : w' < 2 * π) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {d : ℕ} [NeZero d] (H : ℂ → Matrix (Fin d) (Fin d) ℂ),
      DifferentiableOn ℂ H (stripDom ρ) →
      (∀ z ∈ stripDom ρ, star (H (starRingEnd ℂ z)) = H z) →
      (∀ z ∈ stripDom ρ, ‖deriv H z‖ ≤ h) → (∀ z ∈ stripDom ρ, ‖adL (H z)‖ ≤ w') →
      ∀ T : ℕ, 2 ≤ T → Real.exp 1 / c ≤ T →
      ∀ U : ℝ → Matrix (Fin d) (Fin d) ℂ,
        IsEvolution (fun t : ℝ ↦ corrGen (fun t : ℝ ↦ H t) (PhiOn (Icc 0 1) (fun t : ℝ ↦ H t))
          ⌊c * T / Real.exp 1⌋₊ (1 / T) (t / T)) U 0 T →
        ‖orderedProd (T - 1) (fun j ↦ evol (H (((((j : ℕ) + 1 : ℕ) : ℝ) / T : ℝ) : ℂ)) 1) -
          U ((T : ℝ) - 1 / 2) * star (U (1 / 2))‖ ≤
          C * Real.exp (-(c / (2 * Real.exp 1)) * T) := by
  obtain ⟨c, C, hc, hC, hcell⟩ := opt_cell_exp hρ hh hw'0 hw'
  have he1 : 0 < Real.exp 1 := Real.exp_pos 1
  refine ⟨c, C * (2 / (c / Real.exp 1)), hc, by positivity, ?_⟩
  intro d _ H hHan hHsym hH' hwidth T hT hTc U hU
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by linarith
  set Hr : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t ↦ H t with hHrdef
  have hHr : ∀ t ∈ Icc (0 : ℝ) 1, (Hr t).IsHermitian := fun t ht ↦
    isHermitian_of_sym hHsym (ofReal_mem_stripDom hρ ht)
  have hwr : ∀ t (ht : t ∈ Icc (0 : ℝ) 1) p q,
      |(hHr t ht).eigenvalues p - (hHr t ht).eigenvalues q| ≤ w' := fun t ht p q ↦
    (abs_eigenvalues_sub_le_norm_adL (hHr t ht) p q).trans (hwidth _ (ofReal_mem_stripDom hρ ht))
  have hsm : ContDiffOn ℝ ∞ Hr (Icc 0 1) := by
    have h1 : ContDiffOn ℂ ∞ H (stripDom ρ) := hHan.contDiffOn (isOpen_stripDom ρ)
    exact (h1.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff.contDiffOn
      (fun t ht ↦ ofReal_mem_stripDom hρ ht)
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hΦsm := contDiffOn_PhiOn hD Hr hHr hw' hwr hsm
  have hΦ := PhiOn_isHermitian Hr hHr hw' hwr
  set K := ⌊c * T / Real.exp 1⌋₊ with hKdef
  have hKeq : K = ⌊c / (Real.exp 1 * (1 / (T : ℝ)))⌋₊ := by
    rw [hKdef]; congr 1; field_simp
  set G : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t ↦ corrGen Hr (PhiOn (Icc 0 1) Hr) K (1 / T) (t / T)
    with hGdef
  have hmem : ∀ t ∈ Icc (0 : ℝ) T, t / T ∈ Icc (0 : ℝ) 1 := fun t ht ↦
    ⟨div_nonneg ht.1 hTpos.le, by rw [div_le_one hTpos]; exact ht.2⟩
  have hGherm : ∀ t ∈ Icc (0 : ℝ) T, (G t).IsHermitian := fun t ht ↦
    corrGen_isHermitian_on hHr hΦ K (1 / T) (hmem t ht)
  have hGc : ContinuousOn G (Icc 0 T) :=
    (continuousOn_corrGen hsm hΦsm K (1 / T)).comp (by fun_prop) hmem
  have hcellT : ∀ j : Fin (T - 1), ((j : ℕ) : ℝ) + 3 / 2 ≤ T := by
    intro j
    have h2 : ((j : ℕ) : ℝ) + 1 ≤ ((T - 1 : ℕ) : ℝ) := by exact_mod_cast j.isLt
    rw [Nat.cast_sub (by omega), Nat.cast_one] at h2
    linarith
  have heT : (1 / (T : ℝ)) ≤ c / Real.exp 1 := by
    rw [div_le_div_iff₀ hTpos he1, one_mul]
    rw [div_le_iff₀ hc] at hTc; linarith
  set rate := Real.exp (-(c / (Real.exp 1 * (1 / (T : ℝ))))) with hrate
  -- the cell estimates
  have hest : ∀ j : Fin (T - 1),
      ‖cellOf U j (1 / 2) - evol (H (((((j : ℕ) + 1 : ℕ) : ℝ) / T : ℝ) : ℂ)) 1‖ ≤ C * rate := by
    intro j
    have hcj : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
        ((((j : ℕ) + 1 : ℕ) : ℝ) / T) + 1 / T * τ ∈ Icc (0 : ℝ) 1 := by
      intro τ hτ
      push_cast
      have e : (((j : ℕ) : ℝ) + 1) / T + 1 / T * τ = (((j : ℕ) : ℝ) + 1 + τ) / T := by field_simp
      rw [e]
      exact hmem _ ⟨by linarith [hτ.1, (Nat.cast_nonneg (j : ℕ) : (0 : ℝ) ≤ (j : ℕ))],
        by linarith [hτ.2, hcellT j]⟩
    have h := hcell H hHan hHsym hH' hwidth ((((j : ℕ) + 1 : ℕ) : ℝ) / T) (1 / T) (by positivity)
      heT hcj (cellOf U j) (continuousOn_cellOf hU (hcellT j))
      (cellOf_start hU ⟨by positivity, by linarith [hcellT j]⟩) (fun τ hτ ↦ by
        have := cellOf_hasDerivAt hTpos hGherm hGc hU (hcellT j) τ hτ
        have e : ((((j : ℕ) + 1 : ℕ) : ℝ) / T + 1 / T * τ) = (((j : ℕ) : ℝ) + 1 + τ) / T := by
          push_cast; field_simp
        rw [← hKeq, e]
        exact this)
    exact h
  -- unit bounds
  have hA : ∀ j : Fin (T - 1), ‖cellOf U j (1 / 2)‖ ≤ 1 := by
    intro j
    unfold cellOf
    have h1 : ‖U (((j : ℕ) : ℝ) + 1 + 1 / 2)‖ ≤ 1 :=
      norm_le_one_of_star_mul_self (hU.2.2.1 _ ⟨by positivity, by linarith [hcellT j]⟩)
    have h2 : ‖star (U (((j : ℕ) : ℝ) + 1 / 2))‖ ≤ 1 := by
      rw [norm_star]
      exact norm_le_one_of_star_mul_self (hU.2.2.1 _ ⟨by positivity, by linarith [hcellT j]⟩)
    exact (norm_mul_le _ _).trans (mul_le_one₀ h1 (norm_nonneg _) h2)
  have hB : ∀ j : Fin (T - 1), ‖evol (H (((((j : ℕ) + 1 : ℕ) : ℝ) / T : ℝ) : ℂ)) 1‖ ≤ 1 := by
    intro j
    have hs : ((((j : ℕ) + 1 : ℕ) : ℝ) / T) ∈ Icc (0 : ℝ) 1 :=
      hmem _ ⟨by positivity, by push_cast; linarith [hcellT j]⟩
    exact norm_evol_le (hHr _ hs) 1
  have hprod := norm_orderedProd_sub_le_mul norm_one_le' (T - 1) _ _ hA hB hest
  rw [orderedProd_cellOf hU (T - 1) (by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith), Nat.cast_sub (by omega),
    Nat.cast_one, norm_sub_rev, show (T : ℝ) - 1 + 1 / 2 = T - 1 / 2 by ring] at hprod
  refine hprod.trans ?_
  -- `(T - 1) C e^{-cT/e} ≤ C (2e/c) e^{-cT/(2e)}`
  have hrate' : rate = Real.exp (-((c / Real.exp 1) * T)) := by
    rw [hrate]; congr 1; field_simp
  have hca : 0 < c / Real.exp 1 := by positivity
  have hm := mul_exp_neg_le (T := (T : ℝ)) hca
  have hR0 : 0 ≤ rate := (Real.exp_pos _).le
  calc ((T : ℝ) - 1) * (C * rate) ≤ T * (C * rate) := by
        gcongr; linarith
    _ = C * (T * Real.exp (-((c / Real.exp 1) * T))) := by rw [hrate']; ring
    _ ≤ C * ((2 / (c / Real.exp 1)) * Real.exp (-((c / Real.exp 1) * T / 2))) :=
        mul_le_mul_of_nonneg_left hm hC
    _ = C * (2 / (c / Real.exp 1)) * Real.exp (-(c / (2 * Real.exp 1)) * T) := by
        rw [mul_assoc]; congr 2; ring_nf

theorem halfstep_alg {d : ℕ} {A P B₀ B₀m B₀h X Ut Y : Matrix (Fin d) (Fin d) ℂ}
    (e0 : B₀ * B₀m = B₀h) (hU : star Ut * Ut = 1) :
    A * (P * B₀) * B₀m - (A * (X * star Ut)) * Ut * (star Y * B₀h) = A * (P - X * star Y) * B₀h := by
  rw [mul_sub, sub_mul]
  congr 1
  · simp only [mul_assoc, e0]
  · simp only [mul_assoc]
    rw [← mul_assoc (star Ut), hU, one_mul]

/-- **Optimal truncation, global, with the half-step end factors** (the `V(T)` form of `thm_all` (v)):
`‖V(T) - F₁ U(T) F₀‖ ≤ C e^{-cT/(2e)}` with `V(T) = e^{-iH(1)/2} ∏ e^{-iH(j/T)} e^{iH(0)/2}`,
`F₀ = U(½)^† e^{-iH(0)/2}`, `F₁ = e^{-iH(1)/2} U(T - ½) U(T)^†`, at the optimal order `K = ⌊cT/e⌋`. -/
theorem opt_global_halfstep {ρ h w' : ℝ} (hρ : 0 < ρ) (hh : 0 ≤ h) (hw'0 : 0 ≤ w')
    (hw' : w' < 2 * π) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {d : ℕ} [NeZero d] (H : ℂ → Matrix (Fin d) (Fin d) ℂ),
      DifferentiableOn ℂ H (stripDom ρ) →
      (∀ z ∈ stripDom ρ, star (H (starRingEnd ℂ z)) = H z) →
      (∀ z ∈ stripDom ρ, ‖deriv H z‖ ≤ h) → (∀ z ∈ stripDom ρ, ‖adL (H z)‖ ≤ w') →
      ∀ T : ℕ, 2 ≤ T → Real.exp 1 / c ≤ T →
      ∀ U : ℝ → Matrix (Fin d) (Fin d) ℂ,
        IsEvolution (fun t : ℝ ↦ corrGen (fun t : ℝ ↦ H t) (PhiOn (Icc 0 1) (fun t : ℝ ↦ H t))
          ⌊c * T / Real.exp 1⌋₊ (1 / T) (t / T)) U 0 T →
        ‖evol (H 1) (1 / 2) * (unitProduct (fun t : ℝ ↦ H t) T).1 * evol (H 0) (-(1 / 2)) -
          (evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T))) * U T *
            (star (U (1 / 2)) * evol (H 0) (1 / 2))‖ ≤
          C * Real.exp (-(c / (2 * Real.exp 1)) * T) := by
  obtain ⟨c, C, hc, hC, hg⟩ := opt_global hρ hh hw'0 hw'
  refine ⟨c, C, hc, hC, ?_⟩
  intro d _ H hHan hHsym hH' hwidth T hT hTc U hU
  have h := hg H hHan hHsym hH' hwidth T hT hTc U hU
  have hH1 : (H 1).IsHermitian := by
    simpa using isHermitian_of_sym hHsym (ofReal_mem_stripDom hρ (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num))
  have hH0 : (H 0).IsHermitian := by
    simpa using isHermitian_of_sym hHsym (ofReal_mem_stripDom hρ (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num))
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  rw [unitProduct_eq_orderedProd]
  simp only [Complex.ofReal_zero] at h ⊢
  have hUT : star (U ((T' + 1 : ℕ) : ℝ)) * U ((T' + 1 : ℕ) : ℝ) = 1 :=
    hU.2.2.1 _ ⟨by positivity, le_rfl⟩
  have e0 : evol (H 0) 1 * evol (H 0) (-(1 / 2)) = evol (H 0) (1 / 2) := by
    rw [← evol_add]; norm_num
  rw [halfstep_alg e0 hUT, norm_evol_mul_mul_evol hH1 hH0]
  exact h

end RoundedClocksExt
