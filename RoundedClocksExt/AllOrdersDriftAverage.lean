/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersOffDiag
public import UnitaryProducts.Evolution.Simulation
public import Mathlib.Tactic.Module

/-!
# The averaging step of the proof of Theorem `thm:drift` (item (11))

In the proof of Theorem `thm:drift` (samples.tex, Section 4) the integral `∫₀¹ W(s)⁻¹ Y(s) W(s) ds`, with
`W(s) = U(Tφ(s))` and `∂_s W = −iT H_φ W`, is averaged. `norm_integral_conj_comm_le` is the off-diagonal half:
for `X ∈ C¹`, `‖∫ W⁻¹ [G, X] W‖ ≤ (2‖X‖_∞ + ‖X'‖_∞)/T` (integration by parts, the fundamental theorem of calculus off
a countable set). `norm_conj_proj_sub_le` is the diagonal half: an adiabatic bound `‖W P(0) W⁻¹ − P‖ ≤ c/T`
gives `‖W⁻¹ y P W − y P(0)‖ ≤ |y| c/T`. `norm_integral_conj_sub_le` combines them for `Y = Σ_p y_p P_p + [G, X]`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem norm_star_mul_mul_le {W Y : 𝕄} (hW : star W * W = 1) : ‖star W * Y * W‖ ≤ ‖Y‖ := by
  have hu : W ∈ unitary 𝕄 := Unitary.mem_iff.mpr ⟨hW, mul_eq_one_comm.mp hW⟩
  rw [CStarRing.norm_mul_mem_unitary _ hu, CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hu)]

/-- `∂_s (W⁻¹ X W) = W⁻¹ (X' + iT[G, X]) W` when `∂_s W = −iT G W`, `G` Hermitian. -/
theorem hasDerivAt_conj_evol {W G X : ℝ → 𝕄} {X' : 𝕄} {T s : ℝ}
    (hW : HasDerivAt W (-((T : ℂ) * I) • (G s * W s)) s) (hG : (G s).IsHermitian)
    (hX : HasDerivAt X X' s) :
    HasDerivAt (fun r ↦ star (W r) * X r * W r)
      (star (W s) * X' * W s + ((T : ℂ) * I) • (star (W s) * (G s * X s - X s * G s) * W s)) s := by
  have h := (hW.star.mul hX).mul hW
  convert h using 1
  have hGs : star (G s) = G s := hG.eq
  have hc : star (-((T : ℂ) * I)) = (T : ℂ) * I := by
    rw [star_neg, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]; ring
  have e1 : star (-((T : ℂ) * I) • (G s * W s)) = ((T : ℂ) * I) • (star (W s) * G s) := by
    rw [star_smul, StarMul.star_mul, hGs, hc]
  show _ = (star (-((T : ℂ) * I) • (G s * W s)) * X s + star (W s) * X') * W s +
    (star (W s) * X s) * (-((T : ℂ) * I) • (G s * W s))
  rw [e1]
  simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub,
    Matrix.mul_assoc]
  module

/-- **The off-diagonal half of the averaging.** If `∂_s W = −iT G W` off a countable set, `W` unitary and `G`
Hermitian, and `X ∈ C¹[0, 1]` with `‖X‖ ≤ a`, `‖X'‖ ≤ b`, then `‖∫₀¹ W⁻¹ [G, X] W‖ ≤ (2a + b)/T`. -/
theorem norm_integral_conj_comm_le {W G X X' : ℝ → 𝕄} {T a b : ℝ} (hT : 0 < T) {S : Set ℝ}
    (hS : S.Countable) (hWc : ContinuousOn W (Icc 0 1))
    (hWu : ∀ s ∈ Icc (0 : ℝ) 1, star (W s) * W s = 1)
    (hWd : ∀ s ∈ Ioo (0 : ℝ) 1, s ∉ S → HasDerivAt W (-((T : ℂ) * I) • (G s * W s)) s)
    (hGc : ContinuousOn G (Icc 0 1)) (hG : ∀ s ∈ Ioo (0 : ℝ) 1, (G s).IsHermitian)
    (hXc : ContinuousOn X (Icc 0 1)) (hX'c : ContinuousOn X' (Icc 0 1))
    (hXd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt X (X' s) s)
    (ha : ∀ s ∈ Icc (0 : ℝ) 1, ‖X s‖ ≤ a) (hb : ∀ s ∈ Icc (0 : ℝ) 1, ‖X' s‖ ≤ b) :
    ‖∫ s in (0 : ℝ)..1, star (W s) * (G s * X s - X s * G s) * W s‖ ≤ (2 * a + b) / T := by
  set g : ℝ → 𝕄 := fun s ↦ star (W s) * (G s * X s - X s * G s) * W s with hg
  set k : ℝ → 𝕄 := fun s ↦ star (W s) * X' s * W s with hk
  set f : ℝ → 𝕄 := fun s ↦ star (W s) * X s * W s with hf
  have hWsc : ContinuousOn (fun s ↦ star (W s)) (Icc 0 1) := hWc.star
  have hgc : ContinuousOn g (Icc 0 1) := (hWsc.mul ((hGc.mul hXc).sub (hXc.mul hGc))).mul hWc
  have hkc : ContinuousOn k (Icc 0 1) := (hWsc.mul hX'c).mul hWc
  have hfc : ContinuousOn f (Icc 0 1) := (hWsc.mul hXc).mul hWc
  have hu : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hgi : IntervalIntegrable g volume 0 1 := (hgc.mono hu.subset).intervalIntegrable
  have hki : IntervalIntegrable k volume 0 1 := (hkc.mono hu.subset).intervalIntegrable
  have hgi' : IntervalIntegrable (fun s ↦ ((T : ℂ) * I) • g s) volume 0 1 :=
    ((hgc.mono hu.subset).const_smul ((T : ℂ) * I)).intervalIntegrable
  have hFTC : ∫ s in (0 : ℝ)..1, (k s + ((T : ℂ) * I) • g s) = f 1 - f 0 :=
    integral_eq_of_hasDerivAt_off_countable_of_le f (fun s ↦ k s + ((T : ℂ) * I) • g s) zero_le_one hS hfc
      (fun s hs ↦ hasDerivAt_conj_evol (hWd s hs.1 hs.2) (hG s hs.1) (hXd s hs.1))
      (hki.add hgi')
  rw [intervalIntegral.integral_add hki hgi', intervalIntegral.integral_smul] at hFTC
  have hTI : ((T : ℂ) * I) ≠ 0 := mul_ne_zero (by exact_mod_cast hT.ne') I_ne_zero
  have hgeq : ∫ s in (0 : ℝ)..1, g s = ((T : ℂ) * I)⁻¹ • (f 1 - f 0 - ∫ s in (0 : ℝ)..1, k s) := by
    rw [← hFTC, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hTI, one_smul]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hf1 : ‖f 1‖ ≤ a := (norm_star_mul_mul_le (hWu 1 h1)).trans (ha 1 h1)
  have hf0 : ‖f 0‖ ≤ a := (norm_star_mul_mul_le (hWu 0 h0)).trans (ha 0 h0)
  have hkb : ‖∫ s in (0 : ℝ)..1, k s‖ ≤ b := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := b) (f := k)
      (fun s hs ↦ by
        have hs' : s ∈ Icc (0 : ℝ) 1 := by
          rw [uIoc_of_le zero_le_one] at hs; exact Ioc_subset_Icc_self hs
        exact (norm_star_mul_mul_le (hWu s hs')).trans (hb s hs'))
    simpa using this
  have hnTI : ‖((T : ℂ) * I)⁻¹‖ = T⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
  change ‖∫ s in (0 : ℝ)..1, g s‖ ≤ _
  rw [hgeq, norm_smul, hnTI, div_eq_mul_inv, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hT.le)
  calc ‖f 1 - f 0 - ∫ s in (0 : ℝ)..1, k s‖ ≤ ‖f 1‖ + ‖f 0‖ + ‖∫ s in (0 : ℝ)..1, k s‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ ≤ 2 * a + b := by linarith

/-- **The diagonal half of the averaging.** An adiabatic bound `‖W P₀ W⁻¹ − P‖ ≤ ε` gives
`‖W⁻¹ (y P) W − y P₀‖ ≤ |y| ε` for unitary `W`. -/
theorem norm_conj_proj_sub_le {W P P₀ : 𝕄} {y ε : ℝ} (hW : star W * W = 1)
    (h : ‖W * P₀ * star W - P‖ ≤ ε) :
    ‖star W * (((y : ℝ) : ℂ) • P) * W - ((y : ℝ) : ℂ) • P₀‖ ≤ |y| * ε := by
  have heq : star W * (((y : ℝ) : ℂ) • P) * W - ((y : ℝ) : ℂ) • P₀ =
      -(((y : ℝ) : ℂ) • (star W * (W * P₀ * star W - P) * W)) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, hW,
      Matrix.one_mul]
    rw [Matrix.mul_assoc P₀, hW, Matrix.mul_one]
    module
  rw [heq, norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((norm_star_mul_mul_le hW).trans h) (abs_nonneg _)

/-- **The averaging of the proof of Theorem `thm:drift`.** If `Y = Σ_p y_p P_p + [G, X]` on `[0, 1]`, `W` satisfies
`∂_s W = −iT G W` and the adiabatic bounds `‖W P₀_p W⁻¹ − P_p‖ ≤ c/T`, then
`‖∫₀¹ W⁻¹ Y W − Σ_p (∫₀¹ y_p) P₀_p‖ ≤ (2‖X‖_∞ + ‖X'‖_∞)/T + d · ‖y‖_∞ · c/T`. -/
theorem norm_integral_conj_sub_le {W G X X' Yf : ℝ → 𝕄} {y : Fin d → ℝ → ℝ} {P : Fin d → ℝ → 𝕄}
    {P₀ : Fin d → 𝕄} {T a b c m : ℝ} (hT : 0 < T) {S : Set ℝ}
    (hS : S.Countable) (hWc : ContinuousOn W (Icc 0 1))
    (hWu : ∀ s ∈ Icc (0 : ℝ) 1, star (W s) * W s = 1)
    (hWd : ∀ s ∈ Ioo (0 : ℝ) 1, s ∉ S → HasDerivAt W (-((T : ℂ) * I) • (G s * W s)) s)
    (hGc : ContinuousOn G (Icc 0 1)) (hG : ∀ s ∈ Ioo (0 : ℝ) 1, (G s).IsHermitian)
    (hXc : ContinuousOn X (Icc 0 1)) (hX'c : ContinuousOn X' (Icc 0 1))
    (hXd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt X (X' s) s)
    (ha : ∀ s ∈ Icc (0 : ℝ) 1, ‖X s‖ ≤ a) (hb : ∀ s ∈ Icc (0 : ℝ) 1, ‖X' s‖ ≤ b)
    (hyc : ∀ p, ContinuousOn (y p) (Icc 0 1)) (hPc : ∀ p, ContinuousOn (P p) (Icc 0 1))
    (hym : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, |y p s| ≤ m)
    (had : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, ‖W s * P₀ p * star (W s) - P p s‖ ≤ c / T)
    (hY : ∀ s ∈ Icc (0 : ℝ) 1, Yf s = ∑ p, ((y p s : ℝ) : ℂ) • P p s + (G s * X s - X s * G s)) :
    ‖(∫ s in (0 : ℝ)..1, star (W s) * Yf s * W s) -
        ∑ p, (((∫ s in (0 : ℝ)..1, y p s) : ℝ) : ℂ) • P₀ p‖ ≤
      (2 * a + b) / T + d * (m * (c / T)) := by
  set D : Fin d → ℝ → 𝕄 := fun p s ↦ star (W s) * (((y p s : ℝ) : ℂ) • P p s) * W s -
    ((y p s : ℝ) : ℂ) • P₀ p with hD
  set B : Fin d → ℝ → 𝕄 := fun p s ↦ ((y p s : ℝ) : ℂ) • P₀ p with hB
  set g : ℝ → 𝕄 := fun s ↦ star (W s) * (G s * X s - X s * G s) * W s with hg
  have hu : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hWsc : ContinuousOn (fun s ↦ star (W s)) (Icc 0 1) := hWc.star
  have hyC : ∀ p, ContinuousOn (fun s ↦ ((y p s : ℝ) : ℂ)) (Icc 0 1) :=
    fun p ↦ Complex.continuous_ofReal.comp_continuousOn (hyc p)
  have hBc : ∀ p, ContinuousOn (B p) (Icc 0 1) := fun p ↦ (hyC p).smul continuousOn_const
  have hDc : ∀ p, ContinuousOn (D p) (Icc 0 1) :=
    fun p ↦ ((hWsc.mul ((hyC p).smul (hPc p))).mul hWc).sub (hBc p)
  have hgc : ContinuousOn g (Icc 0 1) := (hWsc.mul ((hGc.mul hXc).sub (hXc.mul hGc))).mul hWc
  have hint : ∀ {F : ℝ → 𝕄}, ContinuousOn F (Icc 0 1) → IntervalIntegrable F MeasureTheory.volume 0 1 :=
    fun hF ↦ (hF.mono hu.subset).intervalIntegrable
  have e : ∀ s ∈ uIcc (0 : ℝ) 1, star (W s) * Yf s * W s = ∑ p, D p s + (∑ p, B p s + g s) := by
    intro s hs
    rw [hY s (hu ▸ hs)]
    simp only [hD, hB, hg, Matrix.mul_add, Matrix.add_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
    abel
  have hDs : IntervalIntegrable (fun s ↦ ∑ p, D p s) MeasureTheory.volume 0 1 :=
    hint (continuousOn_finset_sum _ fun p _ ↦ hDc p)
  have hBs : IntervalIntegrable (fun s ↦ ∑ p, B p s) MeasureTheory.volume 0 1 :=
    hint (continuousOn_finset_sum _ fun p _ ↦ hBc p)
  have hI : (∫ s in (0 : ℝ)..1, star (W s) * Yf s * W s) =
      ∑ p, (∫ s in (0 : ℝ)..1, D p s) + (∑ p, (((∫ s in (0 : ℝ)..1, y p s) : ℝ) : ℂ) • P₀ p +
        ∫ s in (0 : ℝ)..1, g s) := by
    rw [intervalIntegral.integral_congr e, intervalIntegral.integral_add hDs (hBs.add (hint hgc)),
      intervalIntegral.integral_add hBs (hint hgc), intervalIntegral.integral_finset_sum (fun p _ ↦ hint (hDc p)),
      intervalIntegral.integral_finset_sum (fun p _ ↦ hint (hBc p))]
    simp only [hB, intervalIntegral.integral_smul_const, intervalIntegral.integral_ofReal]
  have hgb : ‖∫ s in (0 : ℝ)..1, g s‖ ≤ (2 * a + b) / T :=
    norm_integral_conj_comm_le hT hS hWc hWu hWd hGc hG hXc hX'c hXd ha hb
  have hDb : ∀ p, ‖∫ s in (0 : ℝ)..1, D p s‖ ≤ m * (c / T) := by
    intro p
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := m * (c / T)) (f := D p)
      (fun s hs ↦ by
        have hs' : s ∈ Icc (0 : ℝ) 1 := by
          rw [uIoc_of_le zero_le_one] at hs; exact Ioc_subset_Icc_self hs
        have hcT : 0 ≤ c / T := (norm_nonneg _).trans (had p s hs')
        exact (norm_conj_proj_sub_le (hWu s hs') (had p s hs')).trans
          (mul_le_mul_of_nonneg_right (hym p s hs') hcT))
    simpa using this
  have hfin : ∀ U V Z : 𝕄, U + (V + Z) - V = U + Z := fun U V Z ↦ by abel
  rw [hI, hfin]
  calc ‖∑ p, (∫ s in (0 : ℝ)..1, D p s) + ∫ s in (0 : ℝ)..1, g s‖
      ≤ ∑ p, ‖∫ s in (0 : ℝ)..1, D p s‖ + ‖∫ s in (0 : ℝ)..1, g s‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)
    _ ≤ ∑ _p : Fin d, m * (c / T) + (2 * a + b) / T :=
        add_le_add (Finset.sum_le_sum fun p _ ↦ hDb p) hgb
    _ = (2 * a + b) / T + d * (m * (c / T)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end RoundedClocksExt
