/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersSamplesComm

/-!
# Folding (resonance.tex, Lemma `foldreg` (ii) and Theorem `fold` for a given fold)

A fold of `H` is a family `F` with `H(s) = F(s) + 2π Q(s)`, `Q(s)` commuting with `F(s)` and with integer
spectrum, encoded as `exp(2πi Q(s)) = 1`.

* `evol_fold_one` — `e^{-iH} = e^{-iF}` (Lemma `foldreg` (ii), first identity);
* `evol_fold_half` — `e^{-iH/2} = e^{-iF/2} e^{-iπQ}` (the half-step sign factor; `e^{i(F-H)/2} = e^{-iπQ}`);
* `unitProduct_fold`, `roundedClock_fold` — the products of unit-step samples of `H` and `F` coincide, and
  `V_H(T) = e^{-iπQ(1)} V_F(T) e^{-iπQ(0)}` (Theorem `fold`, the identity);
* `fold_global_dimfree` — Theorem `fold`, the bound, for a fold `F ∈ C^{K+1}([0, 1])` Hermitian of width
  `≤ w < 2π` with `‖F^{(m)}‖ ≤ b`: `‖V_H(T) - e^{-iH(1)/2} Ũ_K(T-½ ← ½) e^{-iH(0)/2}‖ ≤ C/T^K`, `Ũ_K` the
  corrected evolution of `F`, `C = C(K, w, b)` dimension-free.

NOT here (open): Lemma `foldreg` (i), (iii), (iv) — existence, uniqueness and `C^m` regularity of the fold
along a continuous cut (Riesz projections), which supply `F`, `Q` and the bounds `w`, `b` from the cut.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Filter NormedSpace
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `e^{-iu(F + 2πQ)} = e^{-iuF} e^{-2πiuQ}` for commuting `F`, `Q`. -/
theorem evol_add_fold (F Q : 𝕄) (hFQ : Commute F Q) (u : ℝ) :
    evol (F + ((2 * π : ℝ) : ℂ) • Q) u = evol F u * exp ((-(2 * π * u) * I : ℂ) • Q) := by
  letI : NormedAlgebra ℚ 𝕄 := NormedAlgebra.restrictScalars ℚ ℂ 𝕄
  unfold evol
  rw [← NormedSpace.exp_add_of_commute]
  · congr 1
    rw [smul_add, smul_add]
    congr 1
    rw [smul_smul, ← Complex.coe_smul, smul_smul]
    congr 1
    push_cast
    ring
  · exact ((hFQ.smul_left _).smul_left _).smul_right _

/-- **Lemma `foldreg` (ii):** `e^{-iH} = e^{-iF}` when `H = F + 2πQ`, `[F, Q] = 0`, `e^{2πiQ} = 1`. -/
theorem evol_fold_one (F Q : 𝕄) (hFQ : Commute F Q) (hQ : exp ((2 * π * I : ℂ) • Q) = 1) :
    evol (F + ((2 * π : ℝ) : ℂ) • Q) 1 = evol F 1 := by
  rw [evol_add_fold F Q hFQ]
  have hneg : exp ((-(2 * π * (1 : ℝ)) * I : ℂ) • Q) = 1 := by
    have h1 : exp ((2 * π * I : ℂ) • Q) * exp ((-(2 * π * (1 : ℝ)) * I : ℂ) • Q) = 1 := by
      letI : NormedAlgebra ℚ 𝕄 := NormedAlgebra.restrictScalars ℚ ℂ 𝕄
      rw [← NormedSpace.exp_add_of_commute ((Commute.refl Q).smul_left _ |>.smul_right _), ← add_smul]
      norm_num
    rwa [hQ, one_mul] at h1
  rw [hneg, mul_one]

/-- **Lemma `foldreg` (ii), half steps:** `e^{-iH/2} = e^{-iF/2} e^{-iπQ}`. -/
theorem evol_fold_half (F Q : 𝕄) (hFQ : Commute F Q) :
    evol (F + ((2 * π : ℝ) : ℂ) • Q) (1 / 2) = evol F (1 / 2) * exp ((-(π * I)) • Q) := by
  rw [evol_add_fold F Q hFQ]
  congr 3
  push_cast
  ring

/-- `e^{-iπQ}` squares to `1` when `e^{2πiQ} = 1`; hence `e^{iπQ} = e^{-iπQ}`. -/
theorem exp_pi_fold_eq (Q : 𝕄) (hQ : exp ((2 * π * I : ℂ) • Q) = 1) :
    exp ((π * I : ℂ) • Q) = exp ((-(π * I)) • Q) := by
  letI : NormedAlgebra ℚ 𝕄 := NormedAlgebra.restrictScalars ℚ ℂ 𝕄
  have h : exp ((π * I : ℂ) • Q) = exp ((2 * π * I : ℂ) • Q) * exp ((-(π * I)) • Q) := by
    rw [← NormedSpace.exp_add_of_commute ((Commute.refl Q).smul_left _ |>.smul_right _), ← add_smul]
    congr 2
    ring
  rw [h, hQ, one_mul]

/-- The products of unit-step samples of `H = F + 2πQ` and of `F` coincide. -/
theorem unitProduct_fold {H F Q : ℝ → 𝕄} (hHF : ∀ s ∈ Icc (0 : ℝ) 1, H s = F s + ((2 * π : ℝ) : ℂ) • Q s)
    (hFQ : ∀ s ∈ Icc (0 : ℝ) 1, Commute (F s) (Q s))
    (hQ : ∀ s ∈ Icc (0 : ℝ) 1, exp ((2 * π * I : ℂ) • Q s) = 1) (T : ℕ) :
    orderedProd T (fun j : Fin T ↦ evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / (T + 1 : ℕ))) 1) =
      orderedProd T (fun j : Fin T ↦ evol (F ((((j : ℕ) + 1 : ℕ) : ℝ) / (T + 1 : ℕ))) 1) := by
  congr 1
  funext j
  have hj : ((((j : ℕ) + 1 : ℕ) : ℝ) / (T + 1 : ℕ)) ∈ Icc (0 : ℝ) 1 := by
    have : ((j : ℕ) + 1 : ℝ) ≤ (T + 1 : ℕ) := by push_cast; have := j.2; exact_mod_cast (by omega)
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast this)⟩
  rw [hHF _ hj, evol_fold_one _ _ (hFQ _ hj) (hQ _ hj)]

/-- **Theorem `fold`, the identity:** `V_H(T) = e^{-iπQ(1)} V_F(T) e^{-iπQ(0)}`, where
`V_X(T) = e^{-iX(1)/2} e^{-iX((T-1)/T)} ⋯ e^{-iX(1/T)} e^{-iX(0)/2}` (the rounded clock, half-step
end phases, `T + 1` steps). -/
theorem roundedClock_fold {H F Q : ℝ → 𝕄}
    (hHF : ∀ s ∈ Icc (0 : ℝ) 1, H s = F s + ((2 * π : ℝ) : ℂ) • Q s)
    (hFQ : ∀ s ∈ Icc (0 : ℝ) 1, Commute (F s) (Q s))
    (hQ : ∀ s ∈ Icc (0 : ℝ) 1, exp ((2 * π * I : ℂ) • Q s) = 1) (T : ℕ) :
    evol (H 1) (1 / 2) * (unitProduct H (T + 1)).1 * evol (H 0) (-(1 / 2)) =
      exp ((-(π * I)) • Q 1) * (evol (F 1) (1 / 2) * (unitProduct F (T + 1)).1 *
        evol (F 0) (-(1 / 2))) * exp ((-(π * I)) • Q 0) := by
  letI : NormedAlgebra ℚ 𝕄 := NormedAlgebra.restrictScalars ℚ ℂ 𝕄
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [unitProduct_eq_orderedProd, unitProduct_eq_orderedProd, unitProduct_fold hHF hFQ hQ T]
  have hc1 : Commute (exp ((-(π * I)) • Q 1)) (evol (F 1) (1 / 2)) := by
    unfold evol
    exact (((((hFQ 1 h1).symm.smul_left (-(π * I))).smul_right (-I)).smul_right
      (1 / 2 : ℝ)).exp_left).exp_right
  have hend1 : evol (H 1) (1 / 2) = exp ((-(π * I)) • Q 1) * evol (F 1) (1 / 2) := by
    rw [hHF 1 h1, evol_fold_half _ _ (hFQ 1 h1), hc1.eq]
  have hend0 : evol (H 0) (-(1 / 2)) = evol (F 0) (-(1 / 2)) * exp ((-(π * I)) • Q 0) := by
    rw [hHF 0 h0, evol_add_fold _ _ (hFQ 0 h0), ← exp_pi_fold_eq _ (hQ 0 h0)]
    congr 3
    push_cast
    ring
  have hmid : evol (H 0) 1 = evol (F 0) 1 := by
    rw [hHF 0 h0, evol_fold_one _ _ (hFQ 0 h0) (hQ 0 h0)]
  rw [hend1, hend0, hmid]
  simp only [mul_assoc]

/-- **Theorem `fold`, the bound, for a given fold.** For every `K`, `0 ≤ w < 2π`, `b ≥ 0` there is
`C` such that for every dimension, every `H = F + 2πQ` on `[0, 1]` with `F ∈ C^{K+1}([0, 1])` Hermitian of
width `≤ w`, `‖F^{(m)}‖ ≤ b` (`1 ≤ m ≤ K+1`), `Q` Hermitian commuting with `F` and `e^{2πiQ} = 1`, every
`T ≥ 2` and every evolution `Ũ_K` of the corrected Hamiltonian of `F`:
`‖V_H(T) - e^{-iH(1)/2} Ũ_K(T - ½ ← ½) e^{-iH(0)/2}‖ ≤ C/T^K` (the folded Hamiltonian's corrected
evolution describes the clock of `H`; `V_H` sees only `e^{-iH} = e^{-iF}`). -/
theorem fold_global_dimfree (K : ℕ) {w : ℝ} (hw : w < 2 * π) (hw0 : 0 ≤ w) {b : ℝ} (hb0 : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero d] (H F Q : ℝ → Matrix (Fin d) (Fin d) ℂ)
      (hF : ∀ s ∈ Icc (0 : ℝ) 1, (F s).IsHermitian),
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hF s hs).eigenvalues p - (hF s hs).eigenvalues q| ≤ w) →
      ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) F (Icc 0 1) →
      (∀ j, 1 ≤ j → j ≤ K + 1 → ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin j F (Icc 0 1) y‖ ≤ b) →
      (∀ s ∈ Icc (0 : ℝ) 1, H s = F s + ((2 * π : ℝ) : ℂ) • Q s) →
      (∀ s ∈ Icc (0 : ℝ) 1, (Q s).IsHermitian) →
      (∀ s ∈ Icc (0 : ℝ) 1, Commute (F s) (Q s)) →
      (∀ s ∈ Icc (0 : ℝ) 1, exp ((2 * π * I : ℂ) • Q s) = 1) →
      ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → Matrix (Fin d) (Fin d) ℂ,
        IsEvolution (fun t ↦ corrGen F (PhiOn (Icc 0 1) F) K (1 / T) (t / T)) U 0 T →
        ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) -
          evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U (1 / 2))) * evol (H 0) (1 / 2)‖ ≤
            C / T ^ K := by
  obtain ⟨C, hC0, hC⟩ := thm_all_dimfree_finite K hw hw0 hb0
  refine ⟨C, hC0, ?_⟩
  intro d _ H F Q hF hwidth hsm hb hHF hQh hFQ hQ T hT U hU
  have hbulk := (hC d F hF hwidth hsm hb T hT U hU).1
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian := fun s hs ↦ by
    rw [hHF s hs]; exact (hF s hs).add (isHermitian_real_smul _ (hQh s hs))
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  rw [show T' + 1 - 1 = T' by omega] at hbulk
  have hOP := unitProduct_fold hHF hFQ hQ T'
  have hV : evol (H 1) (1 / 2) * (unitProduct H (T' + 1)).1 * evol (H 0) (-(1 / 2)) =
      evol (H 1) (1 / 2) * orderedProd T' (fun j : Fin T' ↦
        evol (F ((((j : ℕ) + 1 : ℕ) : ℝ) / (T' + 1 : ℕ))) 1) * evol (H 0) (1 / 2) := by
    rw [unitProduct_eq_orderedProd, hOP, show ∀ A B C D : Matrix (Fin d) (Fin d) ℂ,
      A * (B * C) * D = A * B * (C * D) from fun A B C D ↦ by simp only [mul_assoc], ← evol_add]
    norm_num
  rw [hV, ← sub_mul, ← mul_sub, norm_evol_mul_mul_evol (hH 1 h1) (hH 0 h0)]
  exact hbulk

/-! ## Telescoping with cell-dependent bounds, the integer phase, and the crude cell -/

/-- **Cell-dependent telescoping** (used for `prop:switch`, `thm:L1`, `thm:split`): for contractions,
`‖∏ Aⱼ - ∏ Bⱼ‖ ≤ Σ δⱼ` when `‖Aⱼ - Bⱼ‖ ≤ δⱼ`. -/
theorem orderedProd_sub_le_sum (n : ℕ) (A B : Fin n → 𝕄) (hA : ∀ j, ‖A j‖ ≤ 1) (hB : ∀ j, ‖B j‖ ≤ 1)
    (δ : Fin n → ℝ) (hδ : ∀ j, ‖A j - B j‖ ≤ δ j) :
    ‖orderedProd n A - orderedProd n B‖ ≤ ∑ j, δ j :=
  (norm_orderedProd_sub_le norm_one_le' n A B hA hB).1.trans (Finset.sum_le_sum fun j _ ↦ hδ j)

/-- **The integer-`T` phase identity** (`thm:res`): `e^{-iT(φ - 2πn)} = e^{-iTφ}` for integers `n`, `T`. -/
theorem phase_fold_integer (T : ℕ) (n : Fin d → ℤ) (φ : Fin d → ℝ) :
    Matrix.diagonal (fun a ↦ Complex.exp (-(I * T * (φ a - 2 * π * n a)))) =
      Matrix.diagonal (fun a ↦ Complex.exp (-(I * T * φ a))) := by
  congr 1
  funext a
  have h : -(I * T * (φ a - 2 * π * n a)) = -(I * T * φ a) + ((T : ℤ) * n a : ℤ) * (2 * π * I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **The crude cell** (`thm:split`, order `0`, no spectral hypothesis): if
`‖H(s + ετ) - H(s)‖ ≤ L ε |τ|` on the cell, every propagator `P` of `τ ↦ H(s + ετ)` has
`‖P(1/2) - e^{-iH(s)}‖ ≤ (L/4) ε` (the earlier paper's Duhamel bound [RC, (2.3)], `duhamel`). -/
theorem crude_cell {H : ℝ → 𝕄} {s ε L : ℝ}
    (hHc : ContinuousOn (fun τ ↦ H (s + ε * τ)) (Icc (-1 / 2 : ℝ) (1 / 2)))
    (hHh : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), (H (s + ε * τ)).IsHermitian) (hHs : (H s).IsHermitian)
    (hL : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖H (s + ε * τ) - H s‖ ≤ L * ε * |τ|)
    {P : ℝ → 𝕄} (hPc : ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2))) (hP0 : P (-1 / 2) = 1)
    (hP : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt P (-I • (H (s + ε * τ) * P τ)) τ) :
    ‖P (1 / 2) - evol (H s) 1‖ ≤ L / 4 * ε := by
  have hab : (-1 / 2 : ℝ) ≤ 1 / 2 := by norm_num
  have hS : ({-1 / 2, 1 / 2} : Set ℝ).Countable := (Set.countable_singleton _).insert _
  have hIoo : ∀ t ∈ Icc (-1 / 2 : ℝ) (1 / 2), t ∉ ({-1 / 2, 1 / 2} : Set ℝ) →
      t ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by
    intro t ht hS
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hS
    exact ⟨lt_of_le_of_ne ht.1 (Ne.symm hS.1), lt_of_le_of_ne ht.2 hS.2⟩
  -- `P` is an evolution of the cell Hamiltonian
  have hPU : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), star (P τ) * P τ = 1 := by
    intro τ hτ
    rw [cellProp_unique hHc hPc hP0 hP τ hτ, star_cellProp_eq_cellPropInv hHc hHh τ hτ,
      cellPropInv_mul_cellProp hHc τ hτ]
  have hEvP : IsEvolution (fun τ ↦ H (s + ε * τ)) P (-1 / 2) (1 / 2) :=
    ⟨hPc, hP0, hPU, _, hS, fun t ht hn ↦ (hP t (hIoo t ht hn)).hasDerivWithinAt⟩
  -- the constant evolution
  set V : ℝ → 𝕄 := fun τ ↦ evol (H s) (τ + 1 / 2) with hV
  have hEvV : IsEvolution (fun _ ↦ H s) V (-1 / 2) (1 / 2) := by
    refine ⟨((continuous_evol' _).comp (continuous_id.add continuous_const)).continuousOn, ?_,
      fun τ _ ↦ unitary.star_mul_self_of_mem (evol_mem_unitary hHs _), ∅, Set.countable_empty,
      fun t _ _ ↦ ?_⟩
    · simp only [hV]; norm_num [evol_zero]
    · have h := HasDerivAt.comp_add_const t (1 / 2) (hasDerivAt_evol (H s) (t + 1 / 2))
      refine (h.congr_deriv ?_).hasDerivWithinAt
      rw [smul_mul_assoc]
  have hd := UnitaryProducts.Paper.duhamel hab (UnitaryProducts.Prose.regulated_of_continuousOn hHc)
    (UnitaryProducts.Prose.regulated_of_continuousOn continuousOn_const) hEvP hEvV
  have hV1 : V (1 / 2) = evol (H s) 1 := by simp only [hV]; norm_num
  rw [hV1] at hd
  refine hd.trans ?_
  have hmono : ∫ t in (-1 / 2 : ℝ)..(1 / 2), ‖H (s + ε * t) - H s‖ ≤
      ∫ t in (-1 / 2 : ℝ)..(1 / 2), L * ε * |t| := by
    refine intervalIntegral.integral_mono_on hab ?_ ?_ fun t ht ↦ hL t ht
    · exact ((hHc.sub continuousOn_const).norm).intervalIntegrable_of_Icc hab
    · exact (continuous_const.mul continuous_abs).intervalIntegrable _ _
  refine hmono.trans (le_of_eq ?_)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (a := (-1 / 2 : ℝ)) (b := 0)
    (c := 1 / 2) (μ := volume) (f := fun t ↦ L * ε * |t|)
    ((continuous_const.mul continuous_abs).intervalIntegrable _ _)
    ((continuous_const.mul continuous_abs).intervalIntegrable _ _)
  rw [← hsplit]
  have h1 : ∫ t in (-1 / 2 : ℝ)..0, L * ε * |t| = ∫ t in (-1 / 2 : ℝ)..0, L * ε * -t :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le (by norm_num)] at ht
      simp only [abs_of_nonpos ht.2]
  have h2 : ∫ t in (0 : ℝ)..(1 / 2), L * ε * |t| = ∫ t in (0 : ℝ)..(1 / 2), L * ε * t :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le (by norm_num)] at ht
      simp only [abs_of_nonneg ht.1]
  rw [h1, h2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_neg, integral_id, integral_id]
  ring

/-! ## Lemma `foldreg` (i), pointwise: the fold exists and has width `≤ w` -/

/-- **Lemma `foldreg` (i), pointwise.** If every eigenvalue of the Hermitian matrix `A` can be moved
by a multiple of `2π` into the window `[a, a + w]` (the arc condition: the spectrum of `e^{-iA}` lies
on the arc `{e^{-iθ} : θ ∈ [a, a + w]}`), then `A = F + 2πQ` with `F` Hermitian of eigenvalue width `≤ w`
(and `‖ad_F‖ ≤ w`), `Q` Hermitian commuting with `F` with integer spectrum (`e^{2πiQ} = 1`). -/
theorem exists_fold_pointwise_centered {A : 𝕄} (hA : A.IsHermitian) {a w : ℝ} (hw0 : 0 ≤ w)
    (hcut : ∀ p, ∃ k : ℤ, hA.eigenvalues p - 2 * π * k ∈ Icc a (a + w)) :
    ∃ F Q : 𝕄, A = F + ((2 * π : ℝ) : ℂ) • Q ∧ Q.IsHermitian ∧ Commute F Q ∧
      exp ((2 * π * I : ℂ) • Q) = 1 ∧ ‖adL F‖ ≤ w ∧ ‖F - (((a + w / 2 : ℝ)) : ℂ) • (1 : 𝕄)‖ ≤ w / 2 ∧
      ∃ hF : F.IsHermitian, ∀ p q, |hF.eigenvalues p - hF.eigenvalues q| ≤ w := by
  choose ℓ hℓ using hcut
  set U : 𝕄 := (hA.eigenvectorUnitary : 𝕄) with hU
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hA' := eigen_decomp_of_isHermitian hA
  rw [← hU] at hA'
  set μ : Fin d → ℝ := fun p ↦ hA.eigenvalues p - 2 * π * ℓ p with hμ
  have hconjH : ∀ v : Fin d → ℝ, (U * Matrix.diagonal (fun p ↦ (v p : ℂ)) * star U).IsHermitian := by
    intro v
    have hd : (Matrix.diagonal (fun p ↦ (v p : ℂ))).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.diagonal_conjTranspose]
      congr 1
      funext p
      simp
    have := Matrix.isHermitian_mul_mul_conjTranspose U hd
    rwa [← Matrix.star_eq_conjTranspose] at this
  have k : ∀ D₁ D₂ : 𝕄, (U * D₁ * star U) * (U * D₂ * star U) = U * (D₁ * D₂) * star U := by
    intro D₁ D₂
    rw [show U * D₁ * star U * (U * D₂ * star U) = U * D₁ * (star U * U) * D₂ * star U by
      noncomm_ring, hUU, mul_one, mul_assoc U D₁ D₂]
  set F : 𝕄 := U * Matrix.diagonal (fun p ↦ (μ p : ℂ)) * star U with hFdef
  set Q : 𝕄 := U * Matrix.diagonal (fun p ↦ ((ℓ p : ℝ) : ℂ)) * star U with hQdef
  -- `A = F + 2πQ`
  have hsplit : A = F + ((2 * π : ℝ) : ℂ) • Q := by
    have hd : Matrix.diagonal (fun p ↦ (hA.eigenvalues p : ℂ)) =
        Matrix.diagonal (fun p ↦ (μ p : ℂ)) +
          ((2 * π : ℝ) : ℂ) • Matrix.diagonal (fun p ↦ ((ℓ p : ℝ) : ℂ)) := by
      rw [← Matrix.diagonal_smul, Matrix.diagonal_add]
      congr 1
      funext p
      simp only [hμ, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [hA', hd, mul_add, add_mul, hFdef, hQdef, mul_smul_comm, smul_mul_assoc]
  -- commutation
  have hcomm : Commute F Q := by
    show F * Q = Q * F
    rw [hFdef, hQdef, k, k, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      show (fun i ↦ (μ i : ℂ) * ((ℓ i : ℝ) : ℂ)) = (fun i ↦ ((ℓ i : ℝ) : ℂ) * (μ i : ℂ)) from
        funext fun i ↦ mul_comm _ _]
  -- integer spectrum
  have hexp : exp ((2 * π * I : ℂ) • Q) = 1 := by
    let u : 𝕄ˣ := ⟨U, star U, hUU', hUU⟩
    have hc : (2 * π * I : ℂ) • Q = (u : 𝕄) * Matrix.diagonal (fun p ↦ (2 * π * I : ℂ) * ((ℓ p : ℝ) : ℂ)) *
        ((u⁻¹ : 𝕄ˣ) : 𝕄) := by
      rw [hQdef, ← smul_mul_assoc, ← mul_smul_comm, ← Matrix.diagonal_smul]
      rfl
    rw [hc, Matrix.exp_units_conj, Matrix.exp_diagonal]
    have h1 : (NormedSpace.exp (fun p ↦ (2 * π * I : ℂ) * ((ℓ p : ℝ) : ℂ)) : Fin d → ℂ) = 1 := by
      rw [Pi.exp_def]
      funext p
      rw [← Complex.exp_eq_exp_ℂ, Pi.one_apply]
      have : (2 * π * I : ℂ) * ((ℓ p : ℝ) : ℂ) = (ℓ p : ℂ) * (2 * π * I) := by push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [h1, show (Matrix.diagonal (1 : Fin d → ℂ)) = 1 from Matrix.diagonal_one, mul_one]
    exact hUU'
  -- the width: `‖F - c‖ ≤ w/2` with `c` the window centre
  have hUmem : U ∈ unitary 𝕄 := (hA.eigenvectorUnitary).2
  have hnormconj : ∀ D : 𝕄, ‖U * D * star U‖ = ‖D‖ := fun D ↦ by
    rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hUmem),
      CStarRing.norm_mem_unitary_mul _ hUmem]
  have hFc : F - (((a + w / 2 : ℝ) : ℂ)) • (1 : 𝕄) =
      U * Matrix.diagonal (fun p ↦ ((μ p - (a + w / 2) : ℝ) : ℂ)) * star U := by
    have h1 : (((a + w / 2 : ℝ) : ℂ)) • (1 : 𝕄) =
        U * Matrix.diagonal (fun _ ↦ (((a + w / 2 : ℝ) : ℂ))) * star U := by
      rw [← Matrix.smul_one_eq_diagonal, mul_smul_comm, mul_one, smul_mul_assoc, hUU']
    rw [h1, hFdef, ← sub_mul, ← mul_sub, Matrix.diagonal_sub]
    congr 3
    funext p
    push_cast
    ring
  have hnF : ‖F - (((a + w / 2 : ℝ) : ℂ)) • (1 : 𝕄)‖ ≤ w / 2 := by
    rw [hFc, hnormconj, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun p ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    have := hℓ p
    simp only [hμ]
    constructor <;> linarith [this.1, this.2]
  have hadF : ‖adL F‖ ≤ w := by
    have hsub : adL (F - (((a + w / 2 : ℝ) : ℂ)) • (1 : 𝕄)) = adL F :=
      ContinuousLinearMap.ext fun E ↦ by
        rw [adL_apply, adL_apply]
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
        abel
    rw [← hsub]
    refine (norm_adL_le _).trans ?_
    linarith
  exact ⟨F, Q, hsplit, hconjH _, hcomm, hexp, hadF, hnF, hconjH μ, fun p q ↦
    (abs_eigenvalues_sub_le_norm_adL (hconjH μ) p q).trans hadF⟩

/-- The fold at a point: `A = F + 2πQ`, `Q` Hermitian with integer spectrum commuting with `F`, `F` of width `≤ w`. -/
theorem exists_fold_pointwise {A : 𝕄} (hA : A.IsHermitian) {a w : ℝ} (hw0 : 0 ≤ w)
    (hcut : ∀ p, ∃ k : ℤ, hA.eigenvalues p - 2 * π * k ∈ Icc a (a + w)) :
    ∃ F Q : 𝕄, A = F + ((2 * π : ℝ) : ℂ) • Q ∧ Q.IsHermitian ∧ Commute F Q ∧
      exp ((2 * π * I : ℂ) • Q) = 1 ∧ ‖adL F‖ ≤ w ∧
      ∃ hF : F.IsHermitian, ∀ p q, |hF.eigenvalues p - hF.eigenvalues q| ≤ w := by
  obtain ⟨F, Q, h1, h2, h3, h4, h5, -, h7⟩ := exists_fold_pointwise_centered hA hw0 hcut
  exact ⟨F, Q, h1, h2, h3, h4, h5, h7⟩


end RoundedClocksExt
