/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersSamplesNA
public import RoundedClocksExt.AllOrdersDimFree
public import RoundedClocksExt.AllOrdersReparam
public import RoundedClocksExt.AllOrdersMajorants

/-!
# Optimized samples under non-aliasing, dimension-free (driver 12, target S5)

`samples_one_cell_of_inv` and `samples_global_of_inv` (AllOrdersSamplesNA.lean) have constants depending only on
`K`, the jet bound and a bound `κ` on the inverse cell averages `S(ad_X)⁻¹`, `S(ad_{X/2})⁻¹`.
`exists_dimFree_cellAvgInv_bound_margin` gives `κ` from the margin `η` and the norm bound `A` alone, for every
dimension at once: the eigenvalue differences of `X` lie in `E_{2A,η} = {|x| ≤ 2A, dist(x, 2π(ℤ∖0)) ≥ η}`, those
of `X/2` in `E_{A,η/2}`, and on each set `1/S` is the Fourier transform of one integrable function `w`, so
`‖S(ad)⁻¹‖ ≤ ‖w‖_{L¹}` (`exists_dimFree_cellAvgInv_bound`, `opNorm_cellAvgInv_le_of_fourier`).

* `samples_one_cell_nonaliased_dimfree`, `samples_global_nonaliased_dimfree`: the statements of
  `samples_one_cell_nonaliased`, `samples_global_nonaliased` with `C` chosen before the dimension `d`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real Matrix MeasureTheory
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

/-- **A dimension-free bound on the inverse cell averages from the margin.** For `A` and `η > 0` there is
`κ ≥ 0` such that for every dimension `d` and every Hermitian `X` with `‖X‖ ≤ A` whose eigenvalue differences are
at distance `≥ η` from `2π(ℤ ∖ {0})`: `‖S(ad_X)⁻¹‖ ≤ κ` and `‖S(ad_{X/2})⁻¹‖ ≤ κ`. -/
theorem exists_dimFree_cellAvgInv_bound_margin (A : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ (d : ℕ) (X : Matrix (Fin d) (Fin d) ℂ) (hX : X.IsHermitian), ‖X‖ ≤ A →
      SpecMargin hX η → ‖cellAvgInv X‖ ≤ κ ∧ ‖cellAvgInv (((1 : ℝ) / 2) • X)‖ ≤ κ := by
  obtain ⟨C₁, hC₁⟩ := exists_dimFree_cellAvgInv_bound (2 * A) η hη
  obtain ⟨w, hw, hrep⟩ := exists_fourier_cellSincInv A (η / 2) (by positivity)
  refine ⟨max (max C₁ (∫ t, ‖w t‖)) 0, le_max_right _ _, fun d X hX hA hm ↦ ⟨?_, ?_⟩⟩
  · refine (hC₁ d X hX (fun p q ↦ (abs_eigenvalues_sub_le_norm_adL hX p q).trans
      ((norm_adL_le X).trans (by linarith))) hm).trans ?_
    exact (le_max_left _ _).trans (le_max_left _ _)
  · set U : Matrix (Fin d) (Fin d) ℂ := (hX.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) with hUdef
    have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
    have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
    have hdiag : diagonal (fun i ↦ ((hX.eigenvalues i / 2 : ℝ) : ℂ)) =
        (((1 : ℝ) / 2 : ℝ) : ℂ) • diagonal (fun i ↦ (hX.eigenvalues i : ℂ)) := by
      ext i j
      simp only [diagonal_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> push_cast <;> ring
    have hH : ((1 : ℝ) / 2) • X = U * diagonal (fun i ↦ ((hX.eigenvalues i / 2 : ℝ) : ℂ)) * star U := by
      calc ((1 : ℝ) / 2) • X =
          ((1 : ℝ) / 2) • (U * diagonal (fun i ↦ (hX.eigenvalues i : ℂ)) * star U) := by
            rw [hUdef]
            exact congrArg (fun Y : Matrix (Fin d) (Fin d) ℂ ↦ ((1 : ℝ) / 2) • Y)
              (eigen_decomp_of_isHermitian hX)
        _ = _ := by
            rw [hdiag, RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.mul_smul, Matrix.smul_mul]
            rfl
    set R := Killing.Resolution.ofUnitary hUU hUU' fun i ↦ hX.eigenvalues i / 2
    have hR : R.H = ((1 : ℝ) / 2) • X := Killing.Resolution.ofUnitary_H hUU hUU' _ hH
    have hμ : ∀ p q, R.μ p - R.μ q = (hX.eigenvalues p - hX.eigenvalues q) / 2 := fun p q ↦ by
      simp only [R, Killing.Resolution.ofUnitary_μ]; ring
    have hS : ∀ p q, cellSinc (R.μ p - R.μ q) ≠ 0 := fun p q hz ↦ by
      obtain ⟨k, hk, he⟩ := (cellSinc_eq_zero_iff _).mp hz
      have h := hm p q (2 * k) (mul_ne_zero two_ne_zero hk)
      rw [hμ] at he
      have e : hX.eigenvalues p - hX.eigenvalues q - 2 * π * ((2 * k : ℤ) : ℝ) = 0 := by
        push_cast; linarith
      rw [e, abs_zero] at h
      linarith
    have hb : ∀ p q, |hX.eigenvalues p - hX.eigenvalues q| ≤ 2 * A := fun p q ↦
      (abs_eigenvalues_sub_le_norm_adL hX p q).trans ((norm_adL_le X).trans (by linarith))
    refine (opNorm_cellAvgInv_le_of_fourier R hR (isHermitian_real_smul' _ hX) hS hw
      fun p q ↦ hrep _ ?_ ?_).trans ((le_max_right _ _).trans (le_max_left _ _))
    · rw [hμ, abs_div, abs_two]; linarith [hb p q]
    · intro k hk
      have h := hm p q (2 * k) (mul_ne_zero two_ne_zero hk)
      have e : R.μ p - R.μ q - 2 * π * k =
          (hX.eigenvalues p - hX.eigenvalues q - 2 * π * ((2 * k : ℤ) : ℝ)) / 2 := by
        rw [hμ]; push_cast; ring
      rw [e, abs_div, abs_two]
      linarith

/-- **Theorem `vals` (1) under non-aliasing with margin `η`, dimension-free.** Fix `K`, a jet bound `A` and a
margin `η > 0`. There is `C ≥ 0` such that for every dimension `d`, every `H ∈ C^{K+1}([0, 1])` Hermitian on
`[0, 1]` with every eigenvalue difference of `H(s)` at distance `≥ η` from `2π(ℤ ∖ {0})` and `‖H^{(m)}‖ ≤ A` on
`[0, 1]` for `m ≤ K + 1`, every sample `s` and `0 < ε ≤ 1/2` with the cell inside `[0, 1]`, and every propagator
`P` of the cell: `‖e^{-i(H + Σ_{n ≤ K} ε^n γ_n)(s)} - P(1/2)‖ ≤ C ε^{K+1}`. -/
theorem samples_one_cell_nonaliased_dimfree (K : ℕ) (A : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) (H : ℝ → Matrix (Fin d) (Fin d) ℂ)
      (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian),
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1), SpecMargin (hH s hs) η) →
      ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1) →
      (∀ j, j ≤ K + 1 → ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin j H (Icc 0 1) y‖ ≤ A) →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      (∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), s + ε * τ ∈ Icc (0 : ℝ) 1) →
      ∀ P : ℝ → Matrix (Fin d) (Fin d) ℂ, ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2)) →
        P (-1 / 2) = 1 →
        (∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt P (-I • (H (s + ε * τ) * P τ)) τ) →
        ‖evol (H s + ∑ n ∈ Finset.Icc 1 K, (ε ^ n) • gammaOn (Icc 0 1) H n s) 1 - P (1 / 2)‖ ≤
          C * ε ^ (K + 1) := by
  obtain ⟨κ, hκ0, hκ⟩ := exists_dimFree_cellAvgInv_bound_margin A hη
  obtain ⟨C, hC0, hC⟩ := samples_one_cell_of_inv K hκ0 (b := max A 0) (le_max_right _ _)
  refine ⟨C, hC0, fun d H hH hm hsm hA ↦ hC d H hH
    (fun s hs ↦ (isUnit_cellAvgL_iff_nonAliased _).mpr (nonAliased_of_margin _ hη (hm s hs)))
    (fun s hs ↦ (hκ d _ (hH s hs) (by simpa using hA 0 (Nat.zero_le _) s hs) (hm s hs)).1) hsm
    (fun j _ hj2 y hy ↦ (hA j hj2 y hy).trans (le_max_left _ _))⟩

/-- **Theorem `vals` (2) under non-aliasing with margin `η`, dimension-free.** Fix `K`, a jet bound `A` and a
margin `η > 0`. There is `C ≥ 0` such that for every dimension `d`, every `H` as in
`samples_one_cell_nonaliased_dimfree`, every integer `T ≥ 2` and every evolution `U` of `t ↦ H(t/T)` on
`[0, T]`: (window) the product of the `T - 1` corrected bulk samples is within `C/T^K` of `U(T - 1/2) U(1/2)⋆`;
(full) with the end factors built from `γ_n[½H]` with `2T` steps at `1/(4T)` and `1 - 1/(4T)`, the product is within
`C/T^K` of `U(T)`. -/
theorem samples_global_nonaliased_dimfree (K : ℕ) (A : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) (H : ℝ → Matrix (Fin d) (Fin d) ℂ)
      (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian),
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1), SpecMargin (hH s hs) η) →
      ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1) →
      (∀ j, j ≤ K + 1 → ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin j H (Icc 0 1) y‖ ≤ A) →
      ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → Matrix (Fin d) (Fin d) ℂ, IsEvolution (fun t ↦ H (t / T)) U 0 T →
        ‖orderedProd (T - 1) (fun j : Fin (T - 1) ↦
              sampExp H K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) -
            U (T - 1 / 2) * star (U (1 / 2))‖ ≤ C / T ^ K ∧
        ‖sampExp (fun t ↦ ((1 : ℝ) / 2) • H t) K (1 / (2 * T)) (1 - 1 / (4 * T)) *
            orderedProd (T - 1) (fun j : Fin (T - 1) ↦
              sampExp H K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) *
            sampExp (fun t ↦ ((1 : ℝ) / 2) • H t) K (1 / (2 * T)) (1 / (4 * T)) - U T‖ ≤
          C / T ^ K := by
  obtain ⟨κ, hκ0, hκ⟩ := exists_dimFree_cellAvgInv_bound_margin A hη
  obtain ⟨C, hC0, hC⟩ := samples_global_of_inv K hκ0 (b := max A 0) (le_max_right _ _)
  refine ⟨C, hC0, fun d H hH hm hsm hA ↦ ?_⟩
  have hnorm : ∀ s ∈ Icc (0 : ℝ) 1, ‖H s‖ ≤ A := fun s hs ↦ by simpa using hA 0 (Nat.zero_le _) s hs
  exact hC d H hH
    (fun s hs ↦ (isUnit_cellAvgL_iff_nonAliased _).mpr (nonAliased_of_margin _ hη (hm s hs)))
    (fun s hs ↦ (hκ d _ (hH s hs) (hnorm s hs) (hm s hs)).1)
    (fun s hs ↦ isUnit_cellAvgL_half_of_nonAliased (hH s hs) (nonAliased_of_margin _ hη (hm s hs)))
    (fun s hs ↦ (hκ d _ (hH s hs) (hnorm s hs) (hm s hs)).2) hsm
    (fun j _ hj2 y hy ↦ (hA j hj2 y hy).trans (le_max_left _ _))

end RoundedClocksExt
