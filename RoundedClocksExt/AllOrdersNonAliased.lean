/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersEndFactors
public import RoundedClocksExt.AllOrdersResonance
public import RoundedClocksExt.AllOrdersQuantRegFinite

/-!
# Item (13): the sharper Theorem 1, no width, only non-aliasing

A transition `x = λ_p − λ_q` of `ad_{H(s)}` enters the corrections only through the cell average
`S(x) = sin(x/2)/(x/2)` (`cellSinc`), which vanishes exactly on `2πℤ ∖ {0}` (`cellSinc_eq_zero_iff`). The width
bound `|x| ≤ w < 2π` of Theorem 1 is only a uniform sufficient condition for `S(ad_{H(s)})` to be invertible, and
invertibility is all the chain uses (the `_of_isUnit` forms in `AllOrdersInterval`, `AllOrdersIntervalAnalytic`,
`AllOrdersEndFactors`; uniform bounds come from compactness of `[0, 1]`).

* `NonAliased hH`: no eigenvalue difference of `H` is a nonzero integer multiple of `2π`;
* `isUnit_cellAvgL_iff_nonAliased`: `S(ad_H)` is invertible iff `H` is non-aliased;
* `nonAliased_of_width`: width `< 2π` implies non-aliased (the old theorem is the special case);
* `thm_all_nonaliased`, `all_orders_interval_nonaliased`, `all_orders_interval_finite_nonaliased`,
  `one_cell_uniform_on_nonaliased`: Theorem 1 and its parts under non-aliasing on `[0, 1]`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **Non-aliasing.** No eigenvalue difference `λ_p − λ_q` of the Hermitian `H` is a nonzero integer multiple of
`2π`: no transition of `ad_H` is invisible to unit steps. -/
def NonAliased {H : 𝕄} (hH : H.IsHermitian) : Prop :=
  ∀ p q, ∀ k : ℤ, k ≠ 0 → hH.eigenvalues p - hH.eigenvalues q ≠ 2 * π * k

/-- `(1/S)(ad_H)` inverts `S(ad_H)` on both sides when `S` vanishes at no root of the resolution. -/
theorem fAd_inv_cellSinc_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Killing.Resolution (Fin d) ι)
    {H : 𝕄} (hR : R.H = H) (hS : ∀ p q, cellSinc (R.μ p - R.μ q) ≠ 0) (Y : 𝕄) :
    R.fAd (fun x ↦ (cellSinc x)⁻¹) (cellAvg H Y) = Y ∧
      cellAvg H (R.fAd (fun x ↦ (cellSinc x)⁻¹) Y) = Y := by
  rw [cellAvg_eq_fAd R hR, cellAvg_eq_fAd R hR, R.fAd_fAd, R.fAd_fAd,
    R.fAd_congr (g := 1) fun p q _ ↦ inv_mul_cancel₀ (hS p q),
    R.fAd_congr (f := cellSinc * _) (g := 1) fun p q _ ↦ mul_inv_cancel₀ (hS p q), R.fAd_one]
  exact ⟨rfl, rfl⟩

/-- `S(ad_H)` is invertible when `S` vanishes at no root of a resolution of `H`. -/
theorem isUnit_cellAvgL_of_cellSinc_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Killing.Resolution (Fin d) ι) {H : 𝕄} (hR : R.H = H) (hS : ∀ p q, cellSinc (R.μ p - R.μ q) ≠ 0) :
    IsUnit (cellAvgL H) :=
  ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨Function.LeftInverse.injective (g := R.fAd fun x ↦ (cellSinc x)⁻¹) fun Y ↦ by
      rw [cellAvgL_apply, (fAd_inv_cellSinc_of_ne R hR hS Y).1],
     fun Y ↦ ⟨_, by rw [cellAvgL_apply, (fAd_inv_cellSinc_of_ne R hR hS Y).2]⟩⟩

/-- **Invertibility of the cell average is non-aliasing.** For Hermitian `H`, `S(ad_H)` is invertible iff `S`
vanishes at no eigenvalue difference, iff no eigenvalue difference lies in `2πℤ ∖ {0}`. At an aliased transition
`λ_p − λ_q ∈ 2πℤ ∖ {0}` the eigenbasis matrix unit `u_p u_q*` is in the kernel of `S(ad_H)`. -/
theorem isUnit_cellAvgL_iff_nonAliased {H : 𝕄} (hH : H.IsHermitian) :
    IsUnit (cellAvgL H) ↔ NonAliased hH := by
  set U : 𝕄 := (hH.eigenvectorUnitary : 𝕄) with hUdef
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  set R := Killing.Resolution.ofUnitary hUU hUU' hH.eigenvalues with hRdef
  have hR : R.H = H := Killing.Resolution.ofUnitary_H hUU hUU' _ (eigen_decomp_of_isHermitian hH)
  have hS : (∀ p q, cellSinc (hH.eigenvalues p - hH.eigenvalues q) ≠ 0) ↔ NonAliased hH := by
    refine ⟨fun h p q k hk he ↦ h p q ((cellSinc_eq_zero_iff _).mpr ⟨k, hk, he⟩), fun h p q hz ↦ ?_⟩
    obtain ⟨k, hk, he⟩ := (cellSinc_eq_zero_iff _).mp hz
    exact h p q k hk he
  rw [← hS]
  refine ⟨fun hu p q hz ↦ ?_, fun h ↦ isUnit_cellAvgL_of_cellSinc_ne R hR h⟩
  -- the matrix unit `Y = U E_pq U*` is killed by `S(ad_H)`
  set Y : 𝕄 := U * single p q 1 * star U with hYdef
  have hY0 : cellAvgL H Y = 0 := by
    rw [cellAvgL_apply, cellAvg_eq_fAd R hR, Killing.Resolution.ofUnitary_fAd,
      Killing.star_mul_conj_mul hUU]
    have h0 : (Matrix.of fun a b ↦ cellSinc (hH.eigenvalues a - hH.eigenvalues b) *
        (single p q (1 : ℂ)) a b) = 0 := by
      ext a b
      rw [Matrix.of_apply, Matrix.single_apply, Matrix.zero_apply]
      split_ifs with hab
      · obtain ⟨rfl, rfl⟩ := hab
        rw [hz, zero_mul]
      · rw [mul_zero]
    rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  have hinj := (ContinuousLinearMap.isUnit_iff_bijective.mp hu).1
  have hY : Y = 0 := hinj (by rw [hY0, map_zero])
  have hE : (single p q (1 : ℂ) : 𝕄) = 0 := by
    rw [← Killing.star_mul_conj_mul hUU (single p q (1 : ℂ)), ← hYdef, hY, Matrix.mul_zero,
      Matrix.zero_mul]
  have := congrFun (congrFun hE p) q
  rw [Matrix.single_apply_same, Matrix.zero_apply] at this
  exact one_ne_zero this

/-- **The old theorem is the special case:** width `< 2π` implies non-aliasing. -/
theorem nonAliased_of_width {H : 𝕄} (hH : H.IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ p q, |hH.eigenvalues p - hH.eigenvalues q| ≤ w) : NonAliased hH :=
  (isUnit_cellAvgL_iff_nonAliased hH).mp (isUnit_cellAvgL_of_hermitian hH hw hwidth)

/-- Non-aliasing on `[0, 1]` gives invertibility of the cell average on `[0, 1]`. -/
theorem isUnit_cellAvgL_on_of_nonAliased {H : ℝ → 𝕄} (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hna : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), NonAliased (hH s hs)) :
    ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s)) :=
  fun s hs ↦ (isUnit_cellAvgL_iff_nonAliased (hH s hs)).mpr (hna s hs)

/-- **Theorem 1, formal part, under non-aliasing (no width).** For `H` `C^∞` and Hermitian on `[0, 1]` with no
eigenvalue difference of `H(s)` in `2πℤ ∖ {0}` for `s ∈ [0, 1]`: the corrections `PhiOn (Icc 0 1) H n` are `C^∞`
and Hermitian on `[0, 1]`, every cell coefficient vanishes on `[0, 1]`, and they are unique among families
solving the cell condition there. -/
theorem all_orders_interval_nonaliased (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hna : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), NonAliased (hH s hs)) (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) :
    (∀ n, ContDiffOn ℝ ∞ (PhiOn (Icc 0 1) H n) (Icc 0 1)) ∧
      (∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (PhiOn (Icc 0 1) H n s).IsHermitian) ∧
      (∀ q, 1 ≤ q → ∀ s ∈ Icc (0 : ℝ) 1, cellCoeffOn (Icc 0 1) H (PhiOn (Icc 0 1) H) q s = 0) ∧
      (∀ (Ψ : ℕ → ℝ → 𝕄) (K : ℕ),
        (∀ n, 1 ≤ n → n ≤ K → ∀ s ∈ Icc (0 : ℝ) 1, cellCoeffOn (Icc 0 1) H Ψ n s = 0) →
        ∀ n, 1 ≤ n → n ≤ K → EqOn (Ψ n) (PhiOn (Icc 0 1) H n) (Icc 0 1)) :=
  all_orders_interval_of_isUnit H hH (isUnit_cellAvgL_on_of_nonAliased hH hna) hsm

/-- **Theorem 1, formal part, finite classes, under non-aliasing.** For `H ∈ C^{K+1}([0, 1])` Hermitian and
non-aliased on `[0, 1]`: `Φₙ ∈ C^{K+1-n}([0, 1])` for `n ≤ K`, Hermitian, all cell coefficients vanish, and
uniqueness holds. -/
theorem all_orders_interval_finite_nonaliased (K : ℕ) (H : ℝ → 𝕄)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) (hna : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), NonAliased (hH s hs))
    (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1)) :
    (∀ n, n ≤ K → ContDiffOn ℝ ((K + 1 - n : ℕ) : WithTop ℕ∞) (PhiOn (Icc 0 1) H n) (Icc 0 1)) ∧
      (∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (PhiOn (Icc 0 1) H n s).IsHermitian) ∧
      (∀ q, 1 ≤ q → ∀ s ∈ Icc (0 : ℝ) 1, cellCoeffOn (Icc 0 1) H (PhiOn (Icc 0 1) H) q s = 0) ∧
      (∀ (Ψ : ℕ → ℝ → 𝕄) (K' : ℕ),
        (∀ n, 1 ≤ n → n ≤ K' → ∀ s ∈ Icc (0 : ℝ) 1, cellCoeffOn (Icc 0 1) H Ψ n s = 0) →
        ∀ n, 1 ≤ n → n ≤ K' → EqOn (Ψ n) (PhiOn (Icc 0 1) H n) (Icc 0 1)) := by
  have hu := isUnit_cellAvgL_on_of_nonAliased hH hna
  exact ⟨fun n hn ↦ contDiffOn_PhiOn_finite_of_isUnit (uniqueDiffOn_Icc zero_lt_one) H hu (K + 1) hsm n
      (by omega),
    PhiOn_isHermitian_of_isUnit H hH hu, cellCoeffOn_PhiOn_eq_zero_of_isUnit H hu,
    fun Ψ K' hc ↦ PhiOn_unique_all_of_isUnit H hu Ψ K' hc⟩

/-- **Lemma `cell`, uniform, under non-aliasing (no width).** -/
theorem one_cell_uniform_on_nonaliased (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hna : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), NonAliased (hH s hs)) (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) (K : ℕ) :
    ∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 2 →
      (∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), s + ε * τ ∈ Icc (0 : ℝ) 1) →
      ∀ P : ℝ → 𝕄, ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2)) → P (-1 / 2) = 1 →
        (∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
          HasDerivAt P (-I • (corrGen H (PhiOn (Icc 0 1) H) K ε (s + ε * τ) * P τ)) τ) →
        ‖P (1 / 2) - evol (H s) 1‖ ≤ C * ε ^ (K + 1) :=
  one_cell_uniform_on_of_isUnit H hH (isUnit_cellAvgL_on_of_nonAliased hH hna) hsm K

/-- **The sharper Theorem 1 (`thm_all`, bundled with the end factors) under non-aliasing, no width.** For `H`
`C^∞` and Hermitian on `[0, 1]` such that for every `s ∈ [0, 1]` no eigenvalue difference `λ_p(s) − λ_q(s)` is a
nonzero integer multiple of `2π`, with the corrections `Φ = PhiOn (Icc 0 1) H`: (i) every `Φₙ` is `C^∞` on
`[0, 1]`; (ii) Hermitian; (iii) every cell coefficient vanishes on `[0, 1]`; (iv) uniqueness; (v) for every `K`
there is `C_K` (depending on `H`, `K`, `d`) such that for every `T ≥ 2` and every evolution `Ũ_K` of
`t ↦ K̃_K(t/T)` on `[0, T]` the two global bounds `C_K/T^K` of `thm_all` and the end-factor bounds
`‖F₀ − 1‖, ‖F₁ − 1‖ ≤ C_K/T` hold. The width theorem `thm_all_full` is the case `nonAliased_of_width`. -/
theorem thm_all_nonaliased (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hna : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), NonAliased (hH s hs)) (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) :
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
  thm_all_full_of_isUnit H hH (isUnit_cellAvgL_on_of_nonAliased hH hna) hsm

end RoundedClocksExt
