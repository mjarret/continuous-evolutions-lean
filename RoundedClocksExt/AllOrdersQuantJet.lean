/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersQuantFaa

/-!
# Derivative bounds of the jet `J(x) = (H x, jet table of (H, Φ) at x)`

Tenth brick of the dimension-free constants (FORKS F17): the hypothesis of the Faà di Bruno step
`norm_iteratedDerivWithin_PhiOn_succ_le` in terms of the jets of `H` and `Φ`. The `m`-th derivative
within `D` of the jet map is the pair/family of the `m`-th derivatives of its entries
(`iteratedFDerivWithin_prodMk_eq`, `iteratedFDerivWithin_pi_eq`), and the entry `(l, k')` of the table
is `f_l^{(k')}` (`f_0 = H`, `f_l = Φ_l`), whose `m`-th derivative is `f_l^{(m+k')}`
(`iteratedDerivWithin_iteratedDerivWithin'`). Hence `‖D^m J(s)‖ ≤ b` as soon as every
`‖f_l^{(j)}(s)‖ ≤ b` for `j ≤ m + N` (`norm_iteratedFDerivWithin_jet_le`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

section MultilinearNorms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F G : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}

/-- `‖f.prod g‖ ≤ max ‖f‖ ‖g‖` for continuous multilinear maps. -/
theorem norm_cmm_prod_le (f : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) F)
    (g : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) G) : ‖f.prod g‖ ≤ max ‖f‖ ‖g‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (le_max_of_le_left (norm_nonneg f)) fun m ↦ ?_
  rw [ContinuousMultilinearMap.prod_apply, norm_prod_le_iff]
  have hm : 0 ≤ ∏ i, ‖m i‖ := Finset.prod_nonneg fun i _ ↦ norm_nonneg _
  constructor
  · exact (f.le_opNorm m).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hm)
  · exact (g.le_opNorm m).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hm)

/-- `‖pi f‖ ≤ C` if every component has `‖f i‖ ≤ C`. -/
theorem norm_cmm_pi_le {ι : Type*} [Fintype ι] {F' : ι → Type*} [∀ i, NormedAddCommGroup (F' i)]
    [∀ i, NormedSpace ℝ (F' i)] (f : ∀ i, ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) (F' i))
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, ‖f i‖ ≤ C) : ‖ContinuousMultilinearMap.pi f‖ ≤ C := by
  refine ContinuousMultilinearMap.opNorm_le_bound hC fun m ↦ ?_
  have hm : 0 ≤ ∏ i, ‖m i‖ := Finset.prod_nonneg fun i _ ↦ norm_nonneg _
  refine (pi_norm_le_iff_of_nonneg (x := fun i ↦ f i m) (by positivity)).2 fun i ↦ ?_
  exact ((f i).le_opNorm m).trans (mul_le_mul_of_nonneg_right (h i) hm)

end MultilinearNorms

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The table norm without the `(0, 0)` entry: `‖zeroHead (jetOn D H Φ N s)‖ ≤ b` if `‖H^{(j)}(s)‖ ≤ b` for
`1 ≤ j < N` and `‖Φ_l^{(j)}(s)‖ ≤ b` for `1 ≤ l`, `l + j < N`. -/
theorem norm_zeroHead_jetOn_le {D : Set ℝ} (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (N : ℕ) (s : ℝ) {b : ℝ}
    (hb0 : 0 ≤ b) (hH : ∀ j, 1 ≤ j → j < N → ‖iteratedDerivWithin j H D s‖ ≤ b)
    (hΦ : ∀ l j, 1 ≤ l → l + j < N → ‖iteratedDerivWithin j (Φ l) D s‖ ≤ b) :
    ‖zeroHead (jetOn D H Φ N s)‖ ≤ b := by
  refine (pi_norm_le_iff_of_nonneg (x := zeroHead (jetOn D H Φ N s)) hb0).2 fun l ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (x := zeroHead (jetOn D H Φ N s) l) hb0).2 fun k ↦ ?_
  simp only [zeroHead, jetOn]
  split_ifs with h00 hlk hl
  · simpa using hb0
  · exact hH k (by omega) (by omega)
  · exact hΦ l k (by omega) hlk
  · simpa using hb0

/-- **Derivative bounds of the jet map:** for `H, Φ_l ∈ C^∞(D)`, `N ≥ 1` and `m ≥ 1`,
`‖D^m [x ↦ (H x, jetOn D H Φ N x)](s)‖ ≤ b` as soon as `‖H^{(j)}(s)‖ ≤ b` for `1 ≤ j < m + N` and
`‖Φ_l^{(j)}(s)‖ ≤ b` for `1 ≤ l`, `l + j < m + N` (the orders that actually enter the table). -/
theorem norm_iteratedFDerivWithin_jet_le {D : Set ℝ} (hD : UniqueDiffOn ℝ D) {H : ℝ → 𝕄}
    (hH : ContDiffOn ℝ ∞ H D) {Φ : ℕ → ℝ → 𝕄} (hΦ : ∀ l, ContDiffOn ℝ ∞ (Φ l) D) {N : ℕ}
    (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ D) {m : ℕ} (hm : 1 ≤ m) {b : ℝ} (hb0 : 0 ≤ b)
    (hbH : ∀ j, 1 ≤ j → j < m + N → ‖iteratedDerivWithin j H D s‖ ≤ b)
    (hbΦ : ∀ l j, 1 ≤ l → l + j < m + N → ‖iteratedDerivWithin j (Φ l) D s‖ ≤ b) :
    ‖iteratedFDerivWithin ℝ m (fun x ↦ (H x, jetOn D H Φ N x)) D s‖ ≤ b := by
  have hjetsm : ContDiffOn ℝ ∞ (fun x ↦ jetOn D H Φ N x) D := contDiffOn_jetOn hD hH hΦ N
  rw [iteratedFDerivWithin_prodMk_eq hD (hH.of_le (natCast_le_infty m))
    (hjetsm.of_le (natCast_le_infty m)) hs le_rfl]
  refine (norm_cmm_prod_le _ _).trans (max_le ?_ ?_)
  · rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
    exact hbH m hm (by omega)
  · rw [iteratedFDerivWithin_pi_eq (φ := fun l x ↦ jetOn D H Φ N x l) hD
      (fun l ↦ (contDiffOn_pi.1 (hjetsm.of_le (natCast_le_infty m))) l) hs le_rfl]
    refine norm_cmm_pi_le _ hb0 fun l ↦ ?_
    rw [iteratedFDerivWithin_pi_eq (φ := fun k x ↦ jetOn D H Φ N x l k) hD
      (fun k ↦ (contDiffOn_pi.1 ((contDiffOn_pi.1 (hjetsm.of_le (natCast_le_infty m))) l)) k) hs
      le_rfl]
    refine norm_cmm_pi_le _ hb0 fun k ↦ ?_
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
    simp only [jetOn]
    by_cases hlk : (l : ℕ) + (k : ℕ) < N
    · simp only [if_pos hlk]
      rw [iteratedDerivWithin_iteratedDerivWithin']
      by_cases hl : (l : ℕ) = 0
      · simp only [if_pos hl]
        exact hbH (m + k) (by omega) (by omega)
      · simp only [if_neg hl]
        exact hbΦ l (m + k) (by omega) (by omega)
    · simp only [if_neg hlk]
      rw [iteratedDerivWithin_const]
      simpa using hb0

end RoundedClocksExt
