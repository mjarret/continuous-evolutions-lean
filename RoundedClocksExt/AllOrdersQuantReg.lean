/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersQuantJet

/-!
# The quantitative Lemma `reg`: dimension-free bounds on the derivatives of the corrections

Eleventh brick of the dimension-free constants (FORKS F17), closing the quantitative Lemma `reg` of
`allorders.tex`: for every order `n`, derivative order `k`, width `w < 2π` and bound `b`, there is a
constant `C = C(n, k, w, b)` such that for EVERY dimension `d`, every `D` with unique
differentiability, every `H ∈ C^∞(D)` with `‖ad_{H(x)}‖ ≤ w` on `D` and every `s ∈ D` with
`‖H^{(j)}(s)‖ ≤ b` for `j ≤ n + k`, one has `‖Φₙ^{(k)}(s)‖ ≤ C` (`exists_bound_PhiOn`). The dimension is
quantified INSIDE the existential: this is the dimension-independence claimed in Theorem `all`. The
proof is the induction of the note: the jet of `(H, Φ_{≤n})` at `s` is bounded by the induction
hypothesis (`norm_iteratedFDerivWithin_jet_le`), and Faà di Bruno
(`norm_iteratedDerivWithin_PhiOn_succ_le`) with the monotone bounds `corrBound` gives the step. The
monotonicity of `dysonBound`, `genBound`, `corrBound` in the table norm is proved here.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

/-! ## Monotonicity of the bounds -/

theorem dysonBound_mono {M M' : ℕ → ℕ → ℝ} (hM0 : ∀ m k, 0 ≤ M m k) (hMM' : ∀ m k, M m k ≤ M' m k) :
    ∀ q k, dysonBound M q k ≤ dysonBound M' q k := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro k
    cases q with
    | zero =>
      cases k with
      | zero => rw [dysonBound_zero_zero, dysonBound_zero_zero]
      | succ k => rw [dysonBound_zero_succ, dysonBound_zero_succ]
    | succ q =>
      rw [dysonBound_succ, dysonBound_succ]
      refine Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun i _ ↦ ?_
      have h1 := ih (q - m) (by have := Finset.mem_range.mp hm; omega) (k - i)
      have h2 := dysonBound_nonneg hM0 (q - m) (k - i)
      have h3 := hM0 (m + 1) i
      have h4 := hMM' (m + 1) i
      have h5 : 0 ≤ M' (m + 1) i := h3.trans h4
      gcongr

theorem genBound_mono {w R R' : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) (hR0 : 0 ≤ R) (hRR' : R ≤ R')
    (m k : ℕ) : genBound w R m k ≤ genBound w R' m k := by
  unfold genBound
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hS : 0 ≤ ∑ j ∈ Finset.range (i + 1), iteratedDeriv j (scalarSeries expSeriesCoeff) (w / 2) :=
    Finset.sum_nonneg fun j _ ↦ iteratedDeriv_scalarSeries_nonneg nonnegativeSeries_expSeriesCoeff j
      (by positivity) (by linarith)
  have hV : (if k - i = 0 then vJetCoeffSum m (1 / 2) * R else vJetCoeffSum m (1 / 2) ^ (k - i)) ≤
      (if k - i = 0 then vJetCoeffSum m (1 / 2) * R' else vJetCoeffSum m (1 / 2) ^ (k - i)) := by
    split_ifs
    · exact mul_le_mul_of_nonneg_left hRR' (vJetCoeffSum_nonneg _ _)
    · exact le_rfl
  have hV0 : 0 ≤ (if k - i = 0 then vJetCoeffSum m (1 / 2) * R else vJetCoeffSum m (1 / 2) ^ (k - i)) := by
    split_ifs
    · exact mul_nonneg (vJetCoeffSum_nonneg _ _) hR0
    · exact pow_nonneg (vJetCoeffSum_nonneg _ _) _
  gcongr

theorem corrBound_mono {w R R' : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) (hR0 : 0 ≤ R) (hRR' : R ≤ R')
    (n i : ℕ) : corrBound w R n i ≤ corrBound w R' n i := by
  unfold corrBound
  refine Finset.sum_le_sum fun i' _ ↦ ?_
  have hS : 0 ≤ ∑ j ∈ Finset.range (i' + 1), iteratedDeriv j (scalarSeries khatCoeff) w :=
    Finset.sum_nonneg fun j _ ↦ iteratedDeriv_scalarSeries_nonneg nonnegativeSeries_khatCoeff j hw0 hw
  have hB0 := dysonBound_nonneg (genBound_nonneg hw0 hw hR0) n (i - i')
  have hB := dysonBound_mono (genBound_nonneg hw0 hw hR0) (genBound_mono hw0 hw hR0 hRR') n (i - i')
  gcongr

/-! ## The quantitative Lemma `reg` -/

/-- **Lemma `reg`, quantitative and dimension-free:** for all `n k`, `w < 2π` and `b ≥ 0` there is
`C` such that for every dimension `d`, every `D` with unique differentiability, every `H ∈ C^∞(D)` with
`‖ad_{H(x)}‖ ≤ w` on `D` and every `s ∈ D` with `‖H^{(j)}(s)‖ ≤ b` for `1 ≤ j ≤ n + k`:
`‖Φₙ^{(k)}(s)‖ ≤ C` (only derivatives of order `≥ 1` of `H` enter, as in the note). -/
theorem exists_bound_PhiOn (n : ℕ) : ∀ (k : ℕ) (w b : ℝ), w < 2 * π → 0 ≤ b →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero d] (D : Set ℝ), UniqueDiffOn ℝ D →
      ∀ (H : ℝ → Matrix (Fin d) (Fin d) ℂ), ContDiffOn ℝ ∞ H D → (∀ x ∈ D, ‖adL (H x)‖ ≤ w) →
      ∀ s ∈ D, (∀ j, 1 ≤ j → j ≤ n + k → ‖iteratedDerivWithin j H D s‖ ≤ b) →
        ‖iteratedDerivWithin k (PhiOn D H n) D s‖ ≤ C := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k w b hw hb0
    cases n with
    | zero =>
      refine ⟨0, le_rfl, fun d _ D _ H _ _ s _ _ ↦ ?_⟩
      have e : PhiOn D H 0 = fun _ ↦ 0 := funext fun x ↦ PhiOn_zero D H x
      rw [e, iteratedDerivWithin_const]
      simp
    | succ n =>
      -- the constants of the lower orders, for all derivative orders that enter the jet
      have hC : ∀ l j, ∃ C : ℝ, 0 ≤ C ∧ (l < n + 1 → ∀ (d : ℕ) [NeZero d] (D : Set ℝ),
          UniqueDiffOn ℝ D → ∀ (H : ℝ → Matrix (Fin d) (Fin d) ℂ), ContDiffOn ℝ ∞ H D →
          (∀ x ∈ D, ‖adL (H x)‖ ≤ w) → ∀ s ∈ D,
          (∀ i, 1 ≤ i → i ≤ l + j → ‖iteratedDerivWithin i H D s‖ ≤ b) →
          ‖iteratedDerivWithin j (PhiOn D H l) D s‖ ≤ C) := by
        intro l j
        by_cases hl : l < n + 1
        · obtain ⟨C, hC0, hC⟩ := ih l hl j w b hw hb0
          exact ⟨C, hC0, fun _ ↦ hC⟩
        · exact ⟨0, le_rfl, fun h ↦ absurd h hl⟩
      choose Cl hCl0 hCl using hC
      -- the common bound of the jet
      set B : ℝ := b + ∑ l ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + k + 2), Cl l j with hBdef
      have hbB : b ≤ B := by
        rw [hBdef]
        have : 0 ≤ ∑ l ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + k + 2), Cl l j :=
          Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun j _ ↦ hCl0 l j
        linarith
      have hB0 : 0 ≤ B := hb0.trans hbB
      have hClB : ∀ l j, l < n + 1 → j < n + k + 2 → Cl l j ≤ B := by
        intro l j hl hj
        rw [hBdef]
        have h1 : Cl l j ≤ ∑ j ∈ Finset.range (n + k + 2), Cl l j :=
          Finset.single_le_sum (f := fun j ↦ Cl l j) (fun j _ ↦ hCl0 l j) (Finset.mem_range.mpr hj)
        have h2 : (∑ j ∈ Finset.range (n + k + 2), Cl l j) ≤
            ∑ l ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + k + 2), Cl l j :=
          Finset.single_le_sum (f := fun l ↦ ∑ j ∈ Finset.range (n + k + 2), Cl l j)
            (fun l _ ↦ Finset.sum_nonneg fun j _ ↦ hCl0 l j) (Finset.mem_range.mpr hl)
        linarith
      -- a negative width is vacuous (`‖ad_X‖ ≥ 0`)
      rcases lt_or_ge w 0 with hwneg | hw0
      · refine ⟨0, le_rfl, fun d _ D _ H _ hwD s hs _ ↦ ?_⟩
        exact absurd ((ContinuousLinearMap.opNorm_nonneg _).trans (hwD s hs)) (not_le.mpr hwneg)
      refine ⟨k.factorial * (∑ i ∈ Finset.range (k + 1), corrBound w B (n + 1) i) * (1 + B) ^ k,
        ?_, ?_⟩
      · have : 0 ≤ ∑ i ∈ Finset.range (k + 1), corrBound w B (n + 1) i :=
          Finset.sum_nonneg fun i _ ↦ corrBound_nonneg hw0 hw hB0 (n + 1) i
        positivity
      · intro d _ D hD H hH hwD s hs hbH
        -- the lower corrections are bounded by `B` at `s`
        have hΦsm : ∀ l, ContDiffOn ℝ ∞ (truncPhiOn D H (n + 1) l) D := fun l ↦ by
          unfold truncPhiOn
          split_ifs with h
          · exact contDiffOn_PhiOn_of_isUnit hD H
              (fun x hx ↦ isUnit_cellAvgL_of_norm_adL ((hwD x hx).trans_lt hw)) hH l
          · exact contDiffOn_const
        have hjet : ∀ i, 1 ≤ i → i ≤ k →
            ‖iteratedFDerivWithin ℝ i
              (fun x ↦ (H x, jetOn D H (truncPhiOn D H (n + 1)) (n + 2) x)) D s‖ ≤ (1 + B) ^ i := by
          intro i hi1 hik
          refine (norm_iteratedFDerivWithin_jet_le hD hH hΦsm (N := n + 2) (by omega) hs hi1 hB0
            (fun j hj1 hj ↦ (hbH j hj1 (by omega)).trans hbB) (fun l j hl hlj ↦ ?_)).trans ?_
          · unfold truncPhiOn
            split_ifs with hln
            · refine (hCl l j hln d D hD H hH hwD s hs fun i' hi'1 hi' ↦ hbH i' hi'1 (by omega)).trans
                (hClB l j hln (by omega))
            · show ‖iteratedDerivWithin j (fun _ ↦ (0 : Matrix (Fin d) (Fin d) ℂ)) D s‖ ≤ B
              rw [iteratedDerivWithin_const]
              simpa using hB0
          · calc B ≤ 1 + B := by linarith
              _ ≤ (1 + B) ^ i := le_self_pow₀ (by linarith) (by omega)
        have hR : ‖zeroHead (jetOn D H (truncPhiOn D H (n + 1)) (n + 2) s)‖ ≤ B := by
          refine norm_zeroHead_jetOn_le H _ (n + 2) s hB0
            (fun j hj1 hj ↦ (hbH j hj1 (by omega)).trans hbB) fun l j hl1 hlj ↦ ?_
          unfold truncPhiOn
          split_ifs with hln
          · exact (hCl l j hln d D hD H hH hwD s hs fun i' hi'1 hi' ↦ hbH i' hi'1 (by omega)).trans
              (hClB l j hln (by omega))
          · show ‖iteratedDerivWithin j (fun _ ↦ (0 : Matrix (Fin d) (Fin d) ℂ)) D s‖ ≤ B
            rw [iteratedDerivWithin_const]
            simpa using hB0
        refine (norm_iteratedDerivWithin_PhiOn_succ_le hD H hH hw hwD n k hs hjet).trans ?_
        gcongr with i _
        exact corrBound_mono hw0 hw (norm_nonneg _) hR (n + 1) i

end RoundedClocksExt
