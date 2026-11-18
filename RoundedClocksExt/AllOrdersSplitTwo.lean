/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersRates

/-!
# Theorem `split` of resonance.tex, second display: lowering the order on a set of cells

`Ucell` (order `K_j` on cell `j`) and `U_K` (order `K` everywhere) have generators that differ on cell `j`
by `∑_{n=K_j+1}^{K} T^{-n} Φ_n(t/T)`. Duhamel's bound (the earlier paper's equation (2.3), cited as
`UnitaryProducts.Paper.duhamel`) on each unit-time cell and telescoping give
`‖Ucell(T-½ ← ½) - U_K(T-½ ← ½)‖ ≤ ∑_j ∑_{n=K_j+1}^{K} T^{-n} ‖Φ_n‖_{I_j}` (`split_compare_orders`);
with the first display (`thm_split_evol`) this is the second display in sum form (`thm_split_second`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- Cell propagators of an evolution are contractions. -/
theorem norm_cellOf_le_one {G U : ℝ → 𝕄} {T : ℝ} (hU : IsEvolution G U 0 T) {j : ℕ}
    (hj : (j : ℝ) + 3 / 2 ≤ T) : ‖cellOf U j (1 / 2)‖ ≤ 1 := by
  refine UnitaryProducts.norm_le_one_of_star_mul_self ?_
  have h1 := hU.2.2.1 ((j : ℝ) + 1 + 1 / 2) ⟨by positivity, by linarith⟩
  have h2 := IsEvolution.mul_star hU ((j : ℝ) + 1 / 2) ⟨by positivity, by linarith⟩
  rw [cellOf, StarMul.star_mul, star_star]
  calc U ((j : ℝ) + 1 / 2) * star (U ((j : ℝ) + 1 + 1 / 2)) *
        (U ((j : ℝ) + 1 + 1 / 2) * star (U ((j : ℝ) + 1 / 2)))
      = U ((j : ℝ) + 1 / 2) * (star (U ((j : ℝ) + 1 + 1 / 2)) * U ((j : ℝ) + 1 + 1 / 2)) *
          star (U ((j : ℝ) + 1 / 2)) := by simp only [mul_assoc]
    _ = 1 := by rw [h1, mul_one, h2]

/-- **Duhamel on one cell** (cited: the earlier paper's equation (2.3)). Two evolutions whose
generators agree on cell `j` with continuous `G₁`, `G₂` have cell propagators at distance at most
`∫_0^1 ‖G₁ - G₂‖`. -/
theorem cellOf_sub_le_integral {Gc GK U V G1 G2 : ℝ → 𝕄} {T : ℝ} (hU : IsEvolution Gc U 0 T)
    (hV : IsEvolution GK V 0 T) {j : ℕ} (hj : (j : ℝ) + 3 / 2 ≤ T)
    (h1 : ∀ t ∈ Ico ((j : ℝ) + 1 / 2) ((j : ℝ) + 3 / 2), G1 t = Gc t)
    (h2 : ∀ t ∈ Ico ((j : ℝ) + 1 / 2) ((j : ℝ) + 3 / 2), G2 t = GK t)
    (hc1 : ContinuousOn G1 (Icc ((j : ℝ) + 1 / 2) ((j : ℝ) + 3 / 2)))
    (hc2 : ContinuousOn G2 (Icc ((j : ℝ) + 1 / 2) ((j : ℝ) + 3 / 2))) :
    ‖cellOf U j (1 / 2) - cellOf V j (1 / 2)‖ ≤
      ∫ t in (0 : ℝ)..1, ‖G1 ((j : ℝ) + 1 / 2 + t) - G2 ((j : ℝ) + 1 / 2 + t)‖ := by
  have e : (j : ℝ) + 3 / 2 - ((j : ℝ) + 1 / 2) = 1 := by ring
  have hU' := isEvolution_shift hU (by positivity) (by linarith) hj h1
  have hV' := isEvolution_shift hV (by positivity) (by linarith) hj h2
  rw [e] at hU' hV'
  have hmaps : MapsTo (fun t : ℝ ↦ (j : ℝ) + 1 / 2 + t) (Icc 0 1)
      (Icc ((j : ℝ) + 1 / 2) ((j : ℝ) + 3 / 2)) := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hr1 := UnitaryProducts.Prose.regulated_of_continuousOn
    (hc1.comp (continuous_const.add continuous_id).continuousOn hmaps)
  have hr2 := UnitaryProducts.Prose.regulated_of_continuousOn
    (hc2.comp (continuous_const.add continuous_id).continuousOn hmaps)
  have h := UnitaryProducts.Paper.duhamel zero_le_one hr1 hr2 hU' hV'
  have ec : ∀ W : ℝ → 𝕄, cellOf W j (1 / 2) = W ((j : ℝ) + 1 / 2 + 1) * star (W ((j : ℝ) + 1 / 2)) := by
    intro W
    simp only [cellOf]
    congr 2
    ring
  rw [ec U, ec V]
  exact h

/-- **Telescoping the cells:** per-cell distances `β_j` bound the distance of the half-step
propagators `U(T-½ ← ½)`. -/
theorem halfstep_sub_le_of_cells {Gc GK U V : ℝ → 𝕄} {T : ℕ} (hT : 2 ≤ T)
    (hU : IsEvolution Gc U 0 T) (hV : IsEvolution GK V 0 T) (β : Fin (T - 1) → ℝ)
    (hβ : ∀ j : Fin (T - 1), ‖cellOf U j (1 / 2) - cellOf V j (1 / 2)‖ ≤ β j) :
    ‖U ((T : ℝ) - 1 / 2) * star (U (1 / 2)) - V ((T : ℝ) - 1 / 2) * star (V (1 / 2))‖ ≤
      ∑ j, β j := by
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hcellT : ∀ j : Fin (T - 1), ((j : ℕ) : ℝ) + 3 / 2 ≤ T := by
    intro j
    have h2 : ((j : ℕ) : ℝ) + 1 ≤ ((T - 1 : ℕ) : ℝ) := by exact_mod_cast j.isLt
    rw [Nat.cast_sub (by omega), Nat.cast_one] at h2
    linarith
  have h := orderedProd_sub_le_sum (T - 1) _ _ (fun j ↦ norm_cellOf_le_one hU (hcellT j))
    (fun j ↦ norm_cellOf_le_one hV (hcellT j)) β hβ
  have hm : ((T - 1 : ℕ) : ℝ) + 1 / 2 ≤ T := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
  rw [orderedProd_cellOf hU (T - 1) hm, orderedProd_cellOf hV (T - 1) hm, Nat.cast_sub (by omega),
    Nat.cast_one, show (T : ℝ) - 1 + 1 / 2 = T - 1 / 2 by ring] at h
  exact h

/-- Lowering the order from `K` to `K' ≤ K` removes `∑_{n=K'+1}^{K} ε^n Φ_n`. -/
theorem norm_corrGen_sub_le (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) {K' K : ℕ} (hK : K' ≤ K) {ε : ℝ}
    (hε : 0 ≤ ε) (t : ℝ) :
    ‖corrGen H Φ K' ε t - corrGen H Φ K ε t‖ ≤ ∑ n ∈ Finset.Ioc K' K, ε ^ n * ‖Φ n t‖ := by
  have hI : ∀ m, Finset.Icc 1 m = Finset.Ioc 0 m := fun m ↦ by ext; simp; omega
  have hsplit : ∑ n ∈ Finset.Icc 1 K, ε ^ n • Φ n t =
      ∑ n ∈ Finset.Icc 1 K', ε ^ n • Φ n t + ∑ n ∈ Finset.Ioc K' K, ε ^ n • Φ n t := by
    rw [hI, hI, Finset.sum_Ioc_consecutive _ (Nat.zero_le K') hK]
  unfold corrGen
  rw [hsplit, show H t + ∑ n ∈ Finset.Icc 1 K', ε ^ n • Φ n t -
      (H t + (∑ n ∈ Finset.Icc 1 K', ε ^ n • Φ n t + ∑ n ∈ Finset.Ioc K' K, ε ^ n • Φ n t)) =
      -∑ n ∈ Finset.Ioc K' K, ε ^ n • Φ n t by abel, norm_neg]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hε n)]

/-- **Theorem `split`, the comparison in the second display.** `U` has order `K_j ≤ K` on cell `j`,
`V` order `K` on every cell (corrections `Φ j` on cell `j`, bounded by `B j n` on `I_j`). Then
`‖U(T-½ ← ½) - V(T-½ ← ½)‖ ≤ ∑_j ∑_{n=K_j+1}^{K} T^{-n} B_{j,n}`; on cells with `K_j = K` the term is `0`,
and on the cells of `I` (where `K_j = K'`) it is the term `|I| ∑_{n=K'+1}^{K} T^{1-n}‖Φ_n‖_I` of resonance.tex. -/
theorem split_compare_orders {T : ℕ} (hT : 2 ≤ T) (K : ℕ) (Kj : Fin (T - 1) → ℕ)
    (hKj : ∀ j, Kj j ≤ K) (F : Fin (T - 1) → ℝ → 𝕄) (Φ : Fin (T - 1) → ℕ → ℝ → 𝕄)
    (B : Fin (T - 1) → ℕ → ℝ)
    (hFc : ∀ j, ContinuousOn (F j) (cellInt T j))
    (hΦc : ∀ j n, 1 ≤ n → n ≤ K → ContinuousOn (Φ j n) (cellInt T j))
    (hB : ∀ j n, Kj j < n → n ≤ K → ∀ s ∈ cellInt T j, ‖Φ j n s‖ ≤ B j n)
    {Gc GK U V : ℝ → 𝕄}
    (hGc : ∀ j : Fin (T - 1), ∀ t ∈ Ico (((j : ℕ) : ℝ) + 1 / 2) (((j : ℕ) : ℝ) + 3 / 2),
      Gc t = corrGen (F j) (Φ j) (Kj j) (1 / T) (t / T))
    (hGK : ∀ j : Fin (T - 1), ∀ t ∈ Ico (((j : ℕ) : ℝ) + 1 / 2) (((j : ℕ) : ℝ) + 3 / 2),
      GK t = corrGen (F j) (Φ j) K (1 / T) (t / T))
    (hU : IsEvolution Gc U 0 T) (hV : IsEvolution GK V 0 T) :
    ‖U ((T : ℝ) - 1 / 2) * star (U (1 / 2)) - V ((T : ℝ) - 1 / 2) * star (V (1 / 2))‖ ≤
      ∑ j, ∑ n ∈ Finset.Ioc (Kj j) K, (1 / (T : ℝ)) ^ n * B j n := by
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by linarith
  have hε0 : (0 : ℝ) ≤ 1 / T := by positivity
  have hcellT : ∀ j : Fin (T - 1), ((j : ℕ) : ℝ) + 3 / 2 ≤ T := by
    intro j
    have h2 : ((j : ℕ) : ℝ) + 1 ≤ ((T - 1 : ℕ) : ℝ) := by exact_mod_cast j.isLt
    rw [Nat.cast_sub (by omega), Nat.cast_one] at h2
    linarith
  have hmaps : ∀ j : Fin (T - 1), MapsTo (fun t : ℝ ↦ t / T)
      (Icc (((j : ℕ) : ℝ) + 1 / 2) (((j : ℕ) : ℝ) + 3 / 2)) (cellInt T j) :=
    fun j t ht ↦ mem_cellInt_of_mem hTpos ht
  have hcont : ∀ j : Fin (T - 1), ∀ m, m ≤ K → ContinuousOn
      (fun t ↦ corrGen (F j) (Φ j) m (1 / T) (t / T))
      (Icc (((j : ℕ) : ℝ) + 1 / 2) (((j : ℕ) : ℝ) + 3 / 2)) := by
    intro j m hm
    refine ContinuousOn.comp (g := corrGen (F j) (Φ j) m (1 / T)) ?_
      (continuous_id.div_const _).continuousOn (hmaps j)
    unfold corrGen
    exact (hFc j).add (continuousOn_finset_sum _ fun n hn ↦
      continuousOn_const.smul (hΦc j n (Finset.mem_Icc.mp hn).1
        ((Finset.mem_Icc.mp hn).2.trans hm)))
  refine halfstep_sub_le_of_cells hT hU hV _ fun j ↦ ?_
  refine (cellOf_sub_le_integral hU hV (hcellT j) (fun t ht ↦ (hGc j t ht).symm)
    (fun t ht ↦ (hGK j t ht).symm) (hcont j _ (hKj j))
    (hcont j K le_rfl)).trans ?_
  calc ∫ t in (0 : ℝ)..1, ‖corrGen (F j) (Φ j) (Kj j) (1 / T) ((((j : ℕ) : ℝ) + 1 / 2 + t) / T) -
        corrGen (F j) (Φ j) K (1 / T) ((((j : ℕ) : ℝ) + 1 / 2 + t) / T)‖
      ≤ ∫ _ in (0 : ℝ)..1, ∑ n ∈ Finset.Ioc (Kj j) K, (1 / (T : ℝ)) ^ n * B j n := by
        refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const
          fun t ht ↦ ?_
        · refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
          have hm : MapsTo (fun t : ℝ ↦ ((j : ℕ) : ℝ) + 1 / 2 + t) (Icc 0 1)
              (Icc (((j : ℕ) : ℝ) + 1 / 2) (((j : ℕ) : ℝ) + 3 / 2)) := fun t ht ↦
            ⟨by linarith [ht.1], by linarith [ht.2]⟩
          exact (((hcont j _ (hKj j)).sub (hcont j K le_rfl)).comp
            (continuous_const.add continuous_id).continuousOn hm).norm
        · refine (norm_corrGen_sub_le (F j) (Φ j) (hKj j) hε0 _).trans
            (Finset.sum_le_sum fun n hn ↦ ?_)
          obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp hn
          exact mul_le_mul_of_nonneg_left (hB j n hn1 hn2 _
            (hmaps j ⟨by linarith [ht.1], by linarith [ht.2]⟩)) (pow_nonneg hε0 n)
    _ = ∑ n ∈ Finset.Ioc (Kj j) K, (1 / (T : ℝ)) ^ n * B j n := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]

/-- **Theorem `split`, second display (sum form).** The product against `V` (order `K` everywhere) is
within the first-display bound `R` for `U` (`thm_split_evol`) plus the order-lowering cost. -/
theorem thm_split_second (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    {T : ℕ} (U V : ℝ → 𝕄) (R S : ℝ)
    (hR : ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) -
        evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U (1 / 2))) * evol (H 0) (1 / 2)‖ ≤ R)
    (hS : ‖U ((T : ℝ) - 1 / 2) * star (U (1 / 2)) - V ((T : ℝ) - 1 / 2) * star (V (1 / 2))‖ ≤ S) :
    ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) -
        evol (H 1) (1 / 2) * (V ((T : ℝ) - 1 / 2) * star (V (1 / 2))) * evol (H 0) (1 / 2)‖ ≤
      R + S := by
  have h1 := norm_evol_le (hH 1 ⟨zero_le_one, le_rfl⟩) (1 / 2)
  have h0 := norm_evol_le (hH 0 ⟨le_rfl, zero_le_one⟩) (1 / 2)
  set E1 := evol (H 1) (1 / 2)
  set E0 := evol (H 0) (1 / 2)
  set X := U ((T : ℝ) - 1 / 2) * star (U (1 / 2))
  set Y := V ((T : ℝ) - 1 / 2) * star (V (1 / 2))
  have hS0 : 0 ≤ S := (norm_nonneg _).trans hS
  have hXY : ‖E1 * X * E0 - E1 * Y * E0‖ ≤ S := by
    rw [← sub_mul, ← mul_sub]
    calc ‖E1 * (X - Y) * E0‖ ≤ ‖E1‖ * ‖X - Y‖ * ‖E0‖ := by
          refine (norm_mul_le _ _).trans ?_
          exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ 1 * S * 1 := by gcongr
      _ = S := by ring
  calc _ ≤ ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) - E1 * X * E0‖ +
        ‖E1 * X * E0 - E1 * Y * E0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ R + S := add_le_add hR hXY

end RoundedClocksExt
