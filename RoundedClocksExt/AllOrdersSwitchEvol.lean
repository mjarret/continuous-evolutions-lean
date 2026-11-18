/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersNoHyp

/-!
# Proposition `switch` and Corollary `nohyp` for the evolution of the piecewise generator

resonance.tex compares the rounded clock with `Ucell`, the evolution of the piecewise generator
`Hcell(t) = (F_j)_K(t/T)` on `[j - 1/2, j + 1/2)`. The generator jumps at the cell boundaries, so the
library's evolutions (`IsEvolution`, equation off a countable set) are the right notion.

* `isEvolution_shift`: restricting an evolution to `[α, β]` and restarting it at `α` gives an
  evolution of the shifted generator; the generator may be changed at the right end point.
* `cellOf_hasDerivAt_local`: if the generator agrees on `[j + 1/2, j + 3/2)` with a continuous
  Hermitian `G'`, the cell propagator solves `P' = -i G'(j + 1 + τ) P` in the open cell.
* `halfstep_of_orderedProd_le`: a bound on `‖∏ e^{-iH(j/T)} - X‖` is a bound on
  `‖V(T) - e^{-iH(1)/2} X e^{-iH(0)/2}‖` (rounded-clock end factors).
* `prop_switch_evol`: **Proposition `switch`** as displayed in the .tex:
  `‖V(T) - e^{-iH(1)/2} Ucell(T-1/2 ← 1/2) e^{-iH(0)/2}‖ ≤ T^{-K-1} Σ_j C_K(w_j, b_j)`.
* `cor_nohyp_evol`: **Corollary `nohyp`** as displayed: `≤ T^{-K} C_K(2π - π/d, b)`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- Restriction of an evolution to `[α, β]`, restarted at `α`. The generator may be replaced by any
`G'` that agrees with it on `[α, β)`. -/
theorem isEvolution_shift {G G' U : ℝ → 𝕄} {T α β : ℝ} (hU : IsEvolution G U 0 T) (hα : 0 ≤ α)
    (hαβ : α ≤ β) (hβ : β ≤ T) (hGG' : ∀ t ∈ Ico α β, G' t = G t) :
    IsEvolution (fun t ↦ G' (α + t)) (fun t ↦ U (α + t) * star (U α)) 0 (β - α) := by
  have hUs := IsEvolution.mul_star hU
  obtain ⟨hc, -, hu, S, hS, hd⟩ := hU
  have hmaps : MapsTo (fun t : ℝ ↦ α + t) (Icc 0 (β - α)) (Icc 0 T) := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hαI : α ∈ Icc (0 : ℝ) T := ⟨hα, hαβ.trans hβ⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hc.comp (continuous_const.add continuous_id).continuousOn hmaps).mul continuousOn_const
  · simp only [add_zero]
    exact hUs α hαI
  · intro t ht
    have h1 := hu (α + t) (hmaps ht)
    have h2 := hUs α hαI
    rw [StarMul.star_mul, star_star]
    calc U α * star (U (α + t)) * (U (α + t) * star (U α))
        = U α * (star (U (α + t)) * U (α + t)) * star (U α) := by simp only [mul_assoc]
      _ = 1 := by rw [h1, mul_one, h2]
  · refine ⟨(fun t ↦ α + t) ⁻¹' S ∪ {β - α}, (hS.preimage (add_right_injective α)).union
      (countable_singleton _), fun t ht htS ↦ ?_⟩
    simp only [mem_union, mem_preimage, mem_singleton_iff, not_or] at htS
    have hlt : t < β - α := lt_of_le_of_ne ht.2 htS.2
    have h := hd (α + t) (hmaps ht) htS.1
    have hshift : HasDerivWithinAt (fun t : ℝ ↦ α + t) 1 (Icc 0 (β - α)) t :=
      ((hasDerivAt_id t).const_add α).hasDerivWithinAt
    have h2 := (h.scomp t hshift hmaps).mul_const (star (U α))
    simp only [Function.comp_def, one_smul] at h2
    convert h2 using 1
    dsimp only
    rw [hGG' (α + t) ⟨by linarith [ht.1], by linarith⟩, smul_mul_assoc, mul_assoc]

/-- The cell propagator solves the equation of a continuous Hermitian `G'` that agrees with the
generator on the half-open cell `[j + 1/2, j + 3/2)`. -/
theorem cellOf_hasDerivAt_local {G G' U : ℝ → 𝕄} {T : ℝ} (hU : IsEvolution G U 0 T) {j : ℕ}
    (hj : (j : ℝ) + 3 / 2 ≤ T) (hGG' : ∀ t ∈ Ico ((j : ℝ) + 1 / 2) ((j : ℝ) + 3 / 2), G' t = G t)
    (hG' : ∀ t ∈ Icc ((j : ℝ) + 1 / 2) ((j : ℝ) + 3 / 2), (G' t).IsHermitian)
    (hG'c : ContinuousOn G' (Icc ((j : ℝ) + 1 / 2) ((j : ℝ) + 3 / 2))) :
    ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt (cellOf U j) (-I • (G' ((j : ℝ) + 1 + τ) * cellOf U j τ)) τ := by
  intro τ hτ
  set α : ℝ := (j : ℝ) + 1 / 2 with hα
  have hV := isEvolution_shift hU (by positivity) (by linarith) hj hGG'
  have hlen : (j : ℝ) + 3 / 2 - α = 1 := by rw [hα]; ring
  rw [hlen] at hV
  have hmaps : MapsTo (fun t : ℝ ↦ α + t) (Icc 0 1) (Icc ((j : ℝ) + 1 / 2) ((j : ℝ) + 3 / 2)) :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h := hasDerivAt_of_isEvolution one_pos (fun t ht ↦ hG' _ (hmaps ht))
    (hG'c.comp (continuous_const.add continuous_id).continuousOn hmaps) hV (τ + 1 / 2)
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have h2 := h.comp_add_const τ (1 / 2)
  have e : ∀ σ : ℝ, α + (σ + 1 / 2) = (j : ℝ) + 1 + σ := fun σ ↦ by rw [hα]; ring
  have hfun : (fun σ ↦ U (α + (σ + 1 / 2)) * star (U α)) = cellOf U j := by
    funext σ
    rw [e, cellOf]
  simp only [e] at h2
  have hfun' : (fun σ ↦ U ((j : ℝ) + 1 + σ) * star (U α)) = cellOf U j := by
    funext σ; rw [cellOf]
  rw [hfun'] at h2
  exact h2

theorem mem_cellInt_of_mem {T : ℝ} (hT : 0 < T) {j : ℕ} {t : ℝ}
    (ht : t ∈ Icc ((j : ℝ) + 1 / 2) ((j : ℝ) + 3 / 2)) :
    t / T ∈ Icc (((j + 1 : ℕ) : ℝ) / T - 1 / (2 * T)) (((j + 1 : ℕ) : ℝ) / T + 1 / (2 * T)) := by
  push_cast
  have e1 : ((j : ℝ) + 1) / T - 1 / (2 * T) = ((j : ℝ) + 1 / 2) / T := by field_simp; ring
  have e2 : ((j : ℝ) + 1) / T + 1 / (2 * T) = ((j : ℝ) + 3 / 2) / T := by field_simp; ring
  rw [e1, e2]
  exact ⟨div_le_div_of_nonneg_right ht.1 hT.le, div_le_div_of_nonneg_right ht.2 hT.le⟩

/-- The rounded-clock end factors: a bound on `‖∏_{j=1}^{T-1} e^{-iH(j/T)} - X‖` bounds
`‖V(T) - e^{-iH(1)/2} X e^{-iH(0)/2}‖`. -/
theorem halfstep_of_orderedProd_le (H : ℝ → 𝕄) (hH0 : (H 0).IsHermitian)
    (hH1 : (H 1).IsHermitian) {T : ℕ} (hT : 1 ≤ T) (X : 𝕄) {c : ℝ}
    (h : ‖orderedProd (T - 1) (fun j ↦ evol (H (cellSample T j)) 1) - X‖ ≤ c) :
    ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) -
        evol (H 1) (1 / 2) * X * evol (H 0) (1 / 2)‖ ≤ c := by
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  rw [unitProduct_eq_orderedProd]
  have e0 : evol (H 0) 1 * evol (H 0) (-(1 / 2)) = evol (H 0) (1 / 2) := by
    rw [← evol_add]; norm_num
  have hexpr : evol (H 1) (1 / 2) *
        (orderedProd T' (fun j ↦ evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / (T' + 1 : ℕ))) 1) *
          evol (H 0) 1) * evol (H 0) (-(1 / 2)) - evol (H 1) (1 / 2) * X * evol (H 0) (1 / 2) =
      evol (H 1) (1 / 2) *
        (orderedProd T' (fun j ↦ evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / (T' + 1 : ℕ))) 1) - X) *
          evol (H 0) (1 / 2) := by
    rw [mul_sub, sub_mul]
    congr 1
    simp only [mul_assoc, e0]
  rw [hexpr, norm_evol_mul_mul_evol hH1 hH0]
  exact h

/-- **Proposition `switch` of resonance.tex.** For each cell `I_j` let `F_j` be a fold of `H` at the
sample (`H(s_j) = F_j(s_j) + 2πQ_j`, `[F_j, Q_j] = 0`, `e^{2πiQ_j} = 1`), `C^{K+1}` and Hermitian of
width `≤ w_j < 2π` on `I_j` with `‖F_j^{(m)}‖ ≤ b_j` there. Let `Ucell` be an evolution of the
piecewise generator `Hcell(t) = (F_j)_K(t/T)` on `[j + 1/2, j + 3/2)` (corrections built from `F_j`
on `I_j`). Then
`‖V(T) - e^{-iH(1)/2} Ucell(T-1/2) Ucell(1/2)⁻¹ e^{-iH(0)/2}‖ ≤ T^{-K-1} Σ_j C_K(w_j, b_j)`. -/
theorem prop_switch_evol [NeZero d] (K : ℕ) (H : ℝ → 𝕄) (hH0 : (H 0).IsHermitian)
    (hH1 : (H 1).IsHermitian) (T : ℕ) (hT : 2 ≤ T)
    (F Q : Fin (T - 1) → ℝ → 𝕄) (w b : Fin (T - 1) → ℝ)
    (hw : ∀ j, w j < 2 * π) (hw0 : ∀ j, 0 ≤ w j) (hb0 : ∀ j, 0 ≤ b j)
    (hF : ∀ j : Fin (T - 1), ∀ s ∈ cellInt T j, (F j s).IsHermitian)
    (hwidth : ∀ (j : Fin (T - 1)) s (hs : s ∈ cellInt T j) p q,
      |(hF j s hs).eigenvalues p - (hF j s hs).eigenvalues q| ≤ w j)
    (hsm : ∀ j : Fin (T - 1), ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) (F j) (cellInt T j))
    (hb : ∀ j : Fin (T - 1), ∀ m, 1 ≤ m → m ≤ K + 1 → ∀ y ∈ cellInt T j,
      ‖iteratedDerivWithin m (F j) (cellInt T j) y‖ ≤ b j)
    (hfold : ∀ j : Fin (T - 1), H (cellSample T j) =
      F j (cellSample T j) + ((2 * π : ℝ) : ℂ) • Q j (cellSample T j))
    (hFQ : ∀ j : Fin (T - 1), Commute (F j (cellSample T j)) (Q j (cellSample T j)))
    (hQ : ∀ j : Fin (T - 1), NormedSpace.exp ((2 * π * I : ℂ) • Q j (cellSample T j)) = 1)
    (Hc U : ℝ → 𝕄)
    (hHc : ∀ j : Fin (T - 1), ∀ t ∈ Ico (((j : ℕ) : ℝ) + 1 / 2) (((j : ℕ) : ℝ) + 3 / 2),
      Hc t = corrGen (F j) (PhiOn (cellInt T j) (F j)) K (1 / T) (t / T))
    (hU : IsEvolution Hc U 0 T) :
    ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) -
        evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U (1 / 2))) * evol (H 0) (1 / 2)‖ ≤
      (1 / (T : ℝ)) ^ (K + 1) * ∑ j, locConst K (w j) (b j) := by
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by linarith
  have hcellT : ∀ j : Fin (T - 1), ((j : ℕ) : ℝ) + 3 / 2 ≤ T := by
    intro j
    have h2 : ((j : ℕ) : ℝ) + 1 ≤ ((T - 1 : ℕ) : ℝ) := by exact_mod_cast j.isLt
    rw [Nat.cast_sub (by omega), Nat.cast_one] at h2
    linarith
  have hP : ∀ j : Fin (T - 1), ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt (cellOf U j)
      (-I • (corrGen (F j) (PhiOn (cellInt T j) (F j)) K (1 / T)
        (cellSample T j + (1 / T) * τ) * cellOf U j τ)) τ := by
    intro j τ hτ
    have hh : (0 : ℝ) < 1 / (2 * T) := by positivity
    have hlh : cellSample T j - 1 / (2 * T) < cellSample T j + 1 / (2 * T) := by linarith
    set G' : ℝ → 𝕄 := fun t ↦ corrGen (F j) (PhiOn (cellInt T j) (F j)) K (1 / T) (t / T)
      with hG'
    have hmaps : MapsTo (fun t : ℝ ↦ t / T) (Icc (((j : ℕ) : ℝ) + 1 / 2) (((j : ℕ) : ℝ) + 3 / 2))
        (cellInt T j) := fun t ht ↦ mem_cellInt_of_mem hTpos ht
    have hG'h : ∀ t ∈ Icc (((j : ℕ) : ℝ) + 1 / 2) (((j : ℕ) : ℝ) + 3 / 2), (G' t).IsHermitian :=
      fun t ht ↦ corrGen_isHermitian_on (hF j)
        (fun l x hx ↦ PhiOn_isHermitian (F j) (hF j) (hw j) (hwidth j) l x hx) K (1 / T) (hmaps ht)
    have hG'c : ContinuousOn G' (Icc (((j : ℕ) : ℝ) + 1 / 2) (((j : ℕ) : ℝ) + 3 / 2)) :=
      (continuousOn_corrGen_finite (hsm j).continuousOn K
        (fun n hn ↦ (contDiffOn_PhiOn_Icc_finite_I hlh (F j) (hF j) (hw j) (hwidth j) K (hsm j)
          n hn).continuousOn) (1 / T)).comp (continuous_id.div_const _).continuousOn hmaps
    have h := cellOf_hasDerivAt_local hU (hcellT j) (G' := G') (fun t ht ↦ (hHc j t ht).symm)
      hG'h hG'c τ hτ
    convert h using 3
    simp only [hG', cellSample]
    congr 1
    push_cast
    field_simp
  have h := prop_switch K H T hT F Q w b hw hw0 hb0 hF hwidth hsm hb hfold hFQ hQ
    (fun j : Fin (T - 1) ↦ cellOf U j) (fun j ↦ continuousOn_cellOf hU (hcellT j))
    (fun j ↦ cellOf_start hU ⟨by positivity, by linarith [hcellT j]⟩) hP
  rw [orderedProd_cellOf hU (T - 1) (by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith), Nat.cast_sub (by omega),
    Nat.cast_one, norm_sub_rev, show (T : ℝ) - 1 + 1 / 2 = T - 1 / 2 by ring] at h
  exact halfstep_of_orderedProd_le H hH0 hH1 (by omega) _ h

/-- `T^{-K-1} Σ_{j < T-1} C ≤ T^{-K} C`. -/
theorem pow_mul_sum_const_le {T : ℕ} (hT : 1 ≤ T) (K : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    (1 / (T : ℝ)) ^ (K + 1) * ∑ _j : Fin (T - 1), C ≤ (1 / (T : ℝ)) ^ K * C := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub hT, Nat.cast_one]
  have hfac : ((T : ℝ) - 1) * (1 / T) ≤ 1 := by
    rw [← div_eq_mul_one_div, div_le_one hTpos]; linarith
  have hε0 : (0 : ℝ) ≤ 1 / T := by positivity
  calc (1 / (T : ℝ)) ^ (K + 1) * (((T : ℝ) - 1) * C)
      = (1 / (T : ℝ)) ^ K * C * (((T : ℝ) - 1) * (1 / T)) := by ring
    _ ≤ (1 / (T : ℝ)) ^ K * C * 1 :=
        mul_le_mul_of_nonneg_left hfac (mul_nonneg (pow_nonneg hε0 _) hC)
    _ = (1 / (T : ℝ)) ^ K * C := mul_one _

/-- **Corollary `nohyp` of resonance.tex**, as displayed: with per-cell folds `F_j` whose spectrum lies
in windows `[a_j, a_j + (2π - π/d)]` on the cells (these windows exist by `cor_nohyp_windows` when
`‖H'‖/T ≤ π/(2d)`), `C^{K+1}` with `‖F_j^{(m)}‖ ≤ b`, and `Ucell` an evolution of the piecewise
generator `(F_j)_K(t/T)`:
`‖V(T) - e^{-iH(1)/2} Ucell(T-1/2) Ucell(1/2)⁻¹ e^{-iH(0)/2}‖ ≤ T^{-K} C_K(2π - π/d, b)`. -/
theorem cor_nohyp_evol [NeZero d] (K : ℕ) (H : ℝ → 𝕄) (hH0 : (H 0).IsHermitian)
    (hH1 : (H 1).IsHermitian) (T : ℕ) (hT : 2 ≤ T)
    (F Q : Fin (T - 1) → ℝ → 𝕄) (a : Fin (T - 1) → ℝ) {b : ℝ} (hb0 : 0 ≤ b)
    (hF : ∀ j : Fin (T - 1), ∀ s ∈ cellInt T j, (F j s).IsHermitian)
    (hwin : ∀ (j : Fin (T - 1)) s (hs : s ∈ cellInt T j) p,
      (hF j s hs).eigenvalues p ∈ Icc (a j) (a j + (2 * π - π / d)))
    (hsm : ∀ j : Fin (T - 1), ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) (F j) (cellInt T j))
    (hb : ∀ j : Fin (T - 1), ∀ m, 1 ≤ m → m ≤ K + 1 → ∀ y ∈ cellInt T j,
      ‖iteratedDerivWithin m (F j) (cellInt T j) y‖ ≤ b)
    (hfold : ∀ j : Fin (T - 1), H (cellSample T j) =
      F j (cellSample T j) + ((2 * π : ℝ) : ℂ) • Q j (cellSample T j))
    (hFQ : ∀ j : Fin (T - 1), Commute (F j (cellSample T j)) (Q j (cellSample T j)))
    (hQ : ∀ j : Fin (T - 1), NormedSpace.exp ((2 * π * I : ℂ) • Q j (cellSample T j)) = 1)
    (Hc U : ℝ → 𝕄)
    (hHc : ∀ j : Fin (T - 1), ∀ t ∈ Ico (((j : ℕ) : ℝ) + 1 / 2) (((j : ℕ) : ℝ) + 3 / 2),
      Hc t = corrGen (F j) (PhiOn (cellInt T j) (F j)) K (1 / T) (t / T))
    (hU : IsEvolution Hc U 0 T) :
    ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) -
        evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U (1 / 2))) * evol (H 0) (1 / 2)‖ ≤
      (1 / (T : ℝ)) ^ K * locConst K (2 * π - π / d) b := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hw : 2 * π - π / d < 2 * π := by
    have : 0 < π / d := by positivity
    linarith
  have hw0 : 0 ≤ 2 * π - π / d := by
    have : π / d ≤ π := by
      rw [div_le_iff₀ hdpos]
      have : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
      nlinarith [Real.pi_pos]
    linarith [Real.pi_pos]
  have h := prop_switch_evol K H hH0 hH1 T hT F Q (fun _ ↦ 2 * π - π / d) (fun _ ↦ b)
    (fun _ ↦ hw) (fun _ ↦ hw0) (fun _ ↦ hb0) hF (fun j s hs p q ↦ by
      have hp := hwin j s hs p
      have hq := hwin j s hs q
      rw [abs_le]
      constructor <;> linarith [hp.1, hp.2, hq.1, hq.2])
    hsm hb hfold hFQ hQ Hc U hHc hU
  exact h.trans (pow_mul_sum_const_le (by omega) K (locConst_nonneg K _ b))

end RoundedClocksExt
