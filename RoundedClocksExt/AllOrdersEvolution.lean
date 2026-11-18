/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersGlobal
public import UnitaryProducts.Prose.ShiftedEvolution
public import UnitaryProducts.Evolution.RoundedClockEvolution

/-!
# All orders: the corrected evolution is the ordered product of the cell propagators

Theorem 1 of `analysis/higher-order/allorders.tex` in full (global hypotheses). The corrected
evolution `Ũ_K` of `t ↦ K̃_K(t/T)` on `[0, T]` (the library's `IsEvolution`) is cut into the `T - 1`
full cells `[j + 1/2, j + 3/2]`, `j = 0, …, T - 2`: the cell propagator is the cocycle
`P_j(τ) = Ũ_K(j + 1 + τ) Ũ_K(j + 1/2)⁻¹` (`cellOf`), which starts at `1`, is continuous, and solves
the Schrödinger equation of `τ ↦ K̃_K((j + 1 + τ)/T)` in the open cell (`cellOf_hasDerivAt`; for a
continuous generator an evolution solves its equation at **every** interior time,
`hasDerivAt_of_isEvolution`). The cocycle telescopes:
`Ũ_K(T - 1/2) Ũ_K(1/2)⁻¹ = ∏_j P_j(1/2)` (`orderedProd_cellOf`). With `global_of_cells` this is the
first inequality of Theorem 1 (`all_orders_global`), and the half-step form
`‖V(T) - F₁ Ũ_K(T) F₀‖ ≤ C_K / T^K` follows by conjugating with the two end factors
(`all_orders_global_halfstep`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## Evolutions of continuous generators solve the equation at every interior time -/

/-- An evolution of a continuous Hermitian generator on `[0, T]` solves `U' = -i G U` at every
time of `[0, T]` (within `[0, T]`), not only off a countable set: it coincides on `[0, T]` with the
library's regulated evolution, which does. -/
theorem hasDerivWithinAt_of_isEvolution {G U : ℝ → 𝕄} {T : ℝ} (hT : 0 < T)
    (hG : ∀ t ∈ Icc 0 T, (G t).IsHermitian) (hGc : ContinuousOn G (Icc 0 T))
    (hU : IsEvolution G U 0 T) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt U (-I • (G t * U t)) (Icc 0 T) t := by
  obtain ⟨U₀, -, huniq, hder, -⟩ := regulated_evolution hT hG (UnitaryProducts.Prose.regulated_of_continuousOn hGc)
  have hEq : EqOn U U₀ (Icc 0 T) := huniq U hU
  intro t ht
  have h := hder t ht (hGc t ht)
  rw [← hEq ht] at h
  exact h.congr hEq (hEq ht)

/-- Interior times: the derivative is an honest derivative. -/
theorem hasDerivAt_of_isEvolution {G U : ℝ → 𝕄} {T : ℝ} (hT : 0 < T)
    (hG : ∀ t ∈ Icc 0 T, (G t).IsHermitian) (hGc : ContinuousOn G (Icc 0 T))
    (hU : IsEvolution G U 0 T) :
    ∀ t ∈ Ioo 0 T, HasDerivAt U (-I • (G t * U t)) t := fun t ht ↦
  (hasDerivWithinAt_of_isEvolution hT hG hGc hU t (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

/-- `U(t) U(t)⋆ = 1` on `[a, b]` for an evolution (square matrices: `U⋆U = 1` implies `UU⋆ = 1`). -/
theorem IsEvolution.mul_star {G U : ℝ → 𝕄} {a b : ℝ} (hU : IsEvolution G U a b) :
    ∀ t ∈ Icc a b, U t * star (U t) = 1 := fun t ht ↦
  mul_eq_one_comm.mp (hU.2.2.1 t ht)

/-! ## The cell propagators of an evolution -/

/-- The cell propagator of the `j`-th full cell `[j + 1/2, j + 3/2]` of an evolution `U`:
`P_j(τ) = U(j + 1 + τ) U(j + 1/2)⁻¹`, `τ ∈ [-1/2, 1/2]`. -/
def cellOf (U : ℝ → 𝕄) (j : ℕ) (τ : ℝ) : 𝕄 := U ((j : ℝ) + 1 + τ) * star (U ((j : ℝ) + 1 / 2))

theorem cellOf_start {G U : ℝ → 𝕄} {T : ℝ} (hU : IsEvolution G U 0 T) {j : ℕ}
    (hj : (j : ℝ) + 1 / 2 ∈ Icc 0 T) : cellOf U j (-1 / 2) = 1 := by
  rw [cellOf, show (j : ℝ) + 1 + -1 / 2 = j + 1 / 2 by ring]
  exact IsEvolution.mul_star hU _ hj

theorem continuousOn_cellOf {G U : ℝ → 𝕄} {T : ℝ} (hU : IsEvolution G U 0 T) {j : ℕ}
    (hj : (j : ℝ) + 3 / 2 ≤ T) : ContinuousOn (cellOf U j) (Icc (-1 / 2 : ℝ) (1 / 2)) := by
  refine (hU.1.comp (continuous_const.add continuous_id).continuousOn ?_).mul continuousOn_const
  intro τ hτ
  simp only [Pi.add_apply, id]
  constructor <;> linarith [hτ.1, hτ.2]

/-- The cell propagator solves `P' = -i G(j + 1 + τ) P` in the open cell. -/
theorem cellOf_hasDerivAt {G U : ℝ → 𝕄} {T : ℝ} (hT : 0 < T)
    (hG : ∀ t ∈ Icc 0 T, (G t).IsHermitian) (hGc : ContinuousOn G (Icc 0 T))
    (hU : IsEvolution G U 0 T) {j : ℕ} (hj : (j : ℝ) + 3 / 2 ≤ T) :
    ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt (cellOf U j) (-I • (G ((j : ℝ) + 1 + τ) * cellOf U j τ)) τ := by
  intro τ hτ
  have hmem : (j : ℝ) + 1 + τ ∈ Ioo 0 T := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have h := hasDerivAt_of_isEvolution hT hG hGc hU _ hmem
  have h2 := (h.scomp τ ((hasDerivAt_id τ).const_add ((j : ℝ) + 1))).mul_const
    (star (U ((j : ℝ) + 1 / 2)))
  simp only [Function.comp_def, one_smul] at h2
  convert h2 using 1
  simp only [cellOf, smul_mul_assoc, mul_assoc]

/-- **The cocycle telescopes.** `U(m + 1/2) U(1/2)⁻¹ = P_{m-1}(1/2) ⋯ P_0(1/2)` for `m + 1/2 ≤ T`. -/
theorem orderedProd_cellOf {G U : ℝ → 𝕄} {T : ℝ} (hU : IsEvolution G U 0 T) :
    ∀ m : ℕ, (m : ℝ) + 1 / 2 ≤ T →
      orderedProd m (fun j : Fin m ↦ cellOf U j (1 / 2)) = U ((m : ℝ) + 1 / 2) * star (U (1 / 2)) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp only [orderedProd, Nat.cast_zero, zero_add]
    exact (IsEvolution.mul_star hU _ ⟨by norm_num, by linarith⟩).symm
  | succ m ih =>
    intro hm
    have hm' : (m : ℝ) + 1 / 2 ≤ T := by push_cast at hm; linarith
    simp only [orderedProd, Fin.val_castSucc, Fin.val_last]
    rw [ih hm', cellOf, show (m : ℝ) + 1 + 1 / 2 = ((m + 1 : ℕ) : ℝ) + 1 / 2 by push_cast; ring]
    have hunit : star (U ((m : ℝ) + 1 / 2)) * U ((m : ℝ) + 1 / 2) = 1 :=
      hU.2.2.1 _ ⟨by positivity, hm'⟩
    calc U (((m + 1 : ℕ) : ℝ) + 1 / 2) * star (U ((m : ℝ) + 1 / 2)) *
          (U ((m : ℝ) + 1 / 2) * star (U (1 / 2)))
        = U (((m + 1 : ℕ) : ℝ) + 1 / 2) *
          ((star (U ((m : ℝ) + 1 / 2)) * U ((m : ℝ) + 1 / 2)) * star (U (1 / 2))) := by
          simp only [mul_assoc]
      _ = U (((m + 1 : ℕ) : ℝ) + 1 / 2) * star (U (1 / 2)) := by rw [hunit, one_mul]

/-! ## The product of the samples -/

/-- The unit-step product `e^{-iH((T-1)/T)} ⋯ e^{-iH(0)}` (the library's Definition 2.3) is the
ordered product of the samples `e^{-iH((j+1)/T)}`, `j = 0, …, T - 2`, times the initial factor
`e^{-iH(0)}`. -/
theorem unitProduct_eq_orderedProd (H : ℝ → 𝕄) (T : ℕ) :
    (unitProduct H (T + 1)).1 =
      orderedProd T (fun j : Fin T ↦ evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / (T + 1 : ℕ))) 1) *
        evol (H 0) 1 := by
  have key : ∀ (G : ℕ → 𝕄) (m : ℕ), pieceProduct (fun _ ↦ (1 : ℝ)) G (m + 1) =
      orderedProd m (fun j : Fin m ↦ evol (G ((j : ℕ) + 1)) 1) * evol (G 0) 1 := by
    intro G m
    induction m with
    | zero => simp [pieceProduct, orderedProd]
    | succ m ih =>
      rw [pieceProduct, ih]
      simp only [orderedProd, Fin.val_last, Fin.val_castSucc, mul_assoc]
  unfold unitProduct
  simp only
  rw [key (fun j : ℕ ↦ H ((j : ℝ) / (T + 1 : ℕ))) T]
  simp only [Nat.cast_zero, zero_div]

/-! ## Theorem 1 -/

/-- Continuity of the corrected generator (`C^∞` data). -/
theorem continuous_corrGen {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} (hH : ContDiff ℝ ∞ H)
    (hΦ : ∀ n, ContDiff ℝ ∞ (Φ n)) (K : ℕ) (ε : ℝ) : Continuous (corrGen H Φ K ε) := by
  unfold corrGen
  exact hH.continuous.add (continuous_finset_sum _ fun n _ ↦ (hΦ n).continuous.const_smul _)

/-- **Theorem 1 (all orders), first inequality.** For `C^∞` Hermitian `H` of width `w < 2π` and the
corrections `Φ = Phi H`, there is `C_K` such that for every `T ≥ 2` and every evolution `Ũ_K` of
`t ↦ K̃_K(t/T) = H(t/T) + Σ_{n=1}^{K} T^{-n} Φₙ(t/T)` on `[0, T]` (the library's `IsEvolution`),
`‖∏_{j=1}^{T-1} e^{-iH(j/T)} - Ũ_K(T - 1/2) Ũ_K(1/2)⁻¹‖ ≤ C_K / T^K`.
Here `Ũ_K(T - 1/2) Ũ_K(1/2)⁻¹ = Ũ_K(T - 1/2 ← 1/2)` (the inverse is the adjoint, by unitarity) and
the product of the samples is `orderedProd` with the latest factor on the left. -/
theorem all_orders_global (H : ℝ → 𝕄) (hH : ∀ t, (H t).IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s p q, |(hH s).eigenvalues p - (hH s).eigenvalues q| ≤ w)
    (hsm : ContDiff ℝ ∞ H) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄,
      IsEvolution (fun t ↦ corrGen H (Phi H) K (1 / T) (t / T)) U 0 T →
      ‖orderedProd (T - 1) (fun j ↦ evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) -
        U ((T : ℝ) - 1 / 2) * star (U (1 / 2))‖ ≤ C / T ^ K := by
  obtain ⟨C, hC0, hC⟩ := global_of_cells H hH hw hwidth hsm K
  refine ⟨C, hC0, ?_⟩
  intro T hT U hU
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by linarith
  set G : ℝ → 𝕄 := fun t ↦ corrGen H (Phi H) K (1 / T) (t / T) with hGdef
  have hGherm : ∀ t ∈ Icc (0 : ℝ) T, (G t).IsHermitian := fun t _ ↦
    corrGen_isHermitian hH (Phi_isHermitian H hH hw hwidth) K _ _
  have hGc : ContinuousOn G (Icc 0 T) :=
    ((continuous_corrGen hsm (contDiff_Phi H hH hw hwidth hsm) K _).comp
      (continuous_id.div_const _)).continuousOn
  -- the cell propagators
  have hcell : ∀ j : Fin (T - 1), ((j : ℕ) : ℝ) + 3 / 2 ≤ T := by
    intro j
    have h2 : ((j : ℕ) : ℝ) + 1 ≤ ((T - 1 : ℕ) : ℝ) := by exact_mod_cast j.isLt
    rw [Nat.cast_sub (by omega), Nat.cast_one] at h2
    linarith
  have h := hC T hT (fun j : Fin (T - 1) ↦ cellOf U j)
    (fun j ↦ continuousOn_cellOf hU (hcell j))
    (fun j ↦ cellOf_start hU ⟨by positivity, by linarith [hcell j]⟩)
    (fun j τ hτ ↦ by
      have := cellOf_hasDerivAt hTpos hGherm hGc hU (hcell j) τ hτ
      convert this using 3
      simp only [hGdef]
      congr 1
      push_cast
      ring)
  rw [orderedProd_cellOf hU (T - 1) (by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith), Nat.cast_sub (by omega),
    Nat.cast_one, norm_sub_rev, show (T : ℝ) - 1 + 1 / 2 = T - 1 / 2 by ring] at h
  exact h

/-- **Theorem 1 (all orders), half-step form.** With `V(T) = e^{-iH(1)/2} e^{-iH((T-1)/T)} ⋯ e^{-iH(0)}
e^{iH(0)/2}` (the library's rounded-clock product, `unitProduct`), `F₀ = Ũ_K(1/2 ← 0)⁻¹ e^{-iH(0)/2}`
and `F₁ = e^{-iH(1)/2} Ũ_K(T ← T - 1/2)⁻¹`, written with the adjoint as the inverse:
`‖V(T) - F₁ Ũ_K(T) F₀‖ ≤ C_K / T^K`, for every evolution `Ũ_K` of `t ↦ K̃_K(t/T)` on `[0, T]` and
every `T ≥ 2`, with the same constant as `all_orders_global`. -/
theorem all_orders_global_halfstep (H : ℝ → 𝕄) (hH : ∀ t, (H t).IsHermitian) {w : ℝ}
    (hw : w < 2 * π) (hwidth : ∀ s p q, |(hH s).eigenvalues p - (hH s).eigenvalues q| ≤ w)
    (hsm : ContDiff ℝ ∞ H) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄,
      IsEvolution (fun t ↦ corrGen H (Phi H) K (1 / T) (t / T)) U 0 T →
      ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) -
        (evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T))) * U T *
          (star (U (1 / 2)) * evol (H 0) (1 / 2))‖ ≤ C / T ^ K := by
  obtain ⟨C, hC0, hC⟩ := all_orders_global H hH hw hwidth hsm K
  refine ⟨C, hC0, ?_⟩
  intro T hT U hU
  have h := hC T hT U hU
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by linarith
  -- the product of the samples with the initial factor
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
  rw [hexpr, norm_evol_mul_mul_evol (hH 1) (hH 0)]
  exact h

end RoundedClocksExt
