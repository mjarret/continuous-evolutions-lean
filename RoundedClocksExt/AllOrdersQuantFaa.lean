/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersQuantKhat
public import RoundedClocksExt.AllOrdersJetLocality

/-!
# Faà di Bruno for the corrections: `Φ_{n+1} = G ∘ J` within `D`

Ninth brick of the dimension-free constants (FORKS F17). With the jet factorization
`PhiOn D H (n+1) = G ∘ J` (`G(p) = -i S(ad_{p.1})⁻¹ U_{n+1}(p, 1/2)` on the jet space, `J(x) = (H x, jet
table of (H, Φ_{≤n}) at x)`), `G` agrees with `jetCorrMap` on the open set `‖ad_{p.1}‖ < 2π`, whose
derivatives are bounded by `corrBound w ‖p.2‖ (n+1) i` (`norm_iteratedFDeriv_jetCorrMap_le`). Mathlib's
crude Faà di Bruno bound `norm_iteratedFDerivWithin_comp_le` then gives

`‖Φ_{n+1}^{(k)}(s)‖ ≤ k! (Σ_{i≤k} corrBound w ‖J(s).2‖ (n+1) i) Dⱼᵏ`

whenever `‖D^i J(s)‖ ≤ Dⱼⁱ` for `1 ≤ i ≤ k` (`norm_iteratedDerivWithin_PhiOn_succ_le`). The jet `J`
consists of `H` and of the derivatives of `H, Φ_1, …, Φ_n` within `D`, so the hypothesis on `J` is the
induction hypothesis of the quantitative Lemma `reg` (the bookkeeping of `‖D^i J‖` in terms of the
jets of `H` and `Φ_{≤n}` is the remaining step, together with the induction itself).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

/-- The bound of `norm_iteratedFDeriv_jetCorrMap_le`:
`Σ_{i'≤i} C(i,i') i'! (Σ_{j≤i'} κ̂^{(j)}(w)) 2^{i'} dysonBound (genBound w R) n (i - i')`. -/
def corrBound (w R : ℝ) (n i : ℕ) : ℝ :=
  ∑ i' ∈ Finset.range (i + 1), (i.choose i' : ℝ) *
    (i'.factorial * (∑ j ∈ Finset.range (i' + 1), iteratedDeriv j (scalarSeries khatCoeff) w) *
      2 ^ i') *
    dysonBound (genBound w R) n (i - i')

theorem corrBound_nonneg {w R : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) (hR : 0 ≤ R) (n i : ℕ) :
    0 ≤ corrBound w R n i := by
  unfold corrBound
  refine Finset.sum_nonneg fun i' _ ↦ ?_
  have hS : 0 ≤ ∑ j ∈ Finset.range (i' + 1), iteratedDeriv j (scalarSeries khatCoeff) w :=
    Finset.sum_nonneg fun j _ ↦ iteratedDeriv_scalarSeries_nonneg nonnegativeSeries_khatCoeff j hw0 hw
  have hB := dysonBound_nonneg (genBound_nonneg hw0 hw hR) n (i - i')
  positivity

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem norm_iteratedFDeriv_jetCorrMap_le' [NeZero d] (N n : ℕ) {w : ℝ} (hw : w < 2 * π)
    {p : 𝕄 × (Fin N → Fin N → 𝕄)} (hp : ‖adL p.1‖ ≤ w) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (jetCorrMap N n) p‖ ≤ corrBound w ‖zeroHead p.2‖ n k :=
  norm_iteratedFDeriv_jetCorrMap_le N n hw hp k

/-- **Faà di Bruno for the corrections, dimension-free:** for `H ∈ C^∞(D)` with `‖ad_{H(x)}‖ ≤ w < 2π` on
`D`, if the jet `J(x) = (H x, jetOn D H (truncPhiOn D H (n+1)) (n+2) x)` satisfies `‖D^i J(s)‖ ≤ Dⱼⁱ` for
`1 ≤ i ≤ k`, then `‖Φ_{n+1}^{(k)}(s)‖ ≤ k! (Σ_{i≤k} corrBound w ‖zeroHead J(s).2‖ (n+1) i) Dⱼᵏ`. -/
theorem norm_iteratedDerivWithin_PhiOn_succ_le [NeZero d] {D : Set ℝ} (hD : UniqueDiffOn ℝ D)
    (H : ℝ → 𝕄) (hH : ContDiffOn ℝ ∞ H D) {w : ℝ} (hw : w < 2 * π)
    (hwD : ∀ x ∈ D, ‖adL (H x)‖ ≤ w) (n k : ℕ) {s : ℝ} (hs : s ∈ D) {Dj : ℝ}
    (hJ : ∀ i, 1 ≤ i → i ≤ k →
      ‖iteratedFDerivWithin ℝ i
        (fun x ↦ (H x, jetOn D H (truncPhiOn D H (n + 1)) (n + 2) x)) D s‖ ≤ Dj ^ i) :
    ‖iteratedDerivWithin k (PhiOn D H (n + 1)) D s‖ ≤
      k.factorial *
        (∑ i ∈ Finset.range (k + 1),
          corrBound w ‖zeroHead (jetOn D H (truncPhiOn D H (n + 1)) (n + 2) s)‖ (n + 1) i) * Dj ^ k := by
  have hw0 : 0 ≤ w := (ContinuousLinearMap.opNorm_nonneg _).trans (hwD s hs)
  have hu : ∀ x ∈ D, IsUnit (cellAvgL (H x)) := fun x hx ↦
    isUnit_cellAvgL_of_norm_adL ((hwD x hx).trans_lt hw)
  -- the factorization `Φ_{n+1} = G ∘ J`
  set N' := n + 2 with hN'
  set Φ := truncPhiOn D H (n + 1) with hΦ
  set G : 𝕄 × (Fin N' → Fin N' → 𝕄) → 𝕄 := fun p ↦
    (-I) • cellAvgInv p.1 (dysonG (fun m τ ↦ genJet N' m (p, τ)) (n + 1) (1 / 2)) with hG
  set J : ℝ → 𝕄 × (Fin N' → Fin N' → 𝕄) := fun x ↦ (H x, jetOn D H Φ N' x) with hJdef
  have eJ : PhiOn D H (n + 1) = G ∘ J := by
    funext x
    rw [PhiOn_succ, Function.comp_apply, cellCoeffOn,
      dysonOn_eq_jet H Φ (N := N') (by omega) x (1 / 2)]
  -- smoothness of `J` on `D`
  have hΦsm : ∀ l, ContDiffOn ℝ ∞ (Φ l) D := fun l ↦ by
    rw [hΦ]; unfold truncPhiOn
    split_ifs with h
    · exact contDiffOn_PhiOn_of_isUnit hD H hu hH l
    · exact contDiffOn_const
  have hjetsm : ContDiffOn ℝ ∞ (fun x ↦ jetOn D H Φ N' x) D := contDiffOn_jetOn hD hH hΦsm N'
  have hJsm : ContDiffOn ℝ ∞ J D := hH.prodMk hjetsm
  -- the open set where `S(ad)` is invertible and `G = jetCorrMap`
  obtain ⟨La, hLa⟩ := exists_adL_clm (d := d)
  set S : Set (𝕄 × (Fin N' → Fin N' → 𝕄)) := {p | ‖adL p.1‖ < 2 * π} with hSdef
  have hcont : Continuous fun p : 𝕄 × (Fin N' → Fin N' → 𝕄) ↦ ‖adL p.1‖ := by
    have : (fun p : 𝕄 × (Fin N' → Fin N' → 𝕄) ↦ ‖adL p.1‖) = fun p ↦ ‖La p.1‖ :=
      funext fun p ↦ by rw [hLa]
    rw [this]
    exact (continuous_norm (E := 𝕄 →L[ℂ] 𝕄)).comp (La.continuous.comp continuous_fst)
  have hS : IsOpen S := isOpen_lt hcont continuous_const
  have hmaps : MapsTo J D S := fun x hx ↦ by
    show ‖adL (H x)‖ < 2 * π
    exact (hwD x hx).trans_lt hw
  have hSlt : ∀ p ∈ S, ‖adL p.1‖ < 2 * π := fun p hp ↦ hp
  have hJs : J s ∈ S := hmaps hs
  have hJs1 : ‖adL (J s).1‖ ≤ w := hwD s hs
  -- smoothness of `G` on `S`
  have hGsm : ContDiffOn ℝ k G S := by
    intro p hp
    have hunit : IsUnit (cellAvgL p.1) := isUnit_cellAvgL_of_norm_adL (hSlt p hp)
    have hinv : ContDiffAt ℝ k (fun q : 𝕄 × (Fin N' → Fin N' → 𝕄) ↦ cellAvgInv q.1) p := by
      have h1 := contDiffAt_ringInverse (𝕜 := ℝ) (R := 𝕄 →L[ℝ] 𝕄) (n := k) hunit.unit
      have h2 : ContDiffAt ℝ k (fun q : 𝕄 × (Fin N' → Fin N' → 𝕄) ↦ cellAvgL q.1) p :=
        ((contDiff_cellAvgL_mat (d := d)).of_le (natCast_le_infty _)).contDiffAt.comp p contDiffAt_fst
      exact h1.comp p h2
    have hdys : ContDiffAt ℝ k (fun q : 𝕄 × (Fin N' → Fin N' → 𝕄) ↦
        dysonG (fun m τ ↦ genJet N' m (q, τ)) (n + 1) (1 / 2)) p := by
      have h1 : ContDiff ℝ ∞ (fun x : 𝕄 × (Fin N' → Fin N' → 𝕄) ↦
          ((x, (1 / 2 : ℝ)) : (𝕄 × (Fin N' → Fin N' → 𝕄)) × ℝ)) :=
        contDiff_id.prodMk contDiff_const
      exact (((contDiff_dysonG_param (fun m ↦ contDiff_genJet N' m) (n + 1)).comp h1).of_le
        (natCast_le_infty _)).contDiffAt
    exact ((hinv.clm_apply hdys).const_smul (-I)).contDiffWithinAt
  -- `G = jetCorrMap` on `S`
  have hGeq : EqOn G (jetCorrMap N' (n + 1)) S := fun p hp ↦ jetCorrMap_eq N' (n + 1) (hSlt p hp)
  -- the derivative bounds of `G` at `J s`
  set C : ℝ := ∑ i ∈ Finset.range (k + 1), corrBound w ‖zeroHead (J s).2‖ (n + 1) i with hCdef
  have hC : ∀ i, i ≤ k → ‖iteratedFDerivWithin ℝ i G S (J s)‖ ≤ C := by
    intro i hi
    rw [iteratedFDerivWithin_congr hGeq hJs i, iteratedFDerivWithin_of_isOpen i hS hJs]
    refine (norm_iteratedFDeriv_jetCorrMap_le' N' (n + 1) hw (p := J s) hJs1 i).trans ?_
    exact Finset.single_le_sum (f := fun i ↦ corrBound w ‖zeroHead (J s).2‖ (n + 1) i)
      (fun j _ ↦ corrBound_nonneg hw0 hw (norm_nonneg _) (n + 1) j) (Finset.mem_range.mpr (by omega))
  -- Faà di Bruno
  have h := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := G) (f := J) (t := S) (s := D)
    (N := (k : WithTop ℕ∞)) hGsm (hJsm.of_le (natCast_le_infty k)) le_rfl hS.uniqueDiffOn hD hmaps hs
    hC hJ
  rw [eJ, ← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
  exact h

end RoundedClocksExt
