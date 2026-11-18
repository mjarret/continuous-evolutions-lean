/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersFoldReg

/-!
# Lemma `lem:foldreg`, flatness clause (finite order)

If the walk `W ∈ C^m[0,1]` has `W^{(j)}(s₀) = 0` for `1 ≤ j ≤ m`, the fold `F` (the Hermitian logarithm with spectrum
in a moving window of width `w < 2π`) has `F^{(j)}(s₀) = 0` for `1 ≤ j ≤ m`. Near `s₀` the fold is
`G ∘ W` with `G(V) = μ + i log(e^{iμ} V)` smooth at `W(s₀)` (`eventually_eq_walkLogIntegral`), and every term of
`(G ∘ W)^{(j)}` carries a derivative of `W` of positive order (`iteratedDerivWithin_comp_flat_le`).

* `iteratedDerivWithin_comp_flat_le`: finite-order chain rule for flat maps (`G` of class `C^m` on an open set).
* `iteratedDerivWithin_comp_flat_of_contDiffAt`: the same with `G` only `C^m` at the point `J(s₀)`.
* `iteratedDerivWithin_log_of_window_flat`: the flatness clause of `lem:foldreg`.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter Metric
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

/-- **Chain rule for flat maps, finite order.** If `J ∈ C^M(D)` has `J^{(j)}(s₀) = 0` for `1 ≤ j ≤ M` and `G` is
`C^M` on an open set containing `J(D)`, then `(G ∘ J)^{(j)}(s₀) = 0` for `1 ≤ j ≤ M`. -/
theorem iteratedDerivWithin_comp_flat_le {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {M : ℕ} {G : F₁ → F₂} {J : ℝ → F₁} {D : Set ℝ} {O : Set F₁}
    (hD : UniqueDiffOn ℝ D) (hO : IsOpen O) (hG : ContDiffOn ℝ M G O) (hJ : ContDiffOn ℝ M J D)
    (hJO : MapsTo J D O) {s₀ : ℝ} (hs₀ : s₀ ∈ D)
    (hflat : ∀ m, 1 ≤ m → m ≤ M → iteratedDerivWithin m J D s₀ = 0) :
    ∀ m, 1 ≤ m → m ≤ M → iteratedDerivWithin m (G ∘ J) D s₀ = 0 := by
  intro m hm hmM
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have h1 : (M : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have hn1 : ((n : WithTop ℕ∞) + 1) ≤ M := by exact_mod_cast hmM
  have hnM : (n : WithTop ℕ∞) ≤ M := by exact_mod_cast (show n ≤ M by omega)
  have hchain : EqOn (derivWithin (G ∘ J) D) (fun s ↦ fderiv ℝ G (J s) (derivWithin J D s)) D := by
    intro s hs
    have hGd : DifferentiableAt ℝ G (J s) :=
      (hG.differentiableOn h1).differentiableAt (hO.mem_nhds (hJO hs))
    have h := fderivWithin_comp_derivWithin (t := univ) s hGd.differentiableWithinAt
      ((hJ.differentiableOn h1) s hs) (mapsTo_univ _ _)
    rwa [fderivWithin_univ] at h
  rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hchain hs₀, ← norm_eq_zero,
    ← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
  refine le_antisymm ?_ (norm_nonneg _)
  have hf : ContDiffOn ℝ n (fun s ↦ fderiv ℝ G (J s)) D :=
    (hG.fderiv_of_isOpen hO (m := n) hn1).comp (hJ.of_le hnM) hJO
  have hg : ContDiffOn ℝ n (derivWithin J D) D := hJ.derivWithin hD hn1
  refine (norm_iteratedFDerivWithin_clm_apply hf hg hD hs₀ le_rfl).trans (le_of_eq ?_)
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h0 : iteratedFDerivWithin ℝ (n - i) (derivWithin J D) D s₀ = 0 := by
    rw [← norm_eq_zero, norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, ← iteratedDerivWithin_succ',
      hflat _ (by omega) (by omega), norm_zero]
  rw [h0, norm_zero, mul_zero]

/-- **Chain rule for flat maps, finite order, `G` regular at one point.** As `iteratedDerivWithin_comp_flat_le`,
with `G` only `C^M` at `J(s₀)`: localize to `D ∩ U` with `U` open and `J(D ∩ U)` inside a neighbourhood where `G`
is `C^M`. -/
theorem iteratedDerivWithin_comp_flat_of_contDiffAt {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {M : ℕ} {G : F₁ → F₂} {J : ℝ → F₁} {D : Set ℝ}
    (hD : UniqueDiffOn ℝ D) {s₀ : ℝ} (hs₀ : s₀ ∈ D) (hG : ContDiffAt ℝ M G (J s₀))
    (hJ : ContDiffOn ℝ M J D)
    (hflat : ∀ m, 1 ≤ m → m ≤ M → iteratedDerivWithin m J D s₀ = 0) :
    ∀ m, 1 ≤ m → m ≤ M → iteratedDerivWithin m (G ∘ J) D s₀ = 0 := by
  intro m hm hmM
  obtain ⟨u, hu, hGu⟩ := hG.contDiffOn le_rfl (by simp)
  set O := interior u
  have hO : IsOpen O := isOpen_interior
  have hJO0 : J ⁻¹' O ∈ 𝓝[D] s₀ :=
    (hJ.continuousOn s₀ hs₀).preimage_mem_nhdsWithin (hO.mem_nhds (mem_interior_iff_mem_nhds.mpr hu))
  obtain ⟨U, hU, hs₀U, hUsub⟩ := mem_nhdsWithin.mp hJO0
  have hDU : UniqueDiffOn ℝ (D ∩ U) := hD.inter hU
  have hc1 : ∀ k, iteratedDerivWithin k J (D ∩ U) s₀ = iteratedDerivWithin k J D s₀ := fun k ↦ by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_inter_open hU hs₀U]
  have hc2 : ∀ k, iteratedDerivWithin k (G ∘ J) (D ∩ U) s₀ = iteratedDerivWithin k (G ∘ J) D s₀ := fun k ↦ by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_inter_open hU hs₀U]
  have key := iteratedDerivWithin_comp_flat_le hDU hO (hGu.mono interior_subset) (hJ.mono inter_subset_left)
    (fun s hs ↦ hUsub ⟨hs.2, hs.1⟩) ⟨hs₀, hs₀U⟩
    (fun j hj hjM ↦ by rw [hc1]; exact hflat j hj hjM) m hm hmM
  rwa [hc2] at key

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **Lemma `lem:foldreg`, flatness clause.** Let `F` be a Hermitian logarithm of the walk `W` with spectrum in a
continuously moving window `[a(s), a(s) + w]`, `0 ≤ w < 2π` (the fold along the cut `a`). If `W ∈ C^M[0,1]` and
`W^{(j)}(s₀) = 0` for `1 ≤ j ≤ M` at a point `s₀ ∈ [0,1]`, then `F^{(j)}(s₀) = 0` for `1 ≤ j ≤ M`
(one-sided derivatives within `[0,1]`). -/
theorem iteratedDerivWithin_log_of_window_flat [NeZero d] {M : ℕ} {F W : ℝ → 𝕄} {a : ℝ → ℝ}
    {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) (ha : ContinuousOn a (Icc (0 : ℝ) 1))
    (hW : ContDiffOn ℝ (M : WithTop ℕ∞) W (Icc 0 1))
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, (F s).IsHermitian)
    (he : ∀ s ∈ Icc (0 : ℝ) 1, evol (F s) 1 = W s)
    (hwindow : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) i, (hF s hs).eigenvalues i ∈ Icc (a s) (a s + w))
    {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (hflat : ∀ j, 1 ≤ j → j ≤ M → iteratedDerivWithin j W (Icc 0 1) s₀ = 0) :
    ∀ j, 1 ≤ j → j ≤ M → iteratedDerivWithin j F (Icc 0 1) s₀ = 0 := by
  intro j hj hjM
  have hK := eventually_eq_walkLogIntegral hw ha hF he hwindow hs₀
  set μ : ℝ := a s₀ + w / 2 with hμ
  have hcen : ‖F s₀ - (μ : ℂ) • 1‖ ≤ w / 2 :=
    norm_sub_smul_one_le_of_eigenvalues (hF s₀ hs₀) hw0 (hwindow s₀ hs₀)
  have hcenH : (F s₀ - (μ : ℂ) • 1).IsHermitian :=
    (hF s₀ hs₀).sub (by simpa using isHermitian_real_smul μ (Matrix.isHermitian_one))
  have hV0 : Complex.exp (I * (μ : ℂ)) • W s₀ = evol (F s₀ - (μ : ℂ) • 1) 1 := by
    rw [← he s₀ hs₀, exp_smul_evol_one]
  have hchord : ∀ u ∈ Icc (0 : ℝ) 1,
      IsUnit (1 + u • (Complex.exp (I * (μ : ℂ)) • W s₀ - 1)) := by
    intro u hu
    rw [hV0]
    exact Prose.isUnit_walkLogChord_of_centered hcenH (by linarith) hu
  have hlog := contDiffAt_walkLogIntegral hchord
  set G : 𝕄 → 𝕄 := fun V ↦ (μ : ℂ) • (1 : 𝕄) + I • walkLogIntegral (Complex.exp (I * (μ : ℂ)) • V) with hG
  have hGs : ContDiffAt ℝ ∞ G (W s₀) :=
    contDiffAt_const.add ((hlog.comp (W s₀) (contDiff_const_smul _).contDiffAt).const_smul I)
  have hFG : iteratedDerivWithin j F (Icc 0 1) s₀ = iteratedDerivWithin j (G ∘ W) (Icc 0 1) s₀ :=
    have hK' : F =ᶠ[𝓝[Icc (0 : ℝ) 1] s₀] G ∘ W := hK
    hK'.iteratedDerivWithin_eq (hK'.self_of_nhdsWithin hs₀)
  rw [hFG]
  exact iteratedDerivWithin_comp_flat_of_contDiffAt (uniqueDiffOn_Icc zero_lt_one) hs₀
    (hGs.of_le (natCast_le_infty M)) hW hflat j hj hjM

/-- **The fold of a flat schedule is flat** (the walk clause of `thm:dat` (ii)). If `H ∈ C^M[0,1]` has
`H^{(j)}(s₀) = 0` for `1 ≤ j ≤ M` and `F` is a fold of `e^{-iH}` (a Hermitian logarithm with spectrum in a
continuously moving window of width `w < 2π`), then `F^{(j)}(s₀) = 0` for `1 ≤ j ≤ M`. -/
theorem iteratedDerivWithin_fold_flat [NeZero d] {M : ℕ} {F H : ℝ → 𝕄} {a : ℝ → ℝ}
    {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) (ha : ContinuousOn a (Icc (0 : ℝ) 1))
    (hH : ContDiffOn ℝ (M : WithTop ℕ∞) H (Icc 0 1))
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, (F s).IsHermitian)
    (he : ∀ s ∈ Icc (0 : ℝ) 1, evol (F s) 1 = evol (H s) 1)
    (hwindow : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) i, (hF s hs).eigenvalues i ∈ Icc (a s) (a s + w))
    {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (hflat : ∀ j, 1 ≤ j → j ≤ M → iteratedDerivWithin j H (Icc 0 1) s₀ = 0) :
    ∀ j, 1 ≤ j → j ≤ M → iteratedDerivWithin j F (Icc 0 1) s₀ = 0 := by
  have hE : ContDiff ℝ (M : WithTop ℕ∞) (fun X : 𝕄 ↦ evol X 1) := contDiff_evol_one.of_le (natCast_le_infty M)
  have hW : ContDiffOn ℝ (M : WithTop ℕ∞) ((fun X : 𝕄 ↦ evol X 1) ∘ H) (Icc 0 1) := hE.comp_contDiffOn hH
  exact iteratedDerivWithin_log_of_window_flat hw0 hw ha hW hF he hwindow hs₀
    (iteratedDerivWithin_comp_flat_le (uniqueDiffOn_Icc zero_lt_one) isOpen_univ hE.contDiffOn hH
      (mapsTo_univ _ _) hs₀ hflat)

/-- `iteratedDerivWithin_fold_flat` to all orders: a `C^∞` schedule flat to all orders at `s₀` has a fold flat to
all orders at `s₀`. -/
theorem iteratedDerivWithin_fold_flat_all [NeZero d] {F H : ℝ → 𝕄} {a : ℝ → ℝ}
    {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) (ha : ContinuousOn a (Icc (0 : ℝ) 1))
    (hH : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, (F s).IsHermitian)
    (he : ∀ s ∈ Icc (0 : ℝ) 1, evol (F s) 1 = evol (H s) 1)
    (hwindow : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) i, (hF s hs).eigenvalues i ∈ Icc (a s) (a s + w))
    {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (hflat : ∀ j, 1 ≤ j → iteratedDerivWithin j H (Icc 0 1) s₀ = 0) :
    ∀ j, 1 ≤ j → iteratedDerivWithin j F (Icc 0 1) s₀ = 0 := fun j hj ↦
  iteratedDerivWithin_fold_flat (M := j) hw0 hw ha (hH.of_le (natCast_le_infty j)) hF he hwindow hs₀
    (fun i hi _ ↦ hflat i hi) j hj le_rfl

end RoundedClocksExt
