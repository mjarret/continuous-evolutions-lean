/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersLocCont
public import RoundedClocksExt.AllOrdersWalkDeriv

/-!
# Lemma `foldreg` (iv) with a pointwise, continuous, monotone bound (resonance.tex)

resonance.tex, Lemma `foldreg` (iv): `‖F^{(m)}(s)‖` is bounded by a function of the free arc `2π − w`,
`‖H(s)‖, ‖H'(s)‖, …, ‖H^{(m)}(s)‖` that is continuous, nondecreasing in the norms, nonincreasing in the free arc
(nondecreasing in `w`), explicit, and independent of `d`.

`foldreg_iv_quant_H` (AllOrdersWalkDeriv.lean) bounds `‖F^{(j)}(s)‖` by the explicit `foldBound w (Σ_k walkBound R b k) j`,
with `b ≥ ‖H^{(i)}(s)‖` at the point and `R ≥ ‖H‖` on all of `[0, 1]`. Here:

* **localization** (`foldreg_iv_local`): `R = ‖H(s)‖ + 1` suffices. Compose `H`, `F` and the cut with a smooth
  reparametrization `ρ(z) = s + χ(z − s)(z − s)` (`χ` a bump, `1` near `0`) that maps `[0, 1]` into the part of
  `[0, 1]` where `‖H‖ ≤ ‖H(s)‖ + 1` and is the identity near `s`, so the derivatives at `s` do not change. This is the
  .tex's "shrinking `I` we may take `R ≤ ‖H(s₀)‖ + 1`".
* **monotone majorant** (`foldregGrid`): sum the explicit bound over the grid `w_i ≤ w_{widthIdx w}`, `n ≤ ⌈R⌉ + 1`,
  `k ≤ ⌈b⌉`; each term is a valid bound with larger parameters, so the sum is valid and monotone.
* **continuous majorant** (`foldregC`): smooth the grid sum along the line `t ↦ (2πt/(t+1), t, t)` by `smoothUp`.

`foldreg_iv` states (iv) with `G_m(w, x₀, x₁, …, x_m) = foldregC m w x₀ (x₁ + ⋯ + x_m)`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff Nat
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The explicit bound of `foldreg_iv_quant_H`, summed over the orders `j ≤ m`. -/
def foldregRaw (m : ℕ) (w R b : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), |foldBound w (∑ k ∈ Finset.range m, walkBound R b k) j|

theorem foldregRaw_nonneg (m : ℕ) (w R b : ℝ) : 0 ≤ foldregRaw m w R b :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The grid majorant: monotone in each argument. -/
def foldregGrid (m : ℕ) (w R b : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (widthIdx w + 1), ∑ n ∈ Finset.range (⌈R⌉₊ + 2), ∑ k ∈ Finset.range (⌈b⌉₊ + 1),
    foldregRaw m (widthGrid i) (n : ℝ) (k : ℝ)

theorem foldregGrid_nonneg (m : ℕ) (w R b : ℝ) : 0 ≤ foldregGrid m w R b :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ foldregRaw_nonneg _ _ _ _

theorem foldregGrid_mono (m : ℕ) {w w' R R' b b' : ℝ} (hw : w ≤ w') (hw' : w' < 2 * π)
    (hR : R ≤ R') (hb : b ≤ b') : foldregGrid m w R b ≤ foldregGrid m w' R' b' := by
  have h0 := foldregRaw_nonneg m
  unfold foldregGrid
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.mpr (Nat.add_le_add_right (widthIdx_mono hw hw') 1))
    fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ h0 _ _ _).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.mpr (Nat.add_le_add_right (Nat.ceil_mono hR) 2))
    fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ h0 _ _ _).trans ?_
  exact Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.mpr (Nat.add_le_add_right (Nat.ceil_mono hb) 1)) fun _ _ _ ↦ h0 _ _ _

theorem foldregRaw_le_foldregGrid (m : ℕ) (w R b : ℝ) :
    foldregRaw m (widthGrid (widthIdx w)) ((⌈R⌉₊ + 1 : ℕ) : ℝ) (⌈b⌉₊ : ℝ) ≤ foldregGrid m w R b := by
  have h0 := foldregRaw_nonneg m
  unfold foldregGrid
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg
    fun _ _ ↦ h0 _ _ _) (Finset.self_mem_range_succ (widthIdx w)))
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ h0 _ _ _)
    (Finset.self_mem_range_succ (⌈R⌉₊ + 1)))
  exact Finset.single_le_sum (f := fun k : ℕ ↦ foldregRaw m (widthGrid (widthIdx w))
    ((⌈R⌉₊ + 1 : ℕ) : ℝ) (k : ℝ)) (fun _ _ ↦ h0 _ _ _) (Finset.self_mem_range_succ _)

/-- The grid majorant along the line `(2πt/(t+1), t, t)`. -/
def foldregLine (m : ℕ) (t : ℝ) : ℝ := foldregGrid m (locWidthOf t) (max t 0) (max t 0)

theorem foldregLine_mono (m : ℕ) : Monotone (foldregLine m) := fun _ t h ↦
  foldregGrid_mono m (locWidthOf_mono h) (locWidthOf_lt t) (max_le_max h le_rfl)
    (max_le_max h le_rfl)

/-- **The continuous monotone bound of Lemma `foldreg` (iv)**, as a function of `w` (free arc `2π − w`), `R = ‖H(s)‖`
and `b = Σ_{i=1}^m ‖H^{(i)}(s)‖`. -/
def foldregC (m : ℕ) (w R b : ℝ) : ℝ := smoothUp (foldregLine m) (max (w / (2 * π - w)) (max R b))

theorem foldregC_nonneg (m : ℕ) (w R b : ℝ) : 0 ≤ foldregC m w R b :=
  (foldregGrid_nonneg m _ _ _).trans (le_smoothUp (foldregLine_mono m) _)

theorem continuousOn_foldregC (m : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ foldregC m p.1 p.2.1 p.2.2) (Iio (2 * π) ×ˢ univ) := by
  unfold foldregC
  refine (continuous_smoothUp (foldregLine_mono m)).comp_continuousOn ?_
  refine continuous_max.comp_continuousOn (ContinuousOn.prodMk ?_
    (continuous_max.comp (continuous_snd.fst.prodMk continuous_snd.snd)).continuousOn)
  refine continuousOn_fst.div (continuousOn_const.sub continuousOn_fst) ?_
  intro p hp
  have : p.1 < 2 * π := (mem_prod.mp hp).1
  linarith

theorem foldregC_mono (m : ℕ) {w w' R R' b b' : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ w') (hw' : w' < 2 * π)
    (hR : R ≤ R') (hb : b ≤ b') : foldregC m w R b ≤ foldregC m w' R' b' := by
  unfold foldregC
  refine smoothUp_mono (foldregLine_mono m) (max_le_max ?_ (max_le_max hR hb))
  have h1 : 0 < 2 * π - w' := by linarith
  have h2 : 0 < 2 * π - w := by linarith
  rw [div_le_div_iff₀ h2 h1]
  nlinarith

theorem foldregGrid_le_foldregC (m : ℕ) {w R b : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) :
    foldregGrid m w R b ≤ foldregC m w R b := by
  set t := max (w / (2 * π - w)) (max R b) with ht
  have hwt : w ≤ locWidthOf t :=
    calc w = locWidthOf (w / (2 * π - w)) := (locWidthOf_inv hw0 hw).symm
      _ ≤ locWidthOf t := locWidthOf_mono (le_max_left _ _)
  refine le_trans ?_ (le_smoothUp (foldregLine_mono m) t)
  unfold foldregLine
  exact foldregGrid_mono m hwt (locWidthOf_lt t)
    (((le_max_left R b).trans (le_max_right _ _)).trans (le_max_left _ _))
    (((le_max_right R b).trans (le_max_right _ _)).trans (le_max_left _ _))

/-- **Localization of `foldreg_iv_quant_H`**: at each `s ∈ [0, 1]`, `R = ‖H(s)‖ + 1` and `b ≥ ‖H^{(i)}(s)‖`
(`1 ≤ i ≤ m`, at the point) suffice. -/
theorem foldreg_iv_local [NeZero d] (m : ℕ) (hm : 1 ≤ m) (H : ℝ → 𝕄)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) (hsm : ContDiffOn ℝ m H (Icc 0 1))
    (a : ℝ → ℝ) (ha : ContinuousOn a (Icc (0 : ℝ) 1)) {w : ℝ}
    (hw0 : 0 ≤ w) (hw : w < 2 * π) (F : ℝ → 𝕄) (hF : ∀ s ∈ Icc (0 : ℝ) 1, (F s).IsHermitian)
    (hwin : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) i, (hF s hs).eigenvalues i ∈ Icc (a s) (a s + w))
    (he : ∀ s ∈ Icc (0 : ℝ) 1, evol (F s) 1 = evol (H s) 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {b : ℝ}
    (hb : ∀ i, 1 ≤ i → i ≤ m → ‖iteratedDerivWithin i H (Icc 0 1) s‖ ≤ b) {R : ℝ} (hRs : ‖H s‖ + 1 ≤ R) :
    ∀ j, 1 ≤ j → j ≤ m → ‖iteratedDerivWithin j F (Icc 0 1) s‖ ≤
      foldBound w (∑ k ∈ Finset.range m, walkBound R b k) j := by
  -- a neighbourhood of `s` in `[0, 1]` on which `‖H‖ ≤ ‖H(s)‖ + 1`
  obtain ⟨δ, hδ, hδH⟩ := Metric.continuousWithinAt_iff.mp (hsm.continuousOn s hs) 1 one_pos
  -- the bump reparametrization
  let χ : ContDiffBump (0 : ℝ) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  set ρ : ℝ → ℝ := fun z ↦ s + χ (z - s) * (z - s) with hρdef
  have hρsm : ContDiff ℝ m ρ :=
    contDiff_const.add ((χ.contDiff.comp (contDiff_id.sub contDiff_const)).mul (contDiff_id.sub contDiff_const))
  have hmaps : MapsTo ρ (Icc (0 : ℝ) 1) (Icc 0 1) := by
    intro z hz
    have h0 := χ.nonneg (x := z - s)
    have h1 := χ.le_one (x := z - s)
    simp only [hρdef]
    constructor
    · rcases le_total s z with h | h
      · nlinarith [hs.1]
      · nlinarith [hz.1]
    · rcases le_total s z with h | h
      · nlinarith [hz.2]
      · nlinarith [hs.2]
  have hnear : ∀ z ∈ Icc (0 : ℝ) 1, dist (ρ z) s < δ := by
    intro z _
    simp only [hρdef, Real.dist_eq, add_sub_cancel_left]
    by_cases hz : δ / 2 ≤ |z - s|
    · have : χ (z - s) = 0 := χ.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero])
      rw [this, zero_mul, abs_zero]; exact hδ
    · push_neg at hz
      rw [abs_mul, abs_of_nonneg χ.nonneg]
      have := χ.le_one (x := z - s)
      nlinarith [abs_nonneg (z - s)]
  have hid : ρ =ᶠ[𝓝 s] id := by
    filter_upwards [Ioo_mem_nhds (show s - δ / 4 < s by linarith) (show s < s + δ / 4 by linarith)] with z hz
    have : χ (z - s) = 1 := χ.one_of_mem_closedBall (by
      have hrIn : χ.rIn = δ / 4 := rfl
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le, hrIn]
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    simp only [hρdef, this, one_mul, id]; ring
  have hρs : ρ s = s := by simp [hρdef]
  -- the reparametrized data
  have hGsm : ContDiffOn ℝ m (fun z ↦ H (ρ z)) (Icc 0 1) :=
    hsm.comp hρsm.contDiffOn hmaps
  have hGH : ∀ z ∈ Icc (0 : ℝ) 1, (H (ρ z)).IsHermitian := fun z hz ↦ hH _ (hmaps hz)
  have hFF : ∀ z ∈ Icc (0 : ℝ) 1, (F (ρ z)).IsHermitian := fun z hz ↦ hF _ (hmaps hz)
  have hR : ∀ z ∈ Icc (0 : ℝ) 1, ‖H (ρ z)‖ ≤ R := by
    intro z hz
    have h := hδH (hmaps hz) (hnear z hz)
    rw [dist_eq_norm] at h
    linarith [norm_sub_norm_le (H (ρ z)) (H s)]
  have heq : ∀ (G : ℝ → 𝕄) (i : ℕ),
      iteratedDerivWithin i (fun z ↦ G (ρ z)) (Icc 0 1) s = iteratedDerivWithin i G (Icc 0 1) s := by
    intro G i
    refine Filter.EventuallyEq.iteratedDerivWithin_eq ?_ (by simp only [hρs])
    exact eventually_nhdsWithin_of_eventually_nhds (hid.mono fun z hz ↦ by simp only [hz, id])
  have h := foldreg_iv_quant_H m hm (fun z ↦ H (ρ z)) hGH hGsm hR (fun z ↦ a (ρ z))
    (ha.comp hρsm.continuous.continuousOn hmaps) hw0 hw (fun z ↦ F (ρ z)) hFF
    (fun z hz i ↦ hwin (ρ z) (hmaps hz) i) (fun z hz ↦ he _ (hmaps hz)) hs
    (fun i h1 h2 ↦ by rw [heq]; exact hb i h1 h2)
  intro j h1 h2
  rw [← heq F j]
  exact h j h1 h2

/-- **Lemma `foldreg` (iv), as stated in resonance.tex.** Let `a` be a cut for `H ∈ C^m[0, 1]` (every `m ≥ 1`; for
`m = 1` the fold is `C¹` by `contDiffOn_log_of_window'`) with free arc `2π − w`, `0 ≤ w < 2π`, and `F` the fold
(Hermitian, spectrum in `[a(s), a(s) + w]`, `e^{-iF} = e^{-iH}`). Then for every `s ∈ [0, 1]` and `1 ≤ j ≤ m`,
`‖F^{(j)}(s)‖ ≤ G_m(w, ‖H(s)‖, ‖H'(s)‖, …, ‖H^{(m)}(s)‖) := foldregC m w ‖H(s)‖ (‖H'(s)‖ + ⋯ + ‖H^{(m)}(s)‖)`,
and `foldregC m` is continuous (on `w < 2π`), nonnegative, nondecreasing in each argument (so `G_m` is nondecreasing in
the norms and nonincreasing in the free arc), explicit, and independent of `d`. -/
theorem foldreg_iv (m : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ foldregC m p.1 p.2.1 p.2.2) (Iio (2 * π) ×ˢ univ) ∧
    (∀ w R b, 0 ≤ foldregC m w R b) ∧
    (∀ {w w' R R' b b' : ℝ}, 0 ≤ w → w ≤ w' → w' < 2 * π → R ≤ R' → b ≤ b' →
      foldregC m w R b ≤ foldregC m w' R' b') ∧
    ∀ (d : ℕ) [NeZero d], 1 ≤ m → ∀ (H : ℝ → Matrix (Fin d) (Fin d) ℂ)
      (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian), ContDiffOn ℝ m H (Icc 0 1) →
      ∀ (a : ℝ → ℝ), ContinuousOn a (Icc (0 : ℝ) 1) → ∀ {w : ℝ}, 0 ≤ w → w < 2 * π →
      ∀ (F : ℝ → Matrix (Fin d) (Fin d) ℂ) (hF : ∀ s ∈ Icc (0 : ℝ) 1, (F s).IsHermitian),
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1) i, (hF s hs).eigenvalues i ∈ Icc (a s) (a s + w)) →
      (∀ s ∈ Icc (0 : ℝ) 1, evol (F s) 1 = evol (H s) 1) →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, 1 ≤ j → j ≤ m → ‖iteratedDerivWithin j F (Icc 0 1) s‖ ≤
        foldregC m w ‖H s‖ (∑ i ∈ Finset.Icc 1 m, ‖iteratedDerivWithin i H (Icc 0 1) s‖) := by
  refine ⟨continuousOn_foldregC m, foldregC_nonneg m, fun hw0 hw hw' hR hb ↦ foldregC_mono m hw0 hw hw' hR hb, ?_⟩
  intro d _ hm H hH hsm a ha w hw0 hw F hF hwin he s hs j h1 h2
  set b := ∑ i ∈ Finset.Icc 1 m, ‖iteratedDerivWithin i H (Icc 0 1) s‖ with hbdef
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hbi : ∀ i, 1 ≤ i → i ≤ m → ‖iteratedDerivWithin i H (Icc 0 1) s‖ ≤ b := fun i hi1 hi2 ↦
    Finset.single_le_sum (f := fun i ↦ ‖iteratedDerivWithin i H (Icc 0 1) s‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_Icc.mpr ⟨hi1, hi2⟩)
  -- enlarge the parameters to the grid point
  set w' := widthGrid (widthIdx w)
  have hww' : w ≤ w' := le_widthGrid_widthIdx hw
  set R' : ℝ := ((⌈‖H s‖⌉₊ + 1 : ℕ) : ℝ)
  have hRR' : ‖H s‖ + 1 ≤ R' := by
    simp only [R', Nat.cast_add, Nat.cast_one]; linarith [Nat.le_ceil ‖H s‖]
  set b' : ℝ := (⌈b⌉₊ : ℝ)
  have hbb' : b ≤ b' := Nat.le_ceil b
  have hR'0 : 0 ≤ R' := Nat.cast_nonneg _
  have hloc := foldreg_iv_local m hm H hH hsm a ha (widthGrid_nonneg _) (widthGrid_lt _) F hF
    (fun z hz i ↦ ⟨(hwin z hz i).1, (hwin z hz i).2.trans (by linarith)⟩) he hs
    (fun i hi1 hi2 ↦ (hbi i hi1 hi2).trans hbb') hRR' j h1 h2
  refine hloc.trans ((le_abs_self _).trans ?_)
  refine le_trans ?_ ((foldregRaw_le_foldregGrid m w ‖H s‖ b).trans (foldregGrid_le_foldregC m hw0 hw))
  exact Finset.single_le_sum (f := fun j ↦ |foldBound w' (∑ k ∈ Finset.range m, walkBound R' b' k) j|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr (by omega))

end RoundedClocksExt
