/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersL1Mono

/-!
# Lemma `loc` with a continuous nondecreasing constant (resonance.tex)

resonance.tex, Lemma `loc`, asks for a constant `C_K : [0, 2π) × [0, ∞) → [0, ∞)` that is continuous and nondecreasing
in each variable. `locConstMono K` (AllOrdersL1Mono.lean) is valid and monotone but jumps. Here it is smoothed:

* `locConstLine K t = locConstMono K (2πt/(t+1)) t` is a monotone function of one variable `t ≥ 0`;
* `locConstSmooth K t = ∫_t^{t+1} locConstLine K` is continuous, monotone and `≥ locConstLine K t`;
* `locConstC K w b = locConstSmooth K (max (w/(2π - w)) b)`.

Since `2πt/(t+1) = w` at `t = w/(2π - w)`, `locConstMono K w b ≤ locConstC K w b` on the domain
(`locConstMono_le_locConstC`). `lem_loc` states Lemma `loc` with `C_K = locConstC K`, and `prop_switch_cont`
states Proposition `switch` with it.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The width parametrization `t ↦ 2πt/(t+1)` of `[0, 2π)` by `t ≥ 0` (constant `0` for `t ≤ 0`). -/
def locWidthOf (t : ℝ) : ℝ := 2 * π * (max t 0 / (max t 0 + 1))

theorem locWidthOf_lt (t : ℝ) : locWidthOf t < 2 * π := by
  unfold locWidthOf
  have hπ := Real.pi_pos
  have h0 : 0 ≤ max t 0 := le_max_right _ _
  have : max t 0 / (max t 0 + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  nlinarith

theorem locWidthOf_mono : Monotone locWidthOf := by
  intro s t h
  unfold locWidthOf
  have hπ := Real.pi_pos
  have hs : 0 ≤ max s 0 := le_max_right _ _
  have hst : max s 0 ≤ max t 0 := max_le_max h le_rfl
  have : max s 0 / (max s 0 + 1) ≤ max t 0 / (max t 0 + 1) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  nlinarith

theorem locWidthOf_inv {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) : locWidthOf (w / (2 * π - w)) = w := by
  have hπ := Real.pi_pos
  have hpos : 0 < 2 * π - w := by linarith
  have hx : 0 ≤ w / (2 * π - w) := div_nonneg hw0 hpos.le
  unfold locWidthOf
  rw [max_eq_left hx]
  field_simp
  ring

/-- `C_K` along the line `(2πt/(t+1), t)`. -/
def locConstLine (K : ℕ) (t : ℝ) : ℝ := locConstMono K (locWidthOf t) (max t 0)

theorem locConstLine_mono (K : ℕ) : Monotone (locConstLine K) := fun _ t h ↦
  locConstMono_mono K (locWidthOf_mono h) (locWidthOf_lt t) (max_le_max h le_rfl)

theorem locConstLine_nonneg (K : ℕ) (t : ℝ) : 0 ≤ locConstLine K t := locConstMono_nonneg _ _ _

/-- The upward smoothing `t ↦ ∫_t^{t+1} f` of a function of one variable. -/
def smoothUp (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x in t..t + 1, f x

theorem le_smoothUp {f : ℝ → ℝ} (hf : Monotone f) (t : ℝ) : f t ≤ smoothUp f t := by
  have h := intervalIntegral.integral_mono_on (μ := volume) (by linarith : t ≤ t + 1)
    (intervalIntegrable_const (c := f t)) hf.intervalIntegrable (fun x hx ↦ hf hx.1)
  rw [intervalIntegral.integral_const] at h
  simpa using h

theorem smoothUp_eq (f : ℝ → ℝ) (t : ℝ) : smoothUp f t = ∫ x in (0:ℝ)..1, f (x + t) := by
  rw [intervalIntegral.integral_comp_add_right f t, zero_add, add_comm 1 t]
  rfl

theorem smoothUp_mono {f : ℝ → ℝ} (hf : Monotone f) : Monotone (smoothUp f) := by
  intro s t h
  have hm : ∀ u, Monotone fun x ↦ f (x + u) := fun u a b hab ↦ hf (by linarith)
  rw [smoothUp_eq, smoothUp_eq]
  exact intervalIntegral.integral_mono_on zero_le_one (hm s).intervalIntegrable (hm t).intervalIntegrable
    fun x _ ↦ hf (by linarith)

theorem continuous_smoothUp {f : ℝ → ℝ} (hf : Monotone f) : Continuous (smoothUp f) := by
  have hint : ∀ a b, IntervalIntegrable f volume a b := fun a b ↦ hf.intervalIntegrable
  have hF := intervalIntegral.continuous_primitive hint 0
  have e : smoothUp f = fun t ↦ (∫ x in (0:ℝ)..t + 1, f x) - ∫ x in (0:ℝ)..t, f x := by
    funext t
    exact (intervalIntegral.integral_interval_sub_left (hint 0 (t + 1)) (hint 0 t)).symm
  rw [e]
  exact (hF.comp (continuous_id.add continuous_const)).sub hF

/-- The smoothed line constant `∫_t^{t+1} locConstLine K`. -/
def locConstSmooth (K : ℕ) (t : ℝ) : ℝ := smoothUp (locConstLine K) t

theorem le_locConstSmooth (K : ℕ) (t : ℝ) : locConstLine K t ≤ locConstSmooth K t :=
  le_smoothUp (locConstLine_mono K) t

theorem locConstSmooth_mono (K : ℕ) : Monotone (locConstSmooth K) := smoothUp_mono (locConstLine_mono K)

theorem continuous_locConstSmooth (K : ℕ) : Continuous (locConstSmooth K) :=
  continuous_smoothUp (locConstLine_mono K)

/-- **The continuous nondecreasing constant of Lemma `loc`.** -/
def locConstC (K : ℕ) (w b : ℝ) : ℝ := locConstSmooth K (max (w / (2 * π - w)) b)

theorem locConstC_nonneg (K : ℕ) (w b : ℝ) : 0 ≤ locConstC K w b :=
  (locConstLine_nonneg K _).trans (le_locConstSmooth K _)

theorem continuousOn_locConstC (K : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ locConstC K p.1 p.2) (Ico 0 (2 * π) ×ˢ Ici 0) := by
  unfold locConstC
  refine (continuous_locConstSmooth K).comp_continuousOn ?_
  refine continuous_max.comp_continuousOn (ContinuousOn.prodMk ?_ continuousOn_snd)
  refine continuousOn_fst.div (continuousOn_const.sub continuousOn_fst) ?_
  intro p hp
  have := (mem_prod.mp hp).1.2
  linarith

theorem locConstC_mono (K : ℕ) {w w' b b' : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ w') (hw' : w' < 2 * π)
    (hb : b ≤ b') : locConstC K w b ≤ locConstC K w' b' := by
  unfold locConstC
  refine locConstSmooth_mono K (max_le_max ?_ hb)
  have h1 : 0 < 2 * π - w' := by linarith
  have h2 : 0 < 2 * π - w := by linarith
  rw [div_le_div_iff₀ h2 h1]
  nlinarith

theorem locConstMono_le_locConstC (K : ℕ) {w b : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) (hb0 : 0 ≤ b) :
    locConstMono K w b ≤ locConstC K w b := by
  set t := max (w / (2 * π - w)) b with ht
  have ht0 : 0 ≤ t := hb0.trans (le_max_right _ _)
  have hwt : w ≤ locWidthOf t := by
    calc w = locWidthOf (w / (2 * π - w)) := (locWidthOf_inv hw0 hw).symm
      _ ≤ locWidthOf t := locWidthOf_mono (le_max_left _ _)
  refine le_trans ?_ (le_locConstSmooth K t)
  unfold locConstLine
  rw [max_eq_left ht0]
  exact locConstMono_mono K hwt (locWidthOf_lt t) (le_max_right _ _)

theorem locConst_grid_le_locConstC (K : ℕ) {w b : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) (hb0 : 0 ≤ b) :
    locConst K (widthGrid (widthIdx w)) (⌈b⌉₊ : ℝ) ≤ locConstC K w b :=
  (locConst_le_locConstMono K w b).trans (locConstMono_le_locConstC K hw0 hw hb0)

/-- The defining property of `locConst K w b` (its choice spec), for `0 ≤ w < 2π`, `0 ≤ b`. -/
theorem locConst_spec (K : ℕ) {w b : ℝ} (hw : w < 2 * π) (hw0 : 0 ≤ w) (hb0 : 0 ≤ b)
    (lo hi : ℝ) (hlh : lo < hi) (d : ℕ) [NeZero d] (H : ℝ → Matrix (Fin d) (Fin d) ℂ)
    (hH : ∀ s ∈ Icc lo hi, (H s).IsHermitian)
    (hwidth : ∀ s (hs : s ∈ Icc lo hi) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc lo hi))
    (hb : ∀ j, 1 ≤ j → j ≤ K + 1 → ∀ y ∈ Icc lo hi, ‖iteratedDerivWithin j H (Icc lo hi) y‖ ≤ b)
    (s : ℝ) (hs : s ∈ Icc lo hi) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (hcell : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), s + ε * τ ∈ Icc lo hi)
    (P : ℝ → Matrix (Fin d) (Fin d) ℂ) (hPc : ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2)))
    (hP0 : P (-1 / 2) = 1)
    (hP : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt P (-I • (corrGen H (PhiOn (Icc lo hi) H) K ε (s + ε * τ) * P τ)) τ) :
    ‖P (1 / 2) - evol (H s) 1‖ ≤ locConst K w b * ε ^ (K + 1) := by
  have hspec := Classical.choose_spec (one_cell_uniform_dimfree_finite_I K hw hw0 hb0)
  refine (hspec lo hi hlh d H hH hwidth hsm hb s hs ε hε0 hε1 hcell P hPc hP0 hP).trans
    (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hε0 _))
  unfold locConst
  rw [dif_pos ⟨hw, hw0, hb0⟩]
  exact le_max_left _ _

/-- **Lemma `loc`** (resonance.tex), as stated: `C_K = locConstC K` is continuous on `[0, 2π) × [0, ∞)`, nonnegative,
nondecreasing in each variable, and for every closed interval `I = [lo, hi]`, every dimension, every `H ∈ C^{K+1}(I)`
Hermitian of width `≤ w < 2π` on `I` with `‖H^{(m)}‖ ≤ b` on `I` (`1 ≤ m ≤ K+1`; derivatives within `I`, i.e.
one-sided at its ends), with the corrections `Φ_n` built from `H` on `I`: if `[s - ε/2, s + ε/2] ⊂ I`, `ε ≤ 1/2`, the
cell propagator `P` of `H_K` (in the cell variable `τ ∈ [-1/2, 1/2]`, `t = Ts + τ`, `ε = 1/T`) satisfies
`‖P(1/2) - e^{-iH(s)}‖ ≤ C_K(w, b) ε^{K+1}`. -/
theorem lem_loc (K : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ locConstC K p.1 p.2) (Ico 0 (2 * π) ×ˢ Ici 0) ∧
    (∀ w b, 0 ≤ locConstC K w b) ∧
    (∀ {w w' b b' : ℝ}, 0 ≤ w → w ≤ w' → w' < 2 * π → b ≤ b' → locConstC K w b ≤ locConstC K w' b') ∧
    ∀ {w b : ℝ}, w < 2 * π → 0 ≤ w → 0 ≤ b →
    ∀ (lo hi : ℝ), lo < hi → ∀ (d : ℕ) [NeZero d] (H : ℝ → Matrix (Fin d) (Fin d) ℂ)
      (hH : ∀ s ∈ Icc lo hi, (H s).IsHermitian),
      (∀ s (hs : s ∈ Icc lo hi) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w) →
      ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc lo hi) →
      (∀ j, 1 ≤ j → j ≤ K + 1 → ∀ y ∈ Icc lo hi, ‖iteratedDerivWithin j H (Icc lo hi) y‖ ≤ b) →
      ∀ s ∈ Icc lo hi, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 2 →
        (∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), s + ε * τ ∈ Icc lo hi) →
        ∀ P : ℝ → Matrix (Fin d) (Fin d) ℂ, ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2)) →
          P (-1 / 2) = 1 →
          (∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
            HasDerivAt P (-I • (corrGen H (PhiOn (Icc lo hi) H) K ε (s + ε * τ) * P τ)) τ) →
          ‖P (1 / 2) - evol (H s) 1‖ ≤ locConstC K w b * ε ^ (K + 1) := by
  refine ⟨continuousOn_locConstC K, locConstC_nonneg K, fun hw0 hw hw' hb ↦ locConstC_mono K hw0 hw hw' hb, ?_⟩
  intro w b hw hw0 hb0 lo hi hlh d _ H hH hwidth hsm hb s hs ε hε0 hε1 hcell P hPc hP0 hP
  have h := locConst_spec K (widthGrid_lt (widthIdx w)) (widthGrid_nonneg _) (Nat.cast_nonneg ⌈b⌉₊)
    lo hi hlh d H hH (fun s hs p q ↦ (hwidth s hs p q).trans (le_widthGrid_widthIdx hw)) hsm
    (fun j h1 h2 y hy ↦ (hb j h1 h2 y hy).trans (Nat.le_ceil _)) s hs ε hε0 hε1 hcell P hPc hP0 hP
  exact h.trans (mul_le_mul_of_nonneg_right (locConst_grid_le_locConstC K hw0 hw hb0) (pow_nonneg hε0 _))

/-- **Proposition `switch`, cell-propagator form, with the continuous constant** `C_K = locConstC K` of Lemma `loc`. -/
theorem prop_switch_cont [NeZero d] (K : ℕ) (H : ℝ → 𝕄) (T : ℕ) (hT : 2 ≤ T)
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
    (P : Fin (T - 1) → ℝ → 𝕄) (hPc : ∀ j, ContinuousOn (P j) (Icc (-1 / 2 : ℝ) (1 / 2)))
    (hP0 : ∀ j, P j (-1 / 2) = 1)
    (hP : ∀ j, ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt (P j)
      (-I • (corrGen (F j) (PhiOn (cellInt T j) (F j)) K (1 / T)
        (cellSample T j + (1 / T) * τ) * P j τ)) τ) :
    ‖orderedProd (T - 1) (fun j ↦ P j (1 / 2)) -
        orderedProd (T - 1) (fun j ↦ evol (H (cellSample T j)) 1)‖ ≤
      (1 / (T : ℝ)) ^ (K + 1) * ∑ j, locConstC K (w j) (b j) := by
  have h := prop_switch K H T hT F Q (fun j ↦ widthGrid (widthIdx (w j))) (fun j ↦ (⌈b j⌉₊ : ℝ))
    (fun j ↦ widthGrid_lt _) (fun j ↦ widthGrid_nonneg _) (fun j ↦ Nat.cast_nonneg _) hF
    (fun j s hs p q ↦ (hwidth j s hs p q).trans (le_widthGrid_widthIdx (hw j))) hsm
    (fun j m h1 h2 y hy ↦ (hb j m h1 h2 y hy).trans (Nat.le_ceil _)) hfold hFQ hQ P hPc hP0 hP
  exact h.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ ↦ locConst_grid_le_locConstC K (hw0 j) (hw j) (hb0 j)) (by positivity))

end RoundedClocksExt
