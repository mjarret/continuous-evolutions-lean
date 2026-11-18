/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersFoldRegQuant
public import RoundedClocksExt.AllOrdersQuantSeries
public import RoundedClocksExt.AllOrdersQuantKhat

/-!
# Lemma `foldreg` (iv), quantitative, every order (resonance.tex)

The fold `F` is a Hermitian logarithm of the walk `W = e^{-iH}` of width `≤ w < 2π`. Differentiating `e^{-iF} = W`
(the library's differential of the exponential, `hasFDerivAt_evol_one`, and its Duhamel form
`evol_mul_phiSeries_eq`) gives
`e^{iF/2} W' e^{iF/2} = −i S(ad_F) F'`, i.e. **`F' = κ̂(ad_F) (e^{iF/2} (i W' W*) e^{-iF/2})`**
(`derivWithin_log_eq`). Here `S(ad_F)` is the cell average and `κ̂ = S⁻¹` is the positive series of radius `2π`.
`Ω = i W' W*` depends on `W` only, so the derivative bounds of positive series in `ad_F`
(`norm_iteratedDerivWithin_commutatorSeries_comp_le`) and of the conjugation (`norm_iteratedFDerivWithin_conjH_comp_le`)
bound `F^{(k+1)}` through `F', …, F^{(k)}` and `Ω, …, Ω^{(k)}`. Induction then gives:

* `foldBound w ω k`: an explicit recursive bound (`foldStep`, `foldPair`).
* **`foldreg_iv_quant_all`**: for `H ∈ C^m[0, 1]`, `m ≥ 1`, with a cut of free arc `2π − w`, and its fold `F`:
  if `‖Ω^{(j)}(s)‖ ≤ ω` for `j ≤ m − 1`, where `Ω = W' W*`, then `‖F^{(m)}(s)‖ ≤ foldBound w ω m`. The bound is
  pointwise, explicit and independent of the dimension. It depends on `H` only through the walk `W = e^{-iH}`, as in
  the earlier paper's Lemma A.2, which is the case `m ≤ 2` (`foldreg_iv_quant`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff Nat
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **The cell average from the differential of the exponential**: `S(ad_X) E = i e^{iX/2} (D exp_{-iX} E) e^{iX/2}`. -/
theorem cellAvg_eq_evolDeriv [NeZero d] (X E : 𝕄) :
    cellAvg X E = I • (evol X (-(1 / 2)) * evolDeriv X E * evol X (-(1 / 2))) := by
  have hint : IntervalIntegrable (fun u : ℝ ↦ evol X (1 - u) * E * evol X u) MeasureTheory.volume 0 1 :=
    ((((continuous_evol X).comp (continuous_const.sub continuous_id))).mul
      continuous_const).mul (continuous_evol X) |>.intervalIntegrable 0 1
  have hL := (ContinuousLinearMap.mulLeftRight ℂ 𝕄 (evol X (-(1 / 2))) (evol X (-(1 / 2)))).intervalIntegral_comp_comm
    hint
  simp only [ContinuousLinearMap.mulLeftRight_apply] at hL
  rw [evolDeriv_apply, evol_mul_phiSeries_eq, mul_smul_comm, smul_mul_assoc, smul_smul, ← hL]
  rw [show I * -I = 1 by rw [mul_neg, I_mul_I, neg_neg], one_smul, cellAvg]
  have h := intervalIntegral.integral_comp_sub_right (a := (0:ℝ)) (b := 1) (fun τ ↦ conjH X E τ) (1 / 2)
  rw [show (0:ℝ) - 1 / 2 = -1 / 2 by norm_num, show (1:ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  simp only [conjH]
  rw [show evol X (-(1 / 2)) * (evol X (1 - u) * E * evol X u) * evol X (-(1 / 2)) =
    (evol X (-(1 / 2)) * evol X (1 - u)) * E * (evol X u * evol X (-(1 / 2))) by simp only [mul_assoc],
    ← evol_add, ← evol_add]
  ring_nf

/-- `(e^{-iuX})* = e^{iuX}` for Hermitian `X`. -/
theorem star_evol_eq {X : 𝕄} (hX : X.IsHermitian) (u : ℝ) : star (evol X u) = evol X (-u) := by
  have h1 : evol X u * evol X (-u) = 1 := by rw [← evol_add, add_neg_cancel, evol_zero]
  calc star (evol X u) = star (evol X u) * (evol X u * evol X (-u)) := by rw [h1, mul_one]
    _ = (star (evol X u) * evol X u) * evol X (-u) := by rw [mul_assoc]
    _ = evol X (-u) := by rw [star_evol_mul_self hX, one_mul]

/-- `z ↦ e^{-iuF(z)}` is as smooth as `F`. -/
theorem contDiffOn_evol_comp {F : ℝ → 𝕄} {D : Set ℝ} {n : ℕ} (hF : ContDiffOn ℝ n F D) (u : ℝ) :
    ContDiffOn ℝ n (fun z ↦ evol (F z) u) D := by
  have e : (fun z ↦ evol (F z) u) = fun z ↦ evol (u • F z) 1 := by
    funext z
    simp only [evol, one_smul]
    rw [smul_comm]
  rw [e]
  exact (contDiff_evol_one.of_le (natCast_le_infty n)).comp_contDiffOn (hF.const_smul u)

/-- **The derivative of a logarithm**: if `W = e^{-iF}` near `s` within `D`, `F(s)` Hermitian with `‖ad_{F(s)}‖ < 2π`,
then `F'(s) = κ̂(ad_F) (e^{iF/2} (i W' W*) e^{-iF/2})`. -/
theorem derivWithin_log_eq [NeZero d] {F W : ℝ → 𝕄} {D : Set ℝ} {s : ℝ} (hFh : (F s).IsHermitian)
    (hX : ‖adL (F s)‖ < 2 * π) (hFd : DifferentiableWithinAt ℝ F D s)
    (hWe : EqOn W (fun z ↦ evol (F z) 1) D) (hs : s ∈ D) (hD : UniqueDiffWithinAt ℝ D s) :
    derivWithin F D s =
      khatOp (F s) (conjH (F s) (I • (derivWithin W D s * star (W s))) (1 / 2)) := by
  have h1 : HasDerivWithinAt (fun z ↦ evol (F z) 1) (evolDeriv (F s) (derivWithin F D s)) D s :=
    ((hasFDerivAt_evol_one hFh).restrictScalars ℝ).comp_hasDerivWithinAt s hFd.hasDerivWithinAt
  have hW' : derivWithin W D s = evolDeriv (F s) (derivWithin F D s) :=
    (h1.congr (fun y hy ↦ hWe hy) (hWe hs)).derivWithin hD
  have hstar : star (W s) = evol (F s) (-1) := by rw [hWe hs]; exact star_evol_eq hFh 1
  have hc : conjH (F s) (I • (derivWithin W D s * star (W s))) (1 / 2) =
      cellAvg (F s) (derivWithin F D s) := by
    rw [cellAvg_eq_evolDeriv, ← hW', hstar, conjH, mul_smul_comm, smul_mul_assoc]
    congr 1
    rw [show evol (F s) (-(1 / 2)) * (derivWithin W D s * evol (F s) (-1)) * evol (F s) (1 / 2) =
      evol (F s) (-(1 / 2)) * derivWithin W D s * (evol (F s) (-1) * evol (F s) (1 / 2)) by
        simp only [mul_assoc], ← evol_add]
    norm_num
  rw [hc, ← cellAvgInv_eq_khatOp hX, ← cellAvgL_apply,
    cellAvgInv_cellAvgL (isUnit_cellAvgL_of_norm_adL hX)]

/-! ## The recursive bound -/

/-- One step of the recursion: the bound on `F^{(k+1)}` from `‖F^{(i)}‖ ≤ Bⁱ` (`1 ≤ i ≤ k`) and `‖Ω^{(j)}‖ ≤ ω`. -/
def foldStep (w om B : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
    (i ! * (∑ j ∈ Finset.range (i + 1), iteratedDeriv j (scalarSeries khatCoeff) w) * (2 * B) ^ i) *
    ∑ l ∈ Finset.range (k - i + 1), ((k - i).choose l : ℝ) *
      (l ! * (∑ j ∈ Finset.range (l + 1), iteratedDeriv j (scalarSeries expSeriesCoeff) (|(1 / 2 : ℝ)| * w)) *
        (2 * B) ^ l) * om

/-- `(bound on F^{(k)}, max(1, bounds on F^{(1)}, …, F^{(k)}))`. -/
def foldPair (w om : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | k + 1 => (foldStep w om (foldPair w om k).2 k, max (foldPair w om k).2 (foldStep w om (foldPair w om k).2 k))

/-- **The bound of `foldreg` (iv)** on `‖F^{(k)}‖`, `k ≥ 1`. -/
def foldBound (w om : ℝ) (k : ℕ) : ℝ := (foldPair w om k).1

theorem one_le_foldPair (w om : ℝ) : ∀ k, 1 ≤ (foldPair w om k).2
  | 0 => le_rfl
  | k + 1 => (one_le_foldPair w om k).trans (le_max_left _ _)

theorem foldBound_le_foldPair (w om : ℝ) {i : ℕ} (hi : 1 ≤ i) : ∀ k, i ≤ k → foldBound w om i ≤ (foldPair w om k).2
  | 0, h => absurd (hi.trans h) (by norm_num)
  | k + 1, h => by
    rcases Nat.lt_or_ge i (k + 1) with h' | h'
    · exact (foldBound_le_foldPair w om hi k (by omega)).trans (le_max_left _ _)
    · obtain rfl : i = k + 1 := le_antisymm h h'
      exact le_max_right _ _

theorem foldBound_succ (w om : ℝ) (k : ℕ) : foldBound w om (k + 1) = foldStep w om (foldPair w om k).2 k := rfl

/-- **The bound induction**: if `F' = κ̂(ad_F) (e^{iF/2} Y e^{-iF/2})` on `D` with `‖ad_F‖ ≤ w < 2π`, and
`‖Y^{(j)}(s)‖ ≤ ω` for `j ≤ m`, then `‖F^{(k+1)}(s)‖ ≤ foldBound w ω (k+1)` for `k ≤ m`. -/
theorem norm_iteratedDerivWithin_log_le [NeZero d] {F Y : ℝ → 𝕄} {D : Set ℝ} {m : ℕ}
    (hF : ContDiffOn ℝ (m + 1 : ℕ) F D) (hY : ContDiffOn ℝ m Y D) (hD : UniqueDiffOn ℝ D) {w om : ℝ}
    (hw0 : 0 ≤ w) (hw : w < 2 * π) (hadL : ∀ z ∈ D, ‖adL (F z)‖ ≤ w)
    (hder : EqOn (derivWithin F D) (fun z ↦ khatOp (F z) (conjH (F z) (Y z) (1 / 2))) D) {s : ℝ}
    (hs : s ∈ D) (hYb : ∀ j ≤ m, ‖iteratedDerivWithin j Y D s‖ ≤ om) :
    ∀ k ≤ m, ‖iteratedDerivWithin (k + 1) F D s‖ ≤ foldBound w om (k + 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
  intro hk
  have hom : 0 ≤ om := (norm_nonneg _).trans (hYb 0 (Nat.zero_le _))
  set B := (foldPair w om k).2 with hBdef
  have hB1 : 1 ≤ B := one_le_foldPair w om k
  have hB : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedDerivWithin i F D s‖ ≤ B ^ i := by
    intro i hi1 hik
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    exact ((IH i' (by omega) (by omega)).trans (foldBound_le_foldPair w om hi1 k hik)).trans
      (le_self_pow₀ hB1 (by omega))
  have hFk : ContDiffOn ℝ k F D := hF.of_le (by exact_mod_cast (by omega : k ≤ m + 1))
  have hconj : ∀ n : ℕ, n ≤ m → ContDiffOn ℝ n (fun z ↦ conjH (F z) (Y z) (1 / 2)) D := fun n hn ↦
    ((contDiffOn_evol_comp (hF.of_le (by exact_mod_cast (by omega : n ≤ m + 1))) _).mul
      (hY.of_le (by exact_mod_cast hn))).mul
      (contDiffOn_evol_comp (hF.of_le (by exact_mod_cast (by omega : n ≤ m + 1))) _)
  rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hder hs]
  have h := norm_iteratedDerivWithin_commutatorSeries_comp_le nonnegativeSeries_khatCoeff hFk
    (hconj k hk) hD (fun z hz ↦ (hadL z hz).trans_lt hw) hs (hadL s hs) hw hB
  refine (le_of_eq_of_le (by rfl) h).trans ?_
  rw [foldBound_succ, foldStep]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hc0 : 0 ≤ (k.choose i : ℝ) *
      (i ! * (∑ j ∈ Finset.range (i + 1), iteratedDeriv j (scalarSeries khatCoeff) w) * (2 * B) ^ i) := by
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.range (i + 1)) ↦
      iteratedDeriv_scalarSeries_nonneg nonnegativeSeries_khatCoeff j hw0 hw
    have hB0 : 0 ≤ 2 * B := by linarith
    positivity
  refine mul_le_mul_of_nonneg_left ?_ hc0
  -- the conjugation
  have hFn : ContDiffOn ℝ (k - i : ℕ) F D := hF.of_le (by exact_mod_cast (by omega : k - i ≤ m + 1))
  have hYn : ContDiffOn ℝ (k - i : ℕ) Y D := hY.of_le (by exact_mod_cast (by omega : k - i ≤ m))
  have hc := norm_iteratedFDerivWithin_conjH_comp_le hFn hYn hD (fun z hz ↦ (hadL z hz).trans_lt hw) hs
    (hadL s hs) hw (D := B) (fun i' h1 h2 ↦ by
      rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
      exact hB i' h1 (by omega)) (τ := 1 / 2) (by norm_num [abs_of_pos])
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin] at hc
  refine hc.trans (Finset.sum_le_sum fun l hl ↦ ?_)
  have hl' : l ≤ k - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hcl : 0 ≤ ((k - i).choose l : ℝ) * (l ! * (∑ j ∈ Finset.range (l + 1),
      iteratedDeriv j (scalarSeries expSeriesCoeff) (|(1 / 2 : ℝ)| * w)) * (2 * B) ^ l) := by
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.range (l + 1)) ↦
      iteratedDeriv_scalarSeries_nonneg nonnegativeSeries_expSeriesCoeff j
        (r := |(1 / 2 : ℝ)| * w) (by positivity) (by
          rw [abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]; linarith)
    have hB0 : 0 ≤ 2 * B := by linarith
    positivity
  refine mul_le_mul_of_nonneg_left ?_ hcl
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
  exact hYb _ (by omega)

/-- **Lemma `foldreg` (iv), quantitative, every order.** Let `H ∈ C^m[0, 1]` (`m ≥ 1`) be Hermitian with a cut `a`:
the spectrum of `W(s) = e^{-iH(s)}` lies on `{e^{-iθ} : θ ∈ [a(s), a(s) + w]}`, `0 ≤ w < 2π` (free arc `2π − w`).
Let `F` be the fold (`F(s)` Hermitian with spectrum in `[a(s), a(s) + w]`, `e^{-iF(s)} = W(s)`). If
`‖Ω^{(j)}(s)‖ ≤ ω` for `j ≤ m − 1`, where `Ω = W' W*`, then `‖F^{(j)}(s)‖ ≤ foldBound w ω j` for `1 ≤ j ≤ m`
(derivatives within `[0, 1]`). The bound is explicit, pointwise and independent of the dimension. -/
theorem foldreg_iv_quant_all [NeZero d] (m : ℕ) (hm : 1 ≤ m) (H : ℝ → 𝕄)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) (hsm : ContDiffOn ℝ m H (Icc 0 1)) (a : ℝ → ℝ)
    (ha : ContinuousOn a (Icc (0 : ℝ) 1)) {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (F : ℝ → 𝕄) (hF : ∀ s ∈ Icc (0 : ℝ) 1, (F s).IsHermitian)
    (hwin : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) i, (hF s hs).eigenvalues i ∈ Icc (a s) (a s + w))
    (he : ∀ s ∈ Icc (0 : ℝ) 1, evol (F s) 1 = evol (H s) 1) :
    let W : ℝ → 𝕄 := fun s ↦ evol (H s) 1
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ om : ℝ,
      (∀ j ≤ m - 1, ‖iteratedDerivWithin j (fun z ↦ derivWithin W (Icc 0 1) z * star (W z)) (Icc 0 1) s‖ ≤ om) →
      ∀ j, 1 ≤ j → j ≤ m → ‖iteratedDerivWithin j F (Icc 0 1) s‖ ≤ foldBound w om j := by
  intro W s hs om hom
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hWsm : ContDiffOn ℝ m W (Icc 0 1) :=
    (contDiff_evol_one.of_le (natCast_le_infty _)).comp_contDiffOn hsm
  have hFsm : ContDiffOn ℝ m F (Icc 0 1) :=
    contDiffOn_log_of_window' hw0 hw ha hWsm hF he hwin
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [show m' + 1 - 1 = m' by omega] at hom
  -- `Ω = W' W*` with `W* = e^{iH}`
  set Ω : ℝ → 𝕄 := fun z ↦ derivWithin W (Icc 0 1) z * star (W z) with hΩdef
  set Ω' : ℝ → 𝕄 := fun z ↦ derivWithin W (Icc 0 1) z * evol (H z) (-1) with hΩ'def
  have hΩΩ' : EqOn Ω Ω' (Icc 0 1) := fun z hz ↦ by
    simp only [hΩdef, hΩ'def, W]; rw [star_evol_eq (hH z hz)]
  have hΩ'sm : ContDiffOn ℝ m' Ω' (Icc 0 1) :=
    (hWsm.derivWithin hD (by exact_mod_cast le_rfl)).mul (contDiffOn_evol_comp (hsm.of_le
      (by exact_mod_cast (by omega : m' ≤ m' + 1))) _)
  have hΩsm : ContDiffOn ℝ m' Ω (Icc 0 1) := hΩ'sm.congr hΩΩ'
  set Y : ℝ → 𝕄 := I • Ω with hYdef
  have hYsm : ContDiffOn ℝ m' Y (Icc 0 1) := hΩsm.const_smul I
  have hYb : ∀ j ≤ m', ‖iteratedDerivWithin j Y (Icc 0 1) s‖ ≤ om := fun j hj ↦ by
    rw [hYdef, iteratedDerivWithin_const_smul (h := hD) (hx := hs) I
      ((hΩsm.of_le (by exact_mod_cast hj)) s hs), norm_smul, Complex.norm_I, one_mul]
    exact hom j hj
  have hadL : ∀ z ∈ Icc (0 : ℝ) 1, ‖adL (F z)‖ ≤ w := fun z hz ↦
    norm_adL_le_of_eigenvalues (hF z hz) hw0 fun p q ↦ by
      have hp := hwin z hz p
      have hq := hwin z hz q
      rw [abs_le]
      constructor <;> linarith [hp.1, hp.2, hq.1, hq.2]
  have hder : EqOn (derivWithin F (Icc 0 1)) (fun z ↦ khatOp (F z) (conjH (F z) (Y z) (1 / 2))) (Icc 0 1) :=
    fun z hz ↦ derivWithin_log_eq (hF z hz) ((hadL z hz).trans_lt hw)
      ((hFsm.differentiableOn (by simp)) z hz)
      (fun y hy ↦ (he y hy).symm) hz (hD z hz)
  intro j hj1 hj2
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  exact norm_iteratedDerivWithin_log_le hFsm hYsm hD hw0 hw hadL hder hs hYb k (by omega)

/-- **Theorem `fold` with a dimension-free constant from the walk.** For every `K ≥ 1`, `0 ≤ w < 2π` and `ω` there is
`C` such that, in every dimension: if `H ∈ C^{K+1}[0, 1]` is Hermitian, `F` is its fold for a cut of free arc `2π − w`
(spectrum of `F(s)` in `[a(s), a(s) + w]`, `e^{-iF} = e^{-iH}`), `H = F + 2πQ` (`Q` Hermitian, commuting with `F`,
`e^{2πiQ} = 1`), and `‖Ω^{(j)}‖ ≤ ω` on `[0, 1]` for `j ≤ K` (`Ω = W' W*`, `W = e^{-iH}`), then for every `T ≥ 2` and
every evolution `Ũ_K` of `t ↦ F_K(t/T)`, `‖V(T) − e^{-iH(1)/2} Ũ_K(T−½ ← ½) e^{-iH(0)/2}‖ ≤ C/T^K`. The constant
depends on `K`, the free arc and the derivatives of the walk only (Lemma `foldreg` (iv), `foldreg_iv_quant_all`). -/
theorem thm_fold_dimfree (K : ℕ) (hK : 1 ≤ K) {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) (om : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero d] (H F Q : ℝ → Matrix (Fin d) (Fin d) ℂ)
      (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian),
      ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1) →
      ∀ (a : ℝ → ℝ), ContinuousOn a (Icc (0 : ℝ) 1) →
      ∀ (hF : ∀ s ∈ Icc (0 : ℝ) 1, (F s).IsHermitian),
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1) i, (hF s hs).eigenvalues i ∈ Icc (a s) (a s + w)) →
      (∀ s ∈ Icc (0 : ℝ) 1, evol (F s) 1 = evol (H s) 1) →
      (∀ s ∈ Icc (0 : ℝ) 1, H s = F s + ((2 * π : ℝ) : ℂ) • Q s) →
      (∀ s ∈ Icc (0 : ℝ) 1, (Q s).IsHermitian) →
      (∀ s ∈ Icc (0 : ℝ) 1, Commute (F s) (Q s)) →
      (∀ s ∈ Icc (0 : ℝ) 1, NormedSpace.exp ((2 * π * I : ℂ) • Q s) = 1) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ j ≤ K, ‖iteratedDerivWithin j
        (fun z ↦ derivWithin (fun y ↦ evol (H y) 1) (Icc 0 1) z * star (evol (H z) 1)) (Icc 0 1) s‖ ≤ om) →
      ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → Matrix (Fin d) (Fin d) ℂ,
        IsEvolution (fun t ↦ corrGen F (PhiOn (Icc 0 1) F) K (1 / T) (t / T)) U 0 T →
        ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) -
          evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U (1 / 2))) * evol (H 0) (1 / 2)‖ ≤
            C / T ^ K := by
  set b : ℝ := ∑ j ∈ Finset.range (K + 2), |foldBound w om j| with hbdef
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨C, hC0, hC⟩ := fold_global_dimfree K hw hw0 hb0
  refine ⟨C, hC0, ?_⟩
  intro d _ H F Q hH hsm a ha hF hwin he hHF hQh hFQ hQ hom T hT U hU
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hWsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) (fun s ↦ evol (H s) 1) (Icc 0 1) :=
    (contDiff_evol_one.of_le (natCast_le_infty _)).comp_contDiffOn hsm
  have hFsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) F (Icc 0 1) :=
    contDiffOn_log_of_window hw0 hw ha hWsm hF he hwin
  have hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q,
      |(hF s hs).eigenvalues p - (hF s hs).eigenvalues q| ≤ w := by
    intro s hs p q
    have hp := hwin s hs p
    have hq := hwin s hs q
    rw [abs_le]
    constructor <;> linarith [hp.1, hp.2, hq.1, hq.2]
  have hb : ∀ j, 1 ≤ j → j ≤ K + 1 → ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin j F (Icc 0 1) y‖ ≤ b := by
    intro j hj1 hj2 y hy
    have h := foldreg_iv_quant_all (K + 1) (by omega) H hH hsm a ha hw0 hw F hF hwin he y hy om
      (fun j' hj' ↦ hom y hy j' (by omega)) j hj1 hj2
    exact h.trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun j ↦ |foldBound w om j|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr (by omega))))
  exact hC d H F Q hF hwidth hFsm hb hHF hQh hFQ hQ T hT U hU

end RoundedClocksExt
