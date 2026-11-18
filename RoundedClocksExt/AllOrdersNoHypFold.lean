/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersWalkDeriv
public import RoundedClocksExt.AllOrdersSwitchEvol

/-!
# Corollary `nohyp` with the folds constructed (resonance.tex)

`cor_nohyp_evol` took per-cell folds `F_j` and a bound `b` on their derivatives as data. Here they are built.
On cell `j` the window `[a_j, a_j + w]`, `w = 2π − π/d`, is constant (`cor_nohyp_windows`), so the fold is one
explicit function on the whole cell:
`windowFold a w H s = μ + i log(e^{iμ} e^{-iH(s)})`, `μ = a + w/2`,
where `log` is the earlier paper's principal-logarithm integral (`walkLogIntegral`, cited). No local patching is
needed: the chords of `e^{iμ} e^{-iH(s)} = e^{-i(F(s) − μ)}` are invertible at every point, since `‖F(s) − μ‖ ≤ w/2 < π`.

* `foldreg_iv_quant_on`, `norm_iteratedDerivWithin_walkOmega_le_on`: Lemma `foldreg` (iv), quantitative, on any
  set `D` with unique derivatives (the `[0, 1]` versions are `foldreg_iv_quant_all` and
  `norm_iteratedDerivWithin_walkOmega_le`).
* `windowFold_spec`: at every point the window fold is the centered pointwise fold of `exists_fold_pointwise_centered`.
* `contDiffOn_windowFold`: the window fold is as smooth as `H`.
* `nohypBound`: the explicit bound on the fold derivatives in terms of `d`, `K`, `‖H‖∞ ≤ R`, `‖H^{(m)}‖∞ ≤ b`.
* **`cor_nohyp`**: Corollary `nohyp` as displayed, with the folds and their derivative bound constructed.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff Nat
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## Lemma `foldreg` (iv) on any set -/

theorem norm_iteratedDerivWithin_walkOmega_le_on [NeZero d] {D : Set ℝ} (hD : UniqueDiffOn ℝ D) (H : ℝ → 𝕄)
    (hH : ∀ s ∈ D, (H s).IsHermitian) (m : ℕ)
    (hsm : ContDiffOn ℝ (m + 1 : ℕ) H D) {R : ℝ} (hR : ∀ z ∈ D, ‖H z‖ ≤ R) {s : ℝ}
    (hs : s ∈ D) {b : ℝ} (hb : ∀ i, 1 ≤ i → i ≤ m + 1 → ‖iteratedDerivWithin i H D s‖ ≤ b) :
    ∀ k ≤ m, ‖iteratedDerivWithin k
      (fun z ↦ derivWithin (fun y ↦ evol (H y) 1) D z * star (evol (H z) 1)) D s‖ ≤
        walkBound R b k := by
  intro k hk
  set N := walkN R with hNdef
  have hNpos : 0 < N := walkN_pos R
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  have hNR : R / π < N := lt_walkN
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR s hs)
  set c : ℂ := (-I) / (N : ℂ) with hcdef
  have hcn : ‖c‖ = 1 / N := by
    rw [hcdef, norm_div, norm_neg, Complex.norm_I, Complex.norm_natCast]
  set X : ℝ → 𝕄 := fun z ↦ c • H z with hXdef
  have hadX : ∀ z ∈ D, ‖adL (X z)‖ ≤ 2 * R / N := fun z hz ↦ by
    refine (norm_adL_le _).trans ?_
    rw [hXdef]; simp only
    rw [norm_smul, hcn]
    have := hR z hz
    rw [show 2 * R / (N:ℝ) = 2 * (1 / N * R) by ring]
    gcongr
  have hr : 2 * R / N < 2 * π := by
    rw [div_lt_iff₀ (by linarith)]
    rw [div_lt_iff₀ Real.pi_pos] at hNR
    nlinarith
  -- `Ω` as the series, on `D`
  have hEq : EqOn (fun z ↦ derivWithin (fun y ↦ evol (H y) 1) D z * star (evol (H z) 1))
      (fun z ↦ (-I) • commutatorSeries (walkCoeff N) (X z) (derivWithin H D z)) D :=
    fun z hz ↦ walkOmega_eq (hH z hz) ((hsm.differentiableOn (by simp)) z hz) (hD z hz) hNpos
      ((hadX z hz).trans_lt hr)
  rw [iteratedDerivWithin_congr hEq hs]
  have hXsm : ContDiffOn ℝ (m + 1 : ℕ) X D := hsm.const_smul c
  have hH'sm : ContDiffOn ℝ m (derivWithin H D) D :=
    hsm.derivWithin hD (by exact_mod_cast le_rfl)
  have hser : ContDiffOn ℝ k (fun z ↦ commutatorSeries (walkCoeff N) (X z) (derivWithin H D z))
      D :=
    contDiffOn_commutatorSeries_comp (nonnegativeSeries_walkCoeff N)
      (hXsm.of_le (by exact_mod_cast (by omega : k ≤ m + 1))) (hH'sm.of_le (by exact_mod_cast hk))
      (fun z hz ↦ (hadX z hz).trans_lt hr)
  show ‖iteratedDerivWithin k ((-I) • fun z ↦ commutatorSeries (walkCoeff N) (X z)
    (derivWithin H D z)) D s‖ ≤ _
  rw [iteratedDerivWithin_const_smul (h := hD) (hx := hs) (-I) (hser s hs), norm_smul, norm_neg,
    Complex.norm_I, one_mul]
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 1 le_rfl (by omega))
  set B := max 1 b with hBdef
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedDerivWithin i X D s‖ ≤ B ^ i := by
    intro i hi1 hik
    have e : iteratedDerivWithin i X D s = c • iteratedDerivWithin i H D s :=
      iteratedDerivWithin_const_smul (h := hD) (hx := hs) c
        ((hsm.of_le (by exact_mod_cast (by omega : i ≤ m + 1))) s hs)
    rw [e, norm_smul, hcn]
    have h1 := hb i hi1 (by omega)
    calc 1 / (N : ℝ) * ‖iteratedDerivWithin i H D s‖ ≤ 1 * b := by
          gcongr
          · exact (div_le_one (by linarith)).mpr hN1
      _ ≤ B := by rw [one_mul]; exact le_max_right _ _
      _ ≤ B ^ i := le_self_pow₀ hB1 (by omega)
  have h := norm_iteratedDerivWithin_commutatorSeries_comp_le (nonnegativeSeries_walkCoeff N)
    (hXsm.of_le (by exact_mod_cast (by omega : k ≤ m + 1))) (hH'sm.of_le (by exact_mod_cast hk)) hD
    (fun z hz ↦ (hadX z hz).trans_lt hr) hs (hadX s hs) hr hB
  refine h.trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hc0 : 0 ≤ (k.choose i : ℝ) * (i ! * (∑ j ∈ Finset.range (i + 1),
      iteratedDeriv j (scalarSeries (walkCoeff N)) (2 * R / N)) * (2 * B) ^ i) := by
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.range (i + 1)) ↦
      iteratedDeriv_scalarSeries_nonneg (nonnegativeSeries_walkCoeff N) j
        (r := 2 * R / N) (by positivity) hr
    have : 0 ≤ 2 * B := by linarith
    positivity
  refine mul_le_mul_of_nonneg_left ?_ hc0
  rw [← iteratedDerivWithin_succ']
  exact hb _ (by omega) (by omega)

/-- **Lemma `foldreg` (iv), quantitative, on a set `D`.** If `F` is a `C^m` Hermitian logarithm of `W = e^{-iH}` on `D`
with `‖ad_F‖ ≤ w < 2π`, and `‖Ω^{(j)}(s)‖ ≤ ω` for `j ≤ m − 1`, `Ω = W' W*`, then `‖F^{(j)}(s)‖ ≤ foldBound w ω j`
for `1 ≤ j ≤ m`. -/
theorem foldreg_iv_quant_on [NeZero d] (m : ℕ) (hm : 1 ≤ m) {D : Set ℝ} (hD : UniqueDiffOn ℝ D)
    (H : ℝ → 𝕄) (hH : ∀ s ∈ D, (H s).IsHermitian) (hsm : ContDiffOn ℝ m H D) {w : ℝ}
    (hw0 : 0 ≤ w) (hw : w < 2 * π) (F : ℝ → 𝕄) (hF : ∀ s ∈ D, (F s).IsHermitian)
    (hFsm : ContDiffOn ℝ m F D) (hadL : ∀ z ∈ D, ‖adL (F z)‖ ≤ w)
    (he : ∀ s ∈ D, evol (F s) 1 = evol (H s) 1) {s : ℝ} (hs : s ∈ D) {om : ℝ}
    (hom : ∀ j ≤ m - 1, ‖iteratedDerivWithin j
      (fun z ↦ derivWithin (fun y ↦ evol (H y) 1) D z * star (evol (H z) 1)) D s‖ ≤ om) :
    ∀ j, 1 ≤ j → j ≤ m → ‖iteratedDerivWithin j F D s‖ ≤ foldBound w om j := by
  have hWsm : ContDiffOn ℝ m (fun s ↦ evol (H s) 1) D :=
    (contDiff_evol_one.of_le (natCast_le_infty _)).comp_contDiffOn hsm
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [show m' + 1 - 1 = m' by omega] at hom
  set Ω : ℝ → 𝕄 := fun z ↦ derivWithin (fun y ↦ evol (H y) 1) D z * star (evol (H z) 1) with hΩdef
  set Ω' : ℝ → 𝕄 := fun z ↦ derivWithin (fun y ↦ evol (H y) 1) D z * evol (H z) (-1) with hΩ'def
  have hΩΩ' : EqOn Ω Ω' D := fun z hz ↦ by
    simp only [hΩdef, hΩ'def]; rw [star_evol_eq (hH z hz)]
  have hΩ'sm : ContDiffOn ℝ m' Ω' D :=
    (hWsm.derivWithin hD (by exact_mod_cast le_rfl)).mul (contDiffOn_evol_comp (hsm.of_le
      (by exact_mod_cast (by omega : m' ≤ m' + 1))) _)
  have hΩsm : ContDiffOn ℝ m' Ω D := hΩ'sm.congr hΩΩ'
  set Y : ℝ → 𝕄 := I • Ω with hYdef
  have hYsm : ContDiffOn ℝ m' Y D := hΩsm.const_smul I
  have hYb : ∀ j ≤ m', ‖iteratedDerivWithin j Y D s‖ ≤ om := fun j hj ↦ by
    rw [hYdef, iteratedDerivWithin_const_smul (h := hD) (hx := hs) I
      ((hΩsm.of_le (by exact_mod_cast hj)) s hs), norm_smul, Complex.norm_I, one_mul]
    exact hom j hj
  have hder : EqOn (derivWithin F D) (fun z ↦ khatOp (F z) (conjH (F z) (Y z) (1 / 2))) D :=
    fun z hz ↦ derivWithin_log_eq (hF z hz) ((hadL z hz).trans_lt hw)
      ((hFsm.differentiableOn (by simp)) z hz)
      (fun y hy ↦ (he y hy).symm) hz (hD z hz)
  intro j hj1 hj2
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  exact norm_iteratedDerivWithin_log_le hFsm hYsm hD hw0 hw hadL hder hs hYb k (by omega)

/-! ## The fold along a constant window -/

/-- **The fold of `H` along the constant window `[a, a + w]`**: `μ + i log(e^{iμ} e^{-iH(s)})`, `μ = a + w/2`, with the
earlier paper's principal-logarithm integral. -/
def windowFold (a w : ℝ) (H : ℝ → 𝕄) (s : ℝ) : 𝕄 :=
  (((a + w / 2 : ℝ)) : ℂ) • (1 : 𝕄) +
    I • walkLogIntegral (Complex.exp (I * ((a + w / 2 : ℝ) : ℂ)) • evol (H s) 1)

/-- **Lemma `foldreg` (i) for the window fold.** If every eigenvalue of `H(s)` lies in `[a, a + w]` modulo `2π`,
`0 ≤ w < 2π`, then `F = windowFold a w H s` is the centered pointwise fold: `H(s) = F + 2πQ` (`Q` Hermitian, commuting
with `F`, `e^{2πiQ} = 1`), `‖ad_F‖ ≤ w`, `‖F − (a + w/2)‖ ≤ w/2`, `F` Hermitian of width `≤ w`. -/
theorem windowFold_spec [NeZero d] {H : ℝ → 𝕄} {s : ℝ} (hA : (H s).IsHermitian) {a w : ℝ} (hw0 : 0 ≤ w)
    (hw : w < 2 * π) (hcut : ∀ p, ∃ k : ℤ, hA.eigenvalues p - 2 * π * k ∈ Icc a (a + w)) :
    ∃ Q : 𝕄, H s = windowFold a w H s + ((2 * π : ℝ) : ℂ) • Q ∧ Q.IsHermitian ∧
      Commute (windowFold a w H s) Q ∧ NormedSpace.exp ((2 * π * I : ℂ) • Q) = 1 ∧
      ‖adL (windowFold a w H s)‖ ≤ w ∧
      ‖windowFold a w H s - (((a + w / 2 : ℝ)) : ℂ) • (1 : 𝕄)‖ ≤ w / 2 ∧
      ∃ hF : (windowFold a w H s).IsHermitian, ∀ p q, |hF.eigenvalues p - hF.eigenvalues q| ≤ w := by
  obtain ⟨F', Q, hAQ, hQh, hFQ, hQ, had, hcen, hF', hwid⟩ := exists_fold_pointwise_centered hA hw0 hcut
  have hcenH : (F' - (((a + w / 2 : ℝ)) : ℂ) • (1 : 𝕄)).IsHermitian :=
    hF'.sub (by simpa using isHermitian_real_smul (a + w / 2) (Matrix.isHermitian_one))
  have h1 : evol (H s) 1 = evol F' 1 := by rw [hAQ]; exact evol_fold_one F' Q hFQ hQ
  have hFF' : windowFold a w H s = F' := by
    unfold windowFold
    rw [h1, exp_smul_evol_one, walkLogIntegral_evol hcenH (by linarith [hcen]), smul_smul,
      show I * -I = 1 by rw [mul_neg, I_mul_I, neg_neg], one_smul]
    abel
  rw [hFF']
  exact ⟨Q, hAQ, hQh, hFQ, hQ, had, hcen, hF', hwid⟩

/-- **Lemma `foldreg` (iv), qualitative, for the window fold**: on a set where the window holds, the window fold is as
smooth as `H` (`walkLogIntegral` is `C^∞` near every point with invertible chords). -/
theorem contDiffOn_windowFold [NeZero d] {H : ℝ → 𝕄} {D : Set ℝ} {n : ℕ}
    (hsm : ContDiffOn ℝ n H D) {a w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hH : ∀ s ∈ D, (H s).IsHermitian)
    (hcut : ∀ s (hs : s ∈ D) p, ∃ k : ℤ, (hH s hs).eigenvalues p - 2 * π * k ∈ Icc a (a + w)) :
    ContDiffOn ℝ n (windowFold a w H) D := by
  intro s hs
  obtain ⟨Q, hAQ, -, hFQ, hQ, -, hcen, hF, -⟩ := windowFold_spec (hH s hs) hw0 hw (hcut s hs)
  have hcenH : (windowFold a w H s - (((a + w / 2 : ℝ)) : ℂ) • (1 : 𝕄)).IsHermitian :=
    hF.sub (by simpa using isHermitian_real_smul (a + w / 2) (Matrix.isHermitian_one))
  have hV0 : Complex.exp (I * ((a + w / 2 : ℝ) : ℂ)) • evol (H s) 1 =
      evol (windowFold a w H s - (((a + w / 2 : ℝ)) : ℂ) • (1 : 𝕄)) 1 := by
    rw [← exp_smul_evol_one]
    congr 1
    calc evol (H s) 1 = evol (windowFold a w H s + ((2 * π : ℝ) : ℂ) • Q) 1 := by rw [← hAQ]
      _ = evol (windowFold a w H s) 1 := evol_fold_one _ Q hFQ hQ
  have hchord : ∀ u ∈ Icc (0 : ℝ) 1,
      IsUnit (1 + u • (Complex.exp (I * ((a + w / 2 : ℝ) : ℂ)) • evol (H s) 1 - 1)) := by
    intro u hu
    rw [hV0]
    exact Prose.isUnit_walkLogChord_of_centered hcenH (by linarith) hu
  have hlog := contDiffAt_walkLogIntegral hchord
  have hVsm : ContDiffWithinAt ℝ n (fun s ↦ Complex.exp (I * ((a + w / 2 : ℝ) : ℂ)) • evol (H s) 1) D s :=
    (((contDiff_evol_one.of_le (natCast_le_infty n)).comp_contDiffOn hsm) s hs).const_smul _
  exact contDiffWithinAt_const.add
    (((hlog.of_le (natCast_le_infty n)).comp_contDiffWithinAt s hVsm).const_smul I)

/-! ## Corollary `nohyp` -/

/-- **The bound of Corollary `nohyp` on the fold derivatives**: `‖F_j^{(m)}‖ ≤ nohypBound d K R b` for `1 ≤ m ≤ K + 1`,
from the free arc `π/d`, `‖H‖∞ ≤ R` and `‖H^{(i)}‖∞ ≤ b` (`1 ≤ i ≤ K + 1`), through Lemma `foldreg` (iv). -/
def nohypBound (d K : ℕ) (R b : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (K + 2),
    |foldBound (2 * π - π / d) (∑ k ∈ Finset.range (K + 1), |walkBound R b k|) j|

theorem nohypBound_nonneg (d K : ℕ) (R b : ℝ) : 0 ≤ nohypBound d K R b :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem cellSample_mem_cellInt {T : ℕ} (hT : 2 ≤ T) (j : ℕ) : cellSample T j ∈ cellInt T j := by
  have hTpos : (0 : ℝ) < T := by have : (2 : ℝ) ≤ T := by exact_mod_cast hT
                                 linarith
  unfold cellInt
  have : (0 : ℝ) < 1 / (2 * T) := by positivity
  constructor <;> linarith

/-- **Corollary `nohyp` of resonance.tex, with the folds constructed.** Let `H ∈ C^{K+1}[0, 1]` be Hermitian of
dimension `d`, `‖H‖ ≤ R`, `‖H^{(i)}‖ ≤ b` (`1 ≤ i ≤ K + 1`), `‖H'‖ ≤ L` on `[0, 1]`, and `L/T ≤ π/(2d)`. Then there
are windows `[a_j, a_j + (2π − π/d)]` containing the spectrum of every `H(s)`, `s ∈ I_j`, modulo `2π`; the folds
`F_j = windowFold a_j (2π − π/d) H` are, on `I_j`, Hermitian logarithms of `e^{-iH}` with `H = F_j + 2πQ`, of width
`≤ 2π − π/d`, `C^{K+1}`, with `‖F_j^{(m)}‖ ≤ nohypBound d K R b` (`1 ≤ m ≤ K + 1`); and for every evolution `Ucell` of the
piecewise generator `(F_j)_K(t/T)`,
`‖V(T) − e^{-iH(1)/2} Ucell(T−½ ← ½) e^{-iH(0)/2}‖ ≤ T^{-K} C_K(2π − π/d, nohypBound d K R b)`. -/
theorem cor_nohyp [NeZero d] (K : ℕ) (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1)) {R b L : ℝ}
    (hR : ∀ z ∈ Icc (0 : ℝ) 1, ‖H z‖ ≤ R)
    (hb : ∀ i, 1 ≤ i → i ≤ K + 1 → ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin i H (Icc 0 1) y‖ ≤ b)
    (hL : ∀ y ∈ Icc (0 : ℝ) 1, ‖derivWithin H (Icc 0 1) y‖ ≤ L) (T : ℕ) (hT : 2 ≤ T)
    (hLT : L / T ≤ π / (2 * d)) :
    ∃ a : Fin (T - 1) → ℝ,
      (∀ (j : Fin (T - 1)) s (hs : s ∈ cellInt T j) p, ∃ k : ℤ,
        (hH s (Ioo_subset_Icc_self (cellInt_subset_Ioo hT j.isLt hs))).eigenvalues p - 2 * π * k ∈
          Icc (a j) (a j + (2 * π - π / d))) ∧
      (∀ (j : Fin (T - 1)), ∀ s ∈ cellInt T j, ∃ Q : 𝕄,
        H s = windowFold (a j) (2 * π - π / d) H s + ((2 * π : ℝ) : ℂ) • Q ∧ Q.IsHermitian ∧
        Commute (windowFold (a j) (2 * π - π / d) H s) Q ∧ NormedSpace.exp ((2 * π * I : ℂ) • Q) = 1 ∧
        ∃ hF : (windowFold (a j) (2 * π - π / d) H s).IsHermitian,
          ∀ p q, |hF.eigenvalues p - hF.eigenvalues q| ≤ 2 * π - π / d) ∧
      (∀ j : Fin (T - 1), ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞)
        (windowFold (a j) (2 * π - π / d) H) (cellInt T j)) ∧
      (∀ (j : Fin (T - 1)) m, 1 ≤ m → m ≤ K + 1 → ∀ y ∈ cellInt T j,
        ‖iteratedDerivWithin m (windowFold (a j) (2 * π - π / d) H) (cellInt T j) y‖ ≤ nohypBound d K R b) ∧
      ∀ Hc U : ℝ → 𝕄,
        (∀ j : Fin (T - 1), ∀ t ∈ Ico (((j : ℕ) : ℝ) + 1 / 2) (((j : ℕ) : ℝ) + 3 / 2),
          Hc t = corrGen (windowFold (a j) (2 * π - π / d) H)
            (PhiOn (cellInt T j) (windowFold (a j) (2 * π - π / d) H)) K (1 / T) (t / T)) →
        IsEvolution Hc U 0 T →
        ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) -
            evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U (1 / 2))) * evol (H 0) (1 / 2)‖ ≤
          (1 / (T : ℝ)) ^ K * locConst K (2 * π - π / d) (nohypBound d K R b) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  set w : ℝ := 2 * π - π / d with hwdef
  have hw : w < 2 * π := by
    have : 0 < π / d := by positivity
    linarith
  have hw0 : 0 ≤ w := by
    have : π / d ≤ π := by
      rw [div_le_iff₀ hdpos]
      have : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
      nlinarith [Real.pi_pos]
    linarith [Real.pi_pos]
  have hsub : ∀ j : Fin (T - 1), cellInt T j ⊆ Icc (0 : ℝ) 1 := fun j ↦
    (cellInt_subset_Ioo hT j.isLt).trans Ioo_subset_Icc_self
  have hsm1 : ContDiffOn ℝ 1 H (Icc 0 1) := hsm.of_le (by exact_mod_cast (by omega : 1 ≤ K + 1))
  choose a ha using cor_nohyp_windows H hH hsm1 hL T hT hLT
  set F : Fin (T - 1) → ℝ → 𝕄 := fun j ↦ windowFold (a j) w H with hFdef
  have hHD : ∀ j : Fin (T - 1), ∀ s ∈ cellInt T j, (H s).IsHermitian := fun j s hs ↦ hH s (hsub j hs)
  have hspec : ∀ (j : Fin (T - 1)) s (hs : s ∈ cellInt T j), ∃ Q : 𝕄,
      H s = F j s + ((2 * π : ℝ) : ℂ) • Q ∧ Q.IsHermitian ∧ Commute (F j s) Q ∧
      NormedSpace.exp ((2 * π * I : ℂ) • Q) = 1 ∧ ‖adL (F j s)‖ ≤ w ∧
      ‖F j s - (((a j + w / 2 : ℝ)) : ℂ) • (1 : 𝕄)‖ ≤ w / 2 ∧
      ∃ hF : (F j s).IsHermitian, ∀ p q, |hF.eigenvalues p - hF.eigenvalues q| ≤ w :=
    fun j s hs ↦ windowFold_spec (hHD j s hs) hw0 hw (ha j s hs)
  have hFh : ∀ j : Fin (T - 1), ∀ s ∈ cellInt T j, (F j s).IsHermitian := fun j s hs ↦ by
    obtain ⟨-, -, -, -, -, -, -, hF, -⟩ := hspec j s hs
    exact hF
  have hwidth : ∀ (j : Fin (T - 1)) s (hs : s ∈ cellInt T j) p q,
      |(hFh j s hs).eigenvalues p - (hFh j s hs).eigenvalues q| ≤ w := fun j s hs p q ↦ by
    obtain ⟨-, -, -, -, -, -, -, hF, hwid⟩ := hspec j s hs
    exact hwid p q
  have hadL : ∀ j : Fin (T - 1), ∀ s ∈ cellInt T j, ‖adL (F j s)‖ ≤ w := fun j s hs ↦ by
    obtain ⟨-, -, -, -, -, had, -⟩ := hspec j s hs
    exact had
  have he : ∀ j : Fin (T - 1), ∀ s ∈ cellInt T j, evol (F j s) 1 = evol (H s) 1 := fun j s hs ↦ by
    obtain ⟨Q, hAQ, -, hFQ, hQ, -⟩ := hspec j s hs
    calc evol (F j s) 1 = evol (F j s + ((2 * π : ℝ) : ℂ) • Q) 1 := (evol_fold_one _ Q hFQ hQ).symm
      _ = evol (H s) 1 := by rw [← hAQ]
  have hFsm : ∀ j : Fin (T - 1), ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) (F j) (cellInt T j) :=
    fun j ↦ contDiffOn_windowFold (hsm.mono (hsub j)) hw0 hw (hHD j) (ha j)
  -- the derivative bound, through `foldreg` (iv) on the cell
  have hFb : ∀ (j : Fin (T - 1)) m, 1 ≤ m → m ≤ K + 1 → ∀ y ∈ cellInt T j,
      ‖iteratedDerivWithin m (F j) (cellInt T j) y‖ ≤ nohypBound d K R b := by
    intro j m hm1 hm2 y hy
    have hD := uniqueDiffOn_cellInt hT (j : ℕ)
    have hint : cellInt T j ⊆ interior (Icc (0 : ℝ) 1) := by
      rw [interior_Icc]; exact cellInt_subset_Ioo hT j.isLt
    have hbD : ∀ i, 1 ≤ i → i ≤ K + 1 → ‖iteratedDerivWithin i H (cellInt T j) y‖ ≤ b := by
      intro i hi1 hi2
      rw [iteratedDerivWithin_eq_of_subset_interior hD (uniqueDiffOn_Icc zero_lt_one) hint
        (hsm.of_le (by exact_mod_cast hi2)) hy]
      exact hb i hi1 hi2 y (hsub j hy)
    have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR y (hsub j hy))
    have hom := norm_iteratedDerivWithin_walkOmega_le_on hD H (hHD j) K (hsm.mono (hsub j))
      (fun z hz ↦ hR z (hsub j hz)) hy hbD
    have h := foldreg_iv_quant_on (K + 1) (by omega) hD H (hHD j) (hsm.mono (hsub j)) hw0 hw (F j)
      (hFh j) (hFsm j) (hadL j) (he j) hy
      (om := ∑ k ∈ Finset.range (K + 1), |walkBound R b k|) (fun k hk ↦ (hom k (by omega)).trans
        ((le_abs_self _).trans (Finset.single_le_sum (f := fun k ↦ |walkBound R b k|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr (by omega))))) m hm1 hm2
    refine h.trans ((le_abs_self _).trans ?_)
    exact Finset.single_le_sum (f := fun j ↦ |foldBound w (∑ k ∈ Finset.range (K + 1), |walkBound R b k|) j|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr (by omega))
  -- the integer shifts at the samples
  choose Qs hQs using fun j : Fin (T - 1) ↦ hspec j (cellSample T j) (cellSample_mem_cellInt hT j)
  refine ⟨a, ha, fun j s hs ↦ ?_, hFsm, hFb, fun Hc U hHc hU ↦ ?_⟩
  · obtain ⟨Q, hAQ, hQh, hFQ, hQ, -, -, hF, hwid⟩ := hspec j s hs
    exact ⟨Q, hAQ, hQh, hFQ, hQ, hF, hwid⟩
  · have h := prop_switch_evol K H (hH 0 (by norm_num)) (hH 1 (by norm_num)) T hT F (fun j _ ↦ Qs j)
      (fun _ ↦ w) (fun _ ↦ nohypBound d K R b) (fun _ ↦ hw) (fun _ ↦ hw0) (fun _ ↦ nohypBound_nonneg d K R b)
      hFh hwidth hFsm hFb (fun j ↦ (hQs j).1) (fun j ↦ (hQs j).2.2.1) (fun j ↦ (hQs j).2.2.2.1) Hc U hHc hU
    exact h.trans (pow_mul_sum_const_le (by omega) K (locConst_nonneg K _ _))

end RoundedClocksExt
