/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersQuantSeries
public import RoundedClocksExt.AllOrdersQuantIntegral
public import RoundedClocksExt.AllOrdersInterval

/-!
# Derivative bounds for the jet generators `genJet` with dimension-free constants

Sixth brick of the dimension-free constants (FORKS F17). The generators of the Dyson coefficients, read
as functions of the jet point `p = (X, table)` (`genJet N m (p, σ) = e^{iσX} vJet(table, m, σ) e^{-iσX}`,
`AllOrdersInterval`), are the conjugation of a LINEAR function of `p` by `e^{iσ p.1}`. On the open set
`‖ad_X‖ < 2π`, with `‖ad_X‖ ≤ w` at the point, the conjugation bound
`norm_iteratedFDerivWithin_conjH_comp_le` with `H = fst` (`‖D^i fst‖ ≤ 1`) and `Y = vJet` (linear, with
`‖Y‖ ≤ vJetCoeffSum m σ`) gives `‖D^k_p genJet N m (p, σ)‖ ≤ Σ_{i≤k} C(k,i) i! (Σ_{j≤i} exp^{(j)}(|σ| w)) 2ⁱ ·
vJetBound(k-i)`, with `vJetBound 0 = ‖vJet(table, m, σ)‖` and `vJetBound j = (vJetCoeffSum m σ)^j`
(`norm_iteratedFDeriv_genJet_le`). Nothing depends on the dimension.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## The jet map `vJet` is linear in the table -/

theorem jetGet_add {N : ℕ} (x y : Fin N → Fin N → 𝕄) (l k : ℕ) :
    jetGet (x + y) l k = jetGet x l k + jetGet y l k := by
  unfold jetGet
  split_ifs <;> simp

theorem jetGet_smul {N : ℕ} (r : ℝ) (x : Fin N → Fin N → 𝕄) (l k : ℕ) :
    jetGet (r • x) l k = r • jetGet x l k := by
  unfold jetGet
  split_ifs <;> simp

theorem norm_jetGet_le {N : ℕ} (x : Fin N → Fin N → 𝕄) (l k : ℕ) : ‖jetGet x l k‖ ≤ ‖x‖ := by
  unfold jetGet
  split_ifs with h
  · exact (norm_le_pi_norm (x ⟨l, h.1⟩) ⟨k, h.2⟩).trans (norm_le_pi_norm x ⟨l, h.1⟩)
  · simp

/-- `|σ|^m/m! + Σ_{l=1}^m |σ|^{m-l}/(m-l)!`, the operator norm bound of `table ↦ vJet table m σ`. -/
def vJetCoeffSum (m : ℕ) (σ : ℝ) : ℝ :=
  |σ| ^ m / m.factorial + ∑ l ∈ Finset.Icc 1 m, |σ| ^ (m - l) / (m - l).factorial

theorem vJetCoeffSum_nonneg (m : ℕ) (σ : ℝ) : 0 ≤ vJetCoeffSum m σ := by
  unfold vJetCoeffSum
  positivity

theorem norm_vJet_le {N : ℕ} (x : Fin N → Fin N → 𝕄) (m : ℕ) (σ : ℝ) :
    ‖vJet x m σ‖ ≤ vJetCoeffSum m σ * ‖x‖ := by
  unfold vJet vJetCoeffSum
  rw [add_mul, Finset.sum_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun l _ ↦ ?_)))
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    gcongr
    exact norm_jetGet_le x 0 m
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    gcongr
    exact norm_jetGet_le x l (m - l)

/-- The table with the `(0, 0)` entry (the value `H(s)` itself, never read by `vJet` for `m ≥ 1`) set to
zero: the generator bounds depend on the table only through `‖zeroHead table‖`, i.e. on the derivatives of
order `≥ 1` of `H` and on the corrections, as in the note. -/
def zeroHead {N : ℕ} (x : Fin N → Fin N → 𝕄) : Fin N → Fin N → 𝕄 :=
  fun l k ↦ if (l : ℕ) = 0 ∧ (k : ℕ) = 0 then 0 else x l k

theorem jetGet_zeroHead {N : ℕ} (x : Fin N → Fin N → 𝕄) {l k : ℕ} (h : ¬(l = 0 ∧ k = 0)) :
    jetGet (zeroHead x) l k = jetGet x l k := by
  unfold jetGet
  split_ifs with h1
  · show (if ((⟨l, h1.1⟩ : Fin N) : ℕ) = 0 ∧ ((⟨k, h1.2⟩ : Fin N) : ℕ) = 0 then (0 : 𝕄)
      else x ⟨l, h1.1⟩ ⟨k, h1.2⟩) = x ⟨l, h1.1⟩ ⟨k, h1.2⟩
    exact if_neg h
  · rfl

theorem vJet_zeroHead {N : ℕ} (x : Fin N → Fin N → 𝕄) {m : ℕ} (hm : 1 ≤ m) (σ : ℝ) :
    vJet (zeroHead x) m σ = vJet x m σ := by
  unfold vJet
  rw [jetGet_zeroHead x (by omega)]
  congr 1
  exact Finset.sum_congr rfl fun l hl ↦ by
    rw [jetGet_zeroHead x (by have := (Finset.mem_Icc.mp hl).1; omega)]

/-- For `m ≥ 1`, `‖vJet x m σ‖ ≤ vJetCoeffSum m σ · ‖zeroHead x‖` (the entry `(0,0)` does not enter). -/
theorem norm_vJet_le' {N : ℕ} (x : Fin N → Fin N → 𝕄) {m : ℕ} (hm : 1 ≤ m) (σ : ℝ) :
    ‖vJet x m σ‖ ≤ vJetCoeffSum m σ * ‖zeroHead x‖ := by
  rw [← vJet_zeroHead x hm σ]
  exact norm_vJet_le (zeroHead x) m σ

/-- `p ↦ vJet p.2 m σ` as a real continuous linear map on the jet space, of norm `≤ vJetCoeffSum m σ`. -/
theorem exists_vJet_clm (N m : ℕ) (σ : ℝ) :
    ∃ L : RCLM (𝕄 × (Fin N → Fin N → 𝕄)) 𝕄, (∀ p, L p = vJet p.2 m σ) ∧ ‖L‖ ≤ vJetCoeffSum m σ :=
  ⟨LinearMap.mkContinuous
    { toFun := fun p ↦ vJet p.2 m σ
      map_add' := fun x y ↦ by
        simp only [vJet, Prod.snd_add, jetGet_add, smul_add, Finset.sum_add_distrib]
        abel
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply, vJet, Prod.smul_snd, jetGet_smul, Finset.smul_sum, smul_add]
        congr 1
        · rw [smul_comm]
        · exact Finset.sum_congr rfl fun l _ ↦ by rw [smul_comm] }
    (vJetCoeffSum m σ) (fun p ↦ by
      show ‖vJet p.2 m σ‖ ≤ vJetCoeffSum m σ * ‖p‖
      exact (norm_vJet_le p.2 m σ).trans
        (mul_le_mul_of_nonneg_left (norm_snd_le p) (vJetCoeffSum_nonneg m σ))),
    fun p ↦ rfl, LinearMap.mkContinuous_norm_le _ (vJetCoeffSum_nonneg m σ) _⟩

/-- The projection `p ↦ p.1` as a real continuous linear map of norm `≤ 1`. -/
theorem exists_fst_clm (N : ℕ) :
    ∃ L : RCLM (𝕄 × (Fin N → Fin N → 𝕄)) 𝕄, (∀ p, L p = p.1) ∧ ‖L‖ ≤ 1 :=
  ⟨LinearMap.mkContinuous
    { toFun := fun p ↦ p.1
      map_add' := fun x y ↦ rfl
      map_smul' := fun r x ↦ rfl }
    1 (fun p ↦ by rw [one_mul]; exact norm_fst_le p), fun p ↦ rfl,
    LinearMap.mkContinuous_norm_le _ zero_le_one _⟩

/-- The bound used for `‖D^j (p ↦ vJet p.2 m σ)‖`: the value at `j = 0`, the operator-norm power
otherwise. -/
def vJetBound {N : ℕ} (m : ℕ) (σ : ℝ) (p : 𝕄 × (Fin N → Fin N → 𝕄)) (j : ℕ) : ℝ :=
  if j = 0 then ‖vJet p.2 m σ‖ else vJetCoeffSum m σ ^ j

/-- **Derivative bounds for the jet generators, dimension-free:** at a jet point `p = (X, table)` with
`‖ad_X‖ ≤ w < 2π` and for `|σ| ≤ 1/2`,
`‖D^k_p genJet N m (p, σ)‖ ≤ Σ_{i≤k} C(k,i) · i! (Σ_{j≤i} exp^{(j)}(|σ| w)) 2ⁱ · vJetBound m σ p (k-i)`. -/
theorem norm_iteratedFDeriv_genJet_le [NeZero d] (N m : ℕ) {w : ℝ} (hw : w < 2 * π)
    {p : 𝕄 × (Fin N → Fin N → 𝕄)} (hp : ‖adL p.1‖ ≤ w) {σ : ℝ} (hσ : |σ| ≤ 1 / 2) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun x ↦ genJet N m (x, σ)) p‖ ≤
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        (i.factorial *
          (∑ j ∈ Finset.range (i + 1), iteratedDeriv j (scalarSeries expSeriesCoeff) (|σ| * w)) *
          2 ^ i) *
        vJetBound m σ p (k - i) := by
  obtain ⟨Lf, hLf, hLfn⟩ := exists_fst_clm (d := d) N
  obtain ⟨Lv, hLv, hLvn⟩ := exists_vJet_clm (d := d) N m σ
  -- the open set where the series converge
  set S : Set (𝕄 × (Fin N → Fin N → 𝕄)) := {x | ‖adL (Lf x)‖ < 2 * π} with hSdef
  obtain ⟨La, hLa⟩ := exists_adL_clm (d := d)
  have hcont : Continuous fun x : 𝕄 × (Fin N → Fin N → 𝕄) ↦ ‖adL (Lf x)‖ := by
    have : (fun x : 𝕄 × (Fin N → Fin N → 𝕄) ↦ ‖adL (Lf x)‖) = fun x ↦ ‖La (Lf x)‖ :=
      funext fun x ↦ by rw [hLa]
    rw [this]
    exact (continuous_norm (E := 𝕄 →L[ℂ] 𝕄)).comp (La.continuous.comp Lf.continuous)
  have hS : IsOpen S := isOpen_lt hcont continuous_const
  have hpS : p ∈ S := by
    show ‖adL (Lf p)‖ < 2 * π
    rw [hLf]; exact hp.trans_lt hw
  have hH : ContDiffOn ℝ k (fun x ↦ Lf x) S := Lf.contDiff.contDiffOn
  have hY : ContDiffOn ℝ k (fun x ↦ Lv x) S := Lv.contDiff.contDiffOn
  have hst : ∀ z ∈ S, ‖adL (Lf z)‖ < 2 * π := fun z hz ↦ hz
  have hHx : ‖adL (Lf p)‖ ≤ w := by rw [hLf]; exact hp
  have hD : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDerivWithin ℝ i (fun x ↦ Lf x) S p‖ ≤ (1 : ℝ) ^ i := by
    intro i hi _
    rw [iteratedFDerivWithin_of_isOpen i hS hpS]
    exact (norm_iteratedFDeriv_clm_le Lf p hi).trans (pow_le_pow_left₀ (norm_nonneg _) hLfn i)
  have hσ1 : |σ| ≤ 1 := hσ.trans (by norm_num)
  have h := norm_iteratedFDerivWithin_conjH_comp_le hH hY hS.uniqueDiffOn hst hpS hHx hw hD hσ1
  have hfun : (fun x ↦ genJet N m (x, σ)) = fun x ↦ conjH (Lf x) (Lv x) σ := by
    funext x
    rw [hLf, hLv]
    rfl
  rw [hfun, ← iteratedFDerivWithin_of_isOpen k hS hpS]
  refine h.trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [mul_one]
  have hpos : 0 ≤ (k.choose i : ℝ) *
      (i.factorial * (∑ j ∈ Finset.range (i + 1), iteratedDeriv j (scalarSeries expSeriesCoeff) (|σ| * w)) *
        2 ^ i) := by
    have hw0 : 0 ≤ w := (ContinuousLinearMap.opNorm_nonneg _).trans hp
    have : 0 ≤ ∑ j ∈ Finset.range (i + 1), iteratedDeriv j (scalarSeries expSeriesCoeff) (|σ| * w) :=
      Finset.sum_nonneg fun j _ ↦ iteratedDeriv_scalarSeries_nonneg nonnegativeSeries_expSeriesCoeff j
        (by positivity) (by
          calc |σ| * w ≤ 1 * w := by gcongr
            _ < 2 * π := by rw [one_mul]; exact hw)
    positivity
  refine mul_le_mul_of_nonneg_left ?_ hpos
  rw [iteratedFDerivWithin_of_isOpen (k - i) hS hpS]
  unfold vJetBound
  split_ifs with hki
  · rw [hki, norm_iteratedFDeriv_zero, hLv]
  · exact (norm_iteratedFDeriv_clm_le Lv p (by omega)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hLvn _)

end RoundedClocksExt
