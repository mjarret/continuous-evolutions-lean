/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersRegularity
public import RoundedClocksExt.AllOrdersRemainder

/-!
# All orders on an interval: hypotheses only on `[0, 1]`

`analysis/higher-order/allorders.tex` assumes its hypotheses (Hermitian, width `w < 2π`, smooth)
only for samples `s ∈ [0, 1]`. This file reproduces the formal all-orders package of
`AllOrdersCell`/`AllOrdersHermitian`/`AllOrdersRegularity` with every hypothesis restricted to a set
`D ⊆ ℝ` (in the end `D = Icc 0 1`): Definition 1 is read with derivatives **within** `D`
(`iteratedDerivWithin`, which never looks outside `D`), and the width is used only through the
invertibility of `S(ad_{H(s)})` at `s ∈ D`.

* `vCoeffOn D`, `uCoeffOn D`, `dysonOn D`, `cellCoeffOn D`, `PhiOn D`: the objects of Definition 1 with
  `iteratedDeriv` replaced by `iteratedDerivWithin · D`. With `D = univ` they are the objects of
  pass 1 (`vCoeffOn_univ`, `dysonOn_univ`, `cellCoeffOn_univ`, `PhiOn_univ`).
* `cellCoeffOn_PhiOn_eq_zero`, `PhiOn_unique_all`, `PhiOn_isHermitian`: the formal cell condition,
  uniqueness (as equality on `D`), and Hermiticity, for `s ∈ D`.
* `contDiffOn_PhiOn`: `H ∈ C^∞(D)` ⇒ `Φₙ ∈ C^∞(D)` (`D` with unique differentiability, e.g. an
  interval). The parametric integrals are handled by viewing the Dyson coefficients at `s` as a
  smooth function (`contDiff_dysonG_param`) of the finite jet table
  `(H(s), (H^{(k)}(s))_k, (Φₗ^{(k)}(s))_{l,k})` (`jetOn`), which is `C^∞` on `D` by Mathlib's
  `ContDiffOn.derivWithin`; composition then gives `C^∞` on `D` without any within-set version of
  differentiation under the integral sign.
* `contDiffOn_PhiOn_finite`: the note's finite classes, `H ∈ C^{K+1}(D)` ⇒ `Φₙ ∈ C^{K+1-n}(D)` for `n ≤ K`
  (Lemma `reg`); the jet table is guarded by `l + k < N`, so only the jets `c_q` actually uses enter.
* `PhiOn_eq_Phi`, `cellCoeffOn_eq_cellCoeff`: for globally smooth data the within-`D` objects agree with
  the global ones of pass 1 on `D`.
* `all_orders_on` (general `D`), `all_orders_interval` (`D = Icc 0 1`, `C^∞`) and
  `all_orders_interval_finite` (`D = Icc 0 1`, `C^{K+1}`): the bundles.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## Definition 1 with derivatives within `D` -/

/-- `vₘ(τ) = τᵐ/m! H⁽ᵐ⁾(s) + Σ_{l=1}^{m} τ^{m-l}/(m-l)! Φₗ^{(m-l)}(s)` (Definition 1), derivatives
within `D`. `Φ 0` is unused. -/
def vCoeffOn (D : Set ℝ) (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (m : ℕ) (s τ : ℝ) : 𝕄 :=
  ((τ ^ m / m.factorial : ℝ) : ℂ) • iteratedDerivWithin m H D s +
    ∑ l ∈ Finset.Icc 1 m,
      ((τ ^ (m - l) / (m - l).factorial : ℝ) : ℂ) • iteratedDerivWithin (m - l) (Φ l) D s

/-- `uₘ(τ) = e^{iτH(s)} vₘ(τ) e^{-iτH(s)}`, derivatives within `D`. -/
def uCoeffOn (D : Set ℝ) (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (m : ℕ) (s τ : ℝ) : 𝕄 :=
  conjH (H s) (vCoeffOn D H Φ m s τ) τ

/-- The Dyson coefficients of the interaction-picture cell propagator at the sample `s`, derivatives
within `D`. -/
def dysonOn (D : Set ℝ) (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (s : ℝ) : ℕ → ℝ → 𝕄 :=
  dysonG (fun m τ ↦ uCoeffOn D H Φ m s τ)

/-- `c_q(s) = U_q(1/2)`, derivatives within `D`. -/
def cellCoeffOn (D : Set ℝ) (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (q : ℕ) (s : ℝ) : 𝕄 :=
  dysonOn D H Φ s q (1 / 2)

theorem dysonOn_zero (D : Set ℝ) (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (s τ : ℝ) :
    dysonOn D H Φ s 0 τ = 1 :=
  dysonG_zero _ τ

theorem dysonOn_succ (D : Set ℝ) (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (s : ℝ) (q : ℕ) (τ : ℝ) :
    dysonOn D H Φ s (q + 1) τ = (-I) • ∫ σ in (-1 / 2 : ℝ)..τ,
      ∑ m ∈ Finset.range (q + 1), uCoeffOn D H Φ (m + 1) s σ * dysonOn D H Φ s (q - m) σ :=
  dysonG_succ _ q τ

/-- **The corrections `Φₙ` (Definition 1), derivatives within `D`.** `PhiOn D H 0 = 0` is unused;
for `n ≥ 1`, `Φₙ(s) = -i κ̂(ad_{H(s)}) cₙ(s)|_{Φₙ = 0}` (the note's `-κ̂(ad_H) Ωₙ|_{Φₙ=0}`, see `Phi`). -/
def PhiOn (D : Set ℝ) (H : ℝ → 𝕄) : ℕ → ℝ → 𝕄
  | 0 => fun _ ↦ 0
  | n + 1 => fun s ↦ (-I) • cellAvgInv (H s)
      (dysonOn D H (fun l ↦ if h : l < n + 1 then PhiOn D H l else 0) s (n + 1) (1 / 2))
decreasing_by all_goals first | omega | (simp_wf; omega)

/-- The first `n` corrections, with `Φₗ = 0` for `l ≥ n`. -/
def truncPhiOn (D : Set ℝ) (H : ℝ → 𝕄) (n : ℕ) : ℕ → ℝ → 𝕄 :=
  fun l ↦ if l < n then PhiOn D H l else 0

theorem PhiOn_zero (D : Set ℝ) (H : ℝ → 𝕄) (s : ℝ) : PhiOn D H 0 s = 0 := by rw [PhiOn]

theorem PhiOn_succ (D : Set ℝ) (H : ℝ → 𝕄) (n : ℕ) (s : ℝ) :
    PhiOn D H (n + 1) s =
      (-I) • cellAvgInv (H s) (cellCoeffOn D H (truncPhiOn D H (n + 1)) (n + 1) s) := by
  rw [PhiOn]
  first | rfl | simp only [cellCoeffOn, truncPhiOn, dite_eq_ite]

theorem truncPhiOn_eq_PhiOn (D : Set ℝ) (H : ℝ → 𝕄) {n l : ℕ} (hl : l < n) :
    truncPhiOn D H n l = PhiOn D H l := by
  rw [truncPhiOn, if_pos hl]

/-! ### `D = univ` recovers the objects of pass 1 -/

theorem vCoeffOn_univ (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (m : ℕ) (s τ : ℝ) :
    vCoeffOn univ H Φ m s τ = vCoeff H Φ m s τ := by
  simp only [vCoeffOn, vCoeff, iteratedDerivWithin_univ]

theorem dysonOn_univ (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (s : ℝ) : dysonOn univ H Φ s = dyson H Φ s := by
  have : (fun m τ ↦ uCoeffOn univ H Φ m s τ) = fun m τ ↦ uCoeff H Φ m s τ := by
    funext m τ
    rw [uCoeffOn, uCoeff, vCoeffOn_univ]
  show dysonG _ = dysonG _
  rw [this]

theorem cellCoeffOn_univ (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (q : ℕ) (s : ℝ) :
    cellCoeffOn univ H Φ q s = cellCoeff H Φ q s := by
  rw [cellCoeffOn, cellCoeff, dysonOn_univ]

theorem PhiOn_univ (H : ℝ → 𝕄) : ∀ n, PhiOn univ H n = Phi H n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => funext s; rw [PhiOn_zero, Phi_zero]
    | succ n =>
      have ht : truncPhiOn univ H (n + 1) = truncPhi H (n + 1) := by
        funext l
        unfold truncPhiOn truncPhi
        split_ifs with h
        · exact ih l h
        · rfl
      funext s
      rw [PhiOn_succ, Phi_succ, ht, cellCoeffOn_univ]

/-! ### Continuity in the local time -/

theorem continuous_vCoeffOn (D : Set ℝ) (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (m : ℕ) (s : ℝ) :
    Continuous (fun τ ↦ vCoeffOn D H Φ m s τ) := by
  unfold vCoeffOn
  refine Continuous.add (Continuous.smul ?_ continuous_const)
    (continuous_finset_sum _ fun l _ ↦ Continuous.smul ?_ continuous_const)
  · exact Complex.continuous_ofReal.comp ((continuous_pow m).div_const _)
  · exact Complex.continuous_ofReal.comp ((continuous_pow (m - l)).div_const _)

theorem continuous_uCoeffOn (D : Set ℝ) (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (m : ℕ) (s : ℝ) :
    Continuous (fun τ ↦ uCoeffOn D H Φ m s τ) := by
  unfold uCoeffOn conjH
  exact (((continuous_evol' _).comp continuous_neg).mul (continuous_vCoeffOn D H Φ m s)).mul
    (continuous_evol' _)

theorem continuous_dysonOn (D : Set ℝ) (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (s : ℝ) :
    ∀ q, Continuous (dysonOn D H Φ s q) :=
  continuous_dysonG fun m ↦ continuous_uCoeffOn D H Φ m s

theorem continuous_dysonOnIntegrand (D : Set ℝ) (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (s : ℝ) (q : ℕ) :
    Continuous (fun σ ↦ ∑ m ∈ Finset.range (q + 1),
      uCoeffOn D H Φ (m + 1) s σ * dysonOn D H Φ s (q - m) σ) :=
  continuous_finset_sum _ fun m _ ↦ (continuous_uCoeffOn D H Φ (m + 1) s).mul
    (continuous_dysonOn D H Φ s (q - m))

/-! ### Dependence on the corrections (only through their values on `D`) -/

/-- `vₘ` at `s ∈ D` uses only `Φ₁, …, Φₘ` restricted to `D`. -/
theorem vCoeffOn_congr {D : Set ℝ} (H : ℝ → 𝕄) {Φ Φ' : ℕ → ℝ → 𝕄} {m : ℕ} {s : ℝ} (τ : ℝ)
    (h : ∀ l, 1 ≤ l → l ≤ m → EqOn (Φ l) (Φ' l) D) (hs : s ∈ D) :
    vCoeffOn D H Φ m s τ = vCoeffOn D H Φ' m s τ := by
  unfold vCoeffOn
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_Icc] at hl
  rw [iteratedDerivWithin_congr (h l hl.1 hl.2) hs]

/-- `Φₘ` enters `vₘ` only as its constant term. -/
theorem vCoeffOn_update (D : Set ℝ) (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) {m : ℕ} (hm : 1 ≤ m) (s τ : ℝ) :
    vCoeffOn D H Φ m s τ = vCoeffOn D H (Function.update Φ m 0) m s τ + Φ m s := by
  have hmem : m ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hm, le_rfl⟩
  unfold vCoeffOn
  rw [← Finset.sum_erase_add _ _ hmem, ← Finset.sum_erase_add _ _ hmem]
  have hs : ∀ l ∈ (Finset.Icc 1 m).erase m,
      ((τ ^ (m - l) / (m - l).factorial : ℝ) : ℂ) •
          iteratedDerivWithin (m - l) (Function.update Φ m 0 l) D s =
        ((τ ^ (m - l) / (m - l).factorial : ℝ) : ℂ) • iteratedDerivWithin (m - l) (Φ l) D s :=
    fun l hl ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [Finset.sum_congr rfl hs]
  simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    Complex.ofReal_one, one_smul, iteratedDerivWithin_zero, Function.update_self, Pi.zero_apply,
    add_zero]
  abel

/-- `U_q` at `s ∈ D` uses only `Φ₁, …, Φ_q` restricted to `D`. -/
theorem dysonOn_congr {D : Set ℝ} (H : ℝ → 𝕄) {Φ Φ' : ℕ → ℝ → 𝕄} {s : ℝ} (hs : s ∈ D) :
    ∀ q, (∀ l, 1 ≤ l → l ≤ q → EqOn (Φ l) (Φ' l) D) → ∀ τ,
      dysonOn D H Φ s q τ = dysonOn D H Φ' s q τ := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro h τ
    cases q with
    | zero => rw [dysonOn_zero, dysonOn_zero]
    | succ q =>
      rw [dysonOn_succ, dysonOn_succ]
      refine congrArg (fun X : 𝕄 ↦ (-I) • X) (intervalIntegral.integral_congr fun σ _ ↦ ?_)
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm' := Finset.mem_range.mp hm
      rw [uCoeffOn, uCoeffOn, vCoeffOn_congr H σ (fun l hl1 hl2 ↦ h l hl1 (by omega)) hs,
        ih (q - m) (by omega) (fun l hl1 hl2 ↦ h l hl1 (by omega)) σ]

/-- **Lemma `solv`, formal part, within `D`.** `Φ_{q+1}` enters `U_{q+1}` only through
`-i ∫ e^{iσH} Φ_{q+1} e^{-iσH} dσ`. -/
theorem dysonOn_succ_split {D : Set ℝ} (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) {s : ℝ} (hs : s ∈ D) (q : ℕ)
    (τ : ℝ) :
    dysonOn D H Φ s (q + 1) τ = dysonOn D H (Function.update Φ (q + 1) 0) s (q + 1) τ -
      I • ∫ σ in (-1 / 2 : ℝ)..τ, conjH (H s) (Φ (q + 1) s) σ := by
  have hagree : ∀ l, 1 ≤ l → l ≤ q → EqOn (Φ l) (Function.update Φ (q + 1) 0 l) D :=
    fun l _ hl x _ ↦ by rw [Function.update_of_ne (by omega)]
  have hsum : ∀ σ, ∑ m ∈ Finset.range (q + 1),
      uCoeffOn D H Φ (m + 1) s σ * dysonOn D H Φ s (q - m) σ =
      (∑ m ∈ Finset.range (q + 1), uCoeffOn D H (Function.update Φ (q + 1) 0) (m + 1) s σ *
        dysonOn D H (Function.update Φ (q + 1) 0) s (q - m) σ) + conjH (H s) (Φ (q + 1) s) σ := by
    intro σ
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self, dysonOn_zero, dysonOn_zero,
      mul_one, mul_one, uCoeffOn, uCoeffOn, vCoeffOn_update D H Φ (by omega) s σ, conjH_add,
      add_assoc, add_left_inj]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' := Finset.mem_range.mp hm
    rw [uCoeffOn, uCoeffOn, vCoeffOn_congr H σ (fun l hl1 hl2 ↦ hagree l hl1 (by omega)) hs,
      dysonOn_congr H hs (q - m) (fun l hl1 hl2 ↦ hagree l hl1 (by omega)) σ]
  rw [dysonOn_succ, dysonOn_succ]
  simp_rw [hsum]
  rw [intervalIntegral.integral_add
    ((continuous_dysonOnIntegrand D H (Function.update Φ (q + 1) 0) s q).intervalIntegrable _ _)
    ((continuous_conjH _ _).intervalIntegrable _ _), smul_add, neg_smul, neg_smul,
    sub_eq_add_neg]

theorem update_truncPhiOn (D : Set ℝ) (H : ℝ → 𝕄) {Ψ : ℕ → ℝ → 𝕄} {n : ℕ}
    (hΨ : ∀ l, 1 ≤ l → l ≤ n → EqOn (Ψ l) (PhiOn D H l) D) :
    ∀ l, 1 ≤ l → l ≤ n + 1 →
      EqOn (Function.update Ψ (n + 1) 0 l) (truncPhiOn D H (n + 1) l) D := by
  intro l hl1 hl2
  rcases eq_or_lt_of_le hl2 with rfl | hlt
  · intro x _
    simp [truncPhiOn]
  · rw [Function.update_of_ne hlt.ne, truncPhiOn, if_pos hlt]
    exact hΨ l hl1 (by omega)

/-- The cell coefficient of any family, split as in Lemma `solv`, at `s ∈ D`. -/
theorem cellCoeffOn_succ_eq {D : Set ℝ} (H : ℝ → 𝕄) {Ψ : ℕ → ℝ → 𝕄} {n : ℕ}
    (hΨ : ∀ l, 1 ≤ l → l ≤ n → EqOn (Ψ l) (PhiOn D H l) D) {s : ℝ} (hs : s ∈ D) :
    cellCoeffOn D H Ψ (n + 1) s =
      cellCoeffOn D H (truncPhiOn D H (n + 1)) (n + 1) s - I • cellAvgL (H s) (Ψ (n + 1) s) := by
  unfold cellCoeffOn
  rw [dysonOn_succ_split H Ψ hs, dysonOn_congr H hs (n + 1) (update_truncPhiOn D H hΨ),
    cellAvgL_apply]
  rfl

/-- Non-aliased form of `cellCoeffOn_PhiOn_eq_zero`: the width hypothesis is replaced by invertibility of the cell average
`S(ad_{H(s)})` (`cellAvgL`) for every `s`; see `isUnit_cellAvgL_iff_nonAliased`. -/
theorem cellCoeffOn_PhiOn_eq_zero_of_isUnit {D : Set ℝ} (H : ℝ → 𝕄)
    (hunit : ∀ s ∈ D, IsUnit (cellAvgL (H s))) :
    ∀ q, 1 ≤ q → ∀ s ∈ D, cellCoeffOn D H (PhiOn D H) q s = 0 := by
  intro q hq s hs
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  have hunit := hunit s hs
  rw [cellCoeffOn_succ_eq H (fun l _ _ x _ ↦ rfl) hs, PhiOn_succ, cellAvgL_smul,
    cellAvgL_cellAvgInv hunit, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, sub_self]

/-- **Theorem 1, formal part (all orders), hypotheses on `D` only.** With the corrections
`PhiOn D H`, every `ε`-coefficient of the cell mismatch vanishes at every `s ∈ D`. Hypotheses:
`H(s)` Hermitian with eigenvalue differences at most `w < 2π` for `s ∈ D`. -/
theorem cellCoeffOn_PhiOn_eq_zero {D : Set ℝ} (H : ℝ → 𝕄) (hH : ∀ s ∈ D, (H s).IsHermitian)
    {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ D) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w) :
    ∀ q, 1 ≤ q → ∀ s ∈ D, cellCoeffOn D H (PhiOn D H) q s = 0 :=
  cellCoeffOn_PhiOn_eq_zero_of_isUnit (H := H)
    (hunit := fun s hs ↦ isUnit_cellAvgL_of_hermitian (hH s hs) hw (hwidth s hs))

/-- **Uniqueness, one order, at `s ∈ D`.** -/
theorem PhiOn_unique {D : Set ℝ} (H : ℝ → 𝕄) {s : ℝ} (hs : s ∈ D)
    (hunit : IsUnit (cellAvgL (H s))) {Ψ : ℕ → ℝ → 𝕄} {n : ℕ}
    (hΨ : ∀ l, 1 ≤ l → l ≤ n → EqOn (Ψ l) (PhiOn D H l) D)
    (hc : cellCoeffOn D H Ψ (n + 1) s = 0) : Ψ (n + 1) s = PhiOn D H (n + 1) s := by
  rw [cellCoeffOn_succ_eq H hΨ hs, sub_eq_zero] at hc
  rw [PhiOn_succ, ← cellAvgInv_cellAvgL hunit (Ψ (n + 1) s), ← cellAvgInv_smul hunit, hc,
    smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

/-- Non-aliased form of `PhiOn_unique_all`: the width hypothesis is replaced by invertibility of the cell average
`S(ad_{H(s)})` (`cellAvgL`) for every `s`; see `isUnit_cellAvgL_iff_nonAliased`. -/
theorem PhiOn_unique_all_of_isUnit {D : Set ℝ} (H : ℝ → 𝕄) (hunit : ∀ s ∈ D, IsUnit (cellAvgL (H s)))
    (Ψ : ℕ → ℝ → 𝕄) (K : ℕ) (hc : ∀ n, 1 ≤ n → n ≤ K → ∀ s ∈ D, cellCoeffOn D H Ψ n s = 0) :
    ∀ n, 1 ≤ n → n ≤ K → EqOn (Ψ n) (PhiOn D H n) D := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn1 hnK s hs
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact PhiOn_unique H hs (hunit s hs)
      (fun l hl1 hl2 ↦ ih l (by omega) hl1 (by omega)) (hc (m + 1) hn1 hnK s hs)

/-- **Uniqueness (Theorem 1), on `D`.** A family whose cell coefficients vanish on `D` through order
`K` agrees with `PhiOn D H` on `D` through order `K`. -/
theorem PhiOn_unique_all {D : Set ℝ} (H : ℝ → 𝕄) (hH : ∀ s ∈ D, (H s).IsHermitian) {w : ℝ}
    (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ D) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (Ψ : ℕ → ℝ → 𝕄) (K : ℕ) (hc : ∀ n, 1 ≤ n → n ≤ K → ∀ s ∈ D, cellCoeffOn D H Ψ n s = 0) :
    ∀ n, 1 ≤ n → n ≤ K → EqOn (Ψ n) (PhiOn D H n) D :=
  PhiOn_unique_all_of_isUnit (H := H) (Ψ := Ψ) (K := K) (hc := hc)
    (hunit := fun s hs ↦ isUnit_cellAvgL_of_hermitian (hH s hs) hw (hwidth s hs))

/-! ## Hermiticity -/

theorem iteratedDerivWithin_star (f : ℝ → 𝕄) (D : Set ℝ) (n : ℕ) :
    iteratedDerivWithin n (fun x ↦ star (f x)) D = fun x ↦ star (iteratedDerivWithin n f D x) := by
  induction n with
  | zero => funext x; rw [iteratedDerivWithin_zero, iteratedDerivWithin_zero]
  | succ n ih =>
    funext x
    rw [iteratedDerivWithin_succ, ih, derivWithin.star, iteratedDerivWithin_succ]

theorem isHermitian_iteratedDerivWithin {f : ℝ → 𝕄} {D : Set ℝ} (hf : ∀ x ∈ D, (f x).IsHermitian)
    (n : ℕ) {x : ℝ} (hx : x ∈ D) : (iteratedDerivWithin n f D x).IsHermitian := by
  have hsf : EqOn f (fun x ↦ star (f x)) D := fun x hx ↦ ((hf x hx).eq).symm
  have h := iteratedDerivWithin_congr (n := n) hsf hx
  rw [iteratedDerivWithin_star] at h
  exact h.symm

theorem vCoeffOn_isHermitian {D : Set ℝ} {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄}
    (hH : ∀ x ∈ D, (H x).IsHermitian) (hΦ : ∀ l, ∀ x ∈ D, (Φ l x).IsHermitian) (m : ℕ) {s : ℝ}
    (hs : s ∈ D) (τ : ℝ) : (vCoeffOn D H Φ m s τ).IsHermitian := by
  unfold vCoeffOn
  refine (isHermitian_real_smul _ (isHermitian_iteratedDerivWithin hH m hs)).add ?_
  refine Finset.sum_induction _ (fun A : 𝕄 ↦ A.IsHermitian) (fun A B hA hB ↦ hA.add hB)
    Matrix.isHermitian_zero fun l _ ↦ ?_
  exact isHermitian_real_smul _ (isHermitian_iteratedDerivWithin (hΦ l) (m - l) hs)

theorem uCoeffOn_isHermitian {D : Set ℝ} {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄}
    (hH : ∀ x ∈ D, (H x).IsHermitian) (hΦ : ∀ l, ∀ x ∈ D, (Φ l x).IsHermitian) (m : ℕ) {s : ℝ}
    (hs : s ∈ D) (τ : ℝ) : (uCoeffOn D H Φ m s τ).IsHermitian :=
  conjH_isHermitian (hH s hs) (vCoeffOn_isHermitian hH hΦ m hs τ) τ

/-! ### Formal unitarity for a general Hermitian generator family -/

/-- `W_q(τ) = Σ_{a=0}^{q} U_a(τ)† U_{q-a}(τ)` for the Dyson coefficients of `g`. -/
def dysonGW (g : ℕ → ℝ → 𝕄) (q : ℕ) (τ : ℝ) : 𝕄 :=
  ∑ a ∈ Finset.range (q + 1), star (dysonG g a τ) * dysonG g (q - a) τ

theorem dysonGW_deriv_eq_zero {g : ℕ → ℝ → 𝕄} (hg : ∀ m τ, (g m τ).IsHermitian) (q : ℕ) (τ : ℝ) :
    ∑ a ∈ Finset.range (q + 1), (star (dysonDerivG g a τ) * dysonG g (q - a) τ +
      star (dysonG g a τ) * dysonDerivG g (q - a) τ) = 0 := by
  have hu' : ∀ m, (g m τ)ᴴ = g m τ := fun m ↦ (hg m τ).eq
  have hstar : ∀ a, star (dysonDerivG g a τ) =
      I • ∑ m ∈ Finset.range a, star (dysonG g (a - 1 - m) τ) * g (m + 1) τ := by
    intro a
    simp only [dysonDerivG, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, hu', star_neg, Complex.star_def,
      Complex.conj_I, neg_neg]
  have hA : ∀ a, star (dysonDerivG g a τ) * dysonG g (q - a) τ =
      I • ∑ m ∈ Finset.range a,
        star (dysonG g (a - 1 - m) τ) * g (m + 1) τ * dysonG g (q - a) τ := by
    intro a
    rw [hstar, smul_mul_assoc, Finset.sum_mul]
  have hB : ∀ a, star (dysonG g a τ) * dysonDerivG g (q - a) τ =
      (-I) • ∑ m ∈ Finset.range (q - a),
        star (dysonG g a τ) * g (m + 1) τ * dysonG g (q - a - 1 - m) τ := by
    intro a
    rw [dysonDerivG, mul_smul_comm, Finset.mul_sum]
    simp only [mul_assoc]
  simp_rw [hA, hB]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum,
    sum_reindex_left (fun j m k ↦ star (dysonG g j τ) * g m τ * dysonG g k τ) q,
    sum_reindex_right (fun j m k ↦ star (dysonG g j τ) * g m τ * dysonG g k τ) q,
    neg_smul, add_neg_cancel]

/-- **Formal unitarity.** For a continuous Hermitian generator family,
`Σ_{a+b=q} U_a(τ)† U_b(τ) = 0` for `q ≥ 1`. -/
theorem dysonGW_eq_zero {g : ℕ → ℝ → 𝕄} (hc : ∀ m, Continuous (g m))
    (hg : ∀ m τ, (g m τ).IsHermitian) (q : ℕ) (hq : 1 ≤ q) (τ : ℝ) : dysonGW g q τ = 0 := by
  have hd : ∀ x, HasDerivAt (dysonGW g q) 0 x := by
    intro x
    have hfun : dysonGW g q = ∑ a ∈ Finset.range (q + 1),
        (fun τ ↦ star (dysonG g a τ) * dysonG g (q - a) τ) := by
      funext τ; simp only [dysonGW, Finset.sum_apply]
    rw [hfun, ← dysonGW_deriv_eq_zero hg q x]
    exact HasDerivAt.sum fun a _ ↦
      ((hasDerivAt_dysonG hc a x).star).mul (hasDerivAt_dysonG hc (q - a) x)
  have h0 : dysonGW g q (-1 / 2) = 0 := by
    unfold dysonGW
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · obtain ⟨n, hn⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
      rw [Nat.sub_zero, hn, dysonG_succ, intervalIntegral.integral_same, smul_zero, mul_zero]
    · obtain ⟨n, hn⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
      rw [hn, dysonG_succ, intervalIntegral.integral_same, smul_zero, star_zero, zero_mul]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := dysonGW g q)
    (f' := fun _ ↦ 0) (a := -1 / 2) (b := τ) (fun x _ ↦ hd x)
    (continuous_const.intervalIntegrable _ _)
  simp only [intervalIntegral.integral_zero, h0, sub_zero] at h
  exact h.symm

/-- Once the lower cell coefficients vanish, the next one is anti-Hermitian. -/
theorem cellCoeffOn_add_star {D : Set ℝ} {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} {s : ℝ}
    (hu : ∀ m τ, (uCoeffOn D H Φ m s τ).IsHermitian) (n : ℕ)
    (hlow : ∀ l, 1 ≤ l → l ≤ n → cellCoeffOn D H Φ l s = 0) :
    cellCoeffOn D H Φ (n + 1) s + star (cellCoeffOn D H Φ (n + 1) s) = 0 := by
  have hW := dysonGW_eq_zero (g := fun m τ ↦ uCoeffOn D H Φ m s τ)
    (fun m ↦ continuous_uCoeffOn D H Φ m s) hu (n + 1) (by omega) (1 / 2)
  unfold dysonGW at hW
  rw [Finset.sum_range_succ, Finset.sum_range_succ', Nat.sub_self, Nat.sub_zero, dysonG_zero,
    star_one, one_mul, mul_one] at hW
  have hmid : ∑ a ∈ Finset.range n,
      star (dysonG (fun m τ ↦ uCoeffOn D H Φ m s τ) (a + 1) (1 / 2)) *
        dysonG (fun m τ ↦ uCoeffOn D H Φ m s τ) (n + 1 - (a + 1)) (1 / 2) = 0 := by
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have h := hlow (a + 1) (by omega) (by have := Finset.mem_range.mp ha; omega)
    rw [cellCoeffOn, dysonOn] at h
    rw [h, star_zero, zero_mul]
  rw [hmid, zero_add] at hW
  exact hW

/-- Non-aliased form of `PhiOn_isHermitian`: the width hypothesis is replaced by invertibility of the cell average
`S(ad_{H(s)})` (`cellAvgL`) for every `s`; see `isUnit_cellAvgL_iff_nonAliased`. -/
theorem PhiOn_isHermitian_of_isUnit {D : Set ℝ} (H : ℝ → 𝕄) (hH : ∀ s ∈ D, (H s).IsHermitian) (hunit : ∀ s ∈ D, IsUnit (cellAvgL (H s))) :
    ∀ n, ∀ s ∈ D, (PhiOn D H n s).IsHermitian := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hs
    cases n with
    | zero => rw [PhiOn_zero]; exact Matrix.isHermitian_zero
    | succ n =>
      have hu1 := hunit s hs
      have hΦ : ∀ l, ∀ x ∈ D, (truncPhiOn D H (n + 1) l x).IsHermitian := fun l x hx ↦ by
        unfold truncPhiOn
        split_ifs with h
        · exact ih l h x hx
        · exact Matrix.isHermitian_zero
      have hu : ∀ m τ, (uCoeffOn D H (truncPhiOn D H (n + 1)) m s τ).IsHermitian :=
        fun m τ ↦ uCoeffOn_isHermitian hH hΦ m hs τ
      have hlow : ∀ l, 1 ≤ l → l ≤ n → cellCoeffOn D H (truncPhiOn D H (n + 1)) l s = 0 := by
        intro l hl1 hl2
        rw [cellCoeffOn, dysonOn_congr H hs l
          (fun k _ hk x _ ↦ by rw [truncPhiOn_eq_PhiOn D H (by omega)])]
        exact cellCoeffOn_PhiOn_eq_zero_of_isUnit H hunit l hl1 s hs
      have hc := cellCoeffOn_add_star hu n hlow
      rw [PhiOn_succ]
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_smul, ← Matrix.star_eq_conjTranspose,
        ← cellAvgInv_star hu1 (hH s hs), eq_neg_of_add_eq_zero_right hc, map_neg, smul_neg,
        star_neg, Complex.star_def, Complex.conj_I, neg_neg, neg_smul]

/-- **Lemma `solv`, Hermiticity, on `D`.** -/
theorem PhiOn_isHermitian {D : Set ℝ} (H : ℝ → 𝕄) (hH : ∀ s ∈ D, (H s).IsHermitian) {w : ℝ}
    (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ D) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w) :
    ∀ n, ∀ s ∈ D, (PhiOn D H n s).IsHermitian :=
  PhiOn_isHermitian_of_isUnit (H := H) (hH := hH)
    (hunit := fun s hs ↦ isUnit_cellAvgL_of_hermitian (hH s hs) hw (hwidth s hs))

/-! ## Regularity on `D` -/

section Param

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- `(x, τ) ↦ e^{-i g(x,τ) H(x)}` is smooth for a smooth matrix-valued `H` on `E`. -/
theorem contDiff_evol_param' {H : E → 𝕄} (hH : ContDiff ℝ ∞ H) {g : E × ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (fun p : E × ℝ ↦ evol (H p.1) (g p)) := by
  have hexp : ContDiff ℝ ∞ (NormedSpace.exp : 𝕄 → 𝕄) :=
    (contDiff_iff_contDiffAt.2 fun x ↦
      (NormedSpace.exp_analytic (𝕂 := ℂ) x).contDiffAt).restrict_scalars ℝ
  have : (fun p : E × ℝ ↦ evol (H p.1) (g p)) =
      fun p ↦ NormedSpace.exp ((g p) • (-I • H p.1)) := rfl
  rw [this]
  exact hexp.comp (hg.smul ((hH.comp contDiff_fst).const_smul (-I)))

/-- The Dyson coefficients of a smoothly parametrized generator family are jointly smooth in the
parameter and the local time. -/
theorem contDiff_dysonG_param {g : ℕ → E × ℝ → 𝕄} (hg : ∀ m, ContDiff ℝ ∞ (g m)) :
    ∀ q, ContDiff ℝ ∞ (fun p : E × ℝ ↦ dysonG (fun m τ ↦ g m (p.1, τ)) q p.2) := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    cases q with
    | zero => simp only [dysonG_zero]; exact contDiff_const
    | succ q =>
      simp only [dysonG_succ]
      refine ContDiff.const_smul (-I) ?_
      exact contDiff_parametric_primitive
        (G := fun r : E × ℝ ↦ ∑ m ∈ Finset.range (q + 1),
          g (m + 1) (r.1, r.2) * dysonG (fun m τ ↦ g m (r.1, τ)) (q - m) r.2)
        (ContDiff.sum fun m hm ↦ ((hg (m + 1)).comp (contDiff_fst.prodMk contDiff_snd)).mul
          (ih (q - m) (by have := Finset.mem_range.mp hm; omega))) (-1 / 2)

/-- `S(ad_X)` depends smoothly on the matrix `X`. -/
theorem contDiff_cellAvgL_mat : ContDiff ℝ ∞ (fun X : 𝕄 ↦ cellAvgL X) := by
  refine contDiff_clm_apply_iff.2 fun Y ↦ ?_
  have hG : ContDiff ℝ ∞ (fun p : 𝕄 × ℝ ↦ conjH p.1 Y p.2) := by
    unfold conjH
    exact ((contDiff_evol_param' contDiff_id contDiff_snd.neg).mul contDiff_const).mul
      (contDiff_evol_param' contDiff_id contDiff_snd)
  have h := contDiff_parametric_integral hG (-1 / 2) (1 / 2)
  simp_rw [cellAvgL_apply, cellAvg]
  exact h

end Param

/-! ### The jet table and the generators as functions of it -/

/-- Entry `(l, k)` of a finite jet table, `0` outside the range. -/
def jetGet {N : ℕ} (x : Fin N → Fin N → 𝕄) (l k : ℕ) : 𝕄 :=
  if h : l < N ∧ k < N then x ⟨l, h.1⟩ ⟨k, h.2⟩ else 0

theorem contDiff_jetGet {N : ℕ} (l k : ℕ) :
    ContDiff ℝ ∞ (fun x : Fin N → Fin N → 𝕄 ↦ jetGet x l k) := by
  unfold jetGet
  split_ifs with h
  · exact (contDiff_apply ℝ 𝕄 (⟨k, h.2⟩ : Fin N)).comp
      (contDiff_apply ℝ (Fin N → 𝕄) (⟨l, h.1⟩ : Fin N))
  · exact contDiff_const

/-- The jet table of `(H, Φ)` at `s` within `D`: row `0` holds `H^{(k)}(s)`, row `l ≥ 1` holds
`Φₗ^{(k)}(s)`. -/
def jetOn (D : Set ℝ) (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (N : ℕ) (s : ℝ) : Fin N → Fin N → 𝕄 :=
  fun l k ↦ if (l : ℕ) + k < N then iteratedDerivWithin k (if (l : ℕ) = 0 then H else Φ l) D s else 0

/-- `vₘ(τ)` as a function of the jet table. -/
def vJet {N : ℕ} (x : Fin N → Fin N → 𝕄) (m : ℕ) (τ : ℝ) : 𝕄 :=
  ((τ ^ m / m.factorial : ℝ) : ℂ) • jetGet x 0 m +
    ∑ l ∈ Finset.Icc 1 m, ((τ ^ (m - l) / (m - l).factorial : ℝ) : ℂ) • jetGet x l (m - l)

theorem vJet_jetOn {D : Set ℝ} {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} {N m : ℕ} (hm : m < N) (s τ : ℝ) :
    vJet (jetOn D H Φ N s) m τ = vCoeffOn D H Φ m s τ := by
  unfold vJet vCoeffOn jetGet jetOn
  congr 1
  · rw [dif_pos ⟨by omega, hm⟩]
    simp [hm]
  · refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    rw [dif_pos ⟨by omega, by omega⟩]
    rw [if_pos (by dsimp only; omega), if_neg (show l ≠ 0 by omega)]

/-- The generator `uₘ` as a function of `(H(s), jet table, τ)`. -/
def genJet (N m : ℕ) (p : (𝕄 × (Fin N → Fin N → 𝕄)) × ℝ) : 𝕄 :=
  conjH p.1.1 (vJet p.1.2 m p.2) p.2

theorem contDiff_vJet (N m : ℕ) :
    ContDiff ℝ ∞ (fun p : (𝕄 × (Fin N → Fin N → 𝕄)) × ℝ ↦ vJet p.1.2 m p.2) := by
  unfold vJet
  refine ContDiff.add ?_ (ContDiff.sum fun l _ ↦ ?_)
  · have hf : ContDiff ℝ ∞ (fun p : (𝕄 × (Fin N → Fin N → 𝕄)) × ℝ ↦
        ((p.2 ^ m / m.factorial : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp ((contDiff_snd.pow m).div_const _)
    exact hf.smul ((contDiff_jetGet 0 m).comp (contDiff_snd.comp contDiff_fst))
  · have hf : ContDiff ℝ ∞ (fun p : (𝕄 × (Fin N → Fin N → 𝕄)) × ℝ ↦
        ((p.2 ^ (m - l) / (m - l).factorial : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp ((contDiff_snd.pow (m - l)).div_const _)
    exact hf.smul ((contDiff_jetGet l (m - l)).comp (contDiff_snd.comp contDiff_fst))

theorem contDiff_genJet (N m : ℕ) : ContDiff ℝ ∞ (genJet (d := d) N m) := by
  unfold genJet conjH
  exact ((contDiff_evol_param' (E := 𝕄 × (Fin N → Fin N → 𝕄)) contDiff_fst
    contDiff_snd.neg).mul (contDiff_vJet N m)).mul
    (contDiff_evol_param' (E := 𝕄 × (Fin N → Fin N → 𝕄)) contDiff_fst contDiff_snd)

/-- The Dyson coefficients within `D` are the Dyson coefficients of the jet generators. -/
theorem dysonOn_eq_jet {D : Set ℝ} (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) {N q : ℕ} (hq : q < N) (s τ : ℝ) :
    dysonOn D H Φ s q τ =
      dysonG (fun m τ ↦ genJet N m ((H s, jetOn D H Φ N s), τ)) q τ := by
  unfold dysonOn
  refine dysonG_congr_gen q (fun m _ hm ↦ ?_) τ
  funext τ
  show conjH (H s) (vCoeffOn D H Φ m s τ) τ = conjH (H s) (vJet (jetOn D H Φ N s) m τ) τ
  rw [vJet_jetOn (by omega)]

/-! ### Smoothness on `D` -/

theorem contDiffOn_iteratedDerivWithin {D : Set ℝ} (hD : UniqueDiffOn ℝ D) {f : ℝ → 𝕄}
    (hf : ContDiffOn ℝ ∞ f D) (k : ℕ) : ContDiffOn ℝ ∞ (iteratedDerivWithin k f D) D := by
  induction k with
  | zero => rw [iteratedDerivWithin_zero]; exact hf
  | succ k ih =>
    have : iteratedDerivWithin (k + 1) f D = derivWithin (iteratedDerivWithin k f D) D :=
      funext fun x ↦ iteratedDerivWithin_succ
    rw [this]
    exact ((contDiffOn_infty_iff_derivWithin hD).1 ih).2

/-- Finite classes: a `C^n` function on `D` has `C^m` `k`-th derivative within `D` when `k + m ≤ n`. -/
theorem contDiffOn_iteratedDerivWithin_of_le {D : Set ℝ} (hD : UniqueDiffOn ℝ D) {f : ℝ → 𝕄} {n : ℕ}
    (hf : ContDiffOn ℝ n f D) :
    ∀ k m : ℕ, k + m ≤ n → ContDiffOn ℝ m (iteratedDerivWithin k f D) D := by
  intro k
  induction k with
  | zero =>
    intro m hm
    rw [iteratedDerivWithin_zero]
    exact hf.of_le (by exact_mod_cast (by omega : m ≤ n))
  | succ k ih =>
    intro m hm
    have : iteratedDerivWithin (k + 1) f D = derivWithin (iteratedDerivWithin k f D) D :=
      funext fun x ↦ iteratedDerivWithin_succ
    rw [this]
    exact (ih (m + 1) (by omega)).derivWithin hD (by norm_cast)

/-- The jet map is `C^r` on `D` when each used entry is. -/
theorem contDiffOn_jetOn' {D : Set ℝ} {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} {N : ℕ} {r : WithTop ℕ∞}
    (hent : ∀ l k : ℕ, l + k < N →
      ContDiffOn ℝ r (iteratedDerivWithin k (if l = 0 then H else Φ l) D) D) :
    ContDiffOn ℝ r (fun s ↦ jetOn D H Φ N s) D := by
  refine contDiffOn_pi.2 fun l ↦ contDiffOn_pi.2 fun k ↦ ?_
  unfold jetOn
  by_cases h : (l : ℕ) + (k : ℕ) < N
  · simp only [if_pos h]
    exact hent l k h
  · simp only [if_neg h]
    exact contDiffOn_const

theorem contDiffOn_jetOn {D : Set ℝ} (hD : UniqueDiffOn ℝ D) {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄}
    (hH : ContDiffOn ℝ ∞ H D) (hΦ : ∀ l, ContDiffOn ℝ ∞ (Φ l) D) (N : ℕ) :
    ContDiffOn ℝ ∞ (fun s ↦ jetOn D H Φ N s) D := by
  refine contDiffOn_jetOn' fun l k _ ↦ ?_
  have hf : ContDiffOn ℝ ∞ (if l = 0 then H else Φ l) D := by
    split_ifs
    · exact hH
    · exact hΦ l
  exact contDiffOn_iteratedDerivWithin hD hf k

/-- The cell coefficient `c_q` is `C^r` on `D` (`r ≤ ∞`) when the jets it uses, `H^{(k)}` and
`Φₗ^{(k)}` with `l + k ≤ q`, are `C^r` on `D`. -/
theorem contDiffOn_cellCoeffOn' {D : Set ℝ} {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} (q : ℕ) {r : WithTop ℕ∞}
    (hr : r ≤ ∞) (hent : ∀ l k : ℕ, l + k ≤ q →
      ContDiffOn ℝ r (iteratedDerivWithin k (if l = 0 then H else Φ l) D) D) :
    ContDiffOn ℝ r (cellCoeffOn D H Φ q) D := by
  have hH0 : ContDiffOn ℝ r H D := by
    have := hent 0 0 (by omega)
    rwa [if_pos rfl, iteratedDerivWithin_zero] at this
  have h1 : ContDiff ℝ ∞ (fun x : 𝕄 × (Fin (q + 1) → Fin (q + 1) → 𝕄) ↦
      ((x, (1 / 2 : ℝ)) : (𝕄 × (Fin (q + 1) → Fin (q + 1) → 𝕄)) × ℝ)) :=
    contDiff_id.prodMk contDiff_const
  have hout := ((contDiff_dysonG_param (fun m ↦ contDiff_genJet (q + 1) m) q).comp h1).of_le hr
  have hin : ContDiffOn ℝ r (fun s ↦ (H s, jetOn D H Φ (q + 1) s)) D :=
    hH0.prodMk (contDiffOn_jetOn' fun l k hlk ↦ hent l k (by omega))
  have h := hout.comp_contDiffOn hin
  refine h.congr fun s hs ↦ ?_
  show cellCoeffOn D H Φ q s =
    dysonG (fun m τ ↦ genJet (q + 1) m ((H s, jetOn D H Φ (q + 1) s), τ)) q (1 / 2)
  exact dysonOn_eq_jet H Φ (by omega) s (1 / 2)

/-- The cell coefficients are `C^∞` on `D` when `H` and the corrections used are. -/
theorem contDiffOn_cellCoeffOn {D : Set ℝ} (hD : UniqueDiffOn ℝ D) {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄}
    (hH : ContDiffOn ℝ ∞ H D) (hΦ : ∀ l, ContDiffOn ℝ ∞ (Φ l) D) (q : ℕ) :
    ContDiffOn ℝ ∞ (cellCoeffOn D H Φ q) D := by
  refine contDiffOn_cellCoeffOn' q le_rfl fun l k _ ↦ ?_
  have hf : ContDiffOn ℝ ∞ (if l = 0 then H else Φ l) D := by
    split_ifs
    · exact hH
    · exact hΦ l
  exact contDiffOn_iteratedDerivWithin hD hf k

theorem contDiffWithinAt_cellAvgInv_on' {D : Set ℝ} {H : ℝ → 𝕄} {r : WithTop ℕ∞} (hr : r ≤ ∞)
    (hH : ContDiffOn ℝ r H D) {s : ℝ} (hs : s ∈ D) (hunit : IsUnit (cellAvgL (H s))) :
    ContDiffWithinAt ℝ r (fun s ↦ cellAvgInv (H s)) D s := by
  have h1 := contDiffAt_ringInverse (𝕜 := ℝ) (R := 𝕄 →L[ℝ] 𝕄) (n := r) hunit.unit
  have h2 : ContDiffOn ℝ r (fun s ↦ cellAvgL (H s)) D :=
    ((contDiff_cellAvgL_mat (d := d)).of_le hr).comp_contDiffOn hH
  exact h1.comp_contDiffWithinAt s (h2 s hs)

theorem contDiffWithinAt_cellAvgInv_on {D : Set ℝ} {H : ℝ → 𝕄} (hH : ContDiffOn ℝ ∞ H D) {s : ℝ}
    (hs : s ∈ D) (hunit : IsUnit (cellAvgL (H s))) :
    ContDiffWithinAt ℝ ∞ (fun s ↦ cellAvgInv (H s)) D s := by
  exact contDiffWithinAt_cellAvgInv_on' le_rfl hH hs hunit

theorem natCast_le_infty (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ := mod_cast le_top

theorem natCast_le_natCast {a b : ℕ} (h : a ≤ b) : (a : WithTop ℕ∞) ≤ b := by exact_mod_cast h

/-- Non-aliased form of `contDiffOn_PhiOn`: the width hypothesis is replaced by invertibility of the cell average
`S(ad_{H(s)})` (`cellAvgL`) for every `s`; see `isUnit_cellAvgL_iff_nonAliased`. -/
theorem contDiffOn_PhiOn_of_isUnit {D : Set ℝ} (hD : UniqueDiffOn ℝ D) (H : ℝ → 𝕄) (hunit : ∀ s ∈ D, IsUnit (cellAvgL (H s)))
    (hsm : ContDiffOn ℝ ∞ H D) : ∀ n, ContDiffOn ℝ ∞ (PhiOn D H n) D := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      have : PhiOn D H 0 = fun _ ↦ 0 := funext fun s ↦ PhiOn_zero D H s
      rw [this]; exact contDiffOn_const
    | succ n =>
      have hΦ : ∀ l, ContDiffOn ℝ ∞ (truncPhiOn D H (n + 1) l) D := fun l ↦ by
        unfold truncPhiOn
        split_ifs with h
        · exact ih l h
        · exact contDiffOn_const
      have hc : ContDiffOn ℝ ∞ (cellCoeffOn D H (truncPhiOn D H (n + 1)) (n + 1)) D :=
        contDiffOn_cellCoeffOn hD hsm hΦ (n + 1)
      have : PhiOn D H (n + 1) =
          fun s ↦ (-I) • cellAvgInv (H s) (cellCoeffOn D H (truncPhiOn D H (n + 1)) (n + 1) s) :=
        funext fun s ↦ PhiOn_succ D H n s
      rw [this]
      intro s hs
      exact ((contDiffWithinAt_cellAvgInv_on hsm hs
        (hunit s hs)).clm_apply (hc s hs)).const_smul
        (-I)

/-- **Lemma `reg` (smooth case), on `D`.** For `H ∈ C^∞(D)` Hermitian of width `w < 2π` on `D`
(`D` with unique differentiability), every correction `PhiOn D H n` is `C^∞` on `D`. -/
theorem contDiffOn_PhiOn {D : Set ℝ} (hD : UniqueDiffOn ℝ D) (H : ℝ → 𝕄)
    (hH : ∀ s ∈ D, (H s).IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ D) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hsm : ContDiffOn ℝ ∞ H D) : ∀ n, ContDiffOn ℝ ∞ (PhiOn D H n) D :=
  contDiffOn_PhiOn_of_isUnit (hD := hD) (H := H) (hsm := hsm)
    (hunit := fun s hs ↦ isUnit_cellAvgL_of_hermitian (hH s hs) hw (hwidth s hs))

/-! ## Consistency with the global objects

For globally smooth data the within-`D` objects agree with those of pass 1 on `D`: the interval
theorem is not a different theorem, it is the same construction read with the derivatives the note
has on `[0, 1]`. -/

theorem contDiffAt_nat_of_infty {f : ℝ → 𝕄} (hf : ContDiff ℝ ∞ f) (k : ℕ) (x : ℝ) :
    ContDiffAt ℝ k f x :=
  (hf.of_le (mod_cast le_top)).contDiffAt

theorem vCoeffOn_eq_vCoeff {D : Set ℝ} (hD : UniqueDiffOn ℝ D) {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄}
    (hH : ContDiff ℝ ∞ H) (hΦ : ∀ l, ContDiff ℝ ∞ (Φ l)) (m : ℕ) {s : ℝ} (hs : s ∈ D) (τ : ℝ) :
    vCoeffOn D H Φ m s τ = vCoeff H Φ m s τ := by
  unfold vCoeffOn vCoeff
  rw [iteratedDerivWithin_eq_iteratedDeriv hD (contDiffAt_nat_of_infty hH m s) hs]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [iteratedDerivWithin_eq_iteratedDeriv hD (contDiffAt_nat_of_infty (hΦ l) (m - l) s) hs]

theorem dysonOn_eq_dyson {D : Set ℝ} (hD : UniqueDiffOn ℝ D) {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄}
    (hH : ContDiff ℝ ∞ H) (hΦ : ∀ l, ContDiff ℝ ∞ (Φ l)) {s : ℝ} (hs : s ∈ D) :
    dysonOn D H Φ s = dyson H Φ s := by
  have : (fun m τ ↦ uCoeffOn D H Φ m s τ) = fun m τ ↦ uCoeff H Φ m s τ := by
    funext m τ
    rw [uCoeffOn, uCoeff, vCoeffOn_eq_vCoeff hD hH hΦ m hs]
  show dysonG _ = dysonG _
  rw [this]

theorem cellCoeffOn_eq_cellCoeff {D : Set ℝ} (hD : UniqueDiffOn ℝ D) {H : ℝ → 𝕄}
    {Φ : ℕ → ℝ → 𝕄} (hH : ContDiff ℝ ∞ H) (hΦ : ∀ l, ContDiff ℝ ∞ (Φ l)) (q : ℕ) {s : ℝ}
    (hs : s ∈ D) : cellCoeffOn D H Φ q s = cellCoeff H Φ q s := by
  rw [cellCoeffOn, cellCoeff, dysonOn_eq_dyson hD hH hΦ hs]

/-- Under the global hypotheses of `all_orders_formal`, the interval corrections coincide with the
global ones on `D`. -/
theorem PhiOn_eq_Phi {D : Set ℝ} (hD : UniqueDiffOn ℝ D) (H : ℝ → 𝕄)
    (hH : ∀ s, (H s).IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s p q, |(hH s).eigenvalues p - (hH s).eigenvalues q| ≤ w)
    (hsm : ContDiff ℝ ∞ H) : ∀ n, EqOn (PhiOn D H n) (Phi H n) D := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hs
    cases n with
    | zero => rw [PhiOn_zero, Phi_zero]
    | succ n =>
      have ht : ∀ l, 1 ≤ l → l ≤ n + 1 → EqOn (truncPhiOn D H (n + 1) l) (truncPhi H (n + 1) l) D := by
        intro l _ _ x hx
        unfold truncPhiOn truncPhi
        split_ifs with h
        · exact ih l h hx
        · rfl
      have hΦ : ∀ l, ContDiff ℝ ∞ (truncPhi H (n + 1) l) := fun l ↦ by
        unfold truncPhi
        split_ifs
        · exact contDiff_Phi H hH hw hwidth hsm l
        · exact contDiff_const
      rw [PhiOn_succ, Phi_succ, cellCoeffOn, cellCoeff, dysonOn_congr H hs (n + 1) ht,
        dysonOn_eq_dyson hD hsm hΦ hs]

/-- **Lemma `reg` (finite classes), on `D`.** For `H ∈ C^{K+1}(D)` Hermitian of width `w < 2π` on `D`,
`Φₙ ∈ C^{K+1-n}(D)` for `n ≤ K` (the note's regularity statement). -/
theorem contDiffOn_PhiOn_finite {D : Set ℝ} (hD : UniqueDiffOn ℝ D) (H : ℝ → 𝕄)
    (hH : ∀ s ∈ D, (H s).IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ D) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (K : ℕ) (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H D) :
    ∀ n, n ≤ K → ContDiffOn ℝ ((K + 1 - n : ℕ) : WithTop ℕ∞) (PhiOn D H n) D := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hnK
    cases n with
    | zero =>
      have : PhiOn D H 0 = fun _ ↦ 0 := funext fun s ↦ PhiOn_zero D H s
      rw [this]; exact contDiffOn_const
    | succ n =>
      have hent : ∀ l k : ℕ, l + k ≤ n + 1 → ContDiffOn ℝ ((K + 1 - (n + 1) : ℕ) : WithTop ℕ∞)
          (iteratedDerivWithin k (if l = 0 then H else truncPhiOn D H (n + 1) l) D) D := by
        intro l k hlk
        split_ifs with hl
        · exact contDiffOn_iteratedDerivWithin_of_le hD hsm k _ (by omega)
        · unfold truncPhiOn
          split_ifs with hl'
          · exact contDiffOn_iteratedDerivWithin_of_le hD (ih l hl' (by omega)) k _ (by omega)
          · have h0 : (0 : ℝ → 𝕄) = fun _ ↦ (0 : 𝕄) := rfl
            rw [h0]
            exact contDiffOn_iteratedDerivWithin_of_le hD (n := k + (K + 1 - (n + 1)))
              contDiffOn_const k _ le_rfl
      have hc := contDiffOn_cellCoeffOn' (n + 1) (natCast_le_infty _) hent
      have : PhiOn D H (n + 1) =
          fun s ↦ (-I) • cellAvgInv (H s) (cellCoeffOn D H (truncPhiOn D H (n + 1)) (n + 1) s) :=
        funext fun s ↦ PhiOn_succ D H n s
      rw [this]
      intro s hs
      have hinv := contDiffWithinAt_cellAvgInv_on' (natCast_le_infty _) hsm hs
        (isUnit_cellAvgL_of_hermitian (hH s hs) hw (hwidth s hs))
      exact ((hinv.of_le (natCast_le_natCast (by omega))).clm_apply (hc s hs)).const_smul (-I)

/-! ## The all-orders statement with hypotheses on `D` only -/

/-- Non-aliased form of `all_orders_on`: the width hypothesis is replaced by invertibility of the cell average
`S(ad_{H(s)})` (`cellAvgL`) for every `s`; see `isUnit_cellAvgL_iff_nonAliased`. -/
theorem all_orders_on_of_isUnit {D : Set ℝ} (hD : UniqueDiffOn ℝ D) (H : ℝ → 𝕄)
    (hH : ∀ s ∈ D, (H s).IsHermitian) (hunit : ∀ s ∈ D, IsUnit (cellAvgL (H s)))
    (hsm : ContDiffOn ℝ ∞ H D) :
    (∀ n, ContDiffOn ℝ ∞ (PhiOn D H n) D) ∧ (∀ n, ∀ s ∈ D, (PhiOn D H n s).IsHermitian) ∧
      (∀ q, 1 ≤ q → ∀ s ∈ D, cellCoeffOn D H (PhiOn D H) q s = 0) ∧
      (∀ (Ψ : ℕ → ℝ → 𝕄) (K : ℕ), (∀ n, 1 ≤ n → n ≤ K → ∀ s ∈ D, cellCoeffOn D H Ψ n s = 0) →
        ∀ n, 1 ≤ n → n ≤ K → EqOn (Ψ n) (PhiOn D H n) D) :=
  ⟨contDiffOn_PhiOn_of_isUnit hD H hunit hsm, PhiOn_isHermitian_of_isUnit H hH hunit,
    cellCoeffOn_PhiOn_eq_zero_of_isUnit H hunit, fun Ψ K hc ↦ PhiOn_unique_all_of_isUnit H hunit Ψ K hc⟩

/-- **Theorem 1 of `allorders.tex`, formal part, at all orders, hypotheses on `D` only.** Let
`D ⊆ ℝ` have unique differentiability (e.g. `D = Icc 0 1`) and let `H : ℝ → 𝕄` be `C^∞` on `D` and,
for `s ∈ D`, Hermitian with eigenvalue differences at most `w < 2π`. Then the corrections
`Φₙ = PhiOn D H n` of Definition 1 (with derivatives within `D`; `Φₙ = -i κ̂(ad_H) cₙ|_{Φₙ=0}`, i.e.
`-κ̂(ad_H) Ωₙ|_{Φₙ=0}`) are `C^∞` on `D` and Hermitian on `D`; every `ε`-coefficient `c_q(s)` of the
interaction-picture cell propagator of `H + Σ εⁿ Φₙ` vanishes for `s ∈ D` (so the cell condition
holds on `D` to every order `K`); and any family `Ψ` whose cell coefficients vanish on `D` through
order `K` agrees with `Φ` on `D` through order `K`. -/
theorem all_orders_on {D : Set ℝ} (hD : UniqueDiffOn ℝ D) (H : ℝ → 𝕄)
    (hH : ∀ s ∈ D, (H s).IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ D) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hsm : ContDiffOn ℝ ∞ H D) :
    (∀ n, ContDiffOn ℝ ∞ (PhiOn D H n) D) ∧ (∀ n, ∀ s ∈ D, (PhiOn D H n s).IsHermitian) ∧
      (∀ q, 1 ≤ q → ∀ s ∈ D, cellCoeffOn D H (PhiOn D H) q s = 0) ∧
      (∀ (Ψ : ℕ → ℝ → 𝕄) (K : ℕ), (∀ n, 1 ≤ n → n ≤ K → ∀ s ∈ D, cellCoeffOn D H Ψ n s = 0) →
        ∀ n, 1 ≤ n → n ≤ K → EqOn (Ψ n) (PhiOn D H n) D) :=
  all_orders_on_of_isUnit (hD := hD) (H := H) (hH := hH) (hsm := hsm)
    (hunit := fun s hs ↦ isUnit_cellAvgL_of_hermitian (hH s hs) hw (hwidth s hs))

/-- Non-aliased form of `all_orders_interval`: the width hypothesis is replaced by invertibility of the cell average
`S(ad_{H(s)})` (`cellAvgL`) for every `s`; see `isUnit_cellAvgL_iff_nonAliased`. -/
theorem all_orders_interval_of_isUnit (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s)))
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) :
    (∀ n, ContDiffOn ℝ ∞ (PhiOn (Icc 0 1) H n) (Icc 0 1)) ∧
      (∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (PhiOn (Icc 0 1) H n s).IsHermitian) ∧
      (∀ q, 1 ≤ q → ∀ s ∈ Icc (0 : ℝ) 1, cellCoeffOn (Icc 0 1) H (PhiOn (Icc 0 1) H) q s = 0) ∧
      (∀ (Ψ : ℕ → ℝ → 𝕄) (K : ℕ),
        (∀ n, 1 ≤ n → n ≤ K → ∀ s ∈ Icc (0 : ℝ) 1, cellCoeffOn (Icc 0 1) H Ψ n s = 0) →
        ∀ n, 1 ≤ n → n ≤ K → EqOn (Ψ n) (PhiOn (Icc 0 1) H n) (Icc 0 1)) :=
  all_orders_on_of_isUnit (uniqueDiffOn_Icc zero_lt_one) H hH hunit hsm

/-- **Theorem 1 of `allorders.tex`, formal part, at all orders, on the interval `[0, 1]`.** The
hypotheses are exactly those of the note restricted to `s ∈ [0, 1]` (with `C^∞` in place of
`C^{K+1}`): `H` is `C^∞` on `[0, 1]` and, for `s ∈ [0, 1]`, Hermitian with eigenvalue differences at
most `w < 2π`. Conclusions: the explicit corrections `PhiOn (Icc 0 1) H n` are `C^∞` on `[0, 1]` and
Hermitian there, all cell coefficients vanish on `[0, 1]`, and the corrections are unique on `[0, 1]`
among families solving the cell condition there. -/
theorem all_orders_interval (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) {w : ℝ}
    (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q,
      |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) :
    (∀ n, ContDiffOn ℝ ∞ (PhiOn (Icc 0 1) H n) (Icc 0 1)) ∧
      (∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (PhiOn (Icc 0 1) H n s).IsHermitian) ∧
      (∀ q, 1 ≤ q → ∀ s ∈ Icc (0 : ℝ) 1, cellCoeffOn (Icc 0 1) H (PhiOn (Icc 0 1) H) q s = 0) ∧
      (∀ (Ψ : ℕ → ℝ → 𝕄) (K : ℕ),
        (∀ n, 1 ≤ n → n ≤ K → ∀ s ∈ Icc (0 : ℝ) 1, cellCoeffOn (Icc 0 1) H Ψ n s = 0) →
        ∀ n, 1 ≤ n → n ≤ K → EqOn (Ψ n) (PhiOn (Icc 0 1) H n) (Icc 0 1)) :=
  all_orders_interval_of_isUnit (H := H) (hH := hH) (hsm := hsm)
    (hunit := fun s hs ↦ isUnit_cellAvgL_of_hermitian (hH s hs) hw (hwidth s hs))

/-- **Theorem 1 of `allorders.tex`, formal part, on `[0, 1]` with the note's finite regularity.** For
`H ∈ C^{K+1}([0, 1])`, Hermitian with eigenvalue differences at most `w < 2π` on `[0, 1]`: the corrections
satisfy `Φₙ ∈ C^{K+1-n}([0, 1])` for `n ≤ K` (Lemma `reg`), are Hermitian on `[0, 1]`, all cell
coefficients vanish on `[0, 1]` (in particular through order `K`, where they involve only the derivatives
`H^{(k)}`, `k ≤ K`, and `Φₗ^{(k)}`, `l + k ≤ K`, that exist), and the corrections are unique on `[0, 1]`
among families solving the cell condition there. -/
theorem all_orders_interval_finite (K : ℕ) (H : ℝ → 𝕄)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q,
      |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1)) :
    (∀ n, n ≤ K → ContDiffOn ℝ ((K + 1 - n : ℕ) : WithTop ℕ∞) (PhiOn (Icc 0 1) H n) (Icc 0 1)) ∧
      (∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (PhiOn (Icc 0 1) H n s).IsHermitian) ∧
      (∀ q, 1 ≤ q → ∀ s ∈ Icc (0 : ℝ) 1, cellCoeffOn (Icc 0 1) H (PhiOn (Icc 0 1) H) q s = 0) ∧
      (∀ (Ψ : ℕ → ℝ → 𝕄) (K' : ℕ),
        (∀ n, 1 ≤ n → n ≤ K' → ∀ s ∈ Icc (0 : ℝ) 1, cellCoeffOn (Icc 0 1) H Ψ n s = 0) →
        ∀ n, 1 ≤ n → n ≤ K' → EqOn (Ψ n) (PhiOn (Icc 0 1) H n) (Icc 0 1)) :=
  ⟨contDiffOn_PhiOn_finite (uniqueDiffOn_Icc zero_lt_one) H hH hw hwidth K hsm,
    PhiOn_isHermitian H hH hw hwidth, cellCoeffOn_PhiOn_eq_zero H hH hw hwidth,
    fun Ψ K' hc ↦ PhiOn_unique_all H hH hw hwidth Ψ K' hc⟩

end RoundedClocksExt
