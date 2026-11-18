/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersMagnus
public import RoundedClocksExt.AllOrdersCommuting

/-!
# All orders: Dyson coefficients of a commuting generator family are the exponential coefficients

Towards Proposition `comm` (all orders) of `analysis/higher-order/allorders.tex`. For a continuous
generator family `g_m(τ)` whose values all commute, the Dyson coefficients are the coefficients of the
exponential of the primitive: with `a_m(τ) = ∫_{-1/2}^{τ} g_m` and
`E_n = Σ_{r ≤ n} (-i)^r/r! · wordSum (a(τ)) r n = [εⁿ] exp(-i Σ_m ε^m a_m(τ))`,
`dysonG g n τ = E_n(τ)` (`dysonG_eq_expCoeff`). Consequently all cell coefficients vanish once every
`a_m(1/2) = ∫ g_m` vanishes (`dysonG_eq_zero_of_commute`): in the commuting case the cell condition is
exactly `∫_{-1/2}^{1/2} u_m = 0` for every `m ≥ 1`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## Algebra of `wordSum` -/

theorem wordSum_commute {c : ℕ → 𝕄} {Z : 𝕄} (hc : ∀ q, Commute (c q) Z) :
    ∀ r n, Commute (wordSum c r n) Z := by
  intro r
  induction r with
  | zero =>
    intro n
    rw [wordSum_zero_left]
    split_ifs
    · exact Commute.one_left Z
    · exact Commute.zero_left Z
  | succ r ih =>
    intro n
    rw [wordSum_succ]
    exact Commute.sum_left _ _ _ fun q _ ↦ (hc q).mul_left (ih (n - q))

theorem wordSum_eq_zero_of_lt {c : ℕ → 𝕄} : ∀ r n, n < r → wordSum c r n = 0 := by
  intro r
  induction r with
  | zero => intro n hn; exact absurd hn (Nat.not_lt_zero n)
  | succ r ih =>
    intro n hn
    rw [wordSum_succ]
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    have hq' := Finset.mem_Icc.mp hq
    rw [ih (n - q) (by omega), mul_zero]

theorem wordSum_eq_zero_of_zero {c : ℕ → 𝕄} (hc : ∀ q, 1 ≤ q → c q = 0) (r n : ℕ) :
    wordSum c (r + 1) n = 0 := by
  rw [wordSum_succ]
  refine Finset.sum_eq_zero fun q hq ↦ ?_
  rw [hc q (Finset.mem_Icc.mp hq).1, zero_mul]

/-- The triangular double sum `Σ_{q=1}^{n} Σ_{m=1}^{n-q}` is symmetric. -/
theorem sum_Icc_sub_comm {M : Type*} [AddCommMonoid M] (F : ℕ → ℕ → M) (n : ℕ) :
    ∑ q ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 (n - q), F q m =
      ∑ m ∈ Finset.Icc 1 n, ∑ q ∈ Finset.Icc 1 (n - m), F q m := by
  refine Finset.sum_comm' (s := Finset.Icc 1 n) (t := fun q ↦ Finset.Icc 1 (n - q))
    (t' := Finset.Icc 1 n) (s' := fun m ↦ Finset.Icc 1 (n - m)) ?_
  intro q m
  simp only [Finset.mem_Icc]
  omega

/-- **The derivative of `wordSum` along a commuting family.** If `a_m' = g_m` and all the `a`'s and
`g`'s commute, then `(wordSum a r n)' = r Σ_{m=1}^{n} g_m · wordSum a (r-1) (n-m)`. -/
theorem hasDerivAt_wordSum {a g : ℕ → ℝ → 𝕄} (ha : ∀ m τ, HasDerivAt (a m) (g m τ) τ)
    (hag : ∀ m m' τ, Commute (a m τ) (g m' τ)) :
    ∀ r n τ, HasDerivAt (fun σ ↦ wordSum (fun m ↦ a m σ) r n)
      ((r : ℂ) • ∑ m ∈ Finset.Icc 1 n, g m τ * wordSum (fun m ↦ a m τ) (r - 1) (n - m)) τ := by
  intro r
  induction r with
  | zero =>
    intro n τ
    have : (fun σ ↦ wordSum (fun m ↦ a m σ) 0 n) = fun _ ↦ (if n = 0 then (1 : 𝕄) else 0) :=
      funext fun σ ↦ wordSum_zero_left _ n
    rw [this]
    convert hasDerivAt_const τ (if n = 0 then (1 : 𝕄) else 0) using 1
    simp
  | succ r ih =>
    intro n τ
    have e : (fun σ ↦ wordSum (fun m ↦ a m σ) (r + 1) n) =
        fun σ ↦ ∑ q ∈ Finset.Icc 1 n, a q σ * wordSum (fun m ↦ a m σ) r (n - q) :=
      funext fun σ ↦ wordSum_succ _ r n
    rw [e]
    have h := HasDerivAt.sum (u := Finset.Icc 1 n)
      (A := fun q σ ↦ a q σ * wordSum (fun m ↦ a m σ) r (n - q))
      (A' := fun q ↦ g q τ * wordSum (fun m ↦ a m τ) r (n - q) +
        a q τ * ((r : ℂ) • ∑ m ∈ Finset.Icc 1 (n - q),
          g m τ * wordSum (fun m ↦ a m τ) (r - 1) (n - q - m)))
      (fun q _ ↦ (ha q τ).mul (ih (n - q) τ))
    convert h using 1
    · funext σ; simp only [Finset.sum_apply]
    -- the algebra: `(r+1) Σ_m g_m W_r(n-m) = Σ_q g_q W_r(n-q) + r Σ_m g_m W_r(n-m)`
    rw [Finset.sum_add_distrib, Nat.add_sub_cancel, Nat.cast_succ, add_smul, one_smul, add_comm]
    congr 1
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr; simp
    · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      have hR : ∀ q, a q τ * ((((r' + 1 : ℕ) : ℂ)) • ∑ m ∈ Finset.Icc 1 (n - q),
          g m τ * wordSum (fun m ↦ a m τ) r' (n - q - m)) =
          ∑ m ∈ Finset.Icc 1 (n - q), (((r' + 1 : ℕ) : ℂ)) •
            (g m τ * (a q τ * wordSum (fun m ↦ a m τ) r' (n - m - q))) := by
        intro q
        rw [mul_smul_comm, Finset.mul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← mul_assoc, (hag q m τ).eq, mul_assoc, show n - q - m = n - m - q by omega]
      simp_rw [hR]
      rw [Finset.sum_comm' (s := Finset.Icc 1 n) (t := fun q ↦ Finset.Icc 1 (n - q))
        (t' := Finset.Icc 1 n) (s' := fun m ↦ Finset.Icc 1 (n - m))
        (by intro q m; simp only [Finset.mem_Icc]; omega), Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [wordSum_succ, Finset.mul_sum, Finset.smul_sum]

/-! ## The exponential coefficients -/

/-- `E_n = Σ_{r ≤ n} (-i)^r/r! · wordSum c r n`, the coefficient of `εⁿ` in `exp(-i Σ_{m ≥ 1} ε^m c_m)`. -/
def expCoeff (c : ℕ → 𝕄) (n : ℕ) : 𝕄 :=
  ∑ r ∈ Finset.range (n + 1), ((-I) ^ r / (r.factorial : ℂ)) • wordSum c r n

theorem expCoeff_zero (c : ℕ → 𝕄) : expCoeff c 0 = 1 := by
  simp [expCoeff, wordSum_zero_left]

theorem expCoeff_eq_zero_of_zero {c : ℕ → 𝕄} (hc : ∀ q, 1 ≤ q → c q = 0) {n : ℕ} (hn : 1 ≤ n) :
    expCoeff c n = 0 := by
  unfold expCoeff
  rw [Finset.sum_range_succ']
  simp only [wordSum_eq_zero_of_zero hc, smul_zero, Finset.sum_const_zero, zero_add,
    wordSum_zero_left, if_neg (by omega : n ≠ 0), smul_zero]

/-- Extending the range of `expCoeff` beyond `n` changes nothing (`wordSum c r n = 0` for `r > n`). -/
theorem expCoeff_eq_sum_range {c : ℕ → 𝕄} {n N : ℕ} (hN : n + 1 ≤ N) :
    expCoeff c n = ∑ r ∈ Finset.range N, ((-I) ^ r / (r.factorial : ℂ)) • wordSum c r n := by
  unfold expCoeff
  rw [← Finset.sum_range_add_sum_Ico _ hN]
  rw [Finset.sum_eq_zero (s := Finset.Ico (n + 1) N) fun r hr ↦ ?_, add_zero]
  rw [wordSum_eq_zero_of_lt r n (by have := (Finset.mem_Ico.mp hr).1; omega), smul_zero]

/-- **`E_n' = -i Σ_{m=1}^{n} g_m E_{n-m}`** along a commuting family. -/
theorem hasDerivAt_expCoeff {a g : ℕ → ℝ → 𝕄} (ha : ∀ m τ, HasDerivAt (a m) (g m τ) τ)
    (hag : ∀ m m' τ, Commute (a m τ) (g m' τ)) (n : ℕ) (τ : ℝ) :
    HasDerivAt (fun σ ↦ expCoeff (fun m ↦ a m σ) n)
      ((-I) • ∑ m ∈ Finset.Icc 1 n, g m τ * expCoeff (fun m ↦ a m τ) (n - m)) τ := by
  have h := HasDerivAt.sum (u := Finset.range (n + 1))
    (A := fun r σ ↦ ((-I) ^ r / (r.factorial : ℂ)) • wordSum (fun m ↦ a m σ) r n)
    (A' := fun r ↦ ((-I) ^ r / (r.factorial : ℂ)) •
      ((r : ℂ) • ∑ m ∈ Finset.Icc 1 n, g m τ * wordSum (fun m ↦ a m τ) (r - 1) (n - m)))
    (fun r _ ↦ by
      have := (hasDerivAt_wordSum ha hag r n τ).const_smul ((-I) ^ r / (r.factorial : ℂ))
      simpa only [Pi.smul_def] using this)
  convert h using 1
  · funext σ; simp only [expCoeff, Finset.sum_apply]
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_smul, smul_zero, add_zero, Nat.add_sub_cancel, smul_smul]
  have hs : ∀ r : ℕ, (-I) ^ (r + 1) / ((r + 1).factorial : ℂ) * ((r + 1 : ℕ) : ℂ) =
      (-I) * ((-I) ^ r / (r.factorial : ℂ)) := by
    intro r
    rw [Nat.factorial_succ]
    push_cast
    have : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
    field_simp
    ring
  simp_rw [hs, ← smul_smul, ← Finset.smul_sum]
  congr 1
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' := Finset.mem_Icc.mp hm
  rw [expCoeff_eq_sum_range (N := n) (by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [mul_smul_comm]

/-! ## Dyson coefficients of a commuting family -/

/-- An integral of matrices commuting with `Z` commutes with `Z`. -/
theorem commute_intervalIntegral {f : ℝ → 𝕄} {Z : 𝕄} (hf : Continuous f)
    (hc : ∀ σ, Commute (f σ) Z) (a b : ℝ) : Commute (∫ σ in a..b, f σ) Z := by
  have hL := (ContinuousLinearMap.mulLeftRight ℂ 𝕄 Z (1 : 𝕄)).intervalIntegral_comp_comm
    (μ := volume) (hf.intervalIntegrable a b)
  have hR := (ContinuousLinearMap.mulLeftRight ℂ 𝕄 (1 : 𝕄) Z).intervalIntegral_comp_comm
    (μ := volume) (hf.intervalIntegrable a b)
  simp only [ContinuousLinearMap.mulLeftRight_apply, mul_one, one_mul] at hL hR
  show (∫ σ in a..b, f σ) * Z = Z * ∫ σ in a..b, f σ
  rw [← hR, ← hL]
  exact intervalIntegral.integral_congr fun σ _ ↦ (hc σ).eq

/-- **Dyson coefficients of a commuting family are the exponential coefficients of the primitive.** -/
theorem dysonG_eq_expCoeff {g : ℕ → ℝ → 𝕄} (hg : ∀ m, Continuous (g m))
    (hcomm : ∀ m m' τ τ', Commute (g m τ) (g m' τ')) :
    ∀ q τ, dysonG g q τ = expCoeff (fun m ↦ ∫ σ in (-1 / 2 : ℝ)..τ, g m σ) q := by
  set a : ℕ → ℝ → 𝕄 := fun m τ ↦ ∫ σ in (-1 / 2 : ℝ)..τ, g m σ with ha_def
  have ha : ∀ m τ, HasDerivAt (a m) (g m τ) τ := fun m τ ↦
    intervalIntegral.integral_hasDerivAt_right ((hg m).intervalIntegrable _ _)
      ((hg m).stronglyMeasurableAtFilter _ _) (hg m).continuousAt
  have hag : ∀ m m' τ, Commute (a m τ) (g m' τ) := fun m m' τ ↦
    commute_intervalIntegral (hg m) (fun σ ↦ hcomm m m' σ τ) _ _
  have hE := hasDerivAt_expCoeff ha hag
  have hEc : ∀ n, Continuous (fun σ ↦ expCoeff (fun m ↦ a m σ) n) := fun n ↦
    continuous_iff_continuousAt.mpr fun τ ↦ (hE n τ).continuousAt
  have hE0 : ∀ n, 1 ≤ n → expCoeff (fun m ↦ a m (-1 / 2)) n = 0 := fun n hn ↦
    expCoeff_eq_zero_of_zero (fun q _ ↦ by simp [ha_def]) hn
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro τ
    cases q with
    | zero => rw [dysonG_zero, expCoeff_zero]
    | succ q =>
      rw [dysonG_succ]
      have hint : IntervalIntegrable (fun σ ↦ (-I) • ∑ m ∈ Finset.Icc 1 (q + 1),
          g m σ * expCoeff (fun m ↦ a m σ) (q + 1 - m)) volume (-1 / 2 : ℝ) τ :=
        (continuous_const.smul (continuous_finset_sum _ fun m _ ↦ (hg m).mul (hEc _))).intervalIntegrable
          _ _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -1 / 2) (b := τ)
        (f := fun σ ↦ expCoeff (fun m ↦ a m σ) (q + 1)) (fun σ _ ↦ hE (q + 1) σ) hint
      simp only [] at hftc
      rw [hE0 (q + 1) (by omega), sub_zero, intervalIntegral.integral_smul] at hftc
      rw [← hftc]
      refine congrArg (fun X : 𝕄 ↦ (-I) • X) (intervalIntegral.integral_congr fun σ _ ↦ ?_)
      rw [sum_Icc_one]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [ih (q - m) (by omega) σ, show q + 1 - (m + 1) = q - m by omega]

/-- **The cell condition in the commuting case** is `∫ g_m = 0` for every `m ≥ 1`: then every Dyson
coefficient `U_q(1/2)`, `q ≥ 1`, vanishes. -/
theorem dysonG_eq_zero_of_commute {g : ℕ → ℝ → 𝕄} (hg : ∀ m, Continuous (g m))
    (hcomm : ∀ m m' τ τ', Commute (g m τ) (g m' τ'))
    (h0 : ∀ m, 1 ≤ m → (∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g m σ) = 0) {q : ℕ} (hq : 1 ≤ q) :
    dysonG g q (1 / 2) = 0 := by
  rw [dysonG_eq_expCoeff hg hcomm]
  exact expCoeff_eq_zero_of_zero (fun m hm ↦ h0 m hm) hq

/-! ## The commuting case at all orders -/

/-- The cell moments `m_k = ∫_{-1/2}^{1/2} τ^k/k! dτ` (the coefficients of `∫ e^{τx} dτ = sinh(x/2)/(x/2)`). -/
def cellMoment (k : ℕ) : ℂ := ∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ((τ ^ k / k.factorial : ℝ) : ℂ)

/-- The coefficients `bₙ` of the inverse series `(x/2)/sinh(x/2) = 1/Σ_k m_k x^k`:
`b₀ = 1`, `bₙ = -Σ_{l<n} m_{n-l} b_l` (the note's `(2 - 2^{2k}) B_{2k} / ((2k)! 4^k)` for `n = 2k`, `0` for odd `n`). -/
def invMoment : ℕ → ℂ
  | 0 => 1
  | n + 1 => -∑ l ∈ Finset.range (n + 1),
      cellMoment (n + 1 - l) * (if h : l < n + 1 then invMoment l else 0)
decreasing_by all_goals omega

theorem invMoment_zero : invMoment 0 = 1 := by rw [invMoment]

theorem invMoment_succ (n : ℕ) :
    invMoment (n + 1) = -∑ l ∈ Finset.range (n + 1), cellMoment (n + 1 - l) * invMoment l := by
  rw [invMoment]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [dif_pos (Finset.mem_range.mp hl)]

theorem cellMoment_zero : cellMoment 0 = 1 := by
  simp [cellMoment]
  norm_num

/-- The defining identity `Σ_{l=0}^{n} m_{n-l} b_l = 0` for `n ≥ 1`. -/
theorem sum_cellMoment_invMoment (n : ℕ) :
    ∑ l ∈ Finset.range (n + 1 + 1), cellMoment (n + 1 - l) * invMoment l = 0 := by
  rw [Finset.sum_range_succ, Nat.sub_self, cellMoment_zero, one_mul, invMoment_succ, add_neg_cancel]

/-- `iteratedDerivWithin k (iteratedDerivWithin l f D) D = iteratedDerivWithin (k + l) f D` on `D`. -/
theorem iteratedDerivWithin_iteratedDerivWithin_eqOn {D : Set ℝ} (f : ℝ → 𝕄) (l : ℕ) :
    ∀ k, EqOn (iteratedDerivWithin k (iteratedDerivWithin l f D) D) (iteratedDerivWithin (k + l) f D)
      D := by
  intro k
  induction k with
  | zero => intro s _; rw [iteratedDerivWithin_zero, zero_add]
  | succ k ih =>
    intro s hs
    rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih hs), show k + 1 + l = (k + l) + 1 by omega,
      iteratedDerivWithin_succ]

/-- The candidate corrections of the commuting case: `Ψₙ(s) = bₙ H^{(n)}(s)`. -/
def commPhi (D : Set ℝ) (H : ℝ → 𝕄) (n : ℕ) : ℝ → 𝕄 := fun s ↦ invMoment n • iteratedDerivWithin n H D s

/-- `vₘ(τ)` for the candidate: `(Σ_{l ≤ m} τ^{m-l}/(m-l)! b_l) • H^{(m)}(s)`. -/
theorem vCoeffOn_commPhi {D : Set ℝ} (hD : UniqueDiffOn ℝ D) {H : ℝ → 𝕄}
    (hsm : ContDiffOn ℝ ∞ H D) (m : ℕ) {s : ℝ} (hs : s ∈ D) (τ : ℝ) :
    vCoeffOn D H (commPhi D H) m s τ =
      (∑ l ∈ Finset.range (m + 1), ((τ ^ (m - l) / (m - l).factorial : ℝ) : ℂ) * invMoment l) •
        iteratedDerivWithin m H D s := by
  unfold vCoeffOn
  rw [Finset.sum_range_succ', sum_Icc_one, add_smul, Finset.sum_smul, Nat.sub_zero, invMoment_zero,
    mul_one, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' := Finset.mem_range.mp hk
  have hcd : ContDiffWithinAt ℝ ((m - (k + 1) : ℕ) : WithTop ℕ∞)
      (iteratedDerivWithin (k + 1) H D) D s :=
    ((contDiffOn_iteratedDerivWithin hD hsm (k + 1)).of_le (natCast_le_infty _)) s hs
  have e : commPhi D H (k + 1) = invMoment (k + 1) • iteratedDerivWithin (k + 1) H D := rfl
  rw [e, iteratedDerivWithin_const_smul hs hD _ hcd, smul_smul,
    iteratedDerivWithin_iteratedDerivWithin_eqOn H (k + 1) (m - (k + 1)) hs,
    show m - (k + 1) + (k + 1) = m by omega]

/-- The generators of the candidate commute with `H(s)` and with each other. -/
theorem uCoeffOn_commPhi {D : Set ℝ} (hD : UniqueDiffOn ℝ D) {H : ℝ → 𝕄}
    (hsm : ContDiffOn ℝ ∞ H D) (hcomm : ∀ s ∈ D, ∀ t ∈ D, Commute (H s) (H t)) (m : ℕ) {s : ℝ}
    (hs : s ∈ D) (τ : ℝ) :
    uCoeffOn D H (commPhi D H) m s τ =
      (∑ l ∈ Finset.range (m + 1), ((τ ^ (m - l) / (m - l).factorial : ℝ) : ℂ) * invMoment l) •
        iteratedDerivWithin m H D s := by
  rw [uCoeffOn, vCoeffOn_commPhi hD hsm m hs, conjH_smul,
    conjH_of_commute (commute_iteratedDerivWithin_left hD hsm hcomm m s hs s hs)]

/-- **Proposition `comm`, all orders.** If all `H(t)`, `t ∈ D`, commute, then `Φₙ = bₙ H^{(n)}` on `D`
for every `n ≥ 1`, where `bₙ` are the coefficients of `(x/2)/sinh(x/2)` (`invMoment`). -/
theorem PhiOn_eq_commPhi {D : Set ℝ} (hD : UniqueDiffOn ℝ D) (H : ℝ → 𝕄)
    (hH : ∀ s ∈ D, (H s).IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ D) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hsm : ContDiffOn ℝ ∞ H D) (hcomm : ∀ s ∈ D, ∀ t ∈ D, Commute (H s) (H t)) :
    ∀ n, 1 ≤ n → EqOn (commPhi D H n) (PhiOn D H n) D := by
  intro n hn
  refine PhiOn_unique_all H hH hw hwidth (commPhi D H) n ?_ n hn le_rfl
  intro q hq _ s hs
  have hu : ∀ m τ, uCoeffOn D H (commPhi D H) m s τ =
      (∑ l ∈ Finset.range (m + 1), ((τ ^ (m - l) / (m - l).factorial : ℝ) : ℂ) * invMoment l) •
        iteratedDerivWithin m H D s := fun m τ ↦ uCoeffOn_commPhi hD hsm hcomm m hs τ
  -- the cell condition in the commuting case: `∫ u_m = 0`
  have h0 : ∀ m, 1 ≤ m → (∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), uCoeffOn D H (commPhi D H) m s τ) = 0 := by
    intro m hm
    simp_rw [hu]
    rw [intervalIntegral.integral_smul_const]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have : (∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ∑ l ∈ Finset.range (m' + 1 + 1),
        ((τ ^ (m' + 1 - l) / (m' + 1 - l).factorial : ℝ) : ℂ) * invMoment l) =
        ∑ l ∈ Finset.range (m' + 1 + 1), cellMoment (m' + 1 - l) * invMoment l := by
      rw [intervalIntegral.integral_finset_sum]
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [intervalIntegral.integral_mul_const]
        rfl
      · intro l _
        exact ((Complex.continuous_ofReal.comp ((continuous_pow _).div_const _)).mul
          continuous_const).intervalIntegrable _ _
    rw [this, sum_cellMoment_invMoment, zero_smul]
  have hcomm' : ∀ m m' τ τ', Commute (uCoeffOn D H (commPhi D H) m s τ)
      (uCoeffOn D H (commPhi D H) m' s τ') := by
    intro m m' τ τ'
    rw [hu, hu]
    exact (commute_iteratedDerivWithin hD hsm hcomm m m' s hs s hs).smul_left _ |>.smul_right _
  have hcont : ∀ m, Continuous (fun τ ↦ uCoeffOn D H (commPhi D H) m s τ) := fun m ↦
    continuous_uCoeffOn D H _ m s
  unfold cellCoeffOn dysonOn
  exact dysonG_eq_zero_of_commute hcont hcomm' h0 hq

/-! ## The coefficients: odd ones vanish, `b₂ = -1/24`, `b₄ = 7/5760` -/

theorem cellMoment_eq (k : ℕ) :
    cellMoment k = ((((1 / 2 : ℝ) ^ (k + 1) - (-1 / 2 : ℝ) ^ (k + 1)) / (k + 1) / k.factorial : ℝ) : ℂ) := by
  unfold cellMoment
  rw [intervalIntegral.integral_ofReal]
  congr 1
  rw [intervalIntegral.integral_div, integral_pow]

theorem cellMoment_odd {k : ℕ} (hk : Odd k) : cellMoment k = 0 := by
  rw [cellMoment_eq]
  have he : Even (k + 1) := hk.add_one
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, he.neg_pow, sub_self, zero_div, zero_div,
    Complex.ofReal_zero]

theorem cellMoment_one : cellMoment 1 = 0 := cellMoment_odd odd_one
theorem cellMoment_three : cellMoment 3 = 0 := cellMoment_odd (by decide)

theorem cellMoment_two : cellMoment 2 = 1 / 24 := by
  rw [cellMoment_eq]; push_cast; norm_num [Nat.factorial]

theorem cellMoment_four : cellMoment 4 = 1 / 1920 := by
  rw [cellMoment_eq]; push_cast; norm_num [Nat.factorial]

/-- `b_{2k+1} = 0`. -/
theorem invMoment_odd : ∀ n, Odd n → invMoment n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hn.pos; omega⟩
    rw [invMoment_succ, neg_eq_zero]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hl' := Finset.mem_range.mp hl
    rcases Nat.even_or_odd l with hle | hlo
    · have hodd : Odd (m + 1 - l) := by
        obtain ⟨a, ha⟩ := hn
        obtain ⟨b, hb⟩ := hle
        exact ⟨a - b, by omega⟩
      rw [cellMoment_odd hodd, zero_mul]
    · rw [ih l hl' hlo, mul_zero]

theorem invMoment_one : invMoment 1 = 0 := invMoment_odd 1 odd_one
theorem invMoment_three : invMoment 3 = 0 := invMoment_odd 3 (by decide)

theorem invMoment_two : invMoment 2 = -(1 / 24) := by
  rw [invMoment_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.add_sub_cancel, invMoment_zero, invMoment_one, mul_one, mul_zero,
    add_zero]
  norm_num [cellMoment_two]

theorem invMoment_four : invMoment 4 = 7 / 5760 := by
  rw [invMoment_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.sub_zero, invMoment_zero, invMoment_one, invMoment_two, invMoment_three,
    show 3 + 1 - 1 = 3 by rfl, show 3 + 1 - 2 = 2 by rfl, show 3 + 1 - 3 = 1 by rfl,
    cellMoment_three, cellMoment_two, cellMoment_one, mul_one, mul_zero, add_zero]
  norm_num [cellMoment_four]

/-- **Proposition `comm`, odd orders:** `Φ_{2k+1} = 0` on `D` in the commuting case. -/
theorem PhiOn_odd_eq_zero_of_commute {D : Set ℝ} (hD : UniqueDiffOn ℝ D) (H : ℝ → 𝕄)
    (hH : ∀ s ∈ D, (H s).IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ D) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hsm : ContDiffOn ℝ ∞ H D) (hcomm : ∀ s ∈ D, ∀ t ∈ D, Commute (H s) (H t)) {n : ℕ} (hn : Odd n) :
    ∀ s ∈ D, PhiOn D H n s = 0 := by
  intro s hs
  rw [← PhiOn_eq_commPhi hD H hH hw hwidth hsm hcomm n hn.pos hs, commPhi, invMoment_odd n hn,
    zero_smul]

/-- **Proposition `comm`, `Φ₂ = -H''/24`** (all-orders route). -/
theorem PhiOn_two_eq_of_commute' {D : Set ℝ} (hD : UniqueDiffOn ℝ D) (H : ℝ → 𝕄)
    (hH : ∀ s ∈ D, (H s).IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ D) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hsm : ContDiffOn ℝ ∞ H D) (hcomm : ∀ s ∈ D, ∀ t ∈ D, Commute (H s) (H t)) :
    ∀ s ∈ D, PhiOn D H 2 s = (-(1 / 24) : ℂ) • iteratedDerivWithin 2 H D s := by
  intro s hs
  rw [← PhiOn_eq_commPhi hD H hH hw hwidth hsm hcomm 2 (by norm_num) hs, commPhi, invMoment_two]

/-- **Proposition `comm`, `Φ₄ = 7 H⁗/5760`.** -/
theorem PhiOn_four_eq_of_commute {D : Set ℝ} (hD : UniqueDiffOn ℝ D) (H : ℝ → 𝕄)
    (hH : ∀ s ∈ D, (H s).IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ D) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hsm : ContDiffOn ℝ ∞ H D) (hcomm : ∀ s ∈ D, ∀ t ∈ D, Commute (H s) (H t)) :
    ∀ s ∈ D, PhiOn D H 4 s = (7 / 5760 : ℂ) • iteratedDerivWithin 4 H D s := by
  intro s hs
  rw [← PhiOn_eq_commPhi hD H hH hw hwidth hsm hcomm 4 (by norm_num) hs, commPhi, invMoment_four]

end RoundedClocksExt
