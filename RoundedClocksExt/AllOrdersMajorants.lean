/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersCell
public import UnitaryProducts.PaperProof.GeneralSeries

/-!
# Lemma `maj` (majorants): first pieces

Lemma `maj` of `analysis/higher-order/allorders.tex`: for `g(x) = Σ gₙ xⁿ` with `gₙ ≥ 0` and radius `R`,
and matrices `A, B₁, …, B_j, Y` with `‖ad_A‖ ≤ r < R`, the map `t ↦ g(ad_{A + Σ tᵢ Bᵢ}) Y` is analytic
near `t = 0` and `‖∂_{t₁} ⋯ ∂_{t_j} g(ad_{A + Σ tᵢ Bᵢ}) Y |_{t=0}‖ ≤ g^{(j)}(r) ∏ 2‖Bᵢ‖ ‖Y‖`.

This file proves
* the analyticity claim, for the frozen library's `NonnegativeSeries` (radius `2π`):
  `analyticAt_commutatorSeries_affine` (over `ℂ`, `t ∈ ℂ^j`) and `analyticAt_commutatorSeries_affine_real`,
  through the generic `analyticAt_algebraSeries_apply` (series evaluation composed with a linear map and an
  input is analytic);
* the combinatorial heart of the bound. One direction, one power: with
  `(M + tN)ⁿ = Σ_j t^j · powCoeff M N n j` (`pow_add_smul_eq_sum_powCoeff`),
  `‖powCoeff M N n j‖ ≤ C(n, j) ‖M‖^{n-j} ‖N‖^j` (`norm_powCoeff_le`: each coefficient is a sum of
  `C(n, j)` words with `j` factors `N`), and `(d/dt)^j (M + tN)ⁿ |_{t=0} = j! · powCoeff M N n j`
  (`iteratedDeriv_pow_add_smul_zero`), hence
  `‖(d/dt)^j (M + tN)ⁿ |_{t=0}‖ ≤ n!/(n-j)! ‖M‖^{n-j} ‖N‖^j` (`norm_iteratedDeriv_pow_add_smul_zero_le`); in the
  matrix case with the note's constants, `‖(d/dt)^j (ad_{A+tB})ⁿ Y|_{t=0}‖ ≤ n!/(n-j)! ‖ad_A‖^{n-j} (2‖B‖)^j ‖Y‖`
  (`norm_iteratedDeriv_adL_pow_zero_le`), the `n`-th term of the note's bound (summed against `gₙ` it gives
  `g^{(j)}(r) (2‖B‖)^j ‖Y‖`). Mixed directions: the coefficient of `∏_{i∈S} tᵢ` in `(M + Σ tᵢ Nᵢ)ⁿ`
  (`mixedCoeff`, the note's sum of `n!/(n-|S|)!` words) satisfies
  `‖mixedCoeff M N n S‖ ≤ n!/(n-|S|)! ‖M‖^{n-|S|} ∏_{i∈S} ‖Nᵢ‖` (`norm_mixedCoeff_le`).
* the scalar side of the bound: `g^{(k)}(r) = Σₙ c_{n+k} (n+k)!/n! rⁿ` for `0 < r < 2π`
  (`iteratedDeriv_scalarSeries_eq_tsum`, via the shifted coefficient series `shiftD`, which is again a
  `NonnegativeSeries`: `nonnegativeSeries_iterate_shiftD`, `hasDerivAt_scalarSeries_shiftD`).
* the series, one direction: termwise differentiation `j` times on `|t| < δ` (`hasDerivAt_powSeriesDeriv`,
  `iteratedDeriv_powSeries`, from the majorant at a general point `norm_iteratedDeriv_pow_add_smul_le`), the bound
  `norm_iteratedDeriv_powSeries_zero_le` in any normed algebra, and on matrices with the library's
  `commutatorSeries`: `norm_iteratedDeriv_commutatorSeries_zero_le` and **`lemma_maj_one_direction`**:
  for `‖ad_A‖ ≤ r < 2π`, `‖(d/dt)^j g(ad_{A+tB}) Y |_{t=0}‖ ≤ g^{(j)}(r) (2‖B‖)^j ‖Y‖` — Lemma `maj` with all
  `j` directions equal.
Not done here: the identification of `mixedCoeff` with the mixed partial derivative and hence the mixed-direction
series bound (see `analysis/autopilot/AO-STATE.md`, pass 4).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

/-! ## The coefficients of `(M + tN)ⁿ` and their majorant -/

section PowCoeff

variable {A : Type*} [NormedRing A] [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]

/-- The coefficient of `t^j` in `(M + tN)ⁿ` (a sum of `C(n, j)` words with `j` factors `N`). -/
def powCoeff (M N : A) : ℕ → ℕ → A
  | 0, j => if j = 0 then 1 else 0
  | n + 1, 0 => powCoeff M N n 0 * M
  | n + 1, j + 1 => powCoeff M N n (j + 1) * M + powCoeff M N n j * N

omit [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
theorem powCoeff_zero_zero (M N : A) : powCoeff M N 0 0 = 1 := by simp [powCoeff]

omit [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
theorem powCoeff_zero_succ (M N : A) (j : ℕ) : powCoeff M N 0 (j + 1) = 0 := by simp [powCoeff]

omit [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
theorem powCoeff_succ_zero (M N : A) (n : ℕ) : powCoeff M N (n + 1) 0 = powCoeff M N n 0 * M := by
  rw [powCoeff]

omit [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
theorem powCoeff_succ_succ (M N : A) (n j : ℕ) :
    powCoeff M N (n + 1) (j + 1) = powCoeff M N n (j + 1) * M + powCoeff M N n j * N := by
  rw [powCoeff]

omit [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
theorem powCoeff_eq_zero_of_lt (M N : A) : ∀ n j, n < j → powCoeff M N n j = 0 := by
  intro n
  induction n with
  | zero =>
    intro j hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact powCoeff_zero_succ M N k
  | succ n ih =>
    intro j hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [powCoeff_succ_succ, ih (k + 1) (by omega), ih k (by omega), zero_mul, zero_mul, add_zero]

/-- `(M + tN)ⁿ = Σ_{j ≤ n} t^j · powCoeff M N n j`. -/
theorem pow_add_smul_eq_sum_powCoeff (M N : A) (t : ℝ) :
    ∀ n, (M + t • N) ^ n = ∑ j ∈ Finset.range (n + 1), t ^ j • powCoeff M N n j := by
  intro n
  induction n with
  | zero => simp [powCoeff_zero_zero]
  | succ n ih =>
    rw [pow_succ, ih, Finset.sum_mul]
    simp_rw [mul_add, smul_mul_assoc, mul_smul_comm, Finset.sum_add_distrib]
    -- left: Σ_{j ≤ n} t^j • (c_j M) + Σ_{j ≤ n} t^j • t • (c_j N)
    -- right: Σ_{j ≤ n+1} t^j • c_{n+1,j}
    rw [Finset.sum_range_succ' (fun j ↦ t ^ j • powCoeff M N (n + 1) j),
      Finset.sum_range_succ' (fun x ↦ t ^ x • (powCoeff M N n x * M))]
    simp_rw [powCoeff_succ_succ, powCoeff_succ_zero, smul_add, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ (fun k ↦ t ^ (k + 1) • (powCoeff M N n (k + 1) * M)),
      powCoeff_eq_zero_of_lt M N n (n + 1) (by omega), zero_mul, smul_zero, add_zero]
    simp_rw [smul_smul, ← pow_succ]
    abel

omit [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
/-- **The majorant:** `‖powCoeff M N n j‖ ≤ C(n, j) ‖M‖^{n-j} ‖N‖^j`. -/
theorem norm_powCoeff_le (M N : A) (h1 : ‖(1 : A)‖ ≤ 1) :
    ∀ n j, ‖powCoeff M N n j‖ ≤ (n.choose j : ℝ) * ‖M‖ ^ (n - j) * ‖N‖ ^ j := by
  intro n
  induction n with
  | zero =>
    intro j
    cases j with
    | zero => simpa [powCoeff_zero_zero] using h1
    | succ j => simp [powCoeff_zero_succ]
  | succ n ih =>
    intro j
    cases j with
    | zero =>
      rw [powCoeff_succ_zero]
      refine (norm_mul_le _ _).trans ?_
      have := ih 0
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, pow_zero, mul_one]
        at this ⊢
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
    | succ j =>
      rw [powCoeff_succ_succ]
      refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
      have h1 := ih (j + 1)
      have h2 := ih j
      rcases lt_or_ge (j + 1) (n + 1) with hlt | hge
      · -- j + 1 ≤ n: Pascal
        have hsub : n + 1 - (j + 1) = n - (j + 1) + 1 := by omega
        have hsub2 : n - j = n - (j + 1) + 1 := by omega
        rw [hsub, Nat.choose_succ_succ, Nat.cast_add]
        rw [hsub2] at h2
        calc ‖powCoeff M N n (j + 1)‖ * ‖M‖ + ‖powCoeff M N n j‖ * ‖N‖
            ≤ ((n.choose (j + 1) : ℝ) * ‖M‖ ^ (n - (j + 1)) * ‖N‖ ^ (j + 1)) * ‖M‖ +
              ((n.choose j : ℝ) * ‖M‖ ^ (n - (j + 1) + 1) * ‖N‖ ^ j) * ‖N‖ :=
              add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
                (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
          _ = ((n.choose j : ℝ) + (n.choose (j + 1) : ℝ)) * ‖M‖ ^ (n - (j + 1) + 1) *
              ‖N‖ ^ (j + 1) := by ring
      · -- j + 1 > n: the first coefficient vanishes
        rw [powCoeff_eq_zero_of_lt M N n (j + 1) (by omega), norm_zero, zero_mul, zero_add]
        rcases eq_or_lt_of_le hge with heq | hlt'
        · -- j = n
          have hj : j = n := by omega
          subst hj
          simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, one_mul] at h2 ⊢
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        · -- j > n: everything vanishes
          rw [powCoeff_eq_zero_of_lt M N n j (by omega), norm_zero, zero_mul,
            Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_mul]

/-- `(d/dt)^j (M + tN)ⁿ |_{t=0} = j! · powCoeff M N n j`. -/
theorem iteratedDeriv_pow_add_smul_zero (M N : A) (n j : ℕ) :
    iteratedDeriv j (fun t : ℝ ↦ (M + t • N) ^ n) 0 = (j.factorial : ℝ) • powCoeff M N n j := by
  have hfun : (fun t : ℝ ↦ (M + t • N) ^ n) =
      fun t ↦ ∑ k ∈ Finset.range (n + 1), t ^ k • powCoeff M N n k :=
    funext fun t ↦ pow_add_smul_eq_sum_powCoeff M N t n
  rw [hfun, iteratedDeriv_fun_sum (fun k _ ↦ ((contDiff_id.pow k).smul contDiff_const).contDiffAt)]
  rw [Finset.sum_congr rfl (fun k _ ↦ iteratedDeriv_smul_const (f := fun t : ℝ ↦ t ^ k)
    (by fun_prop) (powCoeff M N n k))]
  simp_rw [iteratedDeriv_fun_pow_zero, Nat.cast_ite, Nat.cast_zero, ite_smul, zero_smul,
    Finset.sum_ite_eq]
  split_ifs with hj
  · rfl
  · rw [powCoeff_eq_zero_of_lt M N n j (by rw [Finset.mem_range] at hj; omega), smul_zero]

/-- **Lemma `maj`, one direction, one power:**
`‖(d/dt)^j (M + tN)ⁿ |_{t=0}‖ ≤ n!/(n-j)! ‖M‖^{n-j} ‖N‖^j` (`n!/(n-j)! = n.descFactorial j`). -/
theorem norm_iteratedDeriv_pow_add_smul_zero_le (M N : A) (h1 : ‖(1 : A)‖ ≤ 1) (n j : ℕ) :
    ‖iteratedDeriv j (fun t : ℝ ↦ (M + t • N) ^ n) 0‖ ≤
      (n.descFactorial j : ℝ) * ‖M‖ ^ (n - j) * ‖N‖ ^ j := by
  rw [iteratedDeriv_pow_add_smul_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using norm_powCoeff_le M N h1 n j)
    (by positivity)

end PowCoeff

/-! ## Analyticity of `t ↦ g(ad_{A + Σ tᵢ Bᵢ}) Y` -/

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [Nontrivial E]

/-- Series evaluation composed with a linear map and an input is analytic (the analytic form of the
library's `NonnegativeSeries.contDiffAt_apply`). -/
theorem analyticAt_algebraSeries_apply {c : ℕ → ℝ} (hc : NonnegativeSeries c)
    (L : E →L[ℂ] (E →L[ℂ] E)) (a b : E) (ha : ‖L a‖ < 2 * π) :
    AnalyticAt ℂ (fun p : E × E ↦ algebraSeries c (L p.1) p.2) (a, b) := by
  have hs : AnalyticAt ℂ (algebraSeries c : (E →L[ℂ] E) → (E →L[ℂ] E)) (L a) :=
    hc.analytic _ (mem_ball_zero_iff.mpr ha)
  have hl : AnalyticAt ℂ (fun p : E × E ↦ L p.1) (a, b) := (L.analyticAt _).comp analyticAt_fst
  have h1 : AnalyticAt ℂ (fun p : E × E ↦ algebraSeries c (L p.1)) (a, b) := hs.comp_of_eq hl rfl
  have h2 : AnalyticAt ℂ (fun p : E × E ↦ (algebraSeries c (L p.1), p.2)) (a, b) :=
    h1.prod analyticAt_snd
  have hb := (ContinuousLinearMap.id ℂ (E →L[ℂ] E)).analyticAt_bilinear (algebraSeries c (L a), b)
  exact hb.comp_of_eq h2 rfl

end Generic

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **Lemma `maj`, analyticity.** For a nonnegative series `g` of radius `2π` and `‖ad_A‖ < 2π`,
`t ↦ g(ad_{A + Σ tᵢ Bᵢ}) Y` is complex-analytic at `t = 0` (`t ∈ ℂ^j`). -/
theorem analyticAt_commutatorSeries_affine [NeZero d] {c : ℕ → ℝ} (hc : NonnegativeSeries c) {j : ℕ}
    (A : 𝕄) (B : Fin j → 𝕄) (Y : 𝕄) (hA : ‖adL A‖ < 2 * π) :
    AnalyticAt ℂ (fun t : Fin j → ℂ ↦ commutatorSeries c (A + ∑ i, t i • B i) Y) 0 := by
  let L : (Fin j → ℂ) →L[ℂ] 𝕄 :=
    ∑ i, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin j ↦ ℂ) i).smulRight (B i)
  have hL : ∀ t : Fin j → ℂ, L t = ∑ i, t i • B i := fun t ↦ by simp [L]
  have h1 : AnalyticAt ℂ (fun t : Fin j → ℂ ↦ (A + ∑ i, t i • B i, Y)) 0 := by
    refine (((analyticAt_const (v := A)).add (L.analyticAt (0 : Fin j → ℂ))).prod
      (analyticAt_const (v := Y))).congr (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [Pi.add_apply, hL]
  have hadL : ∀ X : 𝕄, adLCLM d X = adL X := fun X ↦ by
    rw [adLCLM, adL, ContinuousLinearMap.sub_apply]
  have h0 : A + ∑ i, (0 : Fin j → ℂ) i • B i = A := by simp
  have hA' : ‖adLCLM d (A + ∑ i, (0 : Fin j → ℂ) i • B i)‖ < 2 * π := by
    rw [h0, hadL]; exact hA
  have hg := analyticAt_algebraSeries_apply (E := 𝕄) hc (adLCLM d)
    (A + ∑ i, (0 : Fin j → ℂ) i • B i) Y hA'
  refine (hg.comp_of_eq h1 rfl).congr (Filter.Eventually.of_forall fun t ↦ ?_)
  show algebraSeries c (adLCLM d (A + ∑ i, t i • B i)) Y = _
  rw [hadL]
  rfl

/-- The same, as a real-analytic function of real parameters. -/
theorem analyticAt_commutatorSeries_affine_real [NeZero d] {c : ℕ → ℝ} (hc : NonnegativeSeries c)
    {j : ℕ} (A : 𝕄) (B : Fin j → 𝕄) (Y : 𝕄) (hA : ‖adL A‖ < 2 * π) :
    AnalyticAt ℝ (fun t : Fin j → ℝ ↦ commutatorSeries c (A + ∑ i, t i • B i) Y) 0 := by
  have h := (analyticAt_commutatorSeries_affine hc A B Y hA).restrictScalars (𝕜 := ℝ)
  have hL : AnalyticAt ℝ (fun t : Fin j → ℝ ↦ (fun i ↦ (t i : ℂ))) 0 :=
    (ContinuousLinearMap.pi fun i ↦ Complex.ofRealCLM.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin j ↦ ℝ) i)).analyticAt 0
  have := h.comp_of_eq hL (by ext i; simp)
  refine this.congr (Filter.Eventually.of_forall fun t ↦ ?_)
  simp [Function.comp]

/-! ## Mixed directions: the coefficient of `t₁ ⋯ t_j` in `(M + Σ tᵢ Nᵢ)ⁿ` -/

section MixedCoeff

variable {A : Type*} [NormedRing A] [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]

/-- The coefficient of `∏_{i ∈ S} tᵢ` in `(M + Σ tᵢ Nᵢ)ⁿ` (a sum of `n!/(n-|S|)!` words with one factor
`Nᵢ` for each `i ∈ S` and `n - |S|` factors `M`): `c₀(S) = [S = ∅]`,
`c_{n+1}(S) = c_n(S) M + Σ_{i ∈ S} c_n(S ∖ {i}) Nᵢ`. -/
def mixedCoeff {j : ℕ} (M : A) (N : Fin j → A) : ℕ → Finset (Fin j) → A
  | 0, S => if S = ∅ then 1 else 0
  | n + 1, S => mixedCoeff M N n S * M + ∑ i ∈ S, mixedCoeff M N n (S.erase i) * N i

omit [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
theorem mixedCoeff_zero {j : ℕ} (M : A) (N : Fin j → A) (S : Finset (Fin j)) :
    mixedCoeff M N 0 S = if S = ∅ then 1 else 0 := by rw [mixedCoeff]

omit [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
theorem mixedCoeff_succ {j : ℕ} (M : A) (N : Fin j → A) (n : ℕ) (S : Finset (Fin j)) :
    mixedCoeff M N (n + 1) S =
      mixedCoeff M N n S * M + ∑ i ∈ S, mixedCoeff M N n (S.erase i) * N i := by
  rw [mixedCoeff]

/-- `(n+1)!/(n+1-s)! = n!/(n-s)! + s · n!/(n-s+1)!` in the descending-factorial form, all `n, s`. -/
theorem descFactorial_succ_eq (n k : ℕ) :
    ((n + 1).descFactorial (k + 1) : ℝ) =
      (n.descFactorial (k + 1) : ℝ) + (k + 1 : ℝ) * (n.descFactorial k : ℝ) := by
  rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ]
  rcases le_or_gt k n with hk | hk
  · push_cast [Nat.cast_sub hk]
    ring
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hk]
    simp

omit [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
/-- **The mixed majorant:** `‖c_n(S)‖ ≤ n!/(n-|S|)! ‖M‖^{n-|S|} ∏_{i∈S} ‖Nᵢ‖`. -/
theorem norm_mixedCoeff_le {j : ℕ} (M : A) (N : Fin j → A) (h1 : ‖(1 : A)‖ ≤ 1) :
    ∀ n (S : Finset (Fin j)), ‖mixedCoeff M N n S‖ ≤
      (n.descFactorial S.card : ℝ) * ‖M‖ ^ (n - S.card) * ∏ i ∈ S, ‖N i‖ := by
  intro n
  induction n with
  | zero =>
    intro S
    rw [mixedCoeff_zero]
    split_ifs with hS
    · subst hS; simpa using h1
    · have hc : S.card ≠ 0 := by simpa [Finset.card_eq_zero] using hS
      rw [norm_zero, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, zero_mul,
        zero_mul]
  | succ n ih =>
    intro S
    rw [mixedCoeff_succ]
    refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _)
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ norm_mul_le _ _))).trans ?_)
    -- the `M` term
    have hM : ‖mixedCoeff M N n S‖ * ‖M‖ ≤
        (n.descFactorial S.card : ℝ) * ‖M‖ ^ (n + 1 - S.card) * ∏ i ∈ S, ‖N i‖ := by
      rcases le_or_gt S.card n with hs | hs
      · have : n + 1 - S.card = (n - S.card) + 1 := by omega
        rw [this, pow_succ]
        calc ‖mixedCoeff M N n S‖ * ‖M‖
            ≤ ((n.descFactorial S.card : ℝ) * ‖M‖ ^ (n - S.card) * ∏ i ∈ S, ‖N i‖) * ‖M‖ :=
              mul_le_mul_of_nonneg_right (ih S) (norm_nonneg _)
          _ = _ := by ring
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hs, Nat.cast_zero, zero_mul, zero_mul]
        have := ih S
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr hs, Nat.cast_zero, zero_mul, zero_mul] at this
        have h0 : ‖mixedCoeff M N n S‖ = 0 := le_antisymm this (norm_nonneg _)
        rw [h0, zero_mul]
    -- the `Nᵢ` terms
    have hN : ∀ i ∈ S, ‖mixedCoeff M N n (S.erase i)‖ * ‖N i‖ ≤
        (n.descFactorial (S.card - 1) : ℝ) * ‖M‖ ^ (n + 1 - S.card) * ∏ i ∈ S, ‖N i‖ := by
      intro i hi
      have hcard : (S.erase i).card = S.card - 1 := Finset.card_erase_of_mem hi
      have hprod : ∏ k ∈ S, ‖N k‖ = ‖N i‖ * ∏ k ∈ S.erase i, ‖N k‖ :=
        (Finset.mul_prod_erase S (fun k ↦ ‖N k‖) hi).symm
      have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨i, hi⟩
      have hexp : n - (S.card - 1) = n + 1 - S.card := by omega
      calc ‖mixedCoeff M N n (S.erase i)‖ * ‖N i‖
          ≤ ((n.descFactorial (S.erase i).card : ℝ) * ‖M‖ ^ (n - (S.erase i).card) *
              ∏ k ∈ S.erase i, ‖N k‖) * ‖N i‖ :=
            mul_le_mul_of_nonneg_right (ih _) (norm_nonneg _)
        _ = _ := by rw [hcard, hexp, hprod]; ring
    refine (add_le_add hM (Finset.sum_le_sum hN)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · rw [h0]; simp
    · obtain ⟨k, hk⟩ : ∃ k, S.card = k + 1 := ⟨S.card - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel, descFactorial_succ_eq]
      push_cast
      ring

end MixedCoeff

/-! ## The matrix case with the note's constants -/

theorem norm_adL_le (H : 𝕄) : ‖adL H‖ ≤ 2 * ‖H‖ := by
  have h := norm_I_smul_adL_le H 0
  haveI : NormSMulClass ℂ (𝕄 →L[ℂ] 𝕄) := NormedSpace.toNormSMulClass (𝕜 := ℂ) (E := 𝕄 →L[ℂ] 𝕄)
  rwa [zero_smul, sub_zero, norm_smul, Complex.norm_I, one_mul] at h

theorem adL_add_real_smul (A B : 𝕄) (t : ℝ) : adL (A + t • B) = adL A + t • adL B := by
  refine ContinuousLinearMap.ext fun E ↦ ?_
  simp only [adL_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, add_mul,
    mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]
  abel

/-- `iteratedDeriv` commutes with evaluation of an operator-valued curve at a fixed vector. -/
theorem iteratedDeriv_clm_apply_const {P : ℝ → 𝕄 →L[ℂ] 𝕄} (hP : ContDiff ℝ ∞ P) (Y : 𝕄) (k : ℕ)
    (s : ℝ) : iteratedDeriv k (fun t ↦ P t Y) s = iteratedDeriv k P s Y := by
  haveI : IsBoundedSMul ℝ (𝕄 →L[ℂ] 𝕄) := NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := 𝕄 →L[ℂ] 𝕄)
  have h := ((ContinuousLinearMap.apply ℂ 𝕄 Y).restrictScalars ℝ).iteratedFDeriv_comp_left
    (hP.contDiffAt (x := s)) (i := k) (by exact_mod_cast le_top)
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
  show iteratedFDeriv ℝ k (((ContinuousLinearMap.apply ℂ 𝕄 Y).restrictScalars ℝ) ∘ P) s
    (fun _ ↦ 1) = _
  rw [h]
  rfl

/-- **Lemma `maj`, one direction, `n`-th term, the note's constants:**
`‖(d/dt)^j (ad_{A+tB})ⁿ Y |_{t=0}‖ ≤ n!/(n-j)! ‖ad_A‖^{n-j} (2‖B‖)^j ‖Y‖`. Summed against `gₙ` this is
`g^{(j)}(‖ad_A‖) (2‖B‖)^j ‖Y‖`. -/
theorem norm_iteratedDeriv_adL_pow_zero_le (A B Y : 𝕄) (n j : ℕ) :
    ‖iteratedDeriv j (fun t : ℝ ↦ (adL (A + t • B) ^ n) Y) 0‖ ≤
      (n.descFactorial j : ℝ) * ‖adL A‖ ^ (n - j) * (2 * ‖B‖) ^ j * ‖Y‖ := by
  haveI : IsBoundedSMul ℝ (𝕄 →L[ℂ] 𝕄) := NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := 𝕄 →L[ℂ] 𝕄)
  haveI : IsScalarTower ℝ (𝕄 →L[ℂ] 𝕄) (𝕄 →L[ℂ] 𝕄) :=
    ⟨fun r f g ↦ ContinuousLinearMap.ext fun x ↦ by
      simp only [smul_eq_mul, ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply]⟩
  haveI : SMulCommClass ℝ (𝕄 →L[ℂ] 𝕄) (𝕄 →L[ℂ] 𝕄) :=
    ⟨fun r f g ↦ ContinuousLinearMap.ext fun x ↦ by
      simp only [smul_eq_mul, ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.map_smul_of_tower]⟩
  have hP : ContDiff ℝ ∞ (fun t : ℝ ↦ (adL A + t • adL B) ^ n) := by
    first
      | fun_prop
      | exact ContDiff.pow (f := fun t : ℝ ↦ adL A + t • adL B)
          (contDiff_const.add ((contDiff_id (𝕜 := ℝ) (E := ℝ)).smul contDiff_const)) n
  simp_rw [adL_add_real_smul]
  rw [iteratedDeriv_clm_apply_const hP Y j 0]
  refine (ContinuousLinearMap.le_opNorm _ Y).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg Y)
  refine (norm_iteratedDeriv_pow_add_smul_zero_le (adL A) (adL B)
    ContinuousLinearMap.norm_id_le n j).trans ?_
  have hB := norm_adL_le B
  gcongr

/-! ## The derivatives of the scalar series `g` as coefficient series -/

section ScalarDeriv

/-- The coefficients of `g'`: `(Dc)ₙ = (n+1) c_{n+1}`. -/
def shiftD (c : ℕ → ℝ) (n : ℕ) : ℝ := c (n + 1) * (n + 1)

theorem nonnegativeSeries_shiftD {c : ℕ → ℝ} (hc : NonnegativeSeries c) :
    NonnegativeSeries (shiftD c) where
  nonneg n := mul_nonneg (hc.nonneg _) (by positivity)
  converges r hr0 hr := by
    have h := (summable_nat_add_iff 1).2 (hc.summable_derivative hr0 hr)
    refine h.congr fun n ↦ ?_
    simp only [shiftD, Nat.add_sub_cancel]
    push_cast
    ring

theorem nonnegativeSeries_iterate_shiftD {c : ℕ → ℝ} (hc : NonnegativeSeries c) :
    ∀ k, NonnegativeSeries (shiftD^[k] c) := by
  intro k
  induction k with
  | zero => simpa using hc
  | succ k ih => rw [Function.iterate_succ_apply']; exact nonnegativeSeries_shiftD ih

theorem tsum_deriv_eq_scalarSeries_shiftD {c : ℕ → ℝ} (hc : NonnegativeSeries c) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < 2 * π) :
    (∑' n, c n * n * r ^ (n - 1)) = scalarSeries (shiftD c) r := by
  rw [scalarSeries, (hc.summable_derivative hr0 hr).tsum_eq_zero_add]
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, shiftD, Nat.add_sub_cancel]
  refine tsum_congr fun n ↦ ?_
  push_cast
  ring

/-- `g' = Σ (n+1) c_{n+1} rⁿ`. -/
theorem hasDerivAt_scalarSeries_shiftD {c : ℕ → ℝ} (hc : NonnegativeSeries c) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < 2 * π) :
    HasDerivAt (scalarSeries c) (scalarSeries (shiftD c) r) r := by
  rw [← tsum_deriv_eq_scalarSeries_shiftD hc hr0 hr]
  exact hc.hasDerivAt_scalar hr0 hr

/-- `g^{(k)}` is the scalar series of the `k`-fold shifted coefficients, on `0 < r < 2π`. -/
theorem iteratedDeriv_scalarSeries {c : ℕ → ℝ} (hc : NonnegativeSeries c) :
    ∀ k, ∀ r : ℝ, 0 < r → r < 2 * π →
      iteratedDeriv k (scalarSeries c) r = scalarSeries (shiftD^[k] c) r := by
  intro k
  induction k with
  | zero => intro r _ _; simp
  | succ k ih =>
    intro r hr0 hr
    rw [iteratedDeriv_succ]
    have hEq : iteratedDeriv k (scalarSeries c) =ᶠ[𝓝 r] scalarSeries (shiftD^[k] c) := by
      filter_upwards [isOpen_Ioo.mem_nhds (show r ∈ Ioo (0 : ℝ) (2 * π) from ⟨hr0, hr⟩)] with y hy
      exact ih y hy.1 hy.2
    rw [hEq.deriv_eq, Function.iterate_succ_apply']
    exact (hasDerivAt_scalarSeries_shiftD (nonnegativeSeries_iterate_shiftD hc k) hr0.le hr).deriv

/-- The `k`-fold shift in closed form: `(Dᵏc)ₙ = c_{n+k} · (n+k)!/n!`. -/
theorem shiftD_iterate (c : ℕ → ℝ) :
    ∀ k n, shiftD^[k] c n = c (n + k) * ((n + k).descFactorial k : ℝ) := by
  intro k
  induction k with
  | zero => intro n; simp
  | succ k ih =>
    intro n
    rw [Function.iterate_succ_apply', shiftD, ih]
    have e1 : (n + k + 1).descFactorial (k + 1) = (n + 1) * (n + k + 1).descFactorial k := by
      rw [Nat.descFactorial_succ]
      congr 1
      omega
    have hidx : n + 1 + k = n + k + 1 := by omega
    have hidx2 : n + (k + 1) = n + k + 1 := by omega
    rw [hidx, hidx2, e1]
    push_cast
    ring

/-- **`g^{(k)}(r) = Σₙ c_{n+k} (n+k)!/n! rⁿ`** for `0 < r < 2π` (the note's `g^{(j)}(r)`). -/
theorem iteratedDeriv_scalarSeries_eq_tsum {c : ℕ → ℝ} (hc : NonnegativeSeries c) (k : ℕ) {r : ℝ}
    (hr0 : 0 < r) (hr : r < 2 * π) :
    iteratedDeriv k (scalarSeries c) r =
      ∑' n, c (n + k) * ((n + k).descFactorial k : ℝ) * r ^ n := by
  rw [iteratedDeriv_scalarSeries hc k r hr0 hr, scalarSeries]
  simp_rw [shiftD_iterate]

end ScalarDeriv

/-! ## Towards the series: the `k`-th derivative of `(M + tN)ⁿ` at a general point -/

section PowCoeffGeneral

variable {A : Type*} [NormedRing A] [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]

/-- `(d/dt)^k (M + tN)ⁿ = Σ_i i!/(i-k)! t^{i-k} · powCoeff M N n i`. -/
theorem iteratedDeriv_pow_add_smul (M N : A) (n k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ (M + t • N) ^ n) t =
      ∑ i ∈ Finset.range (n + 1), ((i.descFactorial k : ℝ) * t ^ (i - k)) • powCoeff M N n i := by
  have hfun : (fun t : ℝ ↦ (M + t • N) ^ n) =
      fun t ↦ ∑ k ∈ Finset.range (n + 1), t ^ k • powCoeff M N n k :=
    funext fun t ↦ pow_add_smul_eq_sum_powCoeff M N t n
  rw [hfun, iteratedDeriv_fun_sum (fun k _ ↦ ((contDiff_id.pow k).smul contDiff_const).contDiffAt)]
  rw [Finset.sum_congr rfl (fun i _ ↦ iteratedDeriv_smul_const (f := fun t : ℝ ↦ t ^ i)
    (by fun_prop) (powCoeff M N n i))]
  simp_rw [iteratedDeriv_pow]

/-- The scalar majorant identity: `Σ_i i!/(i-k)! y^{i-k} C(n,i) r^{n-i} ρ^i = n!/(n-k)! ρ^k (r + yρ)^{n-k}`
(both sides are `(d/dy)^k (r + yρ)ⁿ`). -/
theorem sum_descFactorial_choose_eq (r ρ y : ℝ) (n k : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (i.descFactorial k : ℝ) * y ^ (i - k) *
      ((n.choose i : ℝ) * r ^ (n - i) * ρ ^ i) =
      (n.descFactorial k : ℝ) * ρ ^ k * (r + y * ρ) ^ (n - k) := by
  have h1 : (fun y : ℝ ↦ (r + y * ρ) ^ n) =
      fun y ↦ ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℝ) * r ^ (n - i) * ρ ^ i) * y ^ i := by
    funext y
    rw [add_comm, (Commute.all (y * ρ) r).add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow]; ring
  have hL : iteratedDeriv k (fun y : ℝ ↦ (r + y * ρ) ^ n) y =
      ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℝ) * r ^ (n - i) * ρ ^ i) *
        ((i.descFactorial k : ℝ) * y ^ (i - k)) := by
    rw [h1, iteratedDeriv_fun_sum (fun i _ ↦ by fun_prop)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iteratedDeriv_const_mul _ (by fun_prop), iteratedDeriv_pow]
  have hR : iteratedDeriv k (fun y : ℝ ↦ (r + y * ρ) ^ n) y =
      ρ ^ k * ((n.descFactorial k : ℝ) * (r + y * ρ) ^ (n - k)) := by
    have hcm := iteratedDeriv_comp_const_mul (𝕜 := ℝ) (n := k) (f := fun z : ℝ ↦ (z + r) ^ n)
      (by fun_prop) ρ
    have hca := iteratedDeriv_comp_add_const (𝕜 := ℝ) (n := k) (f := fun w : ℝ ↦ w ^ n) (s := r)
    simp only at hcm hca
    have hg : (fun y : ℝ ↦ (r + y * ρ) ^ n) = fun y ↦ (ρ * y + r) ^ n := by
      funext y; ring_nf
    rw [hg, hcm]
    simp only
    rw [hca]
    simp only [iteratedDeriv_pow]
    ring_nf
  calc ∑ i ∈ Finset.range (n + 1), (i.descFactorial k : ℝ) * y ^ (i - k) *
        ((n.choose i : ℝ) * r ^ (n - i) * ρ ^ i)
      = ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℝ) * r ^ (n - i) * ρ ^ i) *
          ((i.descFactorial k : ℝ) * y ^ (i - k)) := Finset.sum_congr rfl fun i _ ↦ by ring
    _ = iteratedDeriv k (fun y : ℝ ↦ (r + y * ρ) ^ n) y := hL.symm
    _ = ρ ^ k * ((n.descFactorial k : ℝ) * (r + y * ρ) ^ (n - k)) := hR
    _ = _ := by ring

/-- **The majorant at a general point:**
`‖(d/dt)^k (M + tN)ⁿ‖ ≤ n!/(n-k)! ‖N‖^k (‖M‖ + |t| ‖N‖)^{n-k}`. -/
theorem norm_iteratedDeriv_pow_add_smul_le (M N : A) (h1 : ‖(1 : A)‖ ≤ 1) (n k : ℕ) (t : ℝ) :
    ‖iteratedDeriv k (fun t : ℝ ↦ (M + t • N) ^ n) t‖ ≤
      (n.descFactorial k : ℝ) * ‖N‖ ^ k * (‖M‖ + |t| * ‖N‖) ^ (n - k) := by
  rw [iteratedDeriv_pow_add_smul, ← sum_descFactorial_choose_eq ‖M‖ ‖N‖ |t| n k]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ i.descFactorial k),
    abs_pow]
  exact mul_le_mul_of_nonneg_left (norm_powCoeff_le M N h1 n i) (by positivity)

end PowCoeffGeneral

/-- The term bounds are summable: `Σₙ cₙ n!/(n-k)! ρ^{n-k} < ∞` for `0 ≤ ρ < 2π`. -/
theorem summable_descFactorial_mul_pow {c : ℕ → ℝ} (hc : NonnegativeSeries c) (k : ℕ) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ < 2 * π) :
    Summable (fun n ↦ c n * (n.descFactorial k : ℝ) * ρ ^ (n - k)) := by
  have h := (nonnegativeSeries_iterate_shiftD hc k).converges ρ hρ0 hρ
  simp_rw [shiftD_iterate] at h
  refine (summable_nat_add_iff k).1 (h.congr fun n ↦ ?_)
  simp only [Nat.add_sub_cancel]

/-! ## The series: termwise differentiation `j` times near `t = 0` -/

section Series

variable {A : Type*} [NormedRing A] [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
  [CompleteSpace A]

omit [CompleteSpace A] in
theorem contDiff_pow_add_smul (M N : A) : ∀ n, ContDiff ℝ ∞ (fun t : ℝ ↦ (M + t • N) ^ n) := by
  have hbase : ContDiff ℝ ∞ (fun t : ℝ ↦ M + t • N) :=
    (contDiff_const (c := M)).add ((contDiff_id (𝕜 := ℝ) (E := ℝ)).smul (contDiff_const (c := N)))
  have hmul : ContDiff ℝ ∞ (fun p : A × A ↦ p.1 * p.2) :=
    (ContinuousLinearMap.mul ℝ A).isBoundedBilinearMap.contDiff
  intro n
  induction n with
  | zero => simp only [pow_zero]; exact contDiff_const
  | succ n ih =>
    simp_rw [pow_succ]
    exact hmul.comp (ih.prodMk hbase)

/-- The `k`-th derivative series `Σₙ cₙ (d/dt)^k (M + tN)ⁿ`; `k = 0` is the series `Σₙ cₙ (M + tN)ⁿ`. -/
def powSeriesDeriv (c : ℕ → ℝ) (M N : A) (k : ℕ) (t : ℝ) : A :=
  ∑' n, c n • iteratedDeriv k (fun t : ℝ ↦ (M + t • N) ^ n) t

omit [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem powSeriesDeriv_zero (c : ℕ → ℝ) (M N : A) :
    powSeriesDeriv c M N 0 = fun t ↦ ∑' n, c n • (M + t • N) ^ n := by
  funext t; simp [powSeriesDeriv]

omit [CompleteSpace A] in
theorem norm_term_le {c : ℕ → ℝ} (hc : NonnegativeSeries c) (M N : A) (h1 : ‖(1 : A)‖ ≤ 1) {δ : ℝ}
    (k : ℕ) {t : ℝ} (ht : |t| ≤ δ) (n : ℕ) :
    ‖c n • iteratedDeriv k (fun t : ℝ ↦ (M + t • N) ^ n) t‖ ≤
      c n * ((n.descFactorial k : ℝ) * ‖N‖ ^ k * (‖M‖ + δ * ‖N‖) ^ (n - k)) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc.nonneg n)]
  refine mul_le_mul_of_nonneg_left
    ((norm_iteratedDeriv_pow_add_smul_le M N h1 n k t).trans ?_) (hc.nonneg n)
  have h0 : 0 ≤ |t| := abs_nonneg t
  gcongr

omit [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem summable_term_bound {c : ℕ → ℝ} (hc : NonnegativeSeries c) (M N : A) {δ : ℝ} (hδ : 0 ≤ δ)
    (hρ : ‖M‖ + δ * ‖N‖ < 2 * π) (k : ℕ) :
    Summable (fun n ↦ c n * ((n.descFactorial k : ℝ) * ‖N‖ ^ k * (‖M‖ + δ * ‖N‖) ^ (n - k))) := by
  have hρ0 : 0 ≤ ‖M‖ + δ * ‖N‖ := by positivity
  have := (summable_descFactorial_mul_pow hc k hρ0 hρ).mul_right (‖N‖ ^ k)
  exact this.congr fun n ↦ by ring

/-- One termwise differentiation on `|t| < δ`. -/
theorem hasDerivAt_powSeriesDeriv {c : ℕ → ℝ} (hc : NonnegativeSeries c) (M N : A)
    (h1 : ‖(1 : A)‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ) (hρ : ‖M‖ + δ * ‖N‖ < 2 * π) (k : ℕ) {t : ℝ}
    (ht : |t| < δ) :
    HasDerivAt (powSeriesDeriv c M N k) (powSeriesDeriv c M N (k + 1) t) t := by
  have hmem : ∀ y, |y| < δ → y ∈ Ioo (-δ) δ := fun y hy ↦ ⟨(abs_lt.1 hy).1, (abs_lt.1 hy).2⟩
  have hP : ∀ n, ContDiff ℝ ∞ (fun t : ℝ ↦ (M + t • N) ^ n) := contDiff_pow_add_smul M N
  refine hasDerivAt_tsum_of_isPreconnected (t := Ioo (-δ) δ) (y₀ := 0)
    (g := fun n t ↦ c n • iteratedDeriv k (fun t : ℝ ↦ (M + t • N) ^ n) t)
    (g' := fun n t ↦ c n • iteratedDeriv (k + 1) (fun t : ℝ ↦ (M + t • N) ^ n) t)
    (summable_term_bound hc M N hδ.le hρ (k + 1)) isOpen_Ioo isPreconnected_Ioo ?_ ?_
    (hmem 0 (by simpa using hδ)) ?_ (hmem t ht)
  · intro n y _
    have hd : HasDerivAt (iteratedDeriv k (fun t : ℝ ↦ (M + t • N) ^ n))
        (iteratedDeriv (k + 1) (fun t : ℝ ↦ (M + t • N) ^ n) y) y := by
      rw [iteratedDeriv_succ]
      exact (((hP n).of_le (by exact_mod_cast le_top)).differentiable_iteratedDeriv' k y).hasDerivAt
    exact hd.const_smul (c n)
  · intro n y hy
    exact norm_term_le hc M N h1 (k + 1) (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩) n
  · exact Summable.of_norm_bounded (summable_term_bound hc M N hδ.le hρ k)
      fun n ↦ norm_term_le hc M N h1 k (by simpa using hδ.le) n

/-- `(d/dt)^k Σₙ cₙ (M + tN)ⁿ = Σₙ cₙ (d/dt)^k (M + tN)ⁿ` on `|t| < δ`. -/
theorem iteratedDeriv_powSeries {c : ℕ → ℝ} (hc : NonnegativeSeries c) (M N : A)
    (h1 : ‖(1 : A)‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ) (hρ : ‖M‖ + δ * ‖N‖ < 2 * π) :
    ∀ k, ∀ t : ℝ, |t| < δ →
      iteratedDeriv k (powSeriesDeriv c M N 0) t = powSeriesDeriv c M N k t := by
  intro k
  induction k with
  | zero => intro t _; simp
  | succ k ih =>
    intro t ht
    rw [iteratedDeriv_succ]
    have hEq : iteratedDeriv k (powSeriesDeriv c M N 0) =ᶠ[𝓝 t] powSeriesDeriv c M N k := by
      filter_upwards [isOpen_Ioo.mem_nhds
        (show t ∈ Ioo (-δ) δ from ⟨(abs_lt.1 ht).1, (abs_lt.1 ht).2⟩)] with y hy
      exact ih y (abs_lt.2 ⟨hy.1, hy.2⟩)
    rw [hEq.deriv_eq]
    exact (hasDerivAt_powSeriesDeriv hc M N h1 hδ hρ k ht).deriv

/-- **Lemma `maj`, one direction, series form (any normed algebra):**
`‖(d/dt)^j Σₙ cₙ (M + tN)ⁿ |_{t=0}‖ ≤ (Σₙ cₙ n!/(n-j)! ‖M‖^{n-j}) ‖N‖^j` for `‖M‖ < 2π`. -/
theorem norm_iteratedDeriv_powSeries_zero_le {c : ℕ → ℝ} (hc : NonnegativeSeries c) (M N : A)
    (h1 : ‖(1 : A)‖ ≤ 1) (hM : ‖M‖ < 2 * π) (j : ℕ) :
    ‖iteratedDeriv j (fun t : ℝ ↦ ∑' n, c n • (M + t • N) ^ n) 0‖ ≤
      (∑' n, c n * (n.descFactorial j : ℝ) * ‖M‖ ^ (n - j)) * ‖N‖ ^ j := by
  set δ : ℝ := (2 * π - ‖M‖) / (2 * (‖N‖ + 1)) with hδdef
  have hδ : 0 < δ := by
    have : 0 < 2 * π - ‖M‖ := by linarith
    positivity
  have hρ : ‖M‖ + δ * ‖N‖ < 2 * π := by
    have hN : 0 ≤ ‖N‖ := norm_nonneg N
    have h2 : δ * ‖N‖ ≤ δ * (‖N‖ + 1) := by nlinarith
    have h3 : δ * (‖N‖ + 1) = (2 * π - ‖M‖) / 2 := by
      rw [hδdef]; field_simp
    linarith
  rw [← powSeriesDeriv_zero, iteratedDeriv_powSeries hc M N h1 hδ hρ j 0 (by simpa using hδ),
    powSeriesDeriv]
  have hb : ∀ n, ‖c n • iteratedDeriv j (fun t : ℝ ↦ (M + t • N) ^ n) 0‖ ≤
      (c n * (n.descFactorial j : ℝ) * ‖M‖ ^ (n - j)) * ‖N‖ ^ j := by
    intro n
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc.nonneg n)]
    calc c n * ‖iteratedDeriv j (fun t : ℝ ↦ (M + t • N) ^ n) 0‖
        ≤ c n * ((n.descFactorial j : ℝ) * ‖M‖ ^ (n - j) * ‖N‖ ^ j) :=
          mul_le_mul_of_nonneg_left (norm_iteratedDeriv_pow_add_smul_zero_le M N h1 n j) (hc.nonneg n)
      _ = _ := by ring
  have hs : Summable (fun n ↦ (c n * (n.descFactorial j : ℝ) * ‖M‖ ^ (n - j)) * ‖N‖ ^ j) :=
    (summable_descFactorial_mul_pow hc j (norm_nonneg M) hM).mul_right _
  have hn := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb hs
  rw [← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hb hs)

end Series

/-! ## Lemma `maj`, one direction, for the library's series on matrices -/

theorem complex_smul_eq_real_smul (r : ℝ) (X : 𝕄 →L[ℂ] 𝕄) : (r : ℂ) • X = r • X := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.smul_apply]
  ext i j
  simp [Complex.real_smul]

/-- `algebraSeries c (M + tN)` is the real-coefficient series `Σₙ cₙ (M + tN)ⁿ`. -/
theorem algebraSeries_eq_powSeries (c : ℕ → ℝ) (M N : 𝕄 →L[ℂ] 𝕄) (t : ℝ) :
    algebraSeries c (M + t • N) = ∑' n, c n • (M + t • N) ^ n := by
  unfold algebraSeries
  exact tsum_congr fun n ↦ complex_smul_eq_real_smul _ _

/-- **Lemma `maj`, one direction (coefficient-series form):** for `‖ad_A‖ < 2π`,
`‖(d/dt)^j g(ad_{A+tB}) Y |_{t=0}‖ ≤ (Σₙ gₙ n!/(n-j)! ‖ad_A‖^{n-j}) (2‖B‖)^j ‖Y‖`. -/
theorem norm_iteratedDeriv_commutatorSeries_zero_le {c : ℕ → ℝ}
    (hc : NonnegativeSeries c) (A B Y : 𝕄) (hA : ‖adL A‖ < 2 * π) (j : ℕ) :
    ‖iteratedDeriv j (fun t : ℝ ↦ commutatorSeries c (A + t • B) Y) 0‖ ≤
      (∑' n, c n * (n.descFactorial j : ℝ) * ‖adL A‖ ^ (n - j)) * (2 * ‖B‖) ^ j * ‖Y‖ := by
  haveI : IsBoundedSMul ℝ (𝕄 →L[ℂ] 𝕄) := NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := 𝕄 →L[ℂ] 𝕄)
  haveI : IsScalarTower ℝ (𝕄 →L[ℂ] 𝕄) (𝕄 →L[ℂ] 𝕄) :=
    ⟨fun r f g ↦ ContinuousLinearMap.ext fun x ↦ by
      simp only [smul_eq_mul, ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply]⟩
  haveI : SMulCommClass ℝ (𝕄 →L[ℂ] 𝕄) (𝕄 →L[ℂ] 𝕄) :=
    ⟨fun r f g ↦ ContinuousLinearMap.ext fun x ↦ by
      simp only [smul_eq_mul, ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.map_smul_of_tower]⟩
  set M : 𝕄 →L[ℂ] 𝕄 := adL A with hMdef
  set N : 𝕄 →L[ℂ] 𝕄 := adL B with hNdef
  set δ : ℝ := (2 * π - ‖M‖) / (2 * (‖N‖ + 1)) with hδdef
  have hδ : 0 < δ := by
    have : 0 < 2 * π - ‖M‖ := by linarith
    positivity
  have hρ : ‖M‖ + δ * ‖N‖ < 2 * π := by
    have hN : 0 ≤ ‖N‖ := norm_nonneg N
    have h2 : δ * ‖N‖ ≤ δ * (‖N‖ + 1) := by nlinarith
    have h3 : δ * (‖N‖ + 1) = (2 * π - ‖M‖) / 2 := by
      rw [hδdef]; field_simp
    linarith
  set P : ℝ → 𝕄 →L[ℂ] 𝕄 := fun t ↦ ∑' n, c n • (M + t • N) ^ n with hPdef
  -- identification: `commutatorSeries c (A + tB) Y = P t Y` for every `t` (definitionally the algebra series)
  have hid : ∀ t : ℝ, commutatorSeries c (A + t • B) Y = P t Y := by
    intro t
    show algebraSeries c (adL (A + t • B)) Y = P t Y
    rw [adL_add_real_smul, algebraSeries_eq_powSeries]
  have hfun : (fun t : ℝ ↦ commutatorSeries c (A + t • B) Y) = fun t ↦ P t Y := funext hid
  rw [hfun]
  -- the evaluated derivatives: `(d/dt)^k (P t Y) = (Σₙ cₙ (d/dt)^k (M + tN)ⁿ) Y` on `|t| < δ`
  have hY : ∀ k, ∀ t : ℝ, |t| < δ → iteratedDeriv k (fun t ↦ P t Y) t = powSeriesDeriv c M N k t Y := by
    intro k
    induction k with
    | zero => intro t _; simp [hPdef, powSeriesDeriv]
    | succ k ih =>
      intro t ht
      rw [iteratedDeriv_succ]
      have hEq : iteratedDeriv k (fun t ↦ P t Y) =ᶠ[𝓝 t] fun t ↦ powSeriesDeriv c M N k t Y := by
        filter_upwards [isOpen_Ioo.mem_nhds
          (show t ∈ Ioo (-δ) δ from ⟨(abs_lt.1 ht).1, (abs_lt.1 ht).2⟩)] with y hy
        exact ih y (abs_lt.2 ⟨hy.1, hy.2⟩)
      rw [hEq.deriv_eq]
      have hd := ((ContinuousLinearMap.apply ℂ 𝕄 Y).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_powSeriesDeriv hc M N ContinuousLinearMap.norm_id_le hδ hρ k ht)
      exact hd.deriv
  rw [hY j 0 (by simpa using hδ)]
  have hbound := norm_iteratedDeriv_powSeries_zero_le hc M N ContinuousLinearMap.norm_id_le hA j
  rw [← powSeriesDeriv_zero, iteratedDeriv_powSeries hc M N ContinuousLinearMap.norm_id_le hδ hρ j 0
    (by simpa using hδ)] at hbound
  have hN : ‖N‖ ≤ 2 * ‖B‖ := norm_adL_le B
  have hsum : 0 ≤ ∑' n, c n * (n.descFactorial j : ℝ) * ‖M‖ ^ (n - j) :=
    tsum_nonneg fun n ↦ by have := hc.nonneg n; positivity
  calc ‖powSeriesDeriv c M N j 0 Y‖ ≤ ‖powSeriesDeriv c M N j 0‖ * ‖Y‖ :=
        ContinuousLinearMap.le_opNorm _ Y
    _ ≤ ((∑' n, c n * (n.descFactorial j : ℝ) * ‖M‖ ^ (n - j)) * ‖N‖ ^ j) * ‖Y‖ :=
        mul_le_mul_of_nonneg_right hbound (norm_nonneg Y)
    _ ≤ _ := by gcongr

/-- **Lemma `maj`, one direction, the note's form:** for `‖ad_A‖ ≤ r < 2π` (`0 < r`),
`‖(d/dt)^j g(ad_{A+tB}) Y |_{t=0}‖ ≤ g^{(j)}(r) (2‖B‖)^j ‖Y‖` (`j` derivatives in one direction `B`). -/
theorem lemma_maj_one_direction {c : ℕ → ℝ} (hc : NonnegativeSeries c) (A B Y : 𝕄)
    {r : ℝ} (hr0 : 0 < r) (hr : r < 2 * π) (hA : ‖adL A‖ ≤ r) (j : ℕ) :
    ‖iteratedDeriv j (fun t : ℝ ↦ commutatorSeries c (A + t • B) Y) 0‖ ≤
      iteratedDeriv j (scalarSeries c) r * (2 * ‖B‖) ^ j * ‖Y‖ := by
  refine (norm_iteratedDeriv_commutatorSeries_zero_le hc A B Y (hA.trans_lt hr) j).trans ?_
  have hmono : (∑' n, c n * (n.descFactorial j : ℝ) * ‖adL A‖ ^ (n - j)) ≤
      ∑' n, c n * (n.descFactorial j : ℝ) * r ^ (n - j) := by
    refine Summable.tsum_le_tsum (fun n ↦ ?_)
      (summable_descFactorial_mul_pow hc j (norm_nonneg (adL A)) (hA.trans_lt hr))
      (summable_descFactorial_mul_pow hc j hr0.le hr)
    have := hc.nonneg n
    gcongr
  have hre : (∑' n, c n * (n.descFactorial j : ℝ) * r ^ (n - j)) =
      iteratedDeriv j (scalarSeries c) r := by
    rw [iteratedDeriv_scalarSeries_eq_tsum hc j hr0 hr,
      ← (summable_descFactorial_mul_pow hc j hr0.le hr).sum_add_tsum_nat_add j]
    have hz : ∑ i ∈ Finset.range j, (c i * (i.descFactorial j : ℝ) * r ^ (i - j)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hi), Nat.cast_zero, mul_zero,
          zero_mul]
    rw [hz, zero_add]
    exact tsum_congr fun n ↦ by rw [Nat.add_sub_cancel]
  gcongr
  exact hmono.trans_eq hre

end RoundedClocksExt
