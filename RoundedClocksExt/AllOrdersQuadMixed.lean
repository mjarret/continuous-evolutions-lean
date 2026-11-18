/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersQuadDiagBase
public import RoundedClocksExt.AllOrdersQuadKernelForm
public import RoundedClocksExt.AllOrdersLinearGapDeriv
public import RoundedClocksExt.AllOrdersLinearCommBernoulli
public import RoundedClocksExt.AllOrdersDiscreteNFFlat
public import RoundedClocksExt.AllOrdersRemainder

/-!
# Target H3: the second-order kernels are the mixed variation of the actual corrections

`linear-identity.tex`, sec:H3. Around a constant diagonal Hamiltonian `H₀ = diag(λ)` perturb by a gap direction
`a u(s) E_pp` and a coupling `b V(s)`, `V = v E_pq + v̄ E_qp` (`p ≠ q`). The mixed second variation
`q_l(s) = ∂_a ∂_b (Φ_l[H₀ + a u E_pp + b V](s))_pq` at `a = b = 0` (`mixedVar`) is, at every order,

`q_n = Σ_{a+b=n} k_n[a, b](x) u^{(a)} v^{(b)}`,  `x = λ_p − λ_q`,

with `k = quadKernelRec x` the table of the explicit recursion, i.e. the unique solution of
`E(x, X + Y) K(X, Y) = N(X, Y)` coefficientwise (`mixedVar_eq_jetB`). Hypotheses: non-aliasing of the perturbed
family for small `a, b` and `sin(x/2) ≠ 0`.

The proof differentiates the varied identity around the diagonal base `H₀ + a u E_pp`
(`variation_entry_diagonal_base`) once more in `a`, reads the first variations around `H₀` from
`linear_response_of_ne`, uses that corrections of a constant family vanish (`PhiOn_eq_bernoulli_of_commute`), and
cancels with the generating identity and its gap derivative (`cellStep_linCoeff`, `cellStep_linCoeff_gapDeriv`,
`cellStep_linCoeff_gap_zero`); the result is the hypothesis of `kernelForm_of_identity`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## Scalar algebra -/

theorem sum_range_split_Icc (f : ℕ → ℂ) (m : ℕ) :
    ∑ l ∈ Finset.range (m + 1), f l = f 0 + ∑ l ∈ Finset.Icc 1 m, f l := by
  rw [Finset.sum_range_succ', sum_Icc_one, add_comm]

theorem sum_conv_split (A B : ℕ → ℂ) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), A j * B (m - j) = A m * B 0 + ∑ l ∈ Finset.Icc 1 m, A (m - l) * B l := by
  rw [← Finset.sum_range_reflect]
  have : ∑ j ∈ Finset.range (m + 1), A (m + 1 - 1 - j) * B (m - (m + 1 - 1 - j)) =
      ∑ l ∈ Finset.range (m + 1), A (m - l) * B l :=
    Finset.sum_congr rfl fun l hl ↦ by
      have := Finset.mem_range.mp hl
      rw [show m + 1 - 1 - l = m - l by omega, show m - (m - l) = l by omega]
  rw [this, sum_range_split_Icc, Nat.sub_zero]

/-- **The cancellation behind (H3).** The `a`-derivative of the varied identity, written with the first
variations around `H₀`, is the kernel identity of order `m` (multiplied by `x`). -/
theorem h3_algebra {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : x ≠ 0) (hS : cellSinc x ≠ 0) (w vm v0 Um : ℂ)
    (Q : ℕ → ℂ) (hQ0 : Q 0 = 0)
    (key : w * (cellStep m x * vm + ∑ l ∈ Finset.Icc 1 m, cellStep (m - l) x * (linCoeff l x * vm))
        + (x : ℂ) * (w * deriv (cellStep m) x * vm
          + ∑ l ∈ Finset.Icc 1 m, (w * deriv (cellStep (m - l)) x * (linCoeff l x * vm)
            + cellStep (m - l) x * Q l))
      = (if m = 1 then -(v0 * Um * (cellSinc x - 1)) + (w * (cellSinc x * vm)
            + (x : ℂ) * (w * deriv cellSinc x * vm)) else 0)
        - (v0 * (0 - Um) * (cellStep m x - cellStep m 0)
          + ∑ l ∈ Finset.Icc 1 m, v0 * (0 - linCoeff l 0 * Um) * (cellStep (m - l) x - cellStep (m - l) 0))) :
    ∑ l ∈ Finset.range (m + 1), cellStep (m - l) x * Q l =
      quadNum x 0 m * (w * vm) + quadNum x m 0 * (Um * v0) := by
  have hm0 : m ≠ 0 := by omega
  have hS0 : cellSinc 0 ≠ 0 := by rw [cellSinc_zero]; exact one_ne_zero
  have hX : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  set Sc := ∑ l ∈ Finset.Icc 1 m, cellStep (m - l) x * linCoeff l x
  set Sc0 := ∑ l ∈ Finset.Icc 1 m, cellStep (m - l) x * linCoeff l 0
  set Sz := ∑ l ∈ Finset.Icc 1 m, cellStep (m - l) 0 * linCoeff l 0
  set Se := ∑ l ∈ Finset.Icc 1 m, deriv (cellStep (m - l)) x * linCoeff l x
  set Sd := ∑ l ∈ Finset.Icc 1 m, cellStep (m - l) x * deriv (linCoeff l) x
  set SQ := ∑ l ∈ Finset.Icc 1 m, cellStep (m - l) x * Q l
  have e1 : ∑ l ∈ Finset.Icc 1 m, cellStep (m - l) x * (linCoeff l x * vm) = Sc * vm := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have e2 : ∑ l ∈ Finset.Icc 1 m, (w * deriv (cellStep (m - l)) x * (linCoeff l x * vm)
      + cellStep (m - l) x * Q l) = w * vm * Se + SQ := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have e3 : ∑ l ∈ Finset.Icc 1 m, v0 * (0 - linCoeff l 0 * Um) * (cellStep (m - l) x - cellStep (m - l) 0)
      = -(v0 * Um) * (Sc0 - Sz) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [e1, e2, e3] at key
  have A1 : cellStep m x + Sc = if m = 1 then cellSinc x else 0 := by
    have h := cellStep_linCoeff hS m
    rw [sum_conv_split (fun j ↦ cellStep j x) (fun j ↦ linCoeff j x), linCoeff_zero_of_ne hS, mul_one,
      if_neg hm0, zero_add] at h
    exact h
  have A3 : cellStep m 0 + Sz = if m = 1 then 1 else 0 := by
    have h := cellStep_linCoeff_gap_zero m
    rw [sum_conv_split (fun j ↦ cellStep j 0) (fun j ↦ linCoeff j 0), linCoeff_zero_of_ne hS0, mul_one] at h
    exact h
  have A2 : Sd = (if m = 1 then deriv cellSinc x else 0) - (deriv (cellStep m) x + Se) := by
    have h := cellStep_linCoeff_gapDeriv hS m
    rw [sum_conv_split (fun j ↦ cellStep j x) (fun j ↦ deriv (linCoeff j) x), deriv_linCoeff_zero hS,
      mul_zero, zero_add, sum_conv_split (fun j ↦ deriv (cellStep j) x) (fun j ↦ linCoeff j x),
      linCoeff_zero_of_ne hS, mul_one] at h
    refine (show Sd = _ from h).trans ?_
    congr 1
    by_cases hm1 : m = 1
    · subst hm1; simp
    · simp [hm0, hm1]
  have hN0 : quadNum x 0 m = Sd := by
    simp only [quadNum, if_true, if_neg hm0, sub_zero]
    rw [sum_conv_split (fun j ↦ cellStep j x) (fun j ↦ deriv (linCoeff j) x), deriv_linCoeff_zero hS,
      mul_zero, zero_add]
  have hNm : quadNum x m 0 = -((cellStep m x + Sc) - (cellStep m x + Sc0)) / x := by
    simp only [quadNum, if_neg hm0, if_true, zero_sub]
    have : ∑ j ∈ Finset.range (m + 1), cellStep j x * ((linCoeff (m - j) x - linCoeff (m - j) 0) / x)
        = (∑ j ∈ Finset.range (m + 1), cellStep j x * linCoeff (m - j) x
          - ∑ j ∈ Finset.range (m + 1), cellStep j x * linCoeff (m - j) 0) / x := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [this, sum_conv_split (fun j ↦ cellStep j x) (fun j ↦ linCoeff j x),
      sum_conv_split (fun j ↦ cellStep j x) (fun j ↦ linCoeff j 0), linCoeff_zero_of_ne hS,
      linCoeff_zero_of_ne hS0, neg_div]
    simp only [mul_one]
    rfl
  have hdiv : (x : ℂ) * quadNum x m 0 = Sc0 - Sc := by
    rw [hNm]; field_simp; ring
  rw [sum_range_split_Icc (fun l ↦ cellStep (m - l) x * Q l), hQ0, mul_zero, zero_add, hN0]
  apply mul_left_cancel₀ hX
  by_cases hm1 : m = 1
  · simp only [if_pos hm1] at key A1 A2 A3
    linear_combination key - Um * v0 * hdiv + (Um * v0 - w * vm) * A1 - Um * v0 * A3
      - (x : ℂ) * w * vm * A2
  · simp only [if_neg hm1] at key A1 A2 A3
    linear_combination key - Um * v0 * hdiv + (Um * v0 - w * vm) * A1 - Um * v0 * A3
      - (x : ℂ) * w * vm * A2

/-! ## The two directions and the two-parameter family -/

/-- The gap direction `u(s) E_pp`. -/
def gapDir (p : Fin d) (u : ℝ → ℝ) (y : ℝ) : 𝕄 := (u y : ℂ) • single p p 1

/-- The coupling direction `V = v E_pq + v̄ E_qp`. -/
def coupDir (p q : Fin d) (v : ℝ → ℂ) (y : ℝ) : 𝕄 := v y • single p q 1 + (starRingEnd ℂ) (v y) • single q p 1

/-- The diagonal base `H₀ + a u E_pp`, `H₀ = diag(λ)`. -/
def gapBase (lam : Fin d → ℝ) (p : Fin d) (u : ℝ → ℝ) (a : ℝ) (y : ℝ) : 𝕄 :=
  diagonal (fun i ↦ (lam i : ℂ)) + a • gapDir p u y

/-- The eigenvalues of the diagonal base. -/
def gapLam (lam : Fin d → ℝ) (p : Fin d) (u : ℝ → ℝ) (a : ℝ) (y : ℝ) (i : Fin d) : ℝ :=
  lam i + if i = p then a * u y else 0

/-- **The mixed second variation** `q_l(s) = ∂_a ∂_b (Φ_l[H₀ + a u E_pp + b V](s))_pq |_{a = b = 0}`. -/
def mixedVar (lam : Fin d → ℝ) (p q : Fin d) (u : ℝ → ℝ) (v : ℝ → ℂ) (l : ℕ) (s : ℝ) : ℂ :=
  deriv (fun a ↦ corrVar (gapBase lam p u a) (coupDir p q v) l s) 0 p q

theorem contDiff_gapDir (p : Fin d) {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (gapDir p u) :=
  (ofRealCLM.contDiff.comp hu).smul contDiff_const

theorem contDiff_coupDir (p q : Fin d) {v : ℝ → ℂ} (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (coupDir p q v) := by
  have hc : ContDiff ℝ ∞ (fun y ↦ (starRingEnd ℂ) (v y)) := by
    have := conjCLE.contDiff.comp hv
    simpa [Function.comp_def, conjCLE_apply] using this
  exact (hv.smul contDiff_const).add (hc.smul contDiff_const)

theorem isHermitian_coupDir (p q : Fin d) (v : ℝ → ℂ) (y : ℝ) : (coupDir p q v y).IsHermitian := by
  unfold Matrix.IsHermitian coupDir
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_single, conjTranspose_single,
    star_one, add_comm]
  simp

theorem coupDir_apply_pq {p q : Fin d} (hpq : p ≠ q) (v : ℝ → ℂ) (y : ℝ) : coupDir p q v y p q = v y := by
  simp [coupDir, Matrix.single_apply, hpq, Ne.symm hpq]

theorem gapDir_apply_diag (p i : Fin d) (u : ℝ → ℝ) (y : ℝ) :
    gapDir p u y i i = if i = p then (u y : ℂ) else 0 := by
  by_cases h : i = p
  · subst h; simp [gapDir]
  · simp [gapDir, Matrix.single_apply, h, Ne.symm h]

theorem gapBase_eq_diagonal (lam : Fin d → ℝ) (p : Fin d) (u : ℝ → ℝ) (a y : ℝ) :
    gapBase lam p u a y = diagonal (fun i ↦ (gapLam lam p u a y i : ℂ)) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hip : i = p
    · subst hip; simp [gapBase, gapDir, gapLam]
    · simp [gapBase, gapDir, gapLam, Matrix.single_apply, hip, Ne.symm hip]
  · simp [gapBase, gapDir, Matrix.single_apply, hij, diagonal_apply_ne _ hij]
    intro h1 h2; exact absurd (h1.symm.trans h2) hij

theorem gapLam_sub {lam : Fin d → ℝ} {p q : Fin d} (hpq : p ≠ q) (u : ℝ → ℝ) (a y : ℝ) :
    gapLam lam p u a y p - gapLam lam p u a y q = (lam p - lam q) + a * u y := by
  simp [gapLam, Ne.symm hpq]; ring

theorem contDiff_gapBase_param (lam : Fin d → ℝ) (p : Fin d) {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun c : ℝ × ℝ ↦ gapBase lam p u c.1 c.2) :=
  contDiff_const.add (contDiff_fst.smul ((contDiff_gapDir p hu).comp contDiff_snd))

theorem gapBase_zero (lam : Fin d → ℝ) (p : Fin d) (u : ℝ → ℝ) :
    gapBase lam p u 0 = fun _ ↦ diagonal (fun i ↦ (lam i : ℂ)) := by
  funext y; simp [gapBase]

/-! ## Calculus helpers -/

/-- Partial derivatives in the last variable, evaluated at a fixed point, are smooth in the others. -/
theorem contDiff_deriv_snd_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E × ℝ → 𝕄}
    (hF : ContDiff ℝ ∞ F) (b₀ : ℝ) : ContDiff ℝ ∞ (fun e : E ↦ deriv (fun b ↦ F (e, b)) b₀) := by
  have h := (contDiff_iteratedDeriv_param hF 1).comp (contDiff_id.prodMk (contDiff_const (c := b₀)))
  simpa [Function.comp_def, iteratedDeriv_one] using h

theorem hasDerivAt_entry_param (k : ℕ) {F : ℝ × ℝ → 𝕄} (hF : ContDiff ℝ ∞ F) (s : ℝ) (i j : Fin d) :
    HasDerivAt (fun a ↦ iteratedDeriv k (fun y ↦ F (a, y)) s i j)
      (iteratedDeriv k (fun y ↦ deriv (fun a ↦ F (a, y)) 0) s i j) 0 := by
  have h := (entryCLM i j).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_iteratedDeriv_param k hF 0 s)
  simpa [Function.comp_def, entryCLM_apply] using h

theorem iteratedDeriv_const_mat (k : ℕ) (hk : 1 ≤ k) (C : 𝕄) (s : ℝ) :
    iteratedDeriv k (fun _ : ℝ ↦ C) s = 0 := by
  rw [iteratedDeriv_const, if_neg (by omega)]

/-- Corrections of a constant non-aliased family vanish. -/
theorem PhiOn_const_eq_zero [NeZero d] (lam : Fin d → ℝ)
    (hunit : IsUnit (cellAvgL (diagonal (fun i ↦ (lam i : ℂ))))) {l : ℕ} (hl : 1 ≤ l) :
    PhiOn Set.univ (fun _ : ℝ ↦ diagonal (fun i ↦ (lam i : ℂ))) l = fun _ ↦ 0 := by
  rw [PhiOn_eq_bernoulli_of_commute (s₀ := 0) contDiff_const (fun _ ↦ isHermitian_diagonal_real lam)
    (fun _ ↦ hunit) (fun _ _ ↦ Commute.refl _) (fun k hk ↦ iteratedDeriv_const_mat k hk _ 0) hl]
  funext r; rw [iteratedDeriv_const_mat l hl, smul_zero]

/-- First variation around the constant diagonal base, at every order: `c_l(ad_{H₀}) W^{(l)}`. -/
theorem corrVar_const_eq (lam : Fin d → ℝ) (hS0 : ∀ i j, cellSinc (lam i - lam j) ≠ 0) {W : ℝ → 𝕄}
    (hW : ContDiff ℝ ∞ W) {l : ℕ} (hl : 1 ≤ l) :
    corrVar (fun _ ↦ diagonal (fun i ↦ (lam i : ℂ))) W l
      = fun y ↦ adFunC 1 lam (linCoeff l) (iteratedDeriv l W y) := by
  funext y
  have h := linear_response_of_ne (diagonal (fun i ↦ (lam i : ℂ))) (U := 1) (lam := lam) (by simp) (by simp)
    (by simp) hS0 hW hl y
  unfold corrVar
  have he : (fun δ : ℝ ↦ PhiOn Set.univ (fun x ↦ diagonal (fun i ↦ (lam i : ℂ)) + δ • W x) l y)
      = fun δ ↦ Phi (linFam (diagonal (fun i ↦ (lam i : ℂ))) W δ) l y := by
    funext δ; rw [PhiOn_univ]; rfl
  rw [he, h.deriv]

theorem adFunC_one_apply (lam : Fin d → ℝ) (f : ℝ → ℂ) (Y : 𝕄) (i j : Fin d) :
    adFunC 1 lam f Y i j = f (lam i - lam j) * Y i j := by
  simp [adFunC]

theorem contDiff_iteratedDeriv_mat {f : ℝ → 𝕄} (hf : ContDiff ℝ ∞ f) (a : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv a f) := by
  rw [iteratedDeriv_eq_iterate]; exact hf.iterate_deriv a

/-- Entries of the jets of the first variation around the constant base. -/
theorem iteratedDeriv_corrVar_const_apply (lam : Fin d → ℝ) (hS0 : ∀ i j, cellSinc (lam i - lam j) ≠ 0)
    {W : ℝ → 𝕄} (hW : ContDiff ℝ ∞ W) {l : ℕ} (hl : 1 ≤ l) (k : ℕ) (s : ℝ) (i j : Fin d) :
    iteratedDeriv k (corrVar (fun _ ↦ diagonal (fun i ↦ (lam i : ℂ))) W l) s i j
      = linCoeff l (lam i - lam j) * iteratedDeriv (k + l) (fun y ↦ W y i j) s := by
  rw [corrVar_const_eq lam hS0 hW hl, iteratedDeriv_adFunC 1 lam _ (contDiff_iteratedDeriv_mat hW l),
    iteratedDeriv_iteratedDeriv', adFunC_one_apply, iteratedDeriv_entry hW]

theorem sum_quadNum_eq {m : ℕ} (hm : 1 ≤ m) (x : ℝ) (A B : ℕ → ℂ) :
    ∑ a ∈ Finset.range (m + 1), quadNum x a (m - a) * (A a * B (m - a)) =
      quadNum x 0 m * (A 0 * B m) + quadNum x m 0 * (A m * B 0) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have h0 : ∑ i ∈ Finset.range k, quadNum x (i + 1) (k + 1 - (i + 1)) * (A (i + 1) * B (k + 1 - (i + 1))) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have := Finset.mem_range.mp hi
      simp only [quadNum, if_neg (Nat.succ_ne_zero i), if_neg (show k + 1 - (i + 1) ≠ 0 by omega), sub_zero,
        zero_mul]
  rw [h0, zero_add, Nat.sub_zero, Nat.sub_self]

/-! ## The mixed variation solves the kernel identity -/

/-- **(H3) for the actual mixed variation.** -/
theorem mixedVar_identity [NeZero d] {lam : Fin d → ℝ} {p q : Fin d} (hpq : p ≠ q) {u : ℝ → ℝ} {v : ℝ → ℂ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hsin : Real.sin ((lam p - lam q) / 2) ≠ 0)
    (hS0 : ∀ i j, cellSinc (lam i - lam j) ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hunit : ∀ a b : ℝ, |a| < ε → |b| < ε → ∀ s,
      IsUnit (cellAvgL (gapBase lam p u a s + b • coupDir p q v s)))
    {m : ℕ} (hm : 1 ≤ m) (s : ℝ) :
    ∑ l ∈ Finset.range (m + 1), cellStep (m - l) (lam p - lam q) * iteratedDeriv (m - l) (mixedVar lam p q u v l) s =
      ∑ a ∈ Finset.range (m + 1), quadNum (lam p - lam q) a (m - a)
        * (iteratedDeriv a (fun s ↦ (u s : ℂ)) s * iteratedDeriv (m - a) v s) := by
  set x : ℝ := lam p - lam q with hxdef
  set w : ℝ := u s with hwdef
  set V := coupDir p q v with hVdef
  set H₀ : 𝕄 := diagonal (fun i ↦ (lam i : ℂ)) with hH₀
  have hx : x ≠ 0 := by rintro h; apply hsin; rw [h]; simp
  have hS : cellSinc x ≠ 0 := hS0 p q
  have hV : ContDiff ℝ ∞ V := contDiff_coupDir p q hv
  have hW : ContDiff ℝ ∞ (gapDir p u) := contDiff_gapDir p hu
  have hε0 : |(0 : ℝ)| < ε := by simpa using hε
  have hunit0 : IsUnit (cellAvgL H₀) := by simpa [gapBase] using hunit 0 0 hε0 hε0 0
  obtain ⟨θ, hθ, hθb, hθ0⟩ := exists_bounded_reparam hε
  -- entries of the coupling jets
  have hVent : ∀ k, iteratedDeriv k V s p q = iteratedDeriv k v s := fun k ↦ by
    rw [← iteratedDeriv_entry hV]
    congr 1; funext y; exact coupDir_apply_pq hpq v y
  have hWent : ∀ k i, iteratedDeriv k (fun y ↦ gapDir p u y i i) s
      = if i = p then iteratedDeriv k (fun y ↦ (u y : ℂ)) s else 0 := fun k i ↦ by
    simp only [gapDir_apply_diag]
    by_cases h : i = p
    · simp [h]
    · simp only [h, if_false]; rw [iteratedDeriv_const]; split_ifs <;> rfl
  -- (1) the coupling variation, as a smooth function of `(a, s)`
  have hP2 : ∀ l, ContDiff ℝ ∞ (fun c : (ℝ × ℝ) × ℝ ↦ PhiOn Set.univ
      (fun y ↦ gapBase lam p u (θ c.1.1) y + θ c.1.2 • V y) l c.2) := fun l ↦
    contDiff_PhiOn_param (E := ℝ × ℝ) (fun c : (ℝ × ℝ) × ℝ ↦ gapBase lam p u (θ c.1.1) c.2 + θ c.1.2 • V c.2)
      (((contDiff_gapBase_param lam p hu).comp ((hθ.comp contDiff_fst.fst).prodMk contDiff_snd)).add
        ((hθ.comp contDiff_fst.snd).smul (hV.comp contDiff_snd)))
      (fun c ↦ hunit _ _ (hθb _) (hθb _) c.2) l
  set K : ℕ → ℝ × ℝ → 𝕄 := fun l z ↦ deriv (fun b ↦ PhiOn Set.univ
      (fun y ↦ gapBase lam p u (θ z.1) y + θ b • V y) l z.2) 0 with hKdef
  have hK : ∀ l, ContDiff ℝ ∞ (K l) := fun l ↦
    contDiff_deriv_snd_at (E := ℝ × ℝ) (F := fun c : (ℝ × ℝ) × ℝ ↦ PhiOn Set.univ
      (fun y ↦ gapBase lam p u (θ c.1.1) y + θ c.2 • V y) l c.1.2)
      ((hP2 l).comp ((contDiff_fst.fst.prodMk contDiff_snd).prodMk contDiff_fst.snd)) 0
  have hKev : ∀ l, ∀ᶠ a in 𝓝 (0 : ℝ), ∀ y, K l (a, y) = corrVar (gapBase lam p u a) V l y := fun l ↦ by
    filter_upwards [hθ0] with a ha
    intro y
    simp only [hKdef, corrVar, ha]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hθ0] with b hb
    rw [hb]
  have hQsm : ∀ l, ContDiff ℝ ∞ (fun y ↦ deriv (fun a ↦ K l (a, y)) 0) := fun l ↦
    contDiff_deriv_snd_at (E := ℝ) (F := fun c : ℝ × ℝ ↦ K l (c.2, c.1))
      ((hK l).comp (contDiff_snd.prodMk contDiff_fst)) 0
  have hQeq : ∀ l, (fun y ↦ deriv (fun a ↦ K l (a, y)) 0)
      = fun y ↦ deriv (fun a ↦ corrVar (gapBase lam p u a) V l y) 0 := fun l ↦ by
    funext y
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hKev l] with a ha using ha y
  have hC : ∀ l k, HasDerivAt (fun a ↦ iteratedDeriv k (corrVar (gapBase lam p u a) V l) s p q)
      (iteratedDeriv k (mixedVar lam p q u v l) s) 0 := fun l k ↦ by
    have h := hasDerivAt_entry_param k (hK l) s p q
    rw [hQeq l] at h
    have hm : iteratedDeriv k (mixedVar lam p q u v l) s
        = iteratedDeriv k (fun y ↦ deriv (fun a ↦ corrVar (gapBase lam p u a) V l y) 0) s p q := by
      rw [← iteratedDeriv_entry (by rw [← hQeq l]; exact hQsm l)]; rfl
    rw [hm]
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hKev l] with a ha
    have : (fun y ↦ K l (a, y)) = corrVar (gapBase lam p u a) V l := funext ha
    simp only [this]
  have hC0 : ∀ l, 1 ≤ l → l ≤ m → iteratedDeriv (m - l) (corrVar (gapBase lam p u 0) V l) s p q
      = linCoeff l x * iteratedDeriv m v s := fun l hl hlm ↦ by
    rw [gapBase_zero, iteratedDeriv_corrVar_const_apply lam hS0 hV hl, Nat.sub_add_cancel hlm,
      iteratedDeriv_entry hV, hVent]
  -- (2) the corrections of the diagonal base
  have hPh : ∀ l, 1 ≤ l → ∀ k i, HasDerivAt (fun a ↦ iteratedDeriv k (PhiOn Set.univ (gapBase lam p u a) l) s i i)
      (linCoeff l 0 * iteratedDeriv (k + l) (fun y ↦ gapDir p u y i i) s) 0 := fun l hl k i ↦ by
    have hF := contDiff_PhiOn_param (E := ℝ) (fun c : ℝ × ℝ ↦ gapBase lam p u (θ c.1) c.2)
      ((contDiff_gapBase_param lam p hu).comp ((hθ.comp contDiff_fst).prodMk contDiff_snd))
      (fun c ↦ by simpa using hunit (θ c.1) 0 (hθb _) hε0 c.2) l
    have h := hasDerivAt_entry_param k hF s i i
    have hev : ∀ᶠ a in 𝓝 (0 : ℝ), (fun y ↦ PhiOn Set.univ (fun y' ↦ gapBase lam p u (θ a) y') l y)
        = PhiOn Set.univ (gapBase lam p u a) l := by
      filter_upwards [hθ0] with a ha; rw [ha]
    have hd : (fun y ↦ deriv (fun a ↦ PhiOn Set.univ (fun y' ↦ gapBase lam p u (θ a) y') l y) 0)
        = corrVar (fun _ ↦ H₀) (gapDir p u) l := by
      funext y
      unfold corrVar
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [hθ0] with a ha
      rw [ha]; rfl
    simp only at h
    rw [hd, iteratedDeriv_corrVar_const_apply lam hS0 hW hl, sub_self] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hev] with a ha
    rw [ha]
  have hPh0 : ∀ l, 1 ≤ l → ∀ k i, iteratedDeriv k (PhiOn Set.univ (gapBase lam p u 0) l) s i i = 0 :=
    fun l hl k i ↦ by
      rw [gapBase_zero, PhiOn_const_eq_zero lam hunit0 hl, iteratedDeriv_const]
      split_ifs <;> rfl
  -- (3) the jets of the base
  have hHd : ∀ k i, HasDerivAt (fun a ↦ iteratedDeriv k (gapBase lam p u a) s i i)
      (iteratedDeriv k (fun y ↦ gapDir p u y i i) s) 0 := fun k i ↦ by
    have h := hasDerivAt_entry_param k (contDiff_gapBase_param lam p hu) s i i
    have hd : (fun y ↦ deriv (fun a ↦ gapBase lam p u a y) 0) = gapDir p u := by
      funext y; exact deriv_line_apply (fun _ ↦ H₀) (gapDir p u) y
    simp only [hd] at h
    rw [iteratedDeriv_entry hW]
    exact h
  have hHd0 : ∀ k, 1 ≤ k → ∀ i, iteratedDeriv k (gapBase lam p u 0) s i i = 0 := fun k hk i ↦ by
    rw [gapBase_zero, iteratedDeriv_const_mat k hk]; rfl
  -- (4) the symbols along the moving gap
  have hg : HasDerivAt (fun a : ℝ ↦ x + a * w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w).const_add x
  have hXd : HasDerivAt (fun a : ℝ ↦ ((x + a * w : ℝ) : ℂ)) (w : ℂ) 0 := hg.ofReal_comp
  have hEd : ∀ j, HasDerivAt (fun a : ℝ ↦ cellStep j (x + a * w)) ((w : ℂ) * deriv (cellStep j) x) 0 := by
    intro j
    have h2 : HasDerivAt (cellStep j) (deriv (cellStep j) x) (x + 0 * w) := by
      simpa using (differentiableAt_cellStep j x).hasDerivAt
    simpa [Function.comp_def] using h2.scomp (0 : ℝ) hg
  have hSd : HasDerivAt (fun a : ℝ ↦ cellSinc (x + a * w)) ((w : ℂ) * deriv cellSinc x) 0 := by
    have h2 : HasDerivAt cellSinc (deriv cellSinc x) (x + 0 * w) := by
      simpa using (contDiff_cellSinc.differentiable (by simp) x).hasDerivAt
    simpa [Function.comp_def] using h2.scomp (0 : ℝ) hg
  -- (5) the varied identity along the moving diagonal base
  set Um : ℂ := iteratedDeriv m (fun y ↦ (u y : ℂ)) s with hUm
  have hWp : ∀ k, iteratedDeriv k (fun y ↦ gapDir p u y p p) s = iteratedDeriv k (fun y ↦ (u y : ℂ)) s :=
    fun k ↦ by rw [hWent, if_pos rfl]
  have hWq : ∀ k, iteratedDeriv k (fun y ↦ gapDir p u y q q) s = 0 :=
    fun k ↦ by rw [hWent, if_neg (Ne.symm hpq)]
  have hI : ∀ᶠ a in 𝓝 (0 : ℝ),
      ((x + a * w : ℝ) : ℂ) * (cellStep m (x + a * w) * iteratedDeriv m v s
        + ∑ l ∈ Finset.Icc 1 m, cellStep (m - l) (x + a * w)
            * iteratedDeriv (m - l) (corrVar (gapBase lam p u a) V l) s p q)
      = (if m = 1 then v s * (iteratedDeriv m (gapBase lam p u a) s q q - iteratedDeriv m (gapBase lam p u a) s p p)
            * (cellSinc (x + a * w) - 1)
            + ((x + a * w : ℝ) : ℂ) * (cellSinc (x + a * w) * iteratedDeriv m v s) else 0)
        - (v s * (iteratedDeriv m (gapBase lam p u a) s q q - iteratedDeriv m (gapBase lam p u a) s p p)
              * (cellStep m (x + a * w) - cellStep m 0)
          + ∑ l ∈ Finset.Icc 1 m, v s * (iteratedDeriv (m - l) (PhiOn Set.univ (gapBase lam p u a) l) s q q
              - iteratedDeriv (m - l) (PhiOn Set.univ (gapBase lam p u a) l) s p p)
              * (cellStep (m - l) (x + a * w) - cellStep (m - l) 0)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with a ha
    have ha' : |a| < ε := by simpa [Real.dist_eq] using ha
    have hBa : ContDiff ℝ ∞ (gapBase lam p u a) := by
      unfold gapBase; exact contDiff_const.add (hW.const_smul a)
    have h := variation_entry_diagonal_base (H := gapBase lam p u a) (h := V) (lam := gapLam lam p u a)
      hBa (gapBase_eq_diagonal lam p u a) hV (isHermitian_coupDir p q v) hε
      (fun δ hδ y ↦ hunit a δ ha' hδ y) hm s hpq
    have hV0 : V s p q = v s := coupDir_apply_pq hpq v s
    rw [gapLam_sub hpq, hVent m, hV0] at h
    by_cases hm1 : m = 1
    · subst hm1
      have h1 := hVent 1
      simp only [iteratedDeriv_one] at h1 h ⊢
      simp only [if_true] at h ⊢
      rw [h1] at h
      exact h
    · simp only [if_neg hm1] at h ⊢
      exact h
  -- (6) differentiate both sides at `a = 0`
  have hL : HasDerivAt (fun a : ℝ ↦ ((x + a * w : ℝ) : ℂ) * (cellStep m (x + a * w) * iteratedDeriv m v s
        + ∑ l ∈ Finset.Icc 1 m, cellStep (m - l) (x + a * w)
            * iteratedDeriv (m - l) (corrVar (gapBase lam p u a) V l) s p q))
      ((w : ℂ) * (cellStep m x * iteratedDeriv m v s
          + ∑ l ∈ Finset.Icc 1 m, cellStep (m - l) x * (linCoeff l x * iteratedDeriv m v s))
        + (x : ℂ) * ((w : ℂ) * deriv (cellStep m) x * iteratedDeriv m v s
          + ∑ l ∈ Finset.Icc 1 m, ((w : ℂ) * deriv (cellStep (m - l)) x * (linCoeff l x * iteratedDeriv m v s)
            + cellStep (m - l) x * iteratedDeriv (m - l) (mixedVar lam p q u v l) s))) 0 := by
    have hin := ((hEd m).mul_const (iteratedDeriv m v s)).add (HasDerivAt.fun_sum (u := Finset.Icc 1 m)
      fun l _ ↦ (hEd (m - l)).mul (hC l (m - l)))
    refine (hXd.mul hin).congr_deriv ?_
    have hs1 : ∑ l ∈ Finset.Icc 1 m, cellStep (m - l) (x + 0 * w)
        * iteratedDeriv (m - l) (corrVar (gapBase lam p u 0) V l) s p q
        = ∑ l ∈ Finset.Icc 1 m, cellStep (m - l) x * (linCoeff l x * iteratedDeriv m v s) :=
      Finset.sum_congr rfl fun l hl ↦ by
        rw [hC0 l (Finset.mem_Icc.1 hl).1 (Finset.mem_Icc.1 hl).2, zero_mul, add_zero]
    have hs2 : ∑ l ∈ Finset.Icc 1 m, ((w : ℂ) * deriv (cellStep (m - l)) x
          * iteratedDeriv (m - l) (corrVar (gapBase lam p u 0) V l) s p q
        + cellStep (m - l) (x + 0 * w) * iteratedDeriv (m - l) (mixedVar lam p q u v l) s)
        = ∑ l ∈ Finset.Icc 1 m, ((w : ℂ) * deriv (cellStep (m - l)) x * (linCoeff l x * iteratedDeriv m v s)
            + cellStep (m - l) x * iteratedDeriv (m - l) (mixedVar lam p q u v l) s) :=
      Finset.sum_congr rfl fun l hl ↦ by
        rw [hC0 l (Finset.mem_Icc.1 hl).1 (Finset.mem_Icc.1 hl).2, zero_mul, add_zero]
    beta_reduce
    simp only [Pi.add_apply, Pi.mul_apply]
    rw [hs1, hs2, zero_mul, add_zero]
  have hRc : HasDerivAt (fun a : ℝ ↦ v s * (iteratedDeriv m (gapBase lam p u a) s q q
          - iteratedDeriv m (gapBase lam p u a) s p p) * (cellStep m (x + a * w) - cellStep m 0)
        + ∑ l ∈ Finset.Icc 1 m, v s * (iteratedDeriv (m - l) (PhiOn Set.univ (gapBase lam p u a) l) s q q
            - iteratedDeriv (m - l) (PhiOn Set.univ (gapBase lam p u a) l) s p p)
            * (cellStep (m - l) (x + a * w) - cellStep (m - l) 0))
      (v s * (0 - Um) * (cellStep m x - cellStep m 0)
        + ∑ l ∈ Finset.Icc 1 m, v s * (0 - linCoeff l 0 * Um) * (cellStep (m - l) x - cellStep (m - l) 0)) 0 := by
    have h1 := ((((hHd m q).sub (hHd m p)).const_mul (v s)).mul ((hEd m).sub_const (cellStep m 0)))
    have h2 := HasDerivAt.fun_sum (u := Finset.Icc 1 m) fun l hl ↦
      ((((hPh l (Finset.mem_Icc.1 hl).1 (m - l) q).sub (hPh l (Finset.mem_Icc.1 hl).1 (m - l) p)).const_mul
        (v s)).mul ((hEd (m - l)).sub_const (cellStep (m - l) 0)))
    refine (h1.add h2).congr_deriv ?_
    beta_reduce
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
    congr 1
    · rw [hHd0 m hm q, hHd0 m hm p, hWp, hWq, zero_mul, add_zero]; ring
    · refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl1 := (Finset.mem_Icc.1 hl).1
      have hlm := (Finset.mem_Icc.1 hl).2
      rw [hPh0 l hl1 _ q, hPh0 l hl1 _ p, Nat.sub_add_cancel hlm, hWp, hWq, zero_mul, add_zero]; ring
  have hQ0 : iteratedDeriv m (mixedVar lam p q u v 0) s = 0 := by
    have : mixedVar lam p q u v 0 = fun _ ↦ 0 := funext fun y ↦ by simp [mixedVar, corrVar, PhiOn_zero]
    rw [this, iteratedDeriv_const]; split_ifs <;> rfl
  have hfin := h3_algebra hm hx hS (w : ℂ) (iteratedDeriv m v s) (v s) Um
    (fun l ↦ iteratedDeriv (m - l) (mixedVar lam p q u v l) s) (by simpa using hQ0) (by
      by_cases hm1 : m = 1
      · have hR1 : HasDerivAt (fun a : ℝ ↦ v s * (iteratedDeriv m (gapBase lam p u a) s q q
              - iteratedDeriv m (gapBase lam p u a) s p p) * (cellSinc (x + a * w) - 1)
              + ((x + a * w : ℝ) : ℂ) * (cellSinc (x + a * w) * iteratedDeriv m v s))
            (-(v s * Um * (cellSinc x - 1)) + ((w : ℂ) * (cellSinc x * iteratedDeriv m v s)
              + (x : ℂ) * ((w : ℂ) * deriv cellSinc x * iteratedDeriv m v s))) 0 := by
          have h1 := ((((hHd m q).sub (hHd m p)).const_mul (v s)).mul (hSd.sub_const 1)).add
            (hXd.mul (hSd.mul_const (iteratedDeriv m v s)))
          refine h1.congr_deriv ?_
          beta_reduce
          simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
          rw [hHd0 m hm q, hHd0 m hm p, hWp, hWq, zero_mul, add_zero]; ring
        have hR := hR1.sub hRc
        simp only [if_pos hm1] at hI ⊢
        exact hL.unique (hR.congr_of_eventuallyEq hI)
      · have hR := (hasDerivAt_const (0 : ℝ) (0 : ℂ)).sub hRc
        simp only [if_neg hm1] at hI ⊢
        exact hL.unique (hR.congr_of_eventuallyEq hI))
  rw [sum_quadNum_eq hm x (fun a ↦ iteratedDeriv a (fun s ↦ (u s : ℂ)) s) (fun b ↦ iteratedDeriv b v s)]
  simpa using hfin

/-- **The second-order kernels of the actual corrections (H3, Lean).** Around the constant diagonal Hamiltonian
`H₀ = diag(λ)`, perturbed by a gap direction `a u(s) E_pp` and a coupling `b (v(s) E_pq + v̄(s) E_qp)` (`p ≠ q`),
non-aliased for `|a|, |b| < ε`, with `x = λ_p − λ_q`, `sin(x/2) ≠ 0` and `S(λ_i − λ_j) ≠ 0` for all `i, j`: for
every order `n` the mixed second variation `∂_a ∂_b (Φ_n)_pq |₀` is the bilinear jet form
`Σ_{a+b=n} k_n[a, b](x) u^{(a)} v^{(b)}` with `k = quadKernelRec x`, the unique solution of
`E(x, X + Y) K(X, Y) = N(X, Y)` coefficientwise (`isQuadKernel_iff`). -/
theorem mixedVar_eq_jetB [NeZero d] {lam : Fin d → ℝ} {p q : Fin d} (hpq : p ≠ q) {u : ℝ → ℝ} {v : ℝ → ℂ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hsin : Real.sin ((lam p - lam q) / 2) ≠ 0)
    (hS0 : ∀ i j, cellSinc (lam i - lam j) ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hunit : ∀ a b : ℝ, |a| < ε → |b| < ε → ∀ s,
      IsUnit (cellAvgL (gapBase lam p u a s + b • coupDir p q v s))) (n : ℕ) :
    mixedVar lam p q u v n = jetB (quadKernelRec (lam p - lam q)) (fun s ↦ (u s : ℂ)) v n := by
  have hq0 : mixedVar lam p q u v 0 = 0 := funext fun y ↦ by simp [mixedVar, corrVar, PhiOn_zero]
  exact kernelForm_of_identity hsin (hS0 p q) (ofRealCLM.contDiff.comp hu) hv hq0
    (fun m hm s ↦ mixedVar_identity hpq hu hv hsin hS0 hε hunit hm s) n

end RoundedClocksExt
