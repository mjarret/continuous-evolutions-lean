/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersMajorants

/-!
# Lemma `maj` (majorants), mixed directions

Lemma `maj` of `analysis/higher-order/allorders.tex` in full: for `g(x) = Σ gₙ xⁿ` with `gₙ ≥ 0` and radius
`2π` (the frozen library's `NonnegativeSeries`), and matrices `A, B₁, …, B_j, Y` with `‖ad_A‖ ≤ r < 2π`,
`‖∂_{t₁} ⋯ ∂_{t_j} g(ad_{A + Σ tᵢ Bᵢ}) Y |_{t=0}‖ ≤ g^{(j)}(r) ∏ᵢ 2‖Bᵢ‖ ‖Y‖` (`lemma_maj`), the mixed partial
derivative being `iteratedFDeriv ℝ j F 0` applied to the standard basis vectors `e₁, …, e_j` of `ℝ^j`.
(The analyticity claim is `analyticAt_commutatorSeries_affine_real`, and the case `B₁ = ⋯ = B_j` is
`lemma_maj_one_direction`, both in `AllOrdersMajorants.lean`.)

Route. In any Banach algebra `𝔸` over `ℝ` (with `‖1‖ ≤ 1`), `wordCoeff M n L` is the coefficient of
`u₁ ⋯ u_m` in `(M + Σ_l u_l L_l)ⁿ` for a LIST `L = [L₁, …, L_m]` of directions (a sum of `n!/(n-m)!` words
with one factor `L_l` for each `l` and `n - m` factors `M`; `wordCoeff M n [] = Mⁿ`), with the recursion
`c_{n+1}(L) = c_n(L) M + Σ_l c_n(L ∖ l) L_l`. Its Fréchet derivative in `M` in the direction `X` is
`wordCoeff M n (X :: L)` (`hasFDerivAt_wordCoeff`), and `‖wordCoeff M n L‖ ≤ n!/(n-m)! ‖M‖^{n-m} ∏ ‖L_l‖`
(`norm_wordCoeff_le`). The series `wordSeries c M L = Σₙ cₙ wordCoeff M n L` converges for `‖M‖ < 2π`, is
differentiable there with derivative `X ↦ wordSeries c M (X :: L)` (`hasFDerivAt_wordSeries`, termwise
differentiation by `hasFDerivAt_tsum_of_isPreconnected`), and is bounded by
`(Σₙ cₙ n!/(n-m)! ‖M‖^{n-m}) ∏ ‖L_l‖` (`norm_wordSeries_le`). A general bookkeeping lemma
(`iteratedFDeriv_of_hasFDerivAt_family`) then identifies the `k`-th Fréchet derivative of a smooth family
indexed by lists, whose derivative in the direction `v` is the family at `ℓ v :: L`, as the family at
`[ℓ (m 1), …, ℓ (m k)] ++ L`; applied to `t ↦ g(ad_{A + Σ tᵢ Bᵢ}) Y = wordSeries c (ad_A + Σ tᵢ ad_{Bᵢ}) [] Y`
it gives `∂_{t₁} ⋯ ∂_{t_j} F(0) = wordSeries c (ad_A) [ad_{B₁}, …, ad_{B_j}] Y`, and the bound follows with
`‖ad_{Bᵢ}‖ ≤ 2‖Bᵢ‖` and `g^{(j)}(r) = Σₙ cₙ n!/(n-j)! r^{n-j}` (`iteratedDeriv_scalarSeries_eq_tsum`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

/-! ## Word coefficients indexed by lists of directions -/

section WordCoeff

variable {A : Type*} [NormedRing A] [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]

/-- The coefficient of `u₁ ⋯ u_m` in `(M + Σ_l u_l L_l)ⁿ` for the list of directions `L = [L₁, …, L_m]`:
`c₀(L) = [L = []]`, `c_{n+1}(L) = c_n(L) M + Σ_l c_n(L ∖ l) L_l`. -/
def wordCoeff (M : A) : ℕ → List A → A
  | 0, L => if L = [] then 1 else 0
  | n + 1, L => wordCoeff M n L * M +
      ∑ l ∈ Finset.range L.length, wordCoeff M n (L.eraseIdx l) * L.getD l 0

omit [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
theorem wordCoeff_zero (M : A) (L : List A) : wordCoeff M 0 L = if L = [] then 1 else 0 := by
  rw [wordCoeff]

omit [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
theorem wordCoeff_succ (M : A) (n : ℕ) (L : List A) :
    wordCoeff M (n + 1) L = wordCoeff M n L * M +
      ∑ l ∈ Finset.range L.length, wordCoeff M n (L.eraseIdx l) * L.getD l 0 := by
  rw [wordCoeff]

omit [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
theorem wordCoeff_nil (M : A) : ∀ n, wordCoeff M n [] = M ^ n
  | 0 => by simp [wordCoeff_zero]
  | n + 1 => by rw [wordCoeff_succ, wordCoeff_nil M n, pow_succ]; simp

/-- The product of the norms of the directions. -/
def normProd (L : List A) : ℝ := (L.map norm).prod

omit [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
@[simp] theorem normProd_nil : normProd ([] : List A) = 1 := by simp [normProd]

omit [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
@[simp] theorem normProd_cons (X : A) (L : List A) : normProd (X :: L) = ‖X‖ * normProd L := by
  simp [normProd]

omit [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
theorem normProd_nonneg : ∀ L : List A, 0 ≤ normProd L
  | [] => by simp
  | X :: L => by rw [normProd_cons]; exact mul_nonneg (norm_nonneg _) (normProd_nonneg L)

omit [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
theorem normProd_eraseIdx : ∀ (L : List A) (l : ℕ), l < L.length →
    normProd (L.eraseIdx l) * ‖L.getD l 0‖ = normProd L
  | [], l, h => by simp at h
  | X :: L, 0, _ => by simp [mul_comm]
  | X :: L, l + 1, h => by
    rw [List.eraseIdx_cons_succ, List.getD_cons_succ, normProd_cons, normProd_cons, mul_assoc,
      normProd_eraseIdx L l (by simpa using h)]

omit [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
/-- **The word majorant:** `‖c_n(L)‖ ≤ n!/(n-m)! ‖M‖^{n-m} ∏_l ‖L_l‖` (`m = |L|`). -/
theorem norm_wordCoeff_le (M : A) (h1 : ‖(1 : A)‖ ≤ 1) :
    ∀ n (L : List A), ‖wordCoeff M n L‖ ≤
      (n.descFactorial L.length : ℝ) * ‖M‖ ^ (n - L.length) * normProd L := by
  intro n
  induction n with
  | zero =>
    intro L
    rw [wordCoeff_zero]
    split_ifs with hL
    · subst hL; simpa using h1
    · have hc : L.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hL
      rw [norm_zero, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, zero_mul,
        zero_mul]
  | succ n ih =>
    intro L
    rw [wordCoeff_succ]
    refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _)
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ norm_mul_le _ _))).trans ?_)
    -- the `M` term
    have hM : ‖wordCoeff M n L‖ * ‖M‖ ≤
        (n.descFactorial L.length : ℝ) * ‖M‖ ^ (n + 1 - L.length) * normProd L := by
      rcases le_or_gt L.length n with hs | hs
      · have : n + 1 - L.length = (n - L.length) + 1 := by omega
        rw [this, pow_succ]
        calc ‖wordCoeff M n L‖ * ‖M‖
            ≤ ((n.descFactorial L.length : ℝ) * ‖M‖ ^ (n - L.length) * normProd L) * ‖M‖ :=
              mul_le_mul_of_nonneg_right (ih L) (norm_nonneg _)
          _ = _ := by ring
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hs, Nat.cast_zero, zero_mul, zero_mul]
        have := ih L
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr hs, Nat.cast_zero, zero_mul, zero_mul] at this
        have h0 : ‖wordCoeff M n L‖ = 0 := le_antisymm this (norm_nonneg _)
        rw [h0, zero_mul]
    -- the `L_l` terms
    have hN : ∀ l ∈ Finset.range L.length, ‖wordCoeff M n (L.eraseIdx l)‖ * ‖L.getD l 0‖ ≤
        (n.descFactorial (L.length - 1) : ℝ) * ‖M‖ ^ (n + 1 - L.length) * normProd L := by
      intro l hl
      have hl' : l < L.length := Finset.mem_range.mp hl
      have hcard : (L.eraseIdx l).length = L.length - 1 := List.length_eraseIdx_of_lt hl'
      have hpos : 1 ≤ L.length := by omega
      have hexp : n - (L.length - 1) = n + 1 - L.length := by omega
      calc ‖wordCoeff M n (L.eraseIdx l)‖ * ‖L.getD l 0‖
          ≤ ((n.descFactorial (L.eraseIdx l).length : ℝ) * ‖M‖ ^ (n - (L.eraseIdx l).length) *
              normProd (L.eraseIdx l)) * ‖L.getD l 0‖ :=
            mul_le_mul_of_nonneg_right (ih _) (norm_nonneg _)
        _ = _ := by rw [hcard, hexp, mul_assoc, normProd_eraseIdx L l hl']
    refine (add_le_add hM (Finset.sum_le_sum hN)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos L.length with h0 | hpos
    · rw [h0]; simp
    · obtain ⟨k, hk⟩ : ∃ k, L.length = k + 1 := ⟨L.length - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel, descFactorial_succ_eq]
      push_cast
      ring

/-- The derivative of `M ↦ wordCoeff M n L` as a continuous linear map, `X ↦ wordCoeff M n (X :: L)`
(`wordCoeffCLM_apply`), defined by the same recursion. -/
def wordCoeffCLM (M : A) : ℕ → List A → A →L[ℝ] A
  | 0, _ => 0
  | n + 1, L => ((ContinuousLinearMap.mul ℝ A).flip M).comp (wordCoeffCLM M n L) +
      ContinuousLinearMap.mul ℝ A (wordCoeff M n L) +
      ∑ l ∈ Finset.range L.length,
        ((ContinuousLinearMap.mul ℝ A).flip (L.getD l 0)).comp (wordCoeffCLM M n (L.eraseIdx l))

theorem wordCoeffCLM_zero (M : A) (L : List A) : wordCoeffCLM M 0 L = 0 := by rw [wordCoeffCLM]

theorem wordCoeffCLM_succ (M : A) (n : ℕ) (L : List A) :
    wordCoeffCLM M (n + 1) L = ((ContinuousLinearMap.mul ℝ A).flip M).comp (wordCoeffCLM M n L) +
      ContinuousLinearMap.mul ℝ A (wordCoeff M n L) +
      ∑ l ∈ Finset.range L.length,
        ((ContinuousLinearMap.mul ℝ A).flip (L.getD l 0)).comp (wordCoeffCLM M n (L.eraseIdx l)) := by
  rw [wordCoeffCLM]

theorem wordCoeffCLM_apply (M : A) : ∀ (n : ℕ) (L : List A) (X : A),
    wordCoeffCLM M n L X = wordCoeff M n (X :: L) := by
  intro n
  induction n with
  | zero => intro L X; simp [wordCoeffCLM_zero, wordCoeff_zero]
  | succ n ih =>
    intro L X
    rw [wordCoeffCLM_succ, wordCoeff_succ, List.length_cons, Finset.sum_range_succ']
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', ContinuousLinearMap.sum_apply, ih,
      List.eraseIdx_cons_succ, List.eraseIdx_cons_zero, List.getD_cons_succ, List.getD_cons_zero]
    abel

/-- The product rule in the form used below (`𝔸` a normed ring that is a normed `ℝ`-module in a
compatible way). -/
theorem hasFDerivAt_mul_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → A}
    {f' g' : E →L[ℝ] A} {x : E} (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ f y * g y)
      (((ContinuousLinearMap.mul ℝ A).flip (g x)).comp f' + (ContinuousLinearMap.mul ℝ A (f x)).comp g')
      x := by
  have h := ((ContinuousLinearMap.mul ℝ A).isBoundedBilinearMap.hasFDerivAt (f x, g x)).comp x
    (hf.prodMk hg)
  refine h.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, IsBoundedBilinearMap.deriv_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.mul_apply']
  exact add_comm _ _

/-- `M ↦ wordCoeff M n L` is differentiable with derivative `X ↦ wordCoeff M n (X :: L)`. -/
theorem hasFDerivAt_wordCoeff (M : A) : ∀ (n : ℕ) (L : List A),
    HasFDerivAt (fun y : A ↦ wordCoeff y n L) (wordCoeffCLM M n L) M := by
  intro n
  induction n with
  | zero =>
    intro L
    simp only [wordCoeff_zero, wordCoeffCLM_zero]
    exact hasFDerivAt_const _ _
  | succ n ih =>
    intro L
    simp only [wordCoeff_succ]
    have h1 : HasFDerivAt (fun y : A ↦ wordCoeff y n L * y)
        (((ContinuousLinearMap.mul ℝ A).flip M).comp (wordCoeffCLM M n L) +
          (ContinuousLinearMap.mul ℝ A (wordCoeff M n L)).comp (ContinuousLinearMap.id ℝ A)) M :=
      hasFDerivAt_mul_fun (ih L) (hasFDerivAt_id M)
    have h2 : HasFDerivAt
        (fun y : A ↦ ∑ l ∈ Finset.range L.length, wordCoeff y n (L.eraseIdx l) * L.getD l 0)
        (∑ l ∈ Finset.range L.length,
          (((ContinuousLinearMap.mul ℝ A).flip (L.getD l 0)).comp (wordCoeffCLM M n (L.eraseIdx l)) +
            (ContinuousLinearMap.mul ℝ A (wordCoeff M n (L.eraseIdx l))).comp 0)) M :=
      HasFDerivAt.fun_sum (u := Finset.range L.length)
        (A := fun l (y : A) ↦ wordCoeff y n (L.eraseIdx l) * L.getD l 0)
        (A' := fun l ↦ ((ContinuousLinearMap.mul ℝ A).flip (L.getD l 0)).comp
            (wordCoeffCLM M n (L.eraseIdx l)) +
          (ContinuousLinearMap.mul ℝ A (wordCoeff M n (L.eraseIdx l))).comp 0)
        fun l _ ↦ hasFDerivAt_mul_fun (ih _) (hasFDerivAt_const _ _)
    refine (h1.add h2).congr_fderiv ?_
    rw [wordCoeffCLM_succ]
    simp only [ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_zero, add_zero]

end WordCoeff

/-! ## The word series `Σₙ cₙ wordCoeff M n L` and its derivative -/

section WordSeries

variable {A : Type*} [NormedRing A] [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
  [CompleteSpace A]

/-- `wordSeries c M L = Σₙ cₙ wordCoeff M n L`; `wordSeries c M [] = Σₙ cₙ Mⁿ`. -/
def wordSeries (c : ℕ → ℝ) (M : A) (L : List A) : A := ∑' n, c n • wordCoeff M n L

/-- Its derivative in `M`, as a continuous linear map `X ↦ wordSeries c M (X :: L)`. -/
def wordSeriesCLM (c : ℕ → ℝ) (M : A) (L : List A) : A →L[ℝ] A := ∑' n, c n • wordCoeffCLM M n L

omit [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem norm_smul_wordCoeff_le {c : ℕ → ℝ} (hc : NonnegativeSeries c) (h1 : ‖(1 : A)‖ ≤ 1)
    {M : A} {ρ : ℝ} (hM : ‖M‖ ≤ ρ) (L : List A) (n : ℕ) :
    ‖c n • wordCoeff M n L‖ ≤
      c n * (n.descFactorial L.length : ℝ) * ρ ^ (n - L.length) * normProd L := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc.nonneg n)]
  calc c n * ‖wordCoeff M n L‖
      ≤ c n * ((n.descFactorial L.length : ℝ) * ‖M‖ ^ (n - L.length) * normProd L) :=
        mul_le_mul_of_nonneg_left (norm_wordCoeff_le M h1 n L) (hc.nonneg n)
    _ ≤ c n * ((n.descFactorial L.length : ℝ) * ρ ^ (n - L.length) * normProd L) := by
        have := hc.nonneg n; have := normProd_nonneg L
        gcongr
    _ = _ := by ring

omit [CompleteSpace A] in
theorem norm_smul_wordCoeffCLM_le {c : ℕ → ℝ} (hc : NonnegativeSeries c) (h1 : ‖(1 : A)‖ ≤ 1)
    {M : A} {ρ : ℝ} (hM : ‖M‖ ≤ ρ) (L : List A) (n : ℕ) :
    ‖c n • wordCoeffCLM M n L‖ ≤
      c n * (n.descFactorial (L.length + 1) : ℝ) * ρ ^ (n - (L.length + 1)) * normProd L := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc.nonneg n)]
  have hρ0 : 0 ≤ ρ := (norm_nonneg M).trans hM
  have hb : ‖wordCoeffCLM M n L‖ ≤
      (n.descFactorial (L.length + 1) : ℝ) * ρ ^ (n - (L.length + 1)) * normProd L := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by have := normProd_nonneg L; positivity) fun X ↦ ?_
    rw [wordCoeffCLM_apply]
    refine (norm_wordCoeff_le M h1 n (X :: L)).trans ?_
    rw [List.length_cons, normProd_cons]
    have := normProd_nonneg L
    calc (n.descFactorial (L.length + 1) : ℝ) * ‖M‖ ^ (n - (L.length + 1)) * (‖X‖ * normProd L)
        ≤ (n.descFactorial (L.length + 1) : ℝ) * ρ ^ (n - (L.length + 1)) * (‖X‖ * normProd L) := by
          gcongr
      _ = _ := by ring
  calc c n * ‖wordCoeffCLM M n L‖
      ≤ c n * ((n.descFactorial (L.length + 1) : ℝ) * ρ ^ (n - (L.length + 1)) * normProd L) :=
        mul_le_mul_of_nonneg_left hb (hc.nonneg n)
    _ = _ := by ring

theorem summable_wordBound {c : ℕ → ℝ} (hc : NonnegativeSeries c) (k : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ρ < 2 * π) (P : ℝ) :
    Summable (fun n ↦ c n * (n.descFactorial k : ℝ) * ρ ^ (n - k) * P) :=
  (summable_descFactorial_mul_pow hc k hρ0 hρ).mul_right P

omit [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
theorem summable_wordSeries {c : ℕ → ℝ} (hc : NonnegativeSeries c) (h1 : ‖(1 : A)‖ ≤ 1) {M : A}
    (hM : ‖M‖ < 2 * π) (L : List A) : Summable (fun n ↦ c n • wordCoeff M n L) :=
  Summable.of_norm_bounded (summable_wordBound hc L.length (norm_nonneg M) hM (normProd L))
    (norm_smul_wordCoeff_le hc h1 le_rfl L)

theorem summable_wordSeriesCLM {c : ℕ → ℝ} (hc : NonnegativeSeries c) (h1 : ‖(1 : A)‖ ≤ 1) {M : A}
    (hM : ‖M‖ < 2 * π) (L : List A) : Summable (fun n ↦ c n • wordCoeffCLM M n L) :=
  Summable.of_norm_bounded (summable_wordBound hc (L.length + 1) (norm_nonneg M) hM (normProd L))
    (norm_smul_wordCoeffCLM_le hc h1 le_rfl L)

theorem wordSeriesCLM_apply {c : ℕ → ℝ} (hc : NonnegativeSeries c) (h1 : ‖(1 : A)‖ ≤ 1) {M : A}
    (hM : ‖M‖ < 2 * π) (L : List A) (X : A) : wordSeriesCLM c M L X = wordSeries c M (X :: L) := by
  unfold wordSeriesCLM wordSeries
  have h := (ContinuousLinearMap.apply ℝ A X).map_tsum (summable_wordSeriesCLM hc h1 hM L)
  simp only [ContinuousLinearMap.apply_apply] at h
  rw [h]
  exact tsum_congr fun n ↦ by
    simp only [ContinuousLinearMap.smul_apply, wordCoeffCLM_apply]

omit [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
/-- **The word series bound:** `‖wordSeries c M L‖ ≤ (Σₙ cₙ n!/(n-m)! ‖M‖^{n-m}) ∏_l ‖L_l‖` for
`‖M‖ < 2π`. -/
theorem norm_wordSeries_le {c : ℕ → ℝ} (hc : NonnegativeSeries c) (h1 : ‖(1 : A)‖ ≤ 1) {M : A}
    (hM : ‖M‖ < 2 * π) (L : List A) :
    ‖wordSeries c M L‖ ≤
      (∑' n, c n * (n.descFactorial L.length : ℝ) * ‖M‖ ^ (n - L.length)) * normProd L := by
  unfold wordSeries
  have hs := summable_wordBound hc L.length (norm_nonneg M) hM (normProd L)
  have hn := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_smul_wordCoeff_le hc h1 le_rfl L) hs
  rw [← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum (norm_smul_wordCoeff_le hc h1 le_rfl L) hs)

/-- **Termwise differentiation:** for `‖M‖ < 2π`, `M ↦ wordSeries c M L` has derivative
`wordSeriesCLM c M L` (`= X ↦ wordSeries c M (X :: L)`). -/
theorem hasFDerivAt_wordSeries {c : ℕ → ℝ} (hc : NonnegativeSeries c) (h1 : ‖(1 : A)‖ ≤ 1) {M : A}
    (hM : ‖M‖ < 2 * π) (L : List A) :
    HasFDerivAt (fun y : A ↦ wordSeries c y L) (wordSeriesCLM c M L) M := by
  set ρ : ℝ := (‖M‖ + 2 * π) / 2 with hρdef
  have hMρ : ‖M‖ < ρ := by rw [hρdef]; linarith
  have hρ : ρ < 2 * π := by rw [hρdef]; linarith
  have hρ0 : 0 ≤ ρ := (norm_nonneg M).trans hMρ.le
  unfold wordSeries wordSeriesCLM
  refine hasFDerivAt_tsum_of_isPreconnected (s := Metric.ball (0 : A) ρ) (x₀ := 0)
    (f := fun n y ↦ c n • wordCoeff y n L) (f' := fun n y ↦ c n • wordCoeffCLM y n L)
    (summable_wordBound hc (L.length + 1) hρ0 hρ (normProd L)) Metric.isOpen_ball
    (convex_ball _ _).isPreconnected ?_ ?_ (Metric.mem_ball_self ((norm_nonneg M).trans_lt hMρ)) ?_
    (mem_ball_zero_iff.mpr hMρ)
  · intro n y _
    exact (hasFDerivAt_wordCoeff y n L).const_smul (c n)
  · intro n y hy
    exact norm_smul_wordCoeffCLM_le hc h1 (mem_ball_zero_iff.mp hy).le L n
  · exact summable_wordSeries hc h1 (by simpa using Real.pi_pos) L

/-- Smoothness of all the word series on the ball, from that of `wordSeries c · []` (each
`wordSeries c · (X :: L)` is the derivative of `wordSeries c · L` in the direction `X`). -/
theorem contDiffOn_wordSeries {c : ℕ → ℝ} (hc : NonnegativeSeries c) (h1 : ‖(1 : A)‖ ≤ 1)
    (h0 : ContDiffOn ℝ ∞ (fun y : A ↦ wordSeries c y []) (Metric.ball 0 (2 * π))) :
    ∀ L : List A, ContDiffOn ℝ ∞ (fun y : A ↦ wordSeries c y L) (Metric.ball 0 (2 * π))
  | [] => h0
  | X :: L => by
    have ih := contDiffOn_wordSeries hc h1 h0 L
    have hd : ContDiffOn ℝ ∞ (fun y : A ↦ fderiv ℝ (fun y : A ↦ wordSeries c y L) y)
        (Metric.ball 0 (2 * π)) :=
      ih.fderiv_of_isOpen Metric.isOpen_ball (by simp)
    refine (ContDiffOn.clm_apply (f := fun y ↦ fderiv ℝ (fun y : A ↦ wordSeries c y L) y)
      (g := fun _ ↦ X) hd contDiffOn_const).congr fun y hy ↦ ?_
    rw [(hasFDerivAt_wordSeries hc h1 (mem_ball_zero_iff.mp hy) L).fderiv,
      wordSeriesCLM_apply hc h1 (mem_ball_zero_iff.mp hy)]

end WordSeries

/-! ## Iterated Fréchet derivatives of a family indexed by lists -/

/-- If `G L` (indexed by lists `L` of directions) are smooth on an open set `U` and the derivative of `G L`
at `x ∈ U` in the direction `v` is `G (ℓ v :: L) x`, then the `k`-th Fréchet derivative of `G L` at `x ∈ U`
applied to `(m 1, …, m k)` is `G ([ℓ (m 1), …, ℓ (m k)] ++ L) x`. -/
theorem iteratedFDeriv_of_hasFDerivAt_family {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U) (G : List W → E → F)
    (D : List W → E → E →L[ℝ] F) (ℓ : E → W) (hsm : ∀ L, ContDiffOn ℝ ∞ (G L) U)
    (hd : ∀ L, ∀ x ∈ U, HasFDerivAt (G L) (D L x) x)
    (hD : ∀ L, ∀ x ∈ U, ∀ v, D L x v = G (ℓ v :: L) x) :
    ∀ (k : ℕ) (L : List W), ∀ x ∈ U, ∀ m : Fin k → E,
      iteratedFDeriv ℝ k (G L) x m = G (List.ofFn (fun i ↦ ℓ (m i)) ++ L) x := by
  intro k
  induction k with
  | zero =>
    intro L x _ m
    simp [iteratedFDeriv_zero_apply, List.ofFn_zero]
  | succ k ih =>
    intro L x hx m
    rw [iteratedFDeriv_succ_apply_right]
    -- replace `fderiv (G L)` by `D L` near `x`
    have hEq : (fun y ↦ fderiv ℝ (G L) y) =ᶠ[𝓝 x] D L := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact (hd L y hy).fderiv
    rw [(hEq.iteratedFDeriv ℝ k).eq_of_nhds]
    -- smoothness of `D L` on `U`
    have hDsm : ContDiffOn ℝ ∞ (D L) U :=
      ((hsm L).fderiv_of_isOpen hU (by simp)).congr fun y hy ↦ ((hd L y hy).fderiv).symm
    -- push the last direction inside
    rw [← iteratedFDerivWithin_of_isOpen k hU hx,
      ← iteratedFDerivWithin_clm_apply_const_apply hU.uniqueDiffOn hDsm (by exact_mod_cast le_top) hx,
      iteratedFDerivWithin_congr (f := G (ℓ (m (Fin.last k)) :: L))
        (fun y hy ↦ hD L y hy (m (Fin.last k))) hx, iteratedFDerivWithin_of_isOpen k hU hx,
      ih _ x hx]
    congr 1
    rw [List.ofFn_succ' (fun i ↦ ℓ (m i)), List.concat_eq_append, List.append_assoc,
      List.singleton_append]
    rfl

/-! ## The affine parametrization `t ↦ wordSeries c (M + Σ tᵢ Nᵢ) []` -/

section Affine

variable {A : Type*} [NormedRing A] [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
  [CompleteSpace A]

/-- The linear map `t ↦ Σ tᵢ Nᵢ`. -/
def linComb {j : ℕ} (N : Fin j → A) : (Fin j → ℝ) →L[ℝ] A :=
  ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin j ↦ ℝ) i).smulRight (N i)

omit [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem linComb_apply {j : ℕ} (N : Fin j → A) (t : Fin j → ℝ) : linComb N t = ∑ i, t i • N i := by
  simp [linComb]

omit [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem linComb_single {j : ℕ} (N : Fin j → A) (i : Fin j) : linComb N (Pi.single i 1) = N i := by
  rw [linComb_apply]
  simp [Pi.single_apply]

omit [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem linComb_zero {j : ℕ} (N : Fin j → A) : linComb N 0 = 0 := map_zero _

omit [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem contDiffAt_wordSeries_affine {c : ℕ → ℝ}
    (h0 : ContDiffOn ℝ ∞ (fun y : A ↦ wordSeries c y []) (Metric.ball 0 (2 * π))) {M : A}
    (hM : ‖M‖ < 2 * π) {j : ℕ} (N : Fin j → A) :
    ContDiffAt ℝ ∞ (fun t : Fin j → ℝ ↦ wordSeries c (M + ∑ i, t i • N i) []) 0 := by
  have haff : ContDiffAt ℝ ∞ (fun t : Fin j → ℝ ↦ M + linComb N t) 0 :=
    ((contDiff_const (c := M)).add (linComb N).contDiff).contDiffAt
  have h0' : ContDiffAt ℝ ∞ (fun y : A ↦ wordSeries c y []) (M + linComb N 0) := by
    rw [linComb_zero, add_zero]
    exact h0.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hM))
  refine (h0'.comp 0 haff).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [Function.comp, linComb_apply]

/-- **The mixed partial derivative of the affine parametrization:** for `‖M‖ < 2π`,
`∂_{t₁} ⋯ ∂_{t_j} Σₙ cₙ (M + Σ tᵢ Nᵢ)ⁿ |_{t=0} = wordSeries c M [N₁, …, N_j]`. -/
theorem iteratedFDeriv_wordSeries_affine {c : ℕ → ℝ} (hc : NonnegativeSeries c) (h1 : ‖(1 : A)‖ ≤ 1)
    (h0 : ContDiffOn ℝ ∞ (fun y : A ↦ wordSeries c y []) (Metric.ball 0 (2 * π))) {M : A}
    (hM : ‖M‖ < 2 * π) {j : ℕ} (N : Fin j → A) :
    iteratedFDeriv ℝ j (fun t : Fin j → ℝ ↦ wordSeries c (M + ∑ i, t i • N i) []) 0
        (fun i ↦ Pi.single i 1) = wordSeries c M (List.ofFn N) := by
  set Lin := linComb N with hLindef
  let aff : (Fin j → ℝ) → A := fun t ↦ M + Lin t
  have haff : ∀ t, aff t = M + ∑ i, t i • N i := fun t ↦ by simp only [aff, hLindef, linComb_apply]
  have haff0 : aff 0 = M := by simp only [aff, hLindef, linComb_zero, add_zero]
  have haffd : ∀ t, HasFDerivAt aff Lin t := fun t ↦ by
    show HasFDerivAt (fun t ↦ M + Lin t) Lin t
    exact Lin.hasFDerivAt.const_add M
  have haffc : ContDiff ℝ ∞ aff := (contDiff_const (c := M)).add Lin.contDiff
  let U : Set (Fin j → ℝ) := aff ⁻¹' Metric.ball 0 (2 * π)
  have hU : IsOpen U := Metric.isOpen_ball.preimage haffc.continuous
  have h0U : (0 : Fin j → ℝ) ∈ U := by
    show aff 0 ∈ Metric.ball 0 (2 * π)
    rw [haff0]; exact mem_ball_zero_iff.mpr hM
  let G : List A → (Fin j → ℝ) → A := fun L t ↦ wordSeries c (aff t) L
  let D : List A → (Fin j → ℝ) → (Fin j → ℝ) →L[ℝ] A := fun L t ↦ (wordSeriesCLM c (aff t) L).comp Lin
  have hsm : ∀ L, ContDiffOn ℝ ∞ (G L) U := fun L ↦
    (contDiffOn_wordSeries hc h1 h0 L).comp haffc.contDiffOn (fun t ht ↦ ht)
  have hd : ∀ L, ∀ t ∈ U, HasFDerivAt (G L) (D L t) t := fun L t ht ↦
    (hasFDerivAt_wordSeries hc h1 (mem_ball_zero_iff.mp ht) L).comp t (haffd t)
  have hD : ∀ L, ∀ t ∈ U, ∀ v, D L t v = G (Lin v :: L) t := fun L t ht v ↦ by
    simp only [D, G, ContinuousLinearMap.comp_apply]
    rw [wordSeriesCLM_apply hc h1 (mem_ball_zero_iff.mp ht)]
  have hfun : (fun t : Fin j → ℝ ↦ wordSeries c (M + ∑ i, t i • N i) []) = G [] := by
    funext t; simp only [G, haff]
  rw [hfun, iteratedFDeriv_of_hasFDerivAt_family hU G D Lin hsm hd hD j [] 0 h0U]
  simp only [G, haff0, List.append_nil, hLindef, linComb_single]

/-- The bound for the affine parametrization, in any Banach algebra:
`‖∂_{t₁} ⋯ ∂_{t_j} Σₙ cₙ (M + Σ tᵢ Nᵢ)ⁿ |_{t=0}‖ ≤ (Σₙ cₙ n!/(n-j)! ‖M‖^{n-j}) ∏ᵢ ‖Nᵢ‖`. -/
theorem norm_iteratedFDeriv_wordSeries_affine_le {c : ℕ → ℝ} (hc : NonnegativeSeries c)
    (h1 : ‖(1 : A)‖ ≤ 1)
    (h0 : ContDiffOn ℝ ∞ (fun y : A ↦ wordSeries c y []) (Metric.ball 0 (2 * π))) {M : A}
    (hM : ‖M‖ < 2 * π) {j : ℕ} (N : Fin j → A) :
    ‖iteratedFDeriv ℝ j (fun t : Fin j → ℝ ↦ wordSeries c (M + ∑ i, t i • N i) []) 0
        (fun i ↦ Pi.single i 1)‖ ≤
      (∑' n, c n * (n.descFactorial j : ℝ) * ‖M‖ ^ (n - j)) * ∏ i, ‖N i‖ := by
  rw [iteratedFDeriv_wordSeries_affine hc h1 h0 hM N]
  have := norm_wordSeries_le hc h1 hM (List.ofFn N)
  rwa [List.length_ofFn, normProd, List.map_ofFn, List.prod_ofFn] at this

end Affine

/-! ## Lemma `maj` on matrices -/

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [Nontrivial E]

/-- The library's series is real-smooth on its convergence ball. -/
theorem contDiffOn_algebraSeries_real {c : ℕ → ℝ} (hc : NonnegativeSeries c) :
    ContDiffOn ℝ ∞ (algebraSeries c : (E →L[ℂ] E) → (E →L[ℂ] E)) (Metric.ball 0 (2 * π)) :=
  fun x hx ↦ ((hc.analytic x hx).restrictScalars (𝕜 := ℝ)).contDiffAt.contDiffWithinAt

end Generic

theorem adL_add_sum_real_smul {j : ℕ} (A : 𝕄) (B : Fin j → 𝕄) (t : Fin j → ℝ) :
    adL (A + ∑ i, t i • B i) = adL A + ∑ i, t i • adL (B i) := by
  have hadL : ∀ X : 𝕄, adL X = adLCLM d X := fun X ↦ by
    rw [adLCLM, adL, ContinuousLinearMap.sub_apply]
  simp only [hadL, map_add, map_sum, ContinuousLinearMap.map_smul_of_tower]

/-- **Lemma `maj`, mixed directions, coefficient-series form:** for `‖ad_A‖ < 2π`,
`‖∂_{t₁} ⋯ ∂_{t_j} g(ad_{A + Σ tᵢ Bᵢ}) Y |_{t=0}‖ ≤ (Σₙ gₙ n!/(n-j)! ‖ad_A‖^{n-j}) ∏ᵢ 2‖Bᵢ‖ ‖Y‖`, the mixed
partial derivative being `iteratedFDeriv ℝ j F 0 (e₁, …, e_j)`. -/
theorem norm_iteratedFDeriv_commutatorSeries_zero_le [NeZero d] {c : ℕ → ℝ}
    (hc : NonnegativeSeries c) (A : 𝕄) {j : ℕ} (B : Fin j → 𝕄) (Y : 𝕄) (hA : ‖adL A‖ < 2 * π) :
    ‖iteratedFDeriv ℝ j (fun t : Fin j → ℝ ↦ commutatorSeries c (A + ∑ i, t i • B i) Y) 0
        (fun i ↦ Pi.single i 1)‖ ≤
      (∑' n, c n * (n.descFactorial j : ℝ) * ‖adL A‖ ^ (n - j)) * (∏ i, 2 * ‖B i‖) * ‖Y‖ := by
  haveI : IsBoundedSMul ℝ (𝕄 →L[ℂ] 𝕄) := NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := 𝕄 →L[ℂ] 𝕄)
  haveI : IsScalarTower ℝ (𝕄 →L[ℂ] 𝕄) (𝕄 →L[ℂ] 𝕄) :=
    ⟨fun r f g ↦ ContinuousLinearMap.ext fun x ↦ by
      simp only [smul_eq_mul, ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply]⟩
  haveI : SMulCommClass ℝ (𝕄 →L[ℂ] 𝕄) (𝕄 →L[ℂ] 𝕄) :=
    ⟨fun r f g ↦ ContinuousLinearMap.ext fun x ↦ by
      simp only [smul_eq_mul, ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.map_smul_of_tower]⟩
  have h1 : ‖(1 : 𝕄 →L[ℂ] 𝕄)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hnil : ∀ M : 𝕄 →L[ℂ] 𝕄, wordSeries c M [] = algebraSeries c M := by
    intro M
    unfold wordSeries algebraSeries
    exact tsum_congr fun n ↦ by rw [wordCoeff_nil, complex_smul_eq_real_smul]
  have hsm0 : ContDiffOn ℝ ∞ (fun M : 𝕄 →L[ℂ] 𝕄 ↦ wordSeries c M []) (Metric.ball 0 (2 * π)) :=
    (contDiffOn_algebraSeries_real (E := 𝕄) hc).congr fun M _ ↦ hnil M
  set P : (Fin j → ℝ) → 𝕄 →L[ℂ] 𝕄 := fun t ↦ wordSeries c (adL A + ∑ i, t i • adL (B i)) []
    with hPdef
  -- identification: `commutatorSeries c (A + Σ tᵢ Bᵢ) Y = P t Y` for every `t`
  have hid : ∀ t : Fin j → ℝ, commutatorSeries c (A + ∑ i, t i • B i) Y = P t Y := by
    intro t
    show algebraSeries c (adL (A + ∑ i, t i • B i)) Y = P t Y
    rw [adL_add_sum_real_smul, hPdef]
    simp only [hnil]
  have hfun : (fun t : Fin j → ℝ ↦ commutatorSeries c (A + ∑ i, t i • B i) Y) = fun t ↦ P t Y :=
    funext hid
  rw [hfun]
  -- evaluation at `Y` commutes with the iterated derivative
  have hPsm : ContDiffAt ℝ ∞ P 0 := contDiffAt_wordSeries_affine hsm0 hA (fun i ↦ adL (B i))
  have hcomp := ((ContinuousLinearMap.apply ℂ 𝕄 Y).restrictScalars ℝ).iteratedFDeriv_comp_left hPsm
    (i := j) (by exact_mod_cast le_top)
  have hev : iteratedFDeriv ℝ j (fun t ↦ P t Y) 0 (fun i ↦ Pi.single i 1) =
      iteratedFDeriv ℝ j P 0 (fun i ↦ Pi.single i 1) Y := by
    show iteratedFDeriv ℝ j (((ContinuousLinearMap.apply ℂ 𝕄 Y).restrictScalars ℝ) ∘ P) 0 _ = _
    rw [hcomp]
    rfl
  rw [hev]
  have hbound := norm_iteratedFDeriv_wordSeries_affine_le hc h1 hsm0 hA (fun i ↦ adL (B i))
  have hprod : ∏ i, ‖adL (B i)‖ ≤ ∏ i, 2 * ‖B i‖ :=
    Finset.prod_le_prod (fun i _ ↦ ContinuousLinearMap.opNorm_nonneg _) fun i _ ↦ norm_adL_le (B i)
  have hsum : 0 ≤ ∑' n, c n * (n.descFactorial j : ℝ) * ‖adL A‖ ^ (n - j) :=
    tsum_nonneg fun n ↦ by have := hc.nonneg n; positivity
  calc ‖iteratedFDeriv ℝ j P 0 (fun i ↦ Pi.single i 1) Y‖
      ≤ ‖iteratedFDeriv ℝ j P 0 (fun i ↦ Pi.single i 1)‖ * ‖Y‖ := ContinuousLinearMap.le_opNorm _ Y
    _ ≤ ((∑' n, c n * (n.descFactorial j : ℝ) * ‖adL A‖ ^ (n - j)) * ∏ i, ‖adL (B i)‖) * ‖Y‖ :=
        mul_le_mul_of_nonneg_right hbound (norm_nonneg Y)
    _ ≤ _ := by gcongr

/-- **Lemma `maj` (allorders.tex), mixed directions, the note's form:** for a nonnegative series `g` of
radius `2π` and `‖ad_A‖ ≤ r < 2π` (`0 < r`),
`‖∂_{t₁} ⋯ ∂_{t_j} g(ad_{A + Σ tᵢ Bᵢ}) Y |_{t=0}‖ ≤ g^{(j)}(r) ∏ᵢ 2‖Bᵢ‖ ‖Y‖`, where the mixed partial
derivative is the `j`-th Fréchet derivative at `0` applied to the standard basis `e₁, …, e_j` of `ℝ^j`
(the analyticity claim is `analyticAt_commutatorSeries_affine_real`). -/
theorem lemma_maj [NeZero d] {c : ℕ → ℝ} (hc : NonnegativeSeries c) (A : 𝕄) {j : ℕ}
    (B : Fin j → 𝕄) (Y : 𝕄) {r : ℝ} (hr0 : 0 < r) (hr : r < 2 * π) (hA : ‖adL A‖ ≤ r) :
    ‖iteratedFDeriv ℝ j (fun t : Fin j → ℝ ↦ commutatorSeries c (A + ∑ i, t i • B i) Y) 0
        (fun i ↦ Pi.single i 1)‖ ≤
      iteratedDeriv j (scalarSeries c) r * (∏ i, 2 * ‖B i‖) * ‖Y‖ := by
  refine (norm_iteratedFDeriv_commutatorSeries_zero_le hc A B Y (hA.trans_lt hr)).trans ?_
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
  have hprod : 0 ≤ ∏ i, 2 * ‖B i‖ := Finset.prod_nonneg fun i _ ↦ by positivity
  gcongr
  exact hmono.trans_eq hre

end RoundedClocksExt
