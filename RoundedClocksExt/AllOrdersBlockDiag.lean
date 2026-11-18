/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersCorDatReduce
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Lemma `unif` (item (10)): block-diagonal operators on `ℓ²(ι; ℂ^d)`

The proof of Lemma `lem:unif` (allorders.tex, Section 3) applies the cited theorem of Jansen–Ruskai–Seiler once, to
the block-diagonal family `⨁ᵢ Fᵢ(s)` on the Hilbert direct sum `⨁_{i : ι} ℂ^d`. This file builds the
block-diagonal operators and their spectral facts:

* `blockDiag A` (`⨁ᵢ A i` on `BlockSpace ι d = ℓ²(ι; ℂ^d)` when `supᵢ ‖A i‖ < ∞`), `blockDiag_apply`,
  `norm_blockDiag_le` (`‖⨁ A i‖ ≤ sup ‖A i‖`), `norm_le_norm_blockDiag` (each block is at most the whole);
* algebra: `blockDiag_sub`, `blockDiag_smul`, `blockDiag_mul`, `blockDiag_one`,
  `star_blockDiag` (the adjoint is blockwise), `isSelfAdjoint_blockDiag`;
* `clm_ext_single_basis`: bounded operators on `ℓ²(ι; ℂ^d)` agreeing on `single i (bᵢ j)` for bases `bᵢ` agree;
* `cfc_apply_of_eigenvector`: for self-adjoint `X` and an eigenvector `X v = λ v`, `cfc f X v = f(λ) v`
  (Weierstrass approximation and the isometric functional calculus);
* `spectrum_blockDiag_dist`: points at distance `≥ η` from every block eigenvalue are at distance `≥ η` from the
  spectrum of `⨁ A i`;
* `mem_spectrum_blockDiag`: block eigenvalues lie in the spectrum;
* `bandProj_blockDiag`: the band projection of `⨁ A i` is `⨁` of the blocks' band projectors ([RC] Def 2.5).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff InnerProductSpace ENNReal
open Complex Set Real Matrix Filter Polynomial
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

section Block

variable {ι : Type} {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "𝔼" => EuclideanSpace ℂ (Fin d)
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)

/-- `ℓ²(ι; ℂ^d) = ⨁²_{i : ι} ℂ^d`, the Hilbert direct sum of one copy of `ℂ^d` per index. -/
abbrev BlockSpace (ι : Type) (d : ℕ) := lp (fun _ : ι ↦ EuclideanSpace ℂ (Fin d)) 2

theorem toReal_two_ennreal : (2 : ℝ≥0∞).toReal = 2 := by norm_num

theorem blockMem (A : ι → 𝕄) {M : ℝ} (hM : ∀ i, ‖A i‖ ≤ M) (x : BlockSpace ι d) :
    Memℓp (fun i ↦ 𝒯 (A i) (x i)) 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  apply memℓp_gen
  have hs := ((lp.memℓp x).summable h2).mul_left (M ^ 2)
  refine Summable.of_nonneg_of_le (fun i ↦ by positivity) (fun i ↦ ?_) hs
  rw [toReal_two_ennreal, Real.rpow_two, Real.rpow_two, ← mul_pow]
  have h1 : ‖𝒯 (A i) (x i)‖ ≤ M * ‖x i‖ :=
    ((𝒯 (A i)).le_opNorm (x i)).trans (mul_le_mul_of_nonneg_right (hM i) (norm_nonneg _))
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

theorem norm_blockMap_le (A : ι → 𝕄) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i, ‖A i‖ ≤ M) (x : BlockSpace ι d) :
    ‖(⟨fun i ↦ 𝒯 (A i) (x i), blockMem A hM x⟩ : BlockSpace ι d)‖ ≤ M * ‖x‖ := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  refine lp.norm_le_of_tsum_le h2 (by positivity) ?_
  have hx := lp.norm_rpow_eq_tsum h2 x
  simp only [toReal_two_ennreal, Real.rpow_two] at hx ⊢
  rw [mul_pow, hx, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun i ↦ ?_) ?_ ?_
  · show ‖𝒯 (A i) (x i)‖ ^ 2 ≤ M ^ 2 * ‖x i‖ ^ 2
    rw [← mul_pow]
    have h1 : ‖𝒯 (A i) (x i)‖ ≤ M * ‖x i‖ :=
      ((𝒯 (A i)).le_opNorm (x i)).trans (mul_le_mul_of_nonneg_right (hM i) (norm_nonneg _))
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  · have := (blockMem A hM x).summable h2
    simpa only [toReal_two_ennreal, Real.rpow_two] using this
  · have := ((lp.memℓp x).summable h2).mul_left (M ^ 2)
    simpa only [toReal_two_ennreal, Real.rpow_two] using this

/-- The block-diagonal operator for a family with a given bound. -/
def blockDiagOf (A : ι → 𝕄) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ i, ‖A i‖ ≤ M) :
    BlockSpace ι d →L[ℂ] BlockSpace ι d :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun i ↦ 𝒯 (A i) (x i), blockMem A hM x⟩
      map_add' := fun x y ↦ by
        ext i
        simp only [lp.coeFn_add, Pi.add_apply, map_add]
      map_smul' := fun c x ↦ by
        ext i
        simp only [lp.coeFn_smul, Pi.smul_apply, map_smul, RingHom.id_apply] }
    M (fun x ↦ norm_blockMap_le A hM0 hM x)

open Classical in
/-- **The block-diagonal operator** `⨁ᵢ A i` on `ℓ²(ι; ℂ^d)` when `supᵢ ‖A i‖ < ∞` (junk `0` otherwise). -/
def blockDiag (A : ι → 𝕄) : BlockSpace ι d →L[ℂ] BlockSpace ι d :=
  if h : ∃ M, ∀ i, ‖A i‖ ≤ M then
    blockDiagOf A (max h.choose 0) (le_max_right _ _) (fun i ↦ (h.choose_spec i).trans (le_max_left _ _))
  else 0

theorem blockDiag_apply {A : ι → 𝕄} (hA : ∃ M, ∀ i, ‖A i‖ ≤ M) (x : BlockSpace ι d) (i : ι) :
    (blockDiag A x) i = 𝒯 (A i) (x i) := by
  unfold blockDiag
  rw [dif_pos hA]
  rfl

theorem blockDiag_ext {S T : BlockSpace ι d →L[ℂ] BlockSpace ι d}
    (h : ∀ x : BlockSpace ι d, ∀ i, (S x) i = (T x) i) : S = T :=
  ContinuousLinearMap.ext fun x ↦ lp.ext (funext fun i ↦ h x i)

theorem norm_blockDiag_le {A : ι → 𝕄} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i, ‖A i‖ ≤ M) :
    ‖blockDiag A‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM0 fun x ↦ ?_
  have h := norm_blockMap_le A hM0 hM x
  have he : blockDiag A x = (⟨fun i ↦ 𝒯 (A i) (x i), blockMem A hM x⟩ : BlockSpace ι d) :=
    lp.ext (funext fun i ↦ blockDiag_apply ⟨M, hM⟩ x i)
  rw [he]
  exact h

theorem blockDiag_single [DecidableEq ι] {A : ι → 𝕄} (hA : ∃ M, ∀ i, ‖A i‖ ≤ M) (i : ι) (v : 𝔼) :
    blockDiag A (lp.single 2 i v) = lp.single 2 i (𝒯 (A i) v) := by
  refine lp.ext (funext fun j ↦ ?_)
  rw [blockDiag_apply hA]
  by_cases hj : j = i
  · subst hj
    rw [lp.single_apply_self, lp.single_apply_self]
  · rw [lp.single_apply_ne _ _ _ hj, lp.single_apply_ne _ _ _ hj, map_zero]

theorem norm_le_norm_blockDiag {A : ι → 𝕄} (hA : ∃ M, ∀ i, ‖A i‖ ≤ M) (i : ι) :
    ‖A i‖ ≤ ‖blockDiag A‖ := by
  classical
  have key : ∀ v : 𝔼, ‖𝒯 (A i) v‖ ≤ ‖blockDiag A‖ * ‖v‖ := by
    intro v
    have h2 : (0 : ℝ≥0∞) < 2 := by norm_num
    have e1 : ‖(lp.single 2 i (𝒯 (A i) v) : BlockSpace ι d)‖ = ‖𝒯 (A i) v‖ :=
      lp.norm_single (E := fun _ : ι ↦ 𝔼) h2 i _
    have e2 : ‖(lp.single 2 i v : BlockSpace ι d)‖ = ‖v‖ := lp.norm_single (E := fun _ : ι ↦ 𝔼) h2 i v
    have e3 := (blockDiag A).le_opNorm (lp.single 2 i v)
    rw [blockDiag_single hA, e1, e2] at e3
    exact e3
  calc ‖A i‖ = ‖𝒯 (A i)‖ := (Matrix.l2_opNorm_toEuclideanCLM (A i)).symm
    _ ≤ ‖blockDiag A‖ :=
      ContinuousLinearMap.opNorm_le_bound (𝒯 (A i)) (ContinuousLinearMap.opNorm_nonneg _) key

/-! ## Algebra -/

theorem bdd_add {A B : ι → 𝕄} (hA : ∃ M, ∀ i, ‖A i‖ ≤ M) (hB : ∃ M, ∀ i, ‖B i‖ ≤ M) :
    ∃ M, ∀ i, ‖A i + B i‖ ≤ M := by
  obtain ⟨M, hM⟩ := hA
  obtain ⟨N, hN⟩ := hB
  exact ⟨M + N, fun i ↦ (norm_add_le _ _).trans (add_le_add (hM i) (hN i))⟩

theorem bdd_sub {A B : ι → 𝕄} (hA : ∃ M, ∀ i, ‖A i‖ ≤ M) (hB : ∃ M, ∀ i, ‖B i‖ ≤ M) :
    ∃ M, ∀ i, ‖A i - B i‖ ≤ M := by
  obtain ⟨M, hM⟩ := hA
  obtain ⟨N, hN⟩ := hB
  exact ⟨M + N, fun i ↦ (norm_sub_le _ _).trans (add_le_add (hM i) (hN i))⟩

theorem bdd_mul {A B : ι → 𝕄} (hA : ∃ M, ∀ i, ‖A i‖ ≤ M) (hB : ∃ M, ∀ i, ‖B i‖ ≤ M) :
    ∃ M, ∀ i, ‖A i * B i‖ ≤ M := by
  obtain ⟨M, hM⟩ := hA
  obtain ⟨N, hN⟩ := hB
  refine ⟨max M 0 * max N 0, fun i ↦ (norm_mul_le _ _).trans ?_⟩
  exact mul_le_mul ((hM i).trans (le_max_left _ _)) ((hN i).trans (le_max_left _ _)) (norm_nonneg _)
    (le_max_right _ _)

theorem bdd_smul {A : ι → 𝕄} (hA : ∃ M, ∀ i, ‖A i‖ ≤ M) (c : ℂ) : ∃ M, ∀ i, ‖c • A i‖ ≤ M := by
  obtain ⟨M, hM⟩ := hA
  exact ⟨‖c‖ * M, fun i ↦ (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hM i) (norm_nonneg _))⟩

theorem bdd_star {A : ι → 𝕄} (hA : ∃ M, ∀ i, ‖A i‖ ≤ M) : ∃ M, ∀ i, ‖star (A i)‖ ≤ M := by
  obtain ⟨M, hM⟩ := hA
  refine ⟨M, fun i ↦ ?_⟩
  rw [Matrix.star_eq_conjTranspose, Matrix.l2_opNorm_conjTranspose]
  exact hM i

theorem blockDiag_sub {A B : ι → 𝕄} (hA : ∃ M, ∀ i, ‖A i‖ ≤ M) (hB : ∃ M, ∀ i, ‖B i‖ ≤ M) :
    blockDiag (fun i ↦ A i - B i) = blockDiag A - blockDiag B :=
  blockDiag_ext fun x i ↦ by
    rw [ContinuousLinearMap.sub_apply, lp.coeFn_sub, Pi.sub_apply, blockDiag_apply (bdd_sub hA hB),
      blockDiag_apply hA, blockDiag_apply hB, map_sub, ContinuousLinearMap.sub_apply]

theorem blockDiag_smul {A : ι → 𝕄} (hA : ∃ M, ∀ i, ‖A i‖ ≤ M) (c : ℂ) :
    blockDiag (fun i ↦ c • A i) = c • blockDiag A :=
  blockDiag_ext fun x i ↦ by
    rw [ContinuousLinearMap.smul_apply, lp.coeFn_smul, Pi.smul_apply, blockDiag_apply (bdd_smul hA c),
      blockDiag_apply hA, map_smul, ContinuousLinearMap.smul_apply]

theorem blockDiag_mul {A B : ι → 𝕄} (hA : ∃ M, ∀ i, ‖A i‖ ≤ M) (hB : ∃ M, ∀ i, ‖B i‖ ≤ M) :
    blockDiag (fun i ↦ A i * B i) = blockDiag A * blockDiag B :=
  blockDiag_ext fun x i ↦ by
    rw [ContinuousLinearMap.mul_apply, blockDiag_apply (bdd_mul hA hB), blockDiag_apply hA,
      blockDiag_apply hB, map_mul, ContinuousLinearMap.mul_apply]

theorem blockDiag_one : blockDiag (fun _ : ι ↦ (1 : 𝕄)) = 1 :=
  blockDiag_ext fun x i ↦ by
    rw [blockDiag_apply ⟨‖(1 : 𝕄)‖, fun _ ↦ le_rfl⟩, map_one, ContinuousLinearMap.one_apply,
      ContinuousLinearMap.one_apply]

theorem star_blockDiag {A : ι → 𝕄} (hA : ∃ M, ∀ i, ‖A i‖ ≤ M) :
    star (blockDiag A) = blockDiag (fun i ↦ star (A i)) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1
  funext i
  rw [blockDiag_apply (bdd_star hA), blockDiag_apply hA, map_star,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

theorem isSelfAdjoint_blockDiag {A : ι → 𝕄} (hA : ∃ M, ∀ i, ‖A i‖ ≤ M) (hH : ∀ i, (A i).IsHermitian) :
    IsSelfAdjoint (blockDiag A) := by
  show star (blockDiag A) = blockDiag A
  rw [star_blockDiag hA]
  congr 1
  funext i
  rw [Matrix.star_eq_conjTranspose]
  exact hH i

/-! ## Operators are determined by their values on the blocks -/

/-- Two bounded operators on `ℓ²(ι; ℂ^d)` that agree on `single i (bᵢ j)` for a basis `bᵢ` of each block agree. -/
theorem clm_ext_single_basis [DecidableEq ι] {S T : BlockSpace ι d →L[ℂ] BlockSpace ι d}
    (b : ι → Module.Basis (Fin d) ℂ 𝔼) (h : ∀ i j, S (lp.single 2 i (b i j)) = T (lp.single 2 i (b i j))) :
    S = T := by
  have hsingle : ∀ i (v : 𝔼), S (lp.single 2 i v) = T (lp.single 2 i v) := by
    intro i v
    have hL : (S : BlockSpace ι d →ₗ[ℂ] BlockSpace ι d) ∘ₗ
          (lp.singleContinuousLinearMap ℂ (fun _ : ι ↦ 𝔼) 2 i : 𝔼 →ₗ[ℂ] BlockSpace ι d) =
        (T : BlockSpace ι d →ₗ[ℂ] BlockSpace ι d) ∘ₗ
          (lp.singleContinuousLinearMap ℂ (fun _ : ι ↦ 𝔼) 2 i : 𝔼 →ₗ[ℂ] BlockSpace ι d) :=
      (b i).ext fun j ↦ by simpa using h i j
    have := LinearMap.congr_fun hL v
    simpa using this
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hx := lp.hasSum_single (E := fun _ : ι ↦ 𝔼) (p := 2) (by norm_num) x
  have h1 := hx.mapL S
  have h2 := hx.mapL T
  simp only [hsingle] at h1
  exact h1.unique h2

/-! ## Spectral facts -/

/-- An eigenvalue of an operator lies in its spectrum. -/
theorem mem_spectrum_of_eigenvector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {X : E →L[ℂ] E} {v : E} (hv : v ≠ 0) {z : ℂ} (hX : X v = z • v) :
    z ∈ spectrum ℂ X := by
  rw [spectrum.mem_iff]
  rintro ⟨u, hu⟩
  apply hv
  have h0 : (u : E →L[ℂ] E) v = 0 := by
    rw [hu, ContinuousLinearMap.sub_apply, Algebra.algebraMap_eq_smul_one,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, hX, sub_self]
  calc v = ((↑u⁻¹ : E →L[ℂ] E) * (u : E →L[ℂ] E)) v := by rw [Units.inv_mul, ContinuousLinearMap.one_apply]
    _ = 0 := by rw [ContinuousLinearMap.mul_apply, h0, map_zero]

/-- Real polynomials act on an eigenvector by their value at the eigenvalue. -/
theorem aeval_apply_of_eigenvector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {X : E →L[ℂ] E} {v : E} {l : ℝ} (hX : X v = (l : ℂ) • v) (p : ℝ[X]) :
    (aeval X p) v = ((p.eval l : ℝ) : ℂ) • v := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, eval_C, Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, Complex.coe_smul]
  | add p q hp hq =>
    rw [map_add, ContinuousLinearMap.add_apply, hp, hq, eval_add, Complex.ofReal_add, add_smul]
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, ContinuousLinearMap.mul_apply, aeval_X, hX, map_smul, h,
      smul_smul]
    congr 1
    simp only [eval_mul, eval_C, eval_pow, eval_X, Complex.ofReal_mul, Complex.ofReal_pow]
    ring

/-- **The functional calculus on an eigenvector**: for self-adjoint `X`, `X v = λ v` with `λ` real, and `f`
continuous on an interval `[-R, R]` that contains `σ(X)` and `λ`, `cfc f X v = f(λ) v`. -/
theorem cfc_apply_of_eigenvector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {X : E →L[ℂ] E} (hXs : IsSelfAdjoint X) {v : E} {l : ℝ} (hX : X v = (l : ℂ) • v)
    {R : ℝ} (hR : ∀ x ∈ spectrum ℝ X, x ∈ Icc (-R) R) (hl : l ∈ Icc (-R) R) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-R) R)) :
    (cfc f X) v = ((f l : ℝ) : ℂ) • v := by
  have hfs : ContinuousOn f (spectrum ℝ X) := hf.mono hR
  have key : ∀ ε > 0, ‖(cfc f X) v - ((f l : ℝ) : ℂ) • v‖ ≤ 2 * ε * ‖v‖ := by
    intro ε hε
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-R) R f hf ε hε
    have hdiff : cfc f X - aeval X p = cfc (fun x ↦ f x - p.eval x) X := by
      rw [cfc_sub f (fun x ↦ p.eval x) X hfs (p.continuous.continuousOn), cfc_polynomial p X hXs]
    have hnorm : ‖cfc f X - aeval X p‖ ≤ ε := by
      rw [hdiff]
      refine norm_cfc_le hε.le fun x hx ↦ ?_
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact (hp x (hR x hx)).le
    have hpv := aeval_apply_of_eigenvector hX p
    have he : (cfc f X) v - ((f l : ℝ) : ℂ) • v =
        (cfc f X - aeval X p) v + (((p.eval l - f l : ℝ)) : ℂ) • v := by
      rw [ContinuousLinearMap.sub_apply, hpv, Complex.ofReal_sub, sub_smul]
      abel
    rw [he]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖(cfc f X - aeval X p) v‖ ≤ ε * ‖v‖ :=
      ((cfc f X - aeval X p).le_opNorm v).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
    have h2 : ‖(((p.eval l - f l : ℝ)) : ℂ) • v‖ ≤ ε * ‖v‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hp l hl).le (norm_nonneg _)
    linarith
  have h0 : ‖(cfc f X) v - ((f l : ℝ) : ℂ) • v‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    by_contra hpos
    push_neg at hpos
    have hv : 0 < ‖v‖ + 1 := by positivity
    have := key (‖(cfc f X) v - ((f l : ℝ) : ℂ) • v‖ / (4 * (‖v‖ + 1))) (by positivity)
    set δ := ‖(cfc f X) v - ((f l : ℝ) : ℂ) • v‖ with hδ
    have h3 : 2 * (δ / (4 * (‖v‖ + 1))) * ‖v‖ ≤ δ / 2 := by
      have hq : ‖v‖ / (‖v‖ + 1) ≤ 1 := (div_le_one hv).mpr (by linarith)
      calc 2 * (δ / (4 * (‖v‖ + 1))) * ‖v‖ = δ / 2 * (‖v‖ / (‖v‖ + 1)) := by
            field_simp
            ring
        _ ≤ δ / 2 * 1 := mul_le_mul_of_nonneg_left hq (by positivity)
        _ = δ / 2 := mul_one _
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-! ## Spectra of block-diagonal operators -/

/-- The eigenvectors of the blocks are eigenvectors of `⨁ A i`. -/
theorem blockDiag_single_eigenvector [DecidableEq ι] {A : ι → 𝕄} (hA : ∃ M, ∀ i, ‖A i‖ ≤ M)
    (hH : ∀ i, (A i).IsHermitian) (i : ι) (j : Fin d) :
    blockDiag A (lp.single 2 i ((hH i).eigenvectorBasis j)) =
      (((hH i).eigenvalues j : ℝ) : ℂ) • lp.single 2 i ((hH i).eigenvectorBasis j) := by
  rw [blockDiag_single hA, toEuclideanCLM_eigenvectorBasis, lp.single_smul]

/-- The real spectrum of a self-adjoint operator lies in `[-‖X‖, ‖X‖]`. -/
theorem spectrum_real_subset_Icc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (X : E →L[ℂ] E) : ∀ x ∈ spectrum ℝ X, x ∈ Icc (-‖X‖) ‖X‖ := by
  intro x hx
  rcases subsingleton_or_nontrivial E with hE | hE
  · haveI : Subsingleton (E →L[ℂ] E) := inferInstance
    rw [spectrum.of_subsingleton] at hx
    exact absurd hx (Set.notMem_empty x)
  · have h := spectrum.norm_le_norm_of_mem hx
    rw [Real.norm_eq_abs] at h
    exact abs_le.mp h

/-- A real point of the complex spectrum of a self-adjoint operator lies in its real spectrum. -/
theorem re_mem_spectrum_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {X : E →L[ℂ] E} (hX : IsSelfAdjoint X) {z : ℂ} (hz : z ∈ spectrum ℂ X) :
    z = (z.re : ℂ) ∧ z.re ∈ spectrum ℝ X := by
  have hre := hX.mem_spectrum_eq_re hz
  refine ⟨hre, ?_⟩
  rw [← spectrum.algebraMap_mem_iff ℂ]
  rw [hre] at hz
  exact hz

/-- **Spectrum of a block-diagonal operator stays away from what the blocks stay away from**: if every eigenvalue
of every block is at distance `≥ η > 0` from `c`, so is every point of `σ_ℝ(⨁ A i)`. -/
theorem spectrum_blockDiag_dist {A : ι → 𝕄} (hA : ∃ M, ∀ i, ‖A i‖ ≤ M) (hH : ∀ i, (A i).IsHermitian)
    {c η : ℝ} (hη : 0 < η) (hdist : ∀ i j, η ≤ |(hH i).eigenvalues j - c|) :
    ∀ x ∈ spectrum ℝ (blockDiag A), η ≤ |x - c| := by
  classical
  set X := blockDiag A
  have hXs : IsSelfAdjoint X := isSelfAdjoint_blockDiag hA hH
  set ψ : ℝ → ℝ := fun x ↦ max 0 (1 - |x - c| / η) with hψ
  have hψc : Continuous ψ := continuous_const.max
    (continuous_const.sub (((continuous_id.sub continuous_const).abs).div_const _))
  have hψ0 : ∀ i j, ψ ((hH i).eigenvalues j) = 0 := by
    intro i j
    simp only [hψ]
    refine max_eq_left ?_
    rw [sub_nonpos, le_div_iff₀ hη, one_mul]
    exact hdist i j
  have hzero : cfc ψ X = 0 := by
    refine clm_ext_single_basis (fun i ↦ (hH i).eigenvectorBasis.toBasis) fun i j ↦ ?_
    rw [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.zero_apply]
    have hev := blockDiag_single_eigenvector hA hH i j
    have hspec := spectrum_real_subset_Icc X
    have hl : (hH i).eigenvalues j ∈ Icc (-‖X‖) ‖X‖ := by
      apply hspec
      have hv : lp.single 2 i ((hH i).eigenvectorBasis j) ≠ (0 : BlockSpace ι d) := by
        intro h0
        have h1 := congrArg (fun y : BlockSpace ι d ↦ y i) h0
        simp only [lp.single_apply_self] at h1
        exact (hH i).eigenvectorBasis.orthonormal.ne_zero j (by simpa using h1)
      have hmem := mem_spectrum_of_eigenvector hv hev
      rw [← spectrum.algebraMap_mem_iff ℂ]
      exact hmem
    rw [cfc_apply_of_eigenvector hXs hev hspec hl hψc.continuousOn, hψ0, Complex.ofReal_zero, zero_smul]
  intro x hx
  rcases subsingleton_or_nontrivial (BlockSpace ι d →L[ℂ] BlockSpace ι d) with hS | hS
  · rw [spectrum.of_subsingleton] at hx
    exact absurd hx (Set.notMem_empty x)
  · have hmap := cfc_map_spectrum ψ X hXs hψc.continuousOn
    rw [hzero, spectrum.zero_eq] at hmap
    have hmem : ψ x ∈ ψ '' spectrum ℝ X := ⟨x, hx, rfl⟩
    rw [← hmap, Set.mem_singleton_iff] at hmem
    simp only [hψ] at hmem
    have h1 : 1 - |x - c| / η ≤ 0 := by
      have := le_max_right 0 (1 - |x - c| / η)
      linarith
    rw [sub_nonpos, le_div_iff₀ hη, one_mul] at h1
    exact h1

/-- Block eigenvalues are in the spectrum of `⨁ A i`. -/
theorem mem_spectrum_blockDiag {A : ι → 𝕄} (hA : ∃ M, ∀ i, ‖A i‖ ≤ M) (hH : ∀ i, (A i).IsHermitian)
    (i : ι) (j : Fin d) : (((hH i).eigenvalues j : ℝ) : ℂ) ∈ spectrum ℂ (blockDiag A) := by
  classical
  have hv : lp.single 2 i ((hH i).eigenvectorBasis j) ≠ (0 : BlockSpace ι d) := by
    intro h0
    have h1 := congrArg (fun y : BlockSpace ι d ↦ y i) h0
    simp only [lp.single_apply_self] at h1
    exact (hH i).eigenvectorBasis.orthonormal.ne_zero j (by simpa using h1)
  exact mem_spectrum_of_eigenvector hv (blockDiag_single_eigenvector hA hH i j)

open Classical in
/-- `proj` on a basis vector. -/
theorem proj_basis (b : OrthonormalBasis (Fin d) ℂ 𝔼) (ev : Fin d → ℝ) (S : Set ℝ) (k : Fin d) :
    proj b ev S (b k) = (if ev k ∈ S then (1 : ℂ) else 0) • b k := by
  classical
  refine ext_basis b fun j ↦ ?_
  rw [inner_proj, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
  by_cases hjk : j = k
  · subst hjk
    by_cases h : ev j ∈ S <;> simp [h]
  · by_cases h : ev j ∈ S <;> simp [h, hjk]

open Classical in
/-- The band projector of a Hermitian matrix on an eigenvector. -/
theorem spectralWindowProjector_eigenvector {A : 𝕄} (hA : A.IsHermitian) (a b : ℝ) (k : Fin d) :
    𝒯 (spectralWindowProjector false A a b) (hA.eigenvectorBasis k) =
      (if hA.eigenvalues k ∈ Ioo a b then (1 : ℂ) else 0) • hA.eigenvectorBasis k := by
  classical
  rw [spectralWindowProjector_false_eq_specProj hA, toEuclideanCLM_specProj, proj_basis]
  congr 2
  simp [spectralWindowSet]

/-- **The band projection of a block-diagonal operator is block diagonal.** If every eigenvalue of every block is at
distance `≥ η > 0` from `a` and from `b`, then the spectral projection of `⨁ A i` on `σ ∩ [a, b]` (JRS's `P`,
`bandProj`) is `⨁` of the blocks' band projectors ([RC] Def 2.5). -/
theorem bandProj_blockDiag {A : ι → 𝕄} (hA : ∃ M, ∀ i, ‖A i‖ ≤ M) (hH : ∀ i, (A i).IsHermitian)
    {a b η : ℝ} (hη : 0 < η) (hda : ∀ i j, η ≤ |(hH i).eigenvalues j - a|)
    (hdb : ∀ i j, η ≤ |(hH i).eigenvalues j - b|) :
    bandProj (blockDiag A) a b = blockDiag (fun i ↦ spectralWindowProjector false (A i) a b) := by
  classical
  set X := blockDiag A
  have hXs : IsSelfAdjoint X := isSelfAdjoint_blockDiag hA hH
  -- a continuous function equal to the indicator away from the edges
  set φ : ℝ → ℝ := fun x ↦ min 1 (max 0 ((x - a) / η + 1 / 2)) * min 1 (max 0 ((b - x) / η + 1 / 2))
    with hφ
  have hφc : Continuous φ := by
    refine (continuous_const.min (continuous_const.max ?_)).mul (continuous_const.min (continuous_const.max ?_))
    · exact ((continuous_id.sub continuous_const).div_const _).add continuous_const
    · exact ((continuous_const.sub continuous_id).div_const _).add continuous_const
  have hφval : ∀ x : ℝ, η ≤ |x - a| → η ≤ |x - b| →
      φ x = Set.indicator (Icc a b) (fun _ ↦ (1 : ℝ)) x ∧
        φ x = if x ∈ Ioo a b then 1 else 0 := by
    intro x hxa hxb
    have hη2 : 0 < η := hη
    rcases le_or_gt x a with h1 | h1
    · have hxa' : η ≤ a - x := by rw [abs_of_nonpos (by linarith)] at hxa; linarith
      have hf : (x - a) / η + 1 / 2 ≤ 0 := by
        have : (x - a) / η ≤ -1 := by rw [div_le_iff₀ hη]; linarith
        linarith
      have h0 : φ x = 0 := by simp only [hφ, max_eq_left hf, min_eq_right zero_le_one, zero_mul]
      have hxa'' : x ≠ a := by intro h; rw [h, sub_self, abs_zero] at hxa; linarith
      refine ⟨?_, ?_⟩
      · rw [h0, Set.indicator_of_notMem]
        intro hm
        exact hxa'' (le_antisymm h1 hm.1)
      · rw [h0, if_neg (fun hm ↦ by linarith [hm.1])]
    rcases le_or_gt b x with h2 | h2
    · have hxb' : η ≤ x - b := by rw [abs_of_nonneg (by linarith)] at hxb; linarith
      have hf : (b - x) / η + 1 / 2 ≤ 0 := by
        have : (b - x) / η ≤ -1 := by rw [div_le_iff₀ hη]; linarith
        linarith
      have h0 : φ x = 0 := by simp only [hφ, max_eq_left hf, min_eq_right zero_le_one, mul_zero]
      have hxb'' : x ≠ b := by intro h; rw [h, sub_self, abs_zero] at hxb; linarith
      refine ⟨?_, ?_⟩
      · rw [h0, Set.indicator_of_notMem]
        intro hm
        exact hxb'' (le_antisymm hm.2 h2)
      · rw [h0, if_neg (fun hm ↦ by linarith [hm.2])]
    · have hxa' : η ≤ x - a := by rw [abs_of_pos (by linarith)] at hxa; linarith
      have hxb' : η ≤ b - x := by rw [abs_of_neg (by linarith)] at hxb; linarith
      have hf1 : 1 ≤ (x - a) / η + 1 / 2 := by
        have : 1 ≤ (x - a) / η := by rw [le_div_iff₀ hη]; linarith
        linarith
      have hf2 : 1 ≤ (b - x) / η + 1 / 2 := by
        have : 1 ≤ (b - x) / η := by rw [le_div_iff₀ hη]; linarith
        linarith
      have h0 : φ x = 1 := by
        simp only [hφ, max_eq_right (by linarith : (0 : ℝ) ≤ (x - a) / η + 1 / 2),
          max_eq_right (by linarith : (0 : ℝ) ≤ (b - x) / η + 1 / 2), min_eq_left hf1, min_eq_left hf2,
          mul_one]
      refine ⟨?_, ?_⟩
      · rw [h0, Set.indicator_of_mem (show x ∈ Icc a b from ⟨h1.le, h2.le⟩)]
      · rw [h0, if_pos (show x ∈ Ioo a b from ⟨h1, h2⟩)]
  have hsa := spectrum_blockDiag_dist hA hH hη hda
  have hsb := spectrum_blockDiag_dist hA hH hη hdb
  have hcongr : cfc (Set.indicator (Icc a b) (fun _ ↦ (1 : ℝ))) X = cfc φ X :=
    cfc_congr fun x hx ↦ ((hφval x (hsa x hx) (hsb x hx)).1).symm
  unfold bandProj
  rw [hcongr]
  have hQbd : ∃ M, ∀ i, ‖spectralWindowProjector false (A i) a b‖ ≤ M :=
    ⟨1, fun i ↦ norm_le_one_of_isStarProjection (isStarProjection_spectralWindowProjector_false (hH i) a b)⟩
  refine clm_ext_single_basis (fun i ↦ (hH i).eigenvectorBasis.toBasis) fun i j ↦ ?_
  rw [OrthonormalBasis.coe_toBasis]
  have hev := blockDiag_single_eigenvector hA hH i j
  have hspec := spectrum_real_subset_Icc X
  have hl : (hH i).eigenvalues j ∈ Icc (-‖X‖) ‖X‖ := by
    apply hspec
    rw [← spectrum.algebraMap_mem_iff ℂ]
    exact mem_spectrum_blockDiag hA hH i j
  rw [cfc_apply_of_eigenvector hXs hev hspec hl hφc.continuousOn, blockDiag_single hQbd,
    spectralWindowProjector_eigenvector (hH i), lp.single_smul,
    (hφval _ (hda i j) (hdb i j)).2]
  split_ifs <;> simp

end Block

end RoundedClocksExt
