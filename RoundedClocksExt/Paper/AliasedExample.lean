/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module

public import RoundedClocksExt.Paper.Basic
public import RoundedClocksExt.AllOrdersAliased
public import RoundedClocksExt.AllOrdersCorDatFlat
public import RoundedClocksExt.AllOrdersBlockDiag
public import RoundedClocksExt.AllOrdersFoldFlat

/-!
# Example 3.3 (`ex:aliased`), the concrete two-level family

`φ ∈ C^∞[0,1]` with `φ(0) = 0`, `φ(1) = 1` and all derivatives of order `≥ 1` vanishing at both ends;
`Π(s)` the projection of `ℂ²` onto `(cos(πφ(s)/2), sin(πφ(s)/2))` and `H = 2πΠ`. For every `K ≥ 1`
there is `C` with `‖V(T) − e^{iθ} U(T)‖ ≥ 1 − C T^{-K}` for every integer `T ≥ 1`, every evolution `U`
of `H(t/T)` and every real `θ`. This module holds the computations on the family; the statement,
`example_aliased_concrete`, is in `Paper/Statements.lean` (derived from `example_aliased`, band window `(-1, 1)`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator ContDiff
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt.Paper

/-- The `2 × 2` matrix `!![c², cs; cs, s²]`. -/
def projOf (c s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![c ^ 2, c * s; c * s, s ^ 2]

/-- The projection of `ℂ²` onto `(cos(πx/2), sin(πx/2))`. -/
def aliasedProj (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  projOf ((Real.cos (π * x / 2) : ℝ) : ℂ) ((Real.sin (π * x / 2) : ℝ) : ℂ)

/-- `2π` times `aliasedProj`. -/
def aliasedG (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := ((2 * π : ℝ) : ℂ) • aliasedProj x

/-- The paper's `H(s) = 2πΠ(s)`. -/
def aliasedH (φ : ℝ → ℝ) (s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := aliasedG (φ s)

/-- The band projector of a Hermitian `A` with `A² = cA` on a window containing `0` but not `c`. -/
theorem spectralWindowProjector_false_of_mul_self {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) {c a b : ℝ} (hAA : A * A = (c : ℂ) • A) (h0 : (0 : ℝ) ∈ Ioo a b)
    (hc : c ∉ Ioo a b) :
    spectralWindowProjector false A a b = 1 - ((c : ℂ)⁻¹) • A := by
  classical
  have hc0 : c ≠ 0 := by rintro rfl; exact hc h0
  apply (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)).injective
  apply ContinuousLinearMap.coe_injective
  refine hA.eigenvectorBasis.toBasis.ext fun k ↦ ?_
  show (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) _) (hA.eigenvectorBasis k) =
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) _) (hA.eigenvectorBasis k)
  rw [RoundedClocksExt.spectralWindowProjector_eigenvector hA a b k]
  have hev : A *ᵥ ⇑(hA.eigenvectorBasis k) = ((hA.eigenvalues k : ℝ) : ℂ) • ⇑(hA.eigenvectorBasis k) :=
    hA.mulVec_eigenvectorBasis k
  have hv0 : (⇑(hA.eigenvectorBasis k) : Fin d → ℂ) ≠ 0 := by
    intro h
    apply hA.eigenvectorBasis.orthonormal.ne_zero k
    apply WithLp.ofLp_injective (p := 2)
    rw [h, WithLp.ofLp_zero]
  have hμ : hA.eigenvalues k = 0 ∨ hA.eigenvalues k = c := by
    have h := congrArg (fun M ↦ M *ᵥ ⇑(hA.eigenvectorBasis k)) hAA
    simp only [← mulVec_mulVec, hev, mulVec_smul, Matrix.smul_mulVec, smul_smul] at h
    have h2 : (((hA.eigenvalues k : ℝ) : ℂ) * ((hA.eigenvalues k : ℝ) : ℂ) -
        (c : ℂ) * ((hA.eigenvalues k : ℝ) : ℂ)) • ⇑(hA.eigenvectorBasis k) = 0 := by
      rw [sub_smul, h, sub_self]
    rcases smul_eq_zero.mp h2 with h3 | h3
    · have h4 : (hA.eigenvalues k) * (hA.eigenvalues k - c) = 0 := by
        have : ((hA.eigenvalues k * (hA.eigenvalues k - c) : ℝ) : ℂ) = 0 := by
          push_cast; linear_combination h3
        exact_mod_cast this
      rcases mul_eq_zero.mp h4 with h5 | h5
      · exact Or.inl h5
      · exact Or.inr (by linarith)
    · exact absurd h3 hv0
  apply WithLp.ofLp_injective
  rw [Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_smul, sub_mulVec, one_mulVec, Matrix.smul_mulVec, hev]
  rcases hμ with h | h
  · rw [if_pos (by rw [h]; exact h0), h]; simp
  · rw [if_neg (by rw [h]; exact hc), h, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hc0), one_smul,
      sub_self, zero_smul]

/-! ## Generic `2 × 2` facts -/

theorem projOf_mul_self {c s : ℂ} (h : c ^ 2 + s ^ 2 = 1) : projOf c s * projOf c s = projOf c s := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [projOf, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination c ^ 2 * h
  · linear_combination c * s * h
  · linear_combination c * s * h
  · linear_combination s ^ 2 * h

theorem projOf_isHermitian {c s : ℂ} (hc : (starRingEnd ℂ) c = c) (hs : (starRingEnd ℂ) s = s) (r : ℝ) :
    ((r : ℂ) • projOf c s).IsHermitian := by
  show ((r : ℂ) • projOf c s)ᴴ = (r : ℂ) • projOf c s
  ext i j
  fin_cases i <;> fin_cases j <;> simp [projOf, Matrix.conjTranspose_apply, hc, hs]

theorem det_projOf {c s : ℂ} (h : c ^ 2 + s ^ 2 = 1) (r z : ℂ) :
    (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z - r • projOf c s).det = z * (z - r) := by
  rw [Matrix.det_fin_two]
  simp [projOf, Matrix.algebraMap_eq_diagonal]
  linear_combination (-r * z) * h

theorem projOf_eq (c s : ℂ) : projOf c s =
    c ^ 2 • !![(1 : ℂ), 0; 0, 0] + (c * s) • !![(0 : ℂ), 1; 1, 0] + s ^ 2 • !![(0 : ℂ), 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [projOf]

/-! ## The family `2πΠ` -/

theorem cs_sq (x : ℝ) : ((Real.cos (π * x / 2) : ℝ) : ℂ) ^ 2 + ((Real.sin (π * x / 2) : ℝ) : ℂ) ^ 2 = 1 := by
  exact_mod_cast Real.cos_sq_add_sin_sq (π * x / 2)

theorem aliasedProj_mul_self (x : ℝ) : aliasedProj x * aliasedProj x = aliasedProj x :=
  projOf_mul_self (cs_sq x)

theorem aliasedG_mul_self (x : ℝ) : aliasedG x * aliasedG x = ((2 * π : ℝ) : ℂ) • aliasedG x := by
  rw [aliasedG, smul_mul_smul_comm, aliasedProj_mul_self, smul_smul]

theorem aliasedG_isHermitian (x : ℝ) : (aliasedG x).IsHermitian :=
  projOf_isHermitian (Complex.conj_ofReal _) (Complex.conj_ofReal _) _

theorem evol_aliasedG (x : ℝ) : evol (aliasedG x) 1 = 1 := by
  unfold evol aliasedG
  rw [one_smul, smul_smul, RoundedClocksExt.exp_smul_idem (aliasedProj_mul_self x)]
  have : Complex.exp (-I * ((2 * π : ℝ) : ℂ)) = 1 := by
    rw [show -I * ((2 * π : ℝ) : ℂ) = ((-1 : ℤ) : ℂ) * (2 * π * I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I (-1)
  rw [this, sub_self, zero_smul, add_zero]

/-- A real number `t` is an eigenvalue of `2πΠ(x)` iff `t ∈ {0, 2π}`. -/
theorem ofReal_mem_spectrum_aliasedG (x t : ℝ) :
    (t : ℂ) ∈ spectrum ℂ (aliasedG x) ↔ t * (t - 2 * π) = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, aliasedG, aliasedProj,
    det_projOf (cs_sq x)]
  constructor
  · intro h; exact_mod_cast (show ((t * (t - 2 * π) : ℝ) : ℂ) = 0 by push_cast at h ⊢; exact h)
  · intro h; have : ((t * (t - 2 * π) : ℝ) : ℂ) = 0 := by rw [h]; simp
    push_cast at this ⊢; exact this

theorem contDiff_aliasedG : ContDiff ℝ ∞ aliasedG := by
  have hc : ContDiff ℝ ∞ (fun x : ℝ ↦ ((Real.cos (π * x / 2) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ ↦ π * x / 2)))
  have hs : ContDiff ℝ ∞ (fun x : ℝ ↦ ((Real.sin (π * x / 2) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ ↦ π * x / 2)))
  have he : aliasedG = fun x ↦ ((2 * π : ℝ) : ℂ) • (((Real.cos (π * x / 2) : ℝ) : ℂ) ^ 2 • !![(1 : ℂ), 0; 0, 0] +
      (((Real.cos (π * x / 2) : ℝ) : ℂ) * ((Real.sin (π * x / 2) : ℝ) : ℂ)) • !![(0 : ℂ), 1; 1, 0] +
      ((Real.sin (π * x / 2) : ℝ) : ℂ) ^ 2 • !![(0 : ℂ), 0; 0, 1]) := by
    funext x; rw [aliasedG, aliasedProj, projOf_eq]
  rw [he]
  refine ContDiff.fun_smul contDiff_const (ContDiff.add (ContDiff.add ?_ ?_) ?_)
  · exact (hc.pow 2).fun_smul contDiff_const
  · exact (hc.mul hs).fun_smul contDiff_const
  · exact (hs.pow 2).fun_smul contDiff_const

theorem aliasedProj_zero : aliasedProj 0 = !![(1 : ℂ), 0; 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [aliasedProj, projOf]

theorem aliasedProj_one : aliasedProj 1 = !![(0 : ℂ), 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [aliasedProj, projOf, Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- The band window `(-1, 1)` selects the kernel: the band projector of `2πΠ(x)` is `1 − Π(x)`. -/
theorem bandProj_aliasedG (x : ℝ) :
    spectralWindowProjector false (aliasedG x) (-1) 1 = 1 - aliasedProj x := by
  rw [spectralWindowProjector_false_of_mul_self (aliasedG_isHermitian x) (aliasedG_mul_self x)
    (by norm_num) (fun h ↦ by linarith [h.2, Real.pi_gt_three]), aliasedG, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)), one_smul]

theorem norm_e22 : ‖!![(0 : ℂ), 0; 0, 1]‖ = 1 := by
  set E : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 0; 0, 1]
  have hE : star E * E = E := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  have hne : ‖E‖ ≠ 0 := by
    rw [norm_ne_zero_iff]; intro h
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) h
    simp [E] at this
  have h2 := CStarRing.norm_star_mul_self (x := E)
  rw [hE] at h2
  have : ‖E‖ * (‖E‖ - 1) = 0 := by linear_combination -h2
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hne
  · linarith

end RoundedClocksExt.Paper
