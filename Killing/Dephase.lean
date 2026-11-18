/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import Mathlib

/-!
# Time-independent leakage under a gapped Hamiltonian

If a unit vector `v` has energy `μ = ⟨v, A v⟩` within `m` of the bottom of the spectrum of `A`, and the spectrum
splits into a band `≤ μ + b` and a high part `≥ μ + g`, then the dephasing of `v` under `e^{-iTA}` is at most
`2 m b T² + 8 m / g` (squared Euclidean norm). The high part costs `8m/g` uniformly in `T`. This tightens
[BJM, Theorem 3.1] (Bringewatt–Jarret–Mooney, Proc. R. Soc. A 481:20240193), which gives `2√(hT)`.

The scalar core is `dephase_sum_le`; the matrix statement, `dephase_le`, reduces to it in an eigenbasis.
-/

@[expose] public section

open Matrix Complex

noncomputable section

namespace Killing

/-- The two bounds on a phase: `‖e^{-iTx} − 1‖² ≤ T²x²` and `≤ 4`. -/
theorem norm_exp_sub_one_sq_le (T x : ℝ) :
    ‖Complex.exp (-(T : ℂ) * I * x) - 1‖ ^ 2 ≤ T ^ 2 * x ^ 2 ∧
      ‖Complex.exp (-(T : ℂ) * I * x) - 1‖ ^ 2 ≤ 4 := by
  have h : -(T : ℂ) * I * x = I * ((-(T * x) : ℝ) : ℂ) := by push_cast; ring
  rw [h]
  have h0 := norm_nonneg (Complex.exp (I * ((-(T * x) : ℝ) : ℂ)) - 1)
  constructor
  · have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(T * x))
    rw [Real.norm_eq_abs, abs_neg] at h1
    calc _ ≤ |T * x| ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = _ := by rw [sq_abs]; ring
  · have h2 : ‖Complex.exp (I * ((-(T * x) : ℝ) : ℂ)) - 1‖ ≤ 2 := by
      calc _ ≤ ‖Complex.exp (I * ((-(T * x) : ℝ) : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]; norm_num
    nlinarith

/-- **Scalar leakage bound.** For weights `w ≥ 0` summing to `1`, mean `μ = Σ w_p λ_p` within `m` of the bottom, and
every `λ_p` either `≤ μ + b` or `≥ μ + g`: `Σ_p w_p ‖e^{-iT(λ_p − μ)} − 1‖² ≤ 2 m b T² + 8 m / g`. Tightens
[BJM, Theorem 3.1]. -/
theorem dephase_sum_le {ι : Type*} [Fintype ι] (w lam : ι → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hw1 : ∑ p, w p = 1) {μ m b g : ℝ} (hμ : ∑ p, w p * lam p = μ) (hm : 0 ≤ m) (hg : 0 < g)
    (hmb : m ≤ b) (hlow : ∀ p, μ - m ≤ lam p) (hgap : ∀ p, lam p ≤ μ + b ∨ μ + g ≤ lam p) (T : ℝ) :
    ∑ p, w p * ‖Complex.exp (-(T : ℂ) * I * ((lam p - μ : ℝ) : ℂ)) - 1‖ ^ 2 ≤
      2 * m * b * T ^ 2 + 8 * m / g := by
  have hb : 0 ≤ b := hm.trans hmb
  set K := b * T ^ 2 + 4 / g with hK
  have hpt : ∀ p, ‖Complex.exp (-(T : ℂ) * I * ((lam p - μ : ℝ) : ℂ)) - 1‖ ^ 2 ≤
      K * (lam p - μ + 2 * m) := by
    intro p
    obtain ⟨h1, h2⟩ := norm_exp_sub_one_sq_le T (lam p - μ)
    have hl := hlow p
    have hg4 : 0 ≤ 4 / g * (lam p - μ + 2 * m) := by
      have : 0 ≤ lam p - μ + 2 * m := by linarith
      positivity
    have hT := sq_nonneg T
    rcases hgap p with h | h
    · have hx : |lam p - μ| ≤ b := abs_le.mpr ⟨by linarith, by linarith⟩
      have habs : |lam p - μ| ≤ lam p - μ + 2 * m := abs_le.mpr ⟨by linarith, by linarith⟩
      have h3 : (lam p - μ) ^ 2 ≤ b * (lam p - μ + 2 * m) := by
        rw [← sq_abs, sq]
        exact mul_le_mul hx habs (abs_nonneg _) hb
      have h4 : T ^ 2 * (lam p - μ) ^ 2 ≤ T ^ 2 * (b * (lam p - μ + 2 * m)) :=
        mul_le_mul_of_nonneg_left h3 hT
      rw [hK]
      nlinarith
    · have h3 : 4 ≤ 4 / g * (lam p - μ + 2 * m) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hg]
        nlinarith
      have h4 : 0 ≤ b * T ^ 2 * (lam p - μ + 2 * m) := by
        have : 0 ≤ lam p - μ + 2 * m := by linarith
        positivity
      rw [hK]
      nlinarith
  calc _ ≤ ∑ p, w p * (K * (lam p - μ + 2 * m)) :=
        Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hpt p) (hw p)
    _ = ∑ p, (K * (w p * lam p) + K * (2 * m - μ) * w p) :=
        Finset.sum_congr rfl fun p _ ↦ by ring
    _ = K * μ + K * (2 * m - μ) * 1 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hμ, hw1]
    _ = _ := by rw [hK]; field_simp; ring

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- The squared Euclidean norm as a dot product. -/
theorem star_dotProduct_self (x : n → ℂ) : star x ⬝ᵥ x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
  rw [dotProduct]
  push_cast
  exact Finset.sum_congr rfl fun i _ ↦ Complex.conj_mul' (x i)

/-- An isometry preserves the squared Euclidean norm. -/
theorem sum_norm_sq_mulVec {W : Matrix n n ℂ} (hW : star W * W = 1) (y : n → ℂ) :
    ∑ i, ‖(W *ᵥ y) i‖ ^ 2 = ∑ i, ‖y i‖ ^ 2 := by
  have h : star (W *ᵥ y) ⬝ᵥ (W *ᵥ y) = star y ⬝ᵥ y := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.star_eq_conjTranspose, hW, Matrix.vecMul_one]
  rw [star_dotProduct_self, star_dotProduct_self] at h
  exact_mod_cast h

/-- **Leakage bound.** Let `A` be Hermitian and `v` a unit vector with energy `μ = ⟨v, A v⟩`, every eigenvalue of `A`
at least `μ − m`, and each either `≤ μ + b` or `≥ μ + g`. Then
`‖(e^{-iTA} − e^{-iTμ}) v‖² ≤ 2 m b T² + 8 m / g` (squared Euclidean norm; `e^{-iTA}` is `NormedSpace.exp`).
Tightens [BJM, Theorem 3.1]. -/
theorem dephase_le {A : Matrix n n ℂ} (hA : A.IsHermitian) (v : n → ℂ) (hv : ∑ i, ‖v i‖ ^ 2 = 1)
    {μ m b g : ℝ} (hμ : star v ⬝ᵥ A *ᵥ v = (μ : ℂ)) (hm : 0 ≤ m) (hg : 0 < g) (hmb : m ≤ b)
    (hlow : ∀ p, μ - m ≤ hA.eigenvalues p)
    (hgap : ∀ p, hA.eigenvalues p ≤ μ + b ∨ μ + g ≤ hA.eigenvalues p) (T : ℝ) :
    ∑ i, ‖((NormedSpace.exp ((-(T : ℂ) * I) • A) - Complex.exp (-(T : ℂ) * I * μ) • 1) *ᵥ v) i‖ ^ 2
      ≤ 2 * m * b * T ^ 2 + 8 * m / g := by
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ) with hUdef
  set lam := hA.eigenvalues
  have hU1 : star U * U = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  have hU2 : U * star U = 1 := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
  have hAU : A = U * diagonal (fun p ↦ (lam p : ℂ)) * star U := by
    conv_lhs => rw [hA.spectral_theorem]
    rfl
  set x := star U *ᵥ v with hx
  set c := Complex.exp (-(T : ℂ) * I * μ)
  set z : ℂ := -(T : ℂ) * I
  have hexp : NormedSpace.exp (z • A) = U * diagonal (fun p ↦ Complex.exp (z * lam p)) * star U := by
    let u : (Matrix n n ℂ)ˣ := ⟨U, star U, hU2, hU1⟩
    have h : z • A = (u : Matrix n n ℂ) * (z • diagonal (fun p ↦ (lam p : ℂ))) *
        ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
      rw [hAU]; simp only [mul_smul_comm, smul_mul_assoc]; rfl
    have hd : NormedSpace.exp (z • fun p ↦ (lam p : ℂ)) = fun p ↦ Complex.exp (z * lam p) := by
      funext p
      rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Pi.smul_apply, smul_eq_mul]
    rw [h, Matrix.exp_units_conj, ← Matrix.diagonal_smul, Matrix.exp_diagonal, hd]
    rfl
  have hM : NormedSpace.exp (z • A) - c • 1 =
      U * diagonal (fun p ↦ Complex.exp (z * lam p) - c) * star U := by
    rw [hexp, show (diagonal fun p ↦ Complex.exp (z * lam p) - c) =
        diagonal (fun p ↦ Complex.exp (z * lam p)) - c • 1 by
      rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub],
      mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, hU2]
  have hc : ‖c‖ = 1 := by simp [c, Complex.norm_exp]
  have hterm : ∀ p, ‖(diagonal (fun p ↦ Complex.exp (z * lam p) - c) *ᵥ x) p‖ ^ 2 =
      ‖x p‖ ^ 2 * ‖Complex.exp (-(T : ℂ) * I * ((lam p - μ : ℝ) : ℂ)) - 1‖ ^ 2 := by
    intro p
    have : Complex.exp (z * lam p) - c = c * (Complex.exp (-(T : ℂ) * I * ((lam p - μ : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; simp only [z]; push_cast; ring
    rw [Matrix.mulVec_diagonal, this, norm_mul, norm_mul, hc, one_mul]; ring
  have hw1 : ∑ p, ‖x p‖ ^ 2 = 1 := by
    rw [hx, sum_norm_sq_mulVec (by rw [star_star, hU2]), hv]
  have hμ' : ∑ p, ‖x p‖ ^ 2 * lam p = μ := by
    have h : star v ⬝ᵥ A *ᵥ v = star x ⬝ᵥ (diagonal (fun p ↦ (lam p : ℂ)) *ᵥ x) := by
      rw [hx, hAU, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.star_mulVec, ← Matrix.star_eq_conjTranspose, star_star]
    have h2 : star x ⬝ᵥ (diagonal (fun p ↦ (lam p : ℂ)) *ᵥ x) = ((∑ p, ‖x p‖ ^ 2 * lam p : ℝ) : ℂ) := by
      rw [dotProduct]
      push_cast
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Matrix.mulVec_diagonal, Pi.star_apply, ← Complex.conj_mul']
      simp only [RCLike.star_def]; ring
    exact_mod_cast (h.symm.trans hμ).symm.trans h2 |>.symm
  rw [hM, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sum_norm_sq_mulVec hU1, ← hx]
  simp only [hterm]
  exact dephase_sum_le _ lam (fun p ↦ sq_nonneg _) hw1 hμ' hm hg hmb hlow hgap T

/-- **Leakage bound, norm form.** Under the hypotheses of `dephase_le`,
`‖(e^{-iTA} − e^{-iTμ}) v‖ ≤ |T| √(2mb) + √(8m/g)`. Tightens [BJM, Theorem 3.1], which gives `2√(hT)`. -/
theorem dephase_sqrt_le {A : Matrix n n ℂ} (hA : A.IsHermitian) (v : n → ℂ) (hv : ∑ i, ‖v i‖ ^ 2 = 1)
    {μ m b g : ℝ} (hμ : star v ⬝ᵥ A *ᵥ v = (μ : ℂ)) (hm : 0 ≤ m) (hg : 0 < g) (hmb : m ≤ b)
    (hlow : ∀ p, μ - m ≤ hA.eigenvalues p)
    (hgap : ∀ p, hA.eigenvalues p ≤ μ + b ∨ μ + g ≤ hA.eigenvalues p) (T : ℝ) :
    √(∑ i, ‖((NormedSpace.exp ((-(T : ℂ) * I) • A) - Complex.exp (-(T : ℂ) * I * μ) • 1) *ᵥ v) i‖ ^ 2)
      ≤ |T| * √(2 * m * b) + √(8 * m / g) := by
  have hb : 0 ≤ b := hm.trans hmb
  have h1 : 0 ≤ 2 * m * b := by positivity
  have h2 : 0 ≤ 8 * m / g := by positivity
  refine (Real.sqrt_le_sqrt (dephase_le hA v hv hμ hm hg hmb hlow hgap T)).trans ?_
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have e1 := Real.sq_sqrt h1
  have e2 := Real.sq_sqrt h2
  have e3 := sq_abs T
  have : 0 ≤ |T| * √(2 * m * b) * √(8 * m / g) := by positivity
  nlinarith

end Killing
