/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module

public import UnitaryProducts.Corrector.ExponentialAverage
public import UnitaryProducts.Evolution.Simulation
public import UnitaryProducts.Spectral.SinTheta

/-!
# The adjoint map and the conjugation series

## Declarations

- `adL`
- `adL_add_smul_one`
- `adL_apply`
- `commute_self_evol`
- `conj_eq_tsum`
- `evol_conj_evol_neg`
- `evol_eq_exp`
- `evol_mul_adL_mul_evol`
- `evol_neg_eq_exp`
- `hasDerivAt_evol_conj`
- `hasDerivAt_evol_conj_neg`
- `hasSum_conj`
- `hasSum_exp_smul`
- `hasSum_exp_smul_of_normedAlgebra`
- `integral_conj_smul`
- `integral_ofReal_pow`
- `mulL`
- `mulL_apply`
- `mulR`
- `mulR_apply`
- `norm_I_smul_adL_le`
- `norm_adL_apply_le`
- `norm_sub_smul_one_le_of_eigenvalues`
- `phiSeries_adL_apply`
- `proj_univ`
- `summable_norm_conj_terms`
- `tsum_apply_of_summable`
-/

@[expose] public section

namespace UnitaryProducts.Corrector

section PsiSummable

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A]

end PsiSummable

end UnitaryProducts.Corrector

namespace UnitaryProducts

open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set UnitaryProducts.Corrector

variable {d : ℕ}

local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The adjoint map of `H`, `ad_H E = H E - E H`, as a continuous linear map. -/
noncomputable def adL (H : 𝕄) : 𝕄 →L[ℂ] 𝕄 :=
  ContinuousLinearMap.mul ℂ 𝕄 H - (ContinuousLinearMap.mul ℂ 𝕄).flip H

/-- The adjoint map acts by the commutator, as in the commutator definition before Lemma A.1. -/
theorem adL_apply (H E : 𝕄) : adL H E = H * E - E * H := rfl

-- candidates for the framework
/-- **`ad` kills scalars**: `ad_{H + c} = ad_H`. -/
theorem adL_add_smul_one (H : 𝕄) (c : ℂ) : adL (H + c • 1) = adL H :=
  ContinuousLinearMap.ext fun E ↦ by
    simp only [adL_apply, add_mul, mul_add, smul_one_mul, mul_smul_one, add_sub_add_right_eq_sub]

/-- **The commutator sees only the spread of `H`**: `‖H E - E H‖ ≤ 2 ‖H - c‖ ‖E‖`, because the
scalar `c` commutes with `E`. -/
theorem norm_adL_apply_le (H E : 𝕄) (c : ℂ) : ‖adL H E‖ ≤ 2 * ‖H - c • 1‖ * ‖E‖ := by
  rw [← sub_add_cancel H (c • 1), adL_add_smul_one, sub_add_cancel, adL_apply]
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_mul_le (H - c • 1) E, norm_mul_le E (H - c • 1)]

/-- `‖i·ad_H‖ ≤ 2 ‖H - c‖`. -/
theorem norm_I_smul_adL_le (H : 𝕄) (c : ℂ) : ‖I • adL H‖ ≤ 2 * ‖H - c • 1‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun E ↦ by
    rw [ContinuousLinearMap.smul_apply, norm_smul, Complex.norm_I, one_mul]
    exact norm_adL_apply_le H E c

/-- The projection onto the whole spectrum is the identity. -/
theorem proj_univ (b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) (ev : Fin d → ℝ)
    (x : EuclideanSpace ℂ (Fin d)) : proj b ev Set.univ x = x :=
  ext_basis b fun j ↦ by rw [inner_proj]; simp

/-- **The spectral width bounds the shifted norm.**  A Hermitian `H` with eigenvalues in
`[m, m + w]` is within `w/2` of `(m + w/2)·1`.  (`0 ≤ w` is needed only for `d = 0`, where the
eigenvalue hypothesis is vacuous.) -/
theorem norm_sub_smul_one_le_of_eigenvalues {H : 𝕄} (hH : H.IsHermitian) {m w : ℝ}
    (hw0 : 0 ≤ w) (hev : ∀ i, hH.eigenvalues i ∈ Icc m (m + w)) :
    ‖H - (((m + w / 2 : ℝ)) : ℂ) • 1‖ ≤ w / 2 := by
  refine norm_le_of_apply_le (by linarith) fun x ↦ ?_
  rw [map_sub, map_smul, map_one]
  have hbound := norm_shift_proj_le hH.eigenvectorBasis hH.eigenvalues (m := m + w / 2)
    (c := w / 2) (by linarith) (isDiag_eigenvectorBasis hH) (S := Set.univ)
    (fun i _ ↦ abs_le.mpr ⟨by linarith [(hev i).1], by linarith [(hev i).2]⟩) x
  rwa [proj_univ] at hbound

/-- Left multiplication by `X` on matrices: Mathlib's `ContinuousLinearMap.mul ℂ 𝕄 X`, named. -/
noncomputable def mulL (X : 𝕄) : 𝕄 →L[ℂ] 𝕄 := ContinuousLinearMap.mul ℂ 𝕄 X

/-- Right multiplication by `X` on matrices: Mathlib's `(ContinuousLinearMap.mul ℂ 𝕄).flip X`,
named. -/
noncomputable def mulR (X : 𝕄) : 𝕄 →L[ℂ] 𝕄 := (ContinuousLinearMap.mul ℂ 𝕄).flip X

theorem mulL_apply (X E : 𝕄) : mulL X E = X * E := rfl

theorem mulR_apply (X E : 𝕄) : mulR X E = E * X := rfl

theorem evol_neg_eq_exp (H : 𝕄) (τ : ℝ) : evol H (-τ) = exp ((τ : ℂ) • (I • H)) := by
  rw [evol, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, smul_smul]
  norm_num

theorem evol_eq_exp (H : 𝕄) (τ : ℝ) : evol H τ = exp (-((τ : ℂ) • (I • H))) := by
  rw [evol, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, ← neg_smul, smul_smul]
  norm_num

/-- The exponential series of `z • A`, in any complex Banach algebra. -/
theorem hasSum_exp_smul_of_normedAlgebra {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] (A : 𝔸) (z : ℂ) :
    HasSum (fun n : ℕ ↦ ((Nat.factorial n : ℂ)⁻¹ * z ^ n) • A ^ n) (exp (z • A)) := by
  simpa only [smul_pow, smul_smul] using exp_series_hasSum_exp' (𝕂 := ℂ) (z • A)

theorem hasSum_exp_smul (X : 𝕄) (z : ℂ) :
    HasSum (fun n : ℕ ↦ ((Nat.factorial n : ℂ)⁻¹ * z ^ n) • X ^ n) (exp (z • X)) :=
  hasSum_exp_smul_of_normedAlgebra X z

/-- The terms of the conjugation series are absolutely summable. -/
theorem summable_norm_conj_terms [NeZero d] (H E : 𝕄) (τ : ℝ) :
    Summable (fun n : ℕ ↦ ‖((Nat.factorial n : ℂ)⁻¹ * (τ : ℂ) ^ n) • (((I • adL H) ^ n) E)‖) := by
  refine Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
    ((Real.summable_pow_div_factorial (|τ| * ‖I • adL H‖)).mul_right ‖E‖)
  have hv : ‖((I • adL H) ^ n) E‖ ≤ ‖I • adL H‖ ^ n * ‖E‖ :=
    (((I • adL H) ^ n).le_opNorm E).trans
      (mul_le_mul_of_nonneg_right (norm_pow_le _ n) (norm_nonneg E))
  rw [norm_smul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, Complex.norm_real,
    Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (by rw [mul_pow]; ring)

/-- **The conjugation is the exponential of the adjoint map.**
`e^{iτH} E e^{-iτH} = ∑ τⁿ/n! (i·ad_H)ⁿ E`. With `X = iτH`, `τ • i·ad_H = L_X + R_{-X}` is a sum of
commuting operators, and `L`, `R` carry `exp` to `exp` (`R` through the opposite algebra), so
`exp (τ • i·ad_H) = L_{e^X} R_{e^{-X}}`; evaluate its exponential series at `E`. -/
theorem hasSum_conj [NeZero d] (H E : 𝕄) (τ : ℝ) :
    HasSum (fun n : ℕ ↦ ((Nat.factorial n : ℂ)⁻¹ * (τ : ℂ) ^ n) • (((I • adL H) ^ n) E))
      (evol H (-τ) * E * evol H τ) := by
  let +nondep : NormedAlgebra ℚ 𝕄 := .restrictScalars ℚ ℂ 𝕄
  let +nondep : NormedAlgebra ℚ (𝕄 →L[ℂ] 𝕄) := .restrictScalars ℚ ℂ _
  let L : 𝕄 →+* (𝕄 →L[ℂ] 𝕄) :=
    { toFun := mulL
      map_one' := ContinuousLinearMap.ext fun E ↦ one_mul E
      map_mul' := fun A B ↦ ContinuousLinearMap.ext fun E ↦ mul_assoc A B E
      map_zero' := ContinuousLinearMap.ext fun E ↦ zero_mul E
      map_add' := fun A B ↦ ContinuousLinearMap.ext fun E ↦ add_mul A B E }
  let R : 𝕄ᵐᵒᵖ →+* (𝕄 →L[ℂ] 𝕄) :=
    { toFun := fun A ↦ mulR A.unop
      map_one' := ContinuousLinearMap.ext fun E ↦ mul_one E
      map_mul' := fun A B ↦ ContinuousLinearMap.ext fun E ↦ (mul_assoc E B.unop A.unop).symm
      map_zero' := ContinuousLinearMap.ext fun E ↦ mul_zero E
      map_add' := fun A B ↦ ContinuousLinearMap.ext fun E ↦ mul_add E A.unop B.unop }
  set X : 𝕄 := (τ : ℂ) • (I • H)
  have hsplit : (τ : ℂ) • (I • adL H) = L X + R (MulOpposite.op (-X)) :=
    ContinuousLinearMap.ext fun E ↦ by
      change (τ : ℂ) • (I • (H * E - E * H)) = X * E + E * -X
      simp only [X, smul_mul_assoc, mul_smul_comm, mul_neg]
      module
  have he := exp_add_of_commute (x := L X) (y := R (MulOpposite.op (-X)))
    (ContinuousLinearMap.ext fun E ↦ (mul_assoc X E _).symm)
  rw [← map_exp L (ContinuousLinearMap.mul ℂ 𝕄).continuous,
    ← map_exp R ((ContinuousLinearMap.mul ℂ 𝕄).flip.continuous.comp MulOpposite.continuous_unop),
    exp_op, ← hsplit] at he
  convert (ContinuousLinearMap.apply ℂ 𝕄 E).hasSum
    (hasSum_exp_smul_of_normedAlgebra (I • adL H) (τ : ℂ)) using 1
  rw [ContinuousLinearMap.apply_apply, evol_neg_eq_exp, evol_eq_exp, mul_assoc]
  change (L (exp X) * R (MulOpposite.op (exp (-X)))) E = _
  convert (congrArg (fun T : 𝕄 →L[ℂ] 𝕄 ↦ T E) he).symm using 2

/-- **The conjugation is the exponential of the adjoint map**, as a sum. -/
theorem conj_eq_tsum (H E : 𝕄) (τ : ℝ) :
    evol H (-τ) * E * evol H τ
      = ∑' n : ℕ, ((Nat.factorial n : ℂ)⁻¹ * (τ : ℂ) ^ n) • (((I • adL H) ^ n) E) := by
  cases d with
  | zero => exact Subsingleton.elim _ _
  | succ => exact (hasSum_conj H E τ).tsum_eq.symm

-- candidates for the framework
/-- `Ω` commutes with its own evolution. -/
theorem commute_self_evol (Ω : 𝕄) (u : ℝ) : Commute Ω (evol Ω u) :=
  (((Commute.refl Ω).smul_right (-I)).smul_right u).exp_right

/-- `e^{-iuΩ} e^{iuΩ} = 1`, conjugated: `e^{-iuΩ} (e^{iuΩ} X e^{-iuΩ}) e^{iuΩ} = X`. -/
theorem evol_conj_evol_neg (Ω X : 𝕄) (u : ℝ) :
    evol Ω u * (evol Ω (-u) * X * evol Ω u) * evol Ω (-u) = X := by
  rw [← mul_assoc, ← mul_assoc, ← evol_add, add_neg_cancel, evol_zero, one_mul, mul_assoc,
    ← evol_add, add_neg_cancel, evol_zero, mul_one]

/-- Conjugation by evolutions of `Ω` commutes with `ad_Ω`. -/
theorem evol_mul_adL_mul_evol (Ω X : 𝕄) (u v : ℝ) :
    evol Ω u * adL Ω X * evol Ω v = adL Ω (evol Ω u * X * evol Ω v) := by
  simp only [adL_apply, mul_sub, sub_mul, ← mul_assoc, (commute_self_evol Ω u).eq]
  simp only [mul_assoc, (commute_self_evol Ω v).eq]

/-- **Differentiating the conjugated path** `e^{itΩ} Y(t) e^{-itΩ}` (`evol Ω (-t)` is `e^{itΩ}`):
its derivative is `e^{itΩ} (Y' + i[Ω, Y]) e^{-itΩ}`. -/
theorem hasDerivAt_evol_conj (Ω : 𝕄) {Y : ℝ → 𝕄} {Y' : 𝕄} {t : ℝ} (hY : HasDerivAt Y Y' t) :
    HasDerivAt (fun s ↦ evol Ω (-s) * Y s * evol Ω s)
      (evol Ω (-t) * (Y' + I • adL Ω (Y t)) * evol Ω t) t := by
  have hn : HasDerivAt (fun s : ℝ ↦ evol Ω (-s)) (I • (evol Ω (-t) * Ω)) t := by
    simpa [← (commute_self_evol Ω (-t)).eq, smul_mul_assoc] using
      (hasDerivAt_evol Ω (-t)).scomp t (hasDerivAt_neg t)
  convert (hn.mul hY).mul (hasDerivAt_evol Ω t) using 1
  simp only [Pi.mul_apply, adL_apply, smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_add,
    add_mul, mul_assoc]
  module

/-- The inverse conjugation `e^{-itΩ} Z(t) e^{itΩ}` has derivative
`e^{-itΩ} Z' e^{itΩ} - i[Ω, e^{-itΩ} Z e^{itΩ}]`: `hasDerivAt_evol_conj` at `-Ω`. -/
theorem hasDerivAt_evol_conj_neg (Ω : 𝕄) {Z : ℝ → 𝕄} {Z' : 𝕄} {t : ℝ}
    (hZ : HasDerivAt Z Z' t) :
    HasDerivAt (fun s ↦ evol Ω s * Z s * evol Ω (-s))
      (evol Ω t * Z' * evol Ω (-t) - I • adL Ω (evol Ω t * Z t * evol Ω (-t))) t := by
  have he (u : ℝ) : evol (-Ω) u = evol Ω (-u) := by simp [evol]
  have ha : adL (-Ω) (Z t) = -adL Ω (Z t) := by simp only [adL_apply, neg_mul, mul_neg]; abel
  convert hasDerivAt_evol_conj (-Ω) hZ using 1
  · simp only [he, neg_neg]
  · simp only [he, neg_neg, ha, mul_add, add_mul, smul_neg, mul_neg, neg_mul, mul_smul_comm,
      smul_mul_assoc, evol_mul_adL_mul_evol, sub_eq_add_neg]

/-- The scalar moments of the unit step: `∫₀¹ τ^{n+p} dτ = 1/(n+p+1)`. -/
theorem integral_ofReal_pow (m : ℕ) :
    (∫ τ in (0 : ℝ)..1, (τ : ℂ) ^ m) = ((m : ℂ) + 1)⁻¹ := by
  simp_rw [← Complex.ofReal_pow, intervalIntegral.integral_ofReal, integral_pow]
  norm_num

/-- **The moments of the conjugation.**  `∫₀¹ τ^p e^{iτH} E e^{-iτH} dτ = ∑ (i·ad_H)ⁿ
E/(n!(n+p+1))`. -/
theorem integral_conj_smul [NeZero d] (H E : 𝕄) (p : ℕ) :
    (∫ τ in (0 : ℝ)..1, ((τ : ℂ) ^ p) • (evol H (-τ) * E * evol H τ))
      = ∑' n : ℕ, ((Nat.factorial n : ℂ)⁻¹ * ((n : ℂ) + p + 1)⁻¹) • (((I • adL H) ^ n) E) := by
  set v : ℕ → 𝕄 := fun n ↦ ((I • adL H) ^ n) E with hv
  set F : ℕ → ℝ → 𝕄 := fun n τ ↦ ((Nat.factorial n : ℂ)⁻¹ * (τ : ℂ) ^ (n + p)) • v n with hF
  have hcont : ∀ n, Continuous (F n) := fun n ↦
    ((continuous_const.mul ((Complex.continuous_ofReal).pow _)).smul continuous_const)
  have hInt : ∀ n, MeasureTheory.IntegrableOn (F n) (Ioc (0 : ℝ) 1) := fun n ↦
    (hcont n).integrableOn_Ioc
  have hb : Summable (fun n ↦ (Nat.factorial n : ℝ)⁻¹ * ‖v n‖) :=
    (summable_norm_conj_terms H E 1).congr fun n ↦ by rw [norm_smul]; simp [hv]
  have hptwise (n : ℕ) (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) 1) :
      ‖F n τ‖ ≤ (Nat.factorial n : ℝ)⁻¹ * ‖v n‖ := by
    simp only [hF, norm_smul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ.1]
    gcongr
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hτ.1.le hτ.2)
  have hbnd (n : ℕ) : (∫ τ in Ioc (0 : ℝ) 1, ‖F n τ‖) ≤ (Nat.factorial n : ℝ)⁻¹ * ‖v n‖ := by
    simpa using MeasureTheory.setIntegral_mono_on (hInt n).norm
      (MeasureTheory.integrableOn_const (C := (Nat.factorial n : ℝ)⁻¹ * ‖v n‖) (by simp))
      measurableSet_Ioc (hptwise n)
  have hsummable_int : Summable (fun n ↦ ∫ τ in Ioc (0 : ℝ) 1, ‖F n τ‖) :=
    Summable.of_nonneg_of_le
      (fun n ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _) hbnd hb
  have hHS := MeasureTheory.hasSum_integral_of_summable_integral_norm
    (μ := MeasureTheory.volume.restrict (Ioc (0 : ℝ) 1)) hInt hsummable_int
  -- the pointwise sum
  have hpt (τ : ℝ) : (∑' n, F n τ) = ((τ : ℂ) ^ p) • (evol H (-τ) * E * evol H τ) := by
    rw [← ((hasSum_conj H E τ).const_smul ((τ : ℂ) ^ p)).tsum_eq]
    exact tsum_congr fun n ↦ by simp only [hF, hv, smul_smul, pow_add]; ring_nf
  have hterm (n : ℕ) : (∫ τ in Ioc (0 : ℝ) 1, F n τ)
      = ((Nat.factorial n : ℂ)⁻¹ * ((n : ℂ) + p + 1)⁻¹) • v n := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    simp only [hF, intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul,
      integral_ofReal_pow]
    congr 2; push_cast; ring
  rw [intervalIntegral.integral_of_le zero_le_one, ← tsum_congr hterm, hHS.tsum_eq]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ (hpt τ).symm

/-- Evaluating a convergent series of operators term by term. -/
theorem tsum_apply_of_summable {T : ℕ → 𝕄 →L[ℂ] 𝕄} (hT : Summable T) (E : 𝕄) :
    (∑' n, T n) E = ∑' n, (T n) E := by
  simpa using (ContinuousLinearMap.apply ℂ 𝕄 E).map_tsum hT

/-- **The averaging operator is the series `Φ`.**  `Φ(i·ad_H) E = ∫₀¹ e^{iτH} E e^{-iτH} dτ`. -/
theorem phiSeries_adL_apply [NeZero d] (H E : 𝕄) :
    phiSeries (I • adL H) E = ∫ τ in (0 : ℝ)..1, evol H (-τ) * E * evol H τ := by
  have hsum : Summable (fun n : ℕ ↦ ((Nat.factorial (n + 1) : ℂ)⁻¹) • (I • adL H) ^ n) :=
    (summable_norm_phiSeries_term (I • adL H)).of_norm
  have hkey := integral_conj_smul H E 0
  simp only [pow_zero, one_smul, Nat.cast_zero, add_zero] at hkey
  rw [phiSeries, tsum_apply_of_summable hsum, hkey]
  refine tsum_congr fun n ↦ ?_
  simp only [ContinuousLinearMap.smul_apply, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, mul_inv]
  ring_nf

end UnitaryProducts
