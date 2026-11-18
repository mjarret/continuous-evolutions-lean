/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import Killing.Implicit

/-!
# The cluster adiabatic theorem

From the smooth Riccati frame `X(t)` (`riccati_branch`):

* `E = P + X` is an (oblique) idempotent with `A E = E A E`; `M = E + E⋆ − 1` is invertible
  (`M² = 1 + N⋆N`, `N = E − E⋆`) and `Π = E M⁻¹` is the orthogonal projection onto `ran (P + X)`, commuting with
  `A` (`proj_*`).
* `Π` is smooth; Kato's generator `T A + i [Π̇, Π]` is Hermitian and its evolution `U_K` carries `ran Π(a)` to
  `ran Π(b)`.
* The adiabatic corrector `Y` solves `[A, Y] = i [Π̇, Π]`; it is built in graph coordinates,
  `Y₁ = (Q − X⋆) Z P Π`, `Y = Y₁ − Y₁⋆`, with `Z` the smooth solution of the Sylvester equation between
  `H' = Q A (Q − X⋆)` and `H = P A P + P A X` (separated by `δ − 2γ‖X‖`).
* `cluster_adiabatic`: `‖U(b) v − U_K(b) v‖ ≤ (‖Y(a)‖ + ‖Y(b)‖ + ∫ ‖Ẏ + Y [Π̇, Π]‖) / T`, no term growing with `T`.
-/

@[expose] public section

open Matrix Complex Filter Topology

noncomputable section

namespace Killing

open scoped Matrix.Norms.L2Operator
open Set MeasureTheory UnitaryProducts.Paper

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem graph_idem {P X : 𝕄} (hPP : P * P = P) (hPX : P * X = 0) (hXP : X * P = X) :
    (P + X) * (P + X) = P + X := by
  have hXX : X * X = 0 := by
    calc X * X = (X * P) * X := by rw [hXP]
      _ = 0 := by rw [Matrix.mul_assoc, hPX, Matrix.mul_zero]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hPP, hPX, hXP, hXX]; abel

theorem star_idem {E : 𝕄} (hE : E * E = E) : star E * star E = star E := by
  rw [← Matrix.star_mul, hE]

theorem en_eq_zero {u : Fin d → ℂ} (h : en u = 0) : u = 0 := by
  have h2 : ∑ i, ‖u i‖ ^ 2 = 0 := by rw [← en_sq, h]; ring
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg ‖u j‖)).mp h2 i (Finset.mem_univ _)
  simpa using this

theorem idem_M_sq {E : 𝕄} (hE : E * E = E) :
    (E + star E - 1) * (E + star E - 1) = 1 + star (E - star E) * (E - star E) := by
  have hE' := star_idem hE
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    star_sub, star_star, hE, hE']
  abel

theorem idem_M_isUnit {E : 𝕄} (hE : E * E = E) : IsUnit (E + star E - 1) := by
  set M := E + star E - 1
  set N := E - star E
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro v w hvw
  set u := v - w
  have hu : M *ᵥ u = 0 := by simp only [u, Matrix.mulVec_sub, hvw, sub_self]
  have h1 : (M * M) *ᵥ u = 0 := by rw [← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero]
  rw [idem_M_sq hE, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at h1
  have h2 : star u ⬝ᵥ (u + star N *ᵥ (N *ᵥ u)) = 0 := by rw [h1, dotProduct_zero]
  rw [dotProduct_add, ← star_mulVec_dotProduct] at h2
  have h3 : en u ^ 2 + en (N *ᵥ u) ^ 2 = 0 := by
    rw [en_sq_re, en_sq_re, ← Complex.add_re, h2, Complex.zero_re]
  have h4 : en u = 0 := by nlinarith [sq_nonneg (en u), sq_nonneg (en (N *ᵥ u)), en_nonneg u]
  exact sub_eq_zero.mp (en_eq_zero h4)

/-- The orthogonal projection onto `ran E`: `Π = E (E + E⋆ − 1)⁻¹`. -/
def proj (E : 𝕄) : 𝕄 := E * Ring.inverse (E + star E - 1)

theorem proj_aux {E : 𝕄} (hE : E * E = E) :
    E * Ring.inverse (E + star E - 1) = Ring.inverse (E + star E - 1) * star E ∧
    Ring.inverse (E + star E - 1) * E = star E * Ring.inverse (E + star E - 1) ∧
    E * (E + star E - 1) = E * star E := by
  have hE' := star_idem hE
  set M := E + star E - 1
  set Mi := Ring.inverse M
  have hU := idem_M_isUnit hE
  have hMMi : M * Mi = 1 := Ring.mul_inverse_cancel M hU
  have hMiM : Mi * M = 1 := Ring.inverse_mul_cancel M hU
  have r1 : E * M = M * star E := by
    simp only [M, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      hE, hE']; abel
  have r2 : M * E = star E * M := by
    simp only [M, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      hE, hE']; abel
  have r3 : E * M = E * star E := by
    simp only [M, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, hE]; abel
  refine ⟨?_, ?_, r3⟩
  · calc E * Mi = Mi * (M * E) * Mi := by rw [← Matrix.mul_assoc, hMiM, Matrix.one_mul]
      _ = Mi * star E := by rw [r2, Matrix.mul_assoc, Matrix.mul_assoc, hMMi, Matrix.mul_one]
  · calc Mi * E = Mi * (E * M) * Mi := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hMMi, Matrix.mul_one]
      _ = star E * Mi := by rw [r1, ← Matrix.mul_assoc, hMiM, Matrix.one_mul]

theorem proj_herm {E : 𝕄} (hE : E * E = E) : star (proj E) = proj E := by
  have hU := idem_M_isUnit hE
  have hMMi : (E + star E - 1) * Ring.inverse (E + star E - 1) = 1 := Ring.mul_inverse_cancel _ hU
  have hMs : star (E + star E - 1) = E + star E - 1 := by
    simp only [star_sub, star_add, star_star, star_one]; abel
  have h1 : star (Ring.inverse (E + star E - 1)) * (E + star E - 1) = 1 := by
    rw [show star (Ring.inverse (E + star E - 1)) * (E + star E - 1) =
      star (Ring.inverse (E + star E - 1)) * star (E + star E - 1) by rw [hMs], ← Matrix.star_mul, hMMi, star_one]
  have hMis : star (Ring.inverse (E + star E - 1)) = Ring.inverse (E + star E - 1) := by
    calc star (Ring.inverse (E + star E - 1))
        = star (Ring.inverse (E + star E - 1)) * ((E + star E - 1) * Ring.inverse (E + star E - 1)) := by
          rw [hMMi, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  unfold proj
  rw [Matrix.star_mul, hMis, (proj_aux hE).1]

theorem proj_mul_self_E {E : 𝕄} (hE : E * E = E) : proj E * E = E := by
  obtain ⟨-, h2, h3⟩ := proj_aux hE
  have hU := idem_M_isUnit hE
  have hMMi : (E + star E - 1) * Ring.inverse (E + star E - 1) = 1 := Ring.mul_inverse_cancel _ hU
  unfold proj
  rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc, ← h3, Matrix.mul_assoc, hMMi, Matrix.mul_one]

theorem proj_idem {E : 𝕄} (hE : E * E = E) : proj E * proj E = proj E := by
  show proj E * (E * Ring.inverse (E + star E - 1)) = proj E
  rw [← Matrix.mul_assoc, proj_mul_self_E hE]; rfl

theorem E_mul_proj {E : 𝕄} (hE : E * E = E) : E * proj E = proj E := by
  show E * (E * Ring.inverse (E + star E - 1)) = proj E
  rw [← Matrix.mul_assoc, hE]; rfl

theorem proj_comm {E A : 𝕄} (hE : E * E = E) (hA : star A = A) (hAE : A * E = E * A * E) : A * proj E = proj E * A := by
  have h1 : A * proj E = E * A * proj E := by
    show A * (E * _) = E * A * (E * _)
    rw [← Matrix.mul_assoc, hAE, Matrix.mul_assoc (E * A) E]
  have h2 : A * proj E = proj E * A * proj E := by
    calc A * proj E = E * A * proj E := h1
      _ = proj E * E * A * proj E := by rw [proj_mul_self_E hE]
      _ = proj E * (E * A * proj E) := by simp only [Matrix.mul_assoc]
      _ = proj E * A * proj E := by rw [← h1, Matrix.mul_assoc]
  have h3 : proj E * A = proj E * A * proj E := by
    have := congrArg star h2
    rw [Matrix.star_mul, proj_herm hE, hA, Matrix.star_mul, Matrix.star_mul, proj_herm hE, hA] at this
    exact this.trans (Matrix.mul_assoc _ _ _).symm
  rw [h2, ← h3]

theorem one_sub_star_proj {E : 𝕄} (hE : E * E = E) : star E * (1 - proj E) = 0 := by
  have h := congrArg star (show (1 - proj E) * E = (0 : 𝕄) by rw [Matrix.sub_mul, Matrix.one_mul,
    proj_mul_self_E hE, sub_self])
  rwa [Matrix.star_mul, star_sub, star_one, proj_herm hE, star_zero] at h

/-- Block facts for the graph frame: `(1 − P) X P = X` gives `(1 − P) X = X`, `X P = X`, `P X = 0`. -/
theorem graph_blk {P X : 𝕄} (hPP : P * P = P) (hXb : (1 - P) * X * P = X) :
    (1 - P) * X = X ∧ X * P = X ∧ P * X = 0 := by
  have hQQ := one_sub_idem hPP
  have h1 : (1 - P) * X = X := by rw [← hXb]; simp only [Matrix.mul_assoc, absorb_r hQQ]
  have h2 : X * P = X := by rw [← hXb]; simp only [Matrix.mul_assoc, hPP]
  refine ⟨h1, h2, ?_⟩
  rw [← h1, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self, Matrix.zero_mul]

/-- With the Riccati solution, `A E = E A E` for `E = P + X`. -/
theorem graph_inv {A P X : 𝕄} (hPP : P * P = P) (hXb : (1 - P) * X * P = X) (hR : ric A P (1 - P) X = 0) :
    A * (P + X) = (P + X) * A * (P + X) := by
  obtain ⟨-, hXP, -⟩ := graph_blk hPP hXb
  rw [riccati_invariant A P X hPP hXP hR]
  have e : (P + X) * P = P + X := by rw [Matrix.add_mul, hPP, hXP]
  calc (P + X) * (P * A * P + P * A * X) = (P + X) * P * (A * (P + X)) := by
        simp only [Matrix.mul_add, Matrix.mul_assoc]
    _ = (P + X) * A * (P + X) := by rw [e, Matrix.mul_assoc]

theorem contDiff_proj {n : WithTop ℕ∞} {E : ℝ → 𝕄} (hE : ContDiff ℝ n E) (hEi : ∀ t, E t * E t = E t) :
    ContDiff ℝ n (fun t ↦ proj (E t)) := by
  have hEs : ContDiff ℝ n (fun t ↦ star (E t)) := (starL' ℝ (A := 𝕄)).contDiff.comp hE
  have hM : ContDiff ℝ n (fun t ↦ E t + star (E t) - 1) := (hE.add hEs).sub contDiff_const
  have hinv : ContDiff ℝ n (fun t ↦ Ring.inverse (E t + star (E t) - 1)) := by
    rw [contDiff_iff_contDiffAt]
    intro t
    have hU := idem_M_isUnit (hEi t)
    have h := contDiffAt_ringInverse ℝ (n := n) hU.unit
    rw [IsUnit.unit_spec] at h
    exact h.comp t hM.contDiffAt
  exact hE.mul hinv

/-- Derivative facts for a smooth family of orthogonal projections. -/
theorem proj_deriv {Pi : ℝ → 𝕄} (hPi : ContDiff ℝ 2 Pi) (hh : ∀ t, star (Pi t) = Pi t)
    (hi : ∀ t, Pi t * Pi t = Pi t) (t : ℝ) :
    star (deriv Pi t) = deriv Pi t ∧ deriv Pi t = deriv Pi t * Pi t + Pi t * deriv Pi t ∧
      Pi t * deriv Pi t * Pi t = 0 := by
  have hd : HasDerivAt Pi (deriv Pi t) t := ((hPi.differentiable (by norm_num)) t).hasDerivAt
  have hs : HasDerivAt Pi (star (deriv Pi t)) t := by
    have := hd.star
    rwa [show (fun s ↦ star (Pi s)) = Pi from funext hh] at this
  have hm : HasDerivAt Pi (deriv Pi t * Pi t + Pi t * deriv Pi t) t := by
    have := hd.mul hd
    rwa [show Pi * Pi = Pi from funext hi] at this
  have h2 := hd.unique hm
  refine ⟨hs.unique hd, h2, ?_⟩
  have e : Pi t * deriv Pi t * Pi t = Pi t * deriv Pi t * Pi t + Pi t * deriv Pi t * Pi t := by
    conv_lhs => rw [h2]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hi t, absorb_r (hi t)]
  simpa using e

/-- Kato's generator `T A + i [Π̇, Π]`. -/
def katoGen (T : ℝ) (A Pi : ℝ → 𝕄) (t : ℝ) : 𝕄 :=
  (T : ℂ) • A t + I • (deriv Pi t * Pi t - Pi t * deriv Pi t)

theorem katoGen_herm {T : ℝ} {A Pi : ℝ → 𝕄} (hA : ∀ t, star (A t) = A t) (hPi : ContDiff ℝ 2 Pi)
    (hh : ∀ t, star (Pi t) = Pi t) (hi : ∀ t, Pi t * Pi t = Pi t) (t : ℝ) :
    star (katoGen T A Pi t) = katoGen T A Pi t := by
  have hd := (proj_deriv hPi hh hi t).1
  unfold katoGen
  rw [star_add, star_smul, star_smul, hA, star_sub, Matrix.star_mul, Matrix.star_mul, hd, hh,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]

/-- `i [G, Π] + Π̇ = 0` for Kato's generator. -/
theorem katoGen_comm {T : ℝ} {A Pi : ℝ → 𝕄} (hAc : ∀ t, A t * Pi t = Pi t * A t) (hPi : ContDiff ℝ 2 Pi)
    (hh : ∀ t, star (Pi t) = Pi t) (hi : ∀ t, Pi t * Pi t = Pi t) (t : ℝ) :
    I • (katoGen T A Pi t * Pi t - Pi t * katoGen T A Pi t) + deriv Pi t = 0 := by
  obtain ⟨-, h2, h3⟩ := proj_deriv hPi hh hi t
  have hC : (deriv Pi t * Pi t - Pi t * deriv Pi t) * Pi t - Pi t * (deriv Pi t * Pi t - Pi t * deriv Pi t) =
      deriv Pi t := by
    have e1 : deriv Pi t * Pi t * Pi t = deriv Pi t * Pi t := by rw [Matrix.mul_assoc, hi]
    have e2 : Pi t * (Pi t * deriv Pi t) = Pi t * deriv Pi t := by rw [← Matrix.mul_assoc, hi]
    rw [Matrix.sub_mul, Matrix.mul_sub, e1, e2, ← Matrix.mul_assoc, h3, sub_zero, zero_sub, sub_neg_eq_add]
    exact h2.symm
  unfold katoGen
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, hAc t]
  rw [show (T : ℂ) • (Pi t * A t) + I • ((deriv Pi t * Pi t - Pi t * deriv Pi t) * Pi t) -
      ((T : ℂ) • (Pi t * A t) + I • (Pi t * (deriv Pi t * Pi t - Pi t * deriv Pi t))) =
      I • ((deriv Pi t * Pi t - Pi t * deriv Pi t) * Pi t - Pi t * (deriv Pi t * Pi t - Pi t * deriv Pi t)) by
    rw [smul_sub]; abel, hC, smul_smul, I_mul_I, neg_one_smul, neg_add_cancel]

theorem en_unit {v : Fin d → ℂ} (hv : star v ⬝ᵥ v = 1) : en v = 1 := by
  have h := en_sq_re v
  rw [hv, Complex.one_re] at h
  nlinarith [en_nonneg v, sq_nonneg (en v - 1)]

theorem matrix_eq_zero_of_mulVec {M : 𝕄} (h : ∀ w, M *ᵥ w = 0) : M = 0 := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using this

/-- **Kato's evolution carries `ran Π(a)` to `ran Π(b)`.** -/
theorem kato_evolution {a b : ℝ} (hab : a ≤ b) {T : ℝ} {A Pi : ℝ → 𝕄} (hAc : Continuous A)
    (hA : ∀ t, star (A t) = A t) (hcomm : ∀ t, A t * Pi t = Pi t * A t) (hPi : ContDiff ℝ 2 Pi)
    (hh : ∀ t, star (Pi t) = Pi t) (hi : ∀ t, Pi t * Pi t = Pi t) :
    ∃ UK : ℝ → 𝕄, IsEvolution (katoGen T A Pi) UK a b ∧ UK b * Pi a = Pi b * UK b := by
  have hPic : Continuous Pi := hPi.continuous
  have hdc : Continuous (deriv Pi) := hPi.continuous_deriv (by norm_num)
  have hGc : Continuous (katoGen T A Pi) := by
    unfold katoGen; fun_prop
  have hGr : IsRegulated (katoGen T A Pi) a b :=
    UnitaryProducts.Prose.regulated_of_continuousOn hGc.continuousOn
  have hGh : ∀ t ∈ Icc a b, (katoGen T A Pi t).IsHermitian := fun t _ ↦ by
    rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose]; exact katoGen_herm hA hPi hh hi t
  obtain ⟨UK, hUK, -⟩ := exists_unique_evolution_interval _ a b hab hGh hGr
  refine ⟨UK, hUK, ?_⟩
  obtain ⟨S, hS, hSd⟩ := hUK.2.2.2
  set Yd : ℝ → 𝕄 := fun t ↦ deriv Pi t * UK t + Pi t * (-I • (katoGen T A Pi t * UK t))
  have hYc : ContinuousOn (fun t ↦ Pi t * UK t) (Icc a b) := hPic.continuousOn.mul hUK.1
  have hYd : ∀ t ∈ Ioo a b, t ∉ S → HasDerivAt (fun t ↦ Pi t * UK t) (Yd t) t := fun t ht hn ↦ by
    have hu := (hSd t (Ioo_subset_Icc_self ht) hn).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    exact (((hPi.differentiable (by norm_num)) t).hasDerivAt).mul hu
  have hYdc : ContinuousOn Yd (Icc a b) :=
    (hdc.continuousOn.mul hUK.1).add (hPic.continuousOn.mul (((hGc.continuousOn.mul hUK.1)).const_smul _))
  have hid := fun w ↦ propagator_trial hab hGr hUK hYc hS hYd (hYdc.intervalIntegrable_of_Icc hab) w
  have h0 : ∀ t, star (UK t) * (I • (katoGen T A Pi t * (Pi t * UK t)) + Yd t) = 0 := fun t ↦ by
    have e : I • (katoGen T A Pi t * (Pi t * UK t)) + Yd t =
        (I • (katoGen T A Pi t * Pi t - Pi t * katoGen T A Pi t) + deriv Pi t) * UK t := by
      simp only [Yd, Matrix.add_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_assoc,
        smul_sub]
      module
    rw [e, katoGen_comm hcomm hPi hh hi t, Matrix.zero_mul, Matrix.mul_zero]
  simp only [h0, intervalIntegral.integral_zero, Matrix.zero_mulVec] at hid
  have hUa : UK a = 1 := hUK.2.1
  rw [hUa, Matrix.mul_one] at hid
  exact sub_eq_zero.mp (matrix_eq_zero_of_mulVec fun w ↦ en_eq_zero (by rw [hid w]; simp [en]))

set_option maxHeartbeats 800000 in
/-- **Kato's adiabatic theorem with an explicit corrector.** If `[A, Y] = i [Π̇, Π]`, the true evolution and Kato's
evolution differ by `(‖Y(a)‖ + ‖Y(b)‖ + ∫ ‖Ẏ + Y [Π̇, Π]‖) / T`. -/
theorem kato_compare {a b : ℝ} (hab : a ≤ b) {T : ℝ} (hT : 0 < T) {A Pi Y U UK : ℝ → 𝕄}
    (hAc : Continuous A) (hPi : ContDiff ℝ 2 Pi) (hY : ContDiff ℝ 1 Y)
    (hU : IsEvolution (fun t ↦ (T : ℂ) • A t) U a b) (hUK : IsEvolution (katoGen T A Pi) UK a b)
    (hcomm : ∀ t, A t * Y t - Y t * A t = I • (deriv Pi t * Pi t - Pi t * deriv Pi t))
    {v : Fin d → ℂ} (hv : star v ⬝ᵥ v = 1) :
    en (U b *ᵥ v - UK b *ᵥ v) ≤
      (‖Y a‖ + ‖Y b‖ + ∫ t in a..b, ‖deriv Y t + Y t * (deriv Pi t * Pi t - Pi t * deriv Pi t)‖) / T := by
  have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have hen_inv : ∀ x : Fin d → ℂ, en ((T : ℂ)⁻¹ • x) = en x / T := fun x ↦ by
    have := norm_smul ((T : ℂ)⁻¹) (WithLp.toLp 2 x : EuclideanSpace ℂ (Fin d))
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hT.le] at this
    show _ = _; rw [div_eq_inv_mul]; exact this
  have hv1 := en_unit hv
  have hPic : Continuous Pi := hPi.continuous
  have hdc : Continuous (deriv Pi) := hPi.continuous_deriv (by norm_num)
  have hYc : Continuous Y := hY.continuous
  have hYdc : Continuous (deriv Y) := hY.continuous_deriv le_rfl
  have hGc : Continuous (katoGen T A Pi) := by unfold katoGen; fun_prop
  set C : ℝ → 𝕄 := fun t ↦ deriv Pi t * Pi t - Pi t * deriv Pi t
  set W : ℝ → 𝕄 := fun t ↦ deriv Y t + Y t * C t
  have hWc : Continuous W := hYdc.add (hYc.mul ((hdc.mul hPic).sub (hPic.mul hdc)))
  have hKc : Continuous (fun t ↦ (T : ℂ) • A t) := hAc.const_smul _
  have hKr : IsRegulated (fun t ↦ (T : ℂ) • A t) a b :=
    UnitaryProducts.Prose.regulated_of_continuousOn hKc.continuousOn
  obtain ⟨S, hS, hSd⟩ := hUK.2.2.2
  set Ytr : ℝ → 𝕄 := fun t ↦ (1 + (T : ℂ)⁻¹ • Y t) * UK t
  set Yd : ℝ → 𝕄 := fun t ↦
    ((T : ℂ)⁻¹ • deriv Y t) * UK t + (1 + (T : ℂ)⁻¹ • Y t) * (-I • (katoGen T A Pi t * UK t))
  have hYtrc : ContinuousOn Ytr (Icc a b) :=
    ((continuous_const.add (hYc.const_smul _)).continuousOn).mul hUK.1
  have hYtrd : ∀ t ∈ Ioo a b, t ∉ S → HasDerivAt Ytr (Yd t) t := fun t ht hn ↦ by
    have hu := (hSd t (Ioo_subset_Icc_self ht) hn).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hy : HasDerivAt (fun s ↦ 1 + (T : ℂ)⁻¹ • Y s) ((T : ℂ)⁻¹ • deriv Y t) t :=
      ((((hY.differentiable one_ne_zero) t).hasDerivAt).fun_const_smul _).const_add 1
    exact hy.mul hu
  have hYdC : ContinuousOn Yd (Icc a b) := (((hYdc.const_smul _).continuousOn).mul hUK.1).add
      (((continuous_const.add (hYc.const_smul _)).continuousOn).mul ((hGc.continuousOn.mul hUK.1).const_smul _))
  have hid := propagator_trial hab hKr hU hYtrc hS hYtrd (hYdC.intervalIntegrable_of_Icc hab) v
  have hint : ∀ t, I • (((T : ℂ) • A t) * Ytr t) + Yd t = (T : ℂ)⁻¹ • (W t * UK t) := fun t ↦ by
    have hTT : (T : ℂ) * (T : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hT0
    have hc' : I • (A t * Y t - Y t * A t) + C t = 0 := by
      rw [hcomm t]; simp only [C, smul_smul, I_mul_I, neg_one_smul, neg_add_cancel]
    have hz := congrArg (· * UK t) hc'
    simp only [C, Matrix.add_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_assoc, Matrix.zero_mul, smul_sub,
      Matrix.mul_sub] at hz
    simp only [Ytr, Yd, W, C, katoGen, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_assoc, smul_add, Matrix.sub_mul, Matrix.mul_sub, smul_sub]
    linear_combination (norm := module) hz + hTT • (I • (A t * (Y t * UK t)) - I • (Y t * (A t * UK t))) +
      I_mul_I • (-((deriv Pi t * (Pi t * UK t) - Pi t * (deriv Pi t * UK t)) + (T : ℂ)⁻¹ •
        (Y t * (deriv Pi t * (Pi t * UK t)) - Y t * (Pi t * (deriv Pi t * UK t)))))
  simp only [hint] at hid
  have hUc : ContinuousOn (fun t ↦ star (U t)) (Icc a b) := hU.1.star
  have hMi : IntervalIntegrable (fun t ↦ star (U t) * ((T : ℂ)⁻¹ • (W t * UK t))) volume a b :=
    (hUc.mul (((hWc.continuousOn.mul hUK.1)).const_smul _)).intervalIntegrable_of_Icc hab
  have h1 := en_integral_le hab hMi v
  have hpt : ∀ t ∈ Icc a b, en ((star (U t) * ((T : ℂ)⁻¹ • (W t * UK t))) *ᵥ v) ≤ ‖W t‖ / T := by
    intro t ht
    have hUu : star (star (U t)) * star (U t) = 1 := by
      rw [star_star]; exact mul_eq_one_comm.mp (hU.2.2.1 t ht)
    have hKu : star (UK t) * UK t = 1 := hUK.2.2.1 t ht
    rw [← Matrix.mulVec_mulVec, en_unitary hUu, Matrix.smul_mulVec, hen_inv, ← Matrix.mulVec_mulVec]
    have := en_mulVec_le (W t) (UK t *ᵥ v)
    rw [en_unitary hKu, hv1, mul_one] at this
    exact div_le_div_of_nonneg_right this hT.le
  have hc1 : ContinuousOn (fun t ↦ en ((star (U t) * ((T : ℂ)⁻¹ • (W t * UK t))) *ᵥ v)) (Icc a b) :=
    (continuous_norm.comp (PiLp.continuous_toLp 2 fun _ ↦ ℂ)).comp_continuousOn
      ((continuous_fst.matrix_mulVec continuous_snd).comp_continuousOn
        ((hUc.mul (((hWc.continuousOn.mul hUK.1)).const_smul _)).prodMk continuousOn_const))
  have h2 := intervalIntegral.integral_mono_on hab (hc1.intervalIntegrable_of_Icc (μ := volume) hab)
    ((hWc.norm.div_const T).intervalIntegrable (μ := volume) a b) hpt
  rw [intervalIntegral.integral_div] at h2
  -- assemble
  have hUa : UK a = 1 := hUK.2.1
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have e : U b *ᵥ v - UK b *ᵥ v = (U b * Ytr a - Ytr b) *ᵥ v - (T : ℂ)⁻¹ • (U b *ᵥ (Y a *ᵥ v)) +
      (T : ℂ)⁻¹ • (Y b *ᵥ (UK b *ᵥ v)) := by
    simp only [Ytr, hUa, Matrix.mul_one, Matrix.sub_mulVec, Matrix.mul_add, Matrix.add_mul, Matrix.add_mulVec,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, Matrix.one_mul, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    abel
  have hUbu : star (U b) * U b = 1 := hU.2.2.1 b hb
  have hUKbu : star (UK b) * UK b = 1 := hUK.2.2.1 b hb
  have e2 : en ((T : ℂ)⁻¹ • (U b *ᵥ (Y a *ᵥ v))) ≤ ‖Y a‖ / T := by
    rw [hen_inv, en_unitary hUbu]
    have := en_mulVec_le (Y a) v
    rw [hv1, mul_one] at this
    exact div_le_div_of_nonneg_right this hT.le
  have e3 : en ((T : ℂ)⁻¹ • (Y b *ᵥ (UK b *ᵥ v))) ≤ ‖Y b‖ / T := by
    rw [hen_inv]
    have := en_mulVec_le (Y b) (UK b *ᵥ v)
    rw [en_unitary hUKbu, hv1, mul_one] at this
    exact div_le_div_of_nonneg_right this hT.le
  rw [e]
  refine (en_add_le _ _).trans ?_
  have e4 := en_add_le ((U b * Ytr a - Ytr b) *ᵥ v) (-((T : ℂ)⁻¹ • (U b *ᵥ (Y a *ᵥ v))))
  rw [en_neg, ← sub_eq_add_neg] at e4
  have h3 : en ((U b * Ytr a - Ytr b) *ᵥ v) ≤ (∫ t in a..b, ‖W t‖) / T := by
    rw [hid]; exact h1.trans h2
  rw [add_div, add_div]
  linarith

/-! ### The corrector in graph coordinates -/

theorem blk_affine_iff {P Q Z : 𝕄} (F : 𝕄 → 𝕄) (hQQ : Q * Q = Q) (hPP : P * P = P)
    (hF : ∀ W, Q * W = W → W * P = W → Q * F W * P = F W) :
    Q * F (Q * Z * P) * P + (Z - Q * Z * P) = 0 ↔ Q * Z * P = Z ∧ F Z = 0 := by
  have hb1 : Q * (Q * Z * P) = Q * Z * P := by simp only [Matrix.mul_assoc, absorb_r hQQ]
  have hb2 : Q * Z * P * P = Q * Z * P := by simp only [Matrix.mul_assoc, hPP]
  constructor
  · intro h
    have hS : Q * (Q * F (Q * Z * P) * P + (Z - Q * Z * P)) * P = Q * F (Q * Z * P) * P := by
      rw [Matrix.mul_add, Matrix.add_mul, sand_blk hQQ hPP, Matrix.mul_sub, Matrix.sub_mul, sand_blk hQQ hPP,
        sub_self, add_zero]
    rw [h, Matrix.mul_zero, Matrix.zero_mul] at hS
    rw [← hS, zero_add, sub_eq_zero] at h
    refine ⟨h.symm, ?_⟩
    rw [hF _ hb1 hb2, ← h] at hS
    exact hS.symm
  · rintro ⟨hb, hr⟩
    have hQZ : Q * Z = Z := by rw [← hb]; simp only [Matrix.mul_assoc, absorb_r hQQ]
    have hZP : Z * P = Z := by rw [← hb]; simp only [Matrix.mul_assoc, hPP]
    rw [hb, hF Z hQZ hZP, hr, sub_self, add_zero]

/-- `V^⊥ = ran (Q − X⋆)` is invariant: `A (Q − X⋆) = (Q − X⋆) (Q A (Q − X⋆))`. -/
theorem perp_inv {A P X : 𝕄} (hA : star A = A) (hPh : star P = P) (hPP : P * P = P)
    (hXb : (1 - P) * X * P = X) (hR : ric A P (1 - P) X = 0) :
    A * ((1 - P) - star X) = ((1 - P) - star X) * ((1 - P) * A * ((1 - P) - star X)) := by
  obtain ⟨hQX, -, -⟩ := graph_blk hPP hXb
  have hinv := congrArg star (graph_inv hPP hXb hR)
  simp only [Matrix.star_mul, star_add, hA, hPh] at hinv
  -- hinv : (P + X⋆) A = (P + X⋆) A (P + X⋆)
  have hXQ : star X * (1 - P) = star X := by
    have := congrArg star hQX
    rwa [Matrix.star_mul, star_sub, star_one, hPh] at this
  have h1 : A * ((1 - P) - star X) = ((1 - P) - star X) * A * ((1 - P) - star X) := by
    have e : (1 - P) - star X = 1 - (P + star X) := by abel
    rw [e]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_assoc (P + star X) A (P + star X), ← hinv]; abel
  have h2 : ((1 - P) - star X) * (1 - P) = (1 - P) - star X := by
    rw [Matrix.sub_mul, one_sub_idem hPP, hXQ]
  calc A * ((1 - P) - star X) = ((1 - P) - star X) * A * ((1 - P) - star X) := h1
    _ = (((1 - P) - star X) * (1 - P)) * A * ((1 - P) - star X) := by rw [h2]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem PA_proj {A P X : 𝕄} (hPP : P * P = P) (hXP : X * P = X) (hE : (P + X) * (P + X) = P + X) :
    P * A * proj (P + X) = (P * A * P + P * A * X) * P * proj (P + X) := by
  have hEP : (P + X) * P = P + X := by rw [Matrix.add_mul, hPP, hXP]
  have hPiE : (P + X) * P * proj (P + X) = proj (P + X) := by rw [hEP, E_mul_proj hE]
  calc P * A * proj (P + X) = P * A * ((P + X) * P * proj (P + X)) := by rw [hPiE]
    _ = _ := by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

theorem corr_id {P X R : 𝕄} (hPh : star P = P) (hPP : P * P = P) (hXb : (1 - P) * X * P = X)
    (hE : (P + X) * (P + X) = P + X) (hR1 : (1 - proj (P + X)) * R = R) (hR2 : R * proj (P + X) = R) :
    ((1 - P) - star X) * (1 - P) * R * (P + X) * P * proj (P + X) = R := by
  obtain ⟨hQX, hXP, -⟩ := graph_blk hPP hXb
  have hEP : (P + X) * P = P + X := by rw [Matrix.add_mul, hPP, hXP]
  have hPiE : (P + X) * P * proj (P + X) = proj (P + X) := by rw [hEP, E_mul_proj hE]
  have hXQ : star X * (1 - P) = star X := by
    have := congrArg star hQX
    rwa [Matrix.star_mul, star_sub, star_one, hPh] at this
  have h2 : ((1 - P) - star X) * (1 - P) = (1 - P) - star X := by
    rw [Matrix.sub_mul, one_sub_idem hPP, hXQ]
  have hsE : (P + star X) * (1 - proj (P + X)) = 0 := by
    have := one_sub_star_proj hE
    rwa [star_add, hPh] at this
  calc ((1 - P) - star X) * (1 - P) * R * (P + X) * P * proj (P + X)
      = ((1 - P) - star X) * (1 - P) * R * ((P + X) * P * proj (P + X)) := by simp only [Matrix.mul_assoc]
    _ = ((1 - P) - star X) * R := by rw [hPiE, h2, Matrix.mul_assoc, hR2]
    _ = R - (P + star X) * R := by simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.add_mul]; abel
    _ = R - (P + star X) * ((1 - proj (P + X)) * R) := by rw [hR1]
    _ = R := by rw [← Matrix.mul_assoc, hsE, Matrix.zero_mul, sub_zero]

theorem sylv_HZ {A P Q X Z : 𝕄} (m : ℂ) (hQZ : Q * Z = Z)
    (hZP : Z * P = Z) :
    (Q * (A - m • 1) * Q - Q * A * star X) * Z - Z * (P * (A - m • 1) * P + P * A * X) =
      Q * A * (Q - star X) * Z - Z * (P * A * P + P * A * X) := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hQZ, absorb_r hQZ, hZP, absorb_r hZP]
  module

/-- The Sylvester operator of the corrector. -/
def sylvF (A P X : ℝ → 𝕄) (t : ℝ) (Z : 𝕄) : 𝕄 :=
  (1 - P t) * A t * ((1 - P t) - star (X t)) * Z - Z * (P t * A t * P t + P t * A t * X t)

/-- The source of the corrector: `Q · i (1 − Π) Π̇ Π · E P`. -/
def sylvSrc (P X Pi : ℝ → 𝕄) (t : ℝ) : 𝕄 :=
  (1 - P t) * (I • ((1 - Pi t) * deriv Pi t * Pi t)) * (P t + X t) * P t

def sylvMap (A P X Pi : ℝ → 𝕄) (p : ℝ × 𝕄) : 𝕄 :=
  (1 - P p.1) * (sylvF A P X p.1 ((1 - P p.1) * p.2 * P p.1) - sylvSrc P X Pi p.1) * P p.1 +
    (p.2 - (1 - P p.1) * p.2 * P p.1)

theorem sylvF_blk {A P X : ℝ → 𝕄} {Pi : ℝ → 𝕄} (hPP : ∀ t, P t * P t = P t)
    (hXP : ∀ t, X t * P t = X t) (t : ℝ) (W : 𝕄) (hQW : (1 - P t) * W = W) (hWP : W * P t = W) :
    (1 - P t) * (sylvF A P X t W - sylvSrc P X Pi t) * P t = sylvF A P X t W - sylvSrc P X Pi t := by
  have hQQ := one_sub_idem (hPP t)
  have e1 : (1 - P t) * ((1 - P t) * A t * ((1 - P t) - star (X t)) * W) * P t =
      (1 - P t) * A t * ((1 - P t) - star (X t)) * W := by
    simp only [Matrix.mul_assoc, absorb_r hQQ, hWP]
  have e2 : (1 - P t) * (W * (P t * A t * P t + P t * A t * X t)) * P t =
      W * (P t * A t * P t + P t * A t * X t) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc W, Matrix.add_mul, Matrix.mul_assoc (P t * A t) (P t), hPP t,
      Matrix.mul_assoc (P t * A t) (X t), hXP t, ← Matrix.mul_assoc (1 - P t), hQW]
  have e3 : (1 - P t) * sylvSrc P X Pi t * P t = sylvSrc P X Pi t := by
    unfold sylvSrc
    simp only [Matrix.mul_assoc, absorb_r hQQ, hPP t]
  unfold sylvF
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, e1, e2, e3]

theorem sylvF_blk0 {A P X : ℝ → 𝕄} (hPP : ∀ t, P t * P t = P t)
    (hXP : ∀ t, X t * P t = X t) (t : ℝ) (W : 𝕄) (hQW : (1 - P t) * W = W) (hWP : W * P t = W) :
    (1 - P t) * sylvF A P X t W * P t = sylvF A P X t W := by
  have h := sylvF_blk (A := A) (Pi := fun _ ↦ 0) hPP hXP t W hQW hWP
  have e3 : (1 - P t) * sylvSrc P X (fun _ ↦ (0 : 𝕄)) t * P t = sylvSrc P X (fun _ ↦ (0 : 𝕄)) t := by
    unfold sylvSrc; simp only [Matrix.mul_assoc, absorb_r (one_sub_idem (hPP t)), hPP t]
  rw [Matrix.mul_sub, Matrix.sub_mul, e3] at h
  exact sub_left_inj.mp h

theorem B1_bound {A P X : 𝕄} {m : ℂ} {w γ : ℝ} (hB : ‖P * (A - m • 1) * P‖ ≤ w) (hΓ' : ‖P * A * (1 - P)‖ ≤ γ)
    (hQX : (1 - P) * X = X) : ‖P * (A - m • 1) * P + P * A * X‖ ≤ w + γ * ‖X‖ := by
  refine (norm_add_le _ _).trans (add_le_add hB ?_)
  rw [show P * A * X = P * A * (1 - P) * X by rw [Matrix.mul_assoc _ (1 - P), hQX]]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hΓ' (norm_nonneg _))

theorem C2_bound {A P X : 𝕄} {m : ℂ} {w δ γ : ℝ} (hPh : star P = P) (hXP : X * P = X)
    (hC : ∀ u, (1 - P) *ᵥ u = u → (w + δ) * en u ≤ en (((1 - P) * (A - m • 1) * (1 - P)) *ᵥ u))
    (hΓ : ‖(1 - P) * A * P‖ ≤ γ) :
    ∀ u, (1 - P) *ᵥ u = u → (w + γ * ‖X‖ + (δ - 2 * γ * ‖X‖)) * en u ≤
      en (((1 - P) * (A - m • 1) * (1 - P) - (1 - P) * A * star X) *ᵥ u) := by
  have hPX : P * star X = star X := by
    have := congrArg star hXP
    rwa [Matrix.star_mul, hPh] at this
  have hn : ‖(1 - P) * A * star X‖ ≤ γ * ‖X‖ := by
    rw [show (1 - P) * A * star X = (1 - P) * A * P * star X by rw [Matrix.mul_assoc _ P, hPX]]
    refine (norm_mul_le _ _).trans (mul_le_mul hΓ (le_of_eq ?_) (norm_nonneg _) ((norm_nonneg _).trans hΓ))
    rw [Matrix.star_eq_conjTranspose, Matrix.l2_opNorm_conjTranspose]
  intro u hu
  rw [Matrix.sub_mulVec]
  have h1 := hC u hu
  have h2 : en (((1 - P) * A * star X) *ᵥ u) ≤ γ * ‖X‖ * en u :=
    (en_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right hn (en_nonneg _))
  have h3 : en (((1 - P) * (A - m • 1) * (1 - P)) *ᵥ u) ≤
      en (((1 - P) * (A - m • 1) * (1 - P)) *ᵥ u - ((1 - P) * A * star X) *ᵥ u) +
        en (((1 - P) * A * star X) *ᵥ u) := by
    have := en_add_le (((1 - P) * (A - m • 1) * (1 - P)) *ᵥ u - ((1 - P) * A * star X) *ᵥ u)
      (((1 - P) * A * star X) *ᵥ u)
    rwa [sub_add_cancel] at this
  nlinarith [en_nonneg u]

theorem QC_absorb {Q M N K : 𝕄} (hQQ : Q * Q = Q) :
    Q * (Q * M * Q - Q * N * K) = Q * M * Q - Q * N * K := by
  simp only [Matrix.mul_sub, Matrix.mul_assoc, absorb_r hQQ]

theorem sand_affine {Q P W F : 𝕄} (hQQ : Q * Q = Q) (hPP : P * P = P) (hF : Q * F * P = F) :
    Q * (Q * F * P + (W - Q * W * P)) * P = F := by
  rw [Matrix.mul_add, Matrix.add_mul, sand_blk hQQ hPP, hF, Matrix.mul_sub, Matrix.sub_mul, sand_blk hQQ hPP,
    sub_self, add_zero]

/-- The `Q`-block of the corrector's Sylvester operator, shifted by `m`. -/
def syC2 (A P X : ℝ → 𝕄) (m : ℝ → ℂ) (t : ℝ) : 𝕄 :=
  (1 - P t) * (A t - m t • 1) * (1 - P t) - (1 - P t) * A t * star (X t)

/-- The `P`-block of the corrector's Sylvester operator, shifted by `m`. -/
def syB2 (A P X : ℝ → 𝕄) (m : ℝ → ℂ) (t : ℝ) : 𝕄 := P t * (A t - m t • 1) * P t + P t * A t * X t

set_option maxHeartbeats 2000000 in
/-- **The corrector's Sylvester solution is smooth.** -/
theorem sylv_branch {A P X Pi : ℝ → 𝕄} (hA : ContDiff ℝ 1 A) (hP : ContDiff ℝ 1 P) (hX : ContDiff ℝ 1 X)
    (hPi : ContDiff ℝ 1 Pi) (hPid : ContDiff ℝ 1 (deriv Pi)) (hPh : ∀ t, star (P t) = P t)
    (hPP : ∀ t, P t * P t = P t) (m : ℝ → ℂ) {w δ γ : ℝ}
    (hB : ∀ t, ‖P t * (A t - m t • 1) * P t‖ ≤ w)
    (hC : ∀ t u, (1 - P t) *ᵥ u = u →
      (w + δ) * en u ≤ en (((1 - P t) * (A t - m t • 1) * (1 - P t)) *ᵥ u))
    (hΓ : ∀ t, ‖(1 - P t) * A t * P t‖ ≤ γ) (hΓ' : ∀ t, ‖P t * A t * (1 - P t)‖ ≤ γ)
    (hXb : ∀ t, (1 - P t) * X t * P t = X t) (hδ2 : ∀ t, 0 < δ - 2 * γ * ‖X t‖) :
    ∃ Z : ℝ → 𝕄, ContDiff ℝ 1 Z ∧ ∀ t, (1 - P t) * Z t * P t = Z t ∧
      sylvF A P X t (Z t) = sylvSrc P X Pi t ∧ ‖Z t‖ ≤ ‖sylvSrc P X Pi t‖ / (δ - 2 * γ * ‖X t‖) := by
  have hQQ : ∀ t, (1 - P t) * (1 - P t) = 1 - P t := fun t ↦ one_sub_idem (hPP t)
  have hbl : ∀ t (Z : 𝕄), (1 - P t) * Z * P t = Z → (1 - P t) * Z = Z ∧ Z * P t = Z := fun t Z h ↦
    ⟨by rw [← h]; simp only [Matrix.mul_assoc, absorb_r (hQQ t)],
     by rw [← h]; simp only [Matrix.mul_assoc, hPP t]⟩
  have hXP : ∀ t, X t * P t = X t := fun t ↦ (graph_blk (hPP t) (hXb t)).2.1
  have hQX : ∀ t, (1 - P t) * X t = X t := fun t ↦ (graph_blk (hPP t) (hXb t)).1
  have hB2 : ∀ t, ‖syB2 A P X m t‖ ≤ w + γ * ‖X t‖ := fun t ↦ by
    unfold syB2; exact B1_bound (hB t) (hΓ' t) (hQX t)
  have hC2 : ∀ t u, (1 - P t) *ᵥ u = u →
      (w + γ * ‖X t‖ + (δ - 2 * γ * ‖X t‖)) * en u ≤ en (syC2 A P X m t *ᵥ u) :=
    fun t ↦ by unfold syC2; exact C2_bound (hPh t) (hXP t) (hC t) (hΓ t)
  have hQC2 : ∀ t, (1 - P t) * syC2 A P X m t = syC2 A P X m t := fun t ↦ by
    unfold syC2; exact QC_absorb (hQQ t)
  have hBP2 : ∀ t, syB2 A P X m t * P t = syB2 A P X m t := fun t ↦ by
    unfold syB2; simp only [Matrix.add_mul, Matrix.mul_assoc, hPP t, hXP t]
  have hHZ : ∀ t Z, (1 - P t) * Z = Z → Z * P t = Z →
      syC2 A P X m t * Z - Z * syB2 A P X m t = sylvF A P X t Z :=
    fun t Z h1 h2 ↦ by
      unfold syC2 syB2 sylvF
      exact sylv_HZ (A := A t) (P := P t) (Q := 1 - P t) (X := X t) (m t) h1 h2
  have hSblk : ∀ t, (1 - P t) * sylvSrc P X Pi t * P t = sylvSrc P X Pi t := fun t ↦ by
    unfold sylvSrc; simp only [Matrix.mul_assoc, absorb_r (hQQ t), hPP t]
  have hex := fun t ↦
    sylvester_exists (hδ2 t) (hB2 t) (hC2 t) (hPP t) (hQQ t) (hQC2 t) (hBP2 t) _ (hSblk t)
  obtain ⟨Z, hZs⟩ : ∃ Z : ℝ → 𝕄, ∀ t, (1 - P t) * Z t * P t = Z t ∧
      syC2 A P X m t * Z t - Z t * syB2 A P X m t = sylvSrc P X Pi t :=
    ⟨fun t ↦ Classical.choose (hex t), fun t ↦ Classical.choose_spec (hex t)⟩
  have hZF : ∀ t, sylvF A P X t (Z t) = sylvSrc P X Pi t := fun t ↦ by
    obtain ⟨h1, h2⟩ := hbl t _ (hZs t).1
    rw [← hHZ t _ h1 h2]; exact (hZs t).2
  have huq : ∀ t Y, (1 - P t) * Y * P t = Y → sylvF A P X t Y = sylvSrc P X Pi t → Y = Z t := by
    intro t Y hYb hYF
    obtain ⟨hQY, hYP⟩ := hbl t _ hYb
    obtain ⟨hQZ, hZP⟩ := hbl t _ (hZs t).1
    have hd : syC2 A P X m t * (Y - Z t) - (Y - Z t) * syB2 A P X m t = 0 := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
      calc _ = (syC2 A P X m t * Y - Y * syB2 A P X m t) - (syC2 A P X m t * Z t - Z t * syB2 A P X m t) := by
            abel
        _ = 0 := by rw [hHZ t Y hQY hYP, hHZ t _ hQZ hZP, hYF, hZF, sub_self]
    have hQd : (1 - P t) * (Y - Z t) = Y - Z t := by rw [Matrix.mul_sub, hQY, hQZ]
    have hn := sylvester_bound (hδ2 t) (hB2 t) (hC2 t) hQd hd
    rw [norm_zero, zero_div] at hn
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hn)
  have hZn : ∀ t, ‖Z t‖ ≤ ‖sylvSrc P X Pi t‖ / (δ - 2 * γ * ‖X t‖) := fun t ↦
    sylvester_bound (hδ2 t) (hB2 t) (hC2 t) (hbl t _ (hZs t).1).1 (hZs t).2
  refine ⟨Z, ?_, fun t ↦ ⟨(hZs t).1, hZF t, hZn t⟩⟩
  have hXs : ContDiff ℝ 1 (fun t ↦ star (X t)) := (starL' ℝ (A := 𝕄)).contDiff.comp hX
  have hA' : ContDiff ℝ 1 (fun p : ℝ × 𝕄 ↦ A p.1) := hA.comp contDiff_fst
  have hP' : ContDiff ℝ 1 (fun p : ℝ × 𝕄 ↦ P p.1) := hP.comp contDiff_fst
  have hX' : ContDiff ℝ 1 (fun p : ℝ × 𝕄 ↦ X p.1) := hX.comp contDiff_fst
  have hXs' : ContDiff ℝ 1 (fun p : ℝ × 𝕄 ↦ star (X p.1)) := hXs.comp contDiff_fst
  have hR' : ContDiff ℝ 1 (fun p : ℝ × 𝕄 ↦ I • ((1 - Pi p.1) * deriv Pi p.1 * Pi p.1)) :=
    ((((contDiff_const.sub (hPi.comp contDiff_fst)).mul (hPid.comp contDiff_fst)).mul
      (hPi.comp contDiff_fst))).const_smul I
  have hfC : ContDiff ℝ 1 (sylvMap A P X Pi) := by
    unfold sylvMap sylvF sylvSrc
    have hZ' : ContDiff ℝ 1 (fun p : ℝ × 𝕄 ↦ p.2) := contDiff_snd
    have hQ' : ContDiff ℝ 1 (fun p : ℝ × 𝕄 ↦ 1 - P p.1) := contDiff_const.sub hP'
    have hW' := (hQ'.mul hZ').mul hP'
    exact (hQ'.mul ((((hQ'.mul hA').mul (hQ'.sub hXs')).mul hW').sub (hW'.mul (((hP'.mul hA').mul hP').add
      ((hP'.mul hA').mul hX'))) |>.sub (((hQ'.mul hR').mul (hP'.add hX')).mul hP'))).mul hP' |>.add
      (hZ'.sub hW')
  have hzero : ∀ t Y, sylvMap A P X Pi (t, Y) = 0 ↔
      (1 - P t) * Y * P t = Y ∧ sylvF A P X t Y - sylvSrc P X Pi t = 0 := fun t Y ↦
    blk_affine_iff (fun W ↦ sylvF A P X t W - sylvSrc P X Pi t) (hQQ t) (hPP t)
      (fun W hQW hWP ↦ sylvF_blk hPP hXP t W hQW hWP)
  refine contDiff_branch one_ne_zero hfC
    (fun t ↦ (hzero t (Z t)).mpr ⟨(hZs t).1, sub_eq_zero.mpr (hZF t)⟩)
    (fun t ↦ ?_) (fun t₀ ↦ ⟨‖Z t₀‖ + 1, by linarith, fun t Y hY _ ↦ ?_⟩)
  · have hdiff : DifferentiableAt ℝ (fun Y ↦ sylvMap A P X Pi (t, Y)) (Z t) :=
      ((hfC.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero) _
    have hval : ∀ W, fderiv ℝ (fun Y ↦ sylvMap A P X Pi (t, Y)) (Z t) W =
        (1 - P t) * sylvF A P X t ((1 - P t) * W * P t) * P t + (W - (1 - P t) * W * P t) := fun W ↦ by
      refine fderiv_apply_of_line hdiff ?_
      have hfun : (fun s : ℝ ↦ sylvMap A P X Pi (t, Z t + s • W)) = fun s : ℝ ↦ sylvMap A P X Pi (t, Z t) +
          s • ((1 - P t) * sylvF A P X t ((1 - P t) * W * P t) * P t + (W - (1 - P t) * W * P t)) +
          s ^ 2 • (0 : 𝕄) := by
        funext s
        simp only [sylvMap, sylvF, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_sub, Matrix.sub_mul, smul_add, smul_sub, smul_zero, add_zero]
        module
      rw [hfun]
      exact hasDerivAt_quad _ _ _
    have key : ∀ W, (1 - P t) * sylvF A P X t ((1 - P t) * W * P t) * P t + (W - (1 - P t) * W * P t) = 0 →
        W = 0 := by
      intro W hW
      have hb : (1 - P t) * ((1 - P t) * W * P t) * P t = (1 - P t) * W * P t := sand_blk (hQQ t) (hPP t)
      obtain ⟨hQWt, hWtP⟩ := hbl t _ hb
      have hsand : (1 - P t) * ((1 - P t) * sylvF A P X t ((1 - P t) * W * P t) * P t +
          (W - (1 - P t) * W * P t)) * P t = sylvF A P X t ((1 - P t) * W * P t) :=
        sand_affine (hQQ t) (hPP t) (sylvF_blk0 hPP hXP t _ hQWt hWtP)
      rw [hW, Matrix.mul_zero, Matrix.zero_mul, ← hHZ t _ hQWt hWtP] at hsand
      have hn := sylvester_bound (hδ2 t) (hB2 t) (hC2 t) hQWt hsand.symm
      rw [norm_zero, zero_div] at hn
      have hWt : (1 - P t) * W * P t = 0 := norm_le_zero_iff.mp hn
      rw [hWt] at hW
      simpa [sylvF] using hW
    intro W₁ W₂ h
    rw [← sub_eq_zero, ← map_sub, hval] at h
    exact sub_eq_zero.mp (key _ h)
  · obtain ⟨hYb, hYF⟩ := (hzero t Y).mp hY
    exact huq t Y hYb (sub_eq_zero.mp hYF)

theorem herm_of_star {M : 𝕄} (h : star M = M) : M.IsHermitian := by
  rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose]; exact h

theorem star_of_herm {M : 𝕄} (h : M.IsHermitian) : star M = M := by
  rw [Matrix.star_eq_conjTranspose]; exact h.eq

theorem comm_sub {A Y W : 𝕄} : A * (Y - W) - (Y - W) * A = (A * Y - Y * A) - (A * W - W * A) := by
  rw [Matrix.mul_sub, Matrix.sub_mul]; abel

theorem comm_star {A Y : 𝕄} (hA : star A = A) : A * star Y - star Y * A = -star (A * Y - Y * A) := by
  rw [star_sub, Matrix.star_mul, Matrix.star_mul, hA]; abel

/-- **The corrector solves `[A, Y] = i [Π̇, Π]`.** Here `Y = Y₁ − Y₁⋆`, `Y₁ = (Q − X⋆) Z P Π`. -/
theorem corrector_comm {A P X Z Pd : 𝕄} (hA : star A = A) (hPh : star P = P) (hPP : P * P = P)
    (hXb : (1 - P) * X * P = X) (hR : ric A P (1 - P) X = 0) (hPd : star Pd = Pd)
    (hZF : (1 - P) * A * ((1 - P) - star X) * Z - Z * (P * A * P + P * A * X) =
      (1 - P) * (I • ((1 - proj (P + X)) * Pd * proj (P + X))) * (P + X) * P) :
    A * ((((1 - P) - star X) * Z * P * proj (P + X)) - star (((1 - P) - star X) * Z * P * proj (P + X))) -
      ((((1 - P) - star X) * Z * P * proj (P + X)) - star (((1 - P) - star X) * Z * P * proj (P + X))) * A =
      I • (Pd * proj (P + X) - proj (P + X) * Pd) := by
  obtain ⟨hQX, hXP, hPX⟩ := graph_blk hPP hXb
  have hE := graph_idem hPP hPX hXP
  have hcomm : A * proj (P + X) = proj (P + X) * A := proj_comm hE hA (graph_inv hPP hXb hR)
  have hperp := perp_inv hA hPh hPP hXb hR
  have hPA := PA_proj (A := A) hPP hXP hE
  have hPi := proj_idem hE
  have hPih := proj_herm hE
  have hR1 : (1 - proj (P + X)) * (I • ((1 - proj (P + X)) * Pd * proj (P + X))) =
      I • ((1 - proj (P + X)) * Pd * proj (P + X)) := by
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, one_sub_idem hPi]
  have hR2 : (I • ((1 - proj (P + X)) * Pd * proj (P + X))) * proj (P + X) =
      I • ((1 - proj (P + X)) * Pd * proj (P + X)) := by
    rw [Matrix.smul_mul, Matrix.mul_assoc _ (proj (P + X)) (proj (P + X)), hPi]
  have hcorr := corr_id hPh hPP hXb hE hR1 hR2
  have hmain : A * (((1 - P) - star X) * Z * P * proj (P + X)) -
      (((1 - P) - star X) * Z * P * proj (P + X)) * A = I • ((1 - proj (P + X)) * Pd * proj (P + X)) := by
    have hAY : A * (((1 - P) - star X) * Z * P * proj (P + X)) =
        ((1 - P) - star X) * ((1 - P) * A * ((1 - P) - star X)) * Z * P * proj (P + X) := by
      calc A * (((1 - P) - star X) * Z * P * proj (P + X))
          = (A * ((1 - P) - star X)) * Z * P * proj (P + X) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hperp]
    have hYA : (((1 - P) - star X) * Z * P * proj (P + X)) * A =
        ((1 - P) - star X) * Z * ((P * A * P + P * A * X) * P * proj (P + X)) := by
      calc (((1 - P) - star X) * Z * P * proj (P + X)) * A
          = ((1 - P) - star X) * Z * (P * A * proj (P + X)) := by
            rw [Matrix.mul_assoc _ (proj (P + X)) A, ← hcomm]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hPA]
    rw [hAY, hYA]
    calc ((1 - P) - star X) * ((1 - P) * A * ((1 - P) - star X)) * Z * P * proj (P + X) -
          ((1 - P) - star X) * Z * ((P * A * P + P * A * X) * P * proj (P + X))
        = ((1 - P) - star X) * ((1 - P) * A * ((1 - P) - star X) * Z - Z * (P * A * P + P * A * X)) *
            P * proj (P + X) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = ((1 - P) - star X) * (1 - P) * (I • ((1 - proj (P + X)) * Pd * proj (P + X))) * (P + X) * (P * P) *
            proj (P + X) := by rw [hZF]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hPP]; exact hcorr
  have hst : star (I • ((1 - proj (P + X)) * Pd * proj (P + X))) =
      -(I • (proj (P + X) * Pd * (1 - proj (P + X)))) := by
    rw [star_smul, Matrix.star_mul, Matrix.star_mul, hPih, star_sub, star_one, hPih, hPd, Complex.star_def,
      Complex.conj_I, neg_smul, Matrix.mul_assoc]
  rw [comm_sub, comm_star hA, hmain, hst]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, neg_neg, smul_sub]
  module

theorem norm_mul4_le (A B C D : 𝕄) : ‖A * B * C * D‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ * ‖D‖ :=
  calc ‖A * B * C * D‖ ≤ ‖A * B * C‖ * ‖D‖ := norm_mul_le _ _
    _ ≤ ‖A * B‖ * ‖C‖ * ‖D‖ := by gcongr; exact norm_mul_le _ _
    _ ≤ ‖A‖ * ‖B‖ * ‖C‖ * ‖D‖ := by gcongr; exact norm_mul_le _ _

theorem norm_star_eq (M : 𝕄) : ‖star M‖ = ‖M‖ := by
  rw [Matrix.star_eq_conjTranspose, Matrix.l2_opNorm_conjTranspose]

/-- **Size of the corrector.** `‖Y‖ ≤ 2 (1 + ‖X‖)² ‖Π̇‖ / δ₂`. -/
theorem corrector_norm {P X Z Pd : 𝕄} (hPh : star P = P) (hPP : P * P = P) (hXb : (1 - P) * X * P = X)
    {δ₂ : ℝ} (hδ₂ : 0 < δ₂)
    (hZn : ‖Z‖ ≤ ‖(1 - P) * (I • ((1 - proj (P + X)) * Pd * proj (P + X))) * (P + X) * P‖ / δ₂) :
    ‖((1 - P) - star X) * Z * P * proj (P + X) - star (((1 - P) - star X) * Z * P * proj (P + X))‖ ≤
      2 * (1 + ‖X‖) ^ 2 * ‖Pd‖ / δ₂ := by
  obtain ⟨-, hXP, hPX⟩ := graph_blk hPP hXb
  have hE := graph_idem hPP hPX hXP
  have hPH := herm_of_star hPh
  have hPn : ‖P‖ ≤ 1 := norm_proj_le hPH hPP
  have hQn : ‖1 - P‖ ≤ 1 := norm_proj_le (Matrix.isHermitian_one.sub hPH) (one_sub_idem hPP)
  have hPiH := herm_of_star (proj_herm hE)
  have hPii := proj_idem hE
  have hPin : ‖proj (P + X)‖ ≤ 1 := norm_proj_le hPiH hPii
  have hK : ‖(1 - P) - star X‖ ≤ 1 + ‖X‖ := (norm_sub_le _ _).trans (by rw [norm_star_eq]; linarith)
  have hEn : ‖P + X‖ ≤ 1 + ‖X‖ := (norm_add_le _ _).trans (by linarith)
  have hR : ‖I • ((1 - proj (P + X)) * Pd * proj (P + X))‖ ≤ ‖Pd‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
    exact norm_sandwich_le hPiH hPii (Matrix.isHermitian_one.sub hPiH) (one_sub_idem hPii) Pd
  have hS : ‖(1 - P) * (I • ((1 - proj (P + X)) * Pd * proj (P + X))) * (P + X) * P‖ ≤ ‖Pd‖ * (1 + ‖X‖) :=
    calc _ ≤ ‖1 - P‖ * ‖I • ((1 - proj (P + X)) * Pd * proj (P + X))‖ * ‖P + X‖ * ‖P‖ := norm_mul4_le _ _ _ _
      _ ≤ 1 * ‖Pd‖ * (1 + ‖X‖) * 1 := by gcongr
      _ = _ := by ring
  have hY1 : ‖((1 - P) - star X) * Z * P * proj (P + X)‖ ≤ (1 + ‖X‖) * (‖Pd‖ * (1 + ‖X‖) / δ₂) :=
    calc _ ≤ ‖(1 - P) - star X‖ * ‖Z‖ * ‖P‖ * ‖proj (P + X)‖ := norm_mul4_le _ _ _ _
      _ ≤ (1 + ‖X‖) * (‖Pd‖ * (1 + ‖X‖) / δ₂) * 1 * 1 := by
        gcongr; exact hZn.trans (div_le_div_of_nonneg_right hS hδ₂.le)
      _ = _ := by ring
  calc _ ≤ ‖((1 - P) - star X) * Z * P * proj (P + X)‖ + ‖star (((1 - P) - star X) * Z * P * proj (P + X))‖ :=
        norm_sub_le _ _
    _ ≤ 2 * ((1 + ‖X‖) * (‖Pd‖ * (1 + ‖X‖) / δ₂)) := by rw [norm_star_eq]; linarith
    _ = _ := by ring

/-- `Π (Q − X⋆) = 0`: the complement frame `Q − X⋆` lands in `ran Π^⊥`. -/
theorem proj_mul_perp {P X : 𝕄} (hPh : star P = P) (hE : (P + X) * (P + X) = P + X) :
    proj (P + X) * ((1 - P) - star X) = 0 := by
  have h1 : ((1 - P) - X) * proj (P + X) = 0 := by
    rw [show (1 - P) - X = 1 - (P + X) by abel, Matrix.sub_mul, Matrix.one_mul, E_mul_proj hE, sub_self]
  have h2 := congrArg star h1
  rwa [Matrix.star_mul, proj_herm hE, star_sub, star_sub, star_one, hPh, star_zero] at h2

/-- `Y₁ − Y₁⋆` with `Π Y₁ = 0`, `Y₁ Π = Y₁` is anti-Hermitian and block off-diagonal. -/
theorem offdiag_of_block {Pi Y₁ : 𝕄} (hPih : star Pi = Pi) (h0 : Pi * Y₁ = 0) (h1 : Y₁ * Pi = Y₁) :
    star (Y₁ - star Y₁) = -(Y₁ - star Y₁) ∧ Pi * (Y₁ - star Y₁) * Pi = 0 ∧
      (1 - Pi) * (Y₁ - star Y₁) * (1 - Pi) = 0 := by
  have hs0 : star Y₁ * Pi = 0 := by
    have := congrArg star h0; rwa [Matrix.star_mul, hPih, star_zero] at this
  have hPs : Pi * star Y₁ = star Y₁ := by
    have := congrArg star h1; rwa [Matrix.star_mul, hPih] at this
  have hYQ : Y₁ * (1 - Pi) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, h1, sub_self]
  have hQs : (1 - Pi) * star Y₁ = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPs, sub_self]
  refine ⟨by rw [star_sub, star_star, neg_sub], ?_, ?_⟩
  · rw [Matrix.mul_sub Pi Y₁ (star Y₁), Matrix.sub_mul (Pi * Y₁) (Pi * star Y₁) Pi, h0, hPs, hs0,
      Matrix.zero_mul, sub_self]
  · rw [Matrix.mul_sub (1 - Pi) Y₁ (star Y₁), Matrix.sub_mul ((1 - Pi) * Y₁) ((1 - Pi) * star Y₁) (1 - Pi), hQs,
      Matrix.zero_mul, Matrix.mul_assoc, hYQ, Matrix.mul_zero, sub_self]

/-- The corrector `Y = Y₁ − Y₁⋆`, `Y₁ = (Q − X⋆) Z P Π`, is anti-Hermitian and block off-diagonal for `Π`. -/
theorem corrector_blocks {P X Z : 𝕄} (hPh : star P = P) (hPP : P * P = P) (hXb : (1 - P) * X * P = X) :
    star (((1 - P) - star X) * Z * P * proj (P + X) - star (((1 - P) - star X) * Z * P * proj (P + X))) =
        -(((1 - P) - star X) * Z * P * proj (P + X) - star (((1 - P) - star X) * Z * P * proj (P + X))) ∧
      proj (P + X) * (((1 - P) - star X) * Z * P * proj (P + X) -
        star (((1 - P) - star X) * Z * P * proj (P + X))) * proj (P + X) = 0 ∧
      (1 - proj (P + X)) * (((1 - P) - star X) * Z * P * proj (P + X) -
        star (((1 - P) - star X) * Z * P * proj (P + X))) * (1 - proj (P + X)) = 0 := by
  obtain ⟨-, hXP, hPX⟩ := graph_blk hPP hXb
  have hE := graph_idem hPP hPX hXP
  refine offdiag_of_block (proj_herm hE) ?_ ?_
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, proj_mul_perp hPh hE]; simp
  · rw [Matrix.mul_assoc, proj_idem hE]

/-- **The cluster adiabatic theorem.** Under the separation hypotheses (cluster block within `w` of a free centre
`m(t)`, the rest at least `w + δ` away, couplings at most `γ`, `2γ < δ`), with `A, P` of class `C²`: there are a
`C²` Riccati frame `X` (`‖X‖ ≤ 2γ/δ`, `ran (P + X)` invariant), the orthogonal projection `Π` onto it, Kato's
evolution `U_K` (carrying `ran Π(a)` to `ran Π(b)`), and a `C¹` corrector `Y` (anti-Hermitian, block
off-diagonal for `Π`, `[A, Y] = i [Π̇, Π]`) with `‖Y‖ ≤ 2 (1 + ‖X‖)² ‖Π̇‖ / (δ − 2γ‖X‖)`, such that for every unit `v`
`‖U(b) v − U_K(b) v‖ ≤ (‖Y(a)‖ + ‖Y(b)‖ + ∫ ‖Ẏ + Y [Π̇, Π]‖) / T`. No term grows with `T`; no absolute energy and
no internal gap of the rest of the system enter. -/
theorem cluster_adiabatic {A P : ℝ → 𝕄} (hA : ContDiff ℝ 2 A) (hP : ContDiff ℝ 2 P)
    (hAh : ∀ t, (A t).IsHermitian) (hPh : ∀ t, (P t).IsHermitian) (hPP : ∀ t, P t * P t = P t)
    (m : ℝ → ℂ) {w δ γ : ℝ} (hγδ : 2 * γ < δ) (hB : ∀ t, ‖P t * (A t - m t • 1) * P t‖ ≤ w)
    (hC : ∀ t u, (1 - P t) *ᵥ u = u →
      (w + δ) * en u ≤ en (((1 - P t) * (A t - m t • 1) * (1 - P t)) *ᵥ u))
    (hΓ : ∀ t, ‖(1 - P t) * A t * P t‖ ≤ γ)
    {a b T : ℝ} (hab : a ≤ b) (hT : 0 < T) {U : ℝ → 𝕄}
    (hU : IsEvolution (fun t ↦ (T : ℂ) • A t) U a b) :
    ∃ X Pi Y UK : ℝ → 𝕄,
      (∀ t, (1 - P t) * X t * P t = X t ∧ ‖X t‖ ≤ 2 * γ / δ ∧
        A t * (P t + X t) = (P t + X t) * (P t * A t * P t + P t * A t * X t)) ∧
      ContDiff ℝ 2 Pi ∧
      (∀ t, star (Pi t) = Pi t ∧ Pi t * Pi t = Pi t ∧ Pi t * (P t + X t) = P t + X t ∧
        (P t + X t) * Pi t = Pi t ∧ A t * Pi t = Pi t * A t) ∧
      IsEvolution (katoGen T A Pi) UK a b ∧ UK b * Pi a = Pi b * UK b ∧
      ContDiff ℝ 1 Y ∧
      (∀ t, ‖Y t‖ ≤ 2 * (1 + ‖X t‖) ^ 2 * ‖deriv Pi t‖ / (δ - 2 * γ * ‖X t‖)) ∧
      (∀ t, Pi t = proj (P t + X t) ∧ ric (A t) (P t) (1 - P t) (X t) = 0 ∧
        A t * Y t - Y t * A t = I • (deriv Pi t * Pi t - Pi t * deriv Pi t) ∧
        star (Y t) = -Y t ∧ Pi t * Y t * Pi t = 0 ∧ (1 - Pi t) * Y t * (1 - Pi t) = 0) ∧
      ∀ v : Fin d → ℂ, star v ⬝ᵥ v = 1 →
        en (U b *ᵥ v - UK b *ᵥ v) ≤
          (‖Y a‖ + ‖Y b‖ + ∫ t in a..b, ‖deriv Y t + Y t * (deriv Pi t * Pi t - Pi t * deriv Pi t)‖) / T := by
  have hγ : 0 ≤ γ := (norm_nonneg _).trans (hΓ 0)
  have hδ : 0 < δ := by linarith
  have hAs : ∀ t, star (A t) = A t := fun t ↦ star_of_herm (hAh t)
  have hPs : ∀ t, star (P t) = P t := fun t ↦ star_of_herm (hPh t)
  have hΓ' : ∀ t, ‖P t * A t * (1 - P t)‖ ≤ γ := fun t ↦ by
    have e : P t * A t * (1 - P t) = star ((1 - P t) * A t * P t) := by
      rw [Matrix.star_mul, Matrix.star_mul, hPs, hAs, star_sub, star_one, hPs, Matrix.mul_assoc]
    rw [e, norm_star_eq]; exact hΓ t
  obtain ⟨X, hX, hXs⟩ := riccati_branch two_ne_zero hA hP hPh hPP m hγδ hB hC hΓ hΓ'
  have hXb : ∀ t, (1 - P t) * X t * P t = X t := fun t ↦ (hXs t).1
  have hXr : ∀ t, ric (A t) (P t) (1 - P t) (X t) = 0 := fun t ↦ (hXs t).2.2
  have hbl := fun t ↦ graph_blk (hPP t) (hXb t)
  have hE : ∀ t, (P t + X t) * (P t + X t) = P t + X t := fun t ↦
    graph_idem (hPP t) (hbl t).2.2 (hbl t).2.1
  set Pi : ℝ → 𝕄 := fun t ↦ proj (P t + X t) with hPidef
  have hPi : ContDiff ℝ 2 Pi := contDiff_proj (hP.add hX) hE
  have hPih : ∀ t, star (Pi t) = Pi t := fun t ↦ proj_herm (hE t)
  have hPii : ∀ t, Pi t * Pi t = Pi t := fun t ↦ proj_idem (hE t)
  have hcomm : ∀ t, A t * Pi t = Pi t * A t := fun t ↦
    proj_comm (hE t) (hAs t) (graph_inv (hPP t) (hXb t) (hXr t))
  obtain ⟨UK, hUK, hint⟩ := kato_evolution (T := T) hab hA.continuous hAs hcomm hPi hPih hPii
  have hδ2 : ∀ t, 0 < δ - 2 * γ * ‖X t‖ := fun t ↦ by
    have h1 : 2 * γ * ‖X t‖ ≤ 2 * γ * (2 * γ / δ) := by gcongr; exact (hXs t).2.1
    have h4 : 2 * γ * (2 * γ / δ) < δ := by rw [mul_div_assoc', div_lt_iff₀ hδ]; nlinarith
    linarith
  have h21 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  obtain ⟨Z, hZ, hZs⟩ := sylv_branch (Pi := Pi) (hA.of_le h21) (hP.of_le h21) (hX.of_le h21) (hPi.of_le h21)
    hPi.deriv' hPs hPP m hB hC hΓ hΓ' hXb hδ2
  set Y : ℝ → 𝕄 := fun t ↦ ((1 - P t) - star (X t)) * Z t * P t * Pi t -
    star (((1 - P t) - star (X t)) * Z t * P t * Pi t)
  have hY1 : ContDiff ℝ 1 (fun t ↦ ((1 - P t) - star (X t)) * Z t * P t * Pi t) :=
    ((((contDiff_const.sub (hP.of_le h21)).sub ((starL' ℝ (A := 𝕄)).contDiff.comp (hX.of_le h21))).mul
      hZ).mul (hP.of_le h21)).mul (hPi.of_le h21)
  have hY : ContDiff ℝ 1 Y := hY1.sub ((starL' ℝ (A := 𝕄)).contDiff.comp hY1)
  have hYc : ∀ t, A t * Y t - Y t * A t = I • (deriv Pi t * Pi t - Pi t * deriv Pi t) := fun t ↦ by
    have hF := (hZs t).2.1
    unfold sylvF sylvSrc at hF
    exact corrector_comm (hAs t) (hPs t) (hPP t) (hXb t) (hXr t) (proj_deriv hPi hPih hPii t).1 hF
  refine ⟨X, Pi, Y, UK, fun t ↦ ⟨hXb t, (hXs t).2.1, riccati_invariant _ _ _ (hPP t) (hbl t).2.1 (hXr t)⟩,
    hPi, fun t ↦ ⟨hPih t, hPii t, proj_mul_self_E (hE t), E_mul_proj (hE t), hcomm t⟩, hUK, hint, hY,
    fun t ↦ ?_, fun t ↦ ⟨rfl, hXr t, hYc t, corrector_blocks (Z := Z t) (hPs t) (hPP t) (hXb t)⟩,
    fun v hv ↦ kato_compare hab hT hA.continuous hPi hY hU hUK hYc hv⟩
  have hZn := (hZs t).2.2
  unfold sylvSrc at hZn
  exact corrector_norm (hPs t) (hPP t) (hXb t) (hδ2 t) hZn

end Killing
