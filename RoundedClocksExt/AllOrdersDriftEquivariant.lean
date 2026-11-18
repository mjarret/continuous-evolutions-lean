/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersCell

/-!
# Equivariance of the corrections (toward the order-3 drift of the precessing family, F3)

The corrections `Φₙ` of Definition 1 (`Phi`) are covariant under a constant unitary conjugation of the family
(`Phi_conj`) and under translation of the parameter (`Phi_shift`). Hence for a *rotating* family,
`H(s + a) = W(a) H(s) W(a)⋆` with `W(a)` unitary, every correction rotates with it (`Phi_rotating`):
`Φₙ(s) = W(s) Φₙ(0) W(s)⋆`. This is the first step of the Lean route to `ω^{(3)} ≠ 0` for the precessing family
`H(s) = R(s) uN R(s)⋆` (normalform.tex prop:oddprec): the corrections of the constant-rate family are determined by
their values at `s = 0`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- Conjugation `X ↦ W X W⋆` as a continuous real-linear map. -/
def conjL (W : 𝕄) : 𝕄 →L[ℝ] 𝕄 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ W * X * star W
      map_add' := fun X Y ↦ by simp [mul_add, add_mul]
      map_smul' := fun c X ↦ by simp }

theorem conjL_apply (W X : 𝕄) : conjL W X = W * X * star W := by
  rfl


theorem conj_conj_cancel {W : Matrix (Fin d) (Fin d) ℂ} (hW : star W * W = 1) (X : 𝕄) : star W * (W * X * star W) * W = X := by
  calc star W * (W * X * star W) * W = (star W * W) * X * (star W * W) := by simp only [mul_assoc]
    _ = X := by rw [hW, one_mul, mul_one]

theorem conj_mul_conj {W : Matrix (Fin d) (Fin d) ℂ} (hW : star W * W = 1) (X Y : 𝕄) :
    W * X * star W * (W * Y * star W) = W * (X * Y) * star W := by
  calc W * X * star W * (W * Y * star W) = W * X * (star W * W) * Y * star W := by simp only [mul_assoc]
    _ = W * (X * Y) * star W := by rw [hW, mul_one]; simp only [mul_assoc]

theorem deriv_conj {W : Matrix (Fin d) (Fin d) ℂ} (hW : star W * W = 1) (f : ℝ → 𝕄) (s : ℝ) :
    deriv (fun t ↦ W * f t * star W) s = W * deriv f s * star W := by
  have hfun : (fun t ↦ W * f t * star W) = conjL W ∘ f := funext fun t ↦ (conjL_apply W (f t)).symm
  by_cases hf : DifferentiableAt ℝ f s
  · rw [hfun, ((conjL W).hasFDerivAt.comp_hasDerivAt s hf.hasDerivAt).deriv, conjL_apply]
  · have hg : ¬ DifferentiableAt ℝ (fun t ↦ W * f t * star W) s := by
      intro h
      apply hf
      have h2 := (conjL (star W)).differentiableAt.comp s h
      have hf' : (conjL (star W) ∘ fun t ↦ W * f t * star W) = f := funext fun t ↦ by
        simp only [Function.comp_apply, conjL_apply, star_star]
        exact conj_conj_cancel hW (f t)
      rwa [hf'] at h2
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hg]
    simp

theorem iteratedDeriv_conj {W : Matrix (Fin d) (Fin d) ℂ} (hW : star W * W = 1) (f : ℝ → 𝕄) :
    ∀ k, iteratedDeriv k (fun t ↦ W * f t * star W) = fun t ↦ W * iteratedDeriv k f t * star W
  | 0 => by simp
  | k + 1 => by
    rw [iteratedDeriv_succ, iteratedDeriv_conj hW f k, iteratedDeriv_succ]
    exact funext fun s ↦ deriv_conj hW _ s

theorem evol_conj_left {W : Matrix (Fin d) (Fin d) ℂ} (hW' : W * star W = 1) (G : 𝕄) (u : ℝ) :
    evol (W * G * star W) u = W * evol G u * star W := by
  have hu : IsUnit W := IsUnit.of_mul_eq_one (star W) hW'
  have hinv : W⁻¹ = star W := Matrix.inv_eq_right_inv hW'
  rw [evol, evol, show u • (-I • (W * G * star W)) = W * (u • (-I • G)) * W⁻¹ by
    rw [hinv]; simp, Matrix.exp_conj _ _ hu, hinv]

theorem conjH_conj {W : Matrix (Fin d) (Fin d) ℂ} (hW : star W * W = 1) (hW' : W * star W = 1) (G X : 𝕄) (τ : ℝ) :
    conjH (W * G * star W) (W * X * star W) τ = W * conjH G X τ * star W := by
  simp only [conjH, evol_conj_left hW', conj_mul_conj hW]

theorem cellAvgL_conj {W : Matrix (Fin d) (Fin d) ℂ} (hW : star W * W = 1) (hW' : W * star W = 1) (G : 𝕄) :
    cellAvgL (W * G * star W) = conjL W * cellAvgL G * conjL (star W) := by
  refine ContinuousLinearMap.ext fun X ↦ ?_
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, cellAvgL_apply, cellAvgL_apply, conjL_apply,
    conjL_apply, star_star]
  have hX : X = W * (star W * X * W) * star W := by
    calc X = (W * star W) * X * (W * star W) := by rw [hW', one_mul, mul_one]
      _ = W * (star W * X * W) * star W := by simp only [mul_assoc]
  conv_lhs => rw [hX]
  unfold cellAvg
  simp only [conjH_conj hW hW']
  have h := (conjL W).intervalIntegral_comp_comm (μ := volume) (a := -1 / 2) (b := 1 / 2)
    ((continuous_conjH G (star W * X * W)).intervalIntegrable _ _)
  simpa only [conjL_apply] using h

theorem ring_inverse_conj {R : Type*} [MonoidWithZero R] {C C' A : R}
    (h1 : C * C' = 1) (h2 : C' * C = 1) : Ring.inverse (C * A * C') = C * Ring.inverse A * C' := by
  let c : Rˣ := ⟨C, C', h1, h2⟩
  by_cases hA : IsUnit A
  · obtain ⟨u, rfl⟩ := hA
    have hc : C * (u : R) * C' = ((c * u * c⁻¹ : Rˣ) : R) := rfl
    rw [hc, Ring.inverse_unit, Ring.inverse_unit, show (c * u * c⁻¹)⁻¹ = c * u⁻¹ * c⁻¹ by group]
    rfl
  · have hB : ¬ IsUnit (C * A * C') := fun h ↦ hA (by
      have hA' : A = C' * (C * A * C') * C := by
        rw [show C' * (C * A * C') * C = (C' * C) * A * (C' * C) by simp only [mul_assoc], h2, one_mul, mul_one]
      rw [hA']
      exact ((c⁻¹).isUnit.mul h).mul c.isUnit)
    rw [Ring.inverse_non_unit _ hA, Ring.inverse_non_unit _ hB]
    simp

theorem cellAvgInv_conj {W : Matrix (Fin d) (Fin d) ℂ} (hW : star W * W = 1) (hW' : W * star W = 1) (G Y : 𝕄) :
    cellAvgInv (W * G * star W) (W * Y * star W) = W * cellAvgInv G Y * star W := by
  have h1 : conjL W * conjL (star W) = 1 := by
    refine ContinuousLinearMap.ext fun X ↦ ?_
    simp only [ContinuousLinearMap.mul_apply, conjL_apply, star_star, ContinuousLinearMap.one_apply]
    simpa using conj_conj_cancel (W := star W) (by rw [star_star]; exact hW') X
  have h2 : conjL (star W) * conjL W = 1 := by
    refine ContinuousLinearMap.ext fun X ↦ ?_
    simp only [ContinuousLinearMap.mul_apply, conjL_apply, star_star, ContinuousLinearMap.one_apply]
    exact conj_conj_cancel hW X
  rw [cellAvgInv, cellAvgL_conj hW hW', ring_inverse_conj h1 h2]
  simp only [ContinuousLinearMap.mul_apply, conjL_apply, star_star, conj_conj_cancel hW, cellAvgInv]

/-! ### The corrections under conjugation and translation -/

theorem vCoeff_conj {W : Matrix (Fin d) (Fin d) ℂ} (hW : star W * W = 1) (H : ℝ → 𝕄) (Φ Φ' : ℕ → ℝ → 𝕄)
    (hΦ : ∀ l, Φ' l = fun t ↦ W * Φ l t * star W) (m : ℕ) (s τ : ℝ) :
    vCoeff (fun t ↦ W * H t * star W) Φ' m s τ = W * vCoeff H Φ m s τ * star W := by
  simp only [vCoeff, hΦ, iteratedDeriv_conj hW, Matrix.mul_add, Matrix.add_mul, Finset.mul_sum, Finset.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul]

theorem dyson_conj {W : Matrix (Fin d) (Fin d) ℂ} (hW : star W * W = 1) (hW' : W * star W = 1) (H : ℝ → 𝕄) (Φ Φ' : ℕ → ℝ → 𝕄)
    (hΦ : ∀ l, Φ' l = fun t ↦ W * Φ l t * star W) (s : ℝ) :
    ∀ q τ, dyson (fun t ↦ W * H t * star W) Φ' s q τ = W * dyson H Φ s q τ * star W := by
  have hu : ∀ m τ, uCoeff (fun t ↦ W * H t * star W) Φ' m s τ = W * uCoeff H Φ m s τ * star W := fun m τ ↦ by
    simp only [uCoeff, vCoeff_conj hW H Φ Φ' hΦ, conjH_conj hW hW']
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro τ
    cases q with
    | zero => rw [dyson_zero, dyson_zero, mul_one, hW']
    | succ q =>
      rw [dyson_succ, dyson_succ]
      have hint : ∀ σ, (∑ m ∈ Finset.range (q + 1),
          uCoeff (fun t ↦ W * H t * star W) Φ' (m + 1) s σ * dyson (fun t ↦ W * H t * star W) Φ' s (q - m) σ) =
          conjL W (∑ m ∈ Finset.range (q + 1), uCoeff H Φ (m + 1) s σ * dyson H Φ s (q - m) σ) := fun σ ↦ by
        rw [conjL_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [hu, ih (q - m) (by have := Finset.mem_range.mp hm; omega), conj_mul_conj hW]
      simp only [hint]
      have hI : IntervalIntegrable (fun σ ↦ ∑ m ∈ Finset.range (q + 1), uCoeff H Φ (m + 1) s σ * dyson H Φ s (q - m) σ)
          volume (-1 / 2) τ :=
        Continuous.intervalIntegrable (continuous_finset_sum _
          fun m _ ↦ (continuous_uCoeff H Φ (m + 1) s).mul (continuous_dyson H Φ s (q - m))) _ _
      rw [(conjL W).intervalIntegral_comp_comm hI, conjL_apply, Matrix.mul_smul, Matrix.smul_mul]

/-- **Constant unitary covariance of the corrections**: `Φₙ[W H W⋆] = W Φₙ[H] W⋆`. -/
theorem Phi_conj {W : Matrix (Fin d) (Fin d) ℂ} (hW : star W * W = 1) (hW' : W * star W = 1) (H : ℝ → 𝕄) :
    ∀ n, Phi (fun t ↦ W * H t * star W) n = fun t ↦ W * Phi H n t * star W := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    funext s
    cases n with
    | zero => rw [Phi, Phi]; simp
    | succ n =>
      have ht : ∀ l, truncPhi (fun t ↦ W * H t * star W) (n + 1) l = fun t ↦ W * truncPhi H (n + 1) l t * star W :=
        fun l ↦ by
          unfold truncPhi
          split_ifs with h
          · exact ih l h
          · funext t; simp
      rw [Phi_succ, Phi_succ, cellCoeff, cellCoeff, dyson_conj hW hW' H _ _ ht, cellAvgInv_conj hW hW',
        Matrix.mul_smul, Matrix.smul_mul]

theorem dyson_shift (H : ℝ → 𝕄) (Φ Φ' : ℕ → ℝ → 𝕄) (a : ℝ) (hΦ : ∀ l, Φ' l = fun t ↦ Φ l (t + a)) (s : ℝ) :
    dyson (fun t ↦ H (t + a)) Φ' s = dyson H Φ (s + a) := by
  have hu : (fun m τ ↦ uCoeff (fun t ↦ H (t + a)) Φ' m s τ) = fun m τ ↦ uCoeff H Φ m (s + a) τ := by
    funext m τ
    simp only [uCoeff, vCoeff, hΦ, iteratedDeriv_comp_add_const]
  unfold dyson
  rw [hu]

/-- **Translation covariance of the corrections**: `Φₙ[H(· + a)](s) = Φₙ[H](s + a)`. -/
theorem Phi_shift (H : ℝ → 𝕄) (a : ℝ) : ∀ n, Phi (fun t ↦ H (t + a)) n = fun t ↦ Phi H n (t + a) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    funext s
    cases n with
    | zero => rw [Phi, Phi]
    | succ n =>
      have ht : ∀ l, truncPhi (fun t ↦ H (t + a)) (n + 1) l = fun t ↦ truncPhi H (n + 1) l (t + a) := fun l ↦ by
        unfold truncPhi
        split_ifs with h
        all_goals first | exact ih l h | rfl
      rw [Phi_succ, Phi_succ, cellCoeff, cellCoeff, dyson_shift H _ _ a ht]

/-- **Rotating families.** If `H(s + a) = W(a) H(s) W(a)⋆` with `W(a)` unitary, every correction rotates with the
family: `Φₙ(s + a) = W(a) Φₙ(s) W(a)⋆`. -/
theorem Phi_rotating {H : ℝ → 𝕄} {Wf : ℝ → 𝕄} (hW : ∀ a, star (Wf a) * Wf a = 1) (hW' : ∀ a, Wf a * star (Wf a) = 1)
    (hrot : ∀ s a, H (s + a) = Wf a * H s * star (Wf a)) (n : ℕ) (s a : ℝ) :
    Phi H n (s + a) = Wf a * Phi H n s * star (Wf a) := by
  have h := congrFun (Phi_shift H a n) s
  rw [show (fun t ↦ H (t + a)) = fun t ↦ Wf a * H t * star (Wf a) from funext fun t ↦ hrot t a,
    Phi_conj (hW a) (hW' a)] at h
  exact h.symm

/-- For a rotating family the corrections are determined by their values at `s = 0`. -/
theorem Phi_rotating_zero {H : ℝ → 𝕄} {Wf : ℝ → 𝕄} (hW : ∀ a, star (Wf a) * Wf a = 1)
    (hW' : ∀ a, Wf a * star (Wf a) = 1) (hrot : ∀ s a, H (s + a) = Wf a * H s * star (Wf a)) (n : ℕ) (s : ℝ) :
    Phi H n s = Wf s * Phi H n 0 * star (Wf s) := by
  simpa using Phi_rotating hW hW' hrot n 0 s

end RoundedClocksExt
