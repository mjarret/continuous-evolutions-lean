/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDriftIdentify
public import RoundedClocksExt.AllOrdersEigenstate
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Target G3: the drift numbers sum to zero at every order

normalform.tex, sec:discretenf, "The trace of the drift". The determinant of the rounded clock is explicit,
`det V = exp(−i(Σ_k tr H(k/N) + (tr H(1) − tr H(0))/2))`, and so is the determinant of the true evolution
(Liouville's formula, `det U(1) = exp(−iT ∫₀¹ tr H)`). At flat ends the trapezoid sum equals `N∫ tr H` up to
`O(N^{-K})`. Taking determinants in the clock-versus-evolution estimate leaves `exp(−i Σ_n N^{1−n} Σ_p ω_p^{(n)})`,
and uniqueness of asymptotic phase coefficients gives

* `nfDrift_sum_eq_zero`: `Σ_p ω_p^{(n)} = 0` for `2 ≤ n ≤ K`.

Auxiliary: `hasFDerivAt_det_one` (Jacobi's formula at `1`), `hasDerivWithinAt_det` (along a curve),
`det_isEvolution` (Liouville's formula), `det_evol`.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Matrix Set
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}

local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem contDiff_det_mat : ContDiff ℝ ∞ (fun M : 𝕄 ↦ M.det) := by
  let E := (Matrix.ofLinearEquiv ℝ : (Fin d → Fin d → ℂ) ≃ₗ[ℝ] 𝕄).toContinuousLinearEquiv
  rw [contDiff_iff_contDiffAt]
  intro z
  exact contDiffAt_det fun i j ↦ ((contDiff_apply_apply ℝ ℂ i j).comp E.symm.contDiff).contDiffAt

/-- **Jacobi's formula at `1`:** the derivative of `det` at the identity is the trace. -/
theorem fderiv_det_one_apply (M : 𝕄) : fderiv ℝ (fun M : 𝕄 ↦ M.det) 1 M = M.trace := by
  have hdiff : DifferentiableAt ℝ (fun M : 𝕄 ↦ M.det) 1 :=
    (contDiff_det_mat.differentiable (by simp)).differentiableAt
  have hγ : HasDerivAt (fun r : ℝ ↦ (1 : 𝕄) + r • M) M 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const M).const_add (1 : 𝕄)
  have h1 : HasDerivAt (fun r : ℝ ↦ ((1 : 𝕄) + r • M).det) (fderiv ℝ (fun M : 𝕄 ↦ M.det) 1 M) 0 := by
    have := hdiff.hasFDerivAt
    rw [show (1 : 𝕄) = (1 : 𝕄) + (0 : ℝ) • M by simp] at this
    simpa using this.comp_hasDerivAt (0 : ℝ) hγ
  set Q : Polynomial ℂ := (1 + (Polynomial.X : Polynomial ℂ) • M.map Polynomial.C).det.divX.divX
  have e : (fun r : ℝ ↦ ((1 : 𝕄) + r • M).det) =
      fun r : ℝ ↦ 1 + M.trace * (r : ℂ) + Q.eval (r : ℂ) * (r : ℂ) ^ 2 := by
    funext r
    rw [← Matrix.det_one_add_smul, Complex.coe_smul]
  have h2 : HasDerivAt (fun r : ℝ ↦ 1 + M.trace * (r : ℂ) + Q.eval (r : ℂ) * (r : ℂ) ^ 2) M.trace 0 := by
    have hr : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
    have hQ : HasDerivAt (fun r : ℝ ↦ Q.eval (r : ℂ)) (Q.derivative.eval ((0 : ℝ) : ℂ)) 0 :=
      (Q.hasDerivAt ((0 : ℝ) : ℂ)).comp_ofReal
    have := ((hr.const_mul M.trace).const_add 1).add (hQ.mul (hr.pow 2))
    simpa using this
  rw [e] at h1
  exact h1.unique h2

/-- **Jacobi's formula along a curve.** If `X U(t) = 1`, then `(det U)' = det U(t) · tr(X U')`. -/
theorem hasDerivWithinAt_det {U : ℝ → 𝕄} {U' X : 𝕄} {S : Set ℝ} {t : ℝ} (hU : HasDerivWithinAt U U' S t)
    (hX : X * U t = 1) : HasDerivWithinAt (fun s ↦ (U s).det) ((U t).det * (X * U').trace) S t := by
  have hX' : U t * X = 1 := mul_eq_one_comm.mp hX
  have hW : HasDerivWithinAt (fun s ↦ X * U s) (X * U') S t := by
    simpa using (hasDerivWithinAt_const t S X).mul hU
  have hdiff : DifferentiableAt ℝ (fun M : 𝕄 ↦ M.det) (X * U t) :=
    (contDiff_det_mat.differentiable (by simp)).differentiableAt
  have hc := hdiff.hasFDerivAt.comp_hasDerivWithinAt t hW
  rw [hX, fderiv_det_one_apply] at hc
  have e : (fun s ↦ (U s).det) = fun s ↦ (U t).det * ((fun M : 𝕄 ↦ M.det) ∘ fun s ↦ X * U s) s := by
    funext s
    simp only [Function.comp_apply, ← Matrix.det_mul, ← Matrix.mul_assoc, hX', Matrix.one_mul]
  rw [e]
  exact hc.const_mul _

/-- **Liouville's formula** for an evolution: `det U(b) = exp(−i ∫_a^b tr K)`. -/
theorem det_isEvolution {K U : ℝ → 𝕄} {a b : ℝ} (hab : a ≤ b) (hK : ContinuousOn K (Icc a b))
    (hU : IsEvolution K U a b) : (U b).det = Complex.exp (-I * ∫ t in a..b, (K t).trace) := by
  obtain ⟨hUc, hUa, hUu, S, hS, hUd⟩ := hU
  have htr : ContinuousOn (fun t ↦ (K t).trace) (Icc a b) :=
    (Matrix.traceLinearMap (Fin d) ℂ ℂ).toContinuousLinearMap.continuous.comp_continuousOn hK
  set G : ℝ → ℂ := fun s ↦ ∫ t in a..s, (K t).trace with hG
  have hGc : ContinuousOn G (Icc a b) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := MeasureTheory.volume)
      (a := a) (b := b) (f := fun t ↦ (K t).trace) (by rw [uIcc_of_le hab]; exact htr.integrableOn_Icc)
    rwa [uIcc_of_le hab] at this
  set f : ℝ → ℂ := fun s ↦ (U s).det * Complex.exp (I * G s) with hf
  have hdetc : ContinuousOn (fun s ↦ (U s).det) (Icc a b) :=
    contDiff_det_mat.continuous.comp_continuousOn hUc
  have hfc : ContinuousOn f (Icc a b) :=
    hdetc.mul (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hGc))
  have hderiv : ∀ x ∈ Ioo a b \ S, HasDerivAt f 0 x := by
    rintro x ⟨hx, hxS⟩
    have hxI : x ∈ Icc a b := Ioo_subset_Icc_self hx
    have hnhds : Icc a b ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hUx : HasDerivAt U (-I • (K x * U x)) x := (hUd x hxI hxS).hasDerivAt hnhds
    have hD := (hasDerivWithinAt_det hUx.hasDerivWithinAt (hUu x hxI) (S := univ)).hasDerivAt
      Filter.univ_mem
    have htrx : (star (U x) * (-I • (K x * U x))).trace = -I * (K x).trace := by
      rw [Matrix.mul_smul, Matrix.trace_smul, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
        ← Matrix.mul_assoc, mul_eq_one_comm.mp (hUu x hxI), Matrix.one_mul, smul_eq_mul]
    rw [htrx] at hD
    have hGx : HasDerivAt G (K x).trace x := by
      refine intervalIntegral.integral_hasDerivAt_right
        ((htr.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le) ?_
        ((htr x hxI).continuousAt hnhds)
      exact (htr.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx
    have hE := ((hGx.const_mul I).cexp)
    refine (hD.mul hE).congr_deriv ?_
    ring
  have key : f b = f a := by
    have := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le f (fun _ ↦ (0 : ℂ))
      hab hS hfc hderiv (by simp)
    simp only [intervalIntegral.integral_zero] at this
    exact (sub_eq_zero.mp this.symm)
  have hfa : f a = 1 := by simp [hf, hG, hUa]
  rw [hfa] at key
  have : Complex.exp (I * G b) * Complex.exp (-I * G b) = 1 := by
    rw [← Complex.exp_add]; simp
  calc (U b).det = f b * Complex.exp (-I * G b) := by
        simp only [hf]; rw [mul_assoc, this, mul_one]
    _ = _ := by rw [key, one_mul]

/-- `det e^{-iuG} = exp(−iu tr G)` for Hermitian `G` and `u ≥ 0`. -/
theorem det_evol_of_nonneg {G : 𝕄} (hG : G.IsHermitian) {u : ℝ} (hu : 0 ≤ u) :
    (evol G u).det = Complex.exp (-I * u * G.trace) := by
  have h := det_isEvolution hu continuousOn_const (isEvolution_evol_sub hG 0 u)
  simp only [sub_zero, intervalIntegral.integral_const, Complex.real_smul] at h
  rw [h]
  congr 1
  ring

/-- `det e^{iuG} = exp(iu tr G)` for Hermitian `G` and `u ≥ 0`. -/
theorem det_evol_neg {G : 𝕄} (hG : G.IsHermitian) {u : ℝ} (hu : 0 ≤ u) :
    (evol G (-u)).det = Complex.exp (I * u * G.trace) := by
  have h := congrArg Matrix.det (evol_add G u (-u))
  rw [add_neg_cancel, evol_zero, Matrix.det_one, Matrix.det_mul, det_evol_of_nonneg hG hu] at h
  have h2 : Complex.exp (-I * u * G.trace) * Complex.exp (I * u * G.trace) = 1 := by
    rw [← Complex.exp_add]; ring_nf; simp
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) (h.symm.trans h2.symm)

/-- The determinant of a product of unit steps. -/
theorem det_pieceProduct_one {G : ℕ → 𝕄} : ∀ n : ℕ, (∀ j < n, (G j).IsHermitian) →
    (pieceProduct (fun _ ↦ 1) G n).det = Complex.exp (-I * ∑ k ∈ Finset.range n, (G k).trace)
  | 0, _ => by simp [pieceProduct]
  | n + 1, h => by
    rw [pieceProduct, Matrix.det_mul, det_evol_of_nonneg (h n (Nat.lt_succ_self n)) zero_le_one,
      det_pieceProduct_one n (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)), Finset.sum_range_succ, ← Complex.exp_add]
    congr 1
    push_cast
    ring

/-- **The determinant of the rounded clock:**
`det V = exp(−i(Σ_{k<T} tr H(k/T) + (tr H(1) − tr H(0))/2))`. -/
theorem det_roundedClock (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) {T : ℕ} (hT : 1 ≤ T) :
    (roundedClock H T).det = Complex.exp (-I * (∑ k ∈ Finset.range T, (H ((k : ℝ) / T)).trace +
      ((H 1).trace - (H 0).trace) / 2)) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hP := det_pieceProduct_one (G := fun j : ℕ ↦ H ((j : ℝ) / T)) T fun j hj ↦
    hH _ ⟨by positivity, (div_le_one hTpos).mpr (by exact_mod_cast hj.le)⟩
  simp only [roundedClock, unitProduct]
  rw [Matrix.det_mul, Matrix.det_mul, det_evol_of_nonneg (hH 1 h1) (by norm_num : (0 : ℝ) ≤ 1 / 2),
    det_evol_neg (hH 0 h0) (by norm_num : (0 : ℝ) ≤ 1 / 2), hP, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `det` is Lipschitz on every ball. -/
theorem det_lipschitz (R : ℝ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ X Y : 𝕄, ‖X‖ ≤ R → ‖Y‖ ≤ R → ‖X.det - Y.det‖ ≤ L * ‖X - Y‖ := by
  obtain ⟨L, hL⟩ := (contDiff_det_mat (d := d)).contDiffOn.exists_lipschitzOnWith (s := Metric.closedBall 0 R)
    (by simp) (convex_closedBall 0 R) (isCompact_closedBall 0 R)
  exact ⟨L, L.2, fun X Y hX hY ↦ hL.norm_sub_le (by simpa using hX) (by simpa using hY)⟩

/-- The trace as a real continuous linear map. -/
def traceCLM : 𝕄 →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap ((Matrix.traceLinearMap (Fin d) ℂ ℂ).restrictScalars ℝ)

theorem traceCLM_apply (M : 𝕄) : traceCLM M = M.trace := rfl

/-- **Trapezoid rule for the trace at flat ends.** -/
theorem trace_trapezoid {F : ℝ → 𝕄} (hF : ContDiff ℝ ∞ F) (hflat0 : ∀ j, 1 ≤ j → iteratedDeriv j F 0 = 0)
    (hflat1 : ∀ j, 1 ≤ j → iteratedDeriv j F 1 = 0) (m : ℕ) :
    ∃ C, ∀ N : ℕ, 0 < N →
      ‖∑ k ∈ Finset.range N, (F ((k : ℝ) / N)).trace + ((F 1).trace - (F 0).trace) / 2 -
          (N : ℂ) * ∫ x in (0 : ℝ)..1, (F x).trace‖ ≤ C / (N : ℝ) ^ m := by
  have h := trapezoid_flat (f := fun s ↦ traceCLM (F s)) ((traceCLM : 𝕄 →L[ℝ] ℂ).contDiff.comp hF) m fun j hj _ ↦ by
    rw [iteratedDeriv_clm_comp traceCLM hF, iteratedDeriv_clm_comp traceCLM hF, hflat1 j hj, hflat0 j hj]
  simpa only [traceCLM_apply] using h

/-- `Σ_{n ∈ (1, K]} g(n) = Σ_{j < K} [j ≠ 0] g(j+1)`. -/
theorem sum_Ioc_one_eq_range (K : ℕ) (g : ℕ → ℂ) :
    ∑ n ∈ Finset.Ioc 1 K, g n = ∑ j ∈ Finset.range K, (if j = 0 then 0 else g (j + 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih]
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp
    · rw [if_neg (by omega), Finset.sum_Ioc_succ_top (by omega : 1 ≤ K)]

/-- **Target G3: the drift numbers sum to zero at every order.** Assume `H` is Hermitian and `C^∞` on
`[0,1]`, non-aliased (the cell average is invertible), flat at both ends, with simple spectrum, and `K ≥ 2`.
For the parallel eigenframe `B` of the clock-versus-evolution estimate, `Σ_p ω_p^{(n)} = 0` for `2 ≤ n ≤ K`.
Proof: determinants. `det V` and `det U(1)` are explicit (`det_roundedClock`, `det_isEvolution`), they agree
up to `O(T^{-K})` at flat ends (trapezoid rule for `tr H`), and the estimate leaves the factor
`exp(−i Σ_n T^{1−n} Σ_p ω_p^{(n)})`; uniqueness of asymptotic phase coefficients concludes. -/
theorem nfDrift_sum_eq_zero (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s))) (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0)
    (hsimple : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), Function.Injective (hH s hs).eigenvalues) {K : ℕ} (hK : 2 ≤ K) :
    ∃ B : ℝ → 𝕄, ContDiffOn ℝ ∞ B (Icc 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1, star (B s) * B s = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, H s * B s = B s * diagonal (fun p ↦ ((sortedEig H p s : ℝ) : ℂ))) ∧
      (∃ C : ℝ, ∀ T : ℕ, 2 ≤ T → ∀ Y U : ℝ → 𝕄,
        IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • corrGen H (PhiOn (Icc 0 1) H) K (1 / T) s) Y 0 1 →
        IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • H s) U 0 1 →
        ‖roundedClock H T - U 1 * (B 0 * diagonal (fun p ↦ Complex.exp (-I * ∑ n ∈ Finset.Ioc 1 K,
            (((T : ℝ)⁻¹ ^ (n - 1) : ℝ) : ℂ) * nfDrift (sortedEig H) B (PhiOn (Icc 0 1) H) p n)) * star (B 0))‖ ≤
          C / (T : ℝ) ^ K) ∧
      ∀ n ∈ Finset.Icc 2 K, ∑ p, nfDrift (sortedEig H) B (PhiOn (Icc 0 1) H) p n = 0 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hI : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  obtain ⟨B, hB, hBu, hHB, C, hC⟩ :=
    nf_clock_fixed_flat_simple H hH hunit hsm hflat0 hflat1 hsimple (by omega : 1 ≤ K)
  refine ⟨B, hB, hBu, hHB, ⟨C, hC⟩, ?_⟩
  -- a smooth flat extension `F` of `H`
  obtain ⟨-, -, -, -, lam, hlam, -, B', hB'c, hB'u, hB'H, -⟩ :=
    nfDrift_eq_discrete H hH hunit hsm hflat0 hflat1 hsimple hK
  set F : ℝ → 𝕄 := fun s ↦ B' s * diagonal (fun p ↦ (lam p s : ℂ)) * (B' s)ᴴ with hFdef
  have hFH : EqOn F H (Icc 0 1) := fun s hs ↦ hB'H s hs
  have hF : ContDiff ℝ ∞ F := by
    simp only [hFdef]
    refine (hB'c.mul ?_).mul (contDiff_star_mat hB'c)
    rw [dnf_contDiff_iff_entry]
    intro j l
    simp only [diagonal_apply]
    by_cases h : j = l
    · subst h; simp only [if_true]; exact Complex.ofRealCLM.contDiff.comp (hlam j)
    · simp only [if_neg h]; exact contDiff_const
  have hFflat : ∀ s₀ ∈ ({0, 1} : Set ℝ), ∀ j, 1 ≤ j → iteratedDeriv j F s₀ = 0 := by
    intro s₀ hs₀ j hj
    have hs : s₀ ∈ Icc (0 : ℝ) 1 := by
      rcases hs₀ with rfl | rfl
      · exact h0
      · exact h1
    rw [← iteratedDerivWithin_eq_iteratedDeriv hI ((hF.of_le (by exact_mod_cast le_top)).contDiffAt) hs,
      iteratedDerivWithin_congr hFH hs]
    rcases hs₀ with rfl | rfl
    · exact hflat0 j hj
    · exact hflat1 j hj
  obtain ⟨C3, hC3⟩ := trace_trapezoid hF (hFflat 0 (by simp)) (hFflat 1 (by simp)) K
  obtain ⟨L, hL0, hL⟩ := det_lipschitz (d := d) (1 + |C|)
  -- evolutions exist
  have hUex : ∀ T : ℕ, ∃ U : ℝ → 𝕄, IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • H s) U 0 1 := by
    intro T
    obtain ⟨Y, hY⟩ := exists_evolution_corrGen H hH hunit hsm 0 T
    exact ⟨Y, by simpa [corrGen] using hY⟩
  choose Uf hUf using hUex
  set z : ℕ → ℂ := fun n ↦ ∑ p, nfDrift (sortedEig H) B (PhiOn (Icc 0 1) H) p n with hz
  set a : ℕ → ℂ := fun j ↦ if j = 0 then 0 else -z (j + 1) with ha
  have htrc : ContinuousOn (fun s ↦ (H s).trace) (Icc 0 1) :=
    traceCLM.continuous.comp_continuousOn hsm.continuousOn
  set N₀ : ℕ := max 2 ⌈|C3|⌉₊ with hN₀
  have key : ∀ N : ℕ, N₀ ≤ N →
      ‖Complex.exp (I * ∑ j ∈ Finset.range K, a j * ((((N : ℝ)⁻¹) ^ j : ℝ) : ℂ)) - 1‖ ≤
        (L * |C| + 2 * |C3|) * ((N : ℝ)⁻¹) ^ K := by
    intro N hN
    have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hNK : (1 : ℝ) ≤ (N : ℝ) ^ K := one_le_pow₀ hN1
    have hinvK : ((N : ℝ)⁻¹) ^ K = 1 / (N : ℝ) ^ K := by rw [inv_pow, one_div]
    obtain ⟨Y, hY⟩ := exists_evolution_corrGen H hH hunit hsm K N
    have hest := hC N hN2 Y (Uf N) hY (hUf N)
    set U1 := Uf N 1 with hU1
    set w : Fin d → ℂ := fun p ↦ ∑ n ∈ Finset.Ioc 1 K, (((N : ℝ)⁻¹ ^ (n - 1) : ℝ) : ℂ) *
      nfDrift (sortedEig H) B (PhiOn (Icc 0 1) H) p n with hw
    set W : 𝕄 := U1 * (B 0 * diagonal (fun p ↦ Complex.exp (-I * w p)) * star (B 0)) with hW
    -- determinants
    have hdetV := det_roundedClock H hH (by omega : 1 ≤ N)
    have hdetU : U1.det = Complex.exp (-I * ((N : ℂ) * ∫ s in (0 : ℝ)..1, (H s).trace)) := by
      rw [hU1, det_isEvolution zero_le_one (continuousOn_const.smul hsm.continuousOn) (hUf N)]
      congr 2
      simp only [Matrix.trace_smul, smul_eq_mul]
      rw [intervalIntegral.integral_const_mul]
      norm_cast
    have hU1u : star U1 * U1 = 1 := (hUf N).2.2.1 1 h1
    have hdetU1 : ‖U1.det‖ = 1 := by
      have e := congrArg Matrix.det hU1u
      rw [Matrix.det_mul, Matrix.det_one, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose] at e
      have := congrArg norm e
      rw [norm_mul, norm_star, norm_one] at this
      nlinarith [norm_nonneg U1.det]
    have hdetB : (star (B 0)).det * (B 0).det = 1 := by rw [← Matrix.det_mul, hBu 0 h0, Matrix.det_one]
    have hdetW : W.det = U1.det * Complex.exp (-I * ∑ p, w p) := by
      rw [hW, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Finset.mul_sum, Complex.exp_sum]
      congr 1
      rw [mul_comm, ← mul_assoc, hdetB, one_mul]
    -- the clock is unitary, so `W` is bounded
    have hVn : ‖roundedClock H N‖ ≤ 1 :=
      norm_le_one_of_star_mul_self (Unitary.star_mul_self_of_mem (roundedClock_mem_unitary H hH (by omega)))
    have hCN : C / (N : ℝ) ^ K ≤ |C| := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [le_abs_self C, abs_nonneg C]
    have hWn : ‖W‖ ≤ 1 + |C| := by
      have := norm_sub_norm_le W (roundedClock H N)
      rw [norm_sub_rev] at this
      linarith
    have hdiff := hL (roundedClock H N) W (by linarith [abs_nonneg C]) hWn
    -- the trapezoid sum of `tr H`
    have htrap := hC3 N (by omega)
    have hgrid : ∀ k ∈ Finset.range N, (F ((k : ℝ) / N)).trace = (H ((k : ℝ) / N)).trace := by
      intro k hk
      rw [hFH ⟨by positivity, (div_le_one hNpos).mpr (by exact_mod_cast (Finset.mem_range.mp hk).le)⟩]
    have hint : (∫ x in (0 : ℝ)..1, (F x).trace) = ∫ x in (0 : ℝ)..1, (H x).trace :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le zero_le_one] at hs
        simp only [hFH hs]
    rw [Finset.sum_congr rfl hgrid, hFH h0, hFH h1, hint] at htrap
    set u : ℂ := ∑ k ∈ Finset.range N, (H ((k : ℝ) / N)).trace + ((H 1).trace - (H 0).trace) / 2 -
      (N : ℂ) * ∫ x in (0 : ℝ)..1, (H x).trace with hu
    have hu1 : ‖-I * u‖ ≤ 1 := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
      refine htrap.trans ?_
      rw [div_le_one (by positivity)]
      have : |C3| ≤ N := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hN)
      nlinarith [le_abs_self C3, hN1, (le_self_pow₀ hN1 (by omega : K ≠ 0))]
    have hVU : (roundedClock H N).det = U1.det * Complex.exp (-I * u) := by
      rw [hdetV, hdetU, ← Complex.exp_add]
      congr 1
      rw [hu]
      ring
    -- the phase identity
    have hphase : I * ∑ j ∈ Finset.range K, a j * ((((N : ℝ)⁻¹) ^ j : ℝ) : ℂ) = -I * ∑ p, w p := by
      have hsw : ∑ p, w p = ∑ n ∈ Finset.Ioc 1 K, (((N : ℝ)⁻¹ ^ (n - 1) : ℝ) : ℂ) * z n := by
        simp only [hw, hz, Finset.mul_sum]
        exact Finset.sum_comm
      rw [hsw, sum_Ioc_one_eq_range K, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [ha]
      split_ifs with hj
      · simp
      · rw [show j + 1 - 1 = j by omega]
        push_cast
        ring
    rw [hphase]
    have hsplit : Complex.exp (-I * ∑ p, w p) - 1 =
        (W.det - (roundedClock H N).det) * (U1.det)⁻¹ + (Complex.exp (-I * u) - 1) := by
      have hU0 : U1.det ≠ 0 := by
        intro h; rw [h, norm_zero] at hdetU1; exact zero_ne_one hdetU1
      rw [hdetW, hVU]
      have e : (U1.det * Complex.exp (-I * ∑ p, w p) - U1.det * Complex.exp (-I * u)) * U1.det⁻¹ =
          Complex.exp (-I * ∑ p, w p) - Complex.exp (-I * u) := by
        rw [← mul_sub, mul_comm, ← mul_assoc, inv_mul_cancel₀ hU0, one_mul]
      rw [e]
      ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_inv, hdetU1, inv_one, mul_one, norm_sub_rev]
    have e2 := Complex.norm_exp_sub_one_le hu1
    have hun : ‖-I * u‖ = ‖u‖ := by rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    rw [hun] at e2
    have hest' : ‖roundedClock H N - W‖ ≤ |C| / (N : ℝ) ^ K :=
      hest.trans (div_le_div_of_nonneg_right (le_abs_self C) (by positivity))
    have t1 := hdiff.trans (mul_le_mul_of_nonneg_left hest' hL0)
    have t2 : 2 * ‖u‖ ≤ 2 * (|C3| / (N : ℝ) ^ K) := by
      gcongr
      exact htrap.trans (div_le_div_of_nonneg_right (le_abs_self C3) (by positivity))
    rw [hinvK]
    calc _ ≤ L * (|C| / (N : ℝ) ^ K) + 2 * (|C3| / (N : ℝ) ^ K) := add_le_add t1 (e2.trans t2)
      _ = _ := by ring
  obtain ⟨-, hzero⟩ := phase_coeff_unique_complex (n := K - 1) a (L * |C| + 2 * |C3|) N₀
    (by rw [show K - 1 + 1 = K by omega]; exact key)
  intro n hn
  rw [Finset.mem_Icc] at hn
  have := hzero (n - 1) (by omega) (by omega)
  simp only [ha, if_neg (show n - 1 ≠ 0 by omega), neg_eq_zero, show n - 1 + 1 = n by omega] at this
  exact this

end RoundedClocksExt
