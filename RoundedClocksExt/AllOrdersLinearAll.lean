/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersLinear

/-!
# All orders: linear response at every order (Proposition `lin`)

Proposition `lin` of `analysis/higher-order/allorders.tex`: for `H = H₀ + δ h(s)` with constant `H₀`,
`Φₙ = δ (-i)ⁿ/n! (κ̂⁽ⁿ⁾/κ̂)(ad_{H₀}) h⁽ⁿ⁾ + O(δ²)`, read as the derivative in `δ` at `δ = 0`:

  `d/dδ|₀ Φₙ[H₀ + δh](s) = (-i)ⁿ/n! (κ̂⁽ⁿ⁾/κ̂)(ad_{H₀}) h⁽ⁿ⁾(s)`,  `κ̂ = 1/S`,  `S(x) = ∫_{-1/2}^{1/2} e^{iτx} dτ`.

Route.
* Scalar layer: `cellSincD k = S⁽ᵏ⁾ = ∫ (iτ)^k e^{iτx}` (`iteratedDeriv_cellSinc`), `kappaHat = 1/S`, and the
  Leibniz identity for `S κ̂ = 1` on `|x| < 2π` (`sum_kappaHat_cellSincD`), which gives the one-step
  recursion `linCoeff_succ` for the multiplier `linCoeff n x = (-i)ⁿ/n! κ̂⁽ⁿ⁾(x)/κ̂(x)`.
* The linearized recursion `linRec` (the recursion of `Phi` with `H ↦ h`, `κ̂(ad_H) ↦ κ̂(ad_{H₀})`,
  only the single-generator word kept) has the closed form `linRec_eq_adFunC`.
* Analytic layer: `Φₙ[H₀ + δh](s) = δ · G_n(δ, s)` exactly, where `G_n` (`linG`) is a surrogate recursion built
  with a globally smooth map `ι` that agrees with `Ring.inverse` near `S(ad_{H₀})` (`exists_smooth_inverse_near`).
  `G_n` is jointly `C^∞` in `(δ, s)` (`contDiff_linG`), equals `Φₙ/δ` wherever `ι` is the true inverse
  (`Phi_linFam_eq_linG`), and `G_n(0, ·) = linRec n` (`linG_zero_eq_linRec`).
* `linear_response`: the derivative statement, for every `n ≥ 1` and every `s`; `linear_response_isBigO`: the
  note's form `Φₙ = δ gₙ + O(δ²)`; `Phi_linFam_zero`: `Φₙ[H₀] = 0`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

/-! ## The derivatives of `S` as moments -/

/-- `S⁽ᵏ⁾(x) = ∫_{-1/2}^{1/2} (iτ)^k e^{iτx} dτ`. -/
def cellSincD (k : ℕ) (x : ℝ) : ℂ :=
  ∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (I * τ) ^ k * Complex.exp (I * τ * x)

theorem cellSincD_zero : cellSincD 0 = cellSinc := by
  funext x; simp [cellSincD, cellSinc]

theorem continuous_cellSincD_integrand (k : ℕ) (x : ℝ) :
    Continuous fun τ : ℝ ↦ (I * τ) ^ k * Complex.exp (I * τ * x) := by fun_prop

theorem hasDerivAt_cellSincD (k : ℕ) (x : ℝ) :
    HasDerivAt (cellSincD k) (cellSincD (k + 1) x) x := by
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun (y : ℝ) (τ : ℝ) ↦ (I * τ) ^ k * Complex.exp (I * τ * y))
    (F' := fun (y : ℝ) (τ : ℝ) ↦ (I * τ) ^ (k + 1) * Complex.exp (I * τ * y))
    (x₀ := x) (s := univ) (a := -1 / 2) (b := 1 / 2) (bound := fun _ ↦ (1 : ℝ)) univ_mem ?_ ?_ ?_ ?_ ?_ ?_
  · exact key.2
  · exact Eventually.of_forall fun y ↦ (continuous_cellSincD_integrand k y).aestronglyMeasurable
  · exact (continuous_cellSincD_integrand k x).intervalIntegrable _ _
  · exact (continuous_cellSincD_integrand (k + 1) x).aestronglyMeasurable
  · refine Eventually.of_forall fun τ hτ y _ ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_exp]
    have hre : (I * τ * (y : ℂ)).re = 0 := by simp
    rw [hre, Real.exp_zero, mul_one]
    refine pow_le_one₀ (norm_nonneg _) ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [Set.uIoc_of_le (by norm_num)] at hτ
    exact abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun τ _ y _ ↦ ?_
    have h1 : HasDerivAt (fun y : ℝ ↦ I * τ * (y : ℂ)) (I * τ) y := by
      simpa using ((hasDerivAt_id y).ofReal_comp).const_mul (I * τ)
    have h3 := (h1.cexp).const_mul ((I * τ) ^ k)
    convert h3 using 1
    ring

theorem iteratedDeriv_cellSinc (k : ℕ) : iteratedDeriv k cellSinc = cellSincD k := by
  induction k with
  | zero => rw [iteratedDeriv_zero, cellSincD_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    exact (hasDerivAt_cellSincD k x).deriv

theorem contDiff_cellSinc : ContDiff ℝ ∞ cellSinc := by
  have hG : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Complex.exp (I * p.2 * p.1)) :=
    (Complex.contDiff_exp (𝕜 := ℝ)).comp
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).mul
        (Complex.ofRealCLM.contDiff.comp contDiff_fst))
  exact contDiff_parametric_integral hG (-1 / 2) (1 / 2)

/-- `κ̂ = 1/S`. -/
def kappaHat (x : ℝ) : ℂ := (cellSinc x)⁻¹

theorem contDiffAt_kappaHat {x : ℝ} (hx : |x| < 2 * π) : ContDiffAt ℝ ∞ kappaHat x :=
  contDiff_cellSinc.contDiffAt.inv (cellSinc_ne_zero hx)

theorem kappaHat_mul_cellSinc_eventually {x : ℝ} (hx : |x| < 2 * π) :
    (fun y ↦ kappaHat y * cellSinc y) =ᶠ[𝓝 x] fun _ ↦ (1 : ℂ) := by
  have hopen : IsOpen {y : ℝ | |y| < 2 * π} := isOpen_lt continuous_abs continuous_const
  filter_upwards [hopen.mem_nhds hx] with y hy
  exact inv_mul_cancel₀ (cellSinc_ne_zero hy)

/-- **Leibniz for `S κ̂ = 1`:** `Σ_{l=0}^{N+1} κ̂⁽ˡ⁾/l! · S⁽ᴺ⁺¹⁻ˡ⁾/(N+1-l)! = 0` on `|x| < 2π`. -/
theorem sum_kappaHat_cellSincD {x : ℝ} (hx : |x| < 2 * π) (N : ℕ) :
    ∑ l ∈ Finset.range (N + 2), iteratedDeriv l kappaHat x / l.factorial *
      (cellSincD (N + 1 - l) x / (N + 1 - l).factorial) = 0 := by
  have h1 : iteratedDeriv (N + 1) (fun y ↦ kappaHat y * cellSinc y) x = 0 := by
    rw [(kappaHat_mul_cellSinc_eventually hx).iteratedDeriv_eq, iteratedDeriv_const]
    simp
  rw [iteratedDeriv_fun_mul ((contDiffAt_kappaHat hx).of_le (natCast_le_infty _))
    (contDiff_cellSinc.contDiffAt.of_le (natCast_le_infty _))] at h1
  simp_rw [iteratedDeriv_cellSinc] at h1
  have hfac : ∀ i ∈ Finset.range (N + 2),
      (((N + 1).choose i : ℕ) : ℂ) * iteratedDeriv i kappaHat x * cellSincD (N + 1 - i) x =
        ((N + 1).factorial : ℂ) * (iteratedDeriv i kappaHat x / i.factorial *
          (cellSincD (N + 1 - i) x / (N + 1 - i).factorial)) := by
    intro i hi
    have hi' : i ≤ N + 1 := by have := Finset.mem_range.mp hi; omega
    have hc : ((((N + 1).choose i : ℕ) : ℂ) * (i.factorial : ℂ)) * ((N + 1 - i).factorial : ℂ) =
        ((N + 1).factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
    rw [← hc]
    have h2 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
    have h3 : ((N + 1 - i).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    field_simp
  rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum] at h1
  exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast Nat.factorial_ne_zero _)

/-- The linear-response multiplier `(-i)ⁿ/n! · κ̂⁽ⁿ⁾(x)/κ̂(x)` (with `1/κ̂ = S`). -/
def linCoeff (n : ℕ) (x : ℝ) : ℂ :=
  (-I) ^ n / n.factorial * (iteratedDeriv n kappaHat x * cellSinc x)

theorem linCoeff_zero {x : ℝ} (hx : |x| < 2 * π) : linCoeff 0 x = 1 := by
  simp [linCoeff, kappaHat, inv_mul_cancel₀ (cellSinc_ne_zero hx)]

/-- **The linearized recursion in scalar form:**
`linCoeff (n+1) = -(1/S) Σ_{l=0}^{n} (-i)^{n+1-l} S^{(n+1-l)}/(n+1-l)! · linCoeff l` on `|x| < 2π`. -/
theorem linCoeff_succ {x : ℝ} (hx : |x| < 2 * π) (n : ℕ) :
    linCoeff (n + 1) x = -(cellSinc x)⁻¹ * ∑ l ∈ Finset.range (n + 1),
      (-I) ^ (n + 1 - l) * cellSincD (n + 1 - l) x / (n + 1 - l).factorial * linCoeff l x := by
  have hL := sum_kappaHat_cellSincD hx n
  rw [Finset.sum_range_succ, Nat.sub_self, cellSincD_zero, Nat.factorial_zero] at hL
  have hS := cellSinc_ne_zero hx
  have hterm : ∀ l ∈ Finset.range (n + 1),
      (-I) ^ (n + 1 - l) * cellSincD (n + 1 - l) x / (n + 1 - l).factorial * linCoeff l x =
        ((-I) ^ (n + 1) * cellSinc x) * (iteratedDeriv l kappaHat x / l.factorial *
          (cellSincD (n + 1 - l) x / (n + 1 - l).factorial)) := by
    intro l hl
    have hl' : l ≤ n + 1 := by have := Finset.mem_range.mp hl; omega
    have hpow : (-I) ^ (n + 1 - l) * (-I) ^ l = (-I) ^ (n + 1) := by
      rw [← pow_add, Nat.sub_add_cancel hl']
    unfold linCoeff
    rw [← hpow]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hL' : ∑ l ∈ Finset.range (n + 1), iteratedDeriv l kappaHat x / l.factorial *
      (cellSincD (n + 1 - l) x / (n + 1 - l).factorial) =
      -(iteratedDeriv (n + 1) kappaHat x / (n + 1).factorial * (cellSinc x / 1)) := by
    linear_combination hL
  rw [hL']
  unfold linCoeff
  field_simp

/-! ## A globally smooth surrogate for `Ring.inverse` near a unit -/

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- Near a unit `A₀` of `𝕄 →L[ℝ] 𝕄`, `Ring.inverse` agrees with a globally `C^∞` map. -/
theorem exists_smooth_inverse_near (A₀ : 𝕄 →L[ℝ] 𝕄) (hA : IsUnit A₀) :
    ∃ ι : (𝕄 →L[ℝ] 𝕄) → (𝕄 →L[ℝ] 𝕄), ContDiff ℝ ∞ ι ∧
      ∃ r : ℝ, 0 < r ∧ ∀ A, dist A A₀ < r → ι A = Ring.inverse A := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (Units.isOpen (R := 𝕄 →L[ℝ] 𝕄)) A₀ hA
  let ρ : ContDiffBump A₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨fun A ↦ ρ A • Ring.inverse A, ?_, ε / 4, by positivity, fun A hA' ↦ ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun A ↦ ?_
    by_cases hA' : dist A A₀ < ε
    · have hu : IsUnit A := hball (Metric.mem_ball.2 hA')
      have hinv : ContDiffAt ℝ ∞ (Ring.inverse : (𝕄 →L[ℝ] 𝕄) → (𝕄 →L[ℝ] 𝕄)) A :=
        contDiffAt_ringInverse (𝕜 := ℝ) (R := 𝕄 →L[ℝ] 𝕄) (n := ∞) hu.unit
      have hρ : ContDiffAt ℝ ∞ (fun B : 𝕄 →L[ℝ] 𝕄 ↦ (ρ B : ℝ)) A := ρ.contDiffAt
      haveI : IsBoundedSMul ℝ (𝕄 →L[ℝ] 𝕄) :=
        NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := 𝕄 →L[ℝ] 𝕄)
      exact ContDiffAt.smul (𝕜 := ℝ) (E := 𝕄 →L[ℝ] 𝕄) (F := 𝕄 →L[ℝ] 𝕄) hρ hinv
    · have hopen : IsOpen {B : 𝕄 →L[ℝ] 𝕄 | ε / 2 < dist B A₀} :=
        isOpen_lt continuous_const (continuous_id.dist continuous_const)
      have hmem : A ∈ {B : 𝕄 →L[ℝ] 𝕄 | ε / 2 < dist B A₀} := by
        simp only [mem_setOf_eq]; linarith [not_lt.1 hA']
      refine (contDiffAt_const (c := (0 : 𝕄 →L[ℝ] 𝕄))).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hmem] with B hB
      show ρ B • Ring.inverse B = 0
      rw [ρ.zero_of_le_dist (le_of_lt hB)]
      first
        | exact zero_smul ℝ _
        | exact ContinuousLinearMap.ext fun X ↦ by
            rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, zero_smul]
  · have : A ∈ Metric.closedBall A₀ ρ.rIn := Metric.mem_closedBall.2 (le_of_lt hA')
    show ρ A • Ring.inverse A = Ring.inverse A
    rw [ρ.one_of_mem_closedBall this, one_smul]

/-! ## Jets of a jointly smooth function are jointly smooth -/

theorem contDiff_partial_iteratedDeriv (k : ℕ) :
    ∀ {F : ℝ × ℝ → 𝕄}, ContDiff ℝ ∞ F →
      ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun s ↦ F (p.1, s)) p.2) := by
  induction k with
  | zero =>
    intro F hF
    simp only [iteratedDeriv_zero]
    exact hF.comp (contDiff_fst.prodMk contDiff_snd)
  | succ k ih =>
    intro F hF
    have hd : ∀ δ s, HasDerivAt (fun s ↦ F (δ, s)) (fderiv ℝ F (δ, s) (0, 1)) s := fun δ s ↦
      ((hF.differentiable (by simp)) (δ, s)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_const s δ).prodMk (hasDerivAt_id s))
    have hderiv : ∀ δ, deriv (fun s ↦ F (δ, s)) = fun s ↦ fderiv ℝ F (δ, s) (0, 1) :=
      fun δ ↦ funext fun s ↦ (hd δ s).deriv
    have hF1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ fderiv ℝ F p (0, 1)) :=
      (contDiff_infty_iff_fderiv.1 hF).2.clm_apply contDiff_const
    simp_rw [iteratedDeriv_succ', hderiv]
    exact ih hF1

/-! ## The perturbed family and its generators with the factor `δ` removed -/

/-- `ũ_m(τ) = e^{iτ(H₀+δh(s))} v_m[h, Ψ](τ) e^{-iτ(H₀+δh(s))}`: the generator of the perturbed family with
the common factor `δ` removed (`v_m[h, Ψ]` is `v_m` of Definition 1 with `H ↦ h`, `Φ ↦ Ψ`). -/
def linU (H₀ : 𝕄) (h : ℝ → 𝕄) (Ψ : ℕ → ℝ → 𝕄) (δ s : ℝ) (m : ℕ) (τ : ℝ) : 𝕄 :=
  conjH (H₀ + δ • h s) (vCoeff h Ψ m s τ) τ

/-- `H⁽ᵐ⁾ = δ h⁽ᵐ⁾` for `m ≥ 1` along `H = H₀ + δ h`. -/
theorem iteratedDeriv_linFam {h : ℝ → 𝕄} (hh : ContDiff ℝ ∞ h) (H₀ : 𝕄) (δ : ℝ) {m : ℕ}
    (hm : 1 ≤ m) : iteratedDeriv m (linFam H₀ h δ) = δ • iteratedDeriv m h := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hd : deriv (linFam H₀ h δ) = δ • deriv h := by
    funext s
    unfold linFam
    exact ((((hh.differentiable (by simp)) s).hasDerivAt.const_smul δ).const_add H₀).deriv
  rw [iteratedDeriv_succ', hd, iteratedDeriv_succ']
  funext s
  exact iteratedDeriv_const_smul_field δ (deriv h)

/-- `v_m[H_δ, δΨ] = δ v_m[h, Ψ]` for `m ≥ 1`. -/
theorem vCoeff_linFam {h : ℝ → 𝕄} (hh : ContDiff ℝ ∞ h) (H₀ : 𝕄) (δ : ℝ) (Ψ : ℕ → ℝ → 𝕄) {m : ℕ}
    (hm : 1 ≤ m) (s τ : ℝ) :
    vCoeff (linFam H₀ h δ) (fun l s ↦ δ • Ψ l s) m s τ = δ • vCoeff h Ψ m s τ := by
  unfold vCoeff
  rw [iteratedDeriv_linFam hh H₀ δ hm, smul_add, Finset.smul_sum]
  congr 1
  · rw [Pi.smul_apply, smul_comm]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [show ((fun l s ↦ δ • Ψ l s) l) = δ • Ψ l from rfl, iteratedDeriv_const_smul_field, smul_comm]

/-- `u_m[H_δ, δΨ] = δ ũ_m` for `m ≥ 1`. -/
theorem uCoeff_linFam {h : ℝ → 𝕄} (hh : ContDiff ℝ ∞ h) (H₀ : 𝕄) (δ : ℝ) (Ψ : ℕ → ℝ → 𝕄) {m : ℕ}
    (hm : 1 ≤ m) (s τ : ℝ) :
    uCoeff (linFam H₀ h δ) (fun l s ↦ δ • Ψ l s) m s τ = δ • linU H₀ h Ψ δ s m τ := by
  unfold uCoeff linU
  rw [vCoeff_linFam hh H₀ δ Ψ hm, conjH_real_smul]
  rfl

/-- `v_m` depends only on the germs of the `Φ_l` at `s`. -/
theorem vCoeff_congr_nhds (H : ℝ → 𝕄) {Φ Φ' : ℕ → ℝ → 𝕄} {s : ℝ} (hΦ : ∀ l, Φ l =ᶠ[𝓝 s] Φ' l)
    (m : ℕ) (τ : ℝ) : vCoeff H Φ m s τ = vCoeff H Φ' m s τ := by
  unfold vCoeff
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [(hΦ l).iteratedDeriv_eq]

/-- The Dyson coefficients of `δ g`: one factor `δ` comes out of `U_{q+1}`. -/
theorem dysonG_smul_succ (g : ℕ → ℝ → 𝕄) (δ : ℝ) (q : ℕ) (τ : ℝ) :
    dysonG (fun m τ ↦ δ • g m τ) (q + 1) τ = δ • ((-I) • ∫ σ in (-1 / 2 : ℝ)..τ,
      ∑ m ∈ Finset.range (q + 1), g (m + 1) σ * dysonG (fun m τ ↦ δ • g m τ) (q - m) σ) := by
  rw [dysonG_succ, smul_comm δ (-I)]
  refine congrArg (fun X : 𝕄 ↦ (-I) • X) ?_
  rw [← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun σ _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [smul_mul_assoc]

theorem dysonG_zero_gen (q : ℕ) (τ : ℝ) :
    dysonG (fun _ _ ↦ (0 : 𝕄)) q τ = if q = 0 then 1 else 0 := by
  cases q with
  | zero => rw [dysonG_zero]; rfl
  | succ q => rw [dysonG_succ]; simp

/-! ## The surrogate recursion `G_n(δ, s)` with `Φₙ[H₀ + δh] = δ G_n` -/

/-- `G_n(δ, s)`: the recursion of `Phi` for `H = H₀ + δh` with the factor `δ` divided out and
`κ̂(ad_H)` replaced by a map `ι` of `S(ad_H)` (a globally smooth surrogate of `Ring.inverse`):
`G_{n+1}(δ, s) = -i ι(S(ad_{H₀+δh(s)})) (-i ∫ Σ_{m ≤ n} ũ_{m+1}(σ) U_{n-m}[δ ũ](σ) dσ)`,
with `ũ` built from `h` and `δ`-scaled lower `G_l`. -/
def linG (H₀ : 𝕄) (h : ℝ → 𝕄) (ι : (𝕄 →L[ℝ] 𝕄) → (𝕄 →L[ℝ] 𝕄)) : ℕ → ℝ → ℝ → 𝕄
  | 0 => fun _ _ ↦ 0
  | n + 1 => fun δ s ↦ (-I) • ι (cellAvgL (H₀ + δ • h s)) ((-I) • ∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      ∑ m ∈ Finset.range (n + 1),
        linU H₀ h (fun l ↦ if _ : l < n + 1 then linG H₀ h ι l δ else 0) δ s (m + 1) σ *
          dysonG (fun m τ ↦ δ • linU H₀ h (fun l ↦ if _ : l < n + 1 then linG H₀ h ι l δ else 0)
            δ s m τ) (n - m) σ)
decreasing_by all_goals first | omega | (simp_wf; omega)

/-- The first `n` surrogate corrections at `δ`, with `0` above. -/
def truncLinG (H₀ : 𝕄) (h : ℝ → 𝕄) (ι : (𝕄 →L[ℝ] 𝕄) → (𝕄 →L[ℝ] 𝕄)) (n : ℕ) (δ : ℝ) :
    ℕ → ℝ → 𝕄 := fun l ↦ if l < n then linG H₀ h ι l δ else 0

theorem linG_zero (H₀ : 𝕄) (h : ℝ → 𝕄) (ι : (𝕄 →L[ℝ] 𝕄) → (𝕄 →L[ℝ] 𝕄)) :
    linG H₀ h ι 0 = fun _ _ ↦ 0 := by
  rw [linG]

theorem linG_succ (H₀ : 𝕄) (h : ℝ → 𝕄) (ι : (𝕄 →L[ℝ] 𝕄) → (𝕄 →L[ℝ] 𝕄)) (n : ℕ) (δ s : ℝ) :
    linG H₀ h ι (n + 1) δ s = (-I) • ι (cellAvgL (H₀ + δ • h s))
      ((-I) • ∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ∑ m ∈ Finset.range (n + 1),
        linU H₀ h (truncLinG H₀ h ι (n + 1) δ) δ s (m + 1) σ *
          dysonG (fun m τ ↦ δ • linU H₀ h (truncLinG H₀ h ι (n + 1) δ) δ s m τ) (n - m) σ) := by
  rw [linG]
  first | rfl | simp only [truncLinG, dite_eq_ite]

/-- **`Φₙ[H₀ + δh] = δ G_n(δ, ·)`** on an open set `Ω ∋ (δ, s)` where `ι` is the true inverse. -/
theorem Phi_linFam_eq_linG {h : ℝ → 𝕄} (hh : ContDiff ℝ ∞ h) (H₀ : 𝕄)
    (ι : (𝕄 →L[ℝ] 𝕄) → (𝕄 →L[ℝ] 𝕄)) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hι : ∀ p ∈ Ω, ι (cellAvgL (H₀ + p.1 • h p.2)) = cellAvgInv (H₀ + p.1 • h p.2)) :
    ∀ n δ s, (δ, s) ∈ Ω → Phi (linFam H₀ h δ) n s = δ • linG H₀ h ι n δ s := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro δ s hs
    cases n with
    | zero => rw [Phi_zero, linG_zero, smul_zero]
    | succ n =>
      rw [Phi_succ, linG_succ]
      have hnhds : {s' | (δ, s') ∈ Ω} ∈ 𝓝 s :=
        (hΩ.preimage (continuous_const.prodMk continuous_id)).mem_nhds hs
      have hEv : ∀ l, truncPhi (linFam H₀ h δ) (n + 1) l =ᶠ[𝓝 s]
          fun s' ↦ δ • truncLinG H₀ h ι (n + 1) δ l s' := by
        intro l
        filter_upwards [hnhds] with s' hs'
        unfold truncPhi truncLinG
        split_ifs with hl
        · exact ih l hl δ s' hs'
        · simp
      have hgen : ∀ m, 1 ≤ m → m ≤ n + 1 →
          (fun τ ↦ uCoeff (linFam H₀ h δ) (truncPhi (linFam H₀ h δ) (n + 1)) m s τ) =
            fun τ ↦ δ • linU H₀ h (truncLinG H₀ h ι (n + 1) δ) δ s m τ := by
        intro m hm _
        funext τ
        rw [← uCoeff_linFam hh H₀ δ _ hm]
        unfold uCoeff
        rw [vCoeff_congr_nhds _ hEv m τ]
      have hc : cellCoeff (linFam H₀ h δ) (truncPhi (linFam H₀ h δ) (n + 1)) (n + 1) s =
          δ • ((-I) • ∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ∑ m ∈ Finset.range (n + 1),
            linU H₀ h (truncLinG H₀ h ι (n + 1) δ) δ s (m + 1) σ *
              dysonG (fun m τ ↦ δ • linU H₀ h (truncLinG H₀ h ι (n + 1) δ) δ s m τ) (n - m) σ) := by
        unfold cellCoeff dyson
        rw [dysonG_congr_gen (n + 1) hgen (1 / 2), dysonG_smul_succ]
      have hHs : linFam H₀ h δ s = H₀ + δ • h s := rfl
      rw [hc, hHs, map_smul, smul_comm (-I) δ, hι (δ, s) hs]

/-- Joint smoothness of the generators `ũ_m` in `((δ, s), τ)` for a jointly smooth family `Ψ`. -/
theorem contDiff_linU {h : ℝ → 𝕄} (hh : ContDiff ℝ ∞ h) (H₀ : 𝕄) {Ψ : ℕ → ℝ × ℝ → 𝕄}
    (hΨ : ∀ l, ContDiff ℝ ∞ (Ψ l)) (m : ℕ) :
    ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ linU H₀ h (fun l s ↦ Ψ l (q.1.1, s)) q.1.1 q.1.2 m q.2) := by
  unfold linU conjH
  have hH : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ H₀ + p.1 • h p.2) :=
    contDiff_const.add (contDiff_fst.smul (hh.comp contDiff_snd))
  have hv : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ vCoeff h (fun l s ↦ Ψ l (q.1.1, s)) m q.1.2 q.2) := by
    unfold vCoeff
    refine ContDiff.add ?_ (ContDiff.sum fun l _ ↦ ?_)
    · exact (Complex.ofRealCLM.contDiff.comp ((contDiff_snd.pow m).div_const _)).smul
        ((contDiff_iteratedDeriv hh m).comp (contDiff_snd.comp contDiff_fst))
    · exact (Complex.ofRealCLM.contDiff.comp ((contDiff_snd.pow _).div_const _)).smul
        ((contDiff_partial_iteratedDeriv (m - l) (hΨ l)).comp contDiff_fst)
  exact ((contDiff_evol_param' hH contDiff_snd.neg).mul hv).mul (contDiff_evol_param' hH contDiff_snd)

/-- **`G_n` is jointly `C^∞` in `(δ, s)`** for smooth `h` and smooth `ι`. -/
theorem contDiff_linG {h : ℝ → 𝕄} (hh : ContDiff ℝ ∞ h) (H₀ : 𝕄)
    {ι : (𝕄 →L[ℝ] 𝕄) → (𝕄 →L[ℝ] 𝕄)} (hι : ContDiff ℝ ∞ ι) :
    ∀ n, ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ linG H₀ h ι n p.1 p.2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp only [linG_zero]; exact contDiff_const
    | succ n =>
      simp only [linG_succ]
      have hΨ : ∀ l, ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ truncLinG H₀ h ι (n + 1) p.1 l p.2) := by
        intro l
        unfold truncLinG
        split_ifs with hl
        · exact ih l hl
        · exact contDiff_const
      have hU : ∀ m, ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦
          linU H₀ h (truncLinG H₀ h ι (n + 1) q.1.1) q.1.1 q.1.2 m q.2) :=
        fun m ↦ contDiff_linU hh H₀ hΨ m
      have hD : ∀ j, ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ dysonG
          (fun m τ ↦ q.1.1 • linU H₀ h (truncLinG H₀ h ι (n + 1) q.1.1) q.1.1 q.1.2 m τ) j q.2) :=
        fun j ↦ contDiff_dysonG_param (E := ℝ × ℝ)
          (g := fun m q ↦ q.1.1 • linU H₀ h (truncLinG H₀ h ι (n + 1) q.1.1) q.1.1 q.1.2 m q.2)
          (fun m ↦ (contDiff_fst.comp contDiff_fst).smul (hU m)) j
      have hint : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ ∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          ∑ m ∈ Finset.range (n + 1), linU H₀ h (truncLinG H₀ h ι (n + 1) p.1) p.1 p.2 (m + 1) σ *
            dysonG (fun m τ ↦ p.1 • linU H₀ h (truncLinG H₀ h ι (n + 1) p.1) p.1 p.2 m τ) (n - m) σ) :=
        contDiff_parametric_integral (E := ℝ × ℝ)
          (G := fun q : (ℝ × ℝ) × ℝ ↦ ∑ m ∈ Finset.range (n + 1),
            linU H₀ h (truncLinG H₀ h ι (n + 1) q.1.1) q.1.1 q.1.2 (m + 1) q.2 *
              dysonG (fun m τ ↦ q.1.1 • linU H₀ h (truncLinG H₀ h ι (n + 1) q.1.1) q.1.1 q.1.2 m τ)
                (n - m) q.2)
          (ContDiff.sum fun m _ ↦ (hU (m + 1)).mul (hD (n - m))) _ _
      have hA : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ ι (cellAvgL (H₀ + p.1 • h p.2))) :=
        hι.comp ((contDiff_cellAvgL_mat (d := d)).comp
          (contDiff_const.add (contDiff_fst.smul (hh.comp contDiff_snd))))
      exact (hA.clm_apply (hint.const_smul (-I))).const_smul (-I)

/-! ## The linearized recursion and `G_n(0, ·)` -/

/-- The linearized recursion: `g_{n+1}(s) = -i κ̂(ad_{H₀}) (-i ∫ e^{iσ ad_{H₀}} v_{n+1}[h, g](σ) dσ)`
with `v_{n+1}[h, g](σ) = σ^{n+1}/(n+1)! h^{(n+1)}(s) + Σ_{l=1}^{n} σ^{n+1-l}/(n+1-l)! g_l^{(n+1-l)}(s)`
(the recursion of `Phi` with `H ↦ h`, `κ̂(ad_H) ↦ κ̂(ad_{H₀})`, and only the one-generator word). -/
def linRec (H₀ : 𝕄) (h : ℝ → 𝕄) : ℕ → ℝ → 𝕄
  | 0 => fun _ ↦ 0
  | n + 1 => fun s ↦ (-I) • cellAvgInv H₀ ((-I) • ∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      conjH H₀ (vCoeff h (fun l ↦ if _ : l < n + 1 then linRec H₀ h l else 0) (n + 1) s σ) σ)
decreasing_by all_goals first | omega | (simp_wf; omega)

def truncLinRec (H₀ : 𝕄) (h : ℝ → 𝕄) (n : ℕ) : ℕ → ℝ → 𝕄 :=
  fun l ↦ if l < n then linRec H₀ h l else 0

theorem linRec_zero (H₀ : 𝕄) (h : ℝ → 𝕄) : linRec H₀ h 0 = fun _ ↦ 0 := by
  rw [linRec]

theorem linRec_succ (H₀ : 𝕄) (h : ℝ → 𝕄) (n : ℕ) (s : ℝ) :
    linRec H₀ h (n + 1) s = (-I) • cellAvgInv H₀ ((-I) • ∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      conjH H₀ (vCoeff h (truncLinRec H₀ h (n + 1)) (n + 1) s σ) σ) := by
  rw [linRec]
  first | rfl | simp only [truncLinRec, dite_eq_ite]

/-- `G_n(0, ·) = g_n` when `ι` is the true inverse at `S(ad_{H₀})`. -/
theorem linG_zero_eq_linRec (H₀ : 𝕄) (h : ℝ → 𝕄) {ι : (𝕄 →L[ℝ] 𝕄) → (𝕄 →L[ℝ] 𝕄)}
    (hι0 : ι (cellAvgL H₀) = cellAvgInv H₀) : ∀ n, linG H₀ h ι n 0 = linRec H₀ h n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [linG_zero, linRec_zero]
    | succ n =>
      funext s
      rw [linG_succ, linRec_succ]
      have htr : truncLinG H₀ h ι (n + 1) 0 = truncLinRec H₀ h (n + 1) := by
        funext l
        unfold truncLinG truncLinRec
        split_ifs with hl
        · exact ih l hl
        · rfl
      rw [htr]
      simp only [zero_smul, add_zero, hι0]
      refine congrArg (fun X : 𝕄 ↦ (-I) • cellAvgInv H₀ ((-I) • X))
        (intervalIntegral.integral_congr fun σ _ ↦ ?_)
      simp only [dysonG_zero_gen]
      rw [Finset.sum_eq_single n]
      · simp [linU]
      · intro m hm hne
        have := Finset.mem_range.mp hm
        rw [if_neg (by omega), mul_zero]
      · intro hn
        exact absurd (Finset.mem_range.mpr (by omega)) hn

/-! ## The derivative in `δ` at `δ = 0` -/

/-- **Linear response, all orders, recursion form.** For `H₀` with `S(ad_{H₀})` invertible and
`h` smooth: `d/dδ|₀ Φₙ[H₀ + δh](s) = g_n(s)` with `g = linRec H₀ h`, for every `n` and `s`. -/
theorem linear_response_linRec (H₀ : 𝕄) (hunit : IsUnit (cellAvgL H₀)) {h : ℝ → 𝕄}
    (hh : ContDiff ℝ ∞ h) (n : ℕ) (s : ℝ) :
    HasDerivAt (fun δ : ℝ ↦ Phi (linFam H₀ h δ) n s) (linRec H₀ h n s) 0 := by
  obtain ⟨ι, hι, r, hr, hιA⟩ := exists_smooth_inverse_near (cellAvgL H₀) hunit
  have hF : Continuous (fun p : ℝ × ℝ ↦ cellAvgL (H₀ + p.1 • h p.2)) :=
    (contDiff_cellAvgL_mat (d := d)).continuous.comp
      (continuous_const.add (continuous_fst.smul (hh.continuous.comp continuous_snd)))
  have hnhds : (fun p : ℝ × ℝ ↦ cellAvgL (H₀ + p.1 • h p.2)) ⁻¹' Metric.ball (cellAvgL H₀) r ∈
      𝓝 ((0 : ℝ), s) := by
    refine hF.continuousAt.preimage_mem_nhds ?_
    simp only [zero_smul, add_zero]
    exact Metric.ball_mem_nhds (α := 𝕄 →L[ℝ] 𝕄) (cellAvgL H₀) hr
  obtain ⟨ε, hε, hball⟩ := (Metric.mem_nhds_iff (α := ℝ × ℝ) (x := ((0 : ℝ), s))).1 hnhds
  have hΩ : IsOpen (Metric.ball ((0 : ℝ), s) ε) := Metric.isOpen_ball
  have hιΩ : ∀ p ∈ Metric.ball ((0 : ℝ), s) ε,
      ι (cellAvgL (H₀ + p.1 • h p.2)) = cellAvgInv (H₀ + p.1 • h p.2) := by
    intro p hp
    exact hιA _ (Metric.mem_ball.1 (hball hp))
  have hEq : (fun δ : ℝ ↦ Phi (linFam H₀ h δ) n s) =ᶠ[𝓝 0] fun δ ↦ δ • linG H₀ h ι n δ s := by
    have hmem : Metric.ball (0 : ℝ) ε ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hε
    filter_upwards [hmem] with δ hδ
    refine Phi_linFam_eq_linG hh H₀ ι hΩ hιΩ n δ s ?_
    refine Metric.mem_ball.2 ?_
    rw [Prod.dist_eq, dist_self]
    exact max_lt (Metric.mem_ball.1 hδ) hε
  have hG : HasDerivAt (fun δ : ℝ ↦ linG H₀ h ι n δ s) (deriv (fun δ : ℝ ↦ linG H₀ h ι n δ s) 0) 0 :=
    (((contDiff_linG hh H₀ hι n).comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by simp) 0).hasDerivAt
  have hd := (hasDerivAt_id (0 : ℝ)).smul hG
  rw [hEq.hasDerivAt_iff]
  convert hd using 1
  have h0 : ι (cellAvgL H₀) = cellAvgInv H₀ := hιA _ (by rw [dist_self]; exact hr)
  simp only [id, zero_smul, zero_add, one_smul, linG_zero_eq_linRec H₀ h h0 n]

/-! ## The closed form of the linearized recursion -/

/-- `adFunC U lam f` as a continuous linear map (over `ℂ`). -/
def adFunCL (U : 𝕄) (lam : Fin d → ℝ) (f : ℝ → ℂ) : 𝕄 →L[ℂ] 𝕄 :=
  LinearMap.toContinuousLinearMap
    { toFun := adFunC U lam f
      map_add' := fun X Y ↦ by
        simp only [adFunC, ← Matrix.mul_add, ← Matrix.add_mul]
        congr 2; ext p q; simp [Matrix.add_mul, mul_add]
      map_smul' := fun c X ↦ by
        rw [RingHom.id_apply, adFunC, adFunC, ← Matrix.smul_mul, ← Matrix.mul_smul]
        congr 2; ext p q; simp [mul_left_comm] }

/-- Jets of `f(ad_{H₀}) g(s)`: `adFunC` commutes with `iteratedDeriv`. -/
theorem iteratedDeriv_adFunC (U : 𝕄) (lam : Fin d → ℝ) (f : ℝ → ℂ) {g : ℝ → 𝕄}
    (hg : ContDiff ℝ ∞ g) (k : ℕ) (s : ℝ) :
    iteratedDeriv k (fun s ↦ adFunC U lam f (g s)) s = adFunC U lam f (iteratedDeriv k g s) := by
  have h := ((adFunCL U lam f).restrictScalars ℝ).iteratedFDeriv_comp_left (hg.contDiffAt (x := s))
    (i := k) (natCast_le_infty k)
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
  show iteratedFDeriv ℝ k (((adFunCL U lam f).restrictScalars ℝ) ∘ g) s (fun _ ↦ 1) = _
  rw [h]
  rfl

theorem iteratedDeriv_iteratedDeriv' (f : ℝ → 𝕄) (a b : ℕ) :
    iteratedDeriv a (iteratedDeriv b f) = iteratedDeriv (a + b) f := by
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
    Function.iterate_add_apply]

theorem cellAvgInv_adFunC {H U : 𝕄} {lam : Fin d → ℝ} (hUU : star U * U = 1)
    (hUU' : U * star U = 1) (hHU : H = U * diagonal (fun i ↦ (lam i : ℂ)) * star U)
    (hwidth : ∀ p q, |lam p - lam q| < 2 * π) (f : ℝ → ℂ) (Y : 𝕄) :
    cellAvgInv H (adFunC U lam f Y) = adFunC U lam (fun x ↦ f x / cellSinc x) Y := by
  rw [adFunC_eq_fAd hUU hUU', adFunC_eq_fAd hUU hUU',
    cellAvgInv_eq_fAd _ (Killing.Resolution.ofUnitary_H hUU hUU' _ hHU) hwidth, Killing.Resolution.fAd_fAd]
  congr 1; funext x; exact (div_eq_inv_mul _ _).symm

theorem conjH_sum' (H : 𝕄) {ι : Type*} (S : Finset ι) (f : ι → 𝕄) (τ : ℝ) :
    conjH H (∑ i ∈ S, f i) τ = ∑ i ∈ S, conjH H (f i) τ := by
  unfold conjH
  rw [Matrix.mul_sum, Matrix.sum_mul]

/-- `∫ σ^k/k! e^{iσx} dσ = (-i)^k/k! S⁽ᵏ⁾(x)`. -/
theorem integral_pow_div_factorial_mul_exp (k : ℕ) (x : ℝ) :
    (∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ((σ ^ k / k.factorial : ℝ) : ℂ) * Complex.exp (I * σ * x)) =
      (-I) ^ k / k.factorial * cellSincD k x := by
  unfold cellSincD
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun σ _ ↦ ?_
  have hI : (-I) ^ k * I ^ k = 1 := by rw [← mul_pow]; simp
  simp only [mul_pow]
  push_cast
  linear_combination (-((σ : ℂ) ^ k / (k.factorial : ℂ) * Complex.exp (I * σ * x))) * hI

/-- The weight `σ ↦ σ^k/k!` as a continuous complex function. -/
theorem continuous_powWeight (k : ℕ) :
    Continuous fun σ : ℝ ↦ ((σ ^ k / k.factorial : ℝ) : ℂ) :=
  Complex.continuous_ofReal.comp ((continuous_pow k).div_const _)

/-- `v_{n+1}[h, g]` in closed form, given the closed form of `g_l`, `l ≤ n`. -/
theorem vCoeff_truncLinRec (H₀ : 𝕄) (U : 𝕄) (lam : Fin d → ℝ) {h : ℝ → 𝕄}
    (hh : ContDiff ℝ ∞ h) {n : ℕ}
    (hIH : ∀ l, 1 ≤ l → l ≤ n →
      linRec H₀ h l = fun s ↦ adFunC U lam (linCoeff l) (iteratedDeriv l h s)) (s σ : ℝ) :
    vCoeff h (truncLinRec H₀ h (n + 1)) (n + 1) s σ =
      ((σ ^ (n + 1) / (n + 1).factorial : ℝ) : ℂ) • iteratedDeriv (n + 1) h s +
        ∑ l ∈ Finset.Icc 1 n, ((σ ^ (n + 1 - l) / (n + 1 - l).factorial : ℝ) : ℂ) •
          adFunC U lam (linCoeff l) (iteratedDeriv (n + 1) h s) := by
  unfold vCoeff
  congr 1
  rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_self]
  have htop : truncLinRec H₀ h (n + 1) (n + 1) = fun _ ↦ 0 := by
    unfold truncLinRec; rw [if_neg (lt_irrefl _)]; rfl
  rw [htop, iteratedDeriv_zero, smul_zero, add_zero]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' := Finset.mem_Icc.mp hl
  have htr : truncLinRec H₀ h (n + 1) l = fun s ↦ adFunC U lam (linCoeff l) (iteratedDeriv l h s) := by
    unfold truncLinRec; rw [if_pos (by omega)]; exact hIH l hl'.1 hl'.2
  rw [htr, iteratedDeriv_adFunC U lam _ (contDiff_iteratedDeriv hh l), iteratedDeriv_iteratedDeriv',
    Nat.sub_add_cancel (by omega)]

/-- **The closed form of the linearized recursion:** `g_n = (-i)ⁿ/n! (κ̂⁽ⁿ⁾/κ̂)(ad_{H₀}) h⁽ⁿ⁾`, `n ≥ 1`. -/
theorem linRec_eq_adFunC (H₀ : 𝕄) {U : 𝕄} {lam : Fin d → ℝ} (hUU : star U * U = 1)
    (hUU' : U * star U = 1) (hHU : H₀ = U * diagonal (fun i ↦ (lam i : ℂ)) * star U)
    (hwidth : ∀ p q, |lam p - lam q| < 2 * π) {h : ℝ → 𝕄} (hh : ContDiff ℝ ∞ h) :
    ∀ n, 1 ≤ n → linRec H₀ h n = fun s ↦ adFunC U lam (linCoeff n) (iteratedDeriv n h s) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hIH : ∀ l, 1 ≤ l → l ≤ n →
        linRec H₀ h l = fun s ↦ adFunC U lam (linCoeff l) (iteratedDeriv l h s) :=
      fun l hl1 hl2 ↦ ih l (by omega) hl1
    funext s
    rw [linRec_succ]
    -- the integral as a sum of weighted averages
    have hv : ∀ σ, conjH H₀ (vCoeff h (truncLinRec H₀ h (n + 1)) (n + 1) s σ) σ =
        ((σ ^ (n + 1) / (n + 1).factorial : ℝ) : ℂ) • conjH H₀ (iteratedDeriv (n + 1) h s) σ +
          ∑ l ∈ Finset.Icc 1 n, ((σ ^ (n + 1 - l) / (n + 1 - l).factorial : ℝ) : ℂ) •
            conjH H₀ (adFunC U lam (linCoeff l) (iteratedDeriv (n + 1) h s)) σ := by
      intro σ
      rw [vCoeff_truncLinRec H₀ U lam hh hIH s σ, conjH_add, conjH_smul, conjH_sum']
      simp_rw [conjH_smul]
    have hI : (∫ σ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        conjH H₀ (vCoeff h (truncLinRec H₀ h (n + 1)) (n + 1) s σ) σ) =
        avgW H₀ (fun σ ↦ ((σ ^ (n + 1) / (n + 1).factorial : ℝ) : ℂ)) (iteratedDeriv (n + 1) h s) +
          ∑ l ∈ Finset.Icc 1 n, avgW H₀ (fun σ ↦ ((σ ^ (n + 1 - l) / (n + 1 - l).factorial : ℝ) : ℂ))
            (adFunC U lam (linCoeff l) (iteratedDeriv (n + 1) h s)) := by
      rw [intervalIntegral.integral_congr (fun σ _ ↦ hv σ)]
      rw [intervalIntegral.integral_add
        (((continuous_powWeight _).smul (continuous_conjH H₀ _)).intervalIntegrable _ _)
        ((continuous_finset_sum _ fun l _ ↦
          (continuous_powWeight _).smul (continuous_conjH H₀ _)).intervalIntegrable _ _),
        intervalIntegral.integral_finset_sum fun l _ ↦
          ((continuous_powWeight _).smul (continuous_conjH H₀ _)).intervalIntegrable _ _]
      rfl
    rw [hI]
    set R := Killing.Resolution.ofUnitary hUU hUU' lam with hRdef
    have hR : R.H = H₀ := Killing.Resolution.ofUnitary_H hUU hUU' _ hHU
    simp_rw [avgW, integral_smul_conjH_eq_fAd R hR (continuous_powWeight _), integral_pow_div_factorial_mul_exp,
      adFunC_eq_fAd hUU hUU', ← hRdef, R.fAd_fAd]
    rw [← R.fAd_sum_fun, ← R.fAd_add_fun, ← R.fAd_smul_fun, cellAvgInv_eq_fAd R hR hwidth, R.fAd_fAd,
      ← R.fAd_smul_fun]
    refine R.fAd_congr fun p q _ ↦ ?_
    have hx : |R.μ p - R.μ q| < 2 * π := hwidth p q
    simp only [Pi.smul_apply, Pi.mul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul]
    rw [linCoeff_succ hx, Finset.sum_range_succ', sum_Icc_one, linCoeff_zero hx, Nat.sub_zero,
      show ∀ a b : ℂ, -I * (a * (-I * b)) = -(a * b) from fun a b ↦ by linear_combination (a * b) * I_sq]
    simp only [div_mul_eq_mul_div]
    ring

/-- **Proposition `lin`, all orders.** For `H_δ = H₀ + δ h` with `H₀` of width below `2π`
(eigenbasis `H₀ = U D U⋆`, `|λ_p - λ_q| < 2π`) and `h` smooth: for every `n ≥ 1` and every `s`,
`d/dδ|_{δ=0} Φₙ[H_δ](s) = (-i)ⁿ/n! (κ̂⁽ⁿ⁾/κ̂)(ad_{H₀}) h⁽ⁿ⁾(s)`, i.e. (with `Φₙ[H₀] = 0`,
`Phi_linFam_zero`) `Φₙ = δ (-i)ⁿ/n! (κ̂⁽ⁿ⁾/κ̂)(ad_{H₀}) h⁽ⁿ⁾ + o(δ)`, with `κ̂ = 1/S` and
`(κ̂⁽ⁿ⁾/κ̂)(ad_{H₀})` read in the eigenbasis (`adFunC`, multiplier `linCoeff n`). -/
theorem linear_response (H₀ : 𝕄) {U : 𝕄} {lam : Fin d → ℝ} (hUU : star U * U = 1)
    (hUU' : U * star U = 1) (hHU : H₀ = U * diagonal (fun i ↦ (lam i : ℂ)) * star U)
    (hwidth : ∀ p q, |lam p - lam q| < 2 * π) {h : ℝ → 𝕄} (hh : ContDiff ℝ ∞ h) {n : ℕ}
    (hn : 1 ≤ n) (s : ℝ) :
    HasDerivAt (fun δ : ℝ ↦ Phi (linFam H₀ h δ) n s)
      (adFunC U lam (linCoeff n) (iteratedDeriv n h s)) 0 := by
  have := linear_response_linRec H₀ (isUnit_cellAvgL hUU hUU' hHU hwidth) hh n s
  rwa [linRec_eq_adFunC H₀ hUU hUU' hHU hwidth hh n hn] at this


/-- `Φₙ[H₀ + δh] = 0` at `δ = 0` (the unperturbed family is constant), so the derivative statement is
the note's `Φₙ = δ (…) + O(δ²)` (first-order Taylor) form. -/
theorem Phi_linFam_zero (H₀ : 𝕄) (hunit : IsUnit (cellAvgL H₀)) {h : ℝ → 𝕄}
    (hh : ContDiff ℝ ∞ h) (n : ℕ) (s : ℝ) : Phi (linFam H₀ h 0) n s = 0 := by
  obtain ⟨ι, hι, r, hr, hιA⟩ := exists_smooth_inverse_near (cellAvgL H₀) hunit
  have hF : Continuous (fun p : ℝ × ℝ ↦ cellAvgL (H₀ + p.1 • h p.2)) :=
    (contDiff_cellAvgL_mat (d := d)).continuous.comp
      (continuous_const.add (continuous_fst.smul (hh.continuous.comp continuous_snd)))
  have hΩ : IsOpen ((fun p : ℝ × ℝ ↦ cellAvgL (H₀ + p.1 • h p.2)) ⁻¹'
      Metric.ball (cellAvgL H₀) r) := Metric.isOpen_ball.preimage hF
  have hιΩ : ∀ p ∈ (fun p : ℝ × ℝ ↦ cellAvgL (H₀ + p.1 • h p.2)) ⁻¹' Metric.ball (cellAvgL H₀) r,
      ι (cellAvgL (H₀ + p.1 • h p.2)) = cellAvgInv (H₀ + p.1 • h p.2) :=
    fun p hp ↦ hιA _ (Metric.mem_ball.1 hp)
  have hmem : ((0 : ℝ), s) ∈ (fun p : ℝ × ℝ ↦ cellAvgL (H₀ + p.1 • h p.2)) ⁻¹'
      Metric.ball (cellAvgL H₀) r := by
    show cellAvgL (H₀ + (0 : ℝ) • h s) ∈ Metric.ball (cellAvgL H₀) r
    simp only [zero_smul, add_zero]
    exact Metric.mem_ball_self hr
  rw [Phi_linFam_eq_linG hh H₀ ι hΩ hιΩ n 0 s hmem, zero_smul]

/-- **Proposition `lin` in the note's `O(δ²)` form:** `Φₙ[H₀ + δh](s) = δ · gₙ(s) + O(δ²)` as `δ → 0`, with
`gₙ = (-i)ⁿ/n! (κ̂⁽ⁿ⁾/κ̂)(ad_{H₀}) h⁽ⁿ⁾` (from the exact factorization `Φₙ = δ Gₙ(δ)` with `Gₙ` smooth). -/
theorem linear_response_isBigO (H₀ : 𝕄) {U : 𝕄} {lam : Fin d → ℝ} (hUU : star U * U = 1)
    (hUU' : U * star U = 1) (hHU : H₀ = U * diagonal (fun i ↦ (lam i : ℂ)) * star U)
    (hwidth : ∀ p q, |lam p - lam q| < 2 * π) {h : ℝ → 𝕄} (hh : ContDiff ℝ ∞ h) {n : ℕ}
    (hn : 1 ≤ n) (s : ℝ) :
    (fun δ : ℝ ↦ Phi (linFam H₀ h δ) n s - δ • adFunC U lam (linCoeff n) (iteratedDeriv n h s))
      =O[𝓝 0] fun δ : ℝ ↦ δ ^ 2 := by
  have hunit := isUnit_cellAvgL hUU hUU' hHU hwidth
  obtain ⟨ι, hι, r, hr, hιA⟩ := exists_smooth_inverse_near (cellAvgL H₀) hunit
  have hF : Continuous (fun p : ℝ × ℝ ↦ cellAvgL (H₀ + p.1 • h p.2)) :=
    (contDiff_cellAvgL_mat (d := d)).continuous.comp
      (continuous_const.add (continuous_fst.smul (hh.continuous.comp continuous_snd)))
  have hnhds : (fun p : ℝ × ℝ ↦ cellAvgL (H₀ + p.1 • h p.2)) ⁻¹' Metric.ball (cellAvgL H₀) r ∈
      𝓝 ((0 : ℝ), s) := by
    refine hF.continuousAt.preimage_mem_nhds ?_
    simp only [zero_smul, add_zero]
    exact Metric.ball_mem_nhds (α := 𝕄 →L[ℝ] 𝕄) (cellAvgL H₀) hr
  obtain ⟨ε, hε, hball⟩ := (Metric.mem_nhds_iff (α := ℝ × ℝ) (x := ((0 : ℝ), s))).1 hnhds
  have hΩ : IsOpen (Metric.ball ((0 : ℝ), s) ε) := Metric.isOpen_ball
  have hιΩ : ∀ p ∈ Metric.ball ((0 : ℝ), s) ε,
      ι (cellAvgL (H₀ + p.1 • h p.2)) = cellAvgInv (H₀ + p.1 • h p.2) :=
    fun p hp ↦ hιA _ (Metric.mem_ball.1 (hball hp))
  have h0 : ι (cellAvgL H₀) = cellAvgInv H₀ := hιA _ (by rw [dist_self]; exact hr)
  -- `G n 0 s = gₙ(s)`
  have hG0 : linG H₀ h ι n 0 s = adFunC U lam (linCoeff n) (iteratedDeriv n h s) := by
    rw [linG_zero_eq_linRec H₀ h h0 n, linRec_eq_adFunC H₀ hUU hUU' hHU hwidth hh n hn]
  have hG : HasDerivAt (fun δ : ℝ ↦ linG H₀ h ι n δ s) (deriv (fun δ : ℝ ↦ linG H₀ h ι n δ s) 0) 0 :=
    (((contDiff_linG hh H₀ hι n).comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by simp) 0).hasDerivAt
  have hEq : (fun δ : ℝ ↦ Phi (linFam H₀ h δ) n s - δ • adFunC U lam (linCoeff n) (iteratedDeriv n h s))
      =ᶠ[𝓝 0] fun δ ↦ δ • (linG H₀ h ι n δ s - linG H₀ h ι n 0 s) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with δ hδ
    rw [Phi_linFam_eq_linG hh H₀ ι hΩ hιΩ n δ s (by
      refine Metric.mem_ball.2 ?_
      rw [Prod.dist_eq, dist_self]
      exact max_lt (Metric.mem_ball.1 hδ) hε), hG0, smul_sub]
  have hmain : (fun δ : ℝ ↦ δ • (linG H₀ h ι n δ s - linG H₀ h ι n 0 s)) =O[𝓝 0]
      fun δ : ℝ ↦ δ ^ 2 := by
    have h1 : (fun δ : ℝ ↦ δ) =O[𝓝 0] fun δ : ℝ ↦ δ := Asymptotics.isBigO_refl _ _
    have h2 := hG.isBigO_sub
    simp only [sub_zero] at h2
    refine (h1.smul h2).congr_right fun δ ↦ ?_
    simp [sq]
  exact hmain.congr' hEq.symm (Filter.Eventually.of_forall fun _ ↦ rfl)

end RoundedClocksExt
