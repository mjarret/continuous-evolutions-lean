/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersTuneNormalForm
public import RoundedClocksExt.AllOrdersNormalFormTune
public import RoundedClocksExt.AllOrdersEigenstate
public import RoundedClocksExt.AllOrdersNormalFormBranches

/-!
# Target B2: the all-order tuning construction (normalform.tex, thm:tuneconstr)

Let `H` be `C^∞` Hermitian on `[0, 1]`, flat at both ends, non-aliased, with smooth pointwise distinct eigenvalues
`λ_p` and a smooth unitary eigenframe. Fix tuning functions `χ_j` (`j ∈ ι`), smooth on `[0, 1]` and vanishing near `0`
and `1`, whose moment map `b ↦ (Σ_j b_j ∫₀¹ χ_j (λ_{e(i)} − λ_{p₀}))_i` is injective, where `e : ι → Fin d` reaches
every `p ≠ p₀` (for `ι = {p ≠ p₀}` this is the invertibility of the `(d−1)×(d−1)` moment matrix of `cor:tune`). The
tuned family is `H_a = (1 + Σ_j a_j χ_j) H`.

* `tuning_construction`: for every `K ≥ 1` there are `C` and coefficients `a(T)` with `‖a(T)‖ ≤ 1/T` such that for
  every integer `T ≥ 2` and every slow-time evolution `U` of `T H`, some real `θ` gives
  `‖V_{a(T)}(T) − e^{−iθ} U(1)‖ ≤ C T^{-K}`, `V_a` the rounded clock of `H_a`.

The proof is the paper's: one comparison constant for all `a` in a small ball (`clock_sub_evolution_flat_uniform`,
`exists_nfFrameEvolBound_uniform`, `nf_cor_fixed_evolution_two_of_const`), the drift data are Lipschitz in `a`
(mean value inequality for the jointly smooth normal-form diagonals, `exists_lipschitz_joint`), their order-1 part
vanishes identically (`(B⋆Φ₁B)_pp = 0`), the real parts of the phases are equalized by the contraction fixed point
(`exists_tuning_fixedPoint`), and the imaginary parts cost nothing by unitarity (`norm_sub_phase_le_of_re`).
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix Filter Metric
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **Phases with equal real parts cost nothing.** If `‖V − U A₀ diag(e^{−iΩ_p}) A₀⋆‖ ≤ ε` with `U`, `V`, `A₀`
unitary and `Re Ω_p = θ` for every `p`, then `‖V − e^{−iθ} U‖ ≤ ε + ε(2 + ε)`: the moduli `e^{Im Ω_p}` are within
`ε(2 + ε)` of `1` by unitarity. -/
theorem norm_sub_phase_le_of_re {V U A0 : 𝕄} {Ω : Fin d → ℂ} {θ ε : ℝ} (hU : star U * U = 1)
    (hV : star V * V = 1) (hA : star A0 * A0 = 1) (hA' : A0 * star A0 = 1)
    (h : ‖V - U * (A0 * diagonal (fun p ↦ Complex.exp (-I * Ω p)) * star A0)‖ ≤ ε)
    (hre : ∀ p, (Ω p).re = θ) :
    ‖V - Complex.exp (-I * (θ : ℂ)) • U‖ ≤ ε + ε * (2 + ε) := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans h
  set f : Fin d → ℂ := fun p ↦ Complex.exp (-I * Ω p) with hf
  set e : ℂ := Complex.exp (-I * (θ : ℂ)) with he
  have hne : ‖e‖ = 1 := by rw [he, Complex.norm_exp]; simp
  have hfe : ∀ p, ‖f p - e‖ ≤ ε * (2 + ε) := by
    intro p
    have hsq := norm_sq_diag_sub_one_le hU hV hA hA' h p
    have hsplit : -I * Ω p = (((Ω p).im : ℝ) : ℂ) + -I * (θ : ℂ) := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hre p]
    have hfp : f p = ((Real.exp (Ω p).im : ℝ) : ℂ) * e := by
      simp only [hf, he]
      rw [hsplit, Complex.exp_add, Complex.ofReal_exp]
    have hnf : ‖f p‖ = Real.exp (Ω p).im := by
      rw [hfp, norm_mul, hne, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 : ‖f p - e‖ = |Real.exp (Ω p).im - 1| := by
      rw [hfp, show ((Real.exp (Ω p).im : ℝ) : ℂ) * e - e = (((Real.exp (Ω p).im - 1 : ℝ)) : ℂ) * e by
        push_cast; ring, norm_mul, hne, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [h1]
    rw [hnf] at hsq
    have hx := Real.exp_pos (Ω p).im
    have hfac : |Real.exp (Ω p).im ^ 2 - 1| = |Real.exp (Ω p).im - 1| * (Real.exp (Ω p).im + 1) := by
      rw [show Real.exp (Ω p).im ^ 2 - 1 = (Real.exp (Ω p).im - 1) * (Real.exp (Ω p).im + 1) by ring, abs_mul,
        abs_of_pos (by linarith : (0 : ℝ) < Real.exp (Ω p).im + 1)]
    have hle : |Real.exp (Ω p).im - 1| ≤ |Real.exp (Ω p).im ^ 2 - 1| := by
      rw [hfac]; nlinarith [abs_nonneg (Real.exp (Ω p).im - 1)]
    exact hle.trans hsq
  have hD : ‖(diagonal (fun p ↦ f p - e) : 𝕄)‖ ≤ ε * (2 + ε) := by
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr hfe
  have hdiag : (diagonal (fun p ↦ f p - e) : 𝕄) = diagonal f - e • 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hkey : V - e • U = (V - U * (A0 * diagonal f * star A0)) +
      U * (A0 * diagonal (fun p ↦ f p - e) * star A0) := by
    rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hA',
      Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
    abel
  have hsA : star A0 * star (star A0) = 1 := by rw [star_star]; exact hA
  have hn2 : ‖U * (A0 * diagonal (fun p ↦ f p - e) * star A0)‖ = ‖(diagonal (fun p ↦ f p - e) : 𝕄)‖ := by
    rw [norm_unitary_mul hU, norm_mul_unitary hsA, norm_unitary_mul hA]
  rw [hkey]
  exact (norm_add_le _ _).trans (add_le_add h (by rw [hn2]; exact hD))

/-- **Lipschitz dependence on the parameter.** A function jointly `C^∞` on `Λ × [0, 1]`, `Λ` compact and convex with
unique differentiability, is Lipschitz in the parameter, uniformly in `s ∈ [0, 1]`. -/
theorem exists_lipschitz_joint {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Λ : Set E} (hΛc : IsCompact Λ) (hΛv : Convex ℝ Λ) (hΛ : UniqueDiffOn ℝ Λ) {f : E × ℝ → F}
    (hf : ContDiffOn ℝ ∞ f (Λ ×ˢ Icc 0 1)) :
    ∃ G : ℝ, ∀ a ∈ Λ, ∀ a' ∈ Λ, ∀ s ∈ Icc (0 : ℝ) 1, ‖f (a, s) - f (a', s)‖ ≤ G * ‖a - a'‖ := by
  have hU : UniqueDiffOn ℝ (Λ ×ˢ Icc (0 : ℝ) 1) := hΛ.prod (uniqueDiffOn_Icc zero_lt_one)
  obtain ⟨G, hG⟩ := (hΛc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hf.continuousOn_fderivWithin hU (by simp))
  refine ⟨G, fun a ha a' ha' s hs ↦ ?_⟩
  have h := (hΛv.prod (convex_Icc 0 1)).norm_image_sub_le_of_norm_fderivWithin_le
    (hf.differentiableOn (by simp)) hG (Set.mk_mem_prod ha' hs) (Set.mk_mem_prod ha hs)
  have e1 : ‖(a, s) - (a', s)‖ = ‖a - a'‖ := by
    simp only [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero]
    exact max_eq_left (norm_nonneg _)
  rwa [e1] at h

/-- **Non-aliasing survives small rescalings.** If `S(ad_{H(s)})` is invertible on `[0, 1]`, so is
`S(ad_{(1+t)H(s)})` for `|t| < δ`, uniformly in `s` (tube lemma on the compact `[0, 1]`). -/
theorem exists_isUnit_scale {H : ℝ → 𝕄} (hc : ContinuousOn H (Icc 0 1))
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s))) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ → ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL ((((1 + t : ℝ)) : ℂ) • H s)) := by
  have hcont : Continuous (fun z : ℝ × Icc (0 : ℝ) 1 ↦ cellAvgL ((((1 + z.1 : ℝ)) : ℂ) • H z.2.1)) :=
    (contDiff_cellAvgL_mat (d := d)).continuous.comp
      ((Complex.continuous_ofReal.comp (continuous_const.add continuous_fst)).smul
        (hc.comp_continuous (continuous_subtype_val.comp continuous_snd) (fun z ↦ z.2.2)))
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ s ∈ (univ : Set (Icc (0 : ℝ) 1)),
      IsUnit (cellAvgL ((((1 + t : ℝ)) : ℂ) • H s.1)) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun s _ ↦ ?_
    have h0 : cellAvgL ((((1 + ((0 : ℝ), s).1 : ℝ)) : ℂ) • H ((0 : ℝ), s).2.1) ∈ {x : 𝕄 →L[ℝ] 𝕄 | IsUnit x} := by
      simp only [add_zero, Complex.ofReal_one, one_smul, mem_setOf_eq]
      exact hunit s.1 s.2
    exact hcont.continuousAt.preimage_mem_nhds ((Units.isOpen (R := 𝕄 →L[ℝ] 𝕄)).mem_nhds h0)
  obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.mp hev
  exact ⟨δ, hδ, fun t ht s hs ↦ hδP (by rwa [Real.dist_eq, sub_zero]) ⟨s, hs⟩ (mem_univ _)⟩

section Construct

variable {ι : Type} [Fintype ι]

/-- The tuned eigenvalues `(1 + Σ_j c_j χ_j) λ_p`. -/
def tunedLam (lam : Fin d → ℝ → ℝ) (χ : ι → ℝ → ℝ) (c : ι → ℝ) : Fin d → ℝ → ℝ :=
  fun p s ↦ (1 + ∑ j, c j * χ j s) * lam p s

/-- The tuned family `H_c = (1 + Σ_j c_j χ_j) H`. -/
def tunedH (H : ℝ → 𝕄) (χ : ι → ℝ → ℝ) (c : ι → ℝ) : ℝ → 𝕄 :=
  fun s ↦ (((1 + ∑ j, c j * χ j s : ℝ)) : ℂ) • H s

theorem tunedH_isHermitian {H : ℝ → 𝕄} (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) (χ : ι → ℝ → ℝ)
    (c : ι → ℝ) : ∀ s ∈ Icc (0 : ℝ) 1, (tunedH H χ c s).IsHermitian := by
  intro s hs
  show ((((1 + ∑ j, c j * χ j s : ℝ)) : ℂ) • H s)ᴴ = _
  rw [conjTranspose_smul, (hH s hs).eq, Complex.star_def, Complex.conj_ofReal]
  rfl

set_option maxHeartbeats 1000000 in
/-- **All-order tuning, construction (normalform.tex thm:tuneconstr; target B2).** Let `H` be `C^∞` Hermitian on
`[0, 1]`, non-aliased, flat at both ends, with smooth pointwise distinct eigenvalues `λ_p` and a smooth unitary
eigenframe `A`, and `K ≥ 1`. Let `χ_j` (`j ∈ ι`) be smooth on `[0, 1]` and vanish near `0` and `1`, and let
`e : ι → Fin d` reach every `p ≠ p₀`, with injective moment map `b ↦ (Σ_j b_j ∫₀¹ χ_j (λ_{e i} − λ_{p₀}))_i`. Then
there are `C` and tuning coefficients `a(T)`, `‖a(T)‖ ≤ 1/T`, such that for every integer `T ≥ 2` and every
slow-time evolution `U` of `T H` there is a real `θ` with
`‖V_{a(T)}(T) − e^{−iθ} U(1)‖ ≤ C T^{-K}`, `V_a = roundedClock ((1 + Σ_j a_j χ_j) H)`. -/
theorem tuning_construction (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s))) (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0)
    {lam : Fin d → ℝ → ℝ} {A : ℝ → 𝕄} {K : ℕ} (hK : 1 ≤ K)
    (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (hA : ContDiffOn ℝ ∞ A (Icc 0 1)) (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    (χ : ι → ℝ → ℝ) (hχ : ∀ j, ContDiffOn ℝ ∞ (χ j) (Icc 0 1))
    (hχ0 : ∀ j, χ j =ᶠ[𝓝 0] 0) (hχ1 : ∀ j, χ j =ᶠ[𝓝 1] 0)
    (p₀ : Fin d) (e : ι → Fin d) (he : ∀ p, p ≠ p₀ → ∃ i, e i = p)
    (hM : Function.Injective (fun b : ι → ℝ ↦ fun i ↦
      ∑ j, b j * ∫ s in (0 : ℝ)..1, χ j s * (lam (e i) s - lam p₀ s))) :
    ∃ C : ℝ, ∃ a : ℕ → ι → ℝ, (∀ T : ℕ, ‖a T‖ ≤ 1 / (T : ℝ)) ∧ ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄,
      IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • H s) U 0 1 →
      ∃ θ : ℝ, ‖roundedClock (tunedH H χ (a T)) T - Complex.exp (-I * (θ : ℂ)) • U 1‖ ≤ C / (T : ℝ) ^ K := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  -- the parallel-transport frame, flat at the ends
  obtain ⟨B, hB, -, hBu, hBu', hHB, hB0d⟩ := exists_frame_zero_diag hA hAu hAu' hHA
  have hB'0 := frameDeriv_flat hsm hB hlam hBu hBu' hHB hsep hB0d h0 hflat0
  have hB'1 := frameDeriv_flat hsm hB hlam hBu hBu' hHB hsep hB0d h1 hflat1
  -- the radius of the parameter ball
  choose Bχ hBχ using fun j ↦ isCompact_Icc.exists_bound_of_continuousOn (hχ j).continuousOn
  obtain ⟨δ, hδ, hδu⟩ := exists_isUnit_scale hsm.continuousOn hunit
  set Bs : ℝ := ∑ j, |Bχ j| with hBs
  have hBs0 : 0 ≤ Bs := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  set ρ : ℝ := min (1 / 2) (δ / 2) with hρ
  have hρ0 : 0 < ρ := lt_min (by norm_num) (by linarith)
  set r : ℝ := ρ / (Bs + 1) with hr
  have hr0 : 0 < r := div_pos hρ0 (by linarith)
  set Λ : Set (ι → ℝ) := closedBall 0 r with hΛdef
  have hΛc : IsCompact Λ := isCompact_closedBall 0 r
  have hΛv : Convex ℝ Λ := convex_closedBall 0 r
  have hΛ : UniqueDiffOn ℝ Λ := uniqueDiffOn_convex hΛv
    (by rw [hΛdef, interior_closedBall 0 hr0.ne']; exact ⟨0, Metric.mem_ball_self hr0⟩)
  have hsmall : ∀ c ∈ Λ, ∀ s ∈ Icc (0 : ℝ) 1, |∑ j, c j * χ j s| ≤ ρ := by
    intro c hc s hs
    calc |∑ j, c j * χ j s| ≤ ∑ j, |c j * χ j s| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, ‖c‖ * |Bχ j| := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm c j)
            ((show |χ j s| ≤ Bχ j by simpa [Real.norm_eq_abs] using hBχ j s hs).trans (le_abs_self _)) (abs_nonneg _) (norm_nonneg _)
      _ = ‖c‖ * Bs := by rw [Finset.mul_sum]
      _ ≤ r * (Bs + 1) := mul_le_mul (mem_closedBall_zero_iff.mp hc) (by linarith) hBs0 hr0.le
      _ = ρ := div_mul_cancel₀ _ (by linarith)
  have hρ1 : ρ ≤ 1 / 2 := min_le_left _ _
  have hρδ : ρ < δ := (min_le_right _ _).trans_lt (by linarith)
  -- the tuned family on the ball
  set S := Λ ×ˢ Icc (0 : ℝ) 1 with hS
  have hsnd : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ → F}, ContDiffOn ℝ ∞ g (Icc 0 1) →
      ContDiffOn ℝ ∞ (fun x : (ι → ℝ) × ℝ ↦ g x.2) S :=
    fun hg ↦ hg.comp contDiffOn_snd fun x hx ↦ hx.2
  have hscal : ContDiffOn ℝ ∞ (fun x : (ι → ℝ) × ℝ ↦ 1 + ∑ j, x.1 j * χ j x.2) S :=
    contDiffOn_const.add (ContDiffOn.sum fun j _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).contDiff.comp contDiff_fst).contDiffOn.mul
        (hsnd (hχ j)))
  have hHt_sm : ContDiffOn ℝ ∞ (fun x : (ι → ℝ) × ℝ ↦ tunedH H χ x.1 x.2) S :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hscal).smul (hsnd hsm)
  have hlamT : ∀ p, ContDiffOn ℝ ∞ (fun x : (ι → ℝ) × ℝ ↦ tunedLam lam χ x.1 p x.2) S :=
    fun p ↦ hscal.mul (hsnd (hlam p))
  have hHt_h := tunedH_isHermitian hH χ
  have hHt_unit : ∀ c ∈ Λ, ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (tunedH H χ c s)) := fun c hc s hs ↦
    hδu _ ((hsmall c hc s hs).trans_lt hρδ) s hs
  have hsepT : ∀ x ∈ S, ∀ p q, p ≠ q → tunedLam lam χ x.1 p x.2 ≠ tunedLam lam χ x.1 q x.2 := by
    intro x hx p q hpq heq
    have hpos : 0 < 1 + ∑ j, x.1 j * χ j x.2 := by
      have := (abs_le.mp ((hsmall x.1 hx.1 x.2 hx.2).trans hρ1)).1; linarith
    exact hsep x.2 hx.2 p q hpq (mul_left_cancel₀ hpos.ne' heq)
  have hHtB : ∀ c ∈ Λ, ∀ s ∈ Icc (0 : ℝ) 1,
      tunedH H χ c s * B s = B s * diagonal (fun p ↦ ((tunedLam lam χ c p s : ℝ) : ℂ)) := by
    intro c _ s hs
    simp only [tunedH]
    rw [Matrix.smul_mul, hHB s hs, ← Matrix.mul_smul]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [smul_apply, diagonal_apply_eq, tunedLam, smul_eq_mul]
      push_cast; ring
    · simp [hij]
  have hflatT : ∀ c : ι → ℝ, ∀ s₀ : ℝ, s₀ ∈ Icc (0 : ℝ) 1 → (∀ j, χ j =ᶠ[𝓝 s₀] 0) →
      (∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) s₀ = 0) →
      ∀ m, 1 ≤ m → iteratedDerivWithin m (tunedH H χ c) (Icc 0 1) s₀ = 0 := by
    intro c s₀ _ hχs hHs m hm
    have hev : ∀ᶠ s in 𝓝 s₀, tunedH H χ c s = H s := by
      filter_upwards [Filter.eventually_all.mpr hχs] with s hs
      simp only [tunedH, hs, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, Complex.ofReal_one,
        one_smul]
    have hev' : tunedH H χ c =ᶠ[𝓝[Icc 0 1] s₀] H := hev.filter_mono nhdsWithin_le_nhds
    rw [hev'.iteratedDerivWithin_eq hev.self_of_nhds]
    exact hHs m hm
  have hflatT0 : ∀ c ∈ Λ, ∀ m, 1 ≤ m → iteratedDerivWithin m (tunedH H χ c) (Icc 0 1) 0 = 0 :=
    fun c _ ↦ hflatT c 0 h0 hχ0 hflat0
  have hflatT1 : ∀ c ∈ Λ, ∀ m, 1 ≤ m → iteratedDerivWithin m (tunedH H χ c) (Icc 0 1) 1 = 0 :=
    fun c _ ↦ hflatT c 1 h1 hχ1 hflat1
  have hsc : ∀ c ∈ Λ, ContDiffOn ℝ ∞ (tunedH H χ c) (Icc 0 1) := fun c hc ↦ contDiffOn_slice hHt_sm hc
  -- the corrections
  set Φ : (ι → ℝ) → ℕ → ℝ → 𝕄 := fun c ↦ PhiOn (Icc 0 1) (tunedH H χ c) with hΦdef
  have hΦj : ∀ n, ContDiffOn ℝ ∞ (fun x : (ι → ℝ) × ℝ ↦ Φ x.1 n x.2) S :=
    contDiffOn_PhiOn_joint hΛ hHt_sm (fun x hx ↦ hHt_unit x.1 hx.1 x.2 hx.2)
  have hΦh : ∀ c ∈ Λ, ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (Φ c n s).IsHermitian := fun c hc n ↦
    PhiOn_isHermitian_of_isUnit (D := Icc 0 1) (tunedH H χ c) (hHt_h c) (hHt_unit c hc) n
  have hΦ0 : ∀ c ∈ Λ, ∀ n, 1 ≤ n → FlatAt (Icc 0 1) (Φ c n) 0 := fun c hc n _ m ↦
    PhiOn_flat_of_isUnit (tunedH H χ c) (hHt_h c) (hHt_unit c hc) (hsc c hc) h0 (hflatT0 c hc) n m
  have hΦ1 : ∀ c ∈ Λ, ∀ n, 1 ≤ n → FlatAt (Icc 0 1) (Φ c n) 1 := fun c hc n _ m ↦
    PhiOn_flat_of_isUnit (tunedH H χ c) (hHt_h c) (hHt_unit c hc) (hsc c hc) h1 (hflatT1 c hc) n m
  -- uniform comparison constants
  obtain ⟨C1, -, hC1⟩ := clock_sub_evolution_flat_uniform hΛc hΛ (tunedH H χ) hHt_sm (fun c _ ↦ hHt_h c) hHt_unit
    hflatT0 hflatT1 K
  obtain ⟨M, hMb⟩ := exists_nfFrameEvolBound_uniform hΛc hΛ hK (lam := tunedLam lam χ) (H := tunedH H χ)
    (A := B) (Φ := Φ) hlamT hsepT (fun c hc ↦ (hsc c hc).continuousOn) (fun c _ ↦ hHt_h c) hB hBu hBu' hHtB hΦj hΦh hΦ0 hΦ1
    hB'0 hB'1
  have hsep0 : ∀ x ∈ S, ∀ p q, p ≠ q → (fun _ : ι → ℝ ↦ lam) x.1 p x.2 ≠ (fun _ : ι → ℝ ↦ lam) x.1 q x.2 :=
    fun x hx ↦ hsep x.2 hx.2
  obtain ⟨M₀, hM0b⟩ := exists_nfFrameEvolBound_uniform hΛc hΛ hK (lam := fun _ : ι → ℝ ↦ lam)
    (H := fun _ : ι → ℝ ↦ H) (A := B) (Φ := fun _ _ _ ↦ (0 : 𝕄)) (fun p ↦ hsnd (hlam p)) hsep0
    (fun _ _ ↦ hsm.continuousOn) (fun _ _ ↦ hH) hB hBu hBu' (fun _ _ ↦ hHB) (fun _ ↦ contDiffOn_const)
    (fun _ _ _ _ _ ↦ isHermitian_zero) (fun _ _ _ _ ↦ flatAt_zero _ _) (fun _ _ _ _ ↦ flatAt_zero _ _) hB'0 hB'1
  have hM0 := hM0b 0 (mem_closedBall_self hr0.le)
  -- joint smoothness of the frame corrections and of the normal-form diagonals
  have hB' : ContDiffOn ℝ ∞ (derivWithin B (Icc 0 1)) (Icc 0 1) := hB.derivWithin hD (by simp)
  have hLj : ∀ (Ψ : (ι → ℝ) → ℕ → ℝ → 𝕄), (∀ n, ContDiffOn ℝ ∞ (fun x : (ι → ℝ) × ℝ ↦ Ψ x.1 n x.2) S) →
      ∀ n, ContDiffOn ℝ ∞ (fun x : (ι → ℝ) × ℝ ↦ frameL B (Ψ x.1) n x.2) S := by
    intro Ψ hΨ n
    by_cases hn : n = 1
    · have e : (fun x : (ι → ℝ) × ℝ ↦ frameL B (Ψ x.1) n x.2) = fun x ↦
          star (B x.2) * Ψ x.1 n x.2 * B x.2 - I • (star (B x.2) * derivWithin B (Icc 0 1) x.2) := by
        funext x; simp [frameL, hn]
      rw [e]
      exact (((hsnd (contDiffOn_star' hB)).mul (hΨ n)).mul (hsnd hB)).sub
        (((hsnd (contDiffOn_star' hB)).mul (hsnd hB')).const_smul I)
    · have e : (fun x : (ι → ℝ) × ℝ ↦ frameL B (Ψ x.1) n x.2) = fun x ↦ star (B x.2) * Ψ x.1 n x.2 * B x.2 := by
        funext x; simp [frameL, hn]
      rw [e]
      exact ((hsnd (contDiffOn_star' hB)).mul (hΨ n)).mul (hsnd hB)
  have hnfT := contDiffOn_nfRes_joint (L := fun c ↦ frameL B (Φ c)) hΛ hlamT (hLj Φ hΦj) hsepT
  have hnf0 := contDiffOn_nfRes_joint (lam := fun _ : ι → ℝ ↦ lam) (L := fun _ ↦ frameL B (fun _ _ ↦ 0)) hΛ
    (fun p ↦ hsnd (hlam p)) (hLj (fun _ _ _ ↦ 0) fun _ ↦ contDiffOn_const) hsep0
  have hentry : ∀ (p q : Fin d) {f : (ι → ℝ) × ℝ → 𝕄}, ContDiffOn ℝ ∞ f S →
      ContDiffOn ℝ ∞ (fun x ↦ f x p q) S := fun p q _ hf ↦
    ((entryCLM p q).restrictScalars ℝ).contDiff.comp_contDiffOn hf
  set gF : ℕ → Fin d → (ι → ℝ) × ℝ → ℂ := fun n p x ↦
    nfRes (tunedLam lam χ x.1) (frameL B (Φ x.1)) n x.2 p p - nfRes lam (frameL B (fun _ _ ↦ 0)) n x.2 p p
    with hgF
  have hgFs : ∀ n p, ContDiffOn ℝ ∞ (gF n p) S := fun n p ↦
    (hentry p p (hnfT n).1).sub (hentry p p (hnf0 n).1)
  set g : ℕ → Fin d → (ι → ℝ) → ℂ := fun n p c ↦ nfDriftTwo (tunedLam lam χ c) lam B (Φ c) p n with hg
  have hgint : ∀ n p c, g n p c = ∫ s in (0 : ℝ)..1, gF n p (c, s) := fun _ _ _ ↦ rfl
  have hII : ∀ n p, ∀ c ∈ Λ, IntervalIntegrable (fun s ↦ gF n p (c, s)) MeasureTheory.volume 0 1 :=
    fun n p c hc ↦ ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le zero_le_one]; exact (contDiffOn_slice (hgFs n p) hc).continuousOn)
  choose Gl hGl using fun n p ↦ exists_lipschitz_joint hΛc hΛv hΛ (hgFs n p)
  choose Gb hGb using fun n p ↦ exists_bound_joint hΛc (hgFs n p).continuousOn
  have hIoc : ∀ x ∈ uIoc (0 : ℝ) 1, x ∈ Icc (0 : ℝ) 1 := fun x hx ↦ by
    rw [uIoc_of_le zero_le_one] at hx; exact Ioc_subset_Icc_self hx
  have hg_bd : ∀ n p, ∀ c ∈ Λ, ‖g n p c‖ ≤ Gb n p := by
    intro n p c hc
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (fun x hx ↦ hGb n p c hc x (hIoc x hx))
    rwa [sub_zero, abs_one, mul_one] at this
  have hg_lip : ∀ n p, ∀ c ∈ Λ, ∀ c' ∈ Λ, ‖g n p c - g n p c'‖ ≤ Gl n p * ‖c - c'‖ := by
    intro n p c hc c' hc'
    rw [hgint, hgint, ← intervalIntegral.integral_sub (hII n p c hc) (hII n p c' hc')]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (fun x hx ↦ hGl n p c hc c' hc' x (hIoc x hx))
    rwa [sub_zero, abs_one, mul_one] at this
  -- order one vanishes identically
  have hg1 : ∀ p, ∀ c ∈ Λ, g 1 p c = 0 := by
    intro p c hc
    have hpt : ∀ s ∈ Icc (0 : ℝ) 1, gF 1 p (c, s) = 0 := by
      intro s hs
      have hHU : tunedH H χ c s = B s * diagonal (fun i ↦ ((tunedLam lam χ c i s : ℝ) : ℂ)) * star (B s) := by
        rw [← hHtB c hc s hs, Matrix.mul_assoc, hBu' s hs, Matrix.mul_one]
      have h := PhiOn_one_eigen_diag_of_ne (Icc 0 1) (tunedH H χ c) s (hBu s hs) (hBu' s hs) hHU
        (cellSinc_ne_of_isUnit (hBu s hs) (hBu' s hs) hHU (hHt_unit c hc s hs)) p
      have hX0 : ∀ (l : Fin d → ℝ → ℝ) L, nfX l L 0 = fun _ ↦ 0 := fun l L ↦ funext (nfX_zero l L)
      simp only [hgF, hΦdef, nfRes_succ, Finset.Ico_self, Finset.sum_empty, add_zero, hX0, frameL]
      simp only [Matrix.mul_zero, Matrix.zero_mul, zero_sub, Matrix.sub_apply, Matrix.neg_apply]
      rw [h]; ring
    rw [hgint, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℂ)) (fun s hs ↦ hpt s (by
      rw [uIcc_of_le zero_le_one] at hs; exact hs)), intervalIntegral.integral_zero]
  -- one bound for all drift data
  set G : ℝ := ∑ n ∈ Finset.range (K + 1), ∑ p, (|Gl n p| + |Gb n p|) with hGdef
  have hGle : ∀ n ∈ Finset.Ioc 0 K, ∀ p, |Gl n p| ≤ G ∧ |Gb n p| ≤ G := by
    intro n hn p
    have hnr : n ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by have := (Finset.mem_Ioc.mp hn).2; omega)
    have hinner : |Gl n p| + |Gb n p| ≤ ∑ q, (|Gl n q| + |Gb n q|) :=
      Finset.single_le_sum (f := fun q ↦ |Gl n q| + |Gb n q|) (fun q _ ↦ by positivity) (Finset.mem_univ p)
    have houter : ∑ q, (|Gl n q| + |Gb n q|) ≤ G :=
      Finset.single_le_sum (f := fun m ↦ ∑ q, (|Gl m q| + |Gb m q|)) (fun m _ ↦ by positivity) hnr
    exact ⟨by linarith [abs_nonneg (Gb n p)], by linarith [abs_nonneg (Gl n p)]⟩
  have hG0 : 0 ≤ G := by positivity
  -- the moment map and the perturbation
  set m : ι → ι → ℝ := fun j i ↦ ∫ s in (0 : ℝ)..1, χ j s * (lam (e i) s - lam p₀ s) with hmdef
  let Mlin : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun b i ↦ ∑ j, b j * m j i
      map_add' := fun x y ↦ by funext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun t x ↦ by funext i; simp [Finset.mul_sum, mul_assoc] }
  let Meq : (ι → ℝ) ≃L[ℝ] (ι → ℝ) := (LinearEquiv.ofInjectiveEndo Mlin hM).toContinuousLinearEquiv
  have hMeq : ∀ b i, Meq b i = ∑ j, b j * m j i := fun _ _ ↦ rfl
  set Eq : ℕ → (ι → ℝ) → (ι → ℝ) := fun T b i ↦ if 1 ≤ r * T then
      ∑ n ∈ Finset.Ioc 0 K, ((T : ℝ)⁻¹ ^ (n - 1)) *
        ((g n (e i) ((T : ℝ)⁻¹ • b)).re - (g n p₀ ((T : ℝ)⁻¹ • b)).re) else 0 with hEqdef
  have hinΛ : ∀ T : ℕ, 1 ≤ r * T → ∀ b ∈ closedBall (0 : ι → ℝ) 1, (T : ℝ)⁻¹ • b ∈ Λ := by
    intro T hT b hb
    have hTpos : (0 : ℝ) < T := by
      rcases (Nat.cast_nonneg T : (0 : ℝ) ≤ T).lt_or_eq with h | h
      · exact h
      · rw [← h, mul_zero] at hT; linarith
    rw [hΛdef, mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_natCast]
    rw [mem_closedBall_zero_iff] at hb
    calc (T : ℝ)⁻¹ * ‖b‖ ≤ (T : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ r := by rw [mul_one, inv_le_iff_one_le_mul₀ hTpos]; linarith
  have hpow1 : ∀ T : ℕ, 1 ≤ T → ∀ n, (T : ℝ)⁻¹ ^ n ≤ 1 := fun T hT n ↦
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hT))
  have hpowT : ∀ T : ℕ, 1 ≤ T → ∀ n, 2 ≤ n → (T : ℝ)⁻¹ ^ (n - 1) ≤ (T : ℝ)⁻¹ := fun T hT n hn ↦
    pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hT)) (by omega)
  have hcardK : ((Finset.Ioc 0 K).card : ℝ) = K := by rw [Nat.card_Ioc, Nat.sub_zero]
  have hE0 : ∀ T : ℕ, 1 ≤ T → ∀ b ∈ closedBall (0 : ι → ℝ) 1, ‖Eq T b‖ ≤ (2 * K * G) / T := by
    intro T hT b hb
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    simp only [hEqdef]
    split_ifs with hrT
    · have hc := hinΛ T hrT b hb
      rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ n ∈ Finset.Ioc 0 K, |(T : ℝ)⁻¹ ^ (n - 1) * ((g n (e i) ((T : ℝ)⁻¹ • b)).re -
            (g n p₀ ((T : ℝ)⁻¹ • b)).re)| ≤ ∑ _n ∈ Finset.Ioc 0 K, (T : ℝ)⁻¹ * (2 * G) := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            by_cases hn1 : n = 1
            · subst hn1
              rw [hg1 _ _ hc, hg1 _ _ hc]; simp only [Complex.zero_re, sub_self, mul_zero, abs_zero]; positivity
            · have hn2 : 2 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
              have hd : |(g n (e i) ((T : ℝ)⁻¹ • b)).re - (g n p₀ ((T : ℝ)⁻¹ • b)).re| ≤ 2 * G := by
                refine (abs_sub _ _).trans ?_
                have ha := (Complex.abs_re_le_norm _).trans ((hg_bd n (e i) _ hc).trans ((le_abs_self _).trans (hGle n hn (e i)).2))
                have hb' := (Complex.abs_re_le_norm _).trans ((hg_bd n p₀ _ hc).trans ((le_abs_self _).trans (hGle n hn p₀).2))
                linarith
              rw [abs_mul, abs_of_nonneg (by positivity)]
              exact mul_le_mul (hpowT T hT n hn2) hd (abs_nonneg _) (by positivity)
        _ = 2 * K * G / T := by rw [Finset.sum_const, nsmul_eq_mul, hcardK]; ring
    · rw [norm_zero]; positivity
  have hE1 : ∀ T : ℕ, 1 ≤ T → ∀ b ∈ closedBall (0 : ι → ℝ) 1, ∀ b' ∈ closedBall (0 : ι → ℝ) 1,
      ‖Eq T b - Eq T b'‖ ≤ (2 * K * G) / T * ‖b - b'‖ := by
    intro T hT b hb b' hb'
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    simp only [Pi.sub_apply, hEqdef]
    split_ifs with hrT
    · have hc := hinΛ T hrT b hb
      have hc' := hinΛ T hrT b' hb'
      have hcc : ‖(T : ℝ)⁻¹ • b - (T : ℝ)⁻¹ • b'‖ = (T : ℝ)⁻¹ * ‖b - b'‖ := by
        rw [← smul_sub, norm_smul, norm_inv, Real.norm_natCast]
      rw [← Finset.sum_sub_distrib, Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ n ∈ Finset.Ioc 0 K, |(T : ℝ)⁻¹ ^ (n - 1) * ((g n (e i) ((T : ℝ)⁻¹ • b)).re -
            (g n p₀ ((T : ℝ)⁻¹ • b)).re) - (T : ℝ)⁻¹ ^ (n - 1) * ((g n (e i) ((T : ℝ)⁻¹ • b')).re -
            (g n p₀ ((T : ℝ)⁻¹ • b')).re)| ≤ ∑ _n ∈ Finset.Ioc 0 K, 2 * G * ((T : ℝ)⁻¹ * ‖b - b'‖) := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
            have hl : ∀ q, |(g n q ((T : ℝ)⁻¹ • b)).re - (g n q ((T : ℝ)⁻¹ • b')).re| ≤
                G * ((T : ℝ)⁻¹ * ‖b - b'‖) := by
              intro q
              rw [← Complex.sub_re, ← hcc]
              exact (Complex.abs_re_le_norm _).trans ((hg_lip n q _ hc _ hc').trans
                (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hGle n hn q).1) (norm_nonneg _)))
            have hd : |(g n (e i) ((T : ℝ)⁻¹ • b)).re - (g n p₀ ((T : ℝ)⁻¹ • b)).re -
                ((g n (e i) ((T : ℝ)⁻¹ • b')).re - (g n p₀ ((T : ℝ)⁻¹ • b')).re)| ≤
                2 * G * ((T : ℝ)⁻¹ * ‖b - b'‖) := by
              have e1 : (g n (e i) ((T : ℝ)⁻¹ • b)).re - (g n p₀ ((T : ℝ)⁻¹ • b)).re -
                  ((g n (e i) ((T : ℝ)⁻¹ • b')).re - (g n p₀ ((T : ℝ)⁻¹ • b')).re) =
                  ((g n (e i) ((T : ℝ)⁻¹ • b)).re - (g n (e i) ((T : ℝ)⁻¹ • b')).re) -
                  ((g n p₀ ((T : ℝ)⁻¹ • b)).re - (g n p₀ ((T : ℝ)⁻¹ • b')).re) := by ring
              rw [e1]
              refine (abs_sub _ _).trans ?_
              have := hl (e i); have := hl p₀; linarith
            calc (T : ℝ)⁻¹ ^ (n - 1) * |_| ≤ 1 * (2 * G * ((T : ℝ)⁻¹ * ‖b - b'‖)) :=
                  mul_le_mul (hpow1 T hT _) hd (abs_nonneg _) zero_le_one
              _ = 2 * G * ((T : ℝ)⁻¹ * ‖b - b'‖) := one_mul _
        _ = 2 * K * G / T * ‖b - b'‖ := by rw [Finset.sum_const, nsmul_eq_mul, hcardK]; ring
    · rw [sub_zero, norm_zero]; positivity
  obtain ⟨T₀, hT₀⟩ := exists_tuning_fixedPoint Meq Eq hE0 hE1
  set T₁ : ℕ := max T₀ (max 2 ⌈1 / r⌉₊) with hT₁
  have hex : ∀ T : ℕ, ∃ b ∈ closedBall (0 : ι → ℝ) 1, T₁ ≤ T → Meq b + Eq T b = 0 := by
    intro T
    by_cases hT : T₁ ≤ T
    · obtain ⟨b, hb, hb'⟩ := hT₀ T (le_trans (le_max_left _ _) hT)
      exact ⟨b, hb, fun _ ↦ hb'⟩
    · exact ⟨0, mem_closedBall_self zero_le_one, fun h ↦ absurd h hT⟩
  choose b hb hbeq using hex
  set a : ℕ → ι → ℝ := fun T ↦ (T : ℝ)⁻¹ • b T with hadef
  have ha : ∀ T : ℕ, ‖a T‖ ≤ 1 / (T : ℝ) := by
    intro T
    rw [hadef, norm_smul, norm_inv, Real.norm_natCast, one_div]
    have := mem_closedBall_zero_iff.mp (hb T)
    calc (T : ℝ)⁻¹ * ‖b T‖ ≤ (T : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left this (by positivity)
      _ = (T : ℝ)⁻¹ := mul_one _
  -- the constants
  set μ : ι → Fin d → ℝ := fun j p ↦ ∫ s in (0 : ℝ)..1, χ j s * lam p s with hμdef
  have hχlam : ∀ j p, IntervalIntegrable (fun s ↦ χ j s * lam p s) MeasureTheory.volume 0 1 := fun j p ↦
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le zero_le_one]; exact (hχ j).continuousOn.mul (hlam p).continuousOn)
  have hm : ∀ j i, m j i = μ j (e i) - μ j p₀ := by
    intro j i
    simp only [hmdef, hμdef, mul_sub]
    exact intervalIntegral.integral_sub (hχlam j (e i)) (hχlam j p₀)
  have hlint : ∀ c : ι → ℝ, ∀ p, ∫ s in (0 : ℝ)..1, (tunedLam lam χ c p s - lam p s) = ∑ j, c j * μ j p := by
    intro c p
    have e1 : (fun s ↦ tunedLam lam χ c p s - lam p s) = fun s ↦ ∑ j, c j * (χ j s * lam p s) := by
      funext s; simp only [tunedLam]; rw [add_mul, one_mul, add_sub_cancel_left, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [e1, intervalIntegral.integral_finset_sum fun j _ ↦ (hχlam j p).const_mul (c j)]
    exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _
  set Cb : ℝ := ∑ p, ∑ n ∈ Finset.Ioc 0 K, Gb n p with hCbdef
  set Mtot : ℝ := M + M₀ * (‖B 0‖ * Real.exp Cb * ‖star (B 0)‖) with hMtot
  set C' : ℝ := C1 + Mtot with hC'
  refine ⟨max (|C'| * (3 + |C'|)) (2 * (T₁ : ℝ) ^ K), a, ha, fun T hT2 U hU ↦ ?_⟩
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  have hTpos : (0 : ℝ) < T := by linarith
  have hTK : (1 : ℝ) ≤ (T : ℝ) ^ K := one_le_pow₀ hT1
  have hTKpos : (0 : ℝ) < (T : ℝ) ^ K := by linarith
  have hU1 : star (U 1) * U 1 = 1 := hU.2.2.1 1 h1
  have hVu : ∀ c : ι → ℝ, star (roundedClock (tunedH H χ c) T) * roundedClock (tunedH H χ c) T = 1 :=
    fun c ↦ Unitary.star_mul_self_of_mem (roundedClock_mem_unitary _ (hHt_h c) (by omega))
  by_cases hTT : T₁ ≤ T
  · -- the tuned regime
    have hrT : 1 ≤ r * T := by
      have hc1 : (⌈1 / r⌉₊ : ℝ) ≤ T := by
        exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hTT
      have := (Nat.le_ceil (1 / r)).trans hc1
      rw [div_le_iff₀ hr0] at this; linarith
    set c := a T with hcdef
    have hc : c ∈ Λ := hinΛ T hrT (b T) (hb T)
    obtain ⟨Y, hY⟩ := exists_evolution_corrGen (tunedH H χ c) (hHt_h c) (hHt_unit c hc) (hsc c hc) K T
    have hclock := hC1 c hc T hT2 Y hY
    have hIcc : Finset.Icc 1 K = Finset.Ioc 0 K := by ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hY' : IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • (tunedH H χ c s +
        ∑ n ∈ Finset.Ioc 0 K, ((T : ℝ))⁻¹ ^ n • Φ c n s)) Y 0 1 := by
      have e1 : (fun s ↦ ((T : ℝ) : ℂ) • corrGen (tunedH H χ c) (PhiOn (Icc 0 1) (tunedH H χ c)) K (1 / T) s) =
          (fun s ↦ ((T : ℝ) : ℂ) • (tunedH H χ c s + ∑ n ∈ Finset.Ioc 0 K, ((T : ℝ))⁻¹ ^ n • Φ c n s)) := by
        funext s; rw [corrGen, one_div, hIcc]
      exact e1 ▸ hY
    have hent' : ∀ n p, ContinuousOn (fun s ↦ nfRes (tunedLam lam χ c) (frameL B (Φ c)) n s p p) (Icc 0 1) :=
      fun n p ↦ (contDiffOn_slice (hentry p p (hnfT n).1) hc).continuousOn
    have hent : ∀ n p, ContinuousOn (fun s ↦ nfRes lam (frameL B (fun _ _ ↦ 0)) n s p p) (Icc 0 1) :=
      fun n p ↦ (contDiffOn_slice (hentry p p (hnf0 n).1) hc).continuousOn
    have hCb : ∑ p, ∑ n ∈ Finset.Ioc 0 K, ‖nfDriftTwo (tunedLam lam χ c) lam B (Φ c) p n‖ ≤ Cb :=
      Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun n _ ↦ hg_bd n p c hc
    have hnf := nf_cor_fixed_evolution_two_of_const (fun p ↦ (contDiffOn_slice (hlamT p) hc).continuousOn)
      (fun p ↦ (hlam p).continuousOn) hBu hent' hent (hMb c hc) hM0 hCb (T : ℝ) hT1 Y U hY' hU
    set Ω : Fin d → ℂ := fun p ↦ (((T : ℝ) * ∫ s in (0 : ℝ)..1, (tunedLam lam χ c p s - lam p s) : ℝ) : ℂ) +
      ∑ n ∈ Finset.Ioc 0 K, (((T : ℝ)⁻¹ ^ (n - 1) : ℝ) : ℂ) * nfDriftTwo (tunedLam lam χ c) lam B (Φ c) p n
      with hΩ
    have htot : ‖roundedClock (tunedH H χ c) T - U 1 * (B 0 * diagonal (fun p ↦ Complex.exp (-I * Ω p)) *
        star (B 0))‖ ≤ C' / (T : ℝ) ^ K := by
      refine (norm_sub_le_norm_sub_add_norm_sub _ (Y 1) _).trans ?_
      rw [hC', add_div]
      exact add_le_add hclock hnf
    -- real parts
    have hreΩ : ∀ p, (Ω p).re = ∑ j, b T j * μ j p +
        ∑ n ∈ Finset.Ioc 0 K, (T : ℝ)⁻¹ ^ (n - 1) * (g n p c).re := by
      intro p
      simp only [hΩ, Complex.add_re, Complex.ofReal_re, Complex.re_sum, Complex.re_ofReal_mul]
      congr 1
      rw [hlint, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [hcdef, hadef, Pi.smul_apply, smul_eq_mul]
      field_simp
    have hcomp : ∀ i, (Ω (e i)).re - (Ω p₀).re = (Meq (b T) + Eq T (b T)) i := by
      intro i
      rw [Pi.add_apply, hMeq, hreΩ, hreΩ]
      simp only [hEqdef, if_pos hrT, hm]
      simp only [hcdef, hadef]
      have e2 : ∑ j, b T j * μ j (e i) - ∑ j, b T j * μ j p₀ = ∑ j, b T j * (μ j (e i) - μ j p₀) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      have e3 : ∑ n ∈ Finset.Ioc 0 K, (T : ℝ)⁻¹ ^ (n - 1) * (g n (e i) ((T : ℝ)⁻¹ • b T)).re -
          ∑ n ∈ Finset.Ioc 0 K, (T : ℝ)⁻¹ ^ (n - 1) * (g n p₀ ((T : ℝ)⁻¹ • b T)).re =
          ∑ n ∈ Finset.Ioc 0 K, (T : ℝ)⁻¹ ^ (n - 1) *
            ((g n (e i) ((T : ℝ)⁻¹ • b T)).re - (g n p₀ ((T : ℝ)⁻¹ • b T)).re) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun n _ ↦ by ring
      linear_combination e2 + e3
    have hre : ∀ p, (Ω p).re = (Ω p₀).re := by
      intro p
      by_cases hp : p = p₀
      · rw [hp]
      · obtain ⟨i, rfl⟩ := he p hp
        have := hcomp i
        rw [hbeq T hTT, Pi.zero_apply] at this
        linarith
    refine ⟨(Ω p₀).re, ?_⟩
    have hfin := norm_sub_phase_le_of_re hU1 (hVu c) (hBu 0 h0) (hBu' 0 h0) htot hre
    have hε0 : 0 ≤ C' / (T : ℝ) ^ K := (norm_nonneg _).trans htot
    have hεle : C' / (T : ℝ) ^ K ≤ |C'| / (T : ℝ) ^ K :=
      div_le_div_of_nonneg_right (le_abs_self _) hTKpos.le
    have hεC : |C'| / (T : ℝ) ^ K ≤ |C'| := div_le_self (abs_nonneg _) hTK
    refine hfin.trans ?_
    calc C' / (T : ℝ) ^ K + C' / (T : ℝ) ^ K * (2 + C' / (T : ℝ) ^ K)
        = C' / (T : ℝ) ^ K * (3 + C' / (T : ℝ) ^ K) := by ring
      _ ≤ |C'| / (T : ℝ) ^ K * (3 + |C'|) :=
          mul_le_mul hεle (add_le_add le_rfl (hεle.trans hεC)) (add_nonneg (by norm_num) hε0) (div_nonneg (abs_nonneg _) hTKpos.le)
      _ = |C'| * (3 + |C'|) / (T : ℝ) ^ K := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_left _ _) hTKpos.le
  · -- small `T`: the trivial bound `2`
    refine ⟨0, ?_⟩
    have hTle : (T : ℝ) ^ K ≤ (T₁ : ℝ) ^ K :=
      pow_le_pow_left₀ hTpos.le (by exact_mod_cast (not_le.mp hTT).le) K
    have h2 : ‖roundedClock (tunedH H χ (a T)) T - Complex.exp (-I * ((0 : ℝ) : ℂ)) • U 1‖ ≤ 2 := by
      rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
      refine (norm_sub_le _ _).trans ?_
      have := norm_le_one_of_star_mul_self (hVu (a T))
      have := norm_le_one_of_star_mul_self hU1
      linarith
    refine h2.trans ?_
    rw [le_div_iff₀ hTKpos]
    calc (2 : ℝ) * (T : ℝ) ^ K ≤ 2 * (T₁ : ℝ) ^ K := by linarith
      _ ≤ _ := le_max_right _ _

end Construct

section Moments

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Smooth functions with topological support in `]0, 1[` (the tuning functions of `cor:tune`). -/
def testFns : Submodule ℝ (ℝ → ℝ) where
  carrier := {g | ContDiff ℝ ∞ g ∧ tsupport g ⊆ Ioo 0 1}
  add_mem' := fun {f g} hf hg ↦ ⟨hf.1.add hg.1, (tsupport_add f g).trans (union_subset hf.2 hg.2)⟩
  zero_mem' := ⟨contDiff_const, by rw [tsupport_zero]; exact empty_subset _⟩
  smul_mem' := fun c g hg ↦ ⟨contDiff_const.smul hg.1,
    (tsupport_smul_subset_right (fun _ ↦ c) g).trans hg.2⟩

/-- The moments `g ↦ (∫₀¹ g f_i)_i` on the tuning functions. -/
def momentMap (f : ι → ℝ → ℝ) (hf : ∀ i, ContinuousOn (f i) (Icc 0 1)) : testFns →ₗ[ℝ] (ι → ℝ) where
  toFun g i := ∫ s in (0 : ℝ)..1, g.1 s * f i s
  map_add' g h := by
    funext i
    have hi : ∀ k : testFns, IntervalIntegrable (fun s ↦ k.1 s * f i s) MeasureTheory.volume 0 1 := fun k ↦
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le zero_le_one]; exact k.2.1.continuous.continuousOn.mul (hf i))
    simp only [Submodule.coe_add, Pi.add_apply, add_mul, Pi.add_apply]
    exact intervalIntegral.integral_add (hi g) (hi h)
  map_smul' c g := by
    funext i
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]
    exact intervalIntegral.integral_const_mul _ _

/-- **Tuning functions with prescribed moments.** If `f_i` (`i ∈ ι`) are continuous on `[0, 1]` and linearly
independent on `]0, 1[`, there are smooth `χ_j` with topological support in `]0, 1[` and `∫₀¹ χ_j f_i = δ_{ji}`
(fundamental lemma of the calculus of variations, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`). -/
theorem exists_test_moments (f : ι → ℝ → ℝ) (hf : ∀ i, ContinuousOn (f i) (Icc 0 1))
    (hind : LinearIndependent ℝ (fun i ↦ fun s : Ioo (0 : ℝ) 1 ↦ f i s)) :
    ∃ χ : ι → ℝ → ℝ, (∀ j, ContDiff ℝ ∞ (χ j)) ∧ (∀ j, tsupport (χ j) ⊆ Ioo 0 1) ∧
      ∀ j i, ∫ s in (0 : ℝ)..1, χ j s * f i s = (Pi.single j (1 : ℝ) : ι → ℝ) i := by
  classical
  have hsurj : LinearMap.range (momentMap f hf) = ⊤ := by
    by_contra hne
    obtain ⟨α, hα0, hαk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    set c : ι → ℝ := fun i ↦ α (fun j ↦ if i = j then 1 else 0) with hc
    set F : ℝ → ℝ := fun s ↦ ∑ i, c i * f i s with hF
    have hFc : ContinuousOn F (Icc 0 1) := continuousOn_finset_sum _ fun i _ ↦ continuousOn_const.mul (hf i)
    have hαv : ∀ v : ι → ℝ, α v = ∑ i, v i * c i := fun v ↦ by
      rw [LinearMap.pi_apply_eq_sum_univ α v]; rfl
    have hint : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioo 0 1 →
        ∫ x, g x • F x = 0 := by
      intro g hg _ hgs
      have hout : ∀ x, x ∉ Ioc (0 : ℝ) 1 → g x • F x = 0 := fun x hx ↦ by
        have : x ∉ tsupport g := fun h ↦ hx (Ioo_subset_Ioc_self (hgs h))
        rw [image_eq_zero_of_notMem_tsupport this, zero_smul]
      rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hout,
        ← intervalIntegral.integral_of_le zero_le_one]
      have hmem : momentMap f hf ⟨g, hg, hgs⟩ ∈ LinearMap.ker α :=
        hαk (LinearMap.mem_range_self _ _)
      rw [LinearMap.mem_ker, hαv] at hmem
      have hii : ∀ i, IntervalIntegrable (fun s ↦ c i * (g s * f i s)) MeasureTheory.volume 0 1 := fun i ↦
        (ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le zero_le_one]; exact hg.continuous.continuousOn.mul (hf i))).const_mul _
      have e1 : (fun x ↦ g x • F x) = fun x ↦ ∑ i, c i * (g x * f i x) := by
        funext x; simp only [hF, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [e1, intervalIntegral.integral_finset_sum fun i _ ↦ hii i]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hmem
      rw [intervalIntegral.integral_const_mul, mul_comm]
      rfl
    have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hFc.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo) hint
    have hae' : F =ᵐ[MeasureTheory.volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ 0 :=
      (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mpr hae
    have hEq := MeasureTheory.Measure.eqOn_open_of_ae_eq hae' isOpen_Ioo (hFc.mono Ioo_subset_Icc_self)
      continuousOn_const
    have hc0 := Fintype.linearIndependent_iff.mp hind c (by
      funext s
      simpa [hF, Finset.sum_apply] using hEq s.2)
    apply hα0
    exact LinearMap.ext fun v ↦ by rw [hαv]; simp [hc0]
  choose g hg using fun j ↦ (LinearMap.range_eq_top.mp hsurj) (Pi.single j (1 : ℝ))
  refine ⟨fun j ↦ (g j).1, fun j ↦ (g j).2.1, fun j ↦ (g j).2.2, fun j i ↦ ?_⟩
  exact congrFun (hg j) i

end Moments

/-- **All-order tuning, construction, under the hypothesis of `cor:tune` (normalform.tex thm:tuneconstr).** Let `H`
be `C^∞` Hermitian on `[0, 1]`, non-aliased, flat at both ends, with smooth pointwise distinct eigenvalues `λ_p` and a
smooth unitary eigenframe, and let the gaps `λ_p − λ_{p₀}`, `p ≠ p₀`, be linearly independent on `]0, 1[`. Then there
are tuning functions `χ_p` (`p ≠ p₀`), smooth with topological support in `]0, 1[`, and for every `K ≥ 1` a constant
`C` and coefficients `a(T)`, `‖a(T)‖ ≤ 1/T`, such that for every integer `T ≥ 2` and every slow-time evolution `U`
of `T H` some real `θ` gives `‖V_{a(T)}(T) − e^{−iθ} U(1)‖ ≤ C T^{-K}`, `V_a = roundedClock ((1 + Σ_p a_p χ_p) H)`. -/
theorem tuning_construction_of_linearIndependent (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s))) (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0)
    {lam : Fin d → ℝ → ℝ} {A : ℝ → 𝕄}
    (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (hA : ContDiffOn ℝ ∞ A (Icc 0 1)) (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    (p₀ : Fin d)
    (hind : LinearIndependent ℝ fun p : {p : Fin d // p ≠ p₀} ↦ fun s : Ioo (0 : ℝ) 1 ↦ lam p s - lam p₀ s) :
    ∃ χ : {p : Fin d // p ≠ p₀} → ℝ → ℝ, (∀ j, ContDiff ℝ ∞ (χ j)) ∧ (∀ j, tsupport (χ j) ⊆ Ioo 0 1) ∧
      ∀ K : ℕ, 1 ≤ K → ∃ C : ℝ, ∃ a : ℕ → {p : Fin d // p ≠ p₀} → ℝ, (∀ T : ℕ, ‖a T‖ ≤ 1 / (T : ℝ)) ∧
        ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄, IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • H s) U 0 1 →
          ∃ θ : ℝ, ‖roundedClock (tunedH H χ (a T)) T - Complex.exp (-I * (θ : ℂ)) • U 1‖ ≤
            C / (T : ℝ) ^ K := by
  obtain ⟨χ, hχs, hχt, hχm⟩ := exists_test_moments (fun p : {p : Fin d // p ≠ p₀} ↦ fun s ↦ lam p s - lam p₀ s)
    (fun p ↦ (hlam p.1).continuousOn.sub (hlam p₀).continuousOn) hind
  have hend : ∀ j, ∀ x : ℝ, x ∉ Ioo (0 : ℝ) 1 → χ j =ᶠ[𝓝 x] 0 := fun j x hx ↦
    notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (hχt j h)
  refine ⟨χ, hχs, hχt, fun K hK ↦ ?_⟩
  refine tuning_construction H hH hunit hsm hflat0 hflat1 hK hlam hsep hA hAu hAu' hHA χ
    (fun j ↦ (hχs j).contDiffOn) (fun j ↦ hend j 0 (fun h ↦ lt_irrefl _ h.1))
    (fun j ↦ hend j 1 (fun h ↦ lt_irrefl _ h.2)) p₀ Subtype.val (fun p hp ↦ ⟨⟨p, hp⟩, rfl⟩) ?_
  intro b b' hbb
  funext i
  have h := congrFun hbb i
  simp only [hχm, Pi.single_apply, mul_ite, mul_one, mul_zero] at h
  simpa using h

/-- **All-order tuning, construction, under simple spectrum (normalform.tex thm:tuneconstr, target B2).** Let `H` be
`C^∞` Hermitian on `[0, 1]`, non-aliased, flat at both ends, with simple spectrum at every `s ∈ [0, 1]`, and let the
gaps `λ_p − λ_{p₀}` (`p ≠ p₀`) of the ordered eigenvalues `λ = sortedEig H` be linearly independent on `]0, 1[`. Then
there are tuning functions `χ_p` (`p ≠ p₀`), smooth with topological support in `]0, 1[`, and for every `K ≥ 1` a
constant `C` and coefficients `a(T)`, `‖a(T)‖ ≤ 1/T`, such that for every integer `T ≥ 2` and every slow-time
evolution `U` of `T H` some real `θ` gives `‖V_{a(T)}(T) − e^{−iθ} U(1)‖ ≤ C T^{-K}`,
`V_a = roundedClock ((1 + Σ_p a_p χ_p) H)`. -/
theorem tuning_construction_simple (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s))) (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0)
    (hsimple : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), Function.Injective (hH s hs).eigenvalues) (p₀ : Fin d)
    (hind : LinearIndependent ℝ fun p : {p : Fin d // p ≠ p₀} ↦
      fun s : Ioo (0 : ℝ) 1 ↦ sortedEig H p s - sortedEig H p₀ s) :
    ∃ χ : {p : Fin d // p ≠ p₀} → ℝ → ℝ, (∀ j, ContDiff ℝ ∞ (χ j)) ∧ (∀ j, tsupport (χ j) ⊆ Ioo 0 1) ∧
      ∀ K : ℕ, 1 ≤ K → ∃ C : ℝ, ∃ a : ℕ → {p : Fin d // p ≠ p₀} → ℝ, (∀ T : ℕ, ‖a T‖ ≤ 1 / (T : ℝ)) ∧
        ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄, IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • H s) U 0 1 →
          ∃ θ : ℝ, ‖roundedClock (tunedH H χ (a T)) T - Complex.exp (-I * (θ : ℂ)) • U 1‖ ≤
            C / (T : ℝ) ^ K := by
  obtain ⟨hlam, hsep, hdiag⟩ := exists_smooth_eigenvalues H hH hsm hflat0 hflat1 hsimple
  obtain ⟨A, hA, hAu, hAu', hHA⟩ := exists_smooth_eigenframe hsm hlam hsep hdiag
  exact tuning_construction_of_linearIndependent H hH hunit hsm hflat0 hflat1 hlam hsep hA hAu hAu' hHA p₀ hind

end RoundedClocksExt
