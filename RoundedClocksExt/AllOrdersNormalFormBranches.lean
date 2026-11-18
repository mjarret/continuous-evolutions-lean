/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersNormalFormSpectral
public import RoundedClocksExt.AllOrdersCorDatFlat
public import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Items (15c), (15d): smooth eigenvalue branches from simple spectrum

normalform.tex, paragraph "Smooth eigenvalue branches from H (pass 6-12)". If `H` is `C^∞` and Hermitian on
`[0, 1]`, flat at both ends, with simple spectrum at every `s`, then its eigenvalues in decreasing order
(`sortedEig`) are `C^∞` on `[0, 1]`, and `H(s)` is unitarily diagonalized with eigenvalues `sortedEig H · s`. So the
spectral input of `nf_clock_fixed_flat_spectral` and `nf_tune_*_iff_spectral` follows from simple spectrum.

* `sortedEig_contDiffWithinAt`: implicit function theorem for `f(s, x) = Re det(x − H̃(s))` at the simple
  root `λ_q(s₀)` (`H̃` the flat extension of `H` past the ends), then a counting argument: near `s₀` the
  `d` implicit branches are strictly decreasing roots, hence equal to the ordered eigenvalues;
* `exists_smooth_eigenvalues`: the spectral input;
* `nf_clock_fixed_flat_simple`, `nf_tune_phase_iff_simple`, `nf_tune_exact_iff_simple`: items (15c), (15d) under
  simple spectrum.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The eigenvalues of `H s` in decreasing order (`0` where `H s` is not Hermitian). -/
def sortedEig (H : ℝ → 𝕄) (p : Fin d) (s : ℝ) : ℝ :=
  if h : (H s).IsHermitian then h.eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm p) else 0

/-- The relabelling `Fin d ≃ Fin d` from the decreasing order to Mathlib's labelling `eigenvalues`. -/
def sortPerm (d : ℕ) : Fin d ≃ Fin d :=
  (finCongr (Fintype.card_fin d).symm).trans (Fintype.equivOfCardEq (Fintype.card_fin _))

theorem sortedEig_eq {H : ℝ → 𝕄} {s : ℝ} (h : (H s).IsHermitian) (p : Fin d) :
    sortedEig H p s = h.eigenvalues (sortPerm d p) := by
  simp [sortedEig, dif_pos h, sortPerm, Matrix.IsHermitian.eigenvalues]

theorem sortedEig_strictAnti {H : ℝ → 𝕄} {s : ℝ} (h : (H s).IsHermitian) (hinj : Function.Injective h.eigenvalues) :
    StrictAnti (fun p ↦ sortedEig H p s) := by
  refine Antitone.strictAnti_of_injective (fun a b hab ↦ ?_) (fun a b hab ↦ ?_)
  · simp only [sortedEig, dif_pos h]
    exact h.eigenvalues₀_antitone (by simpa using hab)
  · simp only [sortedEig_eq h] at hab
    exact (sortPerm d).injective (hinj hab)

theorem det_scalar_sub_eq_prod {A : 𝕄} (hA : A.IsHermitian) (x : ℂ) :
    (Matrix.scalar (Fin d) x - A).det = ∏ i, (x - (hA.eigenvalues i : ℂ)) := by
  have h := congrArg (Polynomial.eval x) hA.charpoly_eq
  rw [Matrix.eval_charpoly] at h
  simpa [Polynomial.eval_prod] using h

theorem contDiffAt_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : E → 𝕄} {z : E}
    {n : WithTop ℕ∞} (hM : ∀ i j, ContDiffAt ℝ n (fun z ↦ M z i j) z) :
    ContDiffAt ℝ n (fun z ↦ (M z).det) z := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (contDiffAt_prod fun i _ ↦ hM (σ i) i)

/-- Two strictly decreasing enumerations of `Fin d`, the first taking values in the range of the second, agree. -/
theorem strictAnti_eq_of_forall_exists {g l : Fin d → ℝ} (hg : StrictAnti g) (hl : StrictAnti l)
    (h : ∀ q, ∃ p, g q = l p) : g = l := by
  have hsub : Finset.univ.image g ⊆ Finset.univ.image l := by
    intro x hx
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨p, hp⟩ := h q
    exact Finset.mem_image.2 ⟨p, Finset.mem_univ _, hp.symm⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_image_of_injective _ hg.injective, Finset.card_image_of_injective _ hl.injective])
  refine (hg.range_inj hl).1 ?_
  have h2 := congrArg (fun t : Finset ℝ ↦ (t : Set ℝ)) heq
  simpa [Finset.coe_image] using h2

/-- The flat extension `H̃(u) = H(clampHalf((u + 1/2)/2))` is `C^∞` at every point of `[0, 1]`. -/
theorem contDiffAt_flatExt (H : ℝ → 𝕄) (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (fun u ↦ H (clampHalf ((u + 1 / 2) / 2))) s := by
  have h1 := (contDiffOn_comp_clampHalf H hsm hflat0 hflat1).1
  have h2 : ContDiffOn ℝ ∞ (fun u : ℝ ↦ (u + 1 / 2) / 2) (Icc (-1 / 2) (3 / 2)) := by fun_prop
  have h3 : ContDiffOn ℝ ∞ (fun u ↦ H (clampHalf ((u + 1 / 2) / 2))) (Icc (-1 / 2) (3 / 2)) :=
    h1.comp h2 (fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  exact h3.contDiffAt (Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2]))

theorem flatExt_eq (H : ℝ → 𝕄) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : H (clampHalf ((s + 1 / 2) / 2)) = H s := by
  rw [clampHalf_of_mem ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  congr 1
  ring

/-- **Local smoothness of the ordered eigenvalues** (normalform.tex, pass 6-12). -/
theorem sortedEig_contDiffWithinAt (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0)
    (hsimple : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), Function.Injective (hH s hs).eigenvalues)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (q : Fin d) :
    ContDiffWithinAt ℝ ∞ (sortedEig H q) (Icc 0 1) s₀ := by
  set Ht : ℝ → 𝕄 := fun u ↦ H (clampHalf ((u + 1 / 2) / 2)) with hHt
  set f : ℝ × ℝ → ℝ := fun z ↦ (Matrix.scalar (Fin d) ((z.2 : ℝ) : ℂ) - Ht z.1).det.re with hf
  have hanti : ∀ s ∈ Icc (0 : ℝ) 1, StrictAnti (fun p ↦ sortedEig H p s) :=
    fun s hs ↦ sortedEig_strictAnti (hH s hs) (hsimple s hs)
  have hprod : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : ℝ, f (s, x) = ∏ p, (x - sortedEig H p s) := by
    intro s hs x
    have h1 : Ht s = H s := flatExt_eq H hs
    simp only [hf, h1, det_scalar_sub_eq_prod (hH s hs)]
    rw [← (sortPerm d).prod_comp]
    simp only [sortedEig_eq (hH s hs)]
    rw [← Complex.ofReal_re (∏ p, (x - (hH s hs).eigenvalues (sortPerm d p)))]
    push_cast
    rfl
  have hfC : ∀ x : ℝ, ContDiffAt ℝ ∞ f (s₀, x) := by
    intro x
    have hHt := contDiffAt_flatExt H hsm hflat0 hflat1 hs₀
    have hent : ∀ i j, ContDiffAt ℝ ∞ (fun z : ℝ × ℝ ↦ (Matrix.scalar (Fin d) ((z.2 : ℝ) : ℂ) - Ht z.1) i j)
        (s₀, x) := by
      intro i j
      have hA0 : ContDiffAt ℝ ∞ (fun u ↦ Ht u i j) s₀ :=
        (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).contDiff.contDiffAt.comp s₀ hHt
      have hA : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ ↦ Ht z.1 i j) (s₀, x) := hA0.comp (s₀, x) contDiffAt_fst
      have hB : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ ↦ (Matrix.scalar (Fin d) ((z.2 : ℝ) : ℂ)) i j) (s₀, x) := by
        by_cases hij : i = j
        · subst hij
          simpa [Matrix.scalar_apply, Matrix.diagonal_apply] using
            (Complex.ofRealCLM.contDiff.contDiffAt.comp _ contDiffAt_snd :
              ContDiffAt ℝ ∞ (fun z : ℝ × ℝ ↦ ((z.2 : ℝ) : ℂ)) (s₀, x))
        · simpa [Matrix.scalar_apply, Matrix.diagonal_apply, hij] using
            (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ × ℝ ↦ (0 : ℂ)) (s₀, x))
      simpa only [Matrix.sub_apply] using hB.sub hA
    exact Complex.reCLM.contDiff.contDiffAt.comp _ (contDiffAt_det hent)
  -- the implicit branches
  have key : ∀ q, ∃ g : ℝ → ℝ, ContDiffAt ℝ ∞ g s₀ ∧ g s₀ = sortedEig H q s₀ ∧
      ∀ᶠ s in 𝓝 s₀, f (s, g s) = 0 := by
    intro q
    set l : Fin d → ℝ := fun p ↦ sortedEig H p s₀ with hl
    have hfa : f (s₀, l q) = 0 := by
      rw [hprod s₀ hs₀]
      exact Finset.prod_eq_zero (Finset.mem_univ q) (sub_self _)
    set f' := fderiv ℝ f (s₀, l q)
    have hfd : HasFDerivAt f f' (s₀, l q) := ((hfC (l q)).differentiableAt (by simp)).hasFDerivAt
    have hpart : HasDerivAt (fun x : ℝ ↦ f (s₀, x)) (f' (0, 1)) (l q) :=
      hfd.comp_hasDerivAt (x := l q) (f := fun x : ℝ ↦ (s₀, x))
        ((hasDerivAt_const (l q) s₀).prodMk (hasDerivAt_id' (l q)))
    set D : ℝ := ∏ p ∈ Finset.univ.erase q, (l q - l p) with hD
    have hprodD : HasDerivAt (fun x : ℝ ↦ f (s₀, x)) D (l q) := by
      have h := HasDerivAt.fun_finset_prod (u := Finset.univ) (x := l q)
        (fun p _ ↦ (hasDerivAt_id' (l q)).sub_const (l p))
      have hfun : (fun x : ℝ ↦ f (s₀, x)) = fun x ↦ ∏ p ∈ Finset.univ, (x - l p) := by
        funext x
        exact hprod s₀ hs₀ x
      rw [hfun]
      convert h using 1
      rw [Finset.sum_eq_single q]
      · simp [hD]
      · intro p _ hpq
        rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨fun h ↦ hpq h.symm, Finset.mem_univ q⟩) (sub_self _),
          zero_smul]
      · simp
    have hf'D : f' (0, 1) = D := hpart.unique hprodD
    have hDne : D ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun p hp ↦ sub_ne_zero.2 fun h ↦
        (Finset.mem_erase.1 hp).1 ((hanti s₀ hs₀).injective h).symm
    have hlin : ∀ y : ℝ, (f'.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) y = y * D := by
      intro y
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        show ((0 : ℝ), y) = y • ((0 : ℝ), (1 : ℝ)) by simp, map_smul, smul_eq_mul, hf'D]
    have hbij : Function.Bijective (f'.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) := by
      refine ⟨fun a b hab ↦ ?_, fun z ↦ ⟨z / D, ?_⟩⟩
      · rw [hlin, hlin] at hab
        exact mul_right_cancel₀ hDne hab
      · rw [hlin, div_mul_cancel₀ z hDne]
    have hIFT : IsContDiffImplicitAt ∞ f f' (s₀, l q) := ⟨hfd, hfC (l q), hbij, by simp⟩
    refine ⟨hIFT.implicitFunction, hIFT.contDiffAt_implicitFunction, ?_, ?_⟩
    · exact hIFT.eventually_implicitFunction_apply_eq.self_of_nhds rfl
    · filter_upwards [hIFT.apply_implicitFunction] with s hs
      rw [hs, hfa]
  choose g hg using key
  have hord : ∀ᶠ s in 𝓝 s₀, ∀ p r : Fin d, p < r → g r s < g p s := by
    rw [eventually_all]
    intro p
    rw [eventually_all]
    intro r
    by_cases hpr : p < r
    · have h0 : g r s₀ < g p s₀ := by
        rw [(hg r).2.1, (hg p).2.1]
        exact hanti s₀ hs₀ hpr
      filter_upwards [(hg r).1.continuousAt.eventually_lt (hg p).1.continuousAt h0] with s hs _ using hs
    · exact Eventually.of_forall fun _ h ↦ absurd h hpr
  have hroots : ∀ᶠ s in 𝓝 s₀, ∀ r, f (s, g r s) = 0 := eventually_all.2 fun r ↦ (hg r).2.2
  have heq : sortedEig H q =ᶠ[𝓝[Icc 0 1] s₀] g q := by
    filter_upwards [nhdsWithin_le_nhds hord, nhdsWithin_le_nhds hroots, self_mem_nhdsWithin] with s hos hrs hs
    have hga : StrictAnti (fun r ↦ g r s) := fun p r hpr ↦ hos p r hpr
    have hex : ∀ r, ∃ p, g r s = sortedEig H p s := by
      intro r
      have h := hrs r
      rw [hprod s hs, Finset.prod_eq_zero_iff] at h
      obtain ⟨p, -, hp⟩ := h
      exact ⟨p, sub_eq_zero.1 hp⟩
    exact (congrFun (strictAnti_eq_of_forall_exists hga (hanti s hs) hex) q).symm
  exact (hg q).1.contDiffWithinAt.congr_of_eventuallyEq heq (by rw [(hg q).2.1])

/-- **The spectral input from simple spectrum** (normalform.tex, pass 6-12): the ordered eigenvalues are `C^∞`,
pointwise distinct, and `H(s)` is unitarily diagonalized with eigenvalues `sortedEig H · s`. -/
theorem exists_smooth_eigenvalues (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0)
    (hsimple : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), Function.Injective (hH s hs).eigenvalues) :
    (∀ p, ContDiffOn ℝ ∞ (sortedEig H p) (Icc 0 1)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → sortedEig H p s ≠ sortedEig H q s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∃ W : 𝕄, star W * W = 1 ∧
        H s * W = W * diagonal (fun p ↦ ((sortedEig H p s : ℝ) : ℂ))) := by
  refine ⟨fun p s hs ↦ sortedEig_contDiffWithinAt H hH hsm hflat0 hflat1 hsimple hs p,
    fun s hs p q hpq h ↦ hpq ((sortedEig_strictAnti (hH s hs) (hsimple s hs)).injective h), fun s hs ↦ ?_⟩
  set hA := hH s hs
  set U₀ : 𝕄 := (hA.eigenvectorUnitary : 𝕄)
  have hu : star U₀ * U₀ = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  have hu' : U₀ * star U₀ = 1 := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
  have hspec : H s = U₀ * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U₀ := by
    have := hA.spectral_theorem
    simpa only [Unitary.conjStarAlgAut_apply] using this
  have HW0 : H s * U₀ = U₀ * diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
    calc H s * U₀ = U₀ * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * (star U₀ * U₀) := by
          rw [← Matrix.mul_assoc]; exact congrArg (· * U₀) hspec
      _ = _ := by rw [hu, Matrix.mul_one]
  refine ⟨U₀.submatrix id (sortPerm d), ?_, ?_⟩
  · ext i j
    have h := congrFun (congrFun hu (sortPerm d i)) (sortPerm d j)
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.submatrix_apply, id, Matrix.one_apply] at h ⊢
    rw [h]
    simp [(sortPerm d).injective.eq_iff]
  · ext i j
    have h := congrFun (congrFun HW0 i) (sortPerm d j)
    rw [Matrix.mul_diagonal] at h
    rw [Matrix.mul_diagonal, Matrix.submatrix_apply, sortedEig_eq hA]
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id] at h ⊢
    rw [h]
    simp

/-! ## Items (15c), (15d) under simple spectrum -/

/-- **Item (15c) under simple spectrum**: `nf_clock_fixed_flat_spectral` with the spectral input replaced by
simple spectrum on `[0, 1]`; the branches are the ordered eigenvalues `sortedEig H`. -/
theorem nf_clock_fixed_flat_simple (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s))) (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0)
    (hsimple : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), Function.Injective (hH s hs).eigenvalues) {K : ℕ} (hK : 1 ≤ K) :
    ∃ B : ℝ → 𝕄, ContDiffOn ℝ ∞ B (Icc 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1, star (B s) * B s = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, H s * B s = B s * diagonal (fun p ↦ ((sortedEig H p s : ℝ) : ℂ))) ∧
      ∃ C : ℝ, ∀ T : ℕ, 2 ≤ T → ∀ Y U : ℝ → 𝕄,
        IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • corrGen H (PhiOn (Icc 0 1) H) K (1 / T) s) Y 0 1 →
        IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • H s) U 0 1 →
        ‖roundedClock H T - U 1 * (B 0 * diagonal (fun p ↦ Complex.exp (-I * ∑ n ∈ Finset.Ioc 1 K,
            (((T : ℝ)⁻¹ ^ (n - 1) : ℝ) : ℂ) * nfDrift (sortedEig H) B (PhiOn (Icc 0 1) H) p n)) * star (B 0))‖ ≤
          C / (T : ℝ) ^ K := by
  obtain ⟨hlam, hsep, hdiag⟩ := exists_smooth_eigenvalues H hH hsm hflat0 hflat1 hsimple
  exact nf_clock_fixed_flat_spectral H hH hunit hsm hflat0 hflat1 hK hlam hsep hdiag

/-- **Item (15d), phase form, under simple spectrum.** -/
theorem nf_tune_phase_iff_simple (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s))) (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0)
    (hsimple : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), Function.Injective (hH s hs).eigenvalues) {K : ℕ} (hK : 1 ≤ K)
    (U : ℕ → ℝ → 𝕄) (hU : ∀ T : ℕ, 2 ≤ T → IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • H s) (U T) 0 1) :
    ∃ B : ℝ → 𝕄, ContDiffOn ℝ ∞ B (Icc 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1, star (B s) * B s = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, H s * B s = B s * diagonal (fun p ↦ ((sortedEig H p s : ℝ) : ℂ))) ∧
      (∀ n ∈ Finset.Icc 2 K, ∀ p, (nfDrift (sortedEig H) B (PhiOn (Icc 0 1) H) p n).im = 0) ∧
      ((∃ C : ℝ, ∀ᶠ T : ℕ in atTop,
          (⨅ θ : ℝ, ‖roundedClock H T - Complex.exp (((θ : ℝ) : ℂ) * I) • U T 1‖) ≤ C / (T : ℝ) ^ K) ↔
        ∀ n ∈ Finset.Icc 2 K, ∀ p q,
          nfDrift (sortedEig H) B (PhiOn (Icc 0 1) H) p n = nfDrift (sortedEig H) B (PhiOn (Icc 0 1) H) q n) := by
  obtain ⟨hlam, hsep, hdiag⟩ := exists_smooth_eigenvalues H hH hsm hflat0 hflat1 hsimple
  exact nf_tune_phase_iff_spectral H hH hunit hsm hflat0 hflat1 hK hlam hsep hdiag U hU

/-- **Item (15d), no-phase form, under simple spectrum.** -/
theorem nf_tune_exact_iff_simple (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s))) (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0)
    (hsimple : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), Function.Injective (hH s hs).eigenvalues) {K : ℕ} (hK : 1 ≤ K)
    (U : ℕ → ℝ → 𝕄) (hU : ∀ T : ℕ, 2 ≤ T → IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • H s) (U T) 0 1) :
    ∃ B : ℝ → 𝕄, ContDiffOn ℝ ∞ B (Icc 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1, star (B s) * B s = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, H s * B s = B s * diagonal (fun p ↦ ((sortedEig H p s : ℝ) : ℂ))) ∧
      (∀ n ∈ Finset.Icc 2 K, ∀ p, (nfDrift (sortedEig H) B (PhiOn (Icc 0 1) H) p n).im = 0) ∧
      ((∃ C : ℝ, ∀ᶠ T : ℕ in atTop, ‖roundedClock H T - U T 1‖ ≤ C / (T : ℝ) ^ K) ↔
        ∀ n ∈ Finset.Icc 2 K, ∀ p, nfDrift (sortedEig H) B (PhiOn (Icc 0 1) H) p n = 0) := by
  obtain ⟨hlam, hsep, hdiag⟩ := exists_smooth_eigenvalues H hH hsm hflat0 hflat1 hsimple
  exact nf_tune_exact_iff_spectral H hH hunit hsm hflat0 hflat1 hK hlam hsep hdiag U hU

end RoundedClocksExt
