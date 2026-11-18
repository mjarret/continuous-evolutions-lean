/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersNormalFormTune
public import RoundedClocksExt.AllOrdersEvolution

/-!
# Items (15c), (15d): the smooth eigenframe from the eigenvalue branches

normalform.tex, the frame step. `nf_clock_fixed_flat_frame`, `nf_tune_phase_iff_flat` and `nf_tune_exact_iff_flat`
take a smooth unitary eigenframe `A` as data. Here it is constructed from `H` and its eigenvalue branches alone:
if `λ_p ∈ C^∞[0, 1]` are pointwise distinct and, for every `s`, `H(s)` is unitarily diagonalized with eigenvalues
`λ(s)` (no regularity of the pointwise eigenbases), then

* `lagr`: the spectral projections are the Lagrange products `P_p = ∏_{q ≠ p} (H − λ_q)/(λ_p − λ_q)`, hence `C^∞`;
* `kato_comm_of_deriv`, `kato_skew_of_deriv`: Kato's generator `𝒜 = Σ_p P_p' P_p` is skew and `[𝒜, P_p] = P_p'`;
* `exists_smooth_eigenframe`: the solution `A` of `A' = 𝒜 A`, `A(0) = W₀` (any eigenbasis at `0`) is a `C^∞` unitary
  eigenframe on `[0, 1]`;
* `nf_clock_fixed_flat_spectral`, `nf_tune_phase_iff_spectral`, `nf_tune_exact_iff_spectral`: items (15c), (15d)
  with the frame hypotheses replaced by the eigenvalue branches.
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

/-- The Lagrange product `∏_{q ≠ p} (μ_p − μ_q)⁻¹ (M − μ_q)` (a list product: matrices do not commute). -/
def lagr (μ : Fin d → ℂ) (M : 𝕄) (p : Fin d) : 𝕄 :=
  (((List.finRange d).filter (· ≠ p)).map (fun q ↦ (μ p - μ q)⁻¹ • (M - μ q • (1 : 𝕄)))).prod

theorem list_prod_conj {W : 𝕄} (hW : W * star W = 1) (l : List (Fin d)) (f : Fin d → 𝕄) :
    (l.map (fun q ↦ W * f q * star W)).prod = W * (l.map f).prod * star W := by
  induction l with
  | nil => simp [hW]
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    calc W * f a * star W * (W * (l.map f).prod * star W)
        = W * f a * (star W * W) * (l.map f).prod * star W := by simp only [Matrix.mul_assoc]
      _ = W * (f a * (l.map f).prod) * star W := by
          rw [mul_eq_one_comm.mp hW, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem list_prod_diagonal (l : List (Fin d)) (g : Fin d → Fin d → ℂ) :
    (l.map (fun q ↦ diagonal (g q))).prod = diagonal (fun i ↦ (l.map (fun q ↦ g q i)).prod) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, diagonal_mul_diagonal]

/-- In an eigenbasis the Lagrange product is the spectral projection: `lagr μ (W D W⋆) p = W E_pp W⋆`. -/
theorem lagr_conj {W : 𝕄} (hW : star W * W = 1) {μ : Fin d → ℂ} (hμ : ∀ p q, p ≠ q → μ p ≠ μ q) (p : Fin d) :
    lagr μ (W * diagonal μ * star W) p = W * single p p 1 * star W := by
  have hW' : W * star W = 1 := mul_eq_one_comm.mp hW
  have hfac : ∀ q, (μ p - μ q)⁻¹ • (W * diagonal μ * star W - μ q • (1 : 𝕄)) =
      W * diagonal (fun i ↦ (μ p - μ q)⁻¹ * (μ i - μ q)) * star W := by
    intro q
    have : diagonal (fun i ↦ (μ p - μ q)⁻¹ * (μ i - μ q)) = (μ p - μ q)⁻¹ • (diagonal μ - μ q • (1 : 𝕄)) := by
      ext i j; by_cases h : i = j <;> simp [diagonal_apply, h, Matrix.one_apply, mul_sub]
    rw [this, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hW']
  unfold lagr
  simp_rw [hfac]
  rw [list_prod_conj hW', list_prod_diagonal]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hip : i = p
    · subst hip
      rw [diagonal_apply_eq, single_apply_same]
      refine List.prod_eq_one fun x hx ↦ ?_
      simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hx
      obtain ⟨q, hq, rfl⟩ := hx
      have : μ i - μ q ≠ 0 := sub_ne_zero.mpr (hμ i q fun h ↦ by simp [h] at hq)
      exact inv_mul_cancel₀ this
    · rw [diagonal_apply_eq, show single p p (1 : ℂ) i i = 0 by simp [single_apply, Ne.symm hip]]
      refine List.prod_eq_zero ?_
      simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and]
      exact ⟨i, by simpa using hip, by simp⟩
  · rw [diagonal_apply_ne _ hij]
    by_cases hip : i = p
    · subst hip; simp [single_apply, hij]
    · simp [single_apply, Ne.symm hip]

theorem contDiffOn_list_prod {S : Set ℝ} (l : List (Fin d)) {f : Fin d → ℝ → 𝕄}
    (hf : ∀ q, ContDiffOn ℝ ∞ (f q) S) : ContDiffOn ℝ ∞ (fun s ↦ (l.map (fun q ↦ f q s)).prod) S := by
  induction l with
  | nil => simpa using contDiffOn_const
  | cons a l ih => simpa only [List.map_cons, List.prod_cons] using (hf a).mul ih

/-! ## Kato's generator from the derivative relations of a resolution of the identity -/

/-- `[𝒜, P_q] = P_q'` for `𝒜 = Σ_p P_p' P_p`, from `P_p P_q = δ_pq P_p`, its derivative and `Σ P_p = 1`. -/
theorem kato_comm_of_deriv {P P' : Fin d → 𝕄} (hPP : ∀ p q, P p * P q = if p = q then P p else 0)
    (hPP' : ∀ p q, P' p * P q + P p * P' q = if p = q then P' p else 0) (hsum : ∑ p, P p = 1) (q : Fin d) :
    (∑ p, P' p * P p) * P q - P q * (∑ p, P' p * P p) = P' q := by
  have h1 : (∑ p, P' p * P p) * P q = P' q * P q := by
    rw [Finset.sum_mul]
    simp_rw [Matrix.mul_assoc, hPP, mul_ite, Matrix.mul_zero]
    simp
  have h2 : P q * (∑ p, P' p * P p) = P' q * P q - P' q := by
    rw [Finset.mul_sum]
    have : ∀ p, P q * (P' p * P p) = (if q = p then P' q else 0) * P p - P' q * (P p * P p) := by
      intro p
      rw [← Matrix.mul_assoc, ← hPP' q p, Matrix.add_mul]; simp only [Matrix.mul_assoc]; abel
    simp_rw [this, Finset.sum_sub_distrib, ite_mul, Matrix.zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    congr 1
    simp_rw [fun p ↦ show P p * P p = P p by simpa using hPP p p]
    rw [← Finset.mul_sum, hsum, Matrix.mul_one]
  rw [h1, h2]; abel

/-- `𝒜⋆ = −𝒜` for `𝒜 = Σ_p P_p' P_p` with `P_p`, `P_p'` Hermitian. -/
theorem kato_skew_of_deriv {P P' : Fin d → 𝕄} (hPh : ∀ p, star (P p) = P p) (hP'h : ∀ p, star (P' p) = P' p)
    (hPP' : ∀ p q, P' p * P q + P p * P' q = if p = q then P' p else 0) (hsum' : ∑ p, P' p = 0) :
    star (∑ p, P' p * P p) = -∑ p, P' p * P p := by
  rw [star_sum]
  simp_rw [StarMul.star_mul, hPh, hP'h]
  rw [eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans hsum'
  rw [add_comm, hPP' p p, if_pos rfl]

/-! ## The smooth eigenframe -/

theorem derivWithin_eq_of_eqOn {f g : ℝ → 𝕄} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : EqOn f g (Icc 0 1)) :
    derivWithin f (Icc 0 1) s = derivWithin g (Icc 0 1) s :=
  derivWithin_congr h (h hs)

/-- **The smooth eigenframe from the eigenvalue branches.** If `λ_p ∈ C^∞[0, 1]` are pointwise distinct, `H` is
`C^∞` on `[0, 1]`, and for each `s ∈ [0, 1]` some unitary `W` has `H(s) W = W diag λ(s)`, then there is a `C^∞`
unitary eigenframe `A` on `[0, 1]` (`H A = A diag λ`). -/
theorem exists_smooth_eigenframe {H : ℝ → 𝕄} (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) {lam : Fin d → ℝ → ℝ}
    (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (hdiag : ∀ s ∈ Icc (0 : ℝ) 1, ∃ W : 𝕄, star W * W = 1 ∧
      H s * W = W * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ))) :
    ∃ A : ℝ → 𝕄, ContDiffOn ℝ ∞ A (Icc 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ))) := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  set μ : ℝ → Fin d → ℂ := fun s p ↦ ((lam p s : ℝ) : ℂ) with hμ
  have hμsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → μ s p ≠ μ s q := fun s hs p q hpq h ↦
    hsep s hs p q hpq (Complex.ofReal_injective h)
  set P : Fin d → ℝ → 𝕄 := fun p s ↦ lagr (μ s) (H s) p with hP
  -- pointwise: `P_p = W E_pp W⋆` in any eigenbasis
  have hPW : ∀ s ∈ Icc (0 : ℝ) 1, ∀ W : 𝕄, star W * W = 1 → H s * W = W * diagonal (μ s) →
      ∀ p, P p s = W * single p p 1 * star W := by
    intro s hs W hW hHW p
    have hHs : H s = W * diagonal (μ s) * star W := by
      rw [← hHW, Matrix.mul_assoc, mul_eq_one_comm.mp hW, Matrix.mul_one]
    show lagr (μ s) (H s) p = _
    rw [hHs]; exact lagr_conj hW (hμsep s hs) p
  choose! Wf hWu hWd using hdiag
  have hPs : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, P p s = Wf s * single p p 1 * star (Wf s) :=
    fun s hs ↦ hPW s hs (Wf s) (hWu s hs) (hWd s hs)
  have hsingle : ∀ p q : Fin d, single p p (1 : ℂ) * single q q 1 = if p = q then single p p 1 else 0 := by
    intro p q
    by_cases h : p = q
    · subst h; simp
    · simp [h]
  have hsum_single : ∑ p : Fin d, single p p (1 : ℂ) = 1 := by
    ext i j
    rw [Matrix.sum_apply, Finset.sum_eq_single i (fun b _ hb ↦ by simp [single_apply, hb]) (by simp)]
    by_cases h : i = j <;> simp [single_apply, Matrix.one_apply, h]
  have hPP : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, P p s * P q s = if p = q then P p s else 0 := by
    intro s hs p q
    rw [hPs s hs, hPs s hs]
    calc Wf s * single p p 1 * star (Wf s) * (Wf s * single q q 1 * star (Wf s))
        = Wf s * (single p p 1 * (star (Wf s) * Wf s) * single q q 1) * star (Wf s) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hWu s hs, Matrix.mul_one, hsingle]
          split_ifs <;> simp
  have hsum : ∀ s ∈ Icc (0 : ℝ) 1, ∑ p, P p s = 1 := by
    intro s hs
    simp_rw [hPs s hs]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hsum_single, Matrix.mul_one, mul_eq_one_comm.mp (hWu s hs)]
  have hPh : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, star (P p s) = P p s := by
    intro s hs p
    rw [hPs s hs, StarMul.star_mul, StarMul.star_mul, star_star, Matrix.star_eq_conjTranspose (single p p 1),
      conjTranspose_single, star_one, Matrix.mul_assoc]
  have hHP : ∀ s ∈ Icc (0 : ℝ) 1, H s = ∑ p, ((lam p s : ℝ) : ℂ) • P p s := by
    intro s hs
    have hdiag : diagonal (μ s) = ∑ p, μ s p • single p p (1 : ℂ) := by
      ext i j
      simp only [diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, single_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
        exact (Finset.sum_eq_zero fun x _ ↦ if_neg fun h ↦ hij (h.1.symm.trans h.2)).symm
    rw [show H s = Wf s * diagonal (μ s) * star (Wf s) by
      rw [← hWd s hs, Matrix.mul_assoc, mul_eq_one_comm.mp (hWu s hs), Matrix.mul_one]]
    simp_rw [hPs s hs, hdiag, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  -- smoothness of the projections
  have hPc : ∀ p, ContDiffOn ℝ ∞ (P p) (Icc 0 1) := by
    intro p
    refine contDiffOn_list_prod _ (fun q ↦ ?_)
    have hinv : ContDiffOn ℝ ∞ (fun s ↦ ((lam p s - lam q s)⁻¹ : ℝ)) (Icc 0 1) := by
      by_cases hpq : q = p
      · subst hpq; simpa using contDiffOn_const
      · exact ((hlam p).sub (hlam q)).inv fun s hs ↦ sub_ne_zero.mpr (hsep s hs p q (Ne.symm hpq))
    have hc : ContDiffOn ℝ ∞ (fun s ↦ (((lam p s - lam q s)⁻¹ : ℝ) : ℂ)) (Icc 0 1) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn hinv
    have hlq : ContDiffOn ℝ ∞ (fun s ↦ ((lam q s : ℝ) : ℂ)) (Icc 0 1) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn (hlam q)
    refine (hc.smul (hsm.sub (hlq.smul (contDiffOn_const (c := (1 : 𝕄)))))).congr fun s _ ↦ ?_
    simp [μ, Complex.ofReal_inv, Complex.ofReal_sub]
  set P' : Fin d → ℝ → 𝕄 := fun p ↦ derivWithin (P p) (Icc 0 1) with hP'
  have hP'c : ∀ p, ContDiffOn ℝ ∞ (P' p) (Icc 0 1) := fun p ↦ (hPc p).derivWithin hD (by simp)
  have hPd : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (P p) (P' p s) (Icc 0 1) s :=
    fun p s hs ↦ ((hPc p).differentiableOn (by simp) s hs).hasDerivWithinAt
  -- derivative relations
  have hPP' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, P' p s * P q s + P p s * P' q s = if p = q then P' p s else 0 := by
    intro s hs p q
    have hd := (hPd p s hs).mul (hPd q s hs)
    have hd2 : HasDerivWithinAt (fun s ↦ if p = q then P p s else 0) (if p = q then P' p s else 0) (Icc 0 1) s := by
      split_ifs
      · exact hPd p s hs
      · exact hasDerivWithinAt_const _ _ _
    exact (hD s hs).eq_deriv _ hd (hd2.congr (fun t ht ↦ hPP t ht p q) (hPP s hs p q))
  have hsum' : ∀ s ∈ Icc (0 : ℝ) 1, ∑ p, P' p s = 0 := by
    intro s hs
    have hd : HasDerivWithinAt (fun s ↦ ∑ p, P p s) (∑ p, P' p s) (Icc 0 1) s :=
      HasDerivWithinAt.fun_sum fun p _ ↦ hPd p s hs
    exact (hD s hs).eq_deriv _ hd ((hasDerivWithinAt_const s _ (1 : 𝕄)).congr (fun t ht ↦ hsum t ht) (hsum s hs))
  have hP'h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, star (P' p s) = P' p s := by
    intro s hs p
    have hd : HasDerivWithinAt (fun s ↦ star (P p s)) (star (P' p s)) (Icc 0 1) s := (hPd p s hs).star
    exact (hD s hs).eq_deriv _ hd ((hPd p s hs).congr (fun t ht ↦ hPh t ht p) (hPh s hs p))
  -- Kato's generator and its evolution
  set 𝒜 : ℝ → 𝕄 := fun s ↦ ∑ p, P' p s * P p s with h𝒜
  have h𝒜c : ContDiffOn ℝ ∞ 𝒜 (Icc 0 1) := by
    have : ContDiffOn ℝ ∞ (fun s ↦ ∑ p ∈ Finset.univ, P' p s * P p s) (Icc 0 1) :=
      ContDiffOn.sum fun p _ ↦ (hP'c p).mul (hPc p)
    exact this
  have h𝒜s : ∀ s ∈ Icc (0 : ℝ) 1, star (𝒜 s) = -𝒜 s := fun s hs ↦
    kato_skew_of_deriv (hPh s hs) (hP'h s hs) (hPP' s hs) (hsum' s hs)
  have hcomm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q, 𝒜 s * P q s - P q s * 𝒜 s = P' q s := fun s hs q ↦
    kato_comm_of_deriv (hPP s hs) (hPP' s hs) (hsum s hs) q
  set G : ℝ → 𝕄 := fun s ↦ I • 𝒜 s with hG
  have hGh : ∀ s ∈ Icc (0 : ℝ) 1, (G s).IsHermitian := by
    intro s hs
    show (I • 𝒜 s)ᴴ = I • 𝒜 s
    rw [conjTranspose_smul, ← Matrix.star_eq_conjTranspose, h𝒜s s hs, Complex.star_def, Complex.conj_I,
      smul_neg, neg_smul, neg_neg]
  have hGc : ContinuousOn G (Icc 0 1) := h𝒜c.continuousOn.const_smul _
  obtain ⟨U, hU, -⟩ := exists_unique_evolution G 1 one_pos hGh (UnitaryProducts.Prose.regulated_of_continuousOn hGc)
  have hUd := hasDerivWithinAt_of_isEvolution one_pos hGh hGc hU
  set W₀ := Wf 0
  set A : ℝ → 𝕄 := fun s ↦ U s * W₀ with hA
  have hAd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt A (𝒜 s * A s) (Icc 0 1) s := by
    intro s hs
    refine ((hUd s hs).mul_const W₀).congr_deriv ?_
    simp only [G, A, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    rw [show -I * I = 1 by rw [neg_mul, I_mul_I, neg_neg], one_smul]
  have hAc : ContDiffOn ℝ ∞ A (Icc 0 1) := contDiffOn_of_hasDerivWithinAt_mul h𝒜c hAd
  have hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1 := by
    intro s hs
    show star (U s * W₀) * (U s * W₀) = 1
    rw [StarMul.star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (star (U s)), hU.2.2.1 s hs, Matrix.one_mul]
    exact hWu 0 h0
  have hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1 := fun s hs ↦ mul_eq_one_comm.mp (hAu s hs)
  -- `A⋆ P_p A` is constant
  have hconst : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * P p s * A s = single p p 1 := by
    intro p
    set f : ℝ → 𝕄 := fun s ↦ star (A s) * P p s * A s with hf
    have hfd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f 0 (Icc 0 1) s := by
      intro s hs
      have hAs : HasDerivWithinAt (fun s ↦ star (A s)) (-(star (A s) * 𝒜 s)) (Icc 0 1) s := by
        refine (hAd s hs).star.congr_deriv ?_
        rw [StarMul.star_mul, h𝒜s s hs, Matrix.mul_neg]
      refine ((hAs.mul (hPd p s hs)).mul (hAd s hs)).congr_deriv ?_
      have hc := hcomm s hs p
      simp only [Pi.mul_apply]
      have e : ∀ X Y Z Q R : 𝕄, (-(X * Y) * Z + X * R) * Q + X * Z * (Y * Q) = X * (R - (Y * Z - Z * Y)) * Q := by
        intros; noncomm_ring
      rw [e, hc, sub_self, Matrix.mul_zero, Matrix.zero_mul]
    have hfc : ContinuousOn f (Icc 0 1) :=
      ((contDiffOn_star' hAc).continuousOn.mul (hPc p).continuousOn).mul hAc.continuousOn
    intro s hs
    have key := constant_of_has_deriv_right_zero hfc (fun x hx ↦
      (hfd x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ⟨hx.1, hx.2⟩)) s hs
    have key' : star (A s) * P p s * A s = star (A 0) * P p 0 * A 0 := key
    rw [key']
    show star (U 0 * W₀) * P p 0 * (U 0 * W₀) = _
    rw [hU.2.1, Matrix.one_mul, hPs 0 h0]
    calc star W₀ * (W₀ * single p p 1 * star W₀) * W₀ = (star W₀ * W₀) * single p p 1 * (star W₀ * W₀) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hWu 0 h0, Matrix.one_mul, Matrix.mul_one]
  refine ⟨A, hAc, hAu, hAu', fun s hs ↦ ?_⟩
  have hPA : ∀ p, P p s * A s = A s * single p p 1 := by
    intro p
    calc P p s * A s = A s * star (A s) * P p s * A s := by rw [hAu' s hs, Matrix.one_mul]
      _ = A s * (star (A s) * P p s * A s) := by simp only [Matrix.mul_assoc]
      _ = A s * single p p 1 := by rw [hconst p s hs]
  rw [hHP s hs]
  exact kato_diag (fun p ↦ lam p s) hPA

/-! ## Items (15c), (15d) from the eigenvalue branches -/

/-- **Item (15c) from `H` and its eigenvalue branches.** `nf_clock_fixed_flat_frame` with the frame hypotheses
replaced by: `λ_p ∈ C^∞[0, 1]` pointwise distinct, and `H(s)` unitarily diagonalizable with eigenvalues `λ(s)` for
each `s` (no regularity of the pointwise eigenbases). The conclusion holds in a constructed smooth unitary eigenframe
`B` (parallel transport), the drift numbers computed in `B`. -/
theorem nf_clock_fixed_flat_spectral (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s))) (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0)
    {lam : Fin d → ℝ → ℝ} {K : ℕ} (hK : 1 ≤ K)
    (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (hdiag : ∀ s ∈ Icc (0 : ℝ) 1, ∃ W : 𝕄, star W * W = 1 ∧
      H s * W = W * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ))) :
    ∃ B : ℝ → 𝕄, ContDiffOn ℝ ∞ B (Icc 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1, star (B s) * B s = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, H s * B s = B s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ))) ∧
      ∃ C : ℝ, ∀ T : ℕ, 2 ≤ T → ∀ Y U : ℝ → 𝕄,
        IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • corrGen H (PhiOn (Icc 0 1) H) K (1 / T) s) Y 0 1 →
        IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • H s) U 0 1 →
        ‖roundedClock H T - U 1 * (B 0 * diagonal (fun p ↦ Complex.exp (-I * ∑ n ∈ Finset.Ioc 1 K,
            (((T : ℝ)⁻¹ ^ (n - 1) : ℝ) : ℂ) * nfDrift lam B (PhiOn (Icc 0 1) H) p n)) * star (B 0))‖ ≤
          C / (T : ℝ) ^ K := by
  obtain ⟨A, hA, hAu, hAu', hHA⟩ := exists_smooth_eigenframe hsm hlam hsep hdiag
  obtain ⟨B, hB, hB0, hBu, hHB, C, hC⟩ :=
    nf_clock_fixed_flat_frame H hH hunit hsm hflat0 hflat1 hK hlam hsep hA hAu hAu' hHA
  exact ⟨B, hB, hBu, hHB, C, fun T hT Y U hY hU ↦ by simpa only [hB0] using hC T hT Y U hY hU⟩

/-- **Item (15d), phase form, from `H` and its eigenvalue branches** (`nf_tune_phase_iff_flat` without the frame
hypotheses). -/
theorem nf_tune_phase_iff_spectral (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s))) (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0)
    {lam : Fin d → ℝ → ℝ} {K : ℕ} (hK : 1 ≤ K)
    (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (hdiag : ∀ s ∈ Icc (0 : ℝ) 1, ∃ W : 𝕄, star W * W = 1 ∧
      H s * W = W * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    (U : ℕ → ℝ → 𝕄) (hU : ∀ T : ℕ, 2 ≤ T → IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • H s) (U T) 0 1) :
    ∃ B : ℝ → 𝕄, ContDiffOn ℝ ∞ B (Icc 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1, star (B s) * B s = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, H s * B s = B s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ))) ∧
      (∀ n ∈ Finset.Icc 2 K, ∀ p, (nfDrift lam B (PhiOn (Icc 0 1) H) p n).im = 0) ∧
      ((∃ C : ℝ, ∀ᶠ T : ℕ in atTop,
          (⨅ θ : ℝ, ‖roundedClock H T - Complex.exp (((θ : ℝ) : ℂ) * I) • U T 1‖) ≤ C / (T : ℝ) ^ K) ↔
        ∀ n ∈ Finset.Icc 2 K, ∀ p q,
          nfDrift lam B (PhiOn (Icc 0 1) H) p n = nfDrift lam B (PhiOn (Icc 0 1) H) q n) := by
  obtain ⟨A, hA, hAu, hAu', hHA⟩ := exists_smooth_eigenframe hsm hlam hsep hdiag
  obtain ⟨B, hB, -, hBu, hHB, hre, hiff⟩ :=
    nf_tune_phase_iff_flat H hH hunit hsm hflat0 hflat1 hK hlam hsep hA hAu hAu' hHA U hU
  exact ⟨B, hB, hBu, hHB, hre, hiff⟩

/-- **Item (15d), no-phase form, from `H` and its eigenvalue branches** (`nf_tune_exact_iff_flat` without the frame
hypotheses). -/
theorem nf_tune_exact_iff_spectral (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s))) (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0)
    {lam : Fin d → ℝ → ℝ} {K : ℕ} (hK : 1 ≤ K)
    (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (hdiag : ∀ s ∈ Icc (0 : ℝ) 1, ∃ W : 𝕄, star W * W = 1 ∧
      H s * W = W * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    (U : ℕ → ℝ → 𝕄) (hU : ∀ T : ℕ, 2 ≤ T → IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • H s) (U T) 0 1) :
    ∃ B : ℝ → 𝕄, ContDiffOn ℝ ∞ B (Icc 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1, star (B s) * B s = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, H s * B s = B s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ))) ∧
      (∀ n ∈ Finset.Icc 2 K, ∀ p, (nfDrift lam B (PhiOn (Icc 0 1) H) p n).im = 0) ∧
      ((∃ C : ℝ, ∀ᶠ T : ℕ in atTop, ‖roundedClock H T - U T 1‖ ≤ C / (T : ℝ) ^ K) ↔
        ∀ n ∈ Finset.Icc 2 K, ∀ p, nfDrift lam B (PhiOn (Icc 0 1) H) p n = 0) := by
  obtain ⟨A, hA, hAu, hAu', hHA⟩ := exists_smooth_eigenframe hsm hlam hsep hdiag
  obtain ⟨B, hB, -, hBu, hHB, hre, hiff⟩ :=
    nf_tune_exact_iff_flat H hH hunit hsm hflat0 hflat1 hK hlam hsep hA hAu hAu' hHA U hU
  exact ⟨B, hB, hBu, hHB, hre, hiff⟩

end RoundedClocksExt
