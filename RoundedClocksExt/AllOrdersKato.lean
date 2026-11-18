/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersResFrame

/-!
# Kato's transport (resonance.tex, Theorem `res`; the frame hypothesis F35)

For a differentiable orthogonal resolution of the identity `P_p(s)` (Hermitian, `P_p P_q = δ_{pq} P_p`, `Σ_p P_p = 1`)
let `𝒜 = Σ_p P_p' P_p`. Then `𝒜` is skew-Hermitian and `[𝒜, P_q] = P_q'` (`kato_comm`), and `P_p 𝒜 P_p = 0`. Kato's
transport `A' = 𝒜 A`, `A(0) = 1` (the library evolution of the Hermitian generator `i𝒜`, shifted so that the derivative
is two-sided on `[0, 1]`) is unitary and carries `P_p(0)` to `P_p(s)`: `P_p(s) A(s) = A(s) P_p(0)` (`kato_transport`).
With `P_p(0) = E_pp` (the basis `ψ_p(0)` is the standard one) this gives the frame hypotheses of `res_frame_bound`:
`H A = A diag λ` for `H = Σ_p λ_p P_p`, and `(A†𝒜A)_pp = 0`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

section Kato

variable {P P' : Fin d → ℝ → Matrix (Fin d) (Fin d) ℂ}

/-- Kato's generator `𝒜 = Σ_p P_p' P_p`. -/
def katoGen (P P' : Fin d → ℝ → 𝕄) (s : ℝ) : 𝕄 := ∑ p, P' p s * P p s

/-- Differentiating `P_p P_q = δ_{pq} P_p`. -/
theorem kato_deriv_rel (hPP : ∀ p q s, P p s * P q s = if p = q then P p s else 0)
    (hP' : ∀ p s, HasDerivAt (P p) (P' p s) s) (p q : Fin d) (s : ℝ) :
    P' p s * P q s + P p s * P' q s = if p = q then P' p s else 0 := by
  have h1 := (hP' p s).mul (hP' q s)
  have e : (P p * P q) = fun s ↦ if p = q then P p s else 0 := funext fun s ↦ hPP p q s
  rw [e] at h1
  by_cases hpq : p = q
  · simp only [hpq, if_true] at h1 ⊢
    exact h1.unique (hP' q s)
  · simp only [hpq, if_false] at h1 ⊢
    exact h1.unique (hasDerivAt_const s 0)

theorem kato_sum_deriv (hsum : ∀ s, ∑ p, P p s = 1) (hP' : ∀ p s, HasDerivAt (P p) (P' p s) s) (s : ℝ) :
    ∑ p, P' p s = 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun p _ ↦ hP' p s)
  have e : (fun s ↦ ∑ p ∈ Finset.univ, P p s) = fun _ ↦ (1 : 𝕄) := funext hsum
  rw [e] at h
  exact h.unique (hasDerivAt_const s 1)

theorem kato_deriv_herm (hPh : ∀ p s, (P p s).IsHermitian) (hP' : ∀ p s, HasDerivAt (P p) (P' p s) s)
    (p : Fin d) (s : ℝ) : star (P' p s) = P' p s := by
  have h := (hP' p s).star
  have e : (fun s ↦ star (P p s)) = P p := funext fun s ↦ (hPh p s).eq
  rw [e] at h
  exact h.unique (hP' p s)

/-- `P_q 𝒜 = P_q' P_q − P_q'`. -/
theorem kato_proj_mul (hPP : ∀ p q s, P p s * P q s = if p = q then P p s else 0)
    (hsum : ∀ s, ∑ p, P p s = 1) (hP' : ∀ p s, HasDerivAt (P p) (P' p s) s) (q : Fin d) (s : ℝ) :
    P q s * katoGen P P' s = P' q s * P q s - P' q s := by
  have hr : ∀ p, P q s * P' p s = (if q = p then P' q s else 0) - P' q s * P p s := fun p ↦ by
    rw [← kato_deriv_rel hPP hP' q p s]; abel
  have ht : ∀ p, P q s * (P' p s * P p s) = (if q = p then P' q s * P q s else 0) - P' q s * P p s := by
    intro p
    rw [← Matrix.mul_assoc, hr p, sub_mul, Matrix.mul_assoc, hPP p p, if_pos rfl]
    split_ifs with h
    · subst h; rfl
    · rw [Matrix.zero_mul]
  unfold katoGen
  rw [Finset.mul_sum, Finset.sum_congr rfl fun p _ ↦ ht p, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    if_pos (Finset.mem_univ q), ← Finset.mul_sum, hsum, Matrix.mul_one]

/-- `𝒜 P_q = P_q' P_q`. -/
theorem kato_mul_proj (hPP : ∀ p q s, P p s * P q s = if p = q then P p s else 0) (q : Fin d) (s : ℝ) :
    katoGen P P' s * P q s = P' q s * P q s := by
  unfold katoGen
  rw [Finset.sum_mul]
  simp only [Matrix.mul_assoc, hPP, mul_ite, Matrix.mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- **Kato's commutator identity** `[𝒜, P_q] = P_q'`. -/
theorem kato_comm (hPP : ∀ p q s, P p s * P q s = if p = q then P p s else 0)
    (hsum : ∀ s, ∑ p, P p s = 1) (hP' : ∀ p s, HasDerivAt (P p) (P' p s) s) (q : Fin d) (s : ℝ) :
    katoGen P P' s * P q s - P q s * katoGen P P' s = P' q s := by
  rw [kato_mul_proj hPP, kato_proj_mul hPP hsum hP']; abel

theorem kato_proj_gen_proj (hPP : ∀ p q s, P p s * P q s = if p = q then P p s else 0)
    (hsum : ∀ s, ∑ p, P p s = 1) (hP' : ∀ p s, HasDerivAt (P p) (P' p s) s) (p : Fin d) (s : ℝ) :
    P p s * katoGen P P' s * P p s = 0 := by
  rw [kato_proj_mul hPP hsum hP', sub_mul, Matrix.mul_assoc, hPP p p, if_pos rfl, sub_self]

/-- `𝒜` is skew-Hermitian. -/
theorem kato_skew (hPh : ∀ p s, (P p s).IsHermitian)
    (hPP : ∀ p q s, P p s * P q s = if p = q then P p s else 0)
    (hsum : ∀ s, ∑ p, P p s = 1) (hP' : ∀ p s, HasDerivAt (P p) (P' p s) s) (s : ℝ) :
    star (katoGen P P' s) = -katoGen P P' s := by
  have hs : star (katoGen P P' s) = ∑ p, P p s * P' p s := by
    unfold katoGen
    rw [star_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [StarMul.star_mul, kato_deriv_herm hPh hP', show star (P p s) = P p s from (hPh p s).eq]
  have h0 : katoGen P P' s + ∑ p, P p s * P' p s = 0 := by
    unfold katoGen
    rw [← Finset.sum_add_distrib]
    simp only [kato_deriv_rel hPP hP' _ _ s]
    exact kato_sum_deriv hsum hP' s
  rw [hs]
  exact eq_neg_of_add_eq_zero_right h0

/-- **Kato's transport.** For a differentiable orthogonal resolution of the identity with continuous derivative and
`P_p(0) = E_pp`, there is `A` with `A(0) = 1`, `A' = 𝒜 A` (two-sided on `[0, 1]`), unitary, `P_p(s) A(s) = A(s) E_pp`, and
`(A†𝒜A)_pp = 0`. -/
theorem kato_transport (hPh : ∀ p s, (P p s).IsHermitian)
    (hPP : ∀ p q s, P p s * P q s = if p = q then P p s else 0)
    (hsum : ∀ s, ∑ p, P p s = 1) (hP' : ∀ p s, HasDerivAt (P p) (P' p s) s) (hP'c : ∀ p, Continuous (P' p))
    (hP0 : ∀ p, P p 0 = single p p 1) :
    ∃ A : ℝ → 𝕄, A 0 = 1 ∧ (∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt A (katoGen P P' s * A s) s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ p, P p s * A s = A s * single p p 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ p, (star (A s) * katoGen P P' s * A s : 𝕄) p p = 0) := by
  have hPc : ∀ p, Continuous (P p) := fun p ↦ continuous_iff_continuousAt.mpr fun s ↦ (hP' p s).continuousAt
  have h𝒜c : Continuous (katoGen P P') := by
    show Continuous (fun s ↦ ∑ p, P' p s * P p s)
    exact continuous_finset_sum _ fun p _ ↦ (hP'c p).mul (hPc p)
  set G : ℝ → 𝕄 := fun t ↦ I • katoGen P P' (t - 1) with hG
  have hGh : ∀ t, (G t).IsHermitian := by
    intro t
    show (I • katoGen P P' (t - 1))ᴴ = I • katoGen P P' (t - 1)
    rw [← Matrix.star_eq_conjTranspose, star_smul, kato_skew hPh hPP hsum hP']
    simp
  have hGc : Continuous G := continuous_const.smul (h𝒜c.comp (continuous_sub_right 1))
  obtain ⟨U, hU, -⟩ := exists_unique_evolution G 3 (by norm_num) (fun t _ ↦ hGh t)
    (UnitaryProducts.Prose.regulated_of_continuousOn hGc.continuousOn)
  have hUd := hasDerivWithinAt_of_isEvolution (by norm_num : (0 : ℝ) < 3) (fun t _ ↦ hGh t) hGc.continuousOn hU
  have hUu : ∀ t ∈ Icc (0 : ℝ) 3, star (U t) * U t = 1 := hU.2.2.1
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, s + 1 ∈ Icc (0 : ℝ) 3 := fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hU1 : U 1 * star (U 1) = 1 := mul_eq_one_comm.mp (hUu 1 ⟨by norm_num, by norm_num⟩)
  obtain ⟨A, hA⟩ : ∃ A : ℝ → 𝕄, A = fun s ↦ U (s + 1) * star (U 1) := ⟨_, rfl⟩
  have hAd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt A (katoGen P P' s * A s) s := by
    intro s hs
    have ht : s + 1 ∈ Ioo (0 : ℝ) 3 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h1 := (hUd (s + 1) (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have h2 := (h1.comp_add_const s 1).mul_const (star (U 1))
    rw [hA]
    refine h2.congr_deriv ?_
    simp only [hG, add_sub_cancel_right, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, neg_mul, I_mul_I, neg_neg,
      one_smul]
  have hA0 : A 0 = 1 := by rw [hA]; simp only [zero_add]; exact hU1
  have hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1 := by
    intro s hs
    rw [hA]
    show star (U (s + 1) * star (U 1)) * (U (s + 1) * star (U 1)) = 1
    rw [StarMul.star_mul, star_star]
    calc U 1 * star (U (s + 1)) * (U (s + 1) * star (U 1)) = U 1 * (star (U (s + 1)) * U (s + 1)) * star (U 1) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUu (s + 1) (hmem s hs), Matrix.mul_one, hU1]
  have hF : ∀ q, ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * P q s * A s = single q q 1 := by
    intro q
    have hFd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ star (A s) * P q s * A s) 0 s := by
      intro s hs
      have hAs : HasDerivAt (fun s ↦ star (A s)) (-(star (A s) * katoGen P P' s)) s := by
        refine (hAd s hs).star.congr_deriv ?_
        rw [StarMul.star_mul, kato_skew hPh hPP hsum hP' s, Matrix.mul_neg]
      refine ((hAs.mul (hP' q s)).mul (hAd s hs)).congr_deriv ?_
      rw [← kato_comm hPP hsum hP' q s]
      simp only [Pi.mul_apply]
      noncomm_ring
    intro s hs
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s ↦ star (A s) * P q s * A s)
      (f' := fun _ ↦ 0) (C := 0) (fun x hx ↦ (hFd x hx).hasDerivWithinAt) (fun x _ ↦ by simp) s hs
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
    have h' : star (A s) * P q s * A s = star (A 0) * P q 0 * A 0 := h
    rw [h', hA0, hP0, star_one, Matrix.one_mul, Matrix.mul_one]
  have hPA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, P p s * A s = A s * single p p 1 := by
    intro s hs p
    calc P p s * A s = A s * star (A s) * P p s * A s := by rw [mul_eq_one_comm.mp (hAu s hs), Matrix.one_mul]
      _ = A s * (star (A s) * P p s * A s) := by simp only [Matrix.mul_assoc]
      _ = A s * single p p 1 := by rw [hF p s hs]
  refine ⟨A, hA0, hAd, hAu, hPA, fun s hs p ↦ ?_⟩
  have hE : single p p (1 : ℂ) * (star (A s) * katoGen P P' s * A s) * single p p 1 = 0 := by
    have h1 : single p p (1 : ℂ) * star (A s) = star (A s) * P p s := by
      have := congrArg star (hPA s hs p)
      rw [StarMul.star_mul, StarMul.star_mul, show star (P p s) = P p s from (hPh p s).eq,
        Matrix.star_eq_conjTranspose (single p p 1),
        conjTranspose_single, star_one] at this
      exact this.symm
    calc single p p (1 : ℂ) * (star (A s) * katoGen P P' s * A s) * single p p 1
        = (single p p (1 : ℂ) * star (A s)) * katoGen P P' s * (A s * single p p 1) := by
          simp only [Matrix.mul_assoc]
      _ = star (A s) * (P p s * katoGen P P' s * P p s) * A s := by
          rw [h1, ← hPA s hs p]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [kato_proj_gen_proj hPP hsum hP', Matrix.mul_zero, Matrix.zero_mul]
  have := congrFun (congrFun hE p) p
  simpa using this

/-- The diagonalization of `H = Σ_p λ_p P_p` by Kato's transport: `H A = A diag λ`. -/
theorem kato_diag {A : 𝕄} {Q : Fin d → 𝕄} (lam : Fin d → ℝ) (hQA : ∀ p, Q p * A = A * single p p 1) :
    (∑ p, ((lam p : ℝ) : ℂ) • Q p) * A = A * diagonal (fun p ↦ ((lam p : ℝ) : ℂ)) := by
  have hdiag : diagonal (fun p ↦ ((lam p : ℝ) : ℂ)) = ∑ p, ((lam p : ℝ) : ℂ) • single p p (1 : ℂ) := by
    ext i j
    simp only [diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, single_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
      exact (Finset.sum_eq_zero fun x _ ↦ if_neg fun h ↦ hij (h.1.symm.trans h.2)).symm
  rw [hdiag, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Matrix.smul_mul, hQA, Matrix.mul_smul]

/-- **The frame of Theorem `res` from the spectral data** (discharges the frame hypotheses of `res_frame_bound` /
`res_frame_Z`, F35): for `H = Σ_p λ_p P_p` on `[0, 1]` with `C²` spectral projections (`P'`, `P''` continuous) and
`P_p(0) = E_pp`, Kato's transport `A` satisfies `A(0) = 1`, `A' = 𝒜A` on `[0, 1]`, `A†A = 1`, `𝒜† = −𝒜`,
`H A = A diag λ`, `(A†𝒜A)_pp = 0`, every entry of `A†𝒜A` has the continuous derivative `(A†𝒜'A)_pq`, and
`P_p A = A E_pp`. -/
theorem kato_frame {P'' : Fin d → ℝ → 𝕄} {H : ℝ → 𝕄} {lam : ℝ → Fin d → ℝ}
    (hPh : ∀ p s, (P p s).IsHermitian) (hPP : ∀ p q s, P p s * P q s = if p = q then P p s else 0)
    (hsum : ∀ s, ∑ p, P p s = 1) (hP' : ∀ p s, HasDerivAt (P p) (P' p s) s)
    (hP'' : ∀ p s, HasDerivAt (P' p) (P'' p s) s) (hP''c : ∀ p, Continuous (P'' p))
    (hP0 : ∀ p, P p 0 = single p p 1)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, H s = ∑ p, ((lam s p : ℝ) : ℂ) • P p s) :
    ∃ A : ℝ → 𝕄, A 0 = 1 ∧ (∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt A (katoGen P P' s * A s) s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1) ∧ (∀ s, star (katoGen P P' s) = -katoGen P P' s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam s p : ℝ) : ℂ))) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ p, (star (A s) * katoGen P P' s * A s : 𝕄) p p = 0) ∧
      (∀ p q, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ (star (A s) * katoGen P P' s * A s : 𝕄) p q)
        ((star (A s) * (∑ r, (P'' r s * P r s + P' r s * P' r s)) * A s : 𝕄) p q) s) ∧
      (∀ p q, ContinuousOn (fun s ↦ (star (A s) * (∑ r, (P'' r s * P r s + P' r s * P' r s)) * A s : 𝕄) p q)
        (Icc 0 1)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ p, P p s * A s = A s * single p p 1) := by
  have hP'c : ∀ p, Continuous (P' p) := fun p ↦ continuous_iff_continuousAt.mpr fun s ↦ (hP'' p s).continuousAt
  have hPc : ∀ p, Continuous (P p) := fun p ↦ continuous_iff_continuousAt.mpr fun s ↦ (hP' p s).continuousAt
  obtain ⟨A, hA0, hAd, hAu, hPA, hdiag⟩ := kato_transport hPh hPP hsum hP' hP'c hP0
  have h𝒜d : ∀ s, HasDerivAt (katoGen P P') (∑ r, (P'' r s * P r s + P' r s * P' r s)) s := by
    intro s
    show HasDerivAt (fun s ↦ ∑ p, P' p s * P p s) _ s
    exact HasDerivAt.fun_sum (u := Finset.univ) fun r _ ↦ (hP'' r s).mul (hP' r s)
  have hMd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ star (A s) * katoGen P P' s * A s)
      (star (A s) * (∑ r, (P'' r s * P r s + P' r s * P' r s)) * A s) s := by
    intro s hs
    have hAs : HasDerivAt (fun s ↦ star (A s)) (-(star (A s) * katoGen P P' s)) s := by
      refine (hAd s hs).star.congr_deriv ?_
      rw [StarMul.star_mul, kato_skew hPh hPP hsum hP' s, Matrix.mul_neg]
    refine ((hAs.mul (h𝒜d s)).mul (hAd s hs)).congr_deriv ?_
    simp only [Pi.mul_apply]
    noncomm_ring
  have hAc : ContinuousOn A (Icc 0 1) := fun s hs ↦ (hAd s hs).continuousAt.continuousWithinAt
  have h𝒜'c : Continuous (fun s ↦ ∑ r, (P'' r s * P r s + P' r s * P' r s)) :=
    continuous_finset_sum _ fun r _ ↦ ((hP''c r).mul (hPc r)).add ((hP'c r).mul (hP'c r))
  refine ⟨A, hA0, hAd, hAu, kato_skew hPh hPP hsum hP', fun s hs ↦ ?_, hdiag, fun p q s hs ↦ ?_, fun p q ↦ ?_, hPA⟩
  · rw [hH s hs]; exact kato_diag (lam s) (hPA s hs)
  · have := ((entryCLM p q).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hMd s hs)
    exact this
  · exact ((entryCLM p q).restrictScalars ℝ).continuous.comp_continuousOn
      ((hAc.star.mul h𝒜'c.continuousOn).mul hAc)

/-- **Theorem `res`, the interaction picture with Kato's frame constructed** (`res_frame_Z` without the frame
hypotheses, F35): from `C²` spectral data of `H = Σ_p λ_p P_p` with `P_p(0) = E_pp`, there are Kato's transport `A`
(`A(0) = 1`, `P_p A = A E_pp`) and bounds `Aα` on the entries of `A†𝒜A` such that, for every partition data of Lemma
`osc`, `X(1) = A(1) e^{-iTΛ(1)} Z₁` with `‖Z₁ − 1‖` bounded as in `res_frame_bound`, `α' = (A†𝒜'A)_pq`. -/
theorem res_frame_Z_spectral {T : ℝ} (hT : 0 < T) {P'' : Fin d → ℝ → 𝕄} {H X : ℝ → 𝕄}
    {lam lam' Λ : ℝ → Fin d → ℝ}
    (hPh : ∀ p s, (P p s).IsHermitian) (hPP : ∀ p q s, P p s * P q s = if p = q then P p s else 0)
    (hsum : ∀ s, ∑ p, P p s = 1) (hP' : ∀ p s, HasDerivAt (P p) (P' p s) s)
    (hP'' : ∀ p s, HasDerivAt (P' p) (P'' p s) s) (hP''c : ∀ p, Continuous (P'' p))
    (hP0 : ∀ p, P p 0 = single p p 1)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, H s = ∑ p, ((lam s p : ℝ) : ℂ) • P p s)
    (hX : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt X (-(I * T) • (H s * X s)) s)
    (hXu : ∀ s ∈ Icc (0:ℝ) 1, star (X s) * X s = 1) (hX0 : X 0 = 1)
    (hΛ : ∀ p, ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun s ↦ Λ s p) (lam s p) s)
    (hΛ0 : ∀ p, Λ 0 p = 0)
    (hlam : ∀ p, ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun s ↦ lam s p) (lam' s p) s)
    (hlam'c : ∀ p, ContinuousOn (fun s ↦ lam' s p) (Icc 0 1)) :
    ∃ A : ℝ → 𝕄, A 0 = 1 ∧ (∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam s p : ℝ) : ℂ))) ∧
      ∃ Aα : Fin d → Fin d → ℝ,
        (∀ p q, ∀ s ∈ Icc (0:ℝ) 1, ‖(star (A s) * katoGen P P' s * A s : 𝕄) p q‖ ≤ Aα p q) ∧
        ∀ (δ : Fin d → Fin d → ℝ) (M : Fin d → Fin d → ℕ) (x : Fin d → Fin d → ℕ → ℝ)
          (good : Fin d → Fin d → Finset ℕ),
          (∀ p q, p ≠ q → 0 < δ p q) → (∀ p q, p ≠ q → x p q 0 = 0) → (∀ p q, p ≠ q → x p q (M p q) = 1) →
          (∀ p q, p ≠ q → ∀ i < M p q, x p q i ≤ x p q (i + 1)) →
          (∀ p q, p ≠ q → ∀ i ∈ good p q, ∀ s ∈ Icc (x p q i) (x p q (i + 1)), δ p q ≤ |lam s p - lam s q|) →
          ∃ Z1 : 𝕄, X 1 = A 1 * phaseDiag T (fun p ↦ -Λ 1 p) * Z1 ∧ ‖Z1 - 1‖ ≤ ∑ p, ∑ q, if p = q then 0 else
            ((∑ i ∈ (Finset.range (M p q)).filter (· ∉ good p q),
                ∫ s in x p q i..x p q (i + 1), ‖(star (A s) * katoGen P P' s * A s : 𝕄) p q‖) +
              (2 * ((Finset.range (M p q)).filter (· ∈ good p q)).card * Aα p q +
                  (∫ s in (0:ℝ)..1,
                    ‖(star (A s) * (∑ r, (P'' r s * P r s + P' r s * P' r s)) * A s : 𝕄) p q‖) +
                  Aα p q * ∫ s in (0:ℝ)..1,
                    ‖phaseDiag T (Λ s) * (star (A s) * katoGen P P' s * A s) * phaseDiag T (fun p ↦ -Λ s p)‖) /
                  (T * δ p q) +
              Aα p q / T * ∑ i ∈ (Finset.range (M p q)).filter (· ∈ good p q),
                ∫ s in x p q i..x p q (i + 1), |lam' s p - lam' s q| / (lam s p - lam s q) ^ 2) := by
  obtain ⟨A, hA0, hAd, hAu, hskew, hHA, hdiag, hαd, hαc, -⟩ := kato_frame hPh hPP hsum hP' hP'' hP''c hP0 hH
  have hAc : ContinuousOn A (Icc 0 1) := fun s hs ↦ (hAd s hs).continuousAt.continuousWithinAt
  have hPc : ∀ p, Continuous (P p) := fun p ↦ continuous_iff_continuousAt.mpr fun s ↦ (hP' p s).continuousAt
  have hP'c : ∀ p, Continuous (P' p) := fun p ↦ continuous_iff_continuousAt.mpr fun s ↦ (hP'' p s).continuousAt
  have h𝒜c : Continuous (katoGen P P') := by
    show Continuous (fun s ↦ ∑ p, P' p s * P p s)
    exact continuous_finset_sum _ fun p _ ↦ (hP'c p).mul (hPc p)
  have hent : ∀ p q, ContinuousOn (fun s ↦ (star (A s) * katoGen P P' s * A s : 𝕄) p q) (Icc 0 1) :=
    fun p q ↦ ((entryCLM p q).restrictScalars ℝ).continuous.comp_continuousOn
      ((hAc.star.mul h𝒜c.continuousOn).mul hAc)
  choose Aα hAα using fun p q ↦ isCompact_Icc.exists_bound_of_continuousOn (hent p q)
  refine ⟨A, hA0, hAu, hHA, Aα, hAα, fun δ M x good hδ hx0 hxM hxm hfδ ↦ ?_⟩
  exact res_frame_Z hT good hAd hAu hA0 (fun s _ ↦ hskew s) hHA hX hXu hX0 hΛ hΛ0 hlam hlam'c hdiag
    (fun p q _ ↦ hαd p q) (fun p q _ ↦ hαc p q) (fun p q _ ↦ hAα p q) hδ hx0 hxM hxm hfδ

end Kato

end RoundedClocksExt
