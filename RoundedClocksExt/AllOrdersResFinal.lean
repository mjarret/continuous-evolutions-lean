/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersKato
public import RoundedClocksExt.AllOrdersTransversal

/-!
# Theorem `res` of resonance.tex, composed (item (9))

`slow_evolution`: for a continuous Hermitian family `G` on `ℝ` the slow-time evolution `X(s)` (`X' = −iT G X`, `X(0) = 1`)
exists with a two-sided derivative on `[0, 1]`, and every library evolution `U` of `G(t/T)` on `[0, T]` satisfies
`U(Ts) = X(s)` (uniqueness). This removes the endpoint mismatch between `IsEvolution` (derivatives within `[0, T]`) and
`res_frame_bound` (two-sided derivatives). `thm_res`: Theorem `res` with the frame constructed (`res_frame_Z_spectral`
for `H` and for its fold `F = H − 2πQ`, `Q = Σ_p n_p P_p`, same projectors) and the earlier paper's Theorem 4.4 for `F`
(`thm_res_jumps`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **The slow-time evolution** with a two-sided derivative on `[0, 1]`, equal to every library evolution of `G(t/T)`. -/
theorem slow_evolution {G : ℝ → Matrix (Fin d) (Fin d) ℂ} (hG : ∀ s, (G s).IsHermitian) (hGc : Continuous G)
    {T : ℝ} (hT : 0 < T) :
    ∃ X : ℝ → 𝕄, X 0 = 1 ∧ (∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt X (-(I * T) • (G s * X s)) s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, star (X s) * X s = 1) ∧
      ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ G (t / T)) U 0 T → ∀ s ∈ Icc (0 : ℝ) 1, U (T * s) = X s := by
  set K : ℝ → 𝕄 := fun t ↦ (T : ℂ) • G (t - 1) with hK
  have hKh : ∀ t, (K t).IsHermitian := by
    intro t
    show ((T : ℂ) • G (t - 1))ᴴ = (T : ℂ) • G (t - 1)
    rw [conjTranspose_smul, (hG (t - 1)).eq]
    simp
  have hKc : Continuous K := continuous_const.smul (hGc.comp (continuous_sub_right 1))
  obtain ⟨W, hW, -⟩ := exists_unique_evolution K 3 (by norm_num) (fun t _ ↦ hKh t)
    (UnitaryProducts.Prose.regulated_of_continuousOn hKc.continuousOn)
  have hWd := hasDerivWithinAt_of_isEvolution (by norm_num : (0 : ℝ) < 3) (fun t _ ↦ hKh t) hKc.continuousOn hW
  have hWu : ∀ t ∈ Icc (0 : ℝ) 3, star (W t) * W t = 1 := hW.2.2.1
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, s + 1 ∈ Icc (0 : ℝ) 3 := fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hW1 : W 1 * star (W 1) = 1 := mul_eq_one_comm.mp (hWu 1 ⟨by norm_num, by norm_num⟩)
  obtain ⟨X, hX⟩ : ∃ X : ℝ → 𝕄, X = fun s ↦ W (s + 1) * star (W 1) := ⟨_, rfl⟩
  have hXd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt X (-(I * T) • (G s * X s)) s := by
    intro s hs
    have ht : s + 1 ∈ Ioo (0 : ℝ) 3 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h1 := (hWd (s + 1) (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have h2 := (h1.comp_add_const s 1).mul_const (star (W 1))
    rw [hX]
    refine h2.congr_deriv ?_
    simp only [hK, add_sub_cancel_right, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    congr 1
    ring
  have hX0 : X 0 = 1 := by rw [hX]; simp only [zero_add]; exact hW1
  have hXu : ∀ s ∈ Icc (0 : ℝ) 1, star (X s) * X s = 1 := by
    intro s hs
    rw [hX]
    show star (W (s + 1) * star (W 1)) * (W (s + 1) * star (W 1)) = 1
    rw [StarMul.star_mul, star_star]
    calc W 1 * star (W (s + 1)) * (W (s + 1) * star (W 1)) = W 1 * (star (W (s + 1)) * W (s + 1)) * star (W 1) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hWu (s + 1) (hmem s hs), Matrix.mul_one, hW1]
  refine ⟨X, hX0, hXd, hXu, fun U hU s hs ↦ ?_⟩
  have hmap : MapsTo (fun t : ℝ ↦ t / T) (Icc 0 T) (Icc 0 1) := fun t ht ↦
    ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩
  have hGT : ∀ t ∈ Icc 0 T, (G (t / T)).IsHermitian := fun t _ ↦ hG _
  obtain ⟨U₀, -, huniq⟩ := exists_unique_evolution (fun t ↦ G (t / T)) T hT hGT
    (UnitaryProducts.Prose.regulated_of_continuousOn (hGc.comp (continuous_id.div_const T)).continuousOn)
  have hV : IsEvolution (fun t ↦ G (t / T)) (fun t ↦ X (t / T)) 0 T := by
    refine ⟨fun t ht ↦ (ContinuousAt.comp (g := X) (f := fun t : ℝ ↦ t / T) (x := t) (hXd (t / T) (hmap ht)).continuousAt
      ((continuous_id.div_const T).continuousAt)).continuousWithinAt,
      by simp only [zero_div]; exact hX0, fun t ht ↦ hXu _ (hmap ht), ∅, countable_empty, fun t ht _ ↦ ?_⟩
    have hdiv : HasDerivAt (fun t : ℝ ↦ t / T) (1 / T) t := by simpa using (hasDerivAt_id t).div_const T
    have h1 := (HasDerivAt.scomp (h := fun t : ℝ ↦ t / T) t (hXd (t / T) (hmap ht)) hdiv).hasDerivWithinAt
      (s := Icc 0 T)
    refine h1.congr_deriv ?_
    rw [← Complex.coe_smul, smul_smul]
    congr 1
    push_cast
    field_simp
    rw [div_self (by exact_mod_cast hT.ne' : (T : ℂ) ≠ 0)]
  have hTs : T * s ∈ Icc (0 : ℝ) T := ⟨mul_nonneg hT.le hs.1, by nlinarith [hs.2]⟩
  have e1 := huniq U hU hTs
  have e2 := huniq _ hV hTs
  rw [e1, ← e2]
  show X (T * s / T) = X s
  rw [mul_div_cancel_left₀ s hT.ne']

/-- The right side of Lemma `osc` in Kato's frame `A` (the bound of `res_frame_Z_spectral`), for the gaps
`λ_p − λ_q`, with `α' = (A†𝒜'A)_pq` and partition data `δ, M, x, good`. -/
def oscBound (P P' P'' : Fin d → ℝ → Matrix (Fin d) (Fin d) ℂ) (A : ℝ → Matrix (Fin d) (Fin d) ℂ)
    (Aα δ : Fin d → Fin d → ℝ) (M : Fin d → Fin d → ℕ) (x : Fin d → Fin d → ℕ → ℝ)
    (good : Fin d → Fin d → Finset ℕ) (T : ℝ) (lam lam' Λ : ℝ → Fin d → ℝ) : ℝ :=
  ∑ p, ∑ q, if p = q then 0 else
    ((∑ i ∈ (Finset.range (M p q)).filter (· ∉ good p q),
        ∫ s in x p q i..x p q (i + 1), ‖(star (A s) * katoGen P P' s * A s : 𝕄) p q‖) +
      (2 * ((Finset.range (M p q)).filter (· ∈ good p q)).card * Aα p q +
          (∫ s in (0:ℝ)..1,
            ‖(star (A s) * (∑ r, (P'' r s * P r s + P' r s * P' r s)) * A s : 𝕄) p q‖) +
          Aα p q * ∫ s in (0:ℝ)..1,
            ‖phaseDiag T (Λ s) * (star (A s) * katoGen P P' s * A s) * phaseDiag T (fun p ↦ -Λ s p)‖) /
          (T * δ p q) +
      Aα p q / T * ∑ i ∈ (Finset.range (M p q)).filter (· ∈ good p q),
        ∫ s in x p q i..x p q (i + 1), |lam' s p - lam' s q| / (lam s p - lam s q) ^ 2)

/-- The partition data of Lemma `osc` for the gaps `λ_p − λ_q`: `0 = x_0 ≤ ⋯ ≤ x_M = 1`, and on the good cells
`|λ_p − λ_q| ≥ δ_pq > 0`. -/
def OscPartition (lam : ℝ → Fin d → ℝ) (δ : Fin d → Fin d → ℝ) (M : Fin d → Fin d → ℕ)
    (x : Fin d → Fin d → ℕ → ℝ) (good : Fin d → Fin d → Finset ℕ) : Prop :=
  (∀ p q, p ≠ q → 0 < δ p q) ∧ (∀ p q, p ≠ q → x p q 0 = 0) ∧ (∀ p q, p ≠ q → x p q (M p q) = 1) ∧
    (∀ p q, p ≠ q → ∀ i < M p q, x p q i ≤ x p q (i + 1)) ∧
    (∀ p q, p ≠ q → ∀ i ∈ good p q, ∀ s ∈ Icc (x p q i) (x p q (i + 1)), δ p q ≤ |lam s p - lam s q|)

/-- **Theorem `res`** (resonance.tex): for `H = Σ_p λ_p P_p` with `C²` spectral projections, `P_p(0) = E_pp`, and its
fold `F = Σ_p (λ_p − 2πn_p) P_p` (`F = H − 2πQ`, `Q = Σ_p n_p P_p`, `e^{2πiQ} = 1`) satisfying the hypotheses of the
earlier paper's Theorem 4.4, Kato's transport `A` and bounds `Aα` on `A†𝒜A` give, for every integer `T + 1` and all
partition data of Lemma `osc` for `λ` and for `λ̃ = λ − 2πn`,
`‖V_H(T+1) − U_H(T+1)‖ ≤ E_w(F)/(T+1) + osc(λ) + osc(λ̃)`, where `U_H` is any evolution of `H(t/(T+1))`. -/
theorem thm_res [NeZero d] {P P' P'' : Fin d → ℝ → Matrix (Fin d) (Fin d) ℂ} {H F Fd : ℝ → 𝕄}
    {lam lam' Λ : ℝ → Fin d → ℝ} (n : Fin d → ℤ)
    (hPh : ∀ p s, (P p s).IsHermitian) (hPP : ∀ p q s, P p s * P q s = if p = q then P p s else 0)
    (hsum : ∀ s, ∑ p, P p s = 1) (hP' : ∀ p s, HasDerivAt (P p) (P' p s) s)
    (hP'' : ∀ p s, HasDerivAt (P' p) (P'' p s) s) (hP''c : ∀ p, Continuous (P'' p))
    (hP0 : ∀ p, P p 0 = single p p 1)
    (hH : ∀ s, H s = ∑ p, ((lam s p : ℝ) : ℂ) • P p s)
    (hFH : ∀ s, F s = ∑ p, ((lam s p - 2 * π * n p : ℝ) : ℂ) • P p s)
    (hlam : ∀ p s, HasDerivAt (fun s ↦ lam s p) (lam' s p) s)
    (hlam'c : ∀ p, ContinuousOn (fun s ↦ lam' s p) (Icc 0 1))
    (hΛ : ∀ p, ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun s ↦ Λ s p) (lam s p) s) (hΛ0 : ∀ p, Λ 0 p = 0)
    (hF : ∀ s ∈ Icc (0:ℝ) 1, (F s).IsHermitian)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F (Fd s) (Icc 0 1) s) {L w : ℝ}
    (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖Fd t - Fd s‖ ≤ L * |t - s|)
    (hw : w < 2 * π) :
    ∃ A : ℝ → 𝕄, A 0 = 1 ∧ (∀ s ∈ Icc (0:ℝ) 1, HasDerivAt A (katoGen P P' s * A s) s) ∧
      (∀ s, star (katoGen P P' s) = -katoGen P P' s) ∧ (∀ s ∈ Icc (0:ℝ) 1, star (A s) * A s = 1) ∧
      (∀ s ∈ Icc (0:ℝ) 1, ∀ p, P p s * A s = A s * single p p 1) ∧
      ContinuousOn (fun s ↦ (star (A s) * katoGen P P' s * A s : 𝕄)) (Icc 0 1) ∧
      ∀ Aα : Fin d → Fin d → ℝ,
        (∀ p q, ∀ s ∈ Icc (0:ℝ) 1, ‖(star (A s) * katoGen P P' s * A s : 𝕄) p q‖ ≤ Aα p q) →
        ∀ T : ℕ, (∀ j : ℕ, ∀ hj : j ≤ T + 1, ∀ p q,
          |(hF _ (walkCubic_sample hj)).eigenvalues p - (hF _ (walkCubic_sample hj)).eigenvalues q| ≤ w) →
        ∀ δ M x good, OscPartition lam δ M x good →
        ∀ δt Mt xt goodt, OscPartition (fun s p ↦ lam s p - 2 * π * n p) δt Mt xt goodt →
        ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ H (t / (T + 1 : ℕ))) U 0 (T + 1 : ℕ) →
          ‖evol (H 1) (1 / 2) * (unitProduct H (T + 1)).1 * evol (H 0) (-(1 / 2)) - U ((T + 1 : ℕ) : ℝ)‖ ≤
            hamiltonianEnergy w L F / (T + 1 : ℕ) +
              oscBound P P' P'' A Aα δ M x good (T + 1 : ℕ) lam lam' Λ +
              oscBound P P' P'' A Aα δt Mt xt goodt (T + 1 : ℕ) (fun s p ↦ lam s p - 2 * π * n p) lam'
                (fun s p ↦ Λ s p - 2 * π * n p * s) := by
  have hPc : ∀ p, Continuous (P p) := fun p ↦ continuous_iff_continuousAt.mpr fun s ↦ (hP' p s).continuousAt
  have hP'c : ∀ p, Continuous (P' p) := fun p ↦ continuous_iff_continuousAt.mpr fun s ↦ (hP'' p s).continuousAt
  have hlamc : ∀ p, Continuous (fun s ↦ lam s p) := fun p ↦
    continuous_iff_continuousAt.mpr fun s ↦ (hlam p s).continuousAt
  obtain ⟨A, hA0, hAd, hAu, hskew, hHA, hdiag, hαd, hαc, hPA⟩ :=
    kato_frame hPh hPP hsum hP' hP'' hP''c hP0 (fun s _ ↦ hH s)
  have hAc : ContinuousOn A (Icc 0 1) := fun s hs ↦ (hAd s hs).continuousAt.continuousWithinAt
  have h𝒜c : Continuous (katoGen P P') := by
    show Continuous (fun s ↦ ∑ p, P' p s * P p s)
    exact continuous_finset_sum _ fun p _ ↦ (hP'c p).mul (hPc p)
  refine ⟨A, hA0, hAd, hskew, hAu, hPA, (hAc.star.mul h𝒜c.continuousOn).mul hAc, fun Aα hAα T hwidth ↦ ?_⟩
  rintro δ M x good ⟨hδ, hx0, hxM, hxm, hfδ⟩ δt Mt xt goodt ⟨hδt, hx0t, hxMt, hxmt, hfδt⟩ U hU
  have hherm : ∀ (c : Fin d → ℝ) s, (∑ p, ((c p : ℝ) : ℂ) • P p s).IsHermitian := by
    intro c s
    have he := fun p ↦ (hPh p s).eq
    simp only [Matrix.IsHermitian, conjTranspose_sum, conjTranspose_smul, he, Complex.star_def,
      Complex.conj_ofReal]
  have hHc : Continuous H := by
    rw [show H = fun s ↦ ∑ p, ((lam s p : ℝ) : ℂ) • P p s from funext hH]
    exact continuous_finset_sum _ fun p _ ↦ (Complex.continuous_ofReal.comp (hlamc p)).smul (hPc p)
  have hFc : Continuous F := by
    rw [show F = fun s ↦ ∑ p, ((lam s p - 2 * π * n p : ℝ) : ℂ) • P p s from funext hFH]
    exact continuous_finset_sum _ fun p _ ↦
      (Complex.continuous_ofReal.comp ((hlamc p).sub continuous_const)).smul (hPc p)
  have hFh : ∀ s, (F s).IsHermitian := fun s ↦ by rw [hFH]; exact hherm (fun p ↦ lam s p - 2 * π * n p) s
  have hT' : (0:ℝ) < ((T + 1 : ℕ) : ℝ) := by positivity
  have h1 : (1 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨X, hX0, hXd, hXu, hXU⟩ := slow_evolution (G := H) (fun s ↦ by rw [hH]; exact hherm _ s) hHc hT'
  obtain ⟨Xt, hXt0, hXtd, hXtu, hXtU⟩ := slow_evolution (G := F) hFh hFc hT'
  obtain ⟨Z, hXZ, hZ⟩ := res_frame_Z hT' good hAd hAu hA0 (fun s _ ↦ hskew s) hHA hXd hXu hX0 hΛ hΛ0
    (fun p s _ ↦ hlam p s) hlam'c hdiag (fun p q _ ↦ hαd p q) (fun p q _ ↦ hαc p q) (fun p q _ ↦ hAα p q)
    hδ hx0 hxM hxm hfδ
  have hFA : ∀ s ∈ Icc (0:ℝ) 1,
      F s * A s = A s * diagonal (fun p ↦ (((lam s p - 2 * π * n p : ℝ)) : ℂ)) := fun s hs ↦ by
    rw [hFH s]; exact kato_diag (fun p ↦ lam s p - 2 * π * n p) (hPA s hs)
  have hΛt : ∀ p, ∀ s ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun s ↦ Λ s p - 2 * π * n p * s) (lam s p - 2 * π * n p) s := fun p s hs ↦ by
    simpa using (hΛ p s hs).sub ((hasDerivAt_id s).const_mul (2 * π * n p))
  have hlamt : ∀ p, ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun s ↦ lam s p - 2 * π * n p) (lam' s p) s :=
    fun p s _ ↦ (hlam p s).sub_const _
  obtain ⟨Zt, hXZt, hZt⟩ := res_frame_Z (lam := fun s p ↦ lam s p - 2 * π * n p) (lam' := lam')
    (Λ := fun s p ↦ Λ s p - 2 * π * n p * s) hT' goodt hAd hAu hA0 (fun s _ ↦ hskew s) hFA hXtd hXtu hXt0
    hΛt (fun p ↦ by simp [hΛ0]) hlamt hlam'c hdiag (fun p q _ ↦ hαd p q) (fun p q _ ↦ hαc p q)
    (fun p q _ ↦ hAα p q) hδt hx0t hxMt hxmt hfδt
  -- the fold data
  have hPcomm : ∀ p q s, Commute (P p s) (P q s) := by
    intro p q s
    show P p s * P q s = P q s * P p s
    rw [hPP, hPP]
    by_cases h : p = q
    · subst h; rfl
    · simp [h, Ne.symm h]
  set Q : ℝ → 𝕄 := fun s ↦ ∑ p, ((n p : ℂ)) • P p s with hQdef
  have hHF : ∀ s ∈ Icc (0:ℝ) 1, H s = F s + ((2 * π : ℝ) : ℂ) • Q s := by
    intro s _
    rw [hH, hFH, hQdef, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [smul_smul, ← add_smul]
    congr 1
    push_cast
    ring
  have hFQ : ∀ s ∈ Icc (0:ℝ) 1, Commute (F s) (Q s) := by
    intro s _
    rw [hFH, hQdef]
    exact Commute.sum_left _ _ _ fun p _ ↦ Commute.sum_right _ _ _ fun q _ ↦
      ((hPcomm p q s).smul_left _).smul_right _
  have hQ : ∀ s ∈ Icc (0:ℝ) 1, NormedSpace.exp ((2 * π * I : ℂ) • Q s) = 1 := by
    intro s _
    rw [hQdef, Finset.smul_sum, Matrix.exp_sum_of_commute _ _
      (fun p _ q _ _ ↦ (((hPcomm p q s).smul_left _).smul_right _).smul_left _ |>.smul_right _),
      Finset.noncommProd_eq_pow_card _ _ _ 1 fun p _ ↦ exp_two_pi_int_smul_proj (by rw [hPP]; simp) (n p),
      one_pow]
  have hdn : ∀ s ∈ Icc (0:ℝ) 1, Q s * A s = A s * diagonal (fun p ↦ (n p : ℂ)) := by
    intro s hs
    have h := kato_diag (fun p ↦ (n p : ℝ)) (hPA s hs)
    simp only [Complex.ofReal_intCast] at h
    exact h
  have hQ1 : Q 1 = A 1 * diagonal (fun p ↦ (n p : ℂ)) * star (A 1) := by
    have hu : A 1 * star (A 1) = 1 := mul_eq_one_comm.mp (hAu 1 h1)
    rw [← hdn 1 h1, Matrix.mul_assoc, hu, Matrix.mul_one]
  have hQ0 : Q 0 = diagonal (fun p ↦ (n p : ℂ)) := by
    have h := hdn 0 ⟨le_rfl, zero_le_one⟩
    rwa [hA0, Matrix.mul_one, Matrix.one_mul] at h
  -- the evolutions of `F`
  have hFTh : ∀ t ∈ Icc 0 ((T + 1 : ℕ) : ℝ), (F (t / (T + 1 : ℕ))).IsHermitian := fun t _ ↦ hFh _
  obtain ⟨UFe, hUFe, -⟩ := exists_unique_evolution (fun t ↦ F (t / (T + 1 : ℕ))) _ hT' hFTh
    (UnitaryProducts.Prose.regulated_of_continuousOn (hFc.comp (continuous_id.div_const _)).continuousOn)
  have hs : ∀ t, UnitStepsProse.sample (T + 1) (t / (T + 1 : ℕ)) = (UnitStepsProse.clock t : ℝ) / (T + 1 : ℕ) := by
    intro t
    simp only [UnitStepsProse.sample, show ((T + 1 : ℕ) : ℝ) * (t / (T + 1 : ℕ)) = t by field_simp]
  have hreg : IsRegulated (fun t ↦ F (UnitStepsProse.sample (T + 1) (t / (T + 1 : ℕ)))) 0 (T + 1 : ℕ) := by
    simpa only [hs, UnitStepsProse.clock] using rounded_hamiltonian_regulated F (T + 1)
  obtain ⟨V, hV, -⟩ := (regulated_evolution_rounded (d := d)).1 _ _ hT' (fun t _ ↦ hFh _) hreg
  have hUF : UFe ((T + 1 : ℕ) : ℝ) =
      A 1 * phaseDiag ((T + 1 : ℕ) : ℝ) (fun p ↦ -(Λ 1 p - 2 * π * n p)) * Zt := by
    have e := hXtU UFe hUFe 1 h1
    rw [mul_one] at e
    rw [e, hXZt]
    simp only [mul_one]
  have hj := thm_res_jumps hF hHF hFQ hQ T (A 1) Z Zt (X 1) (hAu 1 h1) (Λ 1) n hQ1 hQ0 hXZ hd hlip hw hwidth
    hUFe hV hUF
  have eU := hXU U hU 1 h1
  rw [mul_one] at eU
  rw [eU]
  unfold oscBound
  beta_reduce at hZt ⊢
  linarith

end RoundedClocksExt
