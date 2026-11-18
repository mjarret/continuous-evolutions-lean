/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersResR

/-!
# Assumption (R) on `[0, 1]`: a `C²` extension to `ℝ`

Assumption (R) of resonance.tex asks for `H ∈ C²[0, 1]`, while `thm_res_R` takes `H ∈ C²(ℝ)`. A `C²` function on
`[0, 1]` extends to `ℝ`. Clamp `f''` continuously to `ℝ`, integrate twice, and match `f(0)` and `f'(0)`. The result
agrees with `f` on `[0, 1]`, since the difference has zero second derivative there and vanishes to first order at `0`.

* `exists_contDiff_two_extension`, `exists_contDiff_two_hermitian_extension`.
* **`thm_res_R_Icc`**, **`thm_res_rates_R_Icc`**: Theorem `res` and Corollary `rates` under (R) exactly as stated:
  `H ∈ C²[0, 1]` Hermitian with simple spectrum.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **A `C²` function on `[0, 1]` extends to a `C²` function on `ℝ`.** -/
theorem exists_contDiff_two_extension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : ContDiffOn ℝ 2 f (Icc 0 1)) :
    ∃ g : ℝ → E, ContDiff ℝ 2 g ∧ ∀ s ∈ Icc (0 : ℝ) 1, g s = f s := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  obtain ⟨f1, hf1⟩ : ∃ f1 : ℝ → E, f1 = derivWithin f (Icc 0 1) := ⟨_, rfl⟩
  obtain ⟨f2, hf2⟩ : ∃ f2 : ℝ → E, f2 = derivWithin f1 (Icc 0 1) := ⟨_, rfl⟩
  have hf1sm : ContDiffOn ℝ 1 f1 (Icc 0 1) := by
    rw [hf1]; exact hf.derivWithin hD one_add_one_eq_two.le
  have hf2c : ContinuousOn f2 (Icc 0 1) := by
    rw [hf2]; exact hf1sm.continuousOn_derivWithin hD le_rfl
  obtain ⟨k, hkdef⟩ : ∃ k : ℝ → E, k = fun u ↦ f2 (projIcc (0 : ℝ) 1 zero_le_one u) := ⟨_, rfl⟩
  have hk : Continuous k := by
    rw [hkdef]
    exact hf2c.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun u ↦ (projIcc (0 : ℝ) 1 zero_le_one u).2)
  have hkeq : ∀ u ∈ Icc (0 : ℝ) 1, k u = f2 u := fun u hu ↦ by
    rw [hkdef]; simp only [projIcc_of_mem _ hu]
  obtain ⟨G1, hG1def⟩ : ∃ G1 : ℝ → E, G1 = fun s ↦ ∫ u in (0 : ℝ)..s, k u := ⟨_, rfl⟩
  have hG1 : ∀ s, HasDerivAt G1 (k s) s := fun s ↦ by
    rw [hG1def]
    exact intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable _ _)
      (hk.stronglyMeasurableAtFilter _ _) hk.continuousAt
  have hG1c : Continuous G1 := continuous_iff_continuousAt.mpr fun s ↦ (hG1 s).continuousAt
  obtain ⟨G2, hG2def⟩ : ∃ G2 : ℝ → E, G2 = fun s ↦ ∫ t in (0 : ℝ)..s, G1 t := ⟨_, rfl⟩
  have hG2 : ∀ s, HasDerivAt G2 (G1 s) s := fun s ↦ by
    rw [hG2def]
    exact intervalIntegral.integral_hasDerivAt_right (hG1c.intervalIntegrable _ _)
      (hG1c.stronglyMeasurableAtFilter _ _) hG1c.continuousAt
  have hG2c : Continuous G2 := continuous_iff_continuousAt.mpr fun s ↦ (hG2 s).continuousAt
  have hd1 : ∀ s, HasDerivAt (fun s ↦ f 0 + s • f1 0 + G2 s) (f1 0 + G1 s) s := fun s ↦ by
    have h := (((hasDerivAt_id s).smul_const (f1 0)).const_add (f 0)).add (hG2 s)
    simpa using h
  refine ⟨fun s ↦ f 0 + s • f1 0 + G2 s, ?_, ?_⟩
  · have hderiv : deriv (fun s ↦ f 0 + s • f1 0 + G2 s) = fun s ↦ f1 0 + G1 s :=
      funext fun s ↦ (hd1 s).deriv
    rw [← one_add_one_eq_two, contDiff_succ_iff_deriv]
    refine ⟨fun s ↦ (hd1 s).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
    rw [hderiv, ← zero_add (1 : WithTop ℕ∞), contDiff_succ_iff_deriv]
    have hd2 : ∀ s, HasDerivAt (fun s ↦ f1 0 + G1 s) (k s) s := fun s ↦ (hG1 s).const_add _
    refine ⟨fun s ↦ (hd2 s).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
    rw [show deriv (fun s ↦ f1 0 + G1 s) = k from funext fun s ↦ (hd2 s).deriv]
    exact contDiff_zero.mpr hk
  · have hG10 : G1 0 = 0 := by rw [hG1def]; simp
    have hG20 : G2 0 = 0 := by rw [hG2def]; simp
    have hψ : ∀ x ∈ Icc (0 : ℝ) 1, f1 x - (f1 0 + G1 x) = f1 0 - (f1 0 + G1 0) := by
      refine constant_of_has_deriv_right_zero ?_ fun x hx ↦ ?_
      · exact hf1sm.continuousOn.sub (continuousOn_const.add hG1c.continuousOn)
      · have hxI : x ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hx
        have h1 : HasDerivWithinAt f1 (f2 x) (Icc 0 1) x := by
          rw [hf2]; exact ((hf1sm.differentiableOn one_ne_zero) x hxI).hasDerivWithinAt
        have h2 := h1.sub ((hG1 x).hasDerivWithinAt.const_add (f1 0))
        rw [← hkeq x hxI, sub_self] at h2
        exact h2.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx)
    have hφ : ∀ x ∈ Icc (0 : ℝ) 1, f x - (f 0 + x • f1 0 + G2 x) = f 0 - (f 0 + (0 : ℝ) • f1 0 + G2 0) := by
      refine constant_of_has_deriv_right_zero ?_ fun x hx ↦ ?_
      · exact hf.continuousOn.sub ((continuous_const.add (continuous_id.smul continuous_const)).add
          hG2c).continuousOn
      · have hxI : x ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hx
        have h1 : HasDerivWithinAt f (f1 x) (Icc 0 1) x := by
          rw [hf1]; exact ((hf.differentiableOn (by simp)) x hxI).hasDerivWithinAt
        have h2 := h1.sub (hd1 x).hasDerivWithinAt
        have h3 : f1 x - (f1 0 + G1 x) = 0 := by rw [hψ x hxI, hG10]; simp
        rw [h3] at h2
        exact h2.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx)
    intro s hs
    have h := hφ s hs
    rw [hG20] at h
    simp only [zero_smul, add_zero, sub_self] at h
    exact (sub_eq_zero.mp h).symm

/-- A `C²` Hermitian family on `[0, 1]` extends to a `C²` family on `ℝ` that is Hermitian everywhere (the Hermitian part
of any `C²` extension). -/
theorem exists_contDiff_two_hermitian_extension {H : ℝ → 𝕄} (hsm : ContDiffOn ℝ 2 H (Icc 0 1))
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) :
    ∃ G : ℝ → 𝕄, ContDiff ℝ 2 G ∧ (∀ s, (G s).IsHermitian) ∧ ∀ s ∈ Icc (0 : ℝ) 1, G s = H s := by
  obtain ⟨g, hg, hgH⟩ := exists_contDiff_two_extension hsm
  refine ⟨fun s ↦ (1 / 2 : ℝ) • (g s + star (g s)), ?_, fun s ↦ ?_, fun s hs ↦ ?_⟩
  · exact (contDiff_const (c := (1 / 2 : ℝ))).smul (hg.add ((starL' ℝ : 𝕄 ≃L[ℝ] 𝕄).contDiff.comp hg))
  · show star ((1 / 2 : ℝ) • (g s + star (g s))) = (1 / 2 : ℝ) • (g s + star (g s))
    rw [star_smul, star_add, star_star, star_trivial, add_comm]
  · show (1 / 2 : ℝ) • (g s + star (g s)) = H s
    have hs' : star (H s) = H s := (hH s hs).eq
    rw [hgH s hs, hs', ← two_smul ℝ (H s), smul_smul]
    norm_num

theorem eigProj_eq_of_eq {A B : 𝕄} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) (p : Fin d) :
    eigProj hA p = eigProj hB p ∧ hA.eigenvalues p = hB.eigenvalues p := by
  subst h
  exact ⟨rfl, rfl⟩

/-- **Theorem `res` of resonance.tex under Assumption (R) exactly as stated**: `H ∈ C²[0, 1]` Hermitian with simple
spectrum. As `thm_res_R` (applied to a `C²` Hermitian extension of `H` to `ℝ`). -/
theorem thm_res_R_Icc [NeZero d] {H : ℝ → 𝕄} (hsm : ContDiffOn ℝ 2 H (Icc 0 1))
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hsimple : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ p q, p ≠ q →
      (hH s hs).eigenvalues p ≠ (hH s hs).eigenvalues q) :
    ∃ (W : 𝕄) (P P' P'' : Fin d → ℝ → 𝕄) (lam lam' : ℝ → Fin d → ℝ),
      star W * W = 1 ∧ W * star W = 1 ∧
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ p, W * P p s * star W = eigProj (hH s hs) p ∧
        lam s p = (hH s hs).eigenvalues p) ∧
      (∀ p s, HasDerivAt (P p) (P' p s) s) ∧ (∀ p s, HasDerivAt (P' p) (P'' p s) s) ∧
      (∀ p s, HasDerivAt (fun s ↦ lam s p) (lam' s p) s) ∧
      (∀ p, Continuous (fun s ↦ lam' s p)) ∧
      ∀ (n : Fin d → ℤ) (Λ : ℝ → Fin d → ℝ) (F Fd : ℝ → 𝕄),
        (∀ s, F s = ∑ p, ((lam s p - 2 * π * n p : ℝ) : ℂ) • P p s) →
        (∀ p, ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun s ↦ Λ s p) (lam s p) s) → (∀ p, Λ 0 p = 0) →
        ∀ (hF : ∀ s ∈ Icc (0:ℝ) 1, (F s).IsHermitian),
        (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F (Fd s) (Icc 0 1) s) → ∀ {L w : ℝ},
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖Fd t - Fd s‖ ≤ L * |t - s|) → w < 2 * π →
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
  obtain ⟨G, hG, hGh, hGH⟩ := exists_contDiff_two_hermitian_extension hsm hH
  have hsimpleG : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → (hGh s).eigenvalues p ≠ (hGh s).eigenvalues q := by
    intro s hs p q hpq
    rw [(eigProj_eq_of_eq (hGH s hs) (hGh s) (hH s hs) p).2, (eigProj_eq_of_eq (hGH s hs) (hGh s) (hH s hs) q).2]
    exact hsimple s hs p q hpq
  obtain ⟨W, P, P', P'', lam, lam', hWW, hWW', hid, hP', hP'', hlam, hlam'c, hmain⟩ := thm_res_R hG hGh hsimpleG
  refine ⟨W, P, P', P'', lam, lam', hWW, hWW', fun s hs p ↦ ?_, hP', hP'', hlam, hlam'c, ?_⟩
  · obtain ⟨h1, h2⟩ := hid s hs p
    obtain ⟨e1, e2⟩ := eigProj_eq_of_eq (hGH s hs) (hGh s) (hH s hs) p
    exact ⟨h1.trans e1, h2.trans e2⟩
  intro n Λ F Fd hFdef hΛ hΛ0 hF hd L w hlip hw
  obtain ⟨A, hA0, hAd, hsk, hAu, hPA, hαC, hfin'⟩ := hmain n Λ F Fd hFdef hΛ hΛ0 hF hd hlip hw
  refine ⟨A, hA0, hAd, hsk, hAu, hPA, hαC, fun Aα hAα T hwidth δ M x good hosc δt Mt xt goodt hosct U hU ↦ ?_⟩
  have hfin := hfin' Aα hAα T hwidth
  have hTpos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := by positivity
  have hU' : IsEvolution (fun t ↦ G (t / (T + 1 : ℕ))) U 0 (T + 1 : ℕ) := by
    refine isEvolution_congr hU fun t ht ↦ ?_
    exact hGH _ ⟨div_nonneg ht.1 hTpos.le, (div_le_one hTpos).mpr ht.2⟩
  have h := hfin δ M x good hosc δt Mt xt goodt hosct U hU'
  rwa [hGH 1 ⟨zero_le_one, le_rfl⟩, hGH 0 ⟨le_rfl, zero_le_one⟩, unitProduct_congr hGH] at h

/-- **Corollary `rates` of resonance.tex under Assumption (R) exactly as stated** (`H ∈ C²[0, 1]`): as
`thm_res_rates_R`, applied to a `C²` Hermitian extension of `H`. -/
theorem thm_res_rates_R_Icc [NeZero d] {H : ℝ → 𝕄} (hsm : ContDiffOn ℝ 2 H (Icc 0 1))
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hsimple : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ p q, p ≠ q →
      (hH s hs).eigenvalues p ≠ (hH s hs).eigenvalues q) :
    ∃ (W : 𝕄) (P P' P'' : Fin d → ℝ → 𝕄) (lam lam' : ℝ → Fin d → ℝ),
      star W * W = 1 ∧ W * star W = 1 ∧
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ p, W * P p s * star W = eigProj (hH s hs) p ∧
        lam s p = (hH s hs).eigenvalues p) ∧
      (∀ p s, HasDerivAt (P p) (P' p s) s) ∧ (∀ p s, HasDerivAt (P' p) (P'' p s) s) ∧
      (∀ p s, HasDerivAt (fun s ↦ lam s p) (lam' s p) s) ∧
      ∀ (n : Fin d → ℤ) (Λ : ℝ → Fin d → ℝ) (F Fd : ℝ → 𝕄),
        (∀ s, F s = ∑ p, ((lam s p - 2 * π * n p : ℝ) : ℂ) • P p s) →
        (∀ p, ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun s ↦ Λ s p) (lam s p) s) → (∀ p, Λ 0 p = 0) →
        ∀ (hF : ∀ s ∈ Icc (0:ℝ) 1, (F s).IsHermitian),
        (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F (Fd s) (Icc 0 1) s) → ∀ {L w : ℝ},
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖Fd t - Fd s‖ ≤ L * |t - s|) → w < 2 * π →
        (∀ T : ℕ, ∀ j : ℕ, ∀ hj : j ≤ T + 1, ∀ p q,
          |(hF _ (walkCubic_sample hj)).eigenvalues p - (hF _ (walkCubic_sample hj)).eigenvalues q| ≤ w) →
        ∃ A : ℝ → 𝕄, A 0 = 1 ∧ (∀ s ∈ Icc (0:ℝ) 1, star (A s) * A s = 1) ∧
          (∀ s ∈ Icc (0:ℝ) 1, ∀ p, P p s * A s = A s * single p p 1) ∧
          ∀ β : ℝ, β ≤ 1 →
            (∀ p q, p ≠ q → PairCrossings β (fun s ↦ lam s p - lam s q) (fun s ↦ lam' s p - lam' s q)
              (fun s ↦ (star (A s) * katoGen P P' s * A s : 𝕄) p q)) →
            (∀ p q, p ≠ q → PairCrossings β (fun s ↦ (lam s p - 2 * π * n p) - (lam s q - 2 * π * n q))
              (fun s ↦ lam' s p - lam' s q) (fun s ↦ (star (A s) * katoGen P P' s * A s : 𝕄) p q)) →
            ∃ C T0 : ℝ, ∀ T : ℕ, T0 ≤ ((T + 1 : ℕ) : ℝ) →
              ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ H (t / (T + 1 : ℕ))) U 0 (T + 1 : ℕ) →
                ‖evol (H 1) (1 / 2) * (unitProduct H (T + 1)).1 * evol (H 0) (-(1 / 2)) -
                  U ((T + 1 : ℕ) : ℝ)‖ ≤ C * ((T + 1 : ℕ) : ℝ) ^ (-β) := by
  obtain ⟨G, hG, hGh, hGH⟩ := exists_contDiff_two_hermitian_extension hsm hH
  have hsimpleG : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → (hGh s).eigenvalues p ≠ (hGh s).eigenvalues q := by
    intro s hs p q hpq
    rw [(eigProj_eq_of_eq (hGH s hs) (hGh s) (hH s hs) p).2, (eigProj_eq_of_eq (hGH s hs) (hGh s) (hH s hs) q).2]
    exact hsimple s hs p q hpq
  obtain ⟨W, P, P', P'', lam, lam', hWW, hWW', hid, hP', hP'', hlam, hmain⟩ := thm_res_rates_R hG hGh hsimpleG
  refine ⟨W, P, P', P'', lam, lam', hWW, hWW', fun s hs p ↦ ?_, hP', hP'', hlam, ?_⟩
  · obtain ⟨h1, h2⟩ := hid s hs p
    obtain ⟨e1, e2⟩ := eigProj_eq_of_eq (hGH s hs) (hGh s) (hH s hs) p
    exact ⟨h1.trans e1, h2.trans e2⟩
  intro n Λ F Fd hFdef hΛ hΛ0 hF hd L w hlip hw hwidth
  obtain ⟨A, hA0, hAu, hPA, hfin⟩ := hmain n Λ F Fd hFdef hΛ hΛ0 hF hd hlip hw hwidth
  refine ⟨A, hA0, hAu, hPA, fun β hβ hc1 hc2 ↦ ?_⟩
  obtain ⟨C, T0, hC⟩ := hfin β hβ hc1 hc2
  refine ⟨C, T0, fun T hT U hU ↦ ?_⟩
  have hTpos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := by positivity
  have hU' : IsEvolution (fun t ↦ G (t / (T + 1 : ℕ))) U 0 (T + 1 : ℕ) := by
    refine isEvolution_congr hU fun t ht ↦ ?_
    exact hGH _ ⟨div_nonneg ht.1 hTpos.le, (div_le_one hTpos).mpr ht.2⟩
  have h := hC T hT U hU'
  rwa [hGH 1 ⟨zero_le_one, le_rfl⟩, hGH 0 ⟨le_rfl, zero_le_one⟩, unitProduct_congr hGH] at h

end RoundedClocksExt
