/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersResFinal
public import RoundedClocksExt.AllOrdersResRates
public import RoundedClocksExt.AllOrdersSpectralR
public import RoundedClocksExt.AllOrdersDriftAverage

/-!
# Theorem `res` of resonance.tex under Assumption (R) alone

`thm_res` took the spectral projections as data. `spectral_data_R` constructs them from (R) for the family
`W* H(φ(s)) W`, where `φ` is the identity on `[0, 1]` and `W` is unitary. This file moves `thm_res`'s conclusion for
that family back to `H`.

* `evol_conj`, `pieceProduct_conj`, `unitProduct_conj`, `isEvolution_conj`: unitary conjugation.
* `pieceProduct_congr`, `unitProduct_congr`, `isEvolution_congr`: only the values on `[0, 1]` (on `[a, b]`) matter.
* `norm_star_mul_mul_eq`: `‖W* Y W‖ = ‖Y‖`.
* **`thm_res_R`**: Theorem `res` with (R) (`H ∈ C²(ℝ)` Hermitian, simple spectrum on `[0, 1]`) as its only spectral
  hypothesis. The projections `P_p` are the eigenprojections of `H` written in the eigenbasis `W` of `H(0)`
  (`W P_p W* = ψ_pψ_p†` on `[0, 1]`); the fold data are as in `thm_res`, in the same frame.
* **`thm_res_rates_R`**: Corollary `rates` (`thm_res_rates`) under (R) alone, in the same way.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem evol_conj {W : 𝕄} (hWW : star W * W = 1) (hWW' : W * star W = 1) (X : 𝕄) (t : ℝ) :
    evol (star W * X * W) t = star W * evol X t * W := by
  letI : NormedAlgebra ℚ 𝕄 := NormedAlgebra.restrictScalars ℚ ℂ 𝕄
  let u : 𝕄ˣ := ⟨W, star W, hWW', hWW⟩
  have h := NormedSpace.exp_units_conj' u (t • (-I • X))
  unfold evol
  have e : t • (-I • (star W * X * W)) = (↑u⁻¹ : 𝕄) * (t • (-I • X)) * (u : 𝕄) := by
    show _ = star W * _ * W
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  rw [e, h]
  rfl

theorem pieceProduct_conj {W : 𝕄} (hWW : star W * W = 1) (hWW' : W * star W = 1) (τ : ℕ → ℝ)
    (G : ℕ → 𝕄) : ∀ n, pieceProduct τ (fun j ↦ star W * G j * W) n = star W * pieceProduct τ G n * W
  | 0 => by simp only [pieceProduct, Matrix.mul_one, hWW]
  | n + 1 => by
    simp only [pieceProduct]
    rw [pieceProduct_conj hWW hWW' τ G n, evol_conj hWW hWW']
    calc star W * evol (G n) (τ n) * W * (star W * pieceProduct τ G n * W)
        = star W * (evol (G n) (τ n) * (W * star W) * pieceProduct τ G n) * W := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hWW', Matrix.mul_one]

theorem pieceProduct_congr (τ : ℕ → ℝ) {G G' : ℕ → 𝕄} :
    ∀ n, (∀ j < n, G j = G' j) → pieceProduct τ G n = pieceProduct τ G' n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [pieceProduct]
    rw [h n (Nat.lt_succ_self n), pieceProduct_congr τ n fun j hj ↦ h j (Nat.lt_succ_of_lt hj)]

theorem unitProduct_conj {W : 𝕄} (hWW : star W * W = 1) (hWW' : W * star W = 1) (H : ℝ → 𝕄) (T : ℕ) :
    (unitProduct (fun s ↦ star W * H s * W) T).1 = star W * (unitProduct H T).1 * W :=
  pieceProduct_conj hWW hWW' _ (fun j ↦ H (j / T)) T

theorem unitProduct_congr {H H' : ℝ → 𝕄} (h : ∀ s ∈ Icc (0 : ℝ) 1, H s = H' s) (T : ℕ) :
    (unitProduct H T).1 = (unitProduct H' T).1 := by
  refine pieceProduct_congr _ T fun j hj ↦ h _ ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  · rw [div_le_one (by exact_mod_cast hT)]
    exact_mod_cast hj.le

theorem isEvolution_conj {G U : ℝ → 𝕄} {a b : ℝ} {W : 𝕄} (hWW : star W * W = 1) (hWW' : W * star W = 1)
    (hU : IsEvolution G U a b) :
    IsEvolution (fun t ↦ star W * G t * W) (fun t ↦ star W * U t * W) a b := by
  obtain ⟨hc, h0, hu, S, hS, hd⟩ := hU
  refine ⟨(continuousOn_const.mul hc).mul continuousOn_const, ?_, fun t ht ↦ ?_, S, hS, fun t ht hts ↦ ?_⟩
  · simp only [h0, Matrix.mul_one, hWW]
  · rw [StarMul.star_mul, StarMul.star_mul, star_star]
    have e : star W * (star (U t) * W) * (star W * U t * W) =
        star W * (star (U t) * (W * star W) * U t) * W := by simp only [Matrix.mul_assoc]
    rw [e, hWW', Matrix.mul_one, hu t ht, Matrix.mul_one, hWW]
  · refine (((hd t ht hts).const_mul (star W)).mul_const W).congr_deriv ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W (star W), hWW', Matrix.one_mul]

theorem isEvolution_congr {G G' U : ℝ → 𝕄} {a b : ℝ} (hU : IsEvolution G U a b)
    (h : ∀ t ∈ Icc a b, G' t = G t) : IsEvolution G' U a b := by
  obtain ⟨hc, h0, hu, S, hS, hd⟩ := hU
  exact ⟨hc, h0, hu, S, hS, fun t ht hts ↦ by rw [h t ht]; exact hd t ht hts⟩

theorem norm_star_mul_mul_eq {W : 𝕄} (hWW : star W * W = 1) (hWW' : W * star W = 1) (Y : 𝕄) :
    ‖star W * Y * W‖ = ‖Y‖ := by
  refine le_antisymm (norm_star_mul_mul_le hWW) ?_
  have hs : star (star W) * star W = 1 := by rw [star_star]; exact hWW'
  have h := norm_star_mul_mul_le (Y := star W * Y * W) hs
  rwa [star_star, show W * (star W * Y * W) * star W = (W * star W) * Y * (W * star W) by
    simp only [Matrix.mul_assoc], hWW', Matrix.one_mul, Matrix.mul_one] at h

/-- **Theorem `res` of resonance.tex under Assumption (R).** Let `H ∈ C²(ℝ)` be Hermitian with simple spectrum on
`[0, 1]`. There are a unitary `W` and spectral data `P, P', P'', λ, λ'` (the eigenprojections and eigenvalues of `H`
written in the eigenbasis `W` of `H(0)`: `W P_p W* = ψ_pψ_p†` and `λ_p = λ_p(H)` on `[0, 1]`; `P_p' = (P_p)'`,
`P_p'' = (P_p')'`, `λ_p' = (λ_p)'`) such that the conclusion of `thm_res` holds for `H`: for every integer shift `n`, fold
`F = Σ_p (λ_p − 2πn_p) P_p` with `F'` Lipschitz on `[0, 1]` and width `≤ w < 2π` at the samples, and every `T`, there is
the Kato frame `A`, and for all sublevel partitions and every evolution `U` of `H(t/(T+1))`,
`‖V_H(T+1) − U(T+1)‖ ≤ E_w(F)/(T+1) + osc(λ) + osc(λ − 2πn)`. -/
theorem thm_res_R [NeZero d] {H : ℝ → 𝕄} (hH : ContDiff ℝ 2 H) (hHh : ∀ s, (H s).IsHermitian)
    (hsimple : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → (hHh s).eigenvalues p ≠ (hHh s).eigenvalues q) :
    ∃ (W : 𝕄) (P P' P'' : Fin d → ℝ → 𝕄) (lam lam' : ℝ → Fin d → ℝ),
      star W * W = 1 ∧ W * star W = 1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ p, W * P p s * star W = eigProj (hHh s) p ∧
        lam s p = (hHh s).eigenvalues p) ∧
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
  obtain ⟨φ, W, P, P', P'', lam, lam', -, hφid, hWW, hWW', hPh, hPP, hsum, hP', hP'', hP''c, hP0, hdec,
    hlam, hlam'c, hid⟩ := spectral_data_R hH hHh hsimple
  refine ⟨W, P, P', P'', lam, lam', hWW, hWW', hid, hP', hP'', hlam, hlam'c, ?_⟩
  intro n Λ F Fd hFdef hΛ hΛ0 hF hd L w hlip hw
  obtain ⟨A, hA0, hAd, hsk, hAu, hPA, hαC, hmain'⟩ := thm_res (H := fun s ↦ star W * H (φ s) * W) n hPh hPP hsum
    hP' hP'' hP''c hP0 hdec hFdef hlam (fun p ↦ (hlam'c p).continuousOn) hΛ hΛ0 hF hd hlip hw
  refine ⟨A, hA0, hAd, hsk, hAu, hPA, hαC, fun Aα hAα T hwidth δ M x good hosc δt Mt xt goodt hosct U hU ↦ ?_⟩
  have hmain := hmain' Aα hAα T hwidth
  have hTpos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := by positivity
  have hU' : IsEvolution (fun t ↦ star W * H (φ (t / (T + 1 : ℕ))) * W) (fun t ↦ star W * U t * W) 0
      (T + 1 : ℕ) := by
    refine isEvolution_congr (isEvolution_conj hWW hWW' hU) fun t ht ↦ ?_
    have hmem : t / ((T + 1 : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1 hTpos.le, (div_le_one hTpos).mpr ht.2⟩
    show star W * H (φ (t / ((T + 1 : ℕ) : ℝ))) * W = star W * H (t / ((T + 1 : ℕ) : ℝ)) * W
    rw [hφid _ hmem]
  have h := hmain δ M x good hosc δt Mt xt goodt hosct _ hU'
  beta_reduce at h
  have e1 : (unitProduct (fun s ↦ star W * H (φ s) * W) (T + 1)).1 =
      star W * (unitProduct H (T + 1)).1 * W := by
    rw [unitProduct_congr (H' := fun s ↦ star W * H s * W) (fun s hs ↦ by
      show star W * H (φ s) * W = star W * H s * W
      rw [hφid s hs])]
    exact unitProduct_conj hWW hWW' H (T + 1)
  have e2 : ∀ u, evol (star W * H (φ 1) * W) u = star W * evol (H 1) u * W := fun u ↦ by
    rw [hφid 1 ⟨zero_le_one, le_rfl⟩, evol_conj hWW hWW']
  have e0 : ∀ u, evol (star W * H (φ 0) * W) u = star W * evol (H 0) u * W := fun u ↦ by
    rw [hφid 0 ⟨le_rfl, zero_le_one⟩, evol_conj hWW hWW']
  rw [e1, e2, e0] at h
  have e3 : star W * evol (H 1) (1 / 2) * W * (star W * (unitProduct H (T + 1)).1 * W) *
        (star W * evol (H 0) (-(1 / 2)) * W) - star W * U ((T + 1 : ℕ) : ℝ) * W =
      star W * (evol (H 1) (1 / 2) * (unitProduct H (T + 1)).1 * evol (H 0) (-(1 / 2)) -
        U ((T + 1 : ℕ) : ℝ)) * W := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W (star W), hWW', Matrix.one_mul, ← Matrix.mul_assoc W (star W), hWW',
      Matrix.one_mul]
  rw [e3, norm_star_mul_mul_eq hWW hWW'] at h
  exact h

/-- **Corollary `rates` of resonance.tex under Assumption (R).** As `thm_res_R`, for `thm_res_rates`: with the spectral
data constructed from (R), if every pair has the crossing structure `PairCrossings β` for `λ` and for `λ − 2πn`, then
`‖V_H(T+1) − U(T+1)‖ ≤ C (T+1)^{−β}` for large `T`. -/
theorem thm_res_rates_R [NeZero d] {H : ℝ → 𝕄} (hH : ContDiff ℝ 2 H) (hHh : ∀ s, (H s).IsHermitian)
    (hsimple : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → (hHh s).eigenvalues p ≠ (hHh s).eigenvalues q) :
    ∃ (W : 𝕄) (P P' P'' : Fin d → ℝ → 𝕄) (lam lam' : ℝ → Fin d → ℝ),
      star W * W = 1 ∧ W * star W = 1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ p, W * P p s * star W = eigProj (hHh s) p ∧
        lam s p = (hHh s).eigenvalues p) ∧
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
  obtain ⟨φ, W, P, P', P'', lam, lam', -, hφid, hWW, hWW', hPh, hPP, hsum, hP', hP'', hP''c, hP0, hdec,
    hlam, hlam'c, hid⟩ := spectral_data_R hH hHh hsimple
  refine ⟨W, P, P', P'', lam, lam', hWW, hWW', hid, hP', hP'', hlam, ?_⟩
  intro n Λ F Fd hFdef hΛ hΛ0 hF hd L w hlip hw hwidth
  obtain ⟨A, hA0, hAu, hPA, hmain⟩ := thm_res_rates (H := fun s ↦ star W * H (φ s) * W) n hPh hPP hsum
    hP' hP'' hP''c hP0 hdec hFdef hlam (fun p ↦ (hlam'c p).continuousOn) hΛ hΛ0 hF hd hlip hw hwidth
  refine ⟨A, hA0, hAu, hPA, fun β hβ hc1 hc2 ↦ ?_⟩
  obtain ⟨C, T0, hC⟩ := hmain β hβ hc1 hc2
  refine ⟨C, T0, fun T hT U hU ↦ ?_⟩
  have hTpos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := by positivity
  have hU' : IsEvolution (fun t ↦ star W * H (φ (t / (T + 1 : ℕ))) * W) (fun t ↦ star W * U t * W) 0
      (T + 1 : ℕ) := by
    refine isEvolution_congr (isEvolution_conj hWW hWW' hU) fun t ht ↦ ?_
    have hmem : t / ((T + 1 : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1 hTpos.le, (div_le_one hTpos).mpr ht.2⟩
    show star W * H (φ (t / ((T + 1 : ℕ) : ℝ))) * W = star W * H (t / ((T + 1 : ℕ) : ℝ)) * W
    rw [hφid _ hmem]
  have h := hC T hT _ hU'
  beta_reduce at h
  have e1 : (unitProduct (fun s ↦ star W * H (φ s) * W) (T + 1)).1 =
      star W * (unitProduct H (T + 1)).1 * W := by
    rw [unitProduct_congr (H' := fun s ↦ star W * H s * W) (fun s hs ↦ by
      show star W * H (φ s) * W = star W * H s * W
      rw [hφid s hs])]
    exact unitProduct_conj hWW hWW' H (T + 1)
  have e2 : ∀ u, evol (star W * H (φ 1) * W) u = star W * evol (H 1) u * W := fun u ↦ by
    rw [hφid 1 ⟨zero_le_one, le_rfl⟩, evol_conj hWW hWW']
  have e0 : ∀ u, evol (star W * H (φ 0) * W) u = star W * evol (H 0) u * W := fun u ↦ by
    rw [hφid 0 ⟨le_rfl, zero_le_one⟩, evol_conj hWW hWW']
  rw [e1, e2, e0] at h
  have e3 : star W * evol (H 1) (1 / 2) * W * (star W * (unitProduct H (T + 1)).1 * W) *
        (star W * evol (H 0) (-(1 / 2)) * W) - star W * U ((T + 1 : ℕ) : ℝ) * W =
      star W * (evol (H 1) (1 / 2) * (unitProduct H (T + 1)).1 * evol (H 0) (-(1 / 2)) -
        U ((T + 1 : ℕ) : ℝ)) * W := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W (star W), hWW', Matrix.one_mul, ← Matrix.mul_assoc W (star W), hWW',
      Matrix.one_mul]
  rw [e3, norm_star_mul_mul_eq hWW hWW'] at h
  exact h

end RoundedClocksExt
