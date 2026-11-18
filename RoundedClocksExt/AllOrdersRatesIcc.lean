/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersExtend

/-!
# Corollary `rates` from within-interval regularity (resonance.tex)

`PairCrossings` (AllOrdersResRates.lean) asks for a chain `D₀ = f, D₁ = f', D_j' = D_{j+1}` of functions with derivatives
on all of `ℝ`. Corollary `rates` assumes only `H ∈ C^{max(2,ν)}[0, 1]` and zeros of finite order `ν` of the folded gaps
(derivatives of order `< ν` vanish, that of order `ν` does not). This file derives the chain from those assumptions.

* `exists_contDiff_extension`: a `C^n` function on `[0, 1]` extends to a `C^n` function on `ℝ` (induction on `n`:
  extend `f'` and integrate). `exists_contDiff_hermitian_extension`: the Hermitian version.
* `PairZeros N β f α`: the crossing hypothesis of Corollary `rates` stated with within-`[0, 1]` derivatives of `f`
  (orders `ν_k ≤ N`), with no derivative chain.
* `pairCrossings_of_zeros`: `f ∈ C^N[0, 1]` and `PairZeros N β f α` give `PairCrossings β f f' α` (`f'` the derivative
  of `f` within `[0, 1]`); the chain is the iterated derivatives of a `C^N` extension.
* `contDiffOn_eigenvalue_Icc`: for `H ∈ C^N[0, 1]` Hermitian with simple spectrum on `[0, 1]`, each eigenvalue is
  `C^N` on `[0, 1]`.
* **`thm_res_rates_R_order`**: Corollary `rates` as stated: (R) with `H ∈ C^N[0, 1]`, `N ≥ 2`, and every pair gap of
  `λ` and of `λ̃` either zero-free or with finitely many zeros of finite order `ν ≤ N` (anywhere in `[0, 1]`, end points
  included).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **A `C^n` function on `[0, 1]` extends to a `C^n` function on `ℝ`.** -/
theorem exists_contDiff_extension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (n : ℕ) {f : ℝ → E} (hf : ContDiffOn ℝ n f (Icc 0 1)) :
    ∃ g : ℝ → E, ContDiff ℝ n g ∧ ∀ s ∈ Icc (0 : ℝ) 1, g s = f s := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  induction n generalizing f with
  | zero =>
    refine ⟨fun u ↦ f (projIcc (0 : ℝ) 1 zero_le_one u), ?_, fun s hs ↦ by simp only [projIcc_of_mem _ hs]⟩
    rw [Nat.cast_zero, contDiff_zero]
    exact hf.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun u ↦ (projIcc (0 : ℝ) 1 zero_le_one u).2)
  | succ n ih =>
    have hf1 : ContDiffOn ℝ n (derivWithin f (Icc 0 1)) (Icc 0 1) :=
      hf.derivWithin hD (by push_cast; exact le_rfl)
    obtain ⟨h, hh, hhf⟩ := ih hf1
    have hc : Continuous h := hh.continuous
    obtain ⟨g, hgdef⟩ : ∃ g : ℝ → E, g = fun s ↦ f 0 + ∫ u in (0 : ℝ)..s, h u := ⟨_, rfl⟩
    have hg : ∀ s, HasDerivAt g (h s) s := fun s ↦ by
      rw [hgdef]
      exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
        (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add _
    refine ⟨g, ?_, ?_⟩
    · rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun s ↦ (hg s).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
      rwa [show deriv g = h from funext fun s ↦ (hg s).deriv]
    · have hgc : Continuous g := continuous_iff_continuousAt.mpr fun s ↦ (hg s).continuousAt
      have hφ : ∀ x ∈ Icc (0 : ℝ) 1, f x - g x = f 0 - g 0 := by
        refine constant_of_has_deriv_right_zero (hf.continuousOn.sub hgc.continuousOn) fun x hx ↦ ?_
        have hxI : x ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hx
        have h1 : HasDerivWithinAt f (derivWithin f (Icc 0 1) x) (Icc 0 1) x :=
          ((hf.differentiableOn (by simp)) x hxI).hasDerivWithinAt
        have h2 := h1.sub (hg x).hasDerivWithinAt
        rw [← hhf x hxI, sub_self] at h2
        exact h2.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx)
      intro s hs
      have h0 : g 0 = f 0 := by rw [hgdef]; simp
      have := hφ s hs
      rw [h0, sub_self] at this
      exact (sub_eq_zero.mp this).symm

/-- A `C^n` Hermitian family on `[0, 1]` extends to a `C^n` family on `ℝ` that is Hermitian everywhere. -/
theorem exists_contDiff_hermitian_extension (n : ℕ) {H : ℝ → 𝕄} (hsm : ContDiffOn ℝ n H (Icc 0 1))
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) :
    ∃ G : ℝ → 𝕄, ContDiff ℝ n G ∧ (∀ s, (G s).IsHermitian) ∧ ∀ s ∈ Icc (0 : ℝ) 1, G s = H s := by
  obtain ⟨g, hg, hgH⟩ := exists_contDiff_extension n hsm
  refine ⟨fun s ↦ (1 / 2 : ℝ) • (g s + star (g s)), ?_, fun s ↦ ?_, fun s hs ↦ ?_⟩
  · exact (contDiff_const (c := (1 / 2 : ℝ))).smul (hg.add ((starL' ℝ : 𝕄 ≃L[ℝ] 𝕄).contDiff.comp hg))
  · show star ((1 / 2 : ℝ) • (g s + star (g s))) = (1 / 2 : ℝ) • (g s + star (g s))
    rw [star_smul, star_add, star_star, star_trivial, add_comm]
  · show (1 / 2 : ℝ) • (g s + star (g s)) = H s
    have hs' : star (H s) = H s := (hH s hs).eq
    rw [hgH s hs, hs', ← two_smul ℝ (H s), smul_smul]
    norm_num

/-- **The crossing hypothesis of Corollary `rates`, with derivatives within `[0, 1]`**: either `f` never vanishes on
`[0, 1]`, or `0 = x₀ < ⋯ < x_m = 1` and each piece `[x_k, x_{k+1}]` holds exactly one zero `s₀(k)` of `f` (interior or
an end point), of order `ν_k ≤ N` (`f^{(j)}(s₀(k)) = 0` for `j < ν_k`, `f^{(ν_k)}(s₀(k)) ≠ 0`, derivatives within
`[0, 1]`), with `‖α‖ ≤ K_k|s - s₀(k)|^{r_k}` near it in `[0, 1]` and `β ≤ (r_k+1)/(ν_k+r_k+1)`. -/
def PairZeros (N : ℕ) (β : ℝ) (f : ℝ → ℝ) (α : ℝ → ℂ) : Prop :=
  (∀ s ∈ Icc (0:ℝ) 1, f s ≠ 0) ∨
    ∃ (m : ℕ) (x s0 r K ρ' : ℕ → ℝ) (ν : ℕ → ℕ),
      x 0 = 0 ∧ x m = 1 ∧ (∀ k < m, x k < x (k + 1)) ∧ (∀ k < m, 1 ≤ ν k ∧ ν k ≤ N) ∧
      (∀ k < m, ∀ j < ν k, iteratedDerivWithin j f (Icc 0 1) (s0 k) = 0) ∧
      (∀ k < m, iteratedDerivWithin (ν k) f (Icc 0 1) (s0 k) ≠ 0) ∧
      (∀ k < m, s0 k ∈ Icc (x k) (x (k + 1))) ∧
      (∀ k < m, ∀ s ∈ Icc (x k) (x (k + 1)), f s = 0 → s = s0 k) ∧
      (∀ k < m, 0 ≤ r k) ∧ (∀ k < m, 0 ≤ K k) ∧ (∀ k < m, 0 < ρ' k) ∧
      (∀ k < m, ∀ s ∈ Icc (s0 k - ρ' k) (s0 k + ρ' k), s ∈ Icc (0:ℝ) 1 → ‖α s‖ ≤ K k * |s - s0 k| ^ r k) ∧
      (∀ k < m, β ≤ (r k + 1) / ((ν k : ℝ) + r k + 1))

/-- **From within-interval regularity to the derivative chain**: `f ∈ C^N[0, 1]` and `PairZeros N β f α` give
`PairCrossings β f f' α` for `f'` the derivative of `f` within `[0, 1]`. -/
theorem pairCrossings_of_zeros {N : ℕ} {β : ℝ} {f f' : ℝ → ℝ} {α : ℝ → ℂ}
    (hfN : ContDiffOn ℝ N f (Icc 0 1)) (hf' : ∀ s ∈ Icc (0:ℝ) 1, f' s = derivWithin f (Icc 0 1) s)
    (h : PairZeros N β f α) : PairCrossings β f f' α := by
  rcases h with h | ⟨m, x, s0, r, K, ρ', ν, hx0, hxm, hx, hν, hz, hnz, hs0, honly, hr, hK, hρ', hαK, hβ⟩
  · exact Or.inl h
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  -- `m ≥ 1`, hence `N ≥ 1`
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, hx0] at hxm; norm_num at hxm
    · exact h0
  have hN1 : 1 ≤ N := (hν 0 hm).1.trans (hν 0 hm).2
  -- the pieces lie in `[0, 1]`
  have hmono : ∀ j k, k + j ≤ m → x k ≤ x (k + j) := by
    intro j
    induction j with
    | zero => intro k _; rfl
    | succ j ih => intro k hk; exact (ih k (by omega)).trans (hx (k + j) (by omega)).le
  have hsub : ∀ k < m, Icc (x k) (x (k + 1)) ⊆ Icc 0 1 := by
    intro k hk s hs
    refine ⟨?_, ?_⟩
    · have := hmono k 0 (by omega); rw [hx0, zero_add] at this; linarith [hs.1]
    · have := hmono (m - (k + 1)) (k + 1) (by omega)
      rw [show k + 1 + (m - (k + 1)) = m by omega, hxm] at this; linarith [hs.2]
  obtain ⟨g, hg, hgf⟩ := exists_contDiff_extension N hfN
  have hgfE : EqOn g f (Icc 0 1) := fun s hs ↦ hgf s hs
  have hiter : ∀ j ≤ N, ∀ s ∈ Icc (0:ℝ) 1, iteratedDeriv j g s = iteratedDerivWithin j f (Icc 0 1) s := by
    intro j hj s hs
    rw [← iteratedDerivWithin_eq_iteratedDeriv hD ((hg.of_le (by exact_mod_cast hj)).contDiffAt) hs]
    exact iteratedDerivWithin_congr hgfE hs
  refine Or.inr ⟨m, x, s0, r, K, ρ', ν, fun j ↦ iteratedDeriv j g, fun s hs ↦ by simp [hgf s hs],
    fun s hs ↦ ?_, hx0, hxm, hx, fun k hk ↦ (hν k hk).1, fun k hk j hj s ↦ ?_, fun k hk ↦ ?_,
    fun k hk j hj ↦ ?_, fun k hk ↦ ?_, hs0, fun k hk s hs h0 ↦ honly k hk s hs ?_, hr, hK, hρ', hαK, hβ⟩
  · rw [hf' s hs, ← iteratedDerivWithin_one, ← hiter 1 hN1 s hs]
  · have hjN : (j : WithTop ℕ∞) < N := by exact_mod_cast (show j < N by have := (hν k hk).2; omega)
    have h := ((hg.differentiable_iteratedDeriv j hjN) s).hasDerivAt
    rwa [← iteratedDeriv_succ] at h
  · exact (hg.continuous_iteratedDeriv (ν k) (by exact_mod_cast (hν k hk).2)).continuousAt
  · show iteratedDeriv j g (s0 k) = 0
    rw [hiter j (by have := (hν k hk).2; omega) _ (hsub k hk (hs0 k hk))]
    exact hz k hk j hj
  · show iteratedDeriv (ν k) g (s0 k) ≠ 0
    rw [hiter (ν k) (hν k hk).2 _ (hsub k hk (hs0 k hk))]
    exact hnz k hk
  · simpa [hgf s (hsub k hk hs)] using h0

/-- For `H ∈ C^N[0, 1]` Hermitian with simple spectrum on `[0, 1]`, the eigenvalues of a `C^N` Hermitian extension are
`C^N` on `[0, 1]` (and are those of `H` there). -/
theorem contDiffOn_eigenvalue_Icc {N : ℕ} {G : ℝ → 𝕄} (hG : ContDiff ℝ N G) (hGh : ∀ s, (G s).IsHermitian)
    (hsimple : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → (hGh s).eigenvalues p ≠ (hGh s).eigenvalues q) (i : Fin d) :
    ContDiffOn ℝ N (fun s ↦ (hGh s).eigenvalues i) (Icc 0 1) :=
  fun s hs ↦ (contDiffAt_eigenvalue hG hGh (hsimple s hs) i).contDiffWithinAt

/-- **Corollary `rates` of resonance.tex as stated**: Assumption (R) with `H ∈ C^N[0, 1]`, `N ≥ 2` (the .tex's
`H ∈ C^{max(2,ν)}`), and each pair gap of `λ` and of the folded `λ̃ = λ - 2πn` either zero-free on `[0, 1]` or with
finitely many zeros of finite order `ν ≤ N` (derivatives within `[0, 1]`; zeros at `0` or `1` allowed) and coupling
`O(|s - s₀|^r)` in Kato's frame (`PairZeros`). Then `‖V_H(T+1) - U_H(T+1)‖ ≤ C (T+1)^{-β}` for
`β ≤ min(1, min (r+1)/(ν+r+1))` and all large `T`. The data `W, P, λ, A` are those of `thm_res_rates_R_Icc`; the
derivative chains of `PairCrossings` are derived (`pairCrossings_of_zeros`, `contDiffOn_eigenvalue_Icc`). -/
theorem thm_res_rates_R_order [NeZero d] {N : ℕ} (hN : 2 ≤ N) {H : ℝ → 𝕄} (hsm : ContDiffOn ℝ N H (Icc 0 1))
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
            (∀ p q, p ≠ q → PairZeros N β (fun s ↦ lam s p - lam s q)
              (fun s ↦ (star (A s) * katoGen P P' s * A s : 𝕄) p q)) →
            (∀ p q, p ≠ q → PairZeros N β (fun s ↦ (lam s p - 2 * π * n p) - (lam s q - 2 * π * n q))
              (fun s ↦ (star (A s) * katoGen P P' s * A s : 𝕄) p q)) →
            ∃ C T0 : ℝ, ∀ T : ℕ, T0 ≤ ((T + 1 : ℕ) : ℝ) →
              ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ H (t / (T + 1 : ℕ))) U 0 (T + 1 : ℕ) →
                ‖evol (H 1) (1 / 2) * (unitProduct H (T + 1)).1 * evol (H 0) (-(1 / 2)) -
                  U ((T + 1 : ℕ) : ℝ)‖ ≤ C * ((T + 1 : ℕ) : ℝ) ^ (-β) := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hsm2 : ContDiffOn ℝ 2 H (Icc 0 1) := hsm.of_le (by exact_mod_cast hN)
  obtain ⟨W, P, P', P'', lam, lam', hWW, hWW', hid, hP', hP'', hlam, hmain⟩ :=
    thm_res_rates_R_Icc hsm2 hH hsimple
  -- the eigenvalues are `C^N` on `[0, 1]`
  obtain ⟨G, hG, hGh, hGH⟩ := exists_contDiff_hermitian_extension N hsm hH
  have heig : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p, (hGh s).eigenvalues p = (hH s hs).eigenvalues p :=
    fun s hs p ↦ (eigProj_eq_of_eq (hGH s hs) (hGh s) (hH s hs) p).2
  have hsimpleG : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → (hGh s).eigenvalues p ≠ (hGh s).eigenvalues q := by
    intro s hs p q hpq
    rw [heig s hs p, heig s hs q]
    exact hsimple s hs p q hpq
  have hlamN : ∀ p, ContDiffOn ℝ N (fun s ↦ lam s p) (Icc 0 1) := fun p ↦
    (contDiffOn_eigenvalue_Icc hG hGh hsimpleG p).congr fun s hs ↦ by rw [(hid s hs p).2, heig s hs p]
  refine ⟨W, P, P', P'', lam, lam', hWW, hWW', hid, hP', hP'', hlam, ?_⟩
  intro n Λ F Fd hFdef hΛ hΛ0 hF hd L w hlip hw hwidth
  obtain ⟨A, hA0, hAu, hPA, hfin⟩ := hmain n Λ F Fd hFdef hΛ hΛ0 hF hd hlip hw hwidth
  refine ⟨A, hA0, hAu, hPA, fun β hβ hc1 hc2 ↦ hfin β hβ (fun p q hpq ↦ ?_) (fun p q hpq ↦ ?_)⟩
  · refine pairCrossings_of_zeros ((hlamN p).sub (hlamN q)) (fun s hs ↦ ?_) (hc1 p q hpq)
    exact (((hlam p s).sub (hlam q s)).hasDerivWithinAt.derivWithin (hD s hs)).symm
  · refine pairCrossings_of_zeros (((hlamN p).sub contDiffOn_const).sub ((hlamN q).sub contDiffOn_const))
      (fun s hs ↦ ?_) (hc2 p q hpq)
    exact ((((hlam p s).sub_const (2 * π * n p)).sub ((hlam q s).sub_const (2 * π * n q))).hasDerivWithinAt.derivWithin
      (hD s hs)).symm

end RoundedClocksExt
