/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersSamples

/-!
# Sample locations with durations are a time reparametrization (samples.tex, Proposition `reparam`)

Let `φ` be an increasing `C^1` bijection of `[0, 1]` (`φ(0) = 0`, `φ(1) = 1`, strictly monotone, with
derivative `φ'` within `[0, 1]`), and `H_φ(s) = φ'(s) H(φ(s))`.

* `reparam_clock` — the clock with nodes `φ(j/T)`, durations `φ'(j/T)` and end factors
  `e^{-iφ'(0)H(0)/2}`, `e^{-iφ'(1)H(1)/2}` is the rounded clock of `H_φ` (the library's
  `unitProduct`, with the half-step end phases as in Theorem `all`).
* `isEvolution_reparam` — `t ↦ U(Tφ(t/T))` is an evolution of `H_φ(t/T)` on `[0, T]` whenever `U` is
  one of `H(t/T)` (library `IsEvolution`, countable exceptional set), and it ends at `U(T)`.
* `abs_eigenvalues_sub_le_norm_adL` — `|λ_p - λ_q| ≤ ‖ad_A‖` for Hermitian `A`;
  `reparam_width` — every `H_φ(s)` has eigenvalue differences at most `w · max φ'`.
* `contDiffOn_reparam`, `reparam_thm_all_hyps` — for `φ ∈ C^{K+2}` and `H ∈ C^{K+1}`, `H_φ ∈ C^{K+1}`,
  Hermitian, of width `≤ L w`: the hypotheses of Theorem `all` (`thm_all_complete_general`) hold for
  `H_φ` verbatim.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `e^{-iu(cG)} = e^{-i(cu)G}`. -/
theorem evol_real_smul (c : ℝ) (G : 𝕄) (u : ℝ) : evol (c • G) u = evol G (c * u) := by
  unfold evol
  congr 1
  rw [smul_comm (-I) c G, smul_smul, mul_comm u c]

/-- **Proposition `reparam`, the clock:** the clock with nodes `φ(j/T)`, durations `φ'(j/T)` and end
factors `e^{-iφ'(0)H(0)/2}`, `e^{-iφ'(1)H(1)/2}` is the rounded clock
`e^{-iH_φ(1)/2} e^{-iH_φ((T-1)/T)} ⋯ e^{-iH_φ(1/T)} e^{-iH_φ(0)/2}` of `H_φ = φ' · H ∘ φ`
(`T + 1` steps). -/
theorem reparam_clock (H : ℝ → 𝕄) (φ φ' : ℝ → ℝ) (h0 : φ 0 = 0) (h1 : φ 1 = 1) (T : ℕ) :
    evol (φ' 1 • H (φ 1)) (1 / 2) * (unitProduct (fun s ↦ φ' s • H (φ s)) (T + 1)).1 *
        evol (φ' 0 • H (φ 0)) (-(1 / 2)) =
      evol (H 1) (φ' 1 / 2) *
        orderedProd T (fun j : Fin T ↦ evol (H (φ ((((j : ℕ) + 1 : ℕ) : ℝ) / (T + 1 : ℕ))))
          (φ' ((((j : ℕ) + 1 : ℕ) : ℝ) / (T + 1 : ℕ)))) *
        evol (H 0) (φ' 0 / 2) := by
  have e1 : evol (H 0) (φ' 0) * evol (H 0) (φ' 0 * -(1 / 2)) = evol (H 0) (φ' 0 / 2) := by
    rw [← evol_add]; congr 1; ring
  have e2 : φ' 1 * (1 / 2) = φ' 1 / 2 := by ring
  rw [unitProduct_eq_orderedProd]
  simp only [evol_real_smul, h0, h1, mul_one]
  simp only [mul_assoc]
  rw [e1, e2]

/-- **Proposition `reparam`, the evolution:** if `U` is an evolution of `H(t/T)` on `[0, T]`, then
`t ↦ U(Tφ(t/T))` is an evolution of `H_φ(t/T) = φ'(t/T) H(φ(t/T))` on `[0, T]`. -/
theorem isEvolution_reparam {H : ℝ → 𝕄} {φ φ' : ℝ → ℝ}
    (hφ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' s) (Icc 0 1) s)
    (hmono : StrictMonoOn φ (Icc 0 1)) (h0 : φ 0 = 0) (h1 : φ 1 = 1) {T : ℝ} (hT : 0 < T)
    {U : ℝ → 𝕄} (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T) :
    IsEvolution (fun t ↦ φ' (t / T) • H (φ (t / T))) (fun t ↦ U (T * φ (t / T))) 0 T := by
  have hmaps01 : MapsTo φ (Icc (0 : ℝ) 1) (Icc 0 1) := fun x hx ↦ by
    have a := hmono.monotoneOn ⟨le_refl (0 : ℝ), zero_le_one⟩ hx hx.1
    have b := hmono.monotoneOn hx ⟨zero_le_one, le_refl (1 : ℝ)⟩ hx.2
    rw [h0] at a; rw [h1] at b
    exact ⟨a, b⟩
  have hdiv : MapsTo (fun t ↦ t / T) (Icc (0 : ℝ) T) (Icc 0 1) := fun t ht ↦
    ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩
  set g : ℝ → ℝ := fun t ↦ T * φ (t / T) with hgdef
  have hg : MapsTo g (Icc (0 : ℝ) T) (Icc 0 T) := fun t ht ↦ by
    have h := hmaps01 (hdiv ht)
    exact ⟨mul_nonneg hT.le h.1, by have := mul_le_mul_of_nonneg_left h.2 hT.le; simpa using this⟩
  have hφc : ContinuousOn φ (Icc (0 : ℝ) 1) := fun s hs ↦ (hφ s hs).continuousWithinAt
  have hgc : ContinuousOn g (Icc (0 : ℝ) T) :=
    continuousOn_const.mul (hφc.comp (continuous_id.div_const T).continuousOn hdiv)
  have hg' : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt g (φ' (t / T)) (Icc 0 T) t := by
    intro t ht
    have h := ((hφ (t / T) (hdiv ht)).comp t ((hasDerivWithinAt_id t (Icc 0 T)).div_const T)
      hdiv).const_mul T
    convert h using 1
    field_simp
  have hgmono : StrictMonoOn g (Icc (0 : ℝ) T) := fun a ha b hb hab ↦
    mul_lt_mul_of_pos_left (hmono (hdiv ha) (hdiv hb) (div_lt_div_of_pos_right hab hT)) hT
  refine ⟨hU.1.comp hgc hg, ?_, fun t ht ↦ hU.2.2.1 (g t) (hg ht), ?_⟩
  · show U (T * φ (0 / T)) = 1
    rw [zero_div, h0, mul_zero]
    exact hU.2.1
  · obtain ⟨S, hS, hder⟩ := hU.2.2.2
    refine ⟨{t | t ∈ Icc (0 : ℝ) T ∧ g t ∈ S}, ?_, ?_⟩
    · exact MapsTo.countable_of_injOn (f := g) (fun t ht ↦ ht.2)
        (hgmono.injOn.mono fun t ht ↦ ht.1) hS
    · intro t ht hnot
      have hgt : g t ∉ S := fun h ↦ hnot ⟨ht, h⟩
      have hU' := hder (g t) (hg ht) hgt
      have h := hU'.scomp t (hg' t ht) hg
      have hgT : g t / T = φ (t / T) := by simp only [hgdef]; field_simp
      convert h using 1
      simp only [hgT]
      rw [smul_mul_assoc, smul_comm]

/-- The reparametrized evolution ends at `U(T)`. -/
theorem reparam_end {φ : ℝ → ℝ} (h1 : φ 1 = 1) {T : ℝ} (hT : 0 < T) (U : ℝ → 𝕄) :
    U (T * φ (T / T)) = U T := by
  rw [div_self hT.ne', h1, mul_one]

/-! ## The width of `H_φ` -/

/-- `|λ_p - λ_q| ≤ ‖ad_A‖` for a Hermitian matrix `A` (`ad_A` maps the eigen-matrix unit
`U e_p e_q^† U^†` to `(λ_p - λ_q)` times itself). -/
theorem abs_eigenvalues_sub_le_norm_adL {A : 𝕄} (hA : A.IsHermitian) (p q : Fin d) :
    |hA.eigenvalues p - hA.eigenvalues q| ≤ ‖adL A‖ := by
  set U : 𝕄 := (hA.eigenvectorUnitary : 𝕄)
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hc : ∀ M : 𝕄, star U * (U * M) = M := fun M ↦ by rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
  set X : 𝕄 := U * single p q 1 * star U
  have hX : (Killing.Resolution.ofHermitian hA).P p * X * (Killing.Resolution.ofHermitian hA).P q = X := by
    simp only [X, Killing.Resolution.ofHermitian_P, U, Matrix.mul_assoc, hc]
    simp [← Matrix.mul_assoc]
  have hX0 : X ≠ 0 := fun h0 ↦ by
    have h1 : star U * X * U = single p q 1 := by simp only [X, Matrix.mul_assoc, hc, hUU, Matrix.mul_one]
    simpa [h0] using congrFun₂ h1 p q
  have hAX : adL A X = ((hA.eigenvalues p - hA.eigenvalues q : ℝ) : ℂ) • X := by
    have := (Killing.Resolution.ofHermitian hA).ad_block X p q
    rwa [Killing.Resolution.ofHermitian_H, hX] at this
  have hle := (adL A).le_opNorm X
  rw [hAX, norm_smul, Complex.norm_real, Real.norm_eq_abs] at hle
  exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hX0)

theorem norm_adL_real_smul_le (c : ℝ) (X : 𝕄) : ‖adL (c • X)‖ ≤ |c| * ‖adL X‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (abs_nonneg c) (ContinuousLinearMap.opNorm_nonneg _)) fun E ↦ ?_
  have h : adL (c • X) E = (c : ℂ) • adL X E := by
    rw [adL_apply, adL_apply, RCLike.real_smul_eq_coe_smul (K := ℂ) c X,
      smul_mul_assoc, mul_smul_comm, ← smul_sub]
    rfl
  rw [h, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((adL X).le_opNorm E) (abs_nonneg c)

/-- **Proposition `reparam`, the width:** if `0 ≤ φ' ≤ L` and every `H(s)` has eigenvalue differences
at most `w`, every `H_φ(s)` has eigenvalue differences at most `L w`. -/
theorem reparam_width [NeZero d] {H : ℝ → 𝕄} (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    {w : ℝ} (hw0 : 0 ≤ w)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    {φ φ' : ℝ → ℝ} (hmaps : MapsTo φ (Icc (0 : ℝ) 1) (Icc 0 1)) {L : ℝ}
    (hφ' : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ φ' s ∧ φ' s ≤ L)
    (hHφ : ∀ s ∈ Icc (0 : ℝ) 1, (φ' s • H (φ s)).IsHermitian) :
    ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q,
      |(hHφ s hs).eigenvalues p - (hHφ s hs).eigenvalues q| ≤ L * w := by
  intro s hs p q
  have hφs := hmaps hs
  refine (abs_eigenvalues_sub_le_norm_adL (hHφ s hs) p q).trans ?_
  refine (norm_adL_real_smul_le _ _).trans ?_
  rw [abs_of_nonneg (hφ' s hs).1]
  exact mul_le_mul (hφ' s hs).2 (norm_adL_le_of_eigenvalues (hH _ hφs) hw0 (hwidth _ hφs))
    (ContinuousLinearMap.opNorm_nonneg _) ((hφ' s hs).1.trans (hφ' s hs).2)

/-- **Proposition `reparam`, regularity:** `φ ∈ C^{K+2}`, `H ∈ C^{K+1}` ⇒ `H_φ = φ' · H ∘ φ ∈ C^{K+1}`. -/
theorem contDiffOn_reparam {H : ℝ → 𝕄} {φ : ℝ → ℝ} {K : ℕ}
    (hH : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1))
    (hφ : ContDiffOn ℝ ((K + 2 : ℕ) : WithTop ℕ∞) φ (Icc 0 1))
    (hmaps : MapsTo φ (Icc (0 : ℝ) 1) (Icc 0 1)) :
    ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞)
      (fun s ↦ derivWithin φ (Icc 0 1) s • H (φ s)) (Icc 0 1) := by
  have h1 : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) (derivWithin φ (Icc 0 1)) (Icc 0 1) :=
    hφ.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by push_cast; exact le_of_eq (by ring))
  have h2 : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) (fun s ↦ H (φ s)) (Icc 0 1) :=
    hH.comp (hφ.of_le (by exact_mod_cast (show K + 1 ≤ K + 2 by omega))) hmaps
  exact h1.smul h2

/-- **Proposition `reparam`, "Theorem `all` applies verbatim":** for `φ ∈ C^{K+2}` an increasing
bijection of `[0, 1]` with `0 ≤ φ' ≤ L` and `H ∈ C^{K+1}` Hermitian of width `w`, the family `H_φ` is
`C^{K+1}`, Hermitian, of width `≤ L w`; with `L w < 2π` these are exactly the hypotheses of
`thm_all_complete_general` for `H_φ`, whose rounded clock is the reparametrized clock
(`reparam_clock`) and whose evolution is `t ↦ U(Tφ(t/T))` (`isEvolution_reparam`). -/
theorem reparam_thm_all_hyps [NeZero d] {H : ℝ → 𝕄} (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    {w : ℝ} (hw0 : 0 ≤ w)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    {K : ℕ} (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1)) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ ((K + 2 : ℕ) : WithTop ℕ∞) φ (Icc 0 1)) (hmono : StrictMonoOn φ (Icc 0 1))
    (h0 : φ 0 = 0) (h1 : φ 1 = 1) {L : ℝ} (hL : ∀ s ∈ Icc (0 : ℝ) 1, derivWithin φ (Icc 0 1) s ≤ L) :
    ∃ hHφ : ∀ s ∈ Icc (0 : ℝ) 1, (derivWithin φ (Icc 0 1) s • H (φ s)).IsHermitian,
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q,
        |(hHφ s hs).eigenvalues p - (hHφ s hs).eigenvalues q| ≤ L * w) ∧
      ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞)
        (fun s ↦ derivWithin φ (Icc 0 1) s • H (φ s)) (Icc 0 1) := by
  have hmaps : MapsTo φ (Icc (0 : ℝ) 1) (Icc 0 1) := fun x hx ↦ by
    have a := hmono.monotoneOn ⟨le_refl (0 : ℝ), zero_le_one⟩ hx hx.1
    have b := hmono.monotoneOn hx ⟨zero_le_one, le_refl (1 : ℝ)⟩ hx.2
    rw [h0] at a; rw [h1] at b
    exact ⟨a, b⟩
  have hHφ : ∀ s ∈ Icc (0 : ℝ) 1, (derivWithin φ (Icc 0 1) s • H (φ s)).IsHermitian :=
    fun s hs ↦ isHermitian_real_smul' _ (hH _ (hmaps hs))
  -- `φ' ≥ 0` for an increasing function
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ derivWithin φ (Icc 0 1) s := by
    intro s hs
    have hd : DifferentiableWithinAt ℝ φ (Icc 0 1) s :=
      (hφ.differentiableOn (by simp)) s hs
    exact hmono.monotoneOn.derivWithin_nonneg
  exact ⟨hHφ, reparam_width hH hw0 hwidth hmaps (fun s hs ↦ ⟨hpos s hs, hL s hs⟩) hHφ,
    contDiffOn_reparam hsm hφ hmaps⟩

end RoundedClocksExt
