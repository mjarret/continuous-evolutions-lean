/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersCoupling
public import RoundedClocksExt.AllOrdersAliased

/-!
# The aliased-crossing reduction at a selected crossing (item (9b), owner 14:11)

Owner's statement: near an aliased zero `s₀` of `λ_p − λ_q − 2πk` (`k ≠ 0`), `H̃ = H − 2πk P_p` has the same
eigenprojections and `e^{-iH̃} = e^{-iH}`; `V − U_H = (V − U_{H̃}) + (U_{H̃} − U_H)`, the first small by Theorem `all`
for `H̃`, the second a two-level true-crossing problem whose first-order amplitude is the stationary-phase integral
`∫ ⟨p|dP q⟩ e^{iT∫(λ̃_p − λ̃_q)} ds`.

* `aliased_shift`: for `H = Σ_r λ_r P_r` and a selected pair `p ≠ q`, alias index `k ≠ 0` and crossing `s₀`
  (`λ_p(s₀) − λ_q(s₀) = 2πk`), the CONSTRUCTED `H̃ = H − 2πk P_p` is `Σ_r λ̃_r P_r` (`λ̃_p = λ_p − 2πk`, `λ̃_r = λ_r`
  otherwise: same eigenprojections), commutes with every `P_r`, has `e^{-iH̃} = e^{-iH}`, `H = H̃ + 2π(kP_p)`, and
  `λ̃_p(s₀) = λ̃_q(s₀)`: a true crossing of the pair `(p, q)`.
* `aliased_crossing`: the first term. If `H̃` is a narrow full fold (width `≤ w < 2π` on `[0, 1]`, `C^{K+1}`; for
  `d = 2` this is `|λ_p − λ_q − 2πk| ≤ w`; in general it is the hypothesis the owner's "width `< 2π` near `s₀`"
  needs, see FORKS F36), `‖V_H(T) − e^{-iH(1)/2} U(T−½ ← ½) e^{-iH(0)/2}‖ ≤ C/T^K + ‖Ũ_K(T−½ ← ½) − U(T−½ ← ½)‖`.
* `dyson_first_order`: `Z' = −YZ`, `Z(0) = 1`, `‖Z‖ ≤ 1` give `‖Z(1) − 1 + ∫₀¹ Y‖ ≤ (∫₀¹ ‖Y‖)²`.
* **`aliased_residual`**: the second term. In Kato's frame `A` (common to `H` and `H̃`, which have the same
  projections), for every integer `T`, the evolutions satisfy `U_H(T) = A(1) e^{-iT∫D} Z(1)` and
  `U_{H̃}(T) = A(1) e^{-iT∫D} Z̃(1)` (the same phase, since `T ∈ ℤ`), so
  `U_{H̃}(T) − U_H(T) = A(1) e^{-iT∫D} (Z̃(1) − Z(1))`. Here `Z̃` is the interaction-picture propagator of the true
  crossing: `Z̃' = −Ỹ Z̃`, `Ỹ_{rr'} = e^{iT(Λ̃_r − Λ̃_{r'})} α_{rr'}`, `Λ̃' = λ̃`, with the coupling
  `α = A^†𝒜A`, `(λ_{r'} − λ_r) α_{rr'} = H'_{rr'}` (`kato_coupling`: `α_{pq} = ⟨p|dP q⟩ = H'_{pq}/(λ_q − λ_p)`), and its
  first-order amplitude is the oscillatory integral: `‖Z̃(1) − 1 + ∫₀¹ Ỹ‖ ≤ (∫₀¹ ‖Ỹ‖)²`, the `(p, q)` entry of
  `∫₀¹ Ỹ` being `∫₀¹ e^{iT∫₀^s(λ̃_p − λ̃_q)} α_{pq}(s) ds`. (`Z(1) − 1` is `O(1/T)` by `lem_osc_gap` when the pair
  gaps of `λ` do not vanish; the sharp stationary-phase size is not proved.)
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The shifted eigenvalues `λ̃_r = λ_r − 2πk [r = p]`. -/
def aliasShift (lam : ℝ → Fin d → ℝ) (p : Fin d) (k : ℤ) (s : ℝ) (r : Fin d) : ℝ :=
  lam s r - if r = p then 2 * π * k else 0

/-- **The constructed fold at a selected aliased crossing.** -/
theorem aliased_shift {P : Fin d → ℝ → 𝕄} {H : ℝ → 𝕄} {lam : ℝ → Fin d → ℝ}
    (hPh : ∀ r s, (P r s).IsHermitian) (hPP : ∀ r r' s, P r s * P r' s = if r = r' then P r s else 0)
    (hH : ∀ s, H s = ∑ r, ((lam s r : ℝ) : ℂ) • P r s) {p q : Fin d} (hpq : p ≠ q) (k : ℤ) {s0 : ℝ}
    (hcross : lam s0 p - lam s0 q = 2 * π * k) (s : ℝ) :
    let Ht : ℝ → 𝕄 := fun s ↦ H s - ((2 * π * k : ℝ) : ℂ) • P p s
    Ht s = ∑ r, ((aliasShift lam p k s r : ℝ) : ℂ) • P r s ∧ (Ht s).IsHermitian ∧
      (∀ r, Commute (Ht s) (P r s)) ∧ H s = Ht s + ((2 * π : ℝ) : ℂ) • ((k : ℂ) • P p s) ∧
      evol (Ht s) 1 = evol (H s) 1 ∧ aliasShift lam p k s0 p = aliasShift lam p k s0 q := by
  intro Ht
  have hPcomm : ∀ r r', Commute (P r s) (P r' s) := by
    intro r r'
    show P r s * P r' s = P r' s * P r s
    rw [hPP, hPP]
    by_cases h : r = r'
    · subst h; rfl
    · simp [h, Ne.symm h]
  have hsum : Ht s = ∑ r, ((aliasShift lam p k s r : ℝ) : ℂ) • P r s := by
    show H s - ((2 * π * k : ℝ) : ℂ) • P p s = _
    rw [hH s]
    unfold aliasShift
    simp only [Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single p (fun r _ hr ↦ by simp [hr]) (fun h ↦ absurd (Finset.mem_univ p) h)]
    simp
  have hHtP : ∀ r, Commute (Ht s) (P r s) := fun r ↦ by
    rw [hsum]
    exact Commute.sum_left _ _ _ fun r' _ ↦ (hPcomm r' r).smul_left _
  have hdec : H s = Ht s + ((2 * π : ℝ) : ℂ) • ((k : ℂ) • P p s) := by
    show H s = (H s - ((2 * π * k : ℝ) : ℂ) • P p s) + _
    rw [smul_smul]
    push_cast
    abel_nf
  refine ⟨hsum, ?_, hHtP, hdec, ?_, ?_⟩
  · rw [hsum]
    have he := fun r ↦ (hPh r s).eq
    simp only [Matrix.IsHermitian, conjTranspose_sum, conjTranspose_smul, he, Complex.star_def,
      Complex.conj_ofReal]
  · rw [hdec, evol_fold_one _ _ ((hHtP p).smul_right _)
      (exp_two_pi_int_smul_proj (by rw [hPP]; simp) k)]
  · unfold aliasShift
    rw [if_pos rfl, if_neg (Ne.symm hpq)]
    linarith

/-- **The aliased-crossing reduction at a selected crossing, first term.** With `H̃ = H − 2πk P_p` constructed at
the crossing (`aliased_shift`) a narrow full fold, the clock is the corrected evolution of `H̃` up to `C/T^K`, plus the
residual `‖Ũ − U‖`. -/
theorem aliased_crossing (K : ℕ) {w : ℝ} (hw : w < 2 * π) (hw0 : 0 ≤ w) {b : ℝ} (hb0 : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero d] (P : Fin d → ℝ → Matrix (Fin d) (Fin d) ℂ)
      (H : ℝ → Matrix (Fin d) (Fin d) ℂ) (lam : ℝ → Fin d → ℝ),
      (∀ r s, (P r s).IsHermitian) → (∀ r r' s, P r s * P r' s = if r = r' then P r s else 0) →
      (∀ s, H s = ∑ r, ((lam s r : ℝ) : ℂ) • P r s) → ∀ (p q : Fin d), p ≠ q → ∀ (k : ℤ), k ≠ 0 →
      ∀ s0 ∈ Icc (0 : ℝ) 1, lam s0 p - lam s0 q = 2 * π * k →
      let Ht : ℝ → Matrix (Fin d) (Fin d) ℂ := fun s ↦ H s - ((2 * π * k : ℝ) : ℂ) • P p s
      ∀ (hHt : ∀ s ∈ Icc (0 : ℝ) 1, (Ht s).IsHermitian),
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1) r r', |(hHt s hs).eigenvalues r - (hHt s hs).eigenvalues r'| ≤ w) →
      ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) Ht (Icc 0 1) →
      (∀ j, 1 ≤ j → j ≤ K + 1 → ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin j Ht (Icc 0 1) y‖ ≤ b) →
      ∀ T : ℕ, 2 ≤ T → ∀ Ut U : ℝ → Matrix (Fin d) (Fin d) ℂ,
        IsEvolution (fun t ↦ corrGen Ht (PhiOn (Icc 0 1) Ht) K (1 / T) (t / T)) Ut 0 T →
        ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) -
          evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U (1 / 2))) * evol (H 0) (1 / 2)‖ ≤
            C / T ^ K + ‖Ut ((T : ℝ) - 1 / 2) * star (Ut (1 / 2)) -
              U ((T : ℝ) - 1 / 2) * star (U (1 / 2))‖ := by
  obtain ⟨C, hC0, hC⟩ := aliased_reduction K hw hw0 hb0
  refine ⟨C, hC0, ?_⟩
  intro d _ P H lam hPh hPP hH p q hpq k _ s0 _ hcross Ht hHt hwidth hsm hb T hT Ut U hUt
  have hsh := fun s ↦ aliased_shift hPh hPP hH hpq k hcross s
  exact hC d H Ht (fun s ↦ (k : ℂ) • P p s) hHt hwidth hsm hb (fun s _ ↦ (hsh s).2.2.2.1)
    (fun s _ ↦ by
      show ((k : ℂ) • P p s)ᴴ = (k : ℂ) • P p s
      rw [conjTranspose_smul, (hPh p s).eq]; simp)
    (fun s _ ↦ ((hsh s).2.2.1 p).smul_right _)
    (fun s _ ↦ exp_two_pi_int_smul_proj (P := P p s) (by rw [hPP]; simp) k) T hT Ut U hUt

/-- **First-order Dyson expansion**: `Z' = −YZ`, `Z(0) = 1`, `‖Z‖ ≤ 1` on `[0, 1]`, `Y` continuous, give
`‖Z(1) − 1 + ∫₀¹ Y‖ ≤ (∫₀¹ ‖Y‖)²`. -/
theorem dyson_first_order {Y Z : ℝ → 𝕄} (hZ : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt Z (-(Y s * Z s)) s)
    (hZ0 : Z 0 = 1) (hZ1 : ∀ s ∈ Icc (0:ℝ) 1, ‖Z s‖ ≤ 1) (hYc : ContinuousOn Y (Icc 0 1)) :
    ‖Z 1 - 1 + ∫ s in (0:ℝ)..1, Y s‖ ≤ (∫ s in (0:ℝ)..1, ‖Y s‖) ^ 2 := by
  have hZc : ContinuousOn Z (Icc 0 1) := fun s hs ↦ (hZ s hs).continuousAt.continuousWithinAt
  have hYZc : ContinuousOn (fun s ↦ Y s * Z s) (Icc 0 1) := hYc.mul hZc
  have hYn : ContinuousOn (fun s ↦ ‖Y s‖) (Icc 0 1) := hYc.norm
  -- `Z(s) − 1 = −∫₀ˢ YZ`
  have hint : ∀ s ∈ Icc (0:ℝ) 1, Z s - 1 = -∫ u in (0:ℝ)..s, Y u * Z u := by
    intro s hs
    have hsub : uIcc 0 s ⊆ Icc (0:ℝ) 1 := by
      rw [uIcc_of_le hs.1]; exact Icc_subset_Icc le_rfl hs.2
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Z) (f' := fun u ↦ -(Y u * Z u))
      (fun u hu ↦ hZ u (hsub hu)) ((hYZc.neg.mono hsub).intervalIntegrable)
    rw [intervalIntegral.integral_neg, hZ0] at h
    rw [← h]
  have hM0 : ∀ s ∈ Icc (0:ℝ) 1, ∫ u in (0:ℝ)..s, ‖Y u‖ ≤ ∫ u in (0:ℝ)..1, ‖Y u‖ := by
    intro s hs
    refine intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2 ?_ ?_
    · exact Filter.Eventually.of_forall fun _ ↦ norm_nonneg _
    · exact hYn.intervalIntegrable_of_Icc zero_le_one
  have hZb : ∀ s ∈ Icc (0:ℝ) 1, ‖Z s - 1‖ ≤ ∫ u in (0:ℝ)..1, ‖Y u‖ := by
    intro s hs
    rw [hint s hs, norm_neg]
    refine le_trans ?_ (hM0 s hs)
    refine intervalIntegral.norm_integral_le_of_norm_le hs.1 ?_
      ((hYn.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1)
    refine Filter.Eventually.of_forall fun u hu ↦ ?_
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu.1.le, hu.2.trans hs.2⟩
    calc ‖Y u * Z u‖ ≤ ‖Y u‖ * ‖Z u‖ := norm_mul_le _ _
      _ ≤ ‖Y u‖ * 1 := mul_le_mul_of_nonneg_left (hZ1 u hu') (norm_nonneg _)
      _ = ‖Y u‖ := mul_one _
  set M := ∫ u in (0:ℝ)..1, ‖Y u‖ with hMdef
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e : Z 1 - 1 + ∫ s in (0:ℝ)..1, Y s = -∫ s in (0:ℝ)..1, Y s * (Z s - 1) := by
    rw [hint 1 h1]
    have hi1 : IntervalIntegrable (fun s ↦ Y s * Z s) volume 0 1 := hYZc.intervalIntegrable_of_Icc zero_le_one
    have hi2 : IntervalIntegrable Y volume 0 1 := hYc.intervalIntegrable_of_Icc zero_le_one
    simp only [mul_sub, mul_one]
    rw [intervalIntegral.integral_sub hi1 hi2]
    abel
  rw [e, norm_neg, sq]
  have hb : ∀ᵐ u ∂volume, u ∈ Ioc (0:ℝ) 1 → ‖Y u * (Z u - 1)‖ ≤ ‖Y u‖ * M := by
    refine Filter.Eventually.of_forall fun u hu ↦ ?_
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu.1.le, hu.2⟩
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hZb u hu') (norm_nonneg _))
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one hb
    ((hYn.intervalIntegrable_of_Icc zero_le_one).mul_const M)).trans (le_of_eq ?_)
  rw [intervalIntegral.integral_mul_const]

/-- Entries of the interaction-picture coupling: `(e^{iTΛ} M e^{-iTΛ})_{rr'} = e^{iT(Λ_r − Λ_{r'})} M_{rr'}`. -/
theorem phaseDiag_conj_apply (T : ℝ) (Λ : Fin d → ℝ) (M : 𝕄) (r r' : Fin d) :
    (phaseDiag T Λ * M * phaseDiag T (fun p ↦ -Λ p) : 𝕄) r r' =
      Complex.exp (I * T * ((Λ r - Λ r' : ℝ) : ℂ)) * M r r' :=
  interaction_Y_apply T Λ M r r'

theorem aliasShift_sum {P : Fin d → ℝ → 𝕄} {H : ℝ → 𝕄} {lam : ℝ → Fin d → ℝ}
    (hH : ∀ s, H s = ∑ r, ((lam s r : ℝ) : ℂ) • P r s) (p : Fin d) (k : ℤ) (s : ℝ) :
    H s - ((2 * π * k : ℝ) : ℂ) • P p s = ∑ r, ((aliasShift lam p k s r : ℝ) : ℂ) • P r s := by
  rw [hH s]
  unfold aliasShift
  simp only [Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single p (fun r _ hr ↦ by simp [hr]) (fun h ↦ absurd (Finset.mem_univ p) h)]
  simp

/-- The shifted phases `Λ̃_r(s) = Λ_r(s) − 2πk [r = p] s`, so that `Λ̃' = λ̃` (`aliasShift`). -/
def aliasPhase (Λ : ℝ → Fin d → ℝ) (p : Fin d) (k : ℤ) (s : ℝ) (r : Fin d) : ℝ :=
  Λ s r - (if r = p then 2 * π * k else 0) * s

theorem continuousOn_phaseDiag (T : ℝ) {Λ : ℝ → Fin d → ℝ} (hΛ : ∀ r, ContinuousOn (fun s ↦ Λ s r) (Icc 0 1)) :
    ContinuousOn (fun s ↦ (phaseDiag T (Λ s) : 𝕄)) (Icc 0 1) := by
  unfold phaseDiag
  refine continuous_id.matrix_diagonal.comp_continuousOn (continuousOn_pi.mpr fun r ↦ ?_)
  exact Complex.continuous_exp.comp_continuousOn
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (hΛ r)))

/-- **The aliased-crossing reduction at a selected crossing, second term: the residual is a true-crossing
evolution.** Spectral data as in Theorem `res` (`thm_res`): `H = Σ_r λ_r P_r`, `Λ' = λ`, `Λ(0) = 0`. For the selected
`p` and alias index `k`, `H̃ = H − 2πk P_p` (`aliased_shift`: eigenvalues `λ̃ = aliasShift`, a true crossing of
`(p, q)` at `s₀`) and `Λ̃ = aliasPhase` (`Λ̃' = λ̃`). Kato's frame `A` is common to `H` and `H̃`, and for every integer
`T > 0` and all evolutions `U` of `H(t/T)` and `Ũ` of `H̃(t/T)` there are `Z, Z̃` with
`U(T) = A(1) e^{-iTΛ(1)} Z(1)` and `Ũ(T) = A(1) e^{-iTΛ(1)} Z̃(1)` (the same phase, since `T ∈ ℤ`), so
`Ũ(T) − U(T) = A(1) e^{-iTΛ(1)} (Z̃(1) − Z(1))`; `Z̃` is the interaction-picture propagator of the true crossing,
`Z̃' = −Ỹ Z̃`, `Z̃(0) = 1`, `‖Z̃‖ ≤ 1`, `Ỹ = e^{iTΛ̃} α e^{-iTΛ̃}`, `α = A^†𝒜A`, with entries
`Ỹ_{rr'} = e^{iT(Λ̃_r − Λ̃_{r'})} α_{rr'}` (`phaseDiag_conj_apply`) and `α_{pq} = H'_{pq}/(λ_q − λ_p)` in Kato's frame
(`kato_coupling`); and the first-order amplitude is the oscillatory integral `∫₀¹ Ỹ`:
`‖Z̃(1) − 1 + ∫₀¹ Ỹ‖ ≤ (∫₀¹ ‖Ỹ‖)²`. -/
theorem aliased_residual {P P' P'' : Fin d → ℝ → 𝕄} {H : ℝ → 𝕄} {lam lam' Λ : ℝ → Fin d → ℝ}
    (hPh : ∀ r s, (P r s).IsHermitian) (hPP : ∀ r r' s, P r s * P r' s = if r = r' then P r s else 0)
    (hsum : ∀ s, ∑ r, P r s = 1) (hP' : ∀ r s, HasDerivAt (P r) (P' r s) s)
    (hP'' : ∀ r s, HasDerivAt (P' r) (P'' r s) s) (hP''c : ∀ r, Continuous (P'' r))
    (hP0 : ∀ r, P r 0 = single r r 1)
    (hH : ∀ s, H s = ∑ r, ((lam s r : ℝ) : ℂ) • P r s)
    (hlam : ∀ r s, HasDerivAt (fun s ↦ lam s r) (lam' s r) s)
    (hΛ : ∀ r, ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun s ↦ Λ s r) (lam s r) s) (hΛ0 : ∀ r, Λ 0 r = 0)
    (p : Fin d) (k : ℤ) :
    ∃ A : ℝ → 𝕄, A 0 = 1 ∧ (∀ s ∈ Icc (0:ℝ) 1, HasDerivAt A (katoGen P P' s * A s) s) ∧
      (∀ s ∈ Icc (0:ℝ) 1, star (A s) * A s = 1) ∧
      (∀ s ∈ Icc (0:ℝ) 1, ∀ r, P r s * A s = A s * single r r 1) ∧
      ∀ T : ℕ, 0 < T → ∀ U Ut : ℝ → 𝕄, IsEvolution (fun t ↦ H (t / T)) U 0 T →
        IsEvolution (fun t ↦ H (t / T) - ((2 * π * k : ℝ) : ℂ) • P p (t / T)) Ut 0 T →
        ∃ Z Zt : ℝ → 𝕄, U T = A 1 * phaseDiag (T : ℝ) (fun r ↦ -Λ 1 r) * Z 1 ∧
          Ut T = A 1 * phaseDiag (T : ℝ) (fun r ↦ -Λ 1 r) * Zt 1 ∧ Zt 0 = 1 ∧
          (∀ s ∈ Icc (0:ℝ) 1, HasDerivAt Zt (-((phaseDiag (T : ℝ) (aliasPhase Λ p k s) *
            (star (A s) * katoGen P P' s * A s) *
            phaseDiag (T : ℝ) (fun r ↦ -aliasPhase Λ p k s r)) * Zt s)) s) ∧
          (∀ s ∈ Icc (0:ℝ) 1, ‖Zt s‖ ≤ 1) ∧
          ‖Zt 1 - 1 + ∫ s in (0:ℝ)..1, phaseDiag (T : ℝ) (aliasPhase Λ p k s) *
            (star (A s) * katoGen P P' s * A s) * phaseDiag (T : ℝ) (fun r ↦ -aliasPhase Λ p k s r)‖ ≤
            (∫ s in (0:ℝ)..1, ‖phaseDiag (T : ℝ) (aliasPhase Λ p k s) *
              (star (A s) * katoGen P P' s * A s) * phaseDiag (T : ℝ) (fun r ↦ -aliasPhase Λ p k s r)‖) ^ 2 := by
  have hPc : ∀ r, Continuous (P r) := fun r ↦ continuous_iff_continuousAt.mpr fun s ↦ (hP' r s).continuousAt
  have hP'c : ∀ r, Continuous (P' r) := fun r ↦ continuous_iff_continuousAt.mpr fun s ↦ (hP'' r s).continuousAt
  have hlamc : ∀ r, Continuous (fun s ↦ lam s r) := fun r ↦
    continuous_iff_continuousAt.mpr fun s ↦ (hlam r s).continuousAt
  obtain ⟨A, hA0, hAd, hAu, hskew, hHA, -, -, -, hPA⟩ :=
    kato_frame hPh hPP hsum hP' hP'' hP''c hP0 (fun s _ ↦ hH s)
  refine ⟨A, hA0, hAd, hAu, hPA, fun T hT U Ut hU hUt ↦ ?_⟩
  have hT' : (0:ℝ) < (T : ℝ) := by exact_mod_cast hT
  have h1 : (1 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hherm : ∀ (c : Fin d → ℝ) s, (∑ r, ((c r : ℝ) : ℂ) • P r s).IsHermitian := by
    intro c s
    have he := fun r ↦ (hPh r s).eq
    simp only [Matrix.IsHermitian, conjTranspose_sum, conjTranspose_smul, he, Complex.star_def,
      Complex.conj_ofReal]
  set Ht : ℝ → 𝕄 := fun s ↦ H s - ((2 * π * k : ℝ) : ℂ) • P p s with hHtdef
  have hHtsum : ∀ s, Ht s = ∑ r, ((aliasShift lam p k s r : ℝ) : ℂ) • P r s := fun s ↦ aliasShift_sum hH p k s
  have hHc : Continuous H := by
    rw [show H = fun s ↦ ∑ r, ((lam s r : ℝ) : ℂ) • P r s from funext hH]
    exact continuous_finset_sum _ fun r _ ↦ (Complex.continuous_ofReal.comp (hlamc r)).smul (hPc r)
  have hHtc : Continuous Ht := hHc.sub (continuous_const.smul (hPc p))
  obtain ⟨X, hX0, hXd, hXu, hXU⟩ := slow_evolution (G := H) (fun s ↦ by rw [hH]; exact hherm _ s) hHc hT'
  obtain ⟨Xt, hXt0, hXtd, hXtu, hXtU⟩ :=
    slow_evolution (G := Ht) (fun s ↦ by rw [hHtsum]; exact hherm _ s) hHtc hT'
  have hHtA : ∀ s ∈ Icc (0:ℝ) 1,
      Ht s * A s = A s * diagonal (fun r ↦ ((aliasShift lam p k s r : ℝ) : ℂ)) := fun s hs ↦ by
    rw [hHtsum s]; exact kato_diag (aliasShift lam p k s) (hPA s hs)
  have hΛt : ∀ r, ∀ s ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun s ↦ aliasPhase Λ p k s r) (aliasShift lam p k s r) s := fun r s hs ↦ by
    simpa [aliasPhase, aliasShift] using
      (hΛ r s hs).sub ((hasDerivAt_id s).const_mul (if r = p then 2 * π * k else 0))
  obtain ⟨Z, hXZ, -, -, -⟩ := res_Z_ode hAd hAu hA0 (fun s _ ↦ hskew s) hHA hXd hXu hX0 hΛ hΛ0
  obtain ⟨Zt, hXZt, hZt0, hZtd, hZt1⟩ := res_Z_ode (lam := aliasShift lam p k) (Λ := aliasPhase Λ p k)
    hAd hAu hA0 (fun s _ ↦ hskew s) hHtA hXtd hXtu hXt0 hΛt (fun r ↦ by simp [aliasPhase, hΛ0])
  have hfold : phaseDiag (T : ℝ) (fun r ↦ -aliasPhase Λ p k 1 r) = (phaseDiag (T : ℝ) (fun r ↦ -Λ 1 r) : 𝕄) := by
    rw [← phaseDiag_fold T (Λ 1) (fun r ↦ if r = p then k else 0)]
    congr 1
    funext r
    simp only [aliasPhase, mul_one]
    split_ifs <;> simp
  have hAc : ContinuousOn A (Icc 0 1) := fun s hs ↦ (hAd s hs).continuousAt.continuousWithinAt
  have h𝒜c : Continuous (katoGen P P') := by
    show Continuous (fun s ↦ ∑ r, P' r s * P r s)
    exact continuous_finset_sum _ fun r _ ↦ (hP'c r).mul (hPc r)
  have hΛtc : ∀ r, ContinuousOn (fun s ↦ aliasPhase Λ p k s r) (Icc 0 1) := fun r s hs ↦
    (hΛt r s hs).continuousAt.continuousWithinAt
  have hYc := ((continuousOn_phaseDiag (T : ℝ) hΛtc).mul ((hAc.star.mul h𝒜c.continuousOn).mul hAc)).mul
    (continuousOn_phaseDiag (T : ℝ) (Λ := fun s r ↦ -aliasPhase Λ p k s r) fun r ↦ (hΛtc r).neg)
  refine ⟨Z, Zt, ?_, ?_, hZt0, hZtd, hZt1, dyson_first_order hZtd hZt0 hZt1 hYc⟩
  · have e := hXU U hU 1 h1
    rw [mul_one] at e
    rw [e, hXZ]
  · have e := hXtU Ut hUt 1 h1
    rw [mul_one] at e
    rw [e, hXZt, hfold]

end RoundedClocksExt
