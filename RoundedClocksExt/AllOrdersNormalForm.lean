/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersTunedExact
public import RoundedClocksExt.AllOrdersFirstOrder
public import RoundedClocksExt.AllOrdersNonAliased
public import RoundedClocksExt.AllOrdersCommutingEvolution
public import RoundedClocksExt.AllOrdersEigenstate

/-!
# Item (15): normal form and all-order tuning (the parts of `analysis/higher-order/normalform.tex` formalized)

* `PhiOn_one_eigen_diag_of_ne`: the diagonal of `Φ₁` in an eigenbasis vanishes, under non-aliasing only
  (`(U⋆ Φ₁ U)_{pp} = i S'(0)/S(0) (U⋆ H' U)_{pp} = 0`). This is `γ_{1,p} = ⟨ψ_p, Φ₁ ψ_p⟩ = 0`, the input of
  `ω^{(1)} = 0` in normalform.tex, checked here against the Lean `Φ₁` (`PhiOn … 1`).
* `homSolve`, `homSolve_comm`, `homSolve_skew`, `homSolve_diag`, `contDiffOn_homSolve`: the recursive step of
  Theorem `thm:nf` (smooth under the gap); `contDiffOn_of_hasDerivWithinAt_mul`: solutions of `A' = 𝒜A` with `𝒜` smooth
  are smooth (Kato's frame). For
  `D = diag λ` with distinct `λ_p` and Hermitian `R`, `X = −ad_D⁻¹((1 − Π₀) R)` is anti-Hermitian, off-diagonal, and
  `[D, X] + R = Π₀ R`.
* `nfRes`, `nfX`, `nfΓ`, `nf_coeff_identity`, `contDiffOn_nfRes`: the formal coefficient recursion of Theorem `thm:nf`
  (for the gauge `A(1 + Σ εⁿ Xₙ)`): `[D, X_{n+1}] + R_{n+1} = Γ_{n+1}` with
  `R_{n+1} = L_{n+1} + Σ_{k=1}^{n} (L_{n+1−k} X_k − X_k Γ_{n+1−k}) − i X_n'`, all coefficients smooth under the gap.
* `normalForm_exact`: Corollary `cor:exact` from the normal form: an evolution (in slow time, `i∂_s Z = T L Z`) of a
  generator within `c T^{-(K+1)}` of a commuting Hermitian family `N` is within `c T^{-K}` of `exp(−iT∫₀¹ N)`.
* `driftPoly`, `driftPhase`, `AllOrderExpansion` (the conclusion of Corollary `cor:fixed`:
  `U(T)⁻¹V(T) = exp(−i Σ_{n=2}^K T^{1−n} Σ_p ω_p^{(n)} P_p(0)) + O(T^{-K})`), and Corollary `cor:alltune` from it:
  `tune_phase_iff_allOrders` (`O(T^{-K})` modulo a global phase iff each `ω^{(n)}` is constant in `p`) and
  `tune_exact_iff_allOrders` (`O(T^{-K})` iff all `ω^{(n)}` vanish). The analytic input is
  `driftPoly_coeff_eq_zero` (a polynomial in `1/T` without constant term that is `O(T^{-K})` along the integers has
  no term of degree `< K`) and `abs_le_norm_exp_sub_one` (`|y| ≤ (π/2)|e^{iy} − 1|` for `|y| ≤ π`).
* `drift_eq_of_expansions`: `ω^{(2)}` is the drift vector of Theorem `thm:drift` (from the two expansions).
* `isEvolution_gauge`, `gaugedGen`, `gauge_transfer`, `gauge_exact`: the frame change `Z = W⋆ Y W(0)`.
* `isEvolution_phaseSum`, `normalForm_exact_diag`: the exact evolution `Σ_p e^{−i∫g_p} P_p(0)` of a diagonal family.
* `cor_fixed_of_normalForm`: Corollary `cor:fixed` from the normal-form bounds (Theorem `thm:nf`, a hypothesis here),
  Theorem 1 at flat ends and `ω^{(1)} = 0`; `clock_sub_evolution_flat_of_isUnit` (Theorem 1 at flat ends in slow time,
  via `isEvolution_slow`) discharges the Theorem 1 input: `cor_fixed_flat_of_normalForm`,
  `tune_phase_iff_of_normalForm`.

Not formalized: the existence of the normal-form gauge (Theorem `thm:nf`); see analysis/autopilot/FORKS.md.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## `ω^{(1)} = 0`: the diagonal of `Φ₁` vanishes (non-aliasing only) -/

/-- `κ̂(ad_H) = (1/S)(ad_H)` for a resolution at none of whose roots `S` vanishes (no width). -/
theorem cellAvgInv_eq_fAd_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Killing.Resolution (Fin d) ι)
    {H : 𝕄} (hR : R.H = H) (hS : ∀ p q, cellSinc (R.μ p - R.μ q) ≠ 0) (Z : 𝕄) :
    cellAvgInv H Z = R.fAd (fun x ↦ (cellSinc x)⁻¹) Z := by
  conv_lhs => rw [← (fAd_inv_cellSinc_of_ne R hR hS Z).2, ← cellAvgL_apply]
  exact cellAvgInv_cellAvgL (isUnit_cellAvgL_of_cellSinc_ne R hR hS) _

/-- `Φ₁ = i (S'/S)(ad_H) H'` for any resolution of `H(s)` at none of whose roots `S` vanishes. -/
theorem PhiOn_one_eq_fAd_of_ne (D : Set ℝ) (H : ℝ → 𝕄) (s : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Killing.Resolution (Fin d) ι) (hR : R.H = H s) (hS : ∀ p q, cellSinc (R.μ p - R.μ q) ≠ 0) :
    PhiOn D H 1 s = R.fAd (fun x ↦ I * (cellSinc' x / cellSinc x)) (derivWithin H D s) := by
  rw [PhiOn_succ, cellCoeffOn_one_trunc, integral_smul_conjH_eq_fAd R hR Complex.continuous_ofReal,
    ← R.fAd_smul_fun, cellAvgInv_eq_fAd_of_ne R hR hS, R.fAd_fAd, ← R.fAd_smul_fun]
  congr 1; funext x
  simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, cellSinc', cellTau]
  ring

/-- **`ω^{(1)} = 0` (normalform.tex, Lemma after Definition `def:drift`).** In an eigenbasis `H(s) = U D U⋆` at
none of whose eigenvalue differences `S` vanishes (non-aliasing; no width), the diagonal of the first correction
vanishes: `(U⋆ Φ₁(s) U)_{pp} = 0`, i.e. `⟨ψ_p, Φ₁ ψ_p⟩ = 0` for every eigenvector `ψ_p`. -/
theorem PhiOn_one_eigen_diag_of_ne (D : Set ℝ) (H : ℝ → 𝕄) (s : ℝ) {U : 𝕄} {lam : Fin d → ℝ}
    (hUU : star U * U = 1) (hUU' : U * star U = 1)
    (hHU : H s = U * diagonal (fun i ↦ (lam i : ℂ)) * star U)
    (hS : ∀ p q, cellSinc (lam p - lam q) ≠ 0) (p : Fin d) :
    (star U * PhiOn D H 1 s * U) p p = 0 := by
  rw [PhiOn_one_eq_fAd_of_ne D H s _ (Killing.Resolution.ofUnitary_H hUU hUU' _ hHU) hS,
    Killing.Resolution.ofUnitary_fAd_entry, sub_self, cellSinc'_zero, zero_div, mul_zero, zero_mul]

/-- `ω^{(1)} = 0` for a non-aliased Hermitian `H(s)` in its own eigenbasis (`Matrix.IsHermitian.eigenvectorUnitary`). -/
theorem PhiOn_one_eigen_diag_of_nonAliased (D : Set ℝ) (H : ℝ → 𝕄) (s : ℝ) (hH : (H s).IsHermitian)
    (hNA : NonAliased hH) (p : Fin d) :
    (star (hH.eigenvectorUnitary : 𝕄) * PhiOn D H 1 s * (hH.eigenvectorUnitary : 𝕄)) p p = 0 := by
  refine PhiOn_one_eigen_diag_of_ne D H s (Unitary.coe_star_mul_self _) (Unitary.coe_mul_star_self _)
    (eigen_decomp_of_isHermitian hH) (fun a b h ↦ ?_) p
  obtain ⟨k, hk0, hk⟩ := (cellSinc_eq_zero_iff _).mp h
  exact hNA a b k hk0 hk

/-! ## The recursive step of Theorem `thm:nf` (the homological equation) -/

/-- `X = −ad_D⁻¹((1 − Π₀) R)` for `D = diag λ`: `X_{pq} = −R_{pq}/(λ_p − λ_q)` off the diagonal, `0` on it. -/
def homSolve (lam : Fin d → ℝ) (R : 𝕄) : 𝕄 :=
  Matrix.of fun p q ↦ if p = q then 0 else -R p q / ((lam p - lam q : ℝ) : ℂ)

theorem homSolve_diag (lam : Fin d → ℝ) (R : 𝕄) (p : Fin d) : homSolve lam R p p = 0 := by
  simp [homSolve]

/-- **The homological equation.** For distinct `λ_p`: `[D, X] + R = Π₀ R` with `X = homSolve λ R`. -/
theorem homSolve_comm {lam : Fin d → ℝ} (hlam : Function.Injective lam) (R : 𝕄) :
    diagonal (fun p ↦ ((lam p : ℝ) : ℂ)) * homSolve lam R - homSolve lam R * diagonal (fun p ↦ ((lam p : ℝ) : ℂ)) +
      R = diagonal (fun p ↦ R p p) := by
  ext p q
  simp only [Matrix.add_apply, Matrix.sub_apply, diagonal_mul, mul_diagonal, homSolve, Matrix.of_apply,
    diagonal_apply]
  by_cases hpq : p = q
  · subst hpq; simp
  · have hne : ((lam p - lam q : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr fun h ↦ hpq (hlam h)
    simp only [hpq, if_false]
    field_simp
    push_cast
    ring

/-- `X = −ad_D⁻¹((1 − Π₀) R)` is anti-Hermitian for Hermitian `R`. -/
theorem homSolve_skew (lam : Fin d → ℝ) {R : 𝕄} (hR : R.IsHermitian) :
    star (homSolve lam R) = -homSolve lam R := by
  ext p q
  rw [Matrix.star_apply, Matrix.neg_apply]
  simp only [homSolve, Matrix.of_apply]
  by_cases hpq : p = q
  · subst hpq; simp
  · have hqp : q ≠ p := fun h ↦ hpq h.symm
    simp only [hpq, hqp, if_false]
    have hRpq : star (R q p) = R p q := by
      have := congrFun (congrFun hR p) q
      rw [Matrix.conjTranspose_apply] at this
      exact this
    rw [star_div₀, star_neg, hRpq, Complex.star_def, Complex.conj_ofReal]
    rw [show ((lam q - lam p : ℝ) : ℂ) = -((lam p - lam q : ℝ) : ℂ) by push_cast; ring, div_neg]

/-- `homSolve` entry by entry, as a sum of matrix units. -/
theorem homSolve_eq_sum (lam : Fin d → ℝ) (R : 𝕄) :
    homSolve lam R = ∑ p, ∑ q, (if p = q then 0 else -R p q * (((lam p - lam q)⁻¹ : ℝ) : ℂ)) • single p q (1 : ℂ) := by
  conv_lhs => rw [matrix_eq_sum_single (homSolve lam R)]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [smul_single, smul_eq_mul, mul_one]
  congr 1
  simp only [homSolve, Matrix.of_apply]
  split_ifs
  · rfl
  · rw [div_eq_mul_inv, Complex.ofReal_inv]

/-- **The recursive step is smooth.** If `λ_p` and `R` are `C^n` on `D` and the `λ_p(s)` are distinct for each
`s ∈ D` (the gap), then `s ↦ −ad_{D(s)}⁻¹((1 − Π₀) R(s))` is `C^n` on `D`. -/
theorem contDiffOn_homSolve {n : WithTop ℕ∞} {D : Set ℝ} {lam : Fin d → ℝ → ℝ} {R : ℝ → 𝕄}
    (hlam : ∀ p, ContDiffOn ℝ n (lam p) D) (hR : ContDiffOn ℝ n R D)
    (hsep : ∀ s ∈ D, ∀ p q, p ≠ q → lam p s ≠ lam q s) :
    ContDiffOn ℝ n (fun s ↦ homSolve (fun p ↦ lam p s) (R s)) D := by
  simp only [homSolve_eq_sum]
  refine ContDiffOn.sum fun p _ ↦ ContDiffOn.sum fun q _ ↦ ?_
  refine (?_ : ContDiffOn ℝ n (fun s ↦ (if p = q then (0 : ℂ) else
    -R s p q * (((lam p s - lam q s)⁻¹ : ℝ) : ℂ))) D).smul contDiffOn_const
  by_cases hpq : p = q
  · simp only [hpq, if_true]; exact contDiffOn_const
  · simp only [hpq, if_false]
    have hent : ContDiffOn ℝ n (fun s ↦ R s p q) D :=
      ((entryCLM p q).restrictScalars ℝ).contDiff.comp_contDiffOn hR
    have hinv : ContDiffOn ℝ n (fun s ↦ (lam p s - lam q s)⁻¹) D :=
      ((hlam p).sub (hlam q)).inv fun s hs ↦ sub_ne_zero.mpr (hsep s hs p q hpq)
    exact hent.neg.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hinv)

/-- **Solutions of `A' = 𝒜 A` with `𝒜 ∈ C^∞` are `C^∞`** (on `[0, 1]`, derivatives within). Applied to Kato's transport
(`kato_transport`, `𝒜 = Σ_p P_p' P_p`), it gives the smooth frame `A` of Theorem `thm:nf`. -/
theorem contDiffOn_of_hasDerivWithinAt_mul {𝒜 A : ℝ → 𝕄} (h𝒜 : ContDiffOn ℝ ∞ 𝒜 (Icc 0 1))
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt A (𝒜 s * A s) (Icc 0 1) s) : ContDiffOn ℝ ∞ A (Icc 0 1) := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hder : EqOn (derivWithin A (Icc 0 1)) (fun s ↦ 𝒜 s * A s) (Icc 0 1) :=
    fun s hs ↦ (hA s hs).derivWithin (hD s hs)
  have hn : ∀ n : ℕ, ContDiffOn ℝ n A (Icc 0 1) := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, contDiffOn_zero]
      exact fun s hs ↦ (hA s hs).continuousWithinAt
    | succ n ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hD]
      refine ⟨fun s hs ↦ (hA s hs).differentiableWithinAt, by simp, ?_⟩
      exact ((h𝒜.of_le (by exact_mod_cast le_top)).mul ih).congr hder
  exact contDiffOn_infty.mpr hn

/-! ## The formal normal form (Theorem `thm:nf`, coefficient level, non-unitary gauge `A(1 + Σ_n T^{-n} X_n)`) -/

/-- The order-`n` residual of the normal-form recursion for `L = D + Σ_{n≥1} ε^n L_n` (`D = diag λ`):
`R_n = L_n + Σ_{k=1}^{n−1} (L_{n−k} X_k − X_k Γ_{n−k}) − i X_{n−1}'`, with `X_k = homSolve λ R_k`, `Γ_k = Π₀ R_k`,
`R_0 = 0` (so `X_0 = 0`). -/
def nfRes (lam : Fin d → ℝ → ℝ) (L : ℕ → ℝ → 𝕄) : ℕ → ℝ → 𝕄
  | 0 => fun _ ↦ 0
  | n + 1 => fun s ↦ L (n + 1) s +
      ∑ k : Fin (n + 1), (if hk : (k : ℕ) = 0 then 0 else
        L (n + 1 - k) s * homSolve (fun p ↦ lam p s) (nfRes lam L k s) -
          homSolve (fun p ↦ lam p s) (nfRes lam L k s) *
            diagonal (fun p ↦ nfRes lam L (n + 1 - k) s p p)) -
      I • derivWithin (fun t ↦ homSolve (fun p ↦ lam p t) (nfRes lam L n t)) (Icc 0 1) s
termination_by n => n
decreasing_by all_goals (first | exact k.isLt | omega)

/-- The normal-form gauge terms `X_n = −ad_D⁻¹((1 − Π₀) R_n)`. -/
def nfX (lam : Fin d → ℝ → ℝ) (L : ℕ → ℝ → 𝕄) (n : ℕ) (s : ℝ) : 𝕄 :=
  homSolve (fun p ↦ lam p s) (nfRes lam L n s)

/-- The normal-form diagonal terms `Γ_n = Π₀ R_n`. -/
def nfΓ (lam : Fin d → ℝ → ℝ) (L : ℕ → ℝ → 𝕄) (n : ℕ) (s : ℝ) : 𝕄 :=
  diagonal (fun p ↦ nfRes lam L n s p p)

theorem nfX_zero (lam : Fin d → ℝ → ℝ) (L : ℕ → ℝ → 𝕄) (s : ℝ) : nfX lam L 0 s = 0 := by
  ext p q
  simp [nfX, nfRes, homSolve]

theorem nfRes_succ (lam : Fin d → ℝ → ℝ) (L : ℕ → ℝ → 𝕄) (n : ℕ) (s : ℝ) :
    nfRes lam L (n + 1) s = L (n + 1) s +
      ∑ k ∈ Finset.Ico 1 (n + 1), (L (n + 1 - k) s * nfX lam L k s - nfX lam L k s * nfΓ lam L (n + 1 - k) s) -
      I • derivWithin (nfX lam L n) (Icc 0 1) s := by
  rw [nfRes]
  beta_reduce
  congr 2
  rw [Finset.sum_fin_eq_sum_range, Finset.range_eq_Ico]
  rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) (Nat.succ_le_succ (Nat.zero_le n))]
  rw [Finset.sum_eq_zero (s := Finset.Ico 0 1) (fun x hx ↦ by
    rw [Finset.mem_Ico] at hx
    have hx0 : x = 0 := by omega
    subst hx0
    simp), zero_add]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  rw [dif_pos (by omega), dif_neg (fun h ↦ by simp only [Fin.val_mk] at h; omega)]
  rfl

/-- **The formal normal form, order `n ≥ 1`.** `[D, X_n] + L_n + Σ_{k=1}^{n−1}(L_{n−k}X_k − X_kΓ_{n−k}) − iX_{n−1}' = Γ_n`
with `Γ_n` diagonal: the coefficient of `ε^n` in `L(1 + Y) − iεY' − (1 + Y)(D + Σ_m ε^m Γ_m)` vanishes for
`Y = Σ_m ε^m X_m`. -/
theorem nf_coeff_identity {lam : Fin d → ℝ → ℝ} (L : ℕ → ℝ → 𝕄) {s : ℝ} (hinj : Function.Injective fun p ↦ lam p s)
    (n : ℕ) :
    diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) * nfX lam L (n + 1) s - nfX lam L (n + 1) s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) +
      (L (n + 1) s + ∑ k ∈ Finset.Ico 1 (n + 1),
        (L (n + 1 - k) s * nfX lam L k s - nfX lam L k s * nfΓ lam L (n + 1 - k) s) -
        I • derivWithin (nfX lam L n) (Icc 0 1) s) = nfΓ lam L (n + 1) s := by
  rw [← nfRes_succ]
  exact homSolve_comm hinj _

/-- **The formal normal form is smooth.** For `λ_p`, `L_n` `C^∞` on `[0, 1]` and pointwise distinct `λ_p`, every `R_n`,
`X_n`, `Γ_n` is `C^∞` on `[0, 1]`. -/
theorem contDiffOn_nfRes {lam : Fin d → ℝ → ℝ} {L : ℕ → ℝ → 𝕄} (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1))
    (hL : ∀ n, ContDiffOn ℝ ∞ (L n) (Icc 0 1))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s) (n : ℕ) :
    ContDiffOn ℝ ∞ (nfRes lam L n) (Icc 0 1) ∧ ContDiffOn ℝ ∞ (nfX lam L n) (Icc 0 1) ∧
      ContDiffOn ℝ ∞ (nfΓ lam L n) (Icc 0 1) := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hXof : ∀ m, ContDiffOn ℝ ∞ (nfRes lam L m) (Icc 0 1) → ContDiffOn ℝ ∞ (nfX lam L m) (Icc 0 1) :=
    fun m h ↦ contDiffOn_homSolve hlam h hsep
  have hΓof : ∀ m, ContDiffOn ℝ ∞ (nfRes lam L m) (Icc 0 1) → ContDiffOn ℝ ∞ (nfΓ lam L m) (Icc 0 1) := by
    intro m h
    have e : nfΓ lam L m = fun s ↦ ∑ p, (nfRes lam L m s p p) • single p p (1 : ℂ) := by
      funext s
      rw [nfΓ, ← sum_single_eq_diagonal]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [smul_single, smul_eq_mul, mul_one]
    rw [e]
    exact ContDiffOn.sum fun p _ ↦
      (((entryCLM p p).restrictScalars ℝ).contDiff.comp_contDiffOn h).smul contDiffOn_const
  have hR : ∀ n, ContDiffOn ℝ ∞ (nfRes lam L n) (Icc 0 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    rcases n with _ | n
    · have e0 : nfRes lam L 0 = fun _ ↦ 0 := by rw [nfRes]
      rw [e0]
      exact contDiffOn_const
    · have e : nfRes lam L (n + 1) = fun s ↦ L (n + 1) s +
          ∑ k ∈ Finset.Ico 1 (n + 1), (L (n + 1 - k) s * nfX lam L k s - nfX lam L k s * nfΓ lam L (n + 1 - k) s) -
          I • derivWithin (nfX lam L n) (Icc 0 1) s := funext fun s ↦ nfRes_succ lam L n s
      rw [e]
      refine ((hL _).add (ContDiffOn.sum fun k hk ↦ ?_)).sub ?_
      · rw [Finset.mem_Ico] at hk
        exact ((hL _).mul (hXof k (ih k (by omega)))).sub
          ((hXof k (ih k (by omega))).mul (hΓof _ (ih _ (by omega))))
      · exact ((hXof n (ih n (by omega))).derivWithin hD (by simp)).const_smul I
  exact ⟨hR n, hXof n (hR n), hΓof n (hR n)⟩

/-! ## Corollary `cor:exact`: the evolution of the normal form -/

/-- **Corollary `cor:exact` from the normal form.** If `Z` evolves `T·L` on `[0, 1]` (slow time, `i∂_s Z = T L Z`) and
`L` is within `c T^{-(K+1)}` of a continuous Hermitian commuting family `N` (the truncated normal form
`D + Σ_n T^{-n} Γ_n`), then `‖Z(1) − exp(−i∫₀¹ T N)‖ ≤ c T^{-K}`. -/
theorem normalForm_exact {L N Z : ℝ → 𝕄} {T c : ℝ} {K : ℕ} (hT : 0 < T)
    (hLc : ContinuousOn L (Icc 0 1)) (hN : ∀ s ∈ Icc (0 : ℝ) 1, (N s).IsHermitian)
    (hNc : ContinuousOn N (Icc 0 1))
    (hcomm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, Commute (N s) (N t))
    (hZ : IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • L s) Z 0 1)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, ‖L s - N s‖ ≤ c / T ^ (K + 1)) :
    ‖Z 1 - NormedSpace.exp (-I • ∫ s in (0 : ℝ)..1, ((T : ℝ) : ℂ) • N s)‖ ≤ c / T ^ K := by
  set G : ℝ → 𝕄 := fun s ↦ ((T : ℝ) : ℂ) • N s with hG
  have hGh : ∀ s ∈ Icc (0 : ℝ) 1, (G s).IsHermitian := fun s hs ↦ by
    change (((T : ℝ) : ℂ) • N s)ᴴ = ((T : ℝ) : ℂ) • N s
    rw [conjTranspose_smul, (hN s hs).eq]
    simp
  have hGc : ContinuousOn G (Icc 0 1) := hNc.const_smul _
  have hLc' : ContinuousOn (fun s ↦ ((T : ℝ) : ℂ) • L s) (Icc 0 1) := hLc.const_smul _
  obtain ⟨W, hW, -⟩ := exists_unique_evolution G 1 one_pos hGh
    (UnitaryProducts.Prose.regulated_of_continuousOn hGc)
  have hW1 := isEvolution_eq_exp_integral_of_commute one_pos hGh hGc
    (fun s hs t ht ↦ ((hcomm s hs t ht).smul_left _).smul_right _) hW 1 (right_mem_Icc.mpr zero_le_one)
  have hdu := UnitaryProducts.Paper.duhamel zero_le_one (UnitaryProducts.Prose.regulated_of_continuousOn hLc')
    (UnitaryProducts.Prose.regulated_of_continuousOn hGc) hZ hW
  rw [← hW1]
  refine hdu.trans ?_
  have hpt : ∀ s ∈ Icc (0 : ℝ) 1, ‖((T : ℝ) : ℂ) • L s - G s‖ ≤ T * (c / T ^ (K + 1)) := fun s hs ↦ by
    rw [hG, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
    exact mul_le_mul_of_nonneg_left (hb s hs) hT.le
  calc ∫ s in (0 : ℝ)..1, ‖((T : ℝ) : ℂ) • L s - G s‖ ≤ ∫ _ in (0 : ℝ)..1, T * (c / T ^ (K + 1)) := by
        refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const hpt
        exact ((hLc'.sub hGc).norm).intervalIntegrable_of_Icc zero_le_one
    _ = c / T ^ K := by
        rw [intervalIntegral.integral_const, sub_zero, one_smul, pow_succ]
        field_simp

/-! ## The gauge transform and Corollary `cor:exact` in a moving frame -/

/-- **Gauge transform of an evolution.** If `Y` evolves `H` on `[0, 1]` and `W` is a differentiable unitary family on
`[0, 1]` (derivative `W'` within `[0, 1]`), then `Z(s) = W(s)⋆ Y(s) W(0)` evolves `W⋆ H W − i W⋆ W'`. -/
theorem isEvolution_gauge {H Y W W' : ℝ → 𝕄} (hY : IsEvolution H Y 0 1)
    (hW : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt W (W' s) (Icc 0 1) s)
    (hWu : ∀ s ∈ Icc (0 : ℝ) 1, star (W s) * W s = 1) (hWu' : ∀ s ∈ Icc (0 : ℝ) 1, W s * star (W s) = 1) :
    IsEvolution (fun s ↦ star (W s) * H s * W s - I • (star (W s) * W' s))
      (fun s ↦ star (W s) * Y s * W 0) 0 1 := by
  obtain ⟨hYc, hY0, hYu, S, hS, hYd⟩ := hY
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hWc : ContinuousOn W (Icc 0 1) := fun s hs ↦ (hW s hs).continuousWithinAt
  refine ⟨((hWc.star).mul hYc).mul continuousOn_const, ?_, fun t ht ↦ ?_, S, hS, fun t ht htS ↦ ?_⟩
  · simp only [hY0, Matrix.mul_one, hWu 0 h0]
  · simp only [StarMul.star_mul, star_star]
    calc star (W 0) * (star (Y t) * W t) * (star (W t) * Y t * W 0)
        = star (W 0) * (star (Y t) * (W t * star (W t)) * Y t) * W 0 := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hWu' t ht, Matrix.mul_one, hYu t ht, Matrix.mul_one, hWu 0 h0]
  · have hsd : HasDerivWithinAt (fun s ↦ star (W s)) (star (W' t)) (Icc 0 1) t := (hW t ht).star
    -- `W⋆W = 1` on `[0, 1]`, so `W'⋆ W + W⋆ W' = 0`
    have hskew : star (W' t) * W t + star (W t) * W' t = 0 := by
      have h1 : HasDerivWithinAt (fun s ↦ star (W s) * W s) (star (W' t) * W t + star (W t) * W' t) (Icc 0 1) t :=
        hsd.mul (hW t ht)
      have h2 : HasDerivWithinAt (fun s ↦ star (W s) * W s) 0 (Icc 0 1) t :=
        (hasDerivWithinAt_const t _ (1 : 𝕄)).congr (fun s hs ↦ hWu s hs) (hWu t ht)
      exact (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ h1 h2
    have hsa' : star (W' t) = -(star (W t) * W' t * star (W t)) := by
      have := congrArg (· * star (W t)) hskew
      simp only [Matrix.add_mul, Matrix.zero_mul, Matrix.mul_assoc, hWu' t ht, Matrix.mul_one] at this
      rw [eq_neg_of_add_eq_zero_left this, Matrix.mul_assoc]
    have hcancel : ∀ M : 𝕄, W t * (star (W t) * M) = M := fun M ↦ by
      rw [← Matrix.mul_assoc, hWu' t ht, Matrix.one_mul]
    refine ((hsd.mul (hYd t ht htS)).mul_const (W 0)).congr_deriv ?_
    rw [hsa']
    simp only [Matrix.mul_assoc, Matrix.sub_mul, Matrix.add_mul, Matrix.neg_mul, Matrix.smul_mul,
      Matrix.mul_smul, hcancel, smul_sub, smul_smul]
    rw [show -I * I = (1 : ℂ) by rw [neg_mul, I_mul_I, neg_neg]]
    module

/-- The gauged slow-time generator `W⋆ H_K W − (i/T) W⋆ W'` (normalform.tex: `G_T⁻¹ H_K^A G_T − (i/T) G_T⁻¹ ∂_s G_T` with
`W = A G_T`). -/
def gaugedGen (HK W W' : ℝ → 𝕄) (T s : ℝ) : 𝕄 :=
  star (W s) * HK s * W s - ((1 / T : ℝ) : ℂ) • (I • (star (W s) * W' s))

/-- **Transfer through a moving frame.** If `Y` evolves `T·H_K` and `W` is a `C¹` unitary family on `[0, 1]`, then
`Z = W⋆ Y W(0)` evolves `T·gaugedGen`, and any bound `‖Z(1) − E‖ ≤ b` gives `‖Y(1) − W(1) E W(0)⋆‖ ≤ b`. -/
theorem gauge_transfer {HK Y W W' : ℝ → 𝕄} {T b : ℝ} {E : 𝕄} (hT : 0 < T)
    (hY : IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • HK s) Y 0 1) (hHKc : ContinuousOn HK (Icc 0 1))
    (hW : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt W (W' s) (Icc 0 1) s) (hW'c : ContinuousOn W' (Icc 0 1))
    (hWu : ∀ s ∈ Icc (0 : ℝ) 1, star (W s) * W s = 1) (hWu' : ∀ s ∈ Icc (0 : ℝ) 1, W s * star (W s) = 1)
    (hE : ContinuousOn (gaugedGen HK W W' T) (Icc 0 1) →
      IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • gaugedGen HK W W' T s) (fun s ↦ star (W s) * Y s * W 0) 0 1 →
      ‖star (W 1) * Y 1 * W 0 - E‖ ≤ b) :
    ‖Y 1 - W 1 * E * star (W 0)‖ ≤ b := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hgen : (fun s ↦ star (W s) * (((T : ℝ) : ℂ) • HK s) * W s - I • (star (W s) * W' s)) =
      fun s ↦ ((T : ℝ) : ℂ) • gaugedGen HK W W' T s := by
    funext s
    rw [gaugedGen, smul_sub, smul_smul, ← Complex.ofReal_mul, mul_one_div_cancel hT.ne', Complex.ofReal_one,
      one_smul, Matrix.mul_smul, Matrix.smul_mul]
  have hZ := isEvolution_gauge hY hW hWu hWu'
  rw [hgen] at hZ
  have hWc : ContinuousOn W (Icc 0 1) := fun s hs ↦ (hW s hs).continuousWithinAt
  have hLc : ContinuousOn (gaugedGen HK W W' T) (Icc 0 1) :=
    ((hWc.star.mul hHKc).mul hWc).sub ((hWc.star.mul hW'c).const_smul I |>.const_smul _)
  have hE' := hE hLc hZ
  have hY1 : Y 1 = W 1 * (star (W 1) * Y 1 * W 0) * star (W 0) := by
    simp only [← Matrix.mul_assoc, hWu' 1 h1, Matrix.one_mul]
    rw [Matrix.mul_assoc, hWu' 0 h0, Matrix.mul_one]
  have hW1 : ‖W 1‖ ≤ 1 := norm_le_one_of_star_mul_self (hWu 1 h1)
  have hW0 : ‖star (W 0)‖ ≤ 1 := by rw [norm_star]; exact norm_le_one_of_star_mul_self (hWu 0 h0)
  rw [hY1, ← Matrix.sub_mul, ← Matrix.mul_sub]
  calc ‖W 1 * (star (W 1) * Y 1 * W 0 - E) * star (W 0)‖
      ≤ ‖W 1‖ * ‖star (W 1) * Y 1 * W 0 - E‖ * ‖star (W 0)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖star (W 1) * Y 1 * W 0 - E‖ * 1 := by gcongr
    _ ≤ b := by rw [one_mul, mul_one]; exact hE'

/-- **Corollary `cor:exact` in a moving frame.** Let `Y` evolve `T·H_K` on `[0, 1]` (slow time) and let `W` be a
`C¹` unitary family on `[0, 1]` (in normalform.tex `W = A G_T`, Kato's transport times the normal-form gauge). If the
gauged generator `W⋆ H_K W − (i/T) W⋆ W'` is within `c T^{-(K+1)}` of a continuous Hermitian commuting family `N` on
`[0, 1]` (Theorem `thm:nf`: `N = D + Σ_n T^{-n} Γ_n`), then `‖Y(1) − W(1) exp(−i∫₀¹ T N) W(0)⋆‖ ≤ c T^{-K}`. -/
theorem gauge_exact {HK Y W W' N : ℝ → 𝕄} {T c : ℝ} {K : ℕ} (hT : 0 < T)
    (hY : IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • HK s) Y 0 1) (hHKc : ContinuousOn HK (Icc 0 1))
    (hW : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt W (W' s) (Icc 0 1) s) (hW'c : ContinuousOn W' (Icc 0 1))
    (hWu : ∀ s ∈ Icc (0 : ℝ) 1, star (W s) * W s = 1) (hWu' : ∀ s ∈ Icc (0 : ℝ) 1, W s * star (W s) = 1)
    (hN : ∀ s ∈ Icc (0 : ℝ) 1, (N s).IsHermitian) (hNc : ContinuousOn N (Icc 0 1))
    (hcomm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, Commute (N s) (N t))
    (hb : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖(star (W s) * HK s * W s - ((1 / T : ℝ) : ℂ) • (I • (star (W s) * W' s))) - N s‖ ≤ c / T ^ (K + 1)) :
    ‖Y 1 - W 1 * NormedSpace.exp (-I • ∫ s in (0 : ℝ)..1, ((T : ℝ) : ℂ) • N s) * star (W 0)‖ ≤ c / T ^ K := by
  have hb' : ∀ s ∈ Icc (0 : ℝ) 1, ‖gaugedGen HK W W' T s - N s‖ ≤ c / T ^ (K + 1) := hb
  apply gauge_transfer (HK := HK) (Y := Y) (W := W) (W' := W') (T := T) (b := c / T ^ K)
    (E := NormedSpace.exp (-I • ∫ s in (0 : ℝ)..1, ((T : ℝ) : ℂ) • N s)) hT hY hHKc hW hW'c hWu hWu'
  intro hLc hZ
  have key := normalForm_exact hT hLc hN hNc hcomm hZ hb'
  exact key

/-! ## Diagonal phases in a fixed resolution: the exact evolution of the truncated normal form -/

section PhaseSum

variable {Q : Fin d → Matrix (Fin d) (Fin d) ℂ}

/-- `(Σ_p e_p Q_p)(Σ_q f_q Q_q) = Σ_p e_p f_p Q_p` for an orthogonal resolution `Q`. -/
theorem sum_smul_mul_sum_smul (hQ : ∀ p q, Q p * Q q = if p = q then Q p else 0) (e f : Fin d → ℂ) :
    (∑ p, e p • Q p) * (∑ q, f q • Q q) = ∑ p, (e p * f p) • Q p := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum]
  simp only [Matrix.smul_mul, Matrix.mul_smul, hQ, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, smul_smul]
  rw [mul_comm]

theorem star_sum_smul (hQh : ∀ p, (Q p).IsHermitian) (e : Fin d → ℂ) :
    star (∑ p, e p • Q p) = ∑ p, star (e p) • Q p := by
  rw [star_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [star_smul, show star (Q p) = Q p from (hQh p).eq]

/-- `Σ_p e^{i a_p} Q_p` is unitary. -/
theorem star_mul_phaseSum (hQh : ∀ p, (Q p).IsHermitian) (hQ : ∀ p q, Q p * Q q = if p = q then Q p else 0)
    (hsum : ∑ p, Q p = 1) (a : Fin d → ℝ) :
    star (∑ p, Complex.exp (((a p : ℝ) : ℂ) * I) • Q p) * (∑ p, Complex.exp (((a p : ℝ) : ℂ) * I) • Q p) = 1 := by
  rw [star_sum_smul hQh, sum_smul_mul_sum_smul hQ]
  have h1 : ∀ p, star (Complex.exp (((a p : ℝ) : ℂ) * I)) * Complex.exp (((a p : ℝ) : ℂ) * I) = 1 := fun p ↦ by
    rw [Complex.star_def, Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]; simp
  simp only [h1, one_smul, hsum]

/-- **The exact evolution of a diagonal family.** For an orthogonal resolution `Q` and continuous real `g_p` on
`[0, 1]`, `W(t) = Σ_p exp(−i ∫₀ᵗ g_p) Q_p` evolves `Σ_p g_p(s) Q_p` on `[0, 1]`. -/
theorem isEvolution_phaseSum (hQh : ∀ p, (Q p).IsHermitian) (hQ : ∀ p q, Q p * Q q = if p = q then Q p else 0)
    (hsum : ∑ p, Q p = 1) {g : Fin d → ℝ → ℝ} (hg : ∀ p, ContinuousOn (g p) (Icc 0 1)) :
    IsEvolution (fun s ↦ ∑ p, ((g p s : ℝ) : ℂ) • Q p)
      (fun t ↦ ∑ p, Complex.exp (((-∫ s in (0 : ℝ)..t, g p s : ℝ) : ℂ) * I) • Q p) 0 1 := by
  have hF : ∀ p, ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, g p s) (Icc 0 1) := fun p ↦ by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := (0 : ℝ)) (b := 1)
      (f := g p) ((hg p).integrableOn_Icc.mono_set (by rw [uIcc_of_le zero_le_one]))
    rwa [uIcc_of_le zero_le_one] at h
  refine ⟨continuousOn_finset_sum _ fun p _ ↦ ?_, ?_, fun t _ ↦ ?_, {0, 1}, (Set.toFinite _).countable,
    fun t ht htS ↦ ?_⟩
  · refine ContinuousOn.smul ?_ continuousOn_const
    exact Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn (hF p).neg).mul continuousOn_const)
  · simp only [intervalIntegral.integral_same, neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      one_smul, hsum]
  · exact star_mul_phaseSum hQh hQ hsum _
  · have ht' : t ∈ Ioo (0 : ℝ) 1 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at htS
      exact ⟨lt_of_le_of_ne ht.1 (Ne.symm htS.1), lt_of_le_of_ne ht.2 htS.2⟩
    have hd : ∀ p, HasDerivAt (fun t ↦ Complex.exp (((-∫ s in (0 : ℝ)..t, g p s : ℝ) : ℂ) * I) • Q p)
        ((Complex.exp (((-∫ s in (0 : ℝ)..t, g p s : ℝ) : ℂ) * I) * (-((g p t : ℝ) : ℂ) * I)) • Q p) t := by
      intro p
      have hgt : ContinuousAt (g p) t := (hg p).continuousAt (Icc_mem_nhds ht'.1 ht'.2)
      have hI := intervalIntegral.integral_hasDerivAt_right
        (((hg p).mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1)
        (((hg p).mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht') hgt
      have h2 := ((hI.neg.ofReal_comp).mul_const I).cexp
      refine (h2.smul_const (Q p)).congr_deriv ?_
      simp only [Pi.neg_apply]; push_cast; ring_nf
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun p _ ↦ hd p).hasDerivWithinAt.congr_deriv ?_
    rw [sum_smul_mul_sum_smul hQ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [smul_smul]
    congr 1
    ring

/-- **Corollary `cor:exact`, diagonal form.** If `Z` evolves `T·L` on `[0, 1]` and `L` is within `c T^{-(K+1)}` of
`Σ_p g_p Q_p` (continuous real `g_p`, orthogonal resolution `Q`), then `‖Z(1) − Σ_p exp(−iT∫₀¹ g_p) Q_p‖ ≤ c T^{-K}`. -/
theorem normalForm_exact_diag (hQh : ∀ p, (Q p).IsHermitian) (hQ : ∀ p q, Q p * Q q = if p = q then Q p else 0)
    (hsum : ∑ p, Q p = 1) {g : Fin d → ℝ → ℝ} (hg : ∀ p, ContinuousOn (g p) (Icc 0 1)) {L Z : ℝ → 𝕄}
    {T c : ℝ} {K : ℕ} (hT : 0 < T) (hLc : ContinuousOn L (Icc 0 1))
    (hZ : IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • L s) Z 0 1)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, ‖L s - (∑ p, ((g p s : ℝ) : ℂ) • Q p : 𝕄)‖ ≤ c / T ^ (K + 1)) :
    ‖Z 1 - (∑ p, Complex.exp (((-(T * ∫ s in (0 : ℝ)..1, g p s) : ℝ) : ℂ) * I) • Q p : 𝕄)‖ ≤ c / T ^ K := by
  have hW := isEvolution_phaseSum hQh hQ hsum (g := fun p s ↦ T * g p s) fun p ↦ (hg p).const_smul T
  have hW1 : (∑ p, Complex.exp (((-∫ s in (0 : ℝ)..1, T * g p s : ℝ) : ℂ) * I) • Q p) =
      ∑ p, Complex.exp (((-(T * ∫ s in (0 : ℝ)..1, g p s) : ℝ) : ℂ) * I) • Q p := by
    simp only [intervalIntegral.integral_const_mul]
  have hGc : ContinuousOn (fun s ↦ ∑ p, ((T * g p s : ℝ) : ℂ) • Q p) (Icc 0 1) :=
    continuousOn_finset_sum _ fun p _ ↦
      (Complex.continuous_ofReal.comp_continuousOn ((hg p).const_smul T)).smul continuousOn_const
  have hLc' : ContinuousOn (fun s ↦ ((T : ℝ) : ℂ) • L s) (Icc 0 1) := hLc.const_smul _
  have hdu := UnitaryProducts.Paper.duhamel zero_le_one (UnitaryProducts.Prose.regulated_of_continuousOn hLc')
    (UnitaryProducts.Prose.regulated_of_continuousOn hGc) hZ hW
  simp only at hdu
  rw [hW1] at hdu
  refine hdu.trans ?_
  have hpt : ∀ s ∈ Icc (0 : ℝ) 1, ‖((T : ℝ) : ℂ) • L s - ∑ p, ((T * g p s : ℝ) : ℂ) • Q p‖ ≤
      T * (c / T ^ (K + 1)) := fun s hs ↦ by
    have e : ((T : ℝ) : ℂ) • L s - ∑ p, ((T * g p s : ℝ) : ℂ) • Q p =
        ((T : ℝ) : ℂ) • (L s - ∑ p, ((g p s : ℝ) : ℂ) • Q p) := by
      rw [smul_sub, Finset.smul_sum]
      simp only [smul_smul, Complex.ofReal_mul]
    rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
    exact mul_le_mul_of_nonneg_left (hb s hs) hT.le
  calc ∫ s in (0 : ℝ)..1, ‖((T : ℝ) : ℂ) • L s - ∑ p, ((T * g p s : ℝ) : ℂ) • Q p‖
      ≤ ∫ _ in (0 : ℝ)..1, T * (c / T ^ (K + 1)) := by
        refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const hpt
        exact ((hLc'.sub hGc).norm).intervalIntegrable_of_Icc zero_le_one
    _ = c / T ^ K := by
        rw [intervalIntegral.integral_const, sub_zero, one_smul, pow_succ]
        field_simp

end PhaseSum

/-! ## Corollary `cor:alltune` from Corollary `cor:fixed` -/

/-- `Σ_{n=2}^K c_n T^{1−n}`, a polynomial in `1/T` without constant term. -/
def driftPoly (c : ℕ → ℝ) (K : ℕ) (T : ℝ) : ℝ := ∑ n ∈ Finset.Icc 2 K, c n * T⁻¹ ^ (n - 1)

theorem driftPoly_sub (a b : ℕ → ℝ) (K : ℕ) (T : ℝ) :
    driftPoly (fun n ↦ a n - b n) K T = driftPoly a K T - driftPoly b K T := by
  simp only [driftPoly, sub_mul, Finset.sum_sub_distrib]

/-- The polynomial `x ↦ Σ_{n=2}^K c_n x^{n−1}` (so `driftPoly c K T` is its value at `1/T`). -/
theorem driftPoly_eq (c : ℕ → ℝ) (K : ℕ) (T : ℝ) :
    driftPoly c K T = (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 2 K, c n * x ^ (n - 1)) T⁻¹ := rfl

theorem tendsto_driftPoly (c : ℕ → ℝ) (K : ℕ) :
    Tendsto (fun T : ℕ ↦ driftPoly c K T) atTop (𝓝 0) := by
  have hc : Continuous (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 2 K, c n * x ^ (n - 1)) :=
    continuous_finset_sum _ fun n _ ↦ continuous_const.mul (continuous_pow _)
  have h0 : (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 2 K, c n * x ^ (n - 1)) 0 = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    rw [zero_pow (by omega), mul_zero]
  have := (hc.tendsto 0).comp tendsto_inv_atTop_nhds_zero_nat
  have h0' : ∑ n ∈ Finset.Icc 2 K, c n * (0 : ℝ) ^ (n - 1) = 0 := h0
  rw [h0'] at this
  exact this

/-- **A polynomial in `1/T` without constant term that is `O(T^{-K})` along the integers has no term of degree
`< K`.** If `|Σ_{n=2}^K c_n T^{1−n}| ≤ C T^{-K}` for all large integers `T`, then `c_n = 0` for `2 ≤ n ≤ K`. -/
theorem driftPoly_coeff_eq_zero {c : ℕ → ℝ} {K : ℕ} {C : ℝ}
    (h : ∀ᶠ T : ℕ in atTop, |driftPoly c K T| ≤ C / (T : ℝ) ^ K) : ∀ n ∈ Finset.Icc 2 K, c n = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm
  rw [Finset.mem_Icc] at hm
  -- `g(x) = Σ_{n=m}^K c_n x^{n−m}`, so `driftPoly c K T = x^{m−1} g(x)` at `x = 1/T`
  set g : ℝ → ℝ := fun x ↦ ∑ n ∈ Finset.Icc m K, c n * x ^ (n - m) with hg
  have hgc : Continuous g := continuous_finset_sum _ fun n _ ↦ continuous_const.mul (continuous_pow _)
  have hg0 : g 0 = c m := by
    rw [hg]
    simp only
    rw [Finset.sum_eq_single m]
    · simp
    · intro n hn hnm
      rw [Finset.mem_Icc] at hn
      rw [zero_pow (by omega), mul_zero]
    · intro hm'; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hm.2⟩) hm'
  have hsplit : ∀ x : ℝ, ∑ n ∈ Finset.Icc 2 K, c n * x ^ (n - 1) = x ^ (m - 1) * g x := by
    intro x
    rw [hg, Finset.mul_sum]
    have hsub : Finset.Icc m K ⊆ Finset.Icc 2 K := Finset.Icc_subset_Icc_left hm.1
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_Icc] at hn
      rw [show n - 1 = (m - 1) + (n - m) by omega, pow_add]
      ring
    · intro n hn hn'
      rw [Finset.mem_Icc] at hn hn'
      have hnm : n < m := by omega
      rw [ih n hnm (Finset.mem_Icc.mpr hn), zero_mul]
  -- `|g(1/T)| ≤ C (1/T)^{K−m+1}`
  have hgb : ∀ᶠ T : ℕ in atTop, |g (T : ℝ)⁻¹| ≤ C * ((T : ℝ)⁻¹) ^ (K - m + 1) := by
    filter_upwards [h, eventually_ge_atTop 1] with T hT hT1
    have hx : (0 : ℝ) < (T : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hT1)
    have hxp : (0 : ℝ) < (T : ℝ)⁻¹ ^ (m - 1) := pow_pos hx _
    rw [driftPoly, hsplit, abs_mul, abs_of_pos hxp, div_eq_mul_inv, ← inv_pow,
      show K = (m - 1) + (K - m + 1) by omega, pow_add] at hT
    have : (T : ℝ)⁻¹ ^ (m - 1) * |g (T : ℝ)⁻¹| ≤ (T : ℝ)⁻¹ ^ (m - 1) * (C * (T : ℝ)⁻¹ ^ (K - m + 1)) := by
      calc (T : ℝ)⁻¹ ^ (m - 1) * |g (T : ℝ)⁻¹| ≤ C * ((T : ℝ)⁻¹ ^ (m - 1) * (T : ℝ)⁻¹ ^ (K - m + 1)) := hT
        _ = _ := by ring
    exact le_of_mul_le_mul_left this hxp
  have hlim1 : Tendsto (fun T : ℕ ↦ |g (T : ℝ)⁻¹|) atTop (𝓝 |c m|) := by
    have := ((continuous_abs.comp hgc).tendsto 0).comp tendsto_inv_atTop_nhds_zero_nat
    simpa [hg0] using this
  have hlim2 : Tendsto (fun T : ℕ ↦ C * ((T : ℝ)⁻¹) ^ (K - m + 1)) atTop (𝓝 0) := by
    have hc2 : Continuous (fun x : ℝ ↦ C * x ^ (K - m + 1)) := continuous_const.mul (continuous_pow _)
    have := (hc2.tendsto 0).comp tendsto_inv_atTop_nhds_zero_nat
    have h00 : C * (0 : ℝ) ^ (K - m + 1) = 0 := by rw [zero_pow (by omega), mul_zero]
    rw [h00] at this
    exact this
  have := le_of_tendsto_of_tendsto hlim1 hlim2 hgb
  exact abs_nonpos_iff.mp this

/-- `|y| ≤ (π/2)|e^{iy} − 1|` for `|y| ≤ π` (Jordan's inequality). -/
theorem abs_le_norm_exp_sub_one {y : ℝ} (hy : |y| ≤ π) :
    |y| ≤ π / 2 * ‖Complex.exp (((y : ℝ) : ℂ) * I) - 1‖ := by
  rw [mul_comm ((y : ℝ) : ℂ) I, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_two]
  have hz : |y / 2| ≤ π / 2 := by rw [abs_div, abs_two]; linarith
  have hsin : 2 / π * |y / 2| ≤ |Real.sin (y / 2)| := by
    rcases le_total 0 (y / 2) with h | h
    · rw [abs_of_nonneg h] at hz ⊢
      exact (Real.mul_le_sin h hz).trans (le_abs_self _)
    · rw [abs_of_nonpos h] at hz ⊢
      have := Real.mul_le_sin (neg_nonneg.mpr h) hz
      rw [Real.sin_neg] at this
      exact this.trans (neg_le_abs _)
  have hπ : 0 < π := Real.pi_pos
  rw [abs_div, abs_two] at hsin
  have : 2 / π * (|y| / 2) * (π / 2 * 2) ≤ |Real.sin (y / 2)| * (π / 2 * 2) :=
    mul_le_mul_of_nonneg_right hsin (by positivity)
  have e : 2 / π * (|y| / 2) * (π / 2 * 2) = |y| := by field_simp
  rw [e] at this
  linarith

/-- The clock's limiting phase at order `K`: `exp(−i Σ_{n=2}^K T^{1−n} Σ_p ω_p^{(n)} P_p(0))`, written as
`Σ_p exp(−i a_p(T)) P_p(0)` with `a_p(T) = Σ_{n=2}^K T^{1−n} ω_p^{(n)}`. -/
def driftPhase {H : ℝ → 𝕄} (S : SimpleSpectrum H) (om : ℕ → Fin d → ℝ) (K : ℕ) (T : ℝ) : 𝕄 :=
  ∑ p, Complex.exp (((-driftPoly (fun n ↦ om n p) K T : ℝ) : ℂ) * I) • S.P p 0

/-- The conclusion of Corollary `cor:fixed` (normalform.tex) for a sequence of clocks `V(T)` and evolutions `U(T)`
(at the final time): `‖V(T) − U(T) exp(−i Σ_{n=2}^K T^{1−n} Σ_p ω_p^{(n)} P_p(0))‖ ≤ C T^{-K}` for every `T ≥ 2`. -/
def AllOrderExpansion {H : ℝ → 𝕄} (S : SimpleSpectrum H) (om : ℕ → Fin d → ℝ) (K : ℕ) (V U : ℕ → 𝕄) : Prop :=
  ∃ C : ℝ, ∀ T : ℕ, 2 ≤ T → ‖V T - U T * driftPhase S om K T‖ ≤ C / (T : ℝ) ^ K

/-- `P_r(0) (Σ_p f_p P_p(0) − e·1) P_r(0) = (f_r − e) P_r(0)`, so `|f_r − e| ≤ ‖Σ_p f_p P_p(0) − e·1‖`. -/
theorem SimpleSpectrum.norm_coeff_sub_le {H : ℝ → 𝕄} (S : SimpleSpectrum H) (f : Fin d → ℂ) (e : ℂ)
    (r : Fin d) : ‖f r - e‖ ≤ ‖∑ p, f p • S.P p 0 - e • (1 : 𝕄)‖ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hPP : S.P r 0 * S.P r 0 = S.P r 0 := by rw [S.mul_proj 0 h0, if_pos rfl]
  have hs : S.P r 0 * (∑ p, f p • S.P p 0 - e • (1 : 𝕄)) * S.P r 0 = (f r - e) • S.P r 0 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, S.proj_sandwich_sum, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      hPP, sub_smul]
  calc ‖f r - e‖ = ‖(f r - e) • S.P r 0‖ := by rw [norm_smul, S.norm_proj_zero, mul_one]
    _ = _ := by rw [← hs]
    _ ≤ _ := S.norm_proj_sandwich_le r _

/-- From the expansion and a bound `‖V − e U‖ ≤ B`: every phase `exp(−i a_r)` is within `C/T^K + B` of `e`. -/
theorem norm_phase_sub_le {H : ℝ → 𝕄} {S : SimpleSpectrum H} {om : ℕ → Fin d → ℝ} {K : ℕ} {V U : 𝕄} {T : ℝ}
    {e : ℂ} {A B : ℝ} (hU : star U * U = 1) (hA : ‖V - U * driftPhase S om K T‖ ≤ A) (hB : ‖V - e • U‖ ≤ B)
    (r : Fin d) : ‖Complex.exp (((-driftPoly (fun n ↦ om n r) K T : ℝ) : ℂ) * I) - e‖ ≤ A + B := by
  refine (S.norm_coeff_sub_le (fun p ↦ Complex.exp (((-driftPoly (fun n ↦ om n p) K T : ℝ) : ℂ) * I)) e r).trans ?_
  rw [← norm_unitary_mul hU]
  have e1 : U * (∑ p, Complex.exp (((-driftPoly (fun n ↦ om n p) K T : ℝ) : ℂ) * I) • S.P p 0 - e • (1 : 𝕄)) =
      (V - e • U) - (V - U * driftPhase S om K T) := by
    rw [driftPhase, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]; abel
  rw [e1]
  refine (norm_sub_le _ _).trans ?_
  linarith

/-- If every `|a_r(T)|` is eventually `≤ π/2 · B/T^K` then each coefficient vanishes; the step shared by both
directions "⟹" of Corollary `cor:alltune`. -/
theorem driftPoly_coeff_eq_zero_of_exp {c : ℕ → ℝ} {K : ℕ} {B : ℝ}
    (h : ∀ᶠ T : ℕ in atTop, ‖Complex.exp (((driftPoly c K T : ℝ) : ℂ) * I) - 1‖ ≤ B / (T : ℝ) ^ K) :
    ∀ n ∈ Finset.Icc 2 K, c n = 0 := by
  refine driftPoly_coeff_eq_zero (C := π / 2 * B) ?_
  have hsmall : ∀ᶠ T : ℕ in atTop, |driftPoly c K T| ≤ π := by
    have := (tendsto_driftPoly c K).abs
    rw [abs_zero] at this
    exact this.eventually (ge_mem_nhds Real.pi_pos)
  filter_upwards [h, hsmall] with T hT hs
  calc |driftPoly c K T| ≤ π / 2 * ‖Complex.exp (((driftPoly c K T : ℝ) : ℂ) * I) - 1‖ :=
        abs_le_norm_exp_sub_one hs
    _ ≤ π / 2 * (B / (T : ℝ) ^ K) := mul_le_mul_of_nonneg_left hT (by positivity)
    _ = π / 2 * B / (T : ℝ) ^ K := by ring

/-- `e^{−ia} − e^{−ib} = e^{−ib}(e^{i(b−a)} − 1)`, of norm `|e^{i(b−a)} − 1|`. -/
theorem norm_exp_neg_sub_exp_neg (a b : ℝ) :
    ‖Complex.exp (((-a : ℝ) : ℂ) * I) - Complex.exp (((-b : ℝ) : ℂ) * I)‖ =
      ‖Complex.exp (((b - a : ℝ) : ℂ) * I) - 1‖ := by
  have e : Complex.exp (((-a : ℝ) : ℂ) * I) - Complex.exp (((-b : ℝ) : ℂ) * I) =
      Complex.exp (((-b : ℝ) : ℂ) * I) * (Complex.exp (((b - a : ℝ) : ℂ) * I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- **Corollary `cor:alltune`, modulo a global phase, from Corollary `cor:fixed`.** Given the all-order expansion
`V(T) = U(T) exp(−i Σ_{n=2}^K T^{1−n} Σ_p ω_p^{(n)} P_p(0)) + O(T^{-K})` with `U(T)` unitary,
`min_θ ‖V(T) − e^{iθ} U(T)‖ = O(T^{-K})` iff for each `n = 2, …, K` the drift vector `ω^{(n)}` is constant in `p`. -/
theorem tune_phase_iff_allOrders {H : ℝ → 𝕄} {S : SimpleSpectrum H} {om : ℕ → Fin d → ℝ} {K : ℕ}
    {V U : ℕ → 𝕄} (hexp : AllOrderExpansion S om K V U) (hU : ∀ T, star (U T) * U T = 1) :
    (∃ C : ℝ, ∀ᶠ T : ℕ in atTop,
        (⨅ θ : ℝ, ‖V T - Complex.exp (((θ : ℝ) : ℂ) * I) • U T‖) ≤ C / (T : ℝ) ^ K) ↔
      ∀ n ∈ Finset.Icc 2 K, ∀ p q, om n p = om n q := by
  obtain ⟨C, hC⟩ := hexp
  have hbdd : ∀ T : ℕ, BddBelow (range fun θ : ℝ ↦ ‖V T - Complex.exp (((θ : ℝ) : ℂ) * I) • U T‖) := fun T ↦
    ⟨0, by rintro _ ⟨θ, rfl⟩; exact norm_nonneg _⟩
  constructor
  · rintro ⟨C', hC'⟩ n hn p q
    have h := driftPoly_coeff_eq_zero_of_exp (c := fun n ↦ om n q - om n p) (K := K) (B := 2 * (C + C' + 1)) ?_ n hn
    · simp only at h; linarith
    filter_upwards [hC', eventually_ge_atTop 2] with T hT hT2
    have hTpos : (0 : ℝ) < T := by exact_mod_cast (lt_of_lt_of_le two_pos hT2)
    obtain ⟨θ, hθ⟩ := exists_lt_of_ciInf_lt
      (lt_of_le_of_lt hT (lt_add_of_pos_right _ (by positivity : (0 : ℝ) < 1 / (T : ℝ) ^ K)))
    have hr : ∀ r, ‖Complex.exp (((-driftPoly (fun n ↦ om n r) K T : ℝ) : ℂ) * I) -
        Complex.exp (((θ : ℝ) : ℂ) * I)‖ ≤ C / (T : ℝ) ^ K + (C' / (T : ℝ) ^ K + 1 / (T : ℝ) ^ K) :=
      fun r ↦ norm_phase_sub_le (hU T) (hC T hT2) hθ.le r
    rw [driftPoly_sub, ← norm_exp_neg_sub_exp_neg]
    calc _ ≤ ‖Complex.exp (((-driftPoly (fun n ↦ om n p) K T : ℝ) : ℂ) * I) - Complex.exp (((θ : ℝ) : ℂ) * I)‖ +
          ‖Complex.exp (((-driftPoly (fun n ↦ om n q) K T : ℝ) : ℂ) * I) - Complex.exp (((θ : ℝ) : ℂ) * I)‖ := by
          refine (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp (((θ : ℝ) : ℂ) * I)) _).trans ?_
          rw [norm_sub_rev (Complex.exp (((θ : ℝ) : ℂ) * I))]
      _ ≤ 2 * (C / (T : ℝ) ^ K + (C' / (T : ℝ) ^ K + 1 / (T : ℝ) ^ K)) := by
          have := add_le_add (hr p) (hr q); linarith
      _ = 2 * (C + C' + 1) / (T : ℝ) ^ K := by ring
  · intro heq
    obtain ⟨α, hα⟩ : ∃ α : ℕ → ℝ, ∀ T : ℕ, driftPhase S om K T =
        Complex.exp (((-α T : ℝ) : ℂ) * I) • (1 : 𝕄) := by
      by_cases hd : d = 0
      · subst hd; exact ⟨fun _ ↦ 0, fun _ ↦ Subsingleton.elim _ _⟩
      · set p₀ : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
        refine ⟨fun T ↦ driftPoly (fun n ↦ om n p₀) K T, fun T ↦ ?_⟩
        have hp : ∀ p, driftPoly (fun n ↦ om n p) K T = driftPoly (fun n ↦ om n p₀) K T := fun p ↦
          Finset.sum_congr rfl fun n hn ↦ by
            change om n p * _ = om n p₀ * _
            rw [heq n hn p p₀]
        rw [driftPhase]
        simp_rw [hp]
        rw [← Finset.smul_sum, S.sum_proj 0 (left_mem_Icc.mpr zero_le_one)]
    refine ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop 2] with T hT2
    refine (ciInf_le (hbdd T) (-α T)).trans ?_
    have e : V T - Complex.exp (((-α T : ℝ) : ℂ) * I) • U T = V T - U T * driftPhase S om K T := by
      rw [hα, Matrix.mul_smul, Matrix.mul_one]
    rw [e]
    exact hC T hT2

/-- **Corollary `cor:alltune`, no phase, from Corollary `cor:fixed`.** Given the all-order expansion with `U(T)`
unitary, `‖V(T) − U(T)‖ = O(T^{-K})` iff `ω_p^{(n)} = 0` for every `p` and every `n = 2, …, K`. -/
theorem tune_exact_iff_allOrders {H : ℝ → 𝕄} {S : SimpleSpectrum H} {om : ℕ → Fin d → ℝ} {K : ℕ}
    {V U : ℕ → 𝕄} (hexp : AllOrderExpansion S om K V U) (hU : ∀ T, star (U T) * U T = 1) :
    (∃ C : ℝ, ∀ᶠ T : ℕ in atTop, ‖V T - U T‖ ≤ C / (T : ℝ) ^ K) ↔
      ∀ n ∈ Finset.Icc 2 K, ∀ p, om n p = 0 := by
  obtain ⟨C, hC⟩ := hexp
  constructor
  · rintro ⟨C', hC'⟩ n hn p
    have h := driftPoly_coeff_eq_zero_of_exp (c := fun n ↦ -om n p) (K := K) (B := C + C') ?_ n hn
    · simp only at h; linarith
    filter_upwards [hC', eventually_ge_atTop 2] with T hT hT2
    have hr := norm_phase_sub_le (e := 1) (B := C' / (T : ℝ) ^ K) (hU T) (hC T hT2) (by rw [one_smul]; exact hT) p
    have e : driftPoly (fun n ↦ -om n p) K T = -driftPoly (fun n ↦ om n p) K T := by
      simp only [driftPoly, neg_mul, Finset.sum_neg_distrib]
    rw [e]
    calc _ ≤ C / (T : ℝ) ^ K + C' / (T : ℝ) ^ K := hr
      _ = (C + C') / (T : ℝ) ^ K := by ring
  · intro h0
    have hα : ∀ T : ℕ, driftPhase S om K T = 1 := fun T ↦ by
      have hp : ∀ p, driftPoly (fun n ↦ om n p) K T = 0 := fun p ↦
        Finset.sum_eq_zero fun n hn ↦ by
          change om n p * _ = 0
          rw [h0 n hn p, zero_mul]
      rw [driftPhase]
      simp_rw [hp, neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
      exact S.sum_proj 0 (left_mem_Icc.mpr zero_le_one)
    refine ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop 2] with T hT2
    have := hC T hT2
    rwa [hα, Matrix.mul_one] at this

/-- `driftPoly c 2 T = c₂/T`. -/
theorem driftPoly_two (c : ℕ → ℝ) (T : ℝ) : driftPoly c 2 T = c 2 * T⁻¹ := by
  simp [driftPoly]

/-- **`ω^{(2)}` is the drift vector of Theorem `thm:drift` (normalform.tex, §15b).** If the tuned clock has both the
expansion of Theorem `thm:drift` (`DriftExpansion`) and the all-order expansion of Corollary `cor:fixed` at `K = 2`
with drift vector `ω^{(2)}`, then `ω_p^{(2)} = ω_p` for every `p`. -/
theorem drift_eq_of_expansions {H : ℝ → 𝕄} {S : SimpleSpectrum H} {φ χ : ℝ → ℝ} {om : ℕ → Fin d → ℝ}
    (hdrift : DriftExpansion H S φ χ) (U : ℕ → ℝ → 𝕄)
    (hU : ∀ T : ℕ, IsEvolution (fun t ↦ H (t / T)) (U T) 0 T)
    (hexp : AllOrderExpansion S om 2 (tunedClock H φ χ) (fun T ↦ U T T)) (p : Fin d) :
    om 2 p = drift H S φ χ p := by
  obtain ⟨C, -, hC⟩ := hdrift
  obtain ⟨C', hC'⟩ := hexp
  set M := ∑ q, ((drift H S φ χ q : ℝ) : ℂ) • S.P q 0 with hM
  have key := driftPoly_coeff_eq_zero (c := fun _ ↦ drift H S φ χ p - om 2 p) (K := 2)
    (C := C + C' + om 2 p ^ 2) ?_ 2 (by simp)
  · simp only at key; linarith
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop ⌈|om 2 p|⌉₊] with T hT2 hTc
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (lt_of_lt_of_le two_pos hT2)
  have hunit : star (U T T) * U T T = 1 := (hU T).2.2.1 T (right_mem_Icc.mpr (Nat.cast_nonneg T))
  set c : ℂ := (((1 / (T : ℝ)) : ℝ) : ℂ) with hc
  set f : Fin d → ℂ := fun q ↦ Complex.exp (((-driftPoly (fun n ↦ om n q) 2 T : ℝ) : ℂ) * I) with hf
  -- `Σ_q (f_q + c i ω_q) P_q(0) − 1 = −((1 − c i M) − driftPhase)`
  have hX : ‖∑ q, (f q + c * (I * ((drift H S φ χ q : ℝ) : ℂ))) • S.P q 0 - (1 : ℂ) • (1 : 𝕄)‖ ≤
      (C + C') / (T : ℝ) ^ 2 := by
    have e : ∑ q, (f q + c * (I * ((drift H S φ χ q : ℝ) : ℂ))) • S.P q 0 - (1 : ℂ) • (1 : 𝕄) =
        -((1 - c • (I • M)) - driftPhase S om 2 T) := by
      simp only [add_smul, Finset.sum_add_distrib, one_smul, driftPhase, hM, Finset.smul_sum, smul_smul, hf]
      abel
    rw [e, norm_neg, ← norm_unitary_mul hunit]
    have e2 : U T T * ((1 - c • (I • M)) - driftPhase S om 2 T) =
        (tunedClock H φ χ T - U T T * driftPhase S om 2 T) - (tunedClock H φ χ T - U T T * (1 - c • (I • M))) := by
      rw [Matrix.mul_sub]; abel
    rw [e2]
    refine (norm_sub_le _ _).trans ?_
    have := add_le_add (hC' T hT2) (hC T hT2 (U T) (hU T))
    calc _ ≤ C' / (T : ℝ) ^ 2 + C / (T : ℝ) ^ 2 := this
      _ = (C + C') / (T : ℝ) ^ 2 := by ring
  have hr := (S.norm_coeff_sub_le (fun q ↦ f q + c * (I * ((drift H S φ χ q : ℝ) : ℂ))) 1 p).trans hX
  simp only at hr
  -- `f_p = exp(x)`, `x = −i ω_p^{(2)}/T`, and `|e^x − 1 − x| ≤ |x|²`
  set x : ℂ := -(c * (I * ((om 2 p : ℝ) : ℂ))) with hx
  have hfx : f p = Complex.exp x := by
    rw [hf]; simp only [driftPoly_two]; congr 1; rw [hx, hc]; push_cast; ring
  have hxn : ‖x‖ = |om 2 p| / T := by
    rw [hx, norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul, hc, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (T : ℝ))]
    ring
  have hrem : ‖Complex.exp x - 1 - x‖ ≤ om 2 p ^ 2 / (T : ℝ) ^ 2 := by
    have hsmall : ‖x‖ ≤ 1 := by
      rw [hxn, div_le_one hTpos]
      exact (Nat.le_ceil _).trans (by exact_mod_cast hTc)
    refine (Complex.norm_exp_sub_one_sub_id_le hsmall).trans (le_of_eq ?_)
    rw [hxn, div_pow, sq_abs]
  have hsplit : f p + c * (I * ((drift H S φ χ p : ℝ) : ℂ)) - 1 =
      (Complex.exp x - 1 - x) + c * I * (((drift H S φ χ p - om 2 p : ℝ) : ℂ)) := by
    rw [hfx, hx]; push_cast; ring
  have hlin : ‖c * I * (((drift H S φ χ p - om 2 p : ℝ) : ℂ))‖ =
      |driftPoly (fun _ ↦ drift H S φ χ p - om 2 p) 2 T| := by
    rw [driftPoly_two, norm_mul, norm_mul, Complex.norm_I, mul_one, hc, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (T : ℝ)),
      abs_of_pos (inv_pos.mpr hTpos)]
    ring
  rw [← hlin]
  have h3 : ‖c * I * (((drift H S φ χ p - om 2 p : ℝ) : ℂ))‖ ≤
      ‖f p + c * (I * ((drift H S φ χ p : ℝ) : ℂ)) - 1‖ + ‖Complex.exp x - 1 - x‖ := by
    rw [hsplit]
    calc _ = ‖((Complex.exp x - 1 - x) + c * I * (((drift H S φ χ p - om 2 p : ℝ) : ℂ))) -
          (Complex.exp x - 1 - x)‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
  calc _ ≤ _ := h3
    _ ≤ (C + C') / (T : ℝ) ^ 2 + om 2 p ^ 2 / (T : ℝ) ^ 2 := add_le_add hr hrem
    _ = (C + C' + om 2 p ^ 2) / (T : ℝ) ^ 2 := by ring

/-! ## Corollary `cor:fixed` from the normal form (Theorem `thm:nf`) and Theorem 1 -/

/-- `∫₀¹ (λ + Σ_{n∈F} a_n γ_n) = ∫₀¹ λ + Σ_{n∈F} a_n ∫₀¹ γ_n` for functions continuous on `[0, 1]`. -/
theorem integral_add_sum_mul {lam : ℝ → ℝ} {γ : ℕ → ℝ → ℝ} (F : Finset ℕ) (a : ℕ → ℝ)
    (hlam : ContinuousOn lam (Icc 0 1)) (hγ : ∀ n, ContinuousOn (γ n) (Icc 0 1)) :
    ∫ s in (0 : ℝ)..1, (lam s + ∑ n ∈ F, a n * γ n s) =
      (∫ s in (0 : ℝ)..1, lam s) + ∑ n ∈ F, a n * ∫ s in (0 : ℝ)..1, γ n s := by
  have hi : ∀ n, IntervalIntegrable (γ n) volume 0 1 := fun n ↦ (hγ n).intervalIntegrable_of_Icc zero_le_one
  have hm : ∀ n, ContinuousOn (fun s ↦ a n * γ n s) (Icc 0 1) := fun n ↦ continuousOn_const.mul (hγ n)
  have hsc : ContinuousOn (fun s ↦ ∑ n ∈ F, a n * γ n s) (Icc 0 1) := continuousOn_finset_sum F fun n _ ↦ hm n
  rw [intervalIntegral.integral_add (hlam.intervalIntegrable_of_Icc zero_le_one)
    (hsc.intervalIntegrable_of_Icc zero_le_one),
    intervalIntegral.integral_finset_sum fun n _ ↦ (hi n).const_mul (a n)]
  simp only [intervalIntegral.integral_const_mul]

/-- `T Σ_{n=1}^K T^{-n} ω_n = Σ_{n=2}^K T^{1−n} ω_n` when `ω_1 = 0`. -/
theorem mul_sum_inv_pow_eq_driftPoly {c : ℕ → ℝ} {K : ℕ} {T : ℝ} (hT : T ≠ 0) (hc1 : c 1 = 0) :
    T * ∑ n ∈ Finset.Icc 1 K, T⁻¹ ^ n * c n = driftPoly c K T := by
  rw [Finset.mul_sum, driftPoly]
  by_cases hK : 1 ≤ K
  · have hIcc : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), hc1, mul_zero, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    rw [show n = (n - 1) + 1 by omega, pow_succ]
    simp only [Nat.add_sub_cancel]
    field_simp
  · have h1 : Finset.Icc 1 K = ∅ := Finset.Icc_eq_empty (by omega)
    have h2 : Finset.Icc 2 K = ∅ := Finset.Icc_eq_empty (by omega)
    rw [h1, h2, Finset.sum_empty, Finset.sum_empty]

/-- **Corollary `cor:fixed` from the normal form and Theorem 1.** Data, for every `T`: slow-time evolutions `Y_T` of
`T·H` and `Y_{K,T}` of `T·H_{K,T}` on `[0, 1]`; `C¹` unitary frames `W_T` (for `H_K`) and `W⁰_T` (for `H`) with
`W_T(0) = W⁰_T(0) = 1` and `W_T(1) = W⁰_T(1)` (flat ends: `G_T(0) = G_T(1) = 1`, `A(0) = 1`); the normal-form bounds
(Theorem `thm:nf` for `H_K` and for `H`): the gauged generators are within `c T^{-(K+1)}` of
`Σ_p (λ_p + Σ_{n=1}^K T^{-n} γ_{n,p}) P_p(0)`, resp. with `γ⁰`; Theorem 1 at flat ends: `‖V(T) − Y_{K,T}(1)‖ ≤ C T^{-K}`;
and `ω^{(1)} = 0`. Then the clock has the all-order expansion with drift numbers `ω_p^{(n)} = ∫₀¹ (γ_{n,p} − γ⁰_{n,p})`:
`‖V(T) − Y_T(1) exp(−i Σ_{n=2}^K T^{1−n} Σ_p ω_p^{(n)} P_p(0))‖ ≤ (C + 2c) T^{-K}`. -/
theorem cor_fixed_of_normalForm {H : ℝ → 𝕄} (S : SimpleSpectrum H) {K : ℕ} {V : ℕ → 𝕄} {HK : ℕ → ℝ → 𝕄}
    {Y YK W W' W0 W0' : ℕ → ℝ → 𝕄}
    (hY : ∀ T : ℕ, IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • H s) (Y T) 0 1)
    (hYK : ∀ T : ℕ, IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • HK T s) (YK T) 0 1)
    (hHc : ContinuousOn H (Icc 0 1)) (hHKc : ∀ T, ContinuousOn (HK T) (Icc 0 1))
    (hW : ∀ T, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (W T) (W' T s) (Icc 0 1) s)
    (hW'c : ∀ T, ContinuousOn (W' T) (Icc 0 1))
    (hWu : ∀ T, ∀ s ∈ Icc (0 : ℝ) 1, star (W T s) * W T s = 1)
    (hWu' : ∀ T, ∀ s ∈ Icc (0 : ℝ) 1, W T s * star (W T s) = 1)
    (hW0 : ∀ T, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (W0 T) (W0' T s) (Icc 0 1) s)
    (hW0'c : ∀ T, ContinuousOn (W0' T) (Icc 0 1))
    (hW0u : ∀ T, ∀ s ∈ Icc (0 : ℝ) 1, star (W0 T s) * W0 T s = 1)
    (hW0u' : ∀ T, ∀ s ∈ Icc (0 : ℝ) 1, W0 T s * star (W0 T s) = 1)
    (hWstart : ∀ T, W T 0 = 1) (hW0start : ∀ T, W0 T 0 = 1) (hWend : ∀ T, W T 1 = W0 T 1)
    {lam : Fin d → ℝ → ℝ} {γ γ0 : ℕ → Fin d → ℝ → ℝ} (hlam : ∀ p, ContinuousOn (lam p) (Icc 0 1))
    (hγ : ∀ n p, ContinuousOn (γ n p) (Icc 0 1)) (hγ0 : ∀ n p, ContinuousOn (γ0 n p) (Icc 0 1))
    {c C : ℝ}
    (hNF : ∀ T : ℕ, 2 ≤ T → ∀ s ∈ Icc (0 : ℝ) 1,
      ‖gaugedGen (HK T) (W T) (W' T) T s -
          (∑ p, ((lam p s + ∑ n ∈ Finset.Icc 1 K, (T : ℝ)⁻¹ ^ n * γ n p s : ℝ) : ℂ) • S.P p 0 : 𝕄)‖ ≤
        c / (T : ℝ) ^ (K + 1) ∧
      ‖gaugedGen H (W0 T) (W0' T) T s -
          (∑ p, ((lam p s + ∑ n ∈ Finset.Icc 1 K, (T : ℝ)⁻¹ ^ n * γ0 n p s : ℝ) : ℂ) • S.P p 0 : 𝕄)‖ ≤
        c / (T : ℝ) ^ (K + 1))
    (hthm1 : ∀ T : ℕ, 2 ≤ T → ‖V T - YK T 1‖ ≤ C / (T : ℝ) ^ K)
    (hω1 : ∀ p, ∫ s in (0 : ℝ)..1, γ 1 p s = ∫ s in (0 : ℝ)..1, γ0 1 p s) :
    ∀ T : ℕ, 2 ≤ T →
      ‖V T - Y T 1 * driftPhase S (fun n p ↦ ∫ s in (0 : ℝ)..1, (γ n p s - γ0 n p s)) K T‖ ≤
        (C + 2 * c) / (T : ℝ) ^ K := by
  intro T hT2
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (lt_of_lt_of_le two_pos hT2)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hQh : ∀ p, (S.P p 0).IsHermitian := fun p ↦ S.proj_herm 0 h0 p
  have hQ : ∀ p q, S.P p 0 * S.P q 0 = if p = q then S.P p 0 else 0 := S.mul_proj 0 h0
  have hsum : ∑ p, S.P p 0 = 1 := S.sum_proj 0 h0
  have hgc : ∀ p, ContinuousOn (fun s ↦ lam p s + ∑ n ∈ Finset.Icc 1 K, (T : ℝ)⁻¹ ^ n * γ n p s) (Icc 0 1) :=
    fun p ↦ (hlam p).add (continuousOn_finset_sum _ fun n _ ↦ continuousOn_const.mul (hγ n p))
  have hg0c : ∀ p, ContinuousOn (fun s ↦ lam p s + ∑ n ∈ Finset.Icc 1 K, (T : ℝ)⁻¹ ^ n * γ0 n p s) (Icc 0 1) :=
    fun p ↦ (hlam p).add (continuousOn_finset_sum _ fun n _ ↦ continuousOn_const.mul (hγ0 n p))
  obtain ⟨E, hE⟩ : ∃ E : 𝕄, E = ∑ p, Complex.exp (((-((T : ℝ) * ∫ s in (0 : ℝ)..1,
      (lam p s + ∑ n ∈ Finset.Icc 1 K, (T : ℝ)⁻¹ ^ n * γ n p s)) : ℝ) : ℂ) * I) • S.P p 0 := ⟨_, rfl⟩
  obtain ⟨E0, hE0⟩ : ∃ E0 : 𝕄, E0 = ∑ p, Complex.exp (((-((T : ℝ) * ∫ s in (0 : ℝ)..1,
      (lam p s + ∑ n ∈ Finset.Icc 1 K, (T : ℝ)⁻¹ ^ n * γ0 n p s)) : ℝ) : ℂ) * I) • S.P p 0 := ⟨_, rfl⟩
  set om : ℕ → Fin d → ℝ := fun n p ↦ ∫ s in (0 : ℝ)..1, (γ n p s - γ0 n p s) with hom
  -- the two normal forms, solved exactly
  have hK1 : ‖YK T 1 - W T 1 * E * star (W T 0)‖ ≤ c / (T : ℝ) ^ K := by
    apply gauge_transfer (HK := HK T) (Y := YK T) (W := W T) (W' := W' T) (T := T) (b := c / (T : ℝ) ^ K) (E := E)
      hTpos (hYK T) (hHKc T) (hW T) (hW'c T) (hWu T) (hWu' T)
    intro hLc hZ
    have key := normalForm_exact_diag (Q := fun p ↦ S.P p 0)
      (g := fun p s ↦ lam p s + ∑ n ∈ Finset.Icc 1 K, (T : ℝ)⁻¹ ^ n * γ n p s)
      (L := gaugedGen (HK T) (W T) (W' T) T) (Z := fun s ↦ star (W T s) * YK T s * W T 0) (T := T) (c := c)
      (K := K) hQh hQ hsum hgc hTpos hLc hZ (fun s hs ↦ (hNF T hT2 s hs).1)
    rw [hE]; exact key
  have hK0 : ‖Y T 1 - W0 T 1 * E0 * star (W0 T 0)‖ ≤ c / (T : ℝ) ^ K := by
    apply gauge_transfer (HK := H) (Y := Y T) (W := W0 T) (W' := W0' T) (T := T) (b := c / (T : ℝ) ^ K)
      (E := E0) hTpos (hY T) hHc (hW0 T) (hW0'c T) (hW0u T) (hW0u' T)
    intro hLc hZ
    have key := normalForm_exact_diag (Q := fun p ↦ S.P p 0)
      (g := fun p s ↦ lam p s + ∑ n ∈ Finset.Icc 1 K, (T : ℝ)⁻¹ ^ n * γ0 n p s)
      (L := gaugedGen H (W0 T) (W0' T) T) (Z := fun s ↦ star (W0 T s) * Y T s * W0 T 0) (T := T) (c := c)
      (K := K) hQh hQ hsum hg0c hTpos hLc hZ (fun s hs ↦ (hNF T hT2 s hs).2)
    rw [hE0]; exact key
  rw [hWstart, star_one, Matrix.mul_one] at hK1
  rw [hW0start, star_one, Matrix.mul_one] at hK0
  -- `E = E⁰ · driftPhase`
  have hphase : ∀ p, (T : ℝ) * ∫ s in (0 : ℝ)..1, (lam p s + ∑ n ∈ Finset.Icc 1 K, (T : ℝ)⁻¹ ^ n * γ n p s) =
      (T : ℝ) * (∫ s in (0 : ℝ)..1, (lam p s + ∑ n ∈ Finset.Icc 1 K, (T : ℝ)⁻¹ ^ n * γ0 n p s)) +
        driftPoly (fun n ↦ om n p) K T := by
    intro p
    rw [integral_add_sum_mul _ _ (hlam p) (hγ · p), integral_add_sum_mul _ _ (hlam p) (hγ0 · p),
      ← mul_sum_inv_pow_eq_driftPoly hTpos.ne' (by
        rw [hom]; simp only
        rw [intervalIntegral.integral_sub ((hγ 1 p).intervalIntegrable_of_Icc zero_le_one)
          ((hγ0 1 p).intervalIntegrable_of_Icc zero_le_one), hω1 p, sub_self])]
    have hsub : ∀ n, om n p = (∫ s in (0 : ℝ)..1, γ n p s) - ∫ s in (0 : ℝ)..1, γ0 n p s := fun n ↦
      intervalIntegral.integral_sub ((hγ n p).intervalIntegrable_of_Icc zero_le_one)
        ((hγ0 n p).intervalIntegrable_of_Icc zero_le_one)
    simp only [hsub, mul_sub, Finset.sum_sub_distrib]
    ring
  have hEE : E = E0 * driftPhase S om K T := by
    rw [hE, hE0, driftPhase, sum_smul_mul_sum_smul (Q := fun p ↦ S.P p 0) hQ]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Complex.exp_add, hphase p]
    congr 2
    push_cast; ring
  have hDu : ‖driftPhase S om K T‖ ≤ 1 :=
    norm_le_one_of_star_mul_self (star_mul_phaseSum (Q := fun p ↦ S.P p 0) hQh hQ hsum _)
  -- assemble
  have e : V T - Y T 1 * driftPhase S om K T =
      (V T - YK T 1) + (YK T 1 - W T 1 * E) + (W0 T 1 * E0 - Y T 1) * driftPhase S om K T := by
    rw [hEE, hWend, Matrix.sub_mul, ← Matrix.mul_assoc]; abel
  rw [e]
  calc _ ≤ ‖V T - YK T 1‖ + ‖YK T 1 - W T 1 * E‖ + ‖(W0 T 1 * E0 - Y T 1) * driftPhase S om K T‖ :=
        norm_add₃_le
    _ ≤ C / (T : ℝ) ^ K + c / (T : ℝ) ^ K + c / (T : ℝ) ^ K := by
        refine add_le_add (add_le_add (hthm1 T hT2) hK1) ((norm_mul_le _ _).trans ?_)
        rw [norm_sub_rev]
        exact (mul_le_of_le_one_right (norm_nonneg _) hDu).trans hK0
    _ = (C + 2 * c) / (T : ℝ) ^ K := by ring

/-- **Corollary `cor:alltune` from the normal form and Theorem 1** (the hypotheses of `cor_fixed_of_normalForm`):
`O(T^{-K})` modulo a global phase iff each `ω^{(n)} = ∫(γ_n − γ⁰_n)` is constant in `p`. -/
theorem allOrderExpansion_of_normalForm {H : ℝ → 𝕄} {S : SimpleSpectrum H} {K : ℕ} {V : ℕ → 𝕄} {Y : ℕ → ℝ → 𝕄}
    {om : ℕ → Fin d → ℝ} {B : ℝ}
    (h : ∀ T : ℕ, 2 ≤ T → ‖V T - Y T 1 * driftPhase S om K T‖ ≤ B / (T : ℝ) ^ K) :
    AllOrderExpansion S om K V (fun T ↦ Y T 1) :=
  ⟨B, h⟩

/-! ## Theorem 1 at flat ends, in slow time (the input `hthm1` of `cor_fixed_of_normalForm`) -/

/-- **Fast to slow time.** If `U` evolves `t ↦ G(t/T)` on `[0, T]`, then `s ↦ U(Ts)` evolves `s ↦ T·G(s)` on `[0, 1]`. -/
theorem isEvolution_slow {G U : ℝ → 𝕄} {T : ℝ} (hT : 0 < T) (hU : IsEvolution (fun t ↦ G (t / T)) U 0 T) :
    IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • G s) (fun s ↦ U (T * s)) 0 1 := by
  obtain ⟨hUc, hU0, hUu, S, hS, hUd⟩ := hU
  have hmaps : MapsTo (fun s : ℝ ↦ T * s) (Icc (0 : ℝ) 1) (Icc 0 T) := fun s hs ↦
    ⟨mul_nonneg hT.le hs.1, by nlinarith [hs.2]⟩
  refine ⟨hUc.comp (continuous_const.mul continuous_id).continuousOn hmaps, by simp [hU0],
    fun s hs ↦ hUu _ (hmaps hs), (fun t ↦ t / T) '' S, hS.image _, fun s hs hsS ↦ ?_⟩
  have hTs : T * s ∉ S := fun h ↦ hsS ⟨T * s, h, by field_simp⟩
  have hd := (hUd (T * s) (hmaps hs) hTs).scomp s ((hasDerivWithinAt_id s (Icc 0 1)).const_mul T) hmaps
  refine hd.congr_deriv ?_
  have e : T * s / T = s := by field_simp
  simp only [mul_one, e, Matrix.smul_mul]
  rw [← Complex.coe_smul, smul_smul, smul_smul]
  congr 1
  ring

/-- `clock_sub_evolution_flat_of_isUnit` with the constants explicit: `C` of the half-step bound of Theorem 1 and `C'`
of the flat end factors give `C + 2C'`. -/
theorem clock_sub_evolution_flat_of_const (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s))) (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0) (K : ℕ)
    {C C' : ℝ} (hC'0 : 0 ≤ C')
    (hC : ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄,
      IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T →
      ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) -
        (evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T))) * U T *
          (star (U (1 / 2)) * evol (H 0) (1 / 2))‖ ≤ C / T ^ K)
    (hC' : ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄,
      IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T →
      ‖star (U (1 / 2)) * evol (H 0) (1 / 2) - 1‖ ≤ C' / (T : ℝ) ^ (K + 1) ∧
      ‖evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T)) - 1‖ ≤ C' / (T : ℝ) ^ (K + 1)) :
    ∀ T : ℕ, 2 ≤ T → ∀ Y : ℝ → 𝕄,
      IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • corrGen H (PhiOn (Icc 0 1) H) K (1 / T) s) Y 0 1 →
      ‖roundedClock H T - Y 1‖ ≤ (C + 2 * C') / (T : ℝ) ^ K := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hΦsm := contDiffOn_PhiOn_of_isUnit hD H hunit hsm
  have hΦh := PhiOn_isHermitian_of_isUnit H hH hunit
  intro T hT2 Y hY
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (lt_of_lt_of_le two_pos hT2)
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (le_trans one_le_two hT2)
  set G : ℝ → 𝕄 := corrGen H (PhiOn (Icc 0 1) H) K (1 / T) with hGdef
  have hGc : ContinuousOn G (Icc 0 1) := by
    rw [hGdef]; unfold corrGen
    exact (hsm.add (ContDiffOn.sum fun n _ ↦ (hΦsm n).const_smul _)).continuousOn
  have hGh : ∀ s ∈ Icc (0 : ℝ) 1, (G s).IsHermitian := by
    intro s hs
    rw [hGdef]; unfold corrGen
    refine (hH s hs).add ?_
    change (∑ n ∈ Finset.Icc 1 K, ((1 / (T : ℝ)) ^ n) • PhiOn (Icc 0 1) H n s)ᴴ = _
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [conjTranspose_smul, (hΦh n s hs).eq, star_trivial]
  have hdivmaps : MapsTo (fun t : ℝ ↦ t / T) (Icc (0 : ℝ) T) (Icc 0 1) := fun t ht ↦
    ⟨div_nonneg ht.1 hTpos.le, (div_le_one hTpos).mpr ht.2⟩
  have hGTc : ContinuousOn (fun t ↦ G (t / T)) (Icc 0 T) :=
    hGc.comp (continuous_id.div_const _).continuousOn hdivmaps
  obtain ⟨U, hU, -⟩ := exists_unique_evolution (fun t ↦ G (t / T)) T hTpos
    (fun t ht ↦ hGh _ (hdivmaps ht)) (UnitaryProducts.Prose.regulated_of_continuousOn hGTc)
  -- `Y(1) = U(T)`: both are slow-time evolutions of `T·G`
  have hYU : ‖Y 1 - U T‖ ≤ 0 := by
    have hUs := isEvolution_slow hTpos hU
    have hTGc : ContinuousOn (fun s ↦ ((T : ℝ) : ℂ) • G s) (Icc 0 1) := hGc.const_smul _
    have h := UnitaryProducts.Paper.duhamel zero_le_one (UnitaryProducts.Prose.regulated_of_continuousOn hTGc)
      (UnitaryProducts.Prose.regulated_of_continuousOn hTGc) hY hUs
    simpa using h
  have hYU' : Y 1 = U T := sub_eq_zero.mp (norm_le_zero_iff.mp hYU)
  have hB := hC T hT2 U hU
  obtain ⟨hF0, hF1⟩ := hC' T hT2 U hU
  set F0 := star (U (1 / 2)) * evol (H 0) (1 / 2) with hF0def
  set F1 := evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T)) with hF1def
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) T := ⟨by norm_num, by linarith⟩
  have hUT : ‖U T‖ ≤ 1 := norm_le_one_of_star_mul_self (hU.2.2.1 T (right_mem_Icc.mpr hTpos.le))
  have hF0n : ‖F0‖ ≤ 1 := by
    refine (norm_mul_le _ _).trans ?_
    rw [norm_star]
    have h1 := norm_le_one_of_star_mul_self (hU.2.2.1 _ hhalf)
    have h2 := norm_le_one_of_star_mul_self
      (Unitary.star_mul_self_of_mem (evol_mem_unitary (hH 0 (left_mem_Icc.mpr zero_le_one)) (1 / 2)))
    nlinarith [norm_nonneg (U (1 / 2)), norm_nonneg (evol (H 0) (1 / 2))]
  rw [hYU']
  have e : roundedClock H T - U T = (roundedClock H T - F1 * U T * F0) + ((F1 - 1) * U T * F0 + U T * (F0 - 1)) := by
    noncomm_ring
  rw [e]
  have hpow : C' / (T : ℝ) ^ (K + 1) ≤ C' / (T : ℝ) ^ K := by
    gcongr
    · exact hT1
    · omega
  calc _ ≤ ‖roundedClock H T - F1 * U T * F0‖ + (‖F1 - 1‖ * ‖U T‖ * ‖F0‖ + ‖U T‖ * ‖F0 - 1‖) := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans (add_le_add ?_ (norm_mul_le _ _))))
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ C / (T : ℝ) ^ K + (C' / (T : ℝ) ^ (K + 1) * 1 * 1 + 1 * (C' / (T : ℝ) ^ (K + 1))) := by
        have hB' : ‖roundedClock H T - F1 * U T * F0‖ ≤ C / (T : ℝ) ^ K := hB
        gcongr
    _ ≤ C / (T : ℝ) ^ K + (C' / (T : ℝ) ^ K + C' / (T : ℝ) ^ K) := by
        rw [mul_one, mul_one, one_mul]; gcongr
    _ = (C + 2 * C') / (T : ℝ) ^ K := by ring

/-- **Theorem 1 at flat ends, slow time.** For `H` `C^∞` and Hermitian on `[0, 1]`, non-aliased (`S(ad_{H(s)})`
invertible), with all derivatives of order `≥ 1` vanishing at `0` and `1`: for every `K` there is `C` with
`‖V(T) − Y(1)‖ ≤ C T^{-K}` for every `T ≥ 2` and every slow-time evolution `Y` of `T·H_K` on `[0, 1]`
(`H_K = corrGen H Φ K (1/T)`, the corrected family), where `V(T)` is the rounded clock with its end factors. -/
theorem clock_sub_evolution_flat_of_isUnit (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s))) (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → ∀ Y : ℝ → 𝕄,
      IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • corrGen H (PhiOn (Icc 0 1) H) K (1 / T) s) Y 0 1 →
      ‖roundedClock H T - Y 1‖ ≤ C / (T : ℝ) ^ K := by
  obtain ⟨-, -, -, -, hall⟩ := thm_all_full_of_isUnit H hH hunit hsm
  obtain ⟨C, hC0, hC⟩ := hall K
  obtain ⟨C', hC'0, hC'⟩ := end_factors_sub_one_le_flat_of_isUnit H hH hunit hsm hflat0 hflat1 K
  exact ⟨C + 2 * C', by positivity, clock_sub_evolution_flat_of_const H hH hunit hsm hflat0 hflat1 K hC'0
    (fun T hT U hU ↦ (hC T hT U hU).2.1) hC'⟩

/-- **Corollary `cor:fixed` for the rounded clock, from Theorem 1 and the normal form.** `H` `C^∞`, Hermitian,
non-aliased on `[0, 1]`, flat at both ends; `H_{K,T} = corrGen H Φ K (1/T)` (Theorem 1's corrected family). Given the
normal-form data of `cor_fixed_of_normalForm` for `H_{K,T}` and `H` (Theorem `thm:nf`, not formalized) and
`ω^{(1)} = 0`, the clock has the all-order expansion `AllOrderExpansion` with `ω_p^{(n)} = ∫₀¹ (γ_{n,p} − γ⁰_{n,p})`. -/
theorem cor_fixed_flat_of_normalForm {H : ℝ → 𝕄} (S : SimpleSpectrum H)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s)))
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0) {K : ℕ}
    {Y YK W W' W0 W0' : ℕ → ℝ → 𝕄}
    (hY : ∀ T : ℕ, IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • H s) (Y T) 0 1)
    (hYK : ∀ T : ℕ, IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • corrGen H (PhiOn (Icc 0 1) H) K (1 / T) s) (YK T) 0 1)
    (hW : ∀ T, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (W T) (W' T s) (Icc 0 1) s)
    (hW'c : ∀ T, ContinuousOn (W' T) (Icc 0 1))
    (hWu : ∀ T, ∀ s ∈ Icc (0 : ℝ) 1, star (W T s) * W T s = 1)
    (hWu' : ∀ T, ∀ s ∈ Icc (0 : ℝ) 1, W T s * star (W T s) = 1)
    (hW0 : ∀ T, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (W0 T) (W0' T s) (Icc 0 1) s)
    (hW0'c : ∀ T, ContinuousOn (W0' T) (Icc 0 1))
    (hW0u : ∀ T, ∀ s ∈ Icc (0 : ℝ) 1, star (W0 T s) * W0 T s = 1)
    (hW0u' : ∀ T, ∀ s ∈ Icc (0 : ℝ) 1, W0 T s * star (W0 T s) = 1)
    (hWstart : ∀ T, W T 0 = 1) (hW0start : ∀ T, W0 T 0 = 1) (hWend : ∀ T, W T 1 = W0 T 1)
    {lam : Fin d → ℝ → ℝ} {γ γ0 : ℕ → Fin d → ℝ → ℝ} (hlam : ∀ p, ContinuousOn (lam p) (Icc 0 1))
    (hγ : ∀ n p, ContinuousOn (γ n p) (Icc 0 1)) (hγ0 : ∀ n p, ContinuousOn (γ0 n p) (Icc 0 1))
    {c : ℝ}
    (hNF : ∀ T : ℕ, 2 ≤ T → ∀ s ∈ Icc (0 : ℝ) 1,
      ‖gaugedGen (corrGen H (PhiOn (Icc 0 1) H) K (1 / T)) (W T) (W' T) T s -
          (∑ p, ((lam p s + ∑ n ∈ Finset.Icc 1 K, (T : ℝ)⁻¹ ^ n * γ n p s : ℝ) : ℂ) • S.P p 0 : 𝕄)‖ ≤
        c / (T : ℝ) ^ (K + 1) ∧
      ‖gaugedGen H (W0 T) (W0' T) T s -
          (∑ p, ((lam p s + ∑ n ∈ Finset.Icc 1 K, (T : ℝ)⁻¹ ^ n * γ0 n p s : ℝ) : ℂ) • S.P p 0 : 𝕄)‖ ≤
        c / (T : ℝ) ^ (K + 1))
    (hω1 : ∀ p, ∫ s in (0 : ℝ)..1, γ 1 p s = ∫ s in (0 : ℝ)..1, γ0 1 p s) :
    AllOrderExpansion S (fun n p ↦ ∫ s in (0 : ℝ)..1, (γ n p s - γ0 n p s)) K (roundedClock H) (fun T ↦ Y T 1) := by
  obtain ⟨C, -, hC⟩ := clock_sub_evolution_flat_of_isUnit H hH hunit hsm hflat0 hflat1 K
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hΦsm := contDiffOn_PhiOn_of_isUnit hD H hunit hsm
  have hHKc : ∀ T : ℕ, ContinuousOn (corrGen H (PhiOn (Icc 0 1) H) K (1 / T)) (Icc 0 1) := fun T ↦ by
    unfold corrGen
    exact (hsm.add (ContDiffOn.sum fun n _ ↦ (hΦsm n).const_smul _)).continuousOn
  exact ⟨C + 2 * c, cor_fixed_of_normalForm S (HK := fun T ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T)) hY hYK
    hsm.continuousOn hHKc hW hW'c hWu hWu' hW0 hW0'c hW0u hW0u' hWstart hW0start hWend hlam hγ hγ0 hNF
    (fun T hT ↦ hC T hT (YK T) (hYK T)) hω1⟩

/-- **Corollary `cor:alltune` for the rounded clock, from Theorem 1 and the normal form** (hypotheses of
`cor_fixed_flat_of_normalForm`): `min_θ ‖V(T) − e^{iθ} U(T)‖ = O(T^{-K})` iff every drift vector `ω^{(n)}`,
`2 ≤ n ≤ K`, is constant in `p`; `U(T) = Y_T(1)` is the evolution of `H(t/T)` over time `T`. -/
theorem tune_phase_iff_of_normalForm {H : ℝ → 𝕄} {S : SimpleSpectrum H} {K : ℕ} {Y : ℕ → ℝ → 𝕄}
    {om : ℕ → Fin d → ℝ} (hexp : AllOrderExpansion S om K (roundedClock H) (fun T ↦ Y T 1))
    (hY : ∀ T : ℕ, IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • H s) (Y T) 0 1) :
    (∃ C : ℝ, ∀ᶠ T : ℕ in atTop,
        (⨅ θ : ℝ, ‖roundedClock H T - Complex.exp (((θ : ℝ) : ℂ) * I) • Y T 1‖) ≤ C / (T : ℝ) ^ K) ↔
      ∀ n ∈ Finset.Icc 2 K, ∀ p q, om n p = om n q :=
  tune_phase_iff_allOrders hexp fun T ↦ (hY T).2.2.1 1 (right_mem_Icc.mpr zero_le_one)

end RoundedClocksExt
