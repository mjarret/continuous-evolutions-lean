/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersLinearExplicit
public import RoundedClocksExt.AllOrdersNonAliased

/-!
# Target G1, converse: what the linear identity leaves free

linear-identity.tex, Proposition `prop:formal`. Let `Ψ` be any smooth family of corrections that satisfies the
coefficient identities of the linear identity (`LinCoef`) and agrees with the canonical corrections `Φ = PhiOn univ H`
below order `m`. Put `Δ = Ψ_m − Φ_m`.

* `linCoef_diff_commute`: the order-`m` identity forces `[H(s), Δ(s)] = 0` for every `s` (non-aliasing is used to pass
  from `[e^{−iH}, Δ] = 0` to `[H, Δ] = 0`, `commute_of_commute_evol_one`).
* `linCoef_diff_deriv_trace`: the order-`m+1` identity forces the commutant part of `Δ'` to vanish:
  `tr(X Δ'(s)) = 0` for every `X` commuting with `H(s)`.

* `linCoef_unique`: hence (taking `X = Δ⋆`) `tr(Δ⋆Δ)` is constant, and identities of orders `≤ M + 1` plus agreement at
  one point give `Ψ_l = Φ_l` for `l ≤ M`, for any spectrum.

With simple spectrum the first two say `Δ = Σ_p δ_p P_p` with `δ_p' = tr(P_p Δ') = 0`: the identity determines the
corrections up to `d` real constants per order, the diagonal values at one point (that every such value occurs is paper).
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff ComplexOrder
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Corrector

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The coefficient identity of order `m` at `s` for a family of corrections `Ψ` (`Ψ 0` unused). -/
def LinCoef (H : ℝ → 𝕄) (Ψ : ℕ → ℝ → 𝕄) (m : ℕ) (s : ℝ) : Prop :=
  conjH (H s) (vCoeff H Ψ m s (1 / 2)) (1 / 2) - conjH (H s) (vCoeff H Ψ m s (-1 / 2)) (-1 / 2)
    = if m = 1 then cellAvg (H s) (deriv H s) else 0

theorem linCoef_PhiOn [NeZero d] {H : ℝ → 𝕄} (hH : ContDiff ℝ ∞ H) (hherm : ∀ s, (H s).IsHermitian)
    (hunit : ∀ s, IsUnit (cellAvgL (H s))) {m : ℕ} (hm : 1 ≤ m) (s : ℝ) : LinCoef H (PhiOn univ H) m s :=
  linear_identity_coeff hH hherm hunit hm s

theorem vLow_congr (H : ℝ → 𝕄) {Ψ Φ : ℕ → ℝ → 𝕄} {m : ℕ} (hlow : ∀ l, 1 ≤ l → l < m → Ψ l = Φ l) (s τ : ℝ) :
    vLow H Ψ m s τ = vLow H Φ m s τ := by
  unfold vLow
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_Icc] at hl
  rw [hlow l hl.1 (by omega)]

/-- Under non-aliasing, a matrix commuting with `e^{−iH}` commutes with `H`. -/
theorem commute_of_commute_evol_one {B Δ : 𝕄} (hB : B.IsHermitian) (hNA : IsUnit (cellAvgL B))
    (hc : Δ * evol B 1 = evol B 1 * Δ) : B * Δ = Δ * B := by
  have hna := (isUnit_cellAvgL_iff_nonAliased hB).1 hNA
  set U : 𝕄 := (hB.eigenvectorUnitary : 𝕄)
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hBU := eigen_decomp_of_isHermitian hB
  set lam := hB.eigenvalues
  have hconj : conjH B Δ 1 = Δ := by
    rw [conjH, Matrix.mul_assoc, hc, ← Matrix.mul_assoc, ← evol_add, neg_add_cancel, evol_zero, Matrix.one_mul]
  set Y := star U * Δ * U with hY
  have hent : ∀ p q, lam p ≠ lam q → Y p q = 0 := by
    intro p q hpq
    have h := conjH_eigen_entry hUU hUU' hBU Δ 1 p q
    rw [hconj] at h
    have h1 : (Complex.exp (I * ((1 : ℝ) : ℂ) * ((lam p - lam q : ℝ) : ℂ)) - 1) * Y p q = 0 := by
      rw [sub_mul, one_mul, ← h, sub_self]
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exfalso
      rw [sub_eq_zero, Complex.exp_eq_one_iff] at h2
      obtain ⟨n, hn⟩ := h2
      have hn' : ((lam p - lam q : ℝ) : ℂ) = ((2 * π * n : ℝ) : ℂ) := by
        have hI : (I : ℂ) ≠ 0 := I_ne_zero
        push_cast at hn ⊢
        have := hn
        field_simp at this
        linear_combination this
      have hreal : lam p - lam q = 2 * π * n := by exact_mod_cast hn'
      by_cases hn0 : n = 0
      · subst hn0; simp at hreal; exact hpq (by linarith)
      · exact hna p q n hn0 hreal
    · exact h2
  -- `D Y = Y D` for `D = diag(λ)`
  have hDY : diagonal (fun i ↦ (lam i : ℂ)) * Y = Y * diagonal (fun i ↦ (lam i : ℂ)) := by
    ext p q
    rw [diagonal_mul, mul_diagonal]
    by_cases hpq : lam p = lam q
    · rw [hpq, mul_comm]
    · rw [hent p q hpq, mul_zero, zero_mul]
  have hΔ : Δ = U * Y * star U := by
    rw [hY, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU', Matrix.one_mul, Matrix.mul_assoc, hUU', Matrix.mul_one]
  rw [hBU, hΔ]
  calc U * diagonal (fun i ↦ (lam i : ℂ)) * star U * (U * Y * star U)
      = U * (diagonal (fun i ↦ (lam i : ℂ)) * (star U * U) * Y) * star U := by simp only [Matrix.mul_assoc]
    _ = U * (Y * (star U * U) * diagonal (fun i ↦ (lam i : ℂ))) * star U := by rw [hUU, Matrix.mul_one, hDY, Matrix.mul_one]
    _ = U * Y * star U * (U * diagonal (fun i ↦ (lam i : ℂ)) * star U) := by simp only [Matrix.mul_assoc]

/-- **Converse, first part.** If `Ψ` satisfies the order-`m` identity and agrees with `Φ = PhiOn univ H` below order
`m`, then `Δ = Ψ_m − Φ_m` commutes with `H(s)`. -/
theorem linCoef_diff_commute [NeZero d] {H : ℝ → 𝕄} (hH : ContDiff ℝ ∞ H) (hherm : ∀ s, (H s).IsHermitian)
    (hunit : ∀ s, IsUnit (cellAvgL (H s))) {Ψ : ℕ → ℝ → 𝕄} {m : ℕ} (hm : 1 ≤ m)
    (hlow : ∀ l, 1 ≤ l → l < m → Ψ l = PhiOn univ H l) (s : ℝ) (hΨ : LinCoef H Ψ m s) :
    H s * (Ψ m s - PhiOn univ H m s) = (Ψ m s - PhiOn univ H m s) * H s := by
  have hΦ := linCoef_PhiOn hH hherm hunit hm s
  unfold LinCoef at hΨ hΦ
  rw [vCoeff_eq_vLow_add _ _ hm, vCoeff_eq_vLow_add _ _ hm, vLow_congr H hlow, vLow_congr H hlow,
    conjH_add, conjH_add] at hΨ
  rw [vCoeff_eq_vLow_add _ _ hm, vCoeff_eq_vLow_add _ _ hm, conjH_add, conjH_add] at hΦ
  set B := H s
  set Δ := Ψ m s - PhiOn univ H m s
  have hEq : conjH B Δ (1 / 2) = conjH B Δ (-1 / 2) := by
    have h := hΨ.trans hΦ.symm
    simp only [Δ, conjH_sub]
    have : conjH B (Ψ m s) (1 / 2) - conjH B (Ψ m s) (-1 / 2)
        = conjH B (PhiOn univ H m s) (1 / 2) - conjH B (PhiOn univ H m s) (-1 / 2) := by
      have := congrArg (fun X ↦ X - (conjH B (vLow H (PhiOn univ H) m s (1 / 2)) (1 / 2)
        - conjH B (vLow H (PhiOn univ H) m s (-1 / 2)) (-1 / 2))) h
      simp only at this
      rw [← sub_eq_zero] at this ⊢
      rw [← this]; abel
    rw [← sub_eq_zero] at this ⊢
    rw [← this]; abel
  -- `[Δ, e^{−iB}] = 0`
  have hc : Δ * evol B 1 = evol B 1 * Δ := by
    set c := evol B (1 / 2)
    have hcc : c * c = evol B 1 := by rw [← evol_add]; norm_num
    have hcci : c * evol B (-1 / 2) = 1 := by rw [← evol_add]; norm_num [evol_zero]
    have hcic : evol B (-1 / 2) * c = 1 := by rw [← evol_add]; norm_num [evol_zero]
    have h2 := congrArg (fun X ↦ c * X * c) hEq
    simp only [conjH, show (-(1 / 2 : ℝ)) = -1 / 2 by ring, show (-(-1 / 2 : ℝ)) = 1 / 2 by ring] at h2
    rw [show c * (evol B (-1 / 2) * Δ * c) * c = (c * evol B (-1 / 2)) * Δ * (c * c) by simp only [Matrix.mul_assoc],
      show c * (c * Δ * evol B (-1 / 2)) * c = (c * c) * Δ * (evol B (-1 / 2) * c) by simp only [Matrix.mul_assoc],
      hcci, hcic, hcc, Matrix.one_mul, Matrix.mul_one] at h2
    exact h2
  exact commute_of_commute_evol_one (hherm s) (hunit s) hc

/-- `tr(X e^{iτH} Y e^{−iτH}) = tr(X Y)` when `X` commutes with `H`. -/
theorem trace_mul_conjH_of_commute {B X : 𝕄} (hX : X * B = B * X) (Y : 𝕄) (τ : ℝ) :
    trace (X * conjH B Y τ) = trace (X * Y) := by
  have hcomm : ∀ u : ℝ, X * evol B u = evol B u * X := by
    intro u
    have h : Commute X (u • (-I • B)) := ((Commute.smul_right (show Commute X B from hX) (-I)).smul_right u)
    exact (h.exp_right).eq
  rw [conjH]
  have e : X * (evol B (-τ) * Y * evol B τ) = (evol B (-τ) * (X * Y)) * evol B τ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hcomm (-τ)]; simp only [Matrix.mul_assoc]
  rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← evol_add, add_neg_cancel, evol_zero, Matrix.one_mul]

/-- **Converse, second part.** If moreover `Ψ` satisfies the order-`m+1` identity, `Ψ_m` and `Φ_m` are differentiable
at `s` and `Ψ_l = Φ_l` for `l < m`, then `tr(X Δ'(s)) = 0` for every `X` commuting with `H(s)`: the commutant part of
`Δ'` vanishes. -/
theorem linCoef_diff_deriv_trace [NeZero d] {H : ℝ → 𝕄} (hH : ContDiff ℝ ∞ H) (hherm : ∀ s, (H s).IsHermitian)
    (hunit : ∀ s, IsUnit (cellAvgL (H s))) {Ψ : ℕ → ℝ → 𝕄} {m : ℕ} (hm : 1 ≤ m)
    (hlow : ∀ l, 1 ≤ l → l < m → Ψ l = PhiOn univ H l) (s : ℝ)
    (hdΨ : DifferentiableAt ℝ (Ψ m) s) (hdΦ : DifferentiableAt ℝ (PhiOn univ H m) s)
    (hΨ : LinCoef H Ψ (m + 1) s) {X : 𝕄} (hX : X * H s = H s * X) :
    trace (X * deriv (fun r ↦ Ψ m r - PhiOn univ H m r) s) = 0 := by
  have hΦ := linCoef_PhiOn hH hherm hunit (by omega : 1 ≤ m + 1) s
  unfold LinCoef at hΨ hΦ
  set B := H s
  -- the two `κ_{m+1}` differ by `Δ_{m+1} + τ Δ'`
  set Δ' := deriv (fun r ↦ Ψ m r - PhiOn univ H m r) s with hΔ'
  set E := Ψ (m + 1) s - PhiOn univ H (m + 1) s
  have hκ : ∀ τ : ℝ, vCoeff H Ψ (m + 1) s τ - vCoeff H (PhiOn univ H) (m + 1) s τ = E + (τ : ℂ) • Δ' := by
    intro τ
    unfold vCoeff
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have hsum : ∑ l ∈ Finset.Icc 1 (m - 1), ((τ ^ (m + 1 - l) / (m + 1 - l).factorial : ℝ) : ℂ) • iteratedDeriv (m + 1 - l) (Ψ l) s
        = ∑ l ∈ Finset.Icc 1 (m - 1), ((τ ^ (m + 1 - l) / (m + 1 - l).factorial : ℝ) : ℂ) • iteratedDeriv (m + 1 - l) (PhiOn univ H l) s := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.mem_Icc] at hl
      rw [hlow l hl.1 (by omega)]
    have hIcc : Finset.Icc 1 m = Finset.Icc 1 (m - 1 + 1) := by rw [Nat.sub_add_cancel hm]
    simp only [Nat.sub_self, show m + 1 - m = 1 by omega, pow_zero, pow_one, Nat.factorial_zero,
      Nat.factorial_one, Nat.cast_one, div_one, Complex.ofReal_one, one_smul, iteratedDeriv_zero, iteratedDeriv_one]
    have hd : deriv (fun r ↦ Ψ m r - PhiOn univ H m r) s = deriv (Ψ m) s - deriv (PhiOn univ H m) s :=
      deriv_sub hdΨ hdΦ
    have e1 : ∀ (Φ : ℕ → ℝ → 𝕄), ∑ l ∈ Finset.Icc 1 m, ((τ ^ (m + 1 - l) / (m + 1 - l).factorial : ℝ) : ℂ) •
          iteratedDeriv (m + 1 - l) (Φ l) s
        = ∑ l ∈ Finset.Icc 1 (m - 1), ((τ ^ (m + 1 - l) / (m + 1 - l).factorial : ℝ) : ℂ) •
          iteratedDeriv (m + 1 - l) (Φ l) s + (τ : ℂ) • deriv (Φ m) s := by
      intro Φ
      rw [hIcc, Finset.sum_Icc_succ_top (by omega : 1 ≤ m - 1 + 1), Nat.sub_add_cancel hm,
        show m + 1 - m = 1 by omega]
      simp [iteratedDeriv_one]
    rw [e1 Ψ, e1 (PhiOn univ H), hsum, hΔ', hd, smul_sub]
    simp only [E]
    abel
  have hdiff : conjH B (E + ((1 / 2 : ℝ) : ℂ) • Δ') (1 / 2) - conjH B (E + ((-1 / 2 : ℝ) : ℂ) • Δ') (-1 / 2) = 0 := by
    rw [← hκ, ← hκ, conjH_sub, conjH_sub]
    have := hΨ.trans hΦ.symm
    rw [← sub_eq_zero] at this
    rw [← this]; abel
  have htr := congrArg (fun Y ↦ trace (X * Y)) hdiff
  simp only [Matrix.mul_sub, Matrix.trace_sub, trace_mul_conjH_of_commute hX, Matrix.mul_add, Matrix.trace_add,
    Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_zero, Matrix.trace_zero] at htr
  have h2 : ((1 / 2 : ℝ) : ℂ) - ((-1 / 2 : ℝ) : ℂ) = 1 := by push_cast; ring
  calc trace (X * Δ') = (((1 / 2 : ℝ) : ℂ) - ((-1 / 2 : ℝ) : ℂ)) • trace (X * Δ') := by rw [h2, one_smul]
    _ = 0 := by rw [sub_smul]; rw [← htr]; ring

/-- A differentiable family `Δ` whose derivative is trace-orthogonal to `Δ⋆` at every point has constant
`tr(Δ⋆Δ)`; if it vanishes at one point it vanishes everywhere. -/
theorem eq_zero_of_trace_star_deriv {Δ : ℝ → 𝕄} (hd : Differentiable ℝ Δ)
    (horth : ∀ s, trace (star (Δ s) * deriv Δ s) = 0) {s₀ : ℝ} (h0 : Δ s₀ = 0) : ∀ s, Δ s = 0 := by
  have hN : ∀ s, HasDerivAt (fun r ↦ trace (star (Δ r) * Δ r)) 0 s := by
    intro s
    have h1 := ((hd s).hasDerivAt.star).mul (hd s).hasDerivAt
    have h2 := (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin d) ℝ ℂ)).hasFDerivAt.comp_hasDerivAt s h1
    refine h2.congr_deriv ?_
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.traceLinearMap_apply, Matrix.trace_add]
    have hst : trace (star (deriv Δ s) * Δ s) = star (trace (star (Δ s) * deriv Δ s)) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul]
      simp [Matrix.star_eq_conjTranspose]
    rw [hst, horth s, star_zero, add_zero]
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hN s).differentiableAt) (fun s ↦ (hN s).deriv)
  intro s
  have h := hconst s s₀
  simp only [h0, star_zero, Matrix.zero_mul, Matrix.trace_zero] at h
  exact (Matrix.trace_conjTranspose_mul_self_eq_zero_iff).1 h

/-- **Converse (Proposition `prop:formal`, uniqueness).** Let `Ψ` be smooth corrections satisfying the coefficient
identities of every order `1 ≤ m ≤ M + 1` at every `s`, and agreeing with the canonical corrections at one point `s₀` in
orders `1, …, M`. Then `Ψ_l = Φ_l` on `ℝ` for `1 ≤ l ≤ M`. No simple-spectrum hypothesis: `tr(Δ⋆Δ)` of the first
difference is constant. -/
theorem linCoef_unique [NeZero d] {H : ℝ → 𝕄} (hH : ContDiff ℝ ∞ H) (hherm : ∀ s, (H s).IsHermitian)
    (hunit : ∀ s, IsUnit (cellAvgL (H s))) {Ψ : ℕ → ℝ → 𝕄} (hΨs : ∀ l, ContDiff ℝ ∞ (Ψ l)) (M : ℕ)
    (hΨ : ∀ m, 1 ≤ m → m ≤ M + 1 → ∀ s, LinCoef H Ψ m s) (s₀ : ℝ)
    (h0 : ∀ l, 1 ≤ l → l ≤ M → Ψ l s₀ = PhiOn univ H l s₀) :
    ∀ l, 1 ≤ l → l ≤ M → Ψ l = PhiOn univ H l := by
  have hΦs : ∀ l, ContDiff ℝ ∞ (PhiOn univ H l) := fun l ↦
    contDiffOn_univ.1 (contDiffOn_PhiOn_of_isUnit uniqueDiffOn_univ H (fun s _ ↦ hunit s) hH.contDiffOn l)
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro hl1 hlM
    have hlow : ∀ k, 1 ≤ k → k < l → Ψ k = PhiOn univ H k := fun k hk1 hkl ↦ ih k hkl hk1 (by omega)
    set Δ : ℝ → 𝕄 := fun r ↦ Ψ l r - PhiOn univ H l r with hΔ
    have hd : Differentiable ℝ Δ :=
      ((hΨs l).differentiable (by simp)).sub ((hΦs l).differentiable (by simp))
    have horth : ∀ s, trace (star (Δ s) * deriv Δ s) = 0 := by
      intro s
      have hc := linCoef_diff_commute hH hherm hunit hl1 hlow s (hΨ l hl1 (by omega) s)
      have hX : star (Δ s) * H s = H s * star (Δ s) := by
        have := congrArg star hc
        rw [StarMul.star_mul, StarMul.star_mul, Matrix.star_eq_conjTranspose (H s), (hherm s).eq] at this
        exact this
      exact linCoef_diff_deriv_trace hH hherm hunit hl1 hlow s
        ((hΨs l).differentiable (by simp) s) ((hΦs l).differentiable (by simp) s)
        (hΨ (l + 1) (by omega) (by omega) s) hX
    have hz := eq_zero_of_trace_star_deriv hd horth (s₀ := s₀) (by simp [hΔ, h0 l hl1 hlM])
    funext r
    exact sub_eq_zero.1 (hz r)

end RoundedClocksExt
