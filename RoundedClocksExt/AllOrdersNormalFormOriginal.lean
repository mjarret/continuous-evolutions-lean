/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersNormalFormUnitaryMain
public import RoundedClocksExt.AllOrdersNormalFormFrame

/-!
# Target C (item 15a, thm:nf): the unitary normal form in the original basis

Let `A` be a smooth unitary frame with `H A = A D`, `D = diag λ`, `λ_p` pairwise distinct, and
`H_K = H + Σ_{n≤K} εⁿ Φ_n` (`Φ_n` smooth Hermitian). The frame theorem `nf_unitary_gauge` applied to
`L_n = frameL A Φ n` gives a unitary `U = 1 + O(ε)` with `U⋆ L_T U − iεU⋆U' = N + O(ε^{K+1})`, `N` real diagonal.
Conjugating back by `A` leaves the connection term `iεA'A⋆`, which does not commute with `H`. We remove it by a
second application of the frame theorem, to `P_T = D − iεA⋆A' + Σ_n εⁿ diag Δ_n`, where the real diagonal
corrections `Δ_n` are chosen order by order (`ogΔ`, a triangular solve: adding a diagonal term at order `n`
shifts `Γ_n` by that term and leaves all lower orders unchanged, `nfRes_shift`) so that `P_T` has the same normal
form `N` as `L_T`. With `Z` the gauge of `P_T`,

  `G = A U Z⋆ A⋆`,   `G⋆ H_K G − iε G⋆G' = H + Σ_{n≤K} εⁿ Ψ_n + O(ε^{K+1})`,   `Ψ_n = A diag Δ_n A⋆`,

uniformly on `[0, 1]`, with `G` unitary, `G = 1 + O(ε)`, every `Ψ_n(s)` Hermitian, smooth and commuting with `H(s)`
(`nf_unitary_gauge_original`, `ogΨ_comm`, `ogΨ_isHermitian`, `contDiffOn_ogΨ`).
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## Locality and diagonal shifts of the recursion -/

/-- `R_k` for `k ≤ n` depends only on `L_1, …, L_n`. -/
theorem nfRes_congr {lam : Fin d → ℝ → ℝ} {L L' : ℕ → ℝ → 𝕄} (n : ℕ) (h : ∀ k ≤ n, L k = L' k) :
    ∀ k ≤ n, nfRes lam L k = nfRes lam L' k := by
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    funext s; simp [nfRes]
  | succ m ih =>
    intro k hk
    rcases Nat.lt_or_ge k (m + 1) with hk' | hk'
    · exact ih (fun j hj ↦ h j (by omega)) k (by omega)
    · obtain rfl : k = m + 1 := by omega
      have ih' := ih (fun j hj ↦ h j (by omega))
      have hX : ∀ j ≤ m, nfX lam L j = nfX lam L' j := fun j hj ↦ by
        funext s; simp only [nfX, ih' j hj]
      have hΓ : ∀ j ≤ m, nfΓ lam L j = nfΓ lam L' j := fun j hj ↦ by
        funext s; simp only [nfΓ, ih' j hj]
      funext s
      rw [nfRes_succ, nfRes_succ, h (m + 1) le_rfl, hX m le_rfl]
      congr 2
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      rw [h (m + 1 - j) (by omega), hX j (by omega), hΓ (m + 1 - j) (by omega)]

/-- Changing only `L_n` (`n ≥ 1`) shifts `R_n` by the change. -/
theorem nfRes_shift {lam : Fin d → ℝ → ℝ} {L L' : ℕ → ℝ → 𝕄} {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ k < n, L k = L' k) (s : ℝ) : nfRes lam L' n s = nfRes lam L n s + (L' n s - L n s) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hc := nfRes_congr (lam := lam) m (fun k hk ↦ h k (by omega))
  have hX : ∀ j ≤ m, nfX lam L j = nfX lam L' j := fun j hj ↦ by
    funext t; simp only [nfX, hc j hj]
  have hΓ : ∀ j ≤ m, nfΓ lam L j = nfΓ lam L' j := fun j hj ↦ by
    funext t; simp only [nfΓ, hc j hj]
  have hs : ∑ k ∈ Finset.Ico 1 (m + 1), (L' (m + 1 - k) s * nfX lam L' k s - nfX lam L' k s * nfΓ lam L' (m + 1 - k) s) =
      ∑ k ∈ Finset.Ico 1 (m + 1), (L (m + 1 - k) s * nfX lam L k s - nfX lam L k s * nfΓ lam L (m + 1 - k) s) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [h (m + 1 - j) (by omega), hX j (by omega), hΓ (m + 1 - j) (by omega)]
  rw [nfRes_succ, nfRes_succ, hs, hX m le_rfl]
  abel

/-! ## The corrected frame generator `P_T` and the triangular solve -/

/-- `P_n = diag Δ_n − [n = 1] i A⋆A'` (`P_0 = 0`). -/
def ogP (A : ℝ → 𝕄) (δ : ℕ → ℝ → Fin d → ℝ) (n : ℕ) (s : ℝ) : 𝕄 :=
  if n = 0 then 0 else
    diagonal (fun p ↦ ((δ n s p : ℝ) : ℂ)) - (if n = 1 then I • (star (A s) * derivWithin A (Icc 0 1) s) else 0)

/-- The real diagonal corrections `Δ_n`, chosen so that `Re Γ_n(P) = Re Γ_n(L)` (`L = frameL A Φ`). -/
def ogΔ (lam : Fin d → ℝ → ℝ) (A : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) : ℕ → ℝ → Fin d → ℝ
  | n => fun s p ↦ (nfRes lam (frameL A Φ) n s p p).re -
      (nfRes lam (ogP A (fun k ↦ if h : k < n then ogΔ lam A Φ k else 0)) n s p p).re
termination_by n => n
decreasing_by assumption

/-- The commuting normal-form corrections in the original basis: `Ψ_n = A diag Δ_n A⋆`. -/
def ogΨ (lam : Fin d → ℝ → ℝ) (A : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (n : ℕ) (s : ℝ) : 𝕄 :=
  A s * diagonal (fun p ↦ ((ogΔ lam A Φ n s p : ℝ) : ℂ)) * star (A s)

/-- The original-basis gauge `G = A U Z⋆ A⋆`. -/
def ogG (lam : Fin d → ℝ → ℝ) (A : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (K : ℕ) (ε s : ℝ) : 𝕄 :=
  A s * nfU lam (frameL A Φ) K ε s * star (nfU lam (ogP A (ogΔ lam A Φ)) K ε s) * star (A s)

theorem ogΔ_eq (lam : Fin d → ℝ → ℝ) (A : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (n : ℕ) (s : ℝ) (p : Fin d) :
    ogΔ lam A Φ n s p = (nfRes lam (frameL A Φ) n s p p).re -
      (nfRes lam (ogP A (fun k ↦ if k < n then ogΔ lam A Φ k else 0)) n s p p).re := by
  rw [ogΔ]
  simp only [dite_eq_ite]

/-- **The triangular solve.** `Re R_n(P)_pp = Re R_n(L)_pp` for every `n ≥ 1`. -/
theorem ogP_res_re (lam : Fin d → ℝ → ℝ) (A : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) {n : ℕ} (hn : 1 ≤ n) (s : ℝ) (p : Fin d) :
    (nfRes lam (ogP A (ogΔ lam A Φ)) n s p p).re = (nfRes lam (frameL A Φ) n s p p).re := by
  have hlow : ∀ k < n, ogP A (fun k ↦ if k < n then ogΔ lam A Φ k else 0) k = ogP A (ogΔ lam A Φ) k := by
    intro k hk; funext t; simp only [ogP, if_pos hk]
  rw [nfRes_shift hn hlow s]
  have hdiff : ogP A (ogΔ lam A Φ) n s - ogP A (fun k ↦ if k < n then ogΔ lam A Φ k else 0) n s =
      diagonal (fun q ↦ ((ogΔ lam A Φ n s q : ℝ) : ℂ)) := by
    simp only [ogP, if_neg (show n ≠ 0 by omega), lt_irrefl, if_false]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [diagonal_apply_ne _ hij]
  rw [hdiff, Matrix.add_apply, diagonal_apply_eq, Complex.add_re, Complex.ofReal_re, ogΔ_eq]
  ring

/-! ## Smoothness and Hermiticity -/

theorem contDiffOn_diagonal_real {ρ : ℝ → Fin d → ℝ} (h : ∀ p, ContDiffOn ℝ ∞ (fun s ↦ ρ s p) (Icc 0 1)) :
    ContDiffOn ℝ ∞ (fun s ↦ (diagonal (fun p ↦ ((ρ s p : ℝ) : ℂ)) : 𝕄)) (Icc 0 1) := by
  simp only [diagonal_real_eq_sum]
  exact ContDiffOn.sum fun p _ ↦ (h p).smul contDiffOn_const

theorem contDiffOn_ogP {A : ℝ → 𝕄} (hA : ContDiffOn ℝ ∞ A (Icc 0 1)) {δ : ℕ → ℝ → Fin d → ℝ}
    (hδ : ∀ n p, ContDiffOn ℝ ∞ (fun s ↦ δ n s p) (Icc 0 1)) (n : ℕ) :
    ContDiffOn ℝ ∞ (ogP A δ n) (Icc 0 1) := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hA' : ContDiffOn ℝ ∞ (derivWithin A (Icc 0 1)) (Icc 0 1) := hA.derivWithin hD (by simp)
  by_cases h0 : n = 0
  · have e : ogP A δ n = fun _ ↦ 0 := by funext s; simp [ogP, h0]
    rw [e]; exact contDiffOn_const
  by_cases h1 : n = 1
  · have e : ogP A δ n = fun s ↦ diagonal (fun p ↦ ((δ n s p : ℝ) : ℂ)) - I • (star (A s) * derivWithin A (Icc 0 1) s) := by
      funext s; simp [ogP, h0, h1]
    rw [e]
    exact (contDiffOn_diagonal_real (hδ n)).sub (((contDiffOn_star' hA).mul hA').const_smul I)
  · have e : ogP A δ n = fun s ↦ diagonal (fun p ↦ ((δ n s p : ℝ) : ℂ)) := by
      funext s; simp [ogP, h0, h1]
    rw [e]; exact contDiffOn_diagonal_real (hδ n)

theorem contDiffOn_frameL {A : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} (hA : ContDiffOn ℝ ∞ A (Icc 0 1))
    (hΦ : ∀ n, ContDiffOn ℝ ∞ (Φ n) (Icc 0 1)) (n : ℕ) : ContDiffOn ℝ ∞ (frameL A Φ n) (Icc 0 1) := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hA' : ContDiffOn ℝ ∞ (derivWithin A (Icc 0 1)) (Icc 0 1) := hA.derivWithin hD (by simp)
  by_cases h1 : n = 1
  · have e : frameL A Φ n = fun s ↦ star (A s) * Φ n s * A s - I • (star (A s) * derivWithin A (Icc 0 1) s) := by
      funext s; simp [frameL, h1]
    rw [e]
    exact (((contDiffOn_star' hA).mul (hΦ n)).mul hA).sub (((contDiffOn_star' hA).mul hA').const_smul I)
  · have e : frameL A Φ n = fun s ↦ star (A s) * Φ n s * A s := by
      funext s; simp [frameL, h1]
    rw [e]; exact ((contDiffOn_star' hA).mul (hΦ n)).mul hA

theorem contDiffOn_ogΔ {lam : Fin d → ℝ → ℝ} {A : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄}
    (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1)) (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (hA : ContDiffOn ℝ ∞ A (Icc 0 1)) (hΦ : ∀ n, ContDiffOn ℝ ∞ (Φ n) (Icc 0 1)) :
    ∀ n p, ContDiffOn ℝ ∞ (fun s ↦ ogΔ lam A Φ n s p) (Icc 0 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p
    have hδ : ∀ k q, ContDiffOn ℝ ∞ (fun s ↦ (fun k ↦ if k < n then ogΔ lam A Φ k else 0) k s q) (Icc 0 1) := by
      intro k q
      by_cases hk : k < n
      · simp only [if_pos hk]; exact ih k hk q
      · simp only [if_neg hk]; exact contDiffOn_const
    have h1 := (contDiffOn_nfRes hlam (contDiffOn_frameL hA hΦ) hsep n).1
    have h2 := (contDiffOn_nfRes hlam (contDiffOn_ogP hA hδ) hsep n).1
    have e : (fun s ↦ ogΔ lam A Φ n s p) = fun s ↦ reEntry p (nfRes lam (frameL A Φ) n s) -
        reEntry p (nfRes lam (ogP A (fun k ↦ if k < n then ogΔ lam A Φ k else 0)) n s) := by
      funext s; rw [ogΔ_eq]; rfl
    rw [e]
    exact ((reEntry p).contDiff.comp_contDiffOn h1).sub ((reEntry p).contDiff.comp_contDiffOn h2)

theorem ogP_isHermitian {A : ℝ → 𝕄} (hA : ContDiffOn ℝ ∞ A (Icc 0 1))
    (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1) (δ : ℕ → ℝ → Fin d → ℝ) (n : ℕ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : (ogP A δ n s).IsHermitian := by
  have hdiff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ A (Icc 0 1) t := fun t ht ↦
    (hA.differentiableOn (by simp)) t ht
  have hsk := star_mul_deriv_skew hdiff hAu hs
  have hdiag : star (diagonal (fun p ↦ ((δ n s p : ℝ) : ℂ)) : 𝕄) = diagonal (fun p ↦ ((δ n s p : ℝ) : ℂ)) :=
    star_diagonal_real _
  unfold IsHermitian
  rw [← star_eq_conjTranspose]
  by_cases h0 : n = 0
  · simp [ogP, h0]
  by_cases h1 : n = 1
  · subst h1
    simp only [ogP, one_ne_zero, ↓reduceIte, star_sub, hdiag, star_smul, hsk, Complex.star_def, Complex.conj_I,
      smul_neg, neg_smul, neg_neg]
  · simp only [ogP, h0, h1, if_false, sub_zero, hdiag]

/-! ## Gauge algebra -/

/-- Composition of gauges: `gen(XY) = Y⋆ gen(X) Y − c Y⋆Y'` for `X⋆X = 1`. -/
theorem gen_mul (X X' Y Y' M : 𝕄) (c : ℂ) (hX : star X * X = 1) :
    star (X * Y) * M * (X * Y) - c • (star (X * Y) * (X' * Y + X * Y')) =
      star Y * (star X * M * X - c • (star X * X')) * Y - c • (star Y * Y') := by
  have key : star X * (X * Y') = Y' := by rw [← Matrix.mul_assoc, hX, Matrix.one_mul]
  simp only [Matrix.star_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_smul,
    Matrix.smul_mul, smul_add, key]
  abel

/-- Inverting a gauge: from `Z⋆PZ − cZ⋆Z' = N + E` get `Z N Z⋆ − c Z Z'⋆ = P − Z E Z⋆`. -/
theorem gen_inv (Z Z' P N E : 𝕄) (c : ℂ) (hZ : Z * star Z = 1) (hZ' : Z * star Z' = -(Z' * star Z))
    (hE : star Z * P * Z - c • (star Z * Z') = N + E) :
    Z * N * star Z - c • (Z * star Z') = P - Z * E * star Z := by
  have hN : N = star Z * P * Z - c • (star Z * Z') - E := by rw [hE]; abel
  have k : ∀ X : 𝕄, Z * (star Z * X) = X := fun X ↦ by rw [← Matrix.mul_assoc, hZ, Matrix.one_mul]
  rw [hN, hZ']
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul, k, hZ,
    Matrix.mul_one, smul_neg]
  abel

theorem og_final (a a' z z' P N E1 E2 : 𝕄) (c : ℂ) (hz : z * star z = 1)
    (haa : a * star a' = -(a' * star a)) (hinv : z * N * star z - c • (z * star z') = P - z * E2 * star z) :
    star (star z * star a) * (N + E1) * (star z * star a) -
        c • (star (star z * star a) * (star z' * star a + star z * star a')) =
      a * P * star a + c • (a' * star a) + a * (z * (E1 - E2) * star z) * star a := by
  have k : ∀ X : 𝕄, z * (star z * X) = X := fun X ↦ by rw [← Matrix.mul_assoc, hz, Matrix.one_mul]
  have e : P = z * N * star z - c • (z * star z') + z * E2 * star z := by rw [hinv]; abel
  rw [e]
  simp only [Matrix.star_mul, star_star, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
    Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub, k, haa, smul_neg]
  abel

/-- Derivative of a unitary relation `W W⋆ = 1` on `[0, 1]`: `W W'⋆ = −W' W⋆`. -/
theorem mul_star_deriv_eq {W : ℝ → 𝕄} {W' : 𝕄} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hW : HasDerivWithinAt W W' (Icc 0 1) s) (hu : ∀ t ∈ Icc (0 : ℝ) 1, W t * star (W t) = 1) :
    W s * star W' = -(W' * star (W s)) := by
  have h1 : HasDerivWithinAt (fun t ↦ W t * star (W t)) (W' * star (W s) + W s * star W') (Icc 0 1) s :=
    hW.mul hW.star
  have h2 : HasDerivWithinAt (fun t ↦ W t * star (W t)) 0 (Icc 0 1) s :=
    (hasDerivWithinAt_const s _ (1 : 𝕄)).congr (fun t ht ↦ hu t ht) (hu s hs)
  have h := (uniqueDiffOn_Icc zero_lt_one s hs).eq_deriv _ h1 h2
  rw [eq_neg_iff_add_eq_zero, add_comm]; exact h

theorem smul_I_real (ε : ℝ) (X : 𝕄) : I • (ε • X) = (I * (ε : ℂ)) • X := by
  rw [← Complex.coe_smul, smul_smul]

/-- The diagonal normal form `D + Σ εⁿ Γ_n` is the diagonal of the scalar series. -/
theorem nf_diag_sum (lam : Fin d → ℝ → ℝ) (L : ℕ → ℝ → 𝕄) (K : ℕ) (ε s : ℝ) :
    diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, ε ^ n • nfΓ lam L n s =
      diagonal (fun p ↦ ((lam p s : ℝ) : ℂ) + ∑ n ∈ Finset.Ioc 0 K, ε ^ n • nfRes lam L n s p p) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [nfΓ, Matrix.sum_apply]
  · simp [nfΓ, Matrix.sum_apply, diagonal_apply_ne _ hij]

/-- `P_T` and `L_T` have the same (real) normal form. -/
theorem og_normal_form_eq (lam : Fin d → ℝ → ℝ) (A : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (K : ℕ) (ε s : ℝ) :
    hermHalf (diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, ε ^ n • nfΓ lam (ogP A (ogΔ lam A Φ)) n s) =
      hermHalf (diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, ε ^ n • nfΓ lam (frameL A Φ) n s) := by
  rw [nf_diag_sum, nf_diag_sum, hermHalf_diagonal, hermHalf_diagonal]
  congr 1; funext p
  have h : ∀ n ∈ Finset.Ioc 0 K, (ε ^ n • nfRes lam (ogP A (ogΔ lam A Φ)) n s p p).re =
      (ε ^ n • nfRes lam (frameL A Φ) n s p p).re := fun n hn ↦ by
    rw [Complex.smul_re, Complex.smul_re, ogP_res_re lam A Φ (Finset.mem_Ioc.mp hn).1]
  rw [Complex.add_re, Complex.add_re, Complex.re_sum, Complex.re_sum, Finset.sum_congr rfl h]

/-! ## The commuting corrections -/

theorem ogΨ_comm {lam : Fin d → ℝ → ℝ} {H A : ℝ → 𝕄} (Φ : ℕ → ℝ → 𝕄) {s : ℝ}
    (hAu : star (A s) * A s = 1) (hHA : H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ))) (n : ℕ) :
    ogΨ lam A Φ n s * H s = H s * ogΨ lam A Φ n s := by
  have hAu' : A s * star (A s) = 1 := mul_eq_one_comm.mp hAu
  have hH : H s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) * star (A s) := by
    rw [← hHA, Matrix.mul_assoc, hAu', Matrix.mul_one]
  rw [hH, ogΨ]
  have k : ∀ Y : 𝕄, star (A s) * (A s * Y) = Y := fun Y ↦ by
    rw [← Matrix.mul_assoc, hAu, Matrix.one_mul]
  simp only [Matrix.mul_assoc, k]
  rw [← Matrix.mul_assoc (diagonal _) (diagonal _), ← Matrix.mul_assoc (diagonal _) (diagonal _),
    diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 3; funext p; ring

theorem ogΨ_isHermitian (lam : Fin d → ℝ → ℝ) (A : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (n : ℕ) (s : ℝ) :
    (ogΨ lam A Φ n s).IsHermitian := by
  unfold IsHermitian
  rw [← star_eq_conjTranspose, ogΨ, Matrix.star_mul, Matrix.star_mul, star_star, star_diagonal_real, Matrix.mul_assoc]

theorem contDiffOn_ogΨ {lam : Fin d → ℝ → ℝ} {A : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄}
    (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1)) (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (hA : ContDiffOn ℝ ∞ A (Icc 0 1)) (hΦ : ∀ n, ContDiffOn ℝ ∞ (Φ n) (Icc 0 1)) (n : ℕ) :
    ContDiffOn ℝ ∞ (ogΨ lam A Φ n) (Icc 0 1) :=
  (hA.mul (contDiffOn_diagonal_real (contDiffOn_ogΔ hlam hsep hA hΦ n))).mul (contDiffOn_star' hA)

theorem frameL_isHermitian {A : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} (hA : ContDiffOn ℝ ∞ A (Icc 0 1))
    (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1) (hΦh : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (Φ n s).IsHermitian)
    (n : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (frameL A Φ n s).IsHermitian := by
  have hdiff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ A (Icc 0 1) t := fun t ht ↦
    (hA.differentiableOn (by simp)) t ht
  have hsk := star_mul_deriv_skew hdiff hAu hs
  have hΦs : star (Φ n s) = Φ n s := by rw [star_eq_conjTranspose]; exact hΦh n s hs
  have hm : star (star (A s) * Φ n s * A s) = star (A s) * Φ n s * A s := by
    rw [Matrix.star_mul, Matrix.star_mul, star_star, hΦs, Matrix.mul_assoc]
  unfold IsHermitian
  rw [← star_eq_conjTranspose]
  by_cases h1 : n = 1
  · subst h1
    simp only [frameL, ↓reduceIte, star_sub, hm, star_smul, hsk, Complex.star_def, Complex.conj_I, smul_neg,
      neg_smul, neg_neg]
  · simp only [frameL, h1, if_false, sub_zero, hm]

/-- `Σ_{n ∈ (0, K]} εⁿ • (g_n − [n = 1] X) = Σ εⁿ • g_n − ε • X` for `K ≥ 1`. -/
theorem sum_Ioc_sub_ite {K : ℕ} (hK : 1 ≤ K) (ε : ℝ) (g : ℕ → 𝕄) (X : 𝕄) :
    ∑ n ∈ Finset.Ioc 0 K, ε ^ n • (g n - (if n = 1 then X else 0)) = ∑ n ∈ Finset.Ioc 0 K, ε ^ n • g n - ε • X := by
  have h1 : (1 : ℕ) ∈ Finset.Ioc 0 K := Finset.mem_Ioc.mpr ⟨zero_lt_one, hK⟩
  simp only [smul_sub, Finset.sum_sub_distrib, smul_ite, smul_zero]
  rw [Finset.sum_ite_eq' _ 1, if_pos h1, pow_one]


/-! ## Smoothness of the Cayley gauge -/

theorem contDiffOn_ringInverse_comp {f : ℝ → 𝕄} {S : Set ℝ} (hf : ContDiffOn ℝ ∞ f S)
    (hu : ∀ t ∈ S, IsUnit (f t)) : ContDiffOn ℝ ∞ (fun t ↦ Ring.inverse (f t)) S := fun t ht ↦ by
  obtain ⟨u, hu'⟩ := hu t ht
  have h1 := contDiffAt_ringInverse ℝ (n := ∞) u
  rw [hu'] at h1
  exact h1.comp_contDiffWithinAt t (hf t ht)

/-- **The unitary gauge is `C^∞`** wherever `‖V − 1‖ ≤ 1/8` and `δ > 0` on `[0, 1]` (true for `ε ≤ ε₀`,
`nf_unitary_gauge`). -/
theorem contDiffOn_nfU {lam : Fin d → ℝ → ℝ} {L : ℕ → ℝ → 𝕄} (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1))
    (hL : ∀ n, ContDiffOn ℝ ∞ (L n) (Icc 0 1))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s) {K : ℕ} {ε : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ‖nfV lam L K ε t - 1‖ ≤ 1 / 8 ∧ ∀ p, 0 < nfδ lam L K ε t p) :
    ContDiffOn ℝ ∞ (nfU lam L K ε) (Icc 0 1) := by
  have hX : ∀ k, ContDiffOn ℝ ∞ (nfX lam L k) (Icc 0 1) := fun k ↦ (contDiffOn_nfRes hlam hL hsep k).2.1
  have hXh : ∀ k, ContDiffOn ℝ ∞ (nfXh lam L k) (Icc 0 1) := by
    intro k
    by_cases hk : k = 0
    · have e : nfXh lam L k = fun _ ↦ 1 := by funext s; simp [nfXh, hk]
      rw [e]; exact contDiffOn_const
    · have e : nfXh lam L k = nfX lam L k := by funext s; simp [nfXh, hk]
      rw [e]; exact hX k
  have hGram : ∀ n, ContDiffOn ℝ ∞ (nfGram lam L n) (Icc 0 1) := fun n ↦
    ContDiffOn.sum fun ij _ ↦ (contDiffOn_star' (hXh ij.1)).mul (hXh ij.2)
  have hδs : ∀ p, ContDiffOn ℝ ∞ (fun t ↦ nfδ lam L K ε t p) (Icc 0 1) := fun p ↦
    contDiffOn_const.add (ContDiffOn.sum fun n _ ↦
      contDiffOn_const.mul ((reEntry p).contDiff.comp_contDiffOn (hGram n)))
  have hρ : ∀ p, ContDiffOn ℝ ∞ (fun t ↦ nfρ lam L K ε t p) (Icc 0 1) := fun p ↦
    ((hδs p).sqrt fun t ht ↦ ((h t ht).2 p).ne').inv fun t ht ↦ (Real.sqrt_pos.mpr ((h t ht).2 p)).ne'
  have hS : ContDiffOn ℝ ∞ (nfS lam L K ε) (Icc 0 1) := contDiffOn_diagonal_real hρ
  have hG : ContDiffOn ℝ ∞ (nfG lam L K ε) (Icc 0 1) :=
    contDiffOn_const.add (ContDiffOn.sum fun k _ ↦ (hX k).const_smul (ε ^ k))
  have hV : ContDiffOn ℝ ∞ (nfV lam L K ε) (Icc 0 1) := hG.mul hS
  have hK : ContDiffOn ℝ ∞ (fun t ↦ cayK (nfV lam L K ε t)) (Icc 0 1) :=
    (contDiffOn_ringInverse_comp (contDiffOn_const.add ((hV.sub contDiffOn_const).const_smul (2⁻¹ : ℝ)))
      fun t ht ↦ (cayK_spec (h t ht).1).1).const_smul (2⁻¹ : ℝ)
  have hA : ContDiffOn ℝ ∞ (fun t ↦ cayA (nfV lam L K ε t)) (Icc 0 1) := hK.sub (contDiffOn_star' hK)
  exact (contDiffOn_const.sub hA).mul
    (contDiffOn_ringInverse_comp (contDiffOn_const.add hA) fun t ht ↦ (cay_spec (h t ht).1).1)

set_option maxHeartbeats 1600000 in
/-- **The unitary normal form in the original basis (thm:nf, target C).** Let `λ_p` be `C^∞` and pairwise distinct on
`[0, 1]`, `A` a `C^∞` unitary frame with `H A = A diag λ`, and `Φ_n` `C^∞` Hermitian. For `K ≥ 1` there are
`ε₀ > 0` and `C` such that for `0 ≤ ε ≤ ε₀` the explicit gauge `G = ogG λ A Φ K ε` is `C^∞` on `[0, 1]` and, for `s ∈ [0, 1]`, unitary,
`‖G − 1‖ ≤ Cε`, differentiable within `[0, 1]`, and
`‖G⋆ H_K G − iε G⋆G' − (H + Σ_{n≤K} εⁿ Ψ_n)‖ ≤ C ε^{K+1}`, `H_K = H + Σ_{n≤K} εⁿ Φ_n`,
with `Ψ_n = ogΨ λ A Φ n` Hermitian, `C^∞`, and commuting with `H` (`ogΨ_isHermitian`, `contDiffOn_ogΨ`, `ogΨ_comm`). -/
theorem nf_unitary_gauge_original {lam : Fin d → ℝ → ℝ} {H A : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄}
    (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (hA : ContDiffOn ℝ ∞ A (Icc 0 1)) (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    (hΦ : ∀ n, ContDiffOn ℝ ∞ (Φ n) (Icc 0 1)) (hΦh : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (Φ n s).IsHermitian)
    {K : ℕ} (hK : 1 ≤ K) :
    ∃ ε₀ > 0, ∃ C : ℝ, ∀ ε ∈ Icc (0 : ℝ) ε₀, ContDiffOn ℝ ∞ (ogG lam A Φ K ε) (Icc 0 1) ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      star (ogG lam A Φ K ε s) * ogG lam A Φ K ε s = 1 ∧ ‖ogG lam A Φ K ε s - 1‖ ≤ C * ε ∧
      ∃ G' : 𝕄, HasDerivWithinAt (ogG lam A Φ K ε) G' (Icc 0 1) s ∧
        ‖star (ogG lam A Φ K ε s) * ((H s + ∑ n ∈ Finset.Ioc 0 K, ε ^ n • Φ n s) * ogG lam A Φ K ε s) -
            I • (ε • (star (ogG lam A Φ K ε s) * G')) -
            (H s + ∑ n ∈ Finset.Ioc 0 K, ε ^ n • ogΨ lam A Φ n s)‖ ≤ C * ε ^ (K + 1) := by
  have hδ := contDiffOn_ogΔ hlam hsep hA hΦ
  obtain ⟨ε₁, hε₁, C₁, h₁⟩ := nf_unitary_gauge hlam (contDiffOn_frameL hA hΦ)
    (fun n s hs ↦ frameL_isHermitian hA hAu hΦh n hs) hsep K
  obtain ⟨ε₂, hε₂, C₂, h₂⟩ := nf_unitary_gauge hlam (contDiffOn_ogP hA hδ)
    (fun n s hs ↦ ogP_isHermitian hA hAu (ogΔ lam A Φ) n hs) hsep K
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, C₁ + C₂, fun ε hε ↦ ?_⟩
  have hεa : ε ∈ Icc (0 : ℝ) ε₁ := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have hεb : ε ∈ Icc (0 : ℝ) ε₂ := ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨?_, fun s hs ↦ ?_⟩
  · have hu := contDiffOn_nfU hlam (contDiffOn_frameL hA hΦ) hsep (h₁ ε hεa 0 h01).1
    have hz := contDiffOn_nfU hlam (contDiffOn_ogP hA hδ) hsep (h₂ ε hεb 0 h01).1
    exact ((hA.mul hu).mul (contDiffOn_star' hz)).mul (contDiffOn_star' hA)
  set u := nfU lam (frameL A Φ) K ε with hu_def
  set z := nfU lam (ogP A (ogΔ lam A Φ)) K ε with hz_def
  set N := hermHalf (diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, ε ^ n • nfΓ lam (frameL A Φ) n s)
    with hN_def
  have hzu : ∀ t ∈ Icc (0 : ℝ) 1, z t * star (z t) = 1 := fun t ht ↦ mul_eq_one_comm.mp (h₂ ε hεb t ht).2.1
  obtain ⟨-, hU, hU1, U', hU'd, hUb⟩ := h₁ ε hεa s hs
  obtain ⟨-, hZ, hZ1, Z', hZ'd, hZb⟩ := h₂ ε hεb s hs
  rw [og_normal_form_eq] at hZb
  set a := A s with ha_def
  set a' := derivWithin A (Icc 0 1) s with ha'_def
  have hAs : star a * a = 1 := hAu s hs
  have hAs' : a * star a = 1 := mul_eq_one_comm.mp hAs
  have hA'd : HasDerivWithinAt A a' (Icc 0 1) s := ((hA.differentiableOn (by simp)) s hs).hasDerivWithinAt
  have haa : a * star a' = -(a' * star a) :=
    mul_star_deriv_eq hs hA'd fun t ht ↦ mul_eq_one_comm.mp (hAu t ht)
  have hzz : z s * star Z' = -(Z' * star (z s)) := mul_star_deriv_eq hs hZ'd hzu
  have hZs : z s * star (z s) = 1 := hzu s hs
  have hG : HasDerivWithinAt (fun t ↦ A t * u t * star (z t) * star (A t))
      (((a' * u s + a * U') * star (z s) + a * u s * star Z') * star a + a * u s * star (z s) * star a')
      (Icc 0 1) s := ((hA'd.mul hU'd).mul hZ'd.star).mul hA'd.star
  have hGdef : ogG lam A Φ K ε = fun t ↦ A t * u t * star (z t) * star (A t) := rfl
  have hGs : ogG lam A Φ K ε s = a * u s * star (z s) * star a := rfl
  rw [hGs, hGdef]
  set c : ℂ := I * (ε : ℂ) with hc
  -- the two frame generators
  set Lt := diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, ε ^ n • frameL A Φ n s with hLt_def
  set PT := diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, ε ^ n • ogP A (ogΔ lam A Φ) n s
    with hPT_def
  set hK' := H s + ∑ n ∈ Finset.Ioc 0 K, ε ^ n • Φ n s with hK'_def
  have hHs : H s = a * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) * star a := by
    rw [← hHA s hs, Matrix.mul_assoc, hAs', Matrix.mul_one]
  have hLt : star a * hK' * a - c • (star a * a') = Lt := by
    have hfr : ∑ n ∈ Finset.Ioc 0 K, ε ^ n • frameL A Φ n s =
        ∑ n ∈ Finset.Ioc 0 K, ε ^ n • (star a * Φ n s * a) - ε • (I • (star a * a')) :=
      sum_Ioc_sub_ite hK ε (fun n ↦ star a * Φ n s * a) _
    rw [hLt_def, hfr, hK'_def, hHs]
    have k : ∀ X : 𝕄, star a * (a * X) = X := fun X ↦ by rw [← Matrix.mul_assoc, hAs, Matrix.one_mul]
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc, k, hAs, Matrix.mul_one, smul_comm ε I]
    rw [hc, ← smul_I_real]
    abel
  have hPT : a * PT * star a + c • (a' * star a) = H s + ∑ n ∈ Finset.Ioc 0 K, ε ^ n • ogΨ lam A Φ n s := by
    have hsum : ∑ n ∈ Finset.Ioc 0 K, ε ^ n • ogP A (ogΔ lam A Φ) n s =
        ∑ n ∈ Finset.Ioc 0 K, ε ^ n • diagonal (fun p ↦ ((ogΔ lam A Φ n s p : ℝ) : ℂ)) - ε • (I • (star a * a')) := by
      rw [← sum_Ioc_sub_ite hK]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [ogP, if_neg (by have := (Finset.mem_Ioc.mp hn).1; omega)]
    have k : ∀ X : 𝕄, a * (star a * X) = X := fun X ↦ by rw [← Matrix.mul_assoc, hAs', Matrix.one_mul]
    rw [hPT_def, hsum, hHs]
    simp only [ogΨ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Finset.mul_sum, Finset.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, k, ← ha_def, smul_comm ε I]
    rw [hc, ← smul_I_real]
    abel
  -- the two remainders
  set E1 := star (u s) * (Lt * u s) - I • (ε • (star (u s) * U')) - N with hE1_def
  set E2 := star (z s) * (PT * z s) - I • (ε • (star (z s) * Z')) - N with hE2_def
  have hE1 : star (u s) * (star a * hK' * a - c • (star a * a')) * u s - c • (star (u s) * U') = N + E1 := by
    rw [hLt, hE1_def, hc, ← smul_I_real, Matrix.mul_assoc]; abel
  have hE2 : star (z s) * PT * z s - c • (star (z s) * Z') = N + E2 := by
    rw [hE2_def, hc, ← smul_I_real, Matrix.mul_assoc]; abel
  have hinv := gen_inv (z s) Z' PT N E2 c hZs hzz hE2
  have hkey : star (a * u s * star (z s) * star a) * (hK' * (a * u s * star (z s) * star a)) -
      I • (ε • (star (a * u s * star (z s) * star a) *
        (((a' * u s + a * U') * star (z s) + a * u s * star Z') * star a + a * u s * star (z s) * star a'))) =
      (H s + ∑ n ∈ Finset.Ioc 0 K, ε ^ n • ogΨ lam A Φ n s) + a * (z s * (E1 - E2) * star (z s)) * star a := by
    have e1 : a * u s * star (z s) * star a = a * (u s * (star (z s) * star a)) := by
      simp only [Matrix.mul_assoc]
    have e2 : ((a' * u s + a * U') * star (z s) + a * u s * star Z') * star a + a * u s * star (z s) * star a' =
        a' * (u s * (star (z s) * star a)) + a * (U' * (star (z s) * star a) +
          u s * (star Z' * star a + star (z s) * star a')) := by
      noncomm_ring
    rw [e1, e2, smul_I_real, ← Matrix.mul_assoc (star _) hK', gen_mul _ _ _ _ _ _ hAs, gen_mul _ _ _ _ _ _ hU, hE1,
      og_final a a' (z s) Z' PT N E1 E2 c hZs haa hinv, hPT]
  refine ⟨?_, ?_, _, hG, ?_⟩
  · have k1 : ∀ X : 𝕄, star a * (a * X) = X := fun X ↦ by rw [← Matrix.mul_assoc, hAs, Matrix.one_mul]
    have k2 : ∀ X : 𝕄, star (u s) * (u s * X) = X := fun X ↦ by rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
    have k3 : ∀ X : 𝕄, z s * (star (z s) * X) = X := fun X ↦ by rw [← Matrix.mul_assoc, hZs, Matrix.one_mul]
    simp only [Matrix.star_mul, star_star, Matrix.mul_assoc, k1, k2, k3, hAs']
  · have e : a * u s * star (z s) * star a - 1 = a * ((u s - 1) * star (z s) + star (z s - 1)) * star a := by
      rw [star_sub, star_one]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_assoc, hAs']
      abel
    have hzs : star (z s) * star (star (z s)) = 1 := by rw [star_star]; exact hZ
    have has : star a * star (star a) = 1 := by rw [star_star]; exact hAs
    show ‖a * u s * star (z s) * star a - 1‖ ≤ (C₁ + C₂) * ε
    rw [e, norm_mul_unitary has, norm_unitary_mul hAs]
    calc ‖(u s - 1) * star (z s) + star (z s - 1)‖ ≤ ‖(u s - 1) * star (z s)‖ + ‖star (z s - 1)‖ := norm_add_le _ _
      _ = ‖u s - 1‖ + ‖z s - 1‖ := by rw [norm_mul_unitary hzs, norm_star]
      _ ≤ C₁ * ε + C₂ * ε := add_le_add hU1 hZ1
      _ = (C₁ + C₂) * ε := by ring
  · rw [hkey, add_sub_cancel_left]
    have hzs : star (z s) * star (star (z s)) = 1 := by rw [star_star]; exact hZ
    have has : star a * star (star a) = 1 := by rw [star_star]; exact hAs
    rw [norm_mul_unitary has, norm_unitary_mul hAs, norm_mul_unitary hzs, norm_unitary_mul hZ]
    calc ‖E1 - E2‖ ≤ ‖E1‖ + ‖E2‖ := norm_sub_le _ _
      _ ≤ C₁ * ε ^ (K + 1) + C₂ * ε ^ (K + 1) := add_le_add hUb hZb
      _ = (C₁ + C₂) * ε ^ (K + 1) := by ring

/-! ## The gauge is `1` where the data are flat -/

theorem flatAt_clm {D : Set ℝ} (hD : UniqueDiffOn ℝ D) {s₀ : ℝ} (hs₀ : s₀ ∈ D) (Lc : 𝕄 →L[ℝ] 𝕄) {f : ℝ → 𝕄}
    (hf : ContDiffOn ℝ ∞ f D) (h : FlatAt D f s₀) : FlatAt D (fun s ↦ Lc (f s)) s₀ := by
  rw [flatAt_iff_fderiv] at h ⊢
  intro m
  rw [show (fun s ↦ Lc (f s)) = Lc ∘ f from rfl,
    Lc.iteratedFDerivWithin_comp_left ((hf s₀ hs₀).of_le (natCast_le_infty m)) hD hs₀ le_rfl, h m]
  ext; simp

/-- The real part of the diagonal, `X ↦ diag (Re X_pp)`, as a real-linear map. -/
def diagRe : 𝕄 →L[ℝ] 𝕄 := ∑ p, (reEntry p).smulRight (single p p (1 : ℂ) : 𝕄)

theorem diagRe_apply (X : 𝕄) : diagRe X = diagonal (fun p ↦ (((X p p).re : ℝ) : ℂ)) := by
  rw [diagonal_real_eq_sum, diagRe, ContinuousLinearMap.sum_apply]
  rfl

theorem ogP_flat {A : ℝ → 𝕄} (hA : ContDiffOn ℝ ∞ A (Icc 0 1)) {δ : ℕ → ℝ → Fin d → ℝ}
    (hδ : ∀ n p, ContDiffOn ℝ ∞ (fun s ↦ δ n s p) (Icc 0 1)) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (hδf : ∀ n, 1 ≤ n → FlatAt (Icc 0 1) (fun s ↦ (diagonal (fun p ↦ ((δ n s p : ℝ) : ℂ)) : 𝕄)) s₀)
    (hA'f : FlatAt (Icc 0 1) (derivWithin A (Icc 0 1)) s₀) (n : ℕ) (hn : 1 ≤ n) :
    FlatAt (Icc 0 1) (ogP A δ n) s₀ := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hA' : ContDiffOn ℝ ∞ (derivWithin A (Icc 0 1)) (Icc 0 1) := hA.derivWithin hD (by simp)
  have h0 : n ≠ 0 := by omega
  by_cases h1 : n = 1
  · have e : ogP A δ n = fun s ↦ diagonal (fun p ↦ ((δ n s p : ℝ) : ℂ)) - I • (star (A s) * derivWithin A (Icc 0 1) s) := by
      funext s; simp [ogP, h0, h1]
    rw [e]
    exact flatAt_sub hD hs₀ (contDiffOn_diagonal_real (hδ n)) (((contDiffOn_star' hA).mul hA').const_smul I)
      (hδf n hn) (flatAt_const_smul I (flatAt_mul_left hD hs₀ (contDiffOn_star' hA) hA' hA'f))
  · have e : ogP A δ n = fun s ↦ diagonal (fun p ↦ ((δ n s p : ℝ) : ℂ)) := by
      funext s; simp [ogP, h0, h1]
    rw [e]; exact hδf n hn

theorem ogΔ_flat {lam : Fin d → ℝ → ℝ} {A : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄}
    (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1)) (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (hA : ContDiffOn ℝ ∞ A (Icc 0 1)) (hΦ : ∀ n, ContDiffOn ℝ ∞ (Φ n) (Icc 0 1)) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (hΦf : ∀ n, 1 ≤ n → FlatAt (Icc 0 1) (Φ n) s₀)
    (hA'f : FlatAt (Icc 0 1) (derivWithin A (Icc 0 1)) s₀) :
    ∀ n, 1 ≤ n → FlatAt (Icc 0 1) (fun s ↦ (diagonal (fun p ↦ ((ogΔ lam A Φ n s p : ℝ) : ℂ)) : 𝕄)) s₀ := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hδ := contDiffOn_ogΔ hlam hsep hA hΦ
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    set δ' : ℕ → ℝ → Fin d → ℝ := fun k ↦ if k < n then ogΔ lam A Φ k else 0 with hδ'
    have hδs : ∀ k q, ContDiffOn ℝ ∞ (fun s ↦ δ' k s q) (Icc 0 1) := by
      intro k q
      by_cases hk : k < n
      · simp only [hδ', if_pos hk]; exact hδ k q
      · simp only [hδ', if_neg hk]; exact contDiffOn_const
    have hδf : ∀ k, 1 ≤ k → FlatAt (Icc 0 1) (fun s ↦ (diagonal (fun p ↦ ((δ' k s p : ℝ) : ℂ)) : 𝕄)) s₀ := by
      intro k hk1
      by_cases hk : k < n
      · simp only [hδ', if_pos hk]; exact ih k hk hk1
      · simp only [hδ', if_neg hk, Pi.zero_apply, Complex.ofReal_zero, diagonal_zero]
        exact flatAt_zero _ _
    have hP := contDiffOn_ogP hA hδs
    have h1 := (nf_flat hlam (contDiffOn_frameL hA hΦ) hsep hs₀
      (fun m hm ↦ frameL_flat hA hΦ hs₀ hΦf hA'f m hm) n).1
    have h2 := (nf_flat hlam hP hsep hs₀ (fun m hm ↦ ogP_flat hA hδs hs₀ hδf hA'f m hm) n).1
    have c1 := (contDiffOn_nfRes hlam (contDiffOn_frameL hA hΦ) hsep n).1
    have c2 := (contDiffOn_nfRes hlam hP hsep n).1
    have e : (fun s ↦ (diagonal (fun p ↦ ((ogΔ lam A Φ n s p : ℝ) : ℂ)) : 𝕄)) =
        fun s ↦ diagRe (nfRes lam (frameL A Φ) n s) - diagRe (nfRes lam (ogP A δ') n s) := by
      funext s
      rw [diagRe_apply, diagRe_apply]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [ogΔ_eq, hδ']
      · simp [diagonal_apply_ne _ hij]
    have d1 : ContDiffOn ℝ ∞ (fun s ↦ (diagRe : 𝕄 →L[ℝ] 𝕄) (nfRes lam (frameL A Φ) n s)) (Icc 0 1) :=
      (diagRe : 𝕄 →L[ℝ] 𝕄).contDiff.comp_contDiffOn c1
    have d2 : ContDiffOn ℝ ∞ (fun s ↦ (diagRe : 𝕄 →L[ℝ] 𝕄) (nfRes lam (ogP A δ') n s)) (Icc 0 1) :=
      (diagRe : 𝕄 →L[ℝ] 𝕄).contDiff.comp_contDiffOn c2
    rw [e]
    exact flatAt_sub hD hs₀ d1 d2 (flatAt_clm hD hs₀ diagRe c1 h1) (flatAt_clm hD hs₀ diagRe c2 h2)

/-- **`G = 1` where the data are flat.** If all `Φ_n` (`n ≥ 1`) and `A'` are flat at `s₀` (for the
parallel-transport frame this follows from flatness of `H`, `frameDeriv_flat`), then `G(s₀) = 1` for every `ε`. -/
theorem ogG_eq_one_of_flat {lam : Fin d → ℝ → ℝ} {A : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄}
    (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1)) (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (hA : ContDiffOn ℝ ∞ A (Icc 0 1)) (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hΦ : ∀ n, ContDiffOn ℝ ∞ (Φ n) (Icc 0 1)) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (hΦf : ∀ n, 1 ≤ n → FlatAt (Icc 0 1) (Φ n) s₀)
    (hA'f : FlatAt (Icc 0 1) (derivWithin A (Icc 0 1)) s₀) (K : ℕ) (ε : ℝ) : ogG lam A Φ K ε s₀ = 1 := by
  have hδ := contDiffOn_ogΔ hlam hsep hA hΦ
  have hu := nfU_eq_one_of_flat hlam (contDiffOn_frameL hA hΦ) hsep hs₀
    (fun m hm ↦ frameL_flat hA hΦ hs₀ hΦf hA'f m hm) K ε
  have hz := nfU_eq_one_of_flat hlam (contDiffOn_ogP hA hδ) hsep hs₀
    (fun m hm ↦ ogP_flat hA hδ hs₀ (ogΔ_flat hlam hsep hA hΦ hs₀ hΦf hA'f) hA'f m hm) K ε
  rw [ogG, hu, hz, star_one, Matrix.mul_one, Matrix.mul_one, mul_eq_one_comm.mp (hAu s₀ hs₀)]

end RoundedClocksExt
