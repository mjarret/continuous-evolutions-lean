/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersNormalFormUnitaryGauge
public import RoundedClocksExt.AllOrdersNormalFormGenerator

/-!
# Target C (item 15a, thm:nf): the unitary normal form

For `L_T = D + Σ_{n≤K} εⁿ L_n` (frame form, `L_n` Hermitian, `λ_p` pairwise distinct), the gauge
`U = cayW (G Δ^{-1/2})` (`nfU`) is exactly unitary, `U = 1 + O(ε)`, and
`U⋆ L_T U − iε U⋆U' = D + Σ_{n≤K} εⁿ Re Γ_n + O(ε^{K+1})` uniformly on `[0, 1]` (`nf_unitary_gauge`),
where `Re Γ_n = diag (Re γ_{n,p})` commutes with `D`. The gauge is `1` wherever the `L_n` are flat
(`nfU_eq_one_of_flat`).

Proof: `V = G Δ^{-1/2}` intertwines `L_T` with the diagonal `𝒟 = Γ_T − iε Δ^{1/2}(Δ^{-1/2})'` up to
`‖(L_T G − iεG' − GΓ_T) Δ^{-1/2}‖ = O(ε^{K+1})` (`nf_remainder_le`); its Gram defect is
`V⋆V − 1 = Δ^{-1/2} P_high Δ^{-1/2}` (`nfG_gram`, `nfGram_low_eq`), of order `ε^{K+1}` together with its
derivative; `cay_intertwine` turns this into the unitary statement, and the Hermitian part of `𝒟` is `Re Γ_T`.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The derivative of a real diagonal matrix function. -/
theorem hasDerivWithinAt_diagonal_real {ρ : Fin d → ℝ → ℝ} {ρ' : Fin d → ℝ} {S : Set ℝ} {s : ℝ}
    (h : ∀ p, HasDerivWithinAt (ρ p) (ρ' p) S s) :
    HasDerivWithinAt (fun t ↦ (diagonal (fun p ↦ ((ρ p t : ℝ) : ℂ)) : 𝕄))
      (diagonal (fun p ↦ ((ρ' p : ℝ) : ℂ))) S s := by
  simp_rw [diagonal_real_eq_sum]
  exact HasDerivWithinAt.fun_sum fun p _ ↦ (h p).smul_const _

theorem diagonal_real_mul (a b : Fin d → ℝ) :
    (diagonal (fun p ↦ ((a p : ℝ) : ℂ)) : 𝕄) * diagonal (fun p ↦ ((b p : ℝ) : ℂ)) =
      diagonal (fun p ↦ ((a p * b p : ℝ) : ℂ)) := by
  rw [diagonal_mul_diagonal]; push_cast; rfl

theorem hermHalf_diagonal (γ : Fin d → ℂ) :
    hermHalf (diagonal γ : 𝕄) = diagonal (fun p ↦ (((γ p).re : ℝ) : ℂ)) := by
  ext i j
  rw [hermHalf, star_eq_conjTranspose, diagonal_conjTranspose]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.smul_apply, Matrix.add_apply, diagonal_apply_eq, Pi.star_apply]
    apply Complex.ext <;> simp [Complex.add_re, Complex.add_im]; ring
  · simp [diagonal_apply_ne _ hij]

theorem hermHalf_I_smul_diagonal_real (ε : ℝ) (a : Fin d → ℝ) :
    hermHalf (I • (ε • (diagonal (fun p ↦ ((a p : ℝ) : ℂ)) : 𝕄))) = 0 := by
  rw [← diagonal_smul, ← diagonal_smul, hermHalf_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [diagonal_apply_ne _ hij]

/-- **Rescaled intertwining.** If `G` intertwines `L` with a matrix `Γ` commuting with `S` up to the remainder
`L G − iεG' − GΓ`, then `V = G S`, `S = diag ρ` (`ρ ≠ 0`), intertwines `L` with `Γ − iε diag(ρ'/ρ)` up to the
same remainder times `S`. -/
theorem rescaled_intertwine_eq (Lm G G' Γ : 𝕄) (ρ ρ' : Fin d → ℝ) (hρ : ∀ p, ρ p ≠ 0) (ε : ℝ)
    (hcomm : (diagonal (fun p ↦ ((ρ p : ℝ) : ℂ)) : 𝕄) * Γ = Γ * diagonal (fun p ↦ ((ρ p : ℝ) : ℂ))) :
    Lm * (G * diagonal (fun p ↦ ((ρ p : ℝ) : ℂ))) -
        I • (ε • (G' * diagonal (fun p ↦ ((ρ p : ℝ) : ℂ)) + G * diagonal (fun p ↦ ((ρ' p : ℝ) : ℂ)))) -
        G * diagonal (fun p ↦ ((ρ p : ℝ) : ℂ)) *
          (Γ - I • (ε • diagonal (fun p ↦ ((ρ' p / ρ p : ℝ) : ℂ)))) =
      (Lm * G - I • (ε • G') - G * Γ) * diagonal (fun p ↦ ((ρ p : ℝ) : ℂ)) := by
  have hS : (diagonal (fun p ↦ ((ρ p : ℝ) : ℂ)) : 𝕄) * diagonal (fun p ↦ ((ρ' p / ρ p : ℝ) : ℂ)) =
      diagonal (fun p ↦ ((ρ' p : ℝ) : ℂ)) := by
    rw [diagonal_real_mul]
    congr 1; funext p; congr 1; field_simp [hρ p]
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_assoc G _ Γ, hcomm,
    Matrix.mul_assoc G _ (diagonal _), hS]
  simp only [Matrix.mul_assoc, Matrix.sub_mul, Matrix.smul_mul, smul_add]
  abel

/-- Gram defect of the rescaled gauge: `S G⋆G S − 1 = S P S` when `G⋆G = diag δ + P` and `ρ² δ = 1`. -/
theorem rescaled_gram_eq (G P : 𝕄) (δ ρ : Fin d → ℝ) (h : star G * G = diagonal (fun p ↦ ((δ p : ℝ) : ℂ)) + P)
    (hρ : ∀ p, ρ p * δ p * ρ p = 1) :
    star (G * diagonal (fun p ↦ ((ρ p : ℝ) : ℂ))) * (G * diagonal (fun p ↦ ((ρ p : ℝ) : ℂ))) - 1 =
      diagonal (fun p ↦ ((ρ p : ℝ) : ℂ)) * P * diagonal (fun p ↦ ((ρ p : ℝ) : ℂ)) := by
  rw [StarMul.star_mul, star_diagonal_real, Matrix.mul_assoc, ← Matrix.mul_assoc (star G), h,
    Matrix.add_mul, Matrix.mul_add, diagonal_real_mul, diagonal_real_mul]
  have h1 : (diagonal (fun p ↦ ((ρ p * (δ p * ρ p) : ℝ) : ℂ)) : 𝕄) = 1 := by
    simp_rw [← mul_assoc, hρ]; push_cast; exact diagonal_one
  rw [h1, Matrix.mul_assoc]; abel

theorem diagonal_real_comm_diagonal (ρ : Fin d → ℝ) (γ : Fin d → ℂ) :
    (diagonal (fun p ↦ ((ρ p : ℝ) : ℂ)) : 𝕄) * diagonal γ = diagonal γ * diagonal (fun p ↦ ((ρ p : ℝ) : ℂ)) := by
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]; simp_rw [mul_comm]

theorem exists_bound_range (b : ℕ → ℝ) (K : ℕ) : ∃ B, 0 ≤ B ∧ ∀ k ≤ K, b k ≤ B :=
  ⟨∑ k ∈ Finset.range (K + 1), |b k|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun k hk ↦
    (le_abs_self _).trans (Finset.single_le_sum (fun i _ ↦ abs_nonneg (b i)) (Finset.mem_range.mpr (by omega)))⟩

theorem exists_bound_range_fin (b : ℕ → Fin d → ℝ) (K : ℕ) : ∃ B, 0 ≤ B ∧ ∀ k ≤ K, ∀ p, b k p ≤ B := by
  obtain ⟨B, hB, h⟩ := exists_bound_range (fun k ↦ ∑ p, |b k p|) K
  exact ⟨B, hB, fun k hk p ↦ (le_abs_self _).trans ((Finset.single_le_sum (fun i _ ↦ abs_nonneg (b k i))
    (Finset.mem_univ p)).trans (h k hk))⟩

theorem exists_bound_Icc {E : Type*} [SeminormedAddCommGroup E] {f : ℝ → E} (hf : ContinuousOn f (Icc 0 1)) :
    ∃ b, 0 ≤ b ∧ ∀ s ∈ Icc (0 : ℝ) 1, ‖f s‖ ≤ b := by
  obtain ⟨b, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact ⟨b, (norm_nonneg _).trans (hb 0 ⟨le_rfl, zero_le_one⟩), hb⟩

/-- `‖Σ_{n=1}^K εⁿ Aₙ‖ ≤ εKB` for `0 ≤ ε ≤ 1` and `‖Aₙ‖ ≤ B`. -/
theorem norm_sum_Ioc_pow_smul_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {ε B : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) 1) (K : ℕ) (A : ℕ → E) (hA : ∀ n ∈ Finset.Ioc 0 K, ‖A n‖ ≤ B) :
    ‖∑ n ∈ Finset.Ioc 0 K, ε ^ n • A n‖ ≤ ε * (K * B) := by
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ n ∈ Finset.Ioc 0 K, ‖ε ^ n • A n‖ ≤ ε * B := by
    intro n hn
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hε.1 _)]
    have hn1 : 1 ≤ n := (Finset.mem_Ioc.mp hn).1
    have hp : ε ^ n ≤ ε := by
      calc ε ^ n ≤ ε ^ 1 := pow_le_pow_of_le_one hε.1 hε.2 hn1
        _ = ε := pow_one ε
    exact mul_le_mul hp (hA n hn) (norm_nonneg _) hε.1
  refine (Finset.sum_le_card_nsmul _ _ _ h).trans (le_of_eq ?_)
  rw [Nat.card_Ioc, nsmul_eq_mul, Nat.sub_zero]; ring

theorem nfXh_eq_zero_of_flat {lam : Fin d → ℝ → ℝ} {L : ℕ → ℝ → 𝕄} (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1))
    (hL : ∀ n, ContDiffOn ℝ ∞ (L n) (Icc 0 1))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (hLflat : ∀ n, 1 ≤ n → FlatAt (Icc 0 1) (L n) s₀) {k : ℕ} (hk : k ≠ 0) : nfXh lam L k s₀ = 0 := by
  rw [nfXh, if_neg hk, nfX_eq_zero_of_flat hlam hL hsep hs₀ hLflat]

theorem cayW_one : cayW (1 : 𝕄) = 1 := by
  have hK : cayK (1 : 𝕄) = (2⁻¹ : ℝ) • 1 := by
    rw [cayK, sub_self, smul_zero, add_zero, Ring.inverse_one]
  have hA : cayA (1 : 𝕄) = 0 := by
    rw [cayA, hK, star_smul, star_trivial, star_one, sub_self]
  rw [cayW, hA, sub_zero, add_zero, Ring.inverse_one, Matrix.one_mul]

/-- **Flatness of the unitary gauge.** Where all the corrections `L_n` (`n ≥ 1`) are flat, `U = 1`. -/
theorem nfU_eq_one_of_flat {lam : Fin d → ℝ → ℝ} {L : ℕ → ℝ → 𝕄} (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1))
    (hL : ∀ n, ContDiffOn ℝ ∞ (L n) (Icc 0 1))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (hLflat : ∀ n, 1 ≤ n → FlatAt (Icc 0 1) (L n) s₀) (K : ℕ) (ε : ℝ) : nfU lam L K ε s₀ = 1 := by
  have hX : ∀ k, k ≠ 0 → nfXh lam L k s₀ = 0 := fun k hk ↦ nfXh_eq_zero_of_flat hlam hL hsep hs₀ hLflat hk
  have hG : nfG lam L K ε s₀ = 1 := by
    rw [nfG_eq_sum, Finset.sum_range_succ', Finset.sum_eq_zero fun k _ ↦ by rw [hX (k + 1) (by omega), smul_zero],
      zero_add, pow_zero, one_smul, nfXh, if_pos rfl]
  have hP : ∀ n, n ≠ 0 → nfGram lam L n s₀ = 0 := by
    intro n hn
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    have h := Finset.mem_antidiagonal.mp hij
    by_cases h1 : ij.1 = 0
    · rw [hX ij.2 (by omega), Matrix.mul_zero]
    · rw [hX ij.1 h1, star_zero, Matrix.zero_mul]
  have hδ : ∀ p, nfδ lam L K ε s₀ p = 1 := by
    intro p
    rw [nfδ, Finset.sum_eq_zero fun n hn ↦ by
      rw [hP n (by have := (Finset.mem_Ioc.mp hn).1; omega)]; simp, add_zero]
  have hS : nfS lam L K ε s₀ = 1 := by
    rw [nfS, ← diagonal_one]
    congr 1; funext p
    rw [nfρ, hδ, Real.sqrt_one, inv_one, Complex.ofReal_one]
  rw [nfU, nfV, hG, hS, Matrix.one_mul, cayW_one]

/-- The real part of a diagonal entry, as a continuous linear functional. -/
def reEntry (p : Fin d) : 𝕄 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ (A p p).re
      map_add' := fun A B ↦ by simp
      map_smul' := fun c A ↦ by simp }

theorem reEntry_apply (p : Fin d) (A : 𝕄) : reEntry p A = (A p p).re := rfl

theorem contDiffOn_nfXh {lam : Fin d → ℝ → ℝ} {L : ℕ → ℝ → 𝕄} (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1))
    (hL : ∀ n, ContDiffOn ℝ ∞ (L n) (Icc 0 1))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s) (k : ℕ) :
    ContDiffOn ℝ ∞ (nfXh lam L k) (Icc 0 1) := by
  by_cases hk : k = 0
  · have h1 : nfXh lam L k = fun _ ↦ 1 := funext fun t ↦ by simp [nfXh, hk]
    rw [h1]; exact contDiffOn_const
  · have h1 : nfXh lam L k = nfX lam L k := funext fun t ↦ by simp [nfXh, hk]
    rw [h1]; exact (contDiffOn_nfRes hlam hL hsep k).2.1

/-- `Γ_T = D + Σ εⁿ Γ_n` commutes with real diagonal matrices. -/
theorem nfΓT_comm (lam : Fin d → ℝ → ℝ) (L : ℕ → ℝ → 𝕄) (K : ℕ) (ε s : ℝ) (ρ : Fin d → ℝ) :
    (diagonal (fun p ↦ ((ρ p : ℝ) : ℂ)) : 𝕄) *
        (diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, ε ^ n • nfΓ lam L n s) =
      (diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, ε ^ n • nfΓ lam L n s) *
        diagonal (fun p ↦ ((ρ p : ℝ) : ℂ)) := by
  rw [Matrix.mul_add, Matrix.add_mul, Finset.mul_sum, Finset.sum_mul, diagonal_real_comm_diagonal]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, nfΓ, diagonal_real_comm_diagonal]

/-- The high Gram part is of order `ε^{K+1}`. -/
theorem norm_sum_high_le {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) (K : ℕ) (F : ℕ → ℕ → 𝕄) {b : ℝ}
    (hF : ∀ a ∈ Finset.range (K + 1), ∀ c ∈ Finset.range (K + 1), ‖F a c‖ ≤ b) :
    ‖∑ a ∈ Finset.range (K + 1), ∑ c ∈ Finset.range (K + 1), (if K < a + c then ε ^ (a + c) else 0) • F a c‖ ≤
      (K + 1) * ((K + 1) * (ε ^ (K + 1) * b)) := by
  have hterm : ∀ a ∈ Finset.range (K + 1), ∀ c ∈ Finset.range (K + 1),
      ‖(if K < a + c then ε ^ (a + c) else 0) • F a c‖ ≤ ε ^ (K + 1) * b := by
    intro a ha c hc
    have hb : 0 ≤ b := (norm_nonneg _).trans (hF a ha c hc)
    rw [norm_smul]
    split_ifs with h
    · rw [Real.norm_of_nonneg (pow_nonneg hε.1 _)]
      exact mul_le_mul (pow_le_pow_of_le_one hε.1 hε.2 (by omega)) (hF a ha c hc) (norm_nonneg _)
        (pow_nonneg hε.1 _)
    · rw [norm_zero, zero_mul]; exact mul_nonneg (pow_nonneg hε.1 _) hb
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ a ∈ Finset.range (K + 1), ‖∑ c ∈ Finset.range (K + 1),
      (if K < a + c then ε ^ (a + c) else 0) • F a c‖ ≤ (K + 1) * (ε ^ (K + 1) * b) := by
    intro a ha
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ (hterm a ha)).trans (le_of_eq ?_))
    rw [Finset.card_range, nsmul_eq_mul]; push_cast; ring
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans (le_of_eq ?_)
  rw [Finset.card_range, nsmul_eq_mul]; push_cast; ring

set_option maxHeartbeats 1600000 in
/-- **The unitary normal form (thm:nf, frame form).** For `λ_p` `C^∞` and pairwise distinct and `L_n` `C^∞` and
Hermitian on `[0, 1]`, there are `ε₀ > 0` and `C` such that for `0 ≤ ε ≤ ε₀` and `s ∈ [0, 1]` the gauge
`U = nfU λ L K ε` is unitary, `‖U − 1‖ ≤ Cε` (and `‖V − 1‖ ≤ 1/8`, `δ > 0` on `[0, 1]`, whence `U` is `C^∞`, `contDiffOn_nfU`), differentiable within `[0, 1]`, and
`‖U⋆ L_T U − iε U⋆U' − Re(D + Σ_{n≤K} εⁿ Γ_n)‖ ≤ C ε^{K+1}` (`Re = hermHalf`, a diagonal matrix). -/
theorem nf_unitary_gauge {lam : Fin d → ℝ → ℝ} {L : ℕ → ℝ → 𝕄}
    (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1)) (hL : ∀ n, ContDiffOn ℝ ∞ (L n) (Icc 0 1))
    (hLh : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (L n s).IsHermitian)
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s) (K : ℕ) :
    ∃ ε₀ > 0, ∃ C : ℝ, ∀ ε ∈ Icc (0 : ℝ) ε₀, ∀ s ∈ Icc (0 : ℝ) 1,
      (∀ t ∈ Icc (0 : ℝ) 1, ‖nfV lam L K ε t - 1‖ ≤ 1 / 8 ∧ ∀ p, 0 < nfδ lam L K ε t p) ∧
      star (nfU lam L K ε s) * nfU lam L K ε s = 1 ∧ ‖nfU lam L K ε s - 1‖ ≤ C * ε ∧
      ∃ U' : 𝕄, HasDerivWithinAt (nfU lam L K ε) U' (Icc 0 1) s ∧
        ‖star (nfU lam L K ε s) * ((diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) +
              ∑ n ∈ Finset.Ioc 0 K, ε ^ n • L n s) * nfU lam L K ε s) -
            I • (ε • (star (nfU lam L K ε s) * U')) -
            hermHalf (diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, ε ^ n • nfΓ lam L n s)‖ ≤
          C * ε ^ (K + 1) := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hnf := contDiffOn_nfRes hlam hL hsep
  -- constants
  obtain ⟨M, hM⟩ := nf_remainder_le hlam hL hsep K
  have hX'c : ∀ k, ContinuousOn (derivWithin (nfX lam L k) (Icc 0 1)) (Icc 0 1) := fun k ↦
    (hnf k).2.1.continuousOn_derivWithin hD (by exact_mod_cast le_top)
  have hXhc : ∀ k, ContinuousOn (nfXh lam L k) (Icc 0 1) := fun k ↦
    (contDiffOn_nfXh hlam hL hsep k).continuousOn
  choose bX hbX0 hbX using fun k ↦ exists_bound_Icc (hnf k).2.1.continuousOn
  choose bX' hbX'0 hbX' using fun k ↦ exists_bound_Icc (hX'c k)
  choose bL hbL0 hbL using fun n ↦ exists_bound_Icc (hL n).continuousOn
  choose bΓ hbΓ0 hbΓ using fun n ↦ exists_bound_Icc (hnf n).2.2.continuousOn
  choose bl hbl0 hbl using fun p ↦ exists_bound_Icc (hlam p).continuousOn
  set Pd : ℕ → ℝ → 𝕄 := fun n t ↦ ∑ ij ∈ Finset.antidiagonal n,
    (star (derivWithin (nfX lam L ij.1) (Icc 0 1) t) * nfXh lam L ij.2 t +
      star (nfXh lam L ij.1 t) * derivWithin (nfX lam L ij.2) (Icc 0 1) t) with hPd
  have hPc : ∀ n, ContinuousOn (nfGram lam L n) (Icc 0 1) := by
    intro n
    show ContinuousOn (fun t ↦ ∑ ij ∈ Finset.antidiagonal n, star (nfXh lam L ij.1 t) * nfXh lam L ij.2 t) _
    exact continuousOn_finset_sum _ fun ij _ ↦ (hXhc ij.1).star.mul (hXhc ij.2)
  have hPdc : ∀ n, ContinuousOn (Pd n) (Icc 0 1) := fun n ↦
    continuousOn_finset_sum _ fun ij _ ↦ ((hX'c ij.1).star.mul (hXhc ij.2)).add ((hXhc ij.1).star.mul (hX'c ij.2))
  choose bg hbg0 hbg using fun n p ↦ exists_bound_Icc ((reEntry p).continuous.comp_continuousOn (hPc n))
  choose bg' hbg'0 hbg' using fun n p ↦ exists_bound_Icc ((reEntry p).continuous.comp_continuousOn (hPdc n))
  obtain ⟨B1, hB10, hB1⟩ := exists_bound_range (fun k ↦ bX k + bX' k + bL k + bΓ k) K
  obtain ⟨B2, hB20, hB2⟩ := exists_bound_range_fin (fun n p ↦ bg n p + bg' n p) K
  obtain ⟨B3, hB30, hB3⟩ := exists_bound_range_fin (fun _ p ↦ bl p) 0
  set B := B1 + B2 + B3 + |M| with hB
  have hB0 : 0 ≤ B := by positivity
  have hMB : M ≤ B := by linarith [le_abs_self M]
  have hXB : ∀ k ≤ K, ∀ t ∈ Icc (0 : ℝ) 1, ‖nfX lam L k t‖ ≤ B := fun k hk t ht ↦ by
    have := hB1 k hk; have := hbX k t ht; linarith [hbX'0 k, hbL0 k, hbΓ0 k, abs_nonneg M]
  have hX'B : ∀ k ≤ K, ∀ t ∈ Icc (0 : ℝ) 1, ‖derivWithin (nfX lam L k) (Icc 0 1) t‖ ≤ B := fun k hk t ht ↦ by
    have := hB1 k hk; have := hbX' k t ht; linarith [hbX0 k, hbL0 k, hbΓ0 k, abs_nonneg M]
  have hLB : ∀ k ≤ K, ∀ t ∈ Icc (0 : ℝ) 1, ‖L k t‖ ≤ B := fun k hk t ht ↦ by
    have := hB1 k hk; have := hbL k t ht; linarith [hbX0 k, hbX'0 k, hbΓ0 k, abs_nonneg M]
  have hΓB : ∀ k ≤ K, ∀ t ∈ Icc (0 : ℝ) 1, ‖nfΓ lam L k t‖ ≤ B := fun k hk t ht ↦ by
    have := hB1 k hk; have := hbΓ k t ht; linarith [hbX0 k, hbX'0 k, hbL0 k, abs_nonneg M]
  have hgB : ∀ n ≤ K, ∀ p, ∀ t ∈ Icc (0 : ℝ) 1, ‖reEntry p (nfGram lam L n t)‖ ≤ B := fun n hn p t ht ↦ by
    have := hB2 n hn p; have := hbg n p t ht; simp only [Function.comp] at this
    linarith [hbg'0 n p, abs_nonneg M]
  have hg'B : ∀ n ≤ K, ∀ p, ∀ t ∈ Icc (0 : ℝ) 1, ‖reEntry p (Pd n t)‖ ≤ B := fun n hn p t ht ↦ by
    have := hB2 n hn p; have := hbg' n p t ht; simp only [Function.comp] at this
    linarith [hbg0 n p, abs_nonneg M]
  have hlB : ∀ t ∈ Icc (0 : ℝ) 1, ‖(diagonal (fun p ↦ ((lam p t : ℝ) : ℂ)) : 𝕄)‖ ≤ B := fun t ht ↦
    norm_diagonal_real_le hB0 fun p ↦ by
      have := hB3 0 le_rfl p; have := hbl p t ht; rw [Real.norm_eq_abs] at this
      linarith [abs_nonneg M]
  have hXhB : ∀ k ≤ K, ∀ t ∈ Icc (0 : ℝ) 1, ‖nfXh lam L k t‖ ≤ B + 1 := fun k hk t ht ↦ by
    by_cases h0 : k = 0
    · rw [nfXh, if_pos h0]; linarith [norm_one_le_one (d := d)]
    · rw [nfXh, if_neg h0]; linarith [hXB k hk t ht]
  -- the smallness threshold
  have hden : 0 < 24 * ((K : ℝ) + 1) * (B + 1) := by positivity
  set P0 : ℝ := 2 * (K + 1) ^ 2 * (B + 1) ^ 2 with hP0
  set R0 : ℝ := 4 * (K * B + 1) * P0 with hR0
  set ℓ : ℝ := B + 3 * K * B with hℓ
  set b : ℝ := 4 * K * B with hb
  have hP00 : 0 ≤ P0 := by positivity
  have hR00 : 0 ≤ R0 := by positivity
  have hℓ0 : 0 ≤ ℓ := by positivity
  have hb0 : 0 ≤ b := by positivity
  refine ⟨1 / (24 * ((K : ℝ) + 1) * (B + 1)), by positivity,
    2 * B + 12 * ℓ * R0 + (38 * b + 6) * R0 + 6 * R0 + 3 * K * B, fun ε hε s hs ↦ ?_⟩
  have hε0 : 0 ≤ ε := hε.1
  have hεsmall : ε * (24 * ((K : ℝ) + 1) * (B + 1)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hε.2 hden.le
    rwa [one_div, inv_mul_cancel₀ hden.ne'] at this
  have hK0 : (0 : ℝ) ≤ K := K.cast_nonneg
  have hKB : (K : ℝ) * B ≤ ((K : ℝ) + 1) * (B + 1) :=
    mul_le_mul (by linarith) (by linarith) hB0 (by linarith)
  have hX1 : (1 : ℝ) ≤ 24 * ((K : ℝ) + 1) * (B + 1) := by
    have : (1 : ℝ) ≤ ((K : ℝ) + 1) * (B + 1) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    linarith
  have hε1 : ε ≤ 1 := (le_mul_of_one_le_right hε0 hX1).trans hεsmall
  have hεI : ε ∈ Icc (0 : ℝ) 1 := ⟨hε0, hε1⟩
  have hεKB : ε * (K * B) ≤ 1 / 24 := by
    have h1 := mul_le_mul_of_nonneg_left hKB hε0
    have h2 : ε * (24 * ((K : ℝ) + 1) * (B + 1)) = 24 * (ε * (((K : ℝ) + 1) * (B + 1))) := by ring
    linarith
  have hKB0 : 0 ≤ (K : ℝ) * B := by positivity
  have hεKB' : ε * (K * B) ≤ K * B := mul_le_of_le_one_left hKB0 hε1
  -- the scalar data
  set δ' : ℝ → Fin d → ℝ := fun t p ↦ ∑ n ∈ Finset.Ioc 0 K, ε ^ n * reEntry p (Pd n t) with hδ'
  have hδ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, |nfδ lam L K ε t p - 1| ≤ ε * (K * B) ∧ |δ' t p| ≤ ε * (K * B) ∧
      HasDerivWithinAt (fun t ↦ nfδ lam L K ε t p) (δ' t p) (Icc 0 1) t := by
    intro t ht p
    refine ⟨?_, ?_, ?_⟩
    · have e : nfδ lam L K ε t p - 1 = ∑ n ∈ Finset.Ioc 0 K, ε ^ n • reEntry p (nfGram lam L n t) := by
        rw [nfδ, add_sub_cancel_left]; rfl
      rw [e, ← Real.norm_eq_abs]
      exact norm_sum_Ioc_pow_smul_le hεI K _ fun n hn ↦ hgB n (Finset.mem_Ioc.mp hn).2 p t ht
    · rw [← Real.norm_eq_abs]
      exact norm_sum_Ioc_pow_smul_le hεI K (fun n ↦ reEntry p (Pd n t)) fun n hn ↦
        hg'B n (Finset.mem_Ioc.mp hn).2 p t ht
    · have hg : ∀ n, HasDerivWithinAt (fun t ↦ reEntry p (nfGram lam L n t)) (reEntry p (Pd n t)) (Icc 0 1) t :=
        fun n ↦ (reEntry p).hasFDerivAt.comp_hasDerivWithinAt t (hasDerivWithinAt_nfGram hlam hL hsep n ht)
      show HasDerivWithinAt (fun t ↦ 1 + ∑ n ∈ Finset.Ioc 0 K, ε ^ n * reEntry p (nfGram lam L n t)) _ _ _
      exact (HasDerivWithinAt.fun_sum fun n _ ↦ (hg n).const_mul (ε ^ n)).const_add 1
  set ρ' : ℝ → Fin d → ℝ := fun t p ↦ -(δ' t p / (2 * √(nfδ lam L K ε t p))) / √(nfδ lam L K ε t p) ^ 2 with hρ'
  have hρ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, |nfρ lam L K ε t p - 1| ≤ ε * (K * B) ∧ |nfρ lam L K ε t p| ≤ 2 ∧
      nfρ lam L K ε t p ≠ 0 ∧ |ρ' t p| ≤ ε * (K * B) ∧ |ρ' t p / nfρ lam L K ε t p| ≤ 2 * (ε * (K * B)) ∧
      nfρ lam L K ε t p * nfδ lam L K ε t p * nfρ lam L K ε t p = 1 ∧
      HasDerivWithinAt (fun t ↦ nfρ lam L K ε t p) (ρ' t p) (Icc 0 1) t := by
    intro t ht p
    obtain ⟨h1, h2, h3⟩ := hδ t ht p
    set x := nfδ lam L K ε t p with hx
    have hx0 : 23 / 24 ≤ x := by have := (abs_le.mp h1).1; linarith
    have hx1 : x ≤ 25 / 24 := by have := (abs_le.mp h1).2; linarith
    set q := √x with hq
    have hqq : q * q = x := Real.mul_self_sqrt (by linarith)
    have hq0 : 0 ≤ q := Real.sqrt_nonneg x
    have hq45 : 4 / 5 ≤ q := by
      by_contra h; push_neg at h
      have := mul_self_lt_mul_self hq0 h; linarith
    have hq2 : q ≤ 2 := by
      by_contra h; push_neg at h
      have := mul_self_lt_mul_self (by norm_num) h; linarith
    have hqne : q ≠ 0 := by linarith
    have hρq : nfρ lam L K ε t p = q⁻¹ := rfl
    have hqi : q⁻¹ ≤ 5 / 4 := inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
    have hqi0 : 0 < q⁻¹ := inv_pos.mpr (by linarith)
    have hq3 : 1 ≤ 2 * q * q ^ 2 := by
      have h := pow_le_pow_left₀ (by norm_num) hq45 3
      have e : 2 * q * q ^ 2 = 2 * q ^ 3 := by ring
      norm_num at h; linarith
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hρq]
      have e : q⁻¹ - 1 = (1 - x) * (q⁻¹ * (1 + q)⁻¹) := by
        rw [← hqq]; field_simp; ring
      have hb : q⁻¹ * (1 + q)⁻¹ ≤ 1 := by
        have h9 : (1 + q)⁻¹ ≤ 5 / 9 := inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
        have := mul_le_mul hqi h9 (inv_pos.mpr (by linarith)).le (by norm_num)
        linarith
      have hpos : 0 < q⁻¹ * (1 + q)⁻¹ := mul_pos hqi0 (inv_pos.mpr (by linarith))
      rw [e, abs_mul, abs_sub_comm, abs_of_pos hpos]
      exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans h1
    · rw [hρq, abs_of_pos hqi0]; linarith
    · rw [hρq]; exact hqi0.ne'
    · show |-(δ' t p / (2 * q)) / q ^ 2| ≤ _
      rw [neg_div, div_div, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * q * q ^ 2)]
      exact (div_le_self (abs_nonneg _) hq3).trans h2
    · show |-(δ' t p / (2 * q)) / q ^ 2 / q⁻¹| ≤ _
      rw [div_inv_eq_mul, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < q)]
      have : |-(δ' t p / (2 * q)) / q ^ 2| ≤ ε * (K * B) := by
        rw [neg_div, div_div, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * q * q ^ 2)]
        exact (div_le_self (abs_nonneg _) hq3).trans h2
      have := mul_le_mul this hq2 (by linarith) (by positivity)
      linarith
    · rw [hρq, ← hqq]; field_simp
    · exact (h3.sqrt (by linarith)).inv hqne
  -- matrix data
  set Sd' : ℝ → 𝕄 := fun t ↦ diagonal (fun p ↦ ((ρ' t p : ℝ) : ℂ)) with hSd'
  set G' : ℝ → 𝕄 := fun t ↦ ∑ k ∈ Finset.Ioc 0 K, ε ^ k • derivWithin (nfX lam L k) (Icc 0 1) t with hG'
  set V' : ℝ → 𝕄 := fun t ↦ G' t * nfS lam L K ε t + nfG lam L K ε t * Sd' t with hV'
  have hS : ∀ t ∈ Icc (0 : ℝ) 1, ‖nfS lam L K ε t‖ ≤ 2 ∧ ‖nfS lam L K ε t - 1‖ ≤ ε * (K * B) ∧
      ‖Sd' t‖ ≤ ε * (K * B) ∧ HasDerivWithinAt (nfS lam L K ε) (Sd' t) (Icc 0 1) t := by
    intro t ht
    refine ⟨norm_diagonal_real_le (by norm_num) fun p ↦ (hρ t ht p).2.1, ?_,
      norm_diagonal_real_le (by positivity) fun p ↦ (hρ t ht p).2.2.2.1,
      hasDerivWithinAt_diagonal_real fun p ↦ (hρ t ht p).2.2.2.2.2.2⟩
    have e : nfS lam L K ε t - 1 = diagonal (fun p ↦ ((nfρ lam L K ε t p - 1 : ℝ) : ℂ)) := by
      rw [nfS, ← diagonal_one, diagonal_sub]; congr 1; funext p; simp
    rw [e]; exact norm_diagonal_real_le (by positivity) fun p ↦ (hρ t ht p).1
  have hG : ∀ t ∈ Icc (0 : ℝ) 1, ‖nfG lam L K ε t - 1‖ ≤ ε * (K * B) ∧ ‖nfG lam L K ε t‖ ≤ 2 ∧
      ‖G' t‖ ≤ ε * (K * B) ∧ HasDerivWithinAt (nfG lam L K ε) (G' t) (Icc 0 1) t := by
    intro t ht
    have h1 : ‖nfG lam L K ε t - 1‖ ≤ ε * (K * B) := by
      rw [nfG, add_sub_cancel_left]
      exact norm_sum_Ioc_pow_smul_le hεI K _ fun n hn ↦ hXB n (Finset.mem_Ioc.mp hn).2 t ht
    refine ⟨h1, ?_, norm_sum_Ioc_pow_smul_le hεI K _ fun n hn ↦ hX'B n (Finset.mem_Ioc.mp hn).2 t ht, ?_⟩
    · have := norm_le_insert' (nfG lam L K ε t) 1
      linarith [norm_one_le_one (d := d), norm_sub_norm_le (nfG lam L K ε t) 1]
    · show HasDerivWithinAt (fun t ↦ 1 + ∑ k ∈ Finset.Ioc 0 K, ε ^ k • nfX lam L k t) _ _ _
      exact (HasDerivWithinAt.fun_sum fun k _ ↦
        (((hnf k).2.1.differentiableOn (by simp)) t ht).hasDerivWithinAt.const_smul (ε ^ k)).const_add 1
  have hV : ∀ t ∈ Icc (0 : ℝ) 1, ‖nfV lam L K ε t - 1‖ ≤ 1 / 8 ∧ ‖nfV lam L K ε t - 1‖ ≤ 3 * (ε * (K * B)) ∧
      ‖V' t‖ ≤ 4 * K * B ∧ HasDerivWithinAt (nfV lam L K ε) (V' t) (Icc 0 1) t := by
    intro t ht
    obtain ⟨hS1, hS2, hS3, hS4⟩ := hS t ht
    obtain ⟨hG1, hG2, hG3, hG4⟩ := hG t ht
    have e : nfV lam L K ε t - 1 = (nfG lam L K ε t - 1) * nfS lam L K ε t + (nfS lam L K ε t - 1) := by
      rw [nfV, Matrix.sub_mul, Matrix.one_mul]; abel
    have h3 : ‖nfV lam L K ε t - 1‖ ≤ 3 * (ε * (K * B)) := by
      rw [e]
      refine (norm_add_le _ _).trans ?_
      have := (norm_mul_le (nfG lam L K ε t - 1) (nfS lam L K ε t)).trans
        (mul_le_mul hG1 hS1 (norm_nonneg _) (by positivity))
      linarith
    refine ⟨by linarith, h3, ?_, hG4.mul hS4⟩
    refine (norm_add_le _ _).trans ?_
    have a1 := (norm_mul_le (G' t) (nfS lam L K ε t)).trans (mul_le_mul hG3 hS1 (norm_nonneg _) (by positivity))
    have a2 := (norm_mul_le (nfG lam L K ε t) (Sd' t)).trans (mul_le_mul hG2 hS3 (norm_nonneg _) (by norm_num))
    linarith
  -- the high Gram part
  set Ph' : ℝ → 𝕄 := fun t ↦ ∑ a ∈ Finset.range (K + 1), ∑ c ∈ Finset.range (K + 1),
    (if K < a + c then ε ^ (a + c) else 0) •
      (star (derivWithin (nfX lam L a) (Icc 0 1) t) * nfXh lam L c t +
        star (nfXh lam L a t) * derivWithin (nfX lam L c) (Icc 0 1) t) with hPh'
  have hPh : ∀ t ∈ Icc (0 : ℝ) 1, ‖nfPh lam L K ε t‖ ≤ ε ^ (K + 1) * P0 ∧ ‖Ph' t‖ ≤ ε ^ (K + 1) * P0 ∧
      HasDerivWithinAt (nfPh lam L K ε) (Ph' t) (Icc 0 1) t := by
    intro t ht
    have hlt : ∀ a ∈ Finset.range (K + 1), a ≤ K := fun a ha ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hXhd : ∀ a, HasDerivWithinAt (nfXh lam L a) (derivWithin (nfX lam L a) (Icc 0 1) t) (Icc 0 1) t :=
      fun a ↦ hasDerivWithinAt_nfXh hlam hL hsep a ht
    have hB1' : B ≤ B + 1 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · refine (norm_sum_high_le hεI K (fun a c ↦ star (nfXh lam L a t) * nfXh lam L c t) (b := 2 * (B + 1) ^ 2)
        fun a ha c hc ↦ ?_).trans (le_of_eq (by rw [hP0]; ring))
      refine (norm_mul_le _ _).trans ?_
      rw [norm_star]
      have := mul_le_mul (hXhB a (hlt a ha) t ht) (hXhB c (hlt c hc) t ht) (norm_nonneg _) (by linarith)
      linarith [sq_nonneg (B + 1)]
    · refine (norm_sum_high_le hεI K (fun a c ↦ star (derivWithin (nfX lam L a) (Icc 0 1) t) * nfXh lam L c t +
        star (nfXh lam L a t) * derivWithin (nfX lam L c) (Icc 0 1) t) (b := 2 * (B + 1) ^ 2)
        fun a ha c hc ↦ ?_).trans (le_of_eq (by rw [hP0]; ring))
      refine (norm_add_le _ _).trans ?_
      have a1 := (norm_mul_le (star (derivWithin (nfX lam L a) (Icc 0 1) t)) (nfXh lam L c t)).trans
        (mul_le_mul ((norm_star _).le.trans ((hX'B a (hlt a ha) t ht).trans hB1')) (hXhB c (hlt c hc) t ht)
          (norm_nonneg _) (by linarith))
      have a2 := (norm_mul_le (star (nfXh lam L a t)) (derivWithin (nfX lam L c) (Icc 0 1) t)).trans
        (mul_le_mul ((norm_star _).le.trans (hXhB a (hlt a ha) t ht)) ((hX'B c (hlt c hc) t ht).trans hB1')
          (norm_nonneg _) (by linarith))
      linarith
    · show HasDerivWithinAt (fun t ↦ ∑ a ∈ Finset.range (K + 1), ∑ c ∈ Finset.range (K + 1),
        (if K < a + c then ε ^ (a + c) else 0) • (star (nfXh lam L a t) * nfXh lam L c t)) _ _ _
      exact HasDerivWithinAt.fun_sum fun a _ ↦ HasDerivWithinAt.fun_sum fun c _ ↦
        (((hXhd a).star.mul (hXhd c)).const_smul (if K < a + c then ε ^ (a + c) else 0)).congr_of_mem
          (fun y _ ↦ rfl) ht
  have hgram : ∀ t ∈ Icc (0 : ℝ) 1, star (nfV lam L K ε t) * nfV lam L K ε t - 1 =
      nfS lam L K ε t * nfPh lam L K ε t * nfS lam L K ε t := fun t ht ↦
    rescaled_gram_eq _ _ _ _ (by rw [nfG_gram, nfGram_low_eq hlam hL hLh hsep K ε ht])
      fun p ↦ (hρ t ht p).2.2.2.2.2.1
  -- the estimates at `s`
  obtain ⟨hS1, hS2, hS3, hS4⟩ := hS s hs
  obtain ⟨hG1, hG2, hG3, hG4⟩ := hG s hs
  obtain ⟨hV1, hV2, hV3, hV4⟩ := hV s hs
  obtain ⟨hP1, hP2, hP3⟩ := hPh s hs
  set E : ℝ := ε ^ (K + 1) with hE
  have hE0 : 0 ≤ E := pow_nonneg hε0 _
  have hEε : E ≤ ε := by
    calc E ≤ ε ^ 1 := pow_le_pow_of_le_one hε0 hε1 (by omega)
      _ = ε := pow_one ε
  have hr : ‖star (nfV lam L K ε s) * nfV lam L K ε s - 1‖ ≤ R0 * E := by
    rw [hgram s hs]
    have := (norm_mul_le (nfS lam L K ε s * nfPh lam L K ε s) (nfS lam L K ε s)).trans
      (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hS1 hP1 (norm_nonneg _) (by norm_num))) hS1
        (norm_nonneg _) (by positivity))
    refine this.trans ?_
    rw [hR0]
    have := mul_nonneg (mul_nonneg hKB0 hP00) hE0
    linarith
  have hr' : ‖star (V' s) * nfV lam L K ε s + star (nfV lam L K ε s) * V' s‖ ≤ R0 * E := by
    have d1 : HasDerivWithinAt (fun t ↦ star (nfV lam L K ε t) * nfV lam L K ε t)
        (star (V' s) * nfV lam L K ε s + star (nfV lam L K ε s) * V' s) (Icc 0 1) s := hV4.star.mul hV4
    have d2 : HasDerivWithinAt (fun t ↦ star (nfV lam L K ε t) * nfV lam L K ε t)
        ((Sd' s * nfPh lam L K ε s + nfS lam L K ε s * Ph' s) * nfS lam L K ε s +
          nfS lam L K ε s * nfPh lam L K ε s * Sd' s) (Icc 0 1) s := by
      refine (((hS4.mul hP3).mul hS4).const_add 1).congr_of_mem (fun t ht ↦ ?_) hs
      show _ = 1 + nfS lam L K ε t * nfPh lam L K ε t * nfS lam L K ε t
      rw [← hgram t ht]; abel
    rw [(hD s hs).eq_deriv _ d1 d2]
    refine (norm_add_le _ _).trans ?_
    have a1 : ‖Sd' s * nfPh lam L K ε s + nfS lam L K ε s * Ph' s‖ ≤ ε * (K * B) * (E * P0) + 2 * (E * P0) :=
      (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans (mul_le_mul hS3 hP1 (norm_nonneg _)
        (by positivity))) ((norm_mul_le _ _).trans (mul_le_mul hS1 hP2 (norm_nonneg _) (by norm_num))))
    have a2 := (norm_mul_le (Sd' s * nfPh lam L K ε s + nfS lam L K ε s * Ph' s) (nfS lam L K ε s)).trans
      (mul_le_mul a1 hS1 (norm_nonneg _) (by positivity))
    have a3 := (norm_mul_le (nfS lam L K ε s * nfPh lam L K ε s) (Sd' s)).trans
      (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hS1 hP1 (norm_nonneg _) (by norm_num))) hS3
        (norm_nonneg _) (by positivity))
    have hEP : 0 ≤ E * P0 := by positivity
    have a4 : ε * (K * B) * (E * P0) ≤ K * B * (E * P0) := mul_le_mul_of_nonneg_right hεKB' hEP
    rw [hR0]
    linarith
  -- the intertwining defect
  set LT : 𝕄 := diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, ε ^ n • L n s with hLT
  set ΓT : 𝕄 := diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, ε ^ n • nfΓ lam L n s with hΓT
  set 𝒟 : 𝕄 := ΓT - I • (ε • diagonal (fun p ↦ ((ρ' s p / nfρ lam L K ε s p : ℝ) : ℂ))) with h𝒟
  have he : ‖LT * nfV lam L K ε s - I • (ε • V' s) - nfV lam L K ε s * 𝒟‖ ≤ 2 * B * E := by
    have heq := rescaled_intertwine_eq LT (nfG lam L K ε s) (G' s) ΓT (fun p ↦ nfρ lam L K ε s p) (fun p ↦ ρ' s p)
      (fun p ↦ (hρ s hs p).2.2.1) ε (nfΓT_comm lam L K ε s _)
    have hrem : ‖LT * nfG lam L K ε s - I • (ε • G' s) - nfG lam L K ε s * ΓT‖ ≤ M * E := hM s hs ε hεI
    refine (le_of_eq (congrArg norm heq : ‖_‖ = ‖(LT * nfG lam L K ε s - I • (ε • G' s) -
      nfG lam L K ε s * ΓT) * nfS lam L K ε s‖)).trans ?_
    refine (norm_mul_le _ _).trans ?_
    have := mul_le_mul hrem hS1 (norm_nonneg _) ((norm_nonneg _).trans hrem)
    have := mul_le_mul_of_nonneg_right hMB hE0
    linarith
  have hnIs : ∀ X : 𝕄, ‖I • (ε • X)‖ = ε * ‖X‖ := fun X ↦ by
    rw [norm_smul, Complex.norm_I, one_mul, norm_smul, Real.norm_of_nonneg hε0]
  have hLTn : ‖LT‖ ≤ ℓ := by
    refine (norm_add_le _ _).trans ?_
    have := norm_sum_Ioc_pow_smul_le hεI K (fun n ↦ L n s) fun n hn ↦ hLB n (Finset.mem_Ioc.mp hn).2 s hs
    have := hlB s hs
    rw [hℓ]; linarith
  have hΓTn : ‖ΓT‖ ≤ B + K * B := by
    refine (norm_add_le _ _).trans ?_
    have := norm_sum_Ioc_pow_smul_le hεI K (fun n ↦ nfΓ lam L n s) fun n hn ↦ hΓB n (Finset.mem_Ioc.mp hn).2 s hs
    have := hlB s hs
    linarith
  have h𝒟n : ‖𝒟‖ ≤ ℓ := by
    refine (norm_sub_le _ _).trans ?_
    rw [hnIs]
    have hd : ‖(diagonal (fun p ↦ ((ρ' s p / nfρ lam L K ε s p : ℝ) : ℂ)) : 𝕄)‖ ≤ 2 * (ε * (K * B)) :=
      norm_diagonal_real_le (by positivity) fun p ↦ (hρ s hs p).2.2.2.2.1
    have := mul_le_mul hε1 hd (norm_nonneg _) zero_le_one
    rw [hℓ]; linarith
  have hLTh : star LT = LT := by
    rw [hLT, star_add, star_diagonal_real, star_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [star_smul, star_trivial, star_eq_conjTranspose, (hLh n s hs).eq]
  obtain ⟨W', hW, hWu, hWV, -, hfin⟩ := cay_intertwine hs hV4 (fun t ht ↦ (hV t ht).1) hε0 hV3 hr hr' he hLTn h𝒟n
  have hfin := hfin hLTh (hD s hs)
  rw [h𝒟, hermHalf_sub, hermHalf_I_smul_diagonal_real, sub_zero] at hfin
  have hX : ε * ((38 * b + 6) * (R0 * E)) ≤ (38 * b + 6) * (R0 * E) :=
    mul_le_of_le_one_left (by positivity) hε1
  refine ⟨fun t ht ↦ ⟨(hV t ht).1, fun p ↦ ?_⟩, hWu, ?_, W', hW, hfin.trans ?_⟩
  · have := (abs_le.mp ((hδ t ht p).1.trans hεKB)).1
    linarith
  · have h1 : ‖cayW (nfV lam L K ε s) - 1‖ ≤ 6 * (R0 * E) + 3 * (ε * (K * B)) := by
      have := norm_add_le (cayW (nfV lam L K ε s) - nfV lam L K ε s) (nfV lam L K ε s - 1)
      rw [sub_add_sub_cancel] at this
      linarith
    refine h1.trans ?_
    have hRE : R0 * E ≤ R0 * ε := mul_le_mul_of_nonneg_left hEε hR00
    have hrest : 0 ≤ (2 * B + 12 * ℓ * R0 + (38 * b + 6) * R0) * ε := by positivity
    linarith
  · have hrest : 0 ≤ (6 * R0 + 3 * K * B) * E := by positivity
    linarith

end RoundedClocksExt
