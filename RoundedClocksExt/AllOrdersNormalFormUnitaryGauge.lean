/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersNormalFormCayley
public import RoundedClocksExt.AllOrdersNormalFormGram
public import RoundedClocksExt.AllOrdersNormalFormFlat

/-!
# Target C (item 15a, thm:nf): a smooth unitary normal-form gauge

In a frame where the generator is `L_T = D + Σ_{n≤K} εⁿ L_n` (`D = diag λ`, `L_n` Hermitian, `ε = 1/T`), the
polynomial gauge `G = 1 + Σ_{k≤K} εᵏ X_k` of `nf_remainder_le` intertwines `L_T` with the diagonal
`D + Σ εⁿ Γ_n` up to `O(ε^{K+1})`, but is not unitary. Its Gram matrix is
`G⋆G = Σ_{n≤K} εⁿ P_n + P_high`, where the `P_n` (`nfGram`) are diagonal (`nfGram_eq_diagonal`) and `P_high`
collects the products of total order `> K`. Rescaling by `Δ^{-1/2}`, `Δ = Σ_{n≤K} εⁿ P_n = diag δ`, gives
`V = G Δ^{-1/2}` with `V⋆V − 1 = Δ^{-1/2} P_high Δ^{-1/2} = O(ε^{K+1})` together with its derivative, and `V` still
intertwines `L_T` with a diagonal `𝒟`. The Cayley unitarization `U = cayW V` (`AllOrdersNormalFormCayley.lean`) is
exactly unitary and
`U⋆ L_T U − iε U⋆U' = D + Σ_{n≤K} εⁿ diag(Re γ_{n,p}) + O(ε^{K+1})` uniformly on `[0, 1]`,
with `U = 1 + O(ε)`, and `U = 1` wherever the corrections `L_n` are flat.

* `nfU`: the gauge; `nf_unitary_gauge`: the normal form; `nfU_eq_one_of_flat`: flatness.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The polynomial gauge `G = 1 + Σ_{k=1}^K εᵏ X_k`. -/
def nfG (lam : Fin d → ℝ → ℝ) (L : ℕ → ℝ → 𝕄) (K : ℕ) (ε s : ℝ) : 𝕄 :=
  1 + ∑ k ∈ Finset.Ioc 0 K, ε ^ k • nfX lam L k s

/-- The diagonal of the low part of the Gram matrix: `δ_p = 1 + Σ_{n=1}^K εⁿ Re (P_n)_pp`. -/
def nfδ (lam : Fin d → ℝ → ℝ) (L : ℕ → ℝ → 𝕄) (K : ℕ) (ε s : ℝ) (p : Fin d) : ℝ :=
  1 + ∑ n ∈ Finset.Ioc 0 K, ε ^ n * (nfGram lam L n s p p).re

/-- `ρ_p = δ_p^{-1/2}`. -/
def nfρ (lam : Fin d → ℝ → ℝ) (L : ℕ → ℝ → 𝕄) (K : ℕ) (ε s : ℝ) (p : Fin d) : ℝ :=
  (Real.sqrt (nfδ lam L K ε s p))⁻¹

/-- `Δ^{-1/2} = diag ρ`. -/
def nfS (lam : Fin d → ℝ → ℝ) (L : ℕ → ℝ → 𝕄) (K : ℕ) (ε s : ℝ) : 𝕄 :=
  diagonal (fun p ↦ ((nfρ lam L K ε s p : ℝ) : ℂ))

/-- The nearly unitary gauge `V = G Δ^{-1/2}`. -/
def nfV (lam : Fin d → ℝ → ℝ) (L : ℕ → ℝ → 𝕄) (K : ℕ) (ε s : ℝ) : 𝕄 :=
  nfG lam L K ε s * nfS lam L K ε s

/-- **The unitary normal-form gauge** `U = cayW (G Δ^{-1/2})`. -/
def nfU (lam : Fin d → ℝ → ℝ) (L : ℕ → ℝ → 𝕄) (K : ℕ) (ε s : ℝ) : 𝕄 :=
  cayW (nfV lam L K ε s)

/-- The high part of the Gram matrix: products `εᵃ⁺ᵇ X̂_a⋆X̂_b` with `a, b ≤ K < a + b`. -/
def nfPh (lam : Fin d → ℝ → ℝ) (L : ℕ → ℝ → 𝕄) (K : ℕ) (ε s : ℝ) : 𝕄 :=
  ∑ a ∈ Finset.range (K + 1), ∑ b ∈ Finset.range (K + 1),
    (if K < a + b then ε ^ (a + b) else 0) • (star (nfXh lam L a s) * nfXh lam L b s)

theorem sum_Ioc_zero_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (K : ℕ) :
    ∑ k ∈ Finset.Ioc 0 K, f k = ∑ k ∈ Finset.range K, f (k + 1) := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_Ioc_succ_top (Nat.zero_le K) f, ih, Finset.sum_range_succ]

theorem nfG_eq_sum (lam : Fin d → ℝ → ℝ) (L : ℕ → ℝ → 𝕄) (K : ℕ) (ε s : ℝ) :
    nfG lam L K ε s = ∑ a ∈ Finset.range (K + 1), ε ^ a • nfXh lam L a s := by
  rw [Finset.sum_range_succ', nfG, sum_Ioc_zero_eq_sum_range, nfXh, if_pos rfl, pow_zero, one_smul,
    add_comm (1 : 𝕄)]
  refine congrArg (· + 1) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [nfXh, if_neg (Nat.succ_ne_zero k)]

/-- Splitting a square double sum into the triangle `a + b ≤ K` (by antidiagonals) and the rest. -/
theorem sum_range_sq_split {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) (K : ℕ) :
    ∑ a ∈ Finset.range (K + 1), ∑ b ∈ Finset.range (K + 1), f a b =
      ∑ n ∈ Finset.range (K + 1), ∑ ij ∈ Finset.antidiagonal n, f ij.1 ij.2 +
        ∑ a ∈ Finset.range (K + 1), ∑ b ∈ Finset.range (K + 1), (if K < a + b then f a b else 0) := by
  have hsplit : ∀ a b, f a b = (if a + b ≤ K then f a b else 0) + (if K < a + b then f a b else 0) := by
    intro a b
    by_cases h : a + b ≤ K
    · rw [if_pos h, if_neg (by omega), add_zero]
    · rw [if_neg h, if_pos (by omega), zero_add]
  have e1 : ∀ a ∈ Finset.range (K + 1), ∑ b ∈ Finset.range (K + 1), (if a + b ≤ K then f a b else 0) =
      ∑ b ∈ Finset.range (K + 1 - a), f a b := by
    intro a ha
    rw [← Finset.sum_filter]
    congr 1
    ext b
    simp only [Finset.mem_filter, Finset.mem_range]
    have := Finset.mem_range.mp ha
    omega
  have e2 : ∑ n ∈ Finset.range (K + 1), ∑ ij ∈ Finset.antidiagonal n, f ij.1 ij.2 =
      ∑ a ∈ Finset.range (K + 1), ∑ b ∈ Finset.range (K + 1 - a), f a b := by
    simp_rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ f]
    rw [Finset.sum_comm' (s' := fun k ↦ Finset.Ico k (K + 1)) (t' := Finset.range (K + 1))]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_Ico_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_sub_cancel_left]
    · intro n k
      simp only [Finset.mem_range, Finset.mem_Ico, Nat.succ_eq_add_one]
      omega
  conv_lhs => enter [2, a, 2, b]; rw [hsplit a b]
  simp_rw [Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl e1, e2]

theorem nfGram_zero (lam : Fin d → ℝ → ℝ) (L : ℕ → ℝ → 𝕄) (s : ℝ) : nfGram lam L 0 s = 1 := by
  simp [nfGram, nfXh]

/-- **The Gram split** `G⋆G = Σ_{n≤K} εⁿ P_n + P_high`. -/
theorem nfG_gram (lam : Fin d → ℝ → ℝ) (L : ℕ → ℝ → 𝕄) (K : ℕ) (ε s : ℝ) :
    star (nfG lam L K ε s) * nfG lam L K ε s =
      ∑ n ∈ Finset.range (K + 1), ε ^ n • nfGram lam L n s + nfPh lam L K ε s := by
  rw [nfG_eq_sum, star_sum, Finset.sum_mul_sum]
  have hterm : ∀ a b, star (ε ^ a • nfXh lam L a s) * (ε ^ b • nfXh lam L b s) =
      ε ^ (a + b) • (star (nfXh lam L a s) * nfXh lam L b s) := by
    intro a b
    rw [star_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_add]
  simp_rw [hterm]
  rw [sum_range_sq_split]
  congr 1
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [nfGram, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rw [Finset.mem_antidiagonal.mp hij]
  · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> simp

theorem nfGram_diag_real (lam : Fin d → ℝ → ℝ) (L : ℕ → ℝ → 𝕄) (n : ℕ) (s : ℝ) (p : Fin d) :
    (((nfGram lam L n s p p).re : ℝ) : ℂ) = nfGram lam L n s p p := by
  have h := congrFun (congrFun (nfGram_isHermitian lam L n s) p) p
  rw [Matrix.star_apply] at h
  exact Complex.conj_eq_iff_re.mp h

/-- The low part of the Gram matrix is `diag δ`. -/
theorem nfGram_low_eq {lam : Fin d → ℝ → ℝ} {L : ℕ → ℝ → 𝕄}
    (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1)) (hL : ∀ n, ContDiffOn ℝ ∞ (L n) (Icc 0 1))
    (hLh : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (L n s).IsHermitian)
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s) (K : ℕ) (ε : ℝ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ∑ n ∈ Finset.range (K + 1), ε ^ n • nfGram lam L n s =
      diagonal (fun p ↦ ((nfδ lam L K ε s p : ℝ) : ℂ)) := by
  ext i j
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply]
  by_cases hij : i = j
  · subst hij
    rw [diagonal_apply_eq, nfδ, Finset.sum_range_succ', sum_Ioc_zero_eq_sum_range, nfGram_zero, pow_zero,
      one_smul, Matrix.one_apply_eq]
    push_cast
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [nfGram_diag_real, Complex.real_smul, Complex.ofReal_pow]
  · rw [diagonal_apply_ne _ hij]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [nfGram_eq_diagonal hlam hL hLh hsep n hs, diagonal_apply_ne _ hij, smul_zero]

theorem diagonal_real_eq_sum (ρ : Fin d → ℝ) :
    diagonal (fun p ↦ ((ρ p : ℝ) : ℂ)) = ∑ p, ρ p • (single p p (1 : ℂ) : 𝕄) := by
  ext i j
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, single_apply, diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp [Complex.real_smul]
  · simp [hij]
    symm
    exact Finset.sum_eq_zero fun x _ ↦ if_neg fun h ↦ hij (h.1.symm.trans h.2)

theorem norm_diagonal_real_le {ρ : Fin d → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ p, |ρ p| ≤ c) :
    ‖(diagonal (fun p ↦ ((ρ p : ℝ) : ℂ)) : 𝕄)‖ ≤ c := by
  rw [l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg hc).mpr fun p ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact h p

theorem star_diagonal_real (ρ : Fin d → ℝ) :
    star (diagonal (fun p ↦ ((ρ p : ℝ) : ℂ)) : 𝕄) = diagonal (fun p ↦ ((ρ p : ℝ) : ℂ)) := by
  rw [star_eq_conjTranspose, diagonal_conjTranspose]
  congr 1
  funext p
  simp [Complex.conj_ofReal]

end RoundedClocksExt
