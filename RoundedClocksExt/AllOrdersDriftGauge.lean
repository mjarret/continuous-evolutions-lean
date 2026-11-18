/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDriftConstant
public import RoundedClocksExt.AllOrdersDriftStructure

/-!
# Drift numbers do not see a diagonal gauge

Replacing the eigenframe `A(s)` by `A(s) E(s)`, `E(s) = diag(e(s))` with unimodular differentiable phases, conjugates
every normal-form residual by `E` and adds `Θ = −i E⋆E'` (diagonal) at order one only:
`R'_n = E⋆ R_n E + [n = 1] Θ` (`nfRes_diagGauge`). Diagonal entries are unchanged by the conjugation and `Θ` is the
same with and without corrections, so `ω^{(n)}_p` is unchanged (`nfDrift_diagGauge`).
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real Matrix

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem homSolve_conjDiag_add (lam : Fin d → ℝ) (R : 𝕄) (φ v : Fin d → ℂ) :
    homSolve lam (star (diagonal φ) * R * diagonal φ + diagonal v) =
      star (diagonal φ) * homSolve lam R * diagonal φ := by
  ext a b
  rw [conjDiag_apply]
  simp only [homSolve, Matrix.of_apply, Matrix.add_apply, conjDiag_apply]
  split_ifs with h
  · simp
  · rw [diagonal_apply_ne _ h, add_zero]; ring

theorem conjDiag_diag (φ : Fin d → ℂ) (hφ : ∀ p, star (φ p) * φ p = 1) (R : 𝕄) (p : Fin d) :
    (star (diagonal φ) * R * diagonal φ) p p = R p p := by
  rw [conjDiag_apply]; linear_combination R p p * hφ p

theorem conjDiag_diagonal (φ : Fin d → ℂ) (hφ : ∀ p, star (φ p) * φ p = 1) (v : Fin d → ℂ) :
    star (diagonal φ) * diagonal v * diagonal φ = diagonal v := by
  ext a b
  rw [conjDiag_apply]
  by_cases h : a = b
  · subst h; simp only [diagonal_apply_eq]; linear_combination v a * hφ a
  · simp [diagonal_apply_ne _ h]

theorem diagonal_mul_star_diagonal (φ : Fin d → ℂ) (hφ : ∀ p, star (φ p) * φ p = 1) :
    diagonal φ * star (diagonal φ) = 1 := by
  rw [Matrix.star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext p; rw [mul_comm]; exact hφ p

theorem conj_mul_conj' {E S : 𝕄} (hE : E * S = 1) (P Q : 𝕄) : S * P * E * (S * Q * E) = S * (P * Q) * E := by
  calc S * P * E * (S * Q * E) = S * P * (E * S) * Q * E := by noncomm_ring
    _ = S * (P * Q) * E := by rw [hE, Matrix.mul_one]; noncomm_ring

theorem conj_comm_term {E S : 𝕄} (hE : E * S = 1) (L X G Θ : 𝕄) :
    (S * L * E + Θ) * (S * X * E) - S * X * E * (S * G * E + Θ) =
      S * (L * X - X * G) * E + (Θ * (S * X * E) - S * X * E * Θ) := by
  rw [Matrix.add_mul, Matrix.mul_add, conj_mul_conj' hE, conj_mul_conj' hE]
  noncomm_ring

/-- Diagonal derivative of `diag(e(s))`. -/
theorem hasDerivWithinAt_diagonal {e e' : Fin d → ℝ → ℂ} {D : Set ℝ} {s : ℝ}
    (he : ∀ p, HasDerivWithinAt (e p) (e' p s) D s) :
    HasDerivWithinAt (fun t ↦ diagonal (e · t)) (diagonal (e' · s)) D s := by
  have h : ∀ (v : Fin d → ℂ), diagonal v = ∑ p, v p • single p p (1 : ℂ) := fun v ↦ by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, single_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab; simp
    · simp only [diagonal_apply_ne _ hab]
      refine (Finset.sum_eq_zero fun x _ ↦ ?_).symm
      rw [if_neg (by rintro ⟨rfl, rfl⟩; exact hab rfl), mul_zero]
  simp only [h]
  have h2 := HasDerivWithinAt.sum (u := Finset.univ) fun p _ ↦ (he p).smul_const (single p p (1 : ℂ))
  rw [show (fun t ↦ ∑ p, e p t • single p p (1 : ℂ)) = ∑ p, fun t ↦ e p t • single p p (1 : ℂ) by
    funext t; rw [Finset.sum_apply]]
  exact h2

section

/-- **Gauge covariance of the normal form.** -/
theorem nfRes_diagGauge {lam : Fin d → ℝ → ℝ} {A : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} {e e' : Fin d → ℝ → ℂ}
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ A (Icc 0 1) s)
    (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (he : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (e p) (e' p s) (Icc 0 1) s)
    (heu : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, star (e p s) * e p s = 1)
    (hX : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ (nfX lam (frameL A Φ) n) (Icc 0 1) s) :
    ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, nfRes lam (frameL (fun t ↦ A t * diagonal (e · t)) Φ) n s =
      star (diagonal (e · s)) * nfRes lam (frameL A Φ) n s * diagonal (e · s) +
        diagonal (fun p ↦ if n = 1 then -I * (star (e p s) * e' p s) else 0) := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  set E : ℝ → 𝕄 := fun t ↦ diagonal (e · t) with hEdef
  set Θ : ℝ → 𝕄 := fun t ↦ diagonal (fun p ↦ -I * (star (e p t) * e' p t)) with hΘdef
  have hES : ∀ s ∈ Icc (0 : ℝ) 1, E s * star (E s) = 1 := fun s hs ↦ diagonal_mul_star_diagonal _ (fun p ↦ heu p s hs)
  have hEd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt E (diagonal (e' · s)) (Icc 0 1) s :=
    fun s hs ↦ hasDerivWithinAt_diagonal (fun p ↦ he p s hs)
  -- the scalar identity `conj(e') e = −conj(e) e'`
  have hsc : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, star (e' p s) * e p s = -(star (e p s) * e' p s) := by
    intro p s hs
    have h1 : HasDerivWithinAt (fun t ↦ star (e p t) * e p t) (star (e' p s) * e p s + star (e p s) * e' p s)
        (Icc 0 1) s := ((he p s hs).star).mul (he p s hs)
    have h2 : HasDerivWithinAt (fun t ↦ star (e p t) * e p t) 0 (Icc 0 1) s :=
      (hasDerivWithinAt_const s (Icc (0 : ℝ) 1) (1 : ℂ)).congr_of_mem (fun t ht ↦ heu p t ht) hs
    have := (hD s hs).eq_deriv _ h1 h2
    linear_combination this
  -- `E⋆E' = iΘ`, `(E⋆)'E = −iΘ`
  have hSE' : ∀ s ∈ Icc (0 : ℝ) 1, star (E s) * diagonal (e' · s) = I • Θ s := fun s hs ↦ by
    simp only [hEdef, hΘdef, Matrix.star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      ← diagonal_smul]
    congr 1; funext p; simp only [Pi.smul_apply, smul_eq_mul, Pi.star_apply]
    rw [← mul_assoc, show I * -I = 1 by rw [mul_neg, I_mul_I, neg_neg], one_mul]
  have hS'E : ∀ s ∈ Icc (0 : ℝ) 1, star (diagonal (e' · s)) * E s = (-I) • Θ s := fun s hs ↦ by
    simp only [hEdef, hΘdef, Matrix.star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      ← diagonal_smul]
    congr 1; funext p; simp only [Pi.smul_apply, smul_eq_mul, Pi.star_apply]
    rw [show (star (e' p s)) * e p s = -(star (e p s) * e' p s) from hsc p s hs]
    rw [← mul_assoc, show -I * -I = -1 by rw [neg_mul_neg, I_mul_I]]; ring
  -- the frame corrections
  have hL : ∀ m, ∀ s ∈ Icc (0 : ℝ) 1, frameL (fun t ↦ A t * E t) Φ m s =
      star (E s) * frameL A Φ m s * E s + (if m = 1 then Θ s else 0) := by
    intro m s hs
    have hder : derivWithin (fun t ↦ A t * E t) (Icc 0 1) s =
        derivWithin A (Icc 0 1) s * E s + A s * diagonal (e' · s) :=
      ((hA s hs).hasDerivWithinAt.mul (hEd s hs)).derivWithin (hD s hs)
    simp only [frameL, hder, Matrix.star_mul]
    split_ifs with h1
    · have : star (E s) * star (A s) * (derivWithin A (Icc 0 1) s * E s + A s * diagonal (e' · s)) =
          star (E s) * (star (A s) * derivWithin A (Icc 0 1) s) * E s + star (E s) * diagonal (e' · s) := by
        rw [Matrix.mul_add]
        congr 1
        · noncomm_ring
        · rw [show star (E s) * star (A s) * (A s * diagonal (e' · s)) =
              star (E s) * (star (A s) * A s) * diagonal (e' · s) by noncomm_ring, hAu s hs, Matrix.mul_one]
      rw [this, hSE' s hs]
      simp only [Matrix.mul_sub, Matrix.sub_mul, smul_add, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        I_mul_I]
      noncomm_ring
      simp
    · simp only [sub_zero, add_zero]; noncomm_ring
  show ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, nfRes lam (frameL (fun t ↦ A t * E t) Φ) n s =
      star (E s) * nfRes lam (frameL A Φ) n s * E s +
        diagonal (fun p ↦ if n = 1 then -I * (star (e p s) * e' p s) else 0)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hs
  -- consequences of the induction hypothesis
  have hΘd : ∀ m t, (if m = 1 then Θ t else 0) = diagonal (fun p ↦ if m = 1 then -I * (star (e p t) * e' p t) else 0) :=
    fun m t ↦ by split_ifs <;> simp [hΘdef]
  have hXk : ∀ k < n, ∀ t ∈ Icc (0 : ℝ) 1, nfX lam (frameL (fun t ↦ A t * E t) Φ) k t =
      star (E t) * nfX lam (frameL A Φ) k t * E t := by
    intro k hk t ht
    simp only [nfX]
    rw [ih k hk t ht, homSolve_conjDiag_add]
  cases n with
  | zero => simp [nfRes]
  | succ n =>
  have hΓ : ∀ m, 1 ≤ m → m ≤ n → nfΓ lam (frameL (fun t ↦ A t * E t) Φ) m s =
      star (E s) * nfΓ lam (frameL A Φ) m s * E s + (if m = 1 then Θ s else 0) := by
    intro m _ hm
    rw [nfΓ, nfΓ, ih m (by omega) s hs, conjDiag_diagonal _ (fun p ↦ heu p s hs), hΘd, diagonal_add]
    congr 1; funext p
    rw [Matrix.add_apply, conjDiag_diag _ (fun p ↦ heu p s hs), diagonal_apply_eq]
  -- the derivative term
  have hXn := hXk n (by omega)
  have hdX : derivWithin (nfX lam (frameL (fun t ↦ A t * E t) Φ) n) (Icc 0 1) s =
      star (diagonal (e' · s)) * nfX lam (frameL A Φ) n s * E s +
        star (E s) * derivWithin (nfX lam (frameL A Φ) n) (Icc 0 1) s * E s +
        star (E s) * nfX lam (frameL A Φ) n s * diagonal (e' · s) := by
    rw [derivWithin_congr (fun t ht ↦ hXn t ht) (hXn s hs)]
    refine (((((hEd s hs).star).mul (hX n s hs).hasDerivWithinAt).mul (hEd s hs)).derivWithin (hD s hs)).trans ?_
    simp only [Pi.mul_apply, Matrix.add_mul]
  set X' := star (E s) * nfX lam (frameL A Φ) n s * E s with hX'
  have hdX' : I • derivWithin (nfX lam (frameL (fun t ↦ A t * E t) Φ) n) (Icc 0 1) s =
      star (E s) * (I • derivWithin (nfX lam (frameL A Φ) n) (Icc 0 1) s) * E s + (Θ s * X' - X' * Θ s) := by
    rw [hdX]
    have h1 : star (diagonal (e' · s)) * nfX lam (frameL A Φ) n s * E s = (-I) • (Θ s * X') := by
      calc star (diagonal (e' · s)) * nfX lam (frameL A Φ) n s * E s
          = star (diagonal (e' · s)) * (E s * star (E s)) * nfX lam (frameL A Φ) n s * E s := by
            rw [hES s hs, Matrix.mul_one]
        _ = (star (diagonal (e' · s)) * E s) * X' := by rw [hX']; noncomm_ring
        _ = _ := by rw [hS'E s hs, Matrix.smul_mul]
    have h2 : star (E s) * nfX lam (frameL A Φ) n s * diagonal (e' · s) = I • (X' * Θ s) := by
      calc star (E s) * nfX lam (frameL A Φ) n s * diagonal (e' · s)
          = star (E s) * nfX lam (frameL A Φ) n s * (E s * star (E s)) * diagonal (e' · s) := by
            rw [hES s hs, Matrix.mul_one]
        _ = X' * (star (E s) * diagonal (e' · s)) := by rw [hX']; noncomm_ring
        _ = _ := by rw [hSE' s hs, Matrix.mul_smul]
    rw [h1, h2, smul_add, smul_add, smul_smul, smul_smul, I_mul_I, show I * -I = 1 by rw [mul_neg, I_mul_I, neg_neg],
      one_smul, neg_one_smul, Matrix.mul_smul, Matrix.smul_mul]
    abel
  -- the sum
  have hsum : ∑ k ∈ Finset.Ico 1 (n + 1), (frameL (fun t ↦ A t * E t) Φ (n + 1 - k) s *
        nfX lam (frameL (fun t ↦ A t * E t) Φ) k s -
        nfX lam (frameL (fun t ↦ A t * E t) Φ) k s * nfΓ lam (frameL (fun t ↦ A t * E t) Φ) (n + 1 - k) s) =
      star (E s) * (∑ k ∈ Finset.Ico 1 (n + 1), (frameL A Φ (n + 1 - k) s * nfX lam (frameL A Φ) k s -
        nfX lam (frameL A Φ) k s * nfΓ lam (frameL A Φ) (n + 1 - k) s)) * E s + (Θ s * X' - X' * Θ s) := by
    have hterm : ∀ k ∈ Finset.Ico 1 (n + 1), (frameL (fun t ↦ A t * E t) Φ (n + 1 - k) s *
        nfX lam (frameL (fun t ↦ A t * E t) Φ) k s -
        nfX lam (frameL (fun t ↦ A t * E t) Φ) k s * nfΓ lam (frameL (fun t ↦ A t * E t) Φ) (n + 1 - k) s) =
        star (E s) * (frameL A Φ (n + 1 - k) s * nfX lam (frameL A Φ) k s -
          nfX lam (frameL A Φ) k s * nfΓ lam (frameL A Φ) (n + 1 - k) s) * E s +
          (if k = n then Θ s * X' - X' * Θ s else 0) := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      rw [hL _ s hs, hXk k (by omega) s hs, hΓ (n + 1 - k) (by omega) (by omega)]
      have hiff : (n + 1 - k = 1) ↔ k = n := by omega
      by_cases hkn : k = n
      · subst hkn
        rw [if_pos (hiff.mpr rfl), if_pos rfl, conj_comm_term (hES s hs)]
      · rw [if_neg (fun h ↦ hkn (hiff.mp h)), if_neg hkn, add_zero, add_zero, add_zero, conj_mul_conj' (hES s hs), conj_mul_conj' (hES s hs), Matrix.mul_sub, Matrix.sub_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.sum_mul, ← Finset.mul_sum]
    congr 1
    split_ifs with hn
    · rfl
    · have : n = 0 := by simp at hn; omega
      subst this
      simp [hX', nfX_zero]
  rw [nfRes_succ, nfRes_succ, hL _ s hs, hsum, hdX']
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, show n + 1 = 1 ↔ n = 0 by omega]
  have : (if n = 0 then Θ s else 0) = diagonal (fun p ↦ if n = 0 then -I * (star (e p s) * e' p s) else 0) := by
    split_ifs <;> simp [hΘdef]
  rw [this]
  abel

/-- **Drift numbers are invariant under a diagonal gauge** `A ↦ A diag(e)` with unimodular differentiable phases. -/
theorem nfDrift_diagGauge {lam : Fin d → ℝ → ℝ} {A : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} {e e' : Fin d → ℝ → ℂ}
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ A (Icc 0 1) s)
    (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (he : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (e p) (e' p s) (Icc 0 1) s)
    (heu : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, star (e p s) * e p s = 1)
    (hX : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ (nfX lam (frameL A Φ) n) (Icc 0 1) s)
    (hX0 : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ (nfX lam (frameL A (fun _ _ ↦ 0)) n) (Icc 0 1) s)
    (p : Fin d) (n : ℕ) :
    nfDrift lam (fun s ↦ A s * diagonal (e · s)) Φ p n = nfDrift lam A Φ p n := by
  unfold nfDrift
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le zero_le_one] at hs
  rw [nfRes_diagGauge hA hAu he heu hX n s hs, nfRes_diagGauge (Φ := fun _ _ ↦ 0) hA hAu he heu hX0 n s hs]
  simp only [Matrix.add_apply, conjDiag_diag _ (fun q ↦ heu q s hs)]
  ring

end

end RoundedClocksExt
