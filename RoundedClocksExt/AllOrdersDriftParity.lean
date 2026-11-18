/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDriftMOI

/-!
# Reversal parity of the drift numbers (F3, the reversal half)

`nfDrift_PhiOn_reverse`: for the reversed family `H_R(s) = H(1 − s)` (eigenframe `A(1 − s)`, eigenvalues
`λ(1 − s)`), `ω^{(n)}[H_R] = (−1)^n ω^{(n)}[H]` for every `n`. Proof: in the universal closed-walk formula
(`nfDrift_PhiOn_eq_driftKer`) the framed jets reverse as `h_k^R(s) = (−1)^k h_k(1 − s)`, every word has weight `n`,
and `s ↦ 1 − s` preserves `∫₀¹`.

`nfDrift_PhiOn_odd_of_palindrome`: a palindromic family (`H(1 − s) = H(s)`, `λ(1 − s) = λ(s)`, and
`A(1 − s) = A(s) diag(φ)` with constant unimodular phases) has `ω^{(n)} = 0` for every odd `n`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem mapsTo_reflect : MapsTo (fun x : ℝ ↦ 1 - x) (Icc 0 1) (Icc 0 1) := fun x hx ↦
  ⟨by linarith [hx.2], by linarith [hx.1]⟩

theorem hasDerivWithinAt_reflect {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ → F} {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hg : DifferentiableWithinAt ℝ g (Icc 0 1) (1 - x)) :
    HasDerivWithinAt (fun s ↦ g (1 - s)) ((-1 : ℝ) • derivWithin g (Icc 0 1) (1 - x)) (Icc 0 1) x :=
  hg.hasDerivWithinAt.scomp x ((hasDerivWithinAt_id x _).const_sub 1) mapsTo_reflect

/-- `(d/ds)^n f(1 − s) = (−1)^n f^{(n)}(1 − s)`, derivatives within `[0, 1]`. -/
theorem iteratedDerivWithin_reflect {f : ℝ → 𝕄}
    (hf : ContDiffOn ℝ ∞ f (Icc 0 1)) :
    ∀ n, ∀ x ∈ Icc (0 : ℝ) 1, iteratedDerivWithin n (fun s ↦ f (1 - s)) (Icc 0 1) x =
      (-1 : ℝ) ^ n • iteratedDerivWithin n f (Icc 0 1) (1 - x) := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  intro n
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    have h₁ : DifferentiableWithinAt ℝ (iteratedDerivWithin n f (Icc 0 1)) (Icc 0 1) (1 - x) :=
      (contDiffOn_iteratedDerivWithin hD hf n).differentiableOn (by simp) _ (mapsTo_reflect hx)
    have h₂ := hasDerivWithinAt_reflect hx h₁
    rw [iteratedDerivWithin_succ, derivWithin_congr (fun y hy ↦ ih y hy) (ih x hx),
      derivWithin_fun_const_smul _ h₂.differentiableWithinAt, h₂.derivWithin (hD x hx), iteratedDerivWithin_succ,
      smul_smul, pow_succ]

/-- Scaling the letters `h_k ↦ c^k h_k` scales a walk sum by `c^{|α|}`. -/
theorem walkE_pow_smul (lam : Fin d → ℝ) (h : ℕ → 𝕄) (c : ℂ) :
    ∀ (α : List ℕ) (f : List ℝ → ℂ) (p q : Fin d),
      walkE lam (fun k ↦ c ^ k • h k) α f p q = c ^ α.sum * walkE lam h α f p q := by
  intro α
  induction α with
  | nil => intro f p q; simp [walkE]
  | cons k α ih =>
    intro f p q
    simp only [walkE, ih, Matrix.smul_apply, smul_eq_mul, List.sum_cons, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [pow_add]
    ring

/-- **Reversal parity (F3).** `ω^{(n)}[H(1 − ·)] = (−1)^n ω^{(n)}[H]` for every `n` and `p`. -/
theorem nfDrift_PhiOn_reverse {H A : ℝ → 𝕄} {lam : Fin d → ℝ → ℝ}
    (hHs : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ A (Icc 0 1) s)
    (hlam : ∀ v, ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ (lam v) (Icc 0 1) s)
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s)))
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, (star (A s) * derivWithin A (Icc 0 1) s) p p = 0) (p : Fin d) (n : ℕ) :
    nfDrift (fun v s ↦ lam v (1 - s)) (fun s ↦ A (1 - s)) (PhiOn (Icc 0 1) (fun s ↦ H (1 - s))) p n =
      (-1) ^ n * nfDrift lam A (PhiOn (Icc 0 1) H) p n := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs ↦ mapsTo_reflect hs
  have hrefl : ContDiffOn ℝ ∞ (fun s : ℝ ↦ 1 - s) (Icc 0 1) := (contDiff_const.sub contDiff_id).contDiffOn
  have hHsR : ContDiffOn ℝ ∞ (fun s ↦ H (1 - s)) (Icc 0 1) := hHs.comp hrefl mapsTo_reflect
  have hdR : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ (fun s : ℝ ↦ 1 - s) (Icc 0 1) s := fun s _ ↦
    (differentiableWithinAt_const _).sub differentiableWithinAt_id
  have hAR : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ (fun s ↦ A (1 - s)) (Icc 0 1) s := fun s hs ↦
    (hasDerivWithinAt_reflect hs (hA _ (hm s hs))).differentiableWithinAt
  have hlamR : ∀ v, ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ (fun s ↦ lam v (1 - s)) (Icc 0 1) s :=
    fun v s hs ↦ (hasDerivWithinAt_reflect hs (hlam v _ (hm s hs))).differentiableWithinAt
  have h0R : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, (star (A (1 - s)) * derivWithin (fun s ↦ A (1 - s)) (Icc 0 1) s) p p = 0 := by
    intro s hs p
    rw [(hasDerivWithinAt_reflect hs (hA _ (hm s hs))).derivWithin (hD s hs), Matrix.mul_smul, Matrix.smul_apply,
      h0 _ (hm s hs) p, smul_zero]
  obtain ⟨hmem, e⟩ := nfDrift_PhiOn_eq_driftKer hHs hA hlam hsep hAu hAu' hHA hunit h0 p n
  obtain ⟨-, eR⟩ := nfDrift_PhiOn_eq_driftKer hHsR hAR hlamR (fun s hs ↦ hsep _ (hm s hs))
    (fun s hs ↦ hAu _ (hm s hs)) (fun s hs ↦ hAu' _ (hm s hs)) (fun s hs ↦ hHA _ (hm s hs))
    (fun s hs ↦ hunit _ (hm s hs)) h0R p n
  set g : ℝ → ℂ := fun s ↦ ((driftKer n).map fun t ↦ walkE (lam · s)
    (fun k ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) t.1 t.2 p p).sum with hg
  rw [eR, e, ← intervalIntegral.integral_const_mul]
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ((driftKer n).map fun t ↦ walkE (fun v ↦ lam v (1 - s))
      (fun k ↦ star (A (1 - s)) * iteratedDerivWithin k (fun s ↦ H (1 - s)) (Icc 0 1) s * A (1 - s)) t.1 t.2 p p).sum =
      (-1) ^ n * g (1 - s) := by
    intro s hs
    have eh : (fun k ↦ star (A (1 - s)) * iteratedDerivWithin k (fun s ↦ H (1 - s)) (Icc 0 1) s * A (1 - s)) =
        fun k ↦ (-1 : ℂ) ^ k • (star (A (1 - s)) * iteratedDerivWithin k H (Icc 0 1) (1 - s) * A (1 - s)) := by
      funext k
      rw [iteratedDerivWithin_reflect hHs k s hs, Matrix.mul_smul, Matrix.smul_mul]
      rw [← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.coe_smul]
    rw [eh, hg]
    beta_reduce
    rw [← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun t ht ↦ ?_
    rw [walkE_pow_smul, (hmem t ht).1]
  rw [intervalIntegral.integral_congr (g := fun s ↦ (-1) ^ n * g (1 - s)) fun s hs ↦ by
    rw [uIcc_of_le zero_le_one] at hs; exact key s hs]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun s ↦ g s) 1]
  norm_num
  rfl

/-- **Palindromic families have no odd drift.** If `H(1 − s) = H(s)`, `λ(1 − s) = λ(s)` and
`A(1 − s) = A(s) diag(φ)` with constant unimodular `φ`, then `ω^{(n)} = 0` for every odd `n`. -/
theorem nfDrift_PhiOn_odd_of_palindrome {H A : ℝ → 𝕄} {lam : Fin d → ℝ → ℝ}
    (hHs : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ A (Icc 0 1) s)
    (hlam : ∀ v, ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ (lam v) (Icc 0 1) s)
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s)))
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, (star (A s) * derivWithin A (Icc 0 1) s) p p = 0)
    (hHR : ∀ s, H (1 - s) = H s) (hlamR : ∀ v s, lam v (1 - s) = lam v s)
    (φ : Fin d → ℂ) (hφ : ∀ p, star (φ p) * φ p = 1) (hAR : ∀ s, A (1 - s) = A s * diagonal φ)
    (p : Fin d) {n : ℕ} (hn : Odd n) : nfDrift lam A (PhiOn (Icc 0 1) H) p n = 0 := by
  have hrev := nfDrift_PhiOn_reverse hHs hA hlam hsep hAu hAu' hHA hunit h0 p n
  have e1 : (fun s ↦ H (1 - s)) = H := funext hHR
  have e2 : (fun v s ↦ lam v (1 - s)) = lam := funext fun v ↦ funext (hlamR v)
  have e3 : (fun s ↦ A (1 - s)) = fun s ↦ A s * diagonal φ := funext hAR
  rw [e1, e2, e3, nfDrift_PhiOn_phase hHs hA hlam hsep hAu hAu' hHA hunit h0 φ hφ p n, hn.neg_one_pow] at hrev
  have : (2 : ℂ) * nfDrift lam A (PhiOn (Icc 0 1) H) p n = 0 := by linear_combination hrev
  simpa using this

end RoundedClocksExt
