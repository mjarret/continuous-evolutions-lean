/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDriftReparamJet
public import RoundedClocksExt.AllOrdersDriftWeight
public import RoundedClocksExt.AllOrdersDriftStructure
public import RoundedClocksExt.AllOrdersResFrame

/-!
# The third drift number of a reparametrized rotating family (F3, flat-ended route, steps 2–4)

`H_φ(s) = W(φ(s)) G W(φ(s))⋆` with `W(x) = diag(e^{x z_p})`, `G = V₀ diag(μ) V₀⋆`. The frame
`A_φ(s) = W(φ(s)) V₀ E(φ(s))`, `E(x) = diag(e^{−x D_p})`, `D_p = (V₀⋆ diag(z) V₀)_pp`, is a smooth *parallel*
eigenframe, its letters are `E⋆ (jet letters) E` with constant `C_j = V₀⋆ ρ_j(G) V₀`, and by (F1) the third drift
number is `∫₀¹ (K₁ φ'³ + K₂ φ'φ'' + K₃ φ''')` with constants `K` that do not depend on `φ` (`nfDrift_reparam_three`).
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

section Frame


/-- The connection coefficients `D_p = (V₀⋆ diag(z) V₀)_pp`. -/
def rpD (z : Fin d → ℂ) (V₀ : 𝕄) (p : Fin d) : ℂ := (star V₀ * diagonal z * V₀) p p

/-- The parallel-transport phases `e^{−x D_p}`. -/
def rpE (z : Fin d → ℂ) (V₀ : 𝕄) (x : ℝ) (p : Fin d) : ℂ := cexp (-(x : ℂ) * rpD z V₀ p)

/-- The frame `A_φ(s) = W(φ(s)) V₀ E(φ(s))`. -/
def rpA (z : Fin d → ℂ) (V₀ : 𝕄) (φ : ℝ → ℝ) (s : ℝ) : 𝕄 := rotWm z (φ s) * V₀ * diagonal (rpE z V₀ (φ s))

theorem rpD_eq (z : Fin d → ℂ) (V₀ : 𝕄) (p : Fin d) : rpD z V₀ p = ∑ r, star (V₀ r p) * z r * V₀ r p := by
  rw [rpD, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.star_apply]

theorem rpD_star {z : Fin d → ℂ} (hz : ∀ p, star (z p) = -z p) {V₀ : 𝕄} (p : Fin d) :
    star (rpD z V₀ p) = -rpD z V₀ p := by
  rw [rpD_eq, star_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [star_mul', star_mul', star_star, hz]; ring

theorem rpE_unit {z : Fin d → ℂ} (hz : ∀ p, star (z p) = -z p) {V₀ : 𝕄} (x : ℝ) (p : Fin d) : star (rpE z V₀ x p) * rpE z V₀ x p = 1 := by
  rw [rpE, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have h : (starRingEnd ℂ) (-(x : ℂ) * rpD z V₀ p) = (x : ℂ) * rpD z V₀ p := by
    rw [map_mul, map_neg, Complex.conj_ofReal]
    have := rpD_star hz (V₀ := V₀) p
    rw [show (starRingEnd ℂ) (rpD z V₀ p) = star (rpD z V₀ p) from rfl, this]; ring
  rw [h, show (x : ℂ) * rpD z V₀ p + -(x : ℂ) * rpD z V₀ p = 0 by ring, Complex.exp_zero]

theorem rpE_unitary {z : Fin d → ℂ} (hz : ∀ p, star (z p) = -z p) {V₀ : 𝕄} (x : ℝ) : star (diagonal (rpE z V₀ x)) * diagonal (rpE z V₀ x) = 1 ∧
    diagonal (rpE z V₀ x) * star (diagonal (rpE z V₀ x)) = 1 := by
  rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
  constructor
  · rw [← diagonal_one]; congr 1; funext p; exact rpE_unit hz x p
  · rw [← diagonal_one]; congr 1; funext p; rw [mul_comm]; exact rpE_unit hz x p

theorem hasDerivAt_rotWm_gen (z : Fin d → ℂ) (x : ℝ) :
    HasDerivAt (rotWm z) (diagonal z * rotWm z x) x := by
  have h : ∀ p, HasDerivAt (fun t : ℝ ↦ cexp ((t : ℂ) * z p)) (z p * cexp ((x : ℂ) * z p)) x := fun p ↦ by
    have := ((hasDerivAt_id x).ofReal_comp.mul_const (z p)).cexp
    simpa [mul_comm] using this
  have e : diagonal z * rotWm z x = diagonal fun p ↦ z p * cexp ((x : ℂ) * z p) := by
    rw [rotWm, diagonal_mul_diagonal]
  rw [e]
  exact hasDerivAt_diagonal h

theorem hasDerivAt_rpE (z : Fin d → ℂ) (V₀ : 𝕄) (x : ℝ) :
    HasDerivAt (fun t ↦ (diagonal (rpE z V₀ t) : 𝕄)) (diagonal (rpE z V₀ x) * diagonal (fun p ↦ -rpD z V₀ p)) x := by
  have h : ∀ p, HasDerivAt (fun t : ℝ ↦ rpE z V₀ t p) (rpE z V₀ x p * -rpD z V₀ p) x := fun p ↦ by
    have := ((hasDerivAt_id x).ofReal_comp.neg.mul_const (rpD z V₀ p)).cexp
    simp only [rpE]
    convert this using 1
    simp [mul_comm]
  rw [diagonal_mul_diagonal]
  exact hasDerivAt_diagonal h

theorem hasDerivAt_rpA0 (z : Fin d → ℂ) (V₀ : 𝕄) (x : ℝ) :
    HasDerivAt (fun t ↦ rotWm z t * V₀ * diagonal (rpE z V₀ t))
      (diagonal z * (rotWm z x * V₀ * diagonal (rpE z V₀ x)) -
        rotWm z x * V₀ * diagonal (rpE z V₀ x) * diagonal (rpD z V₀)) x := by
  have h := ((hasDerivAt_rotWm_gen z x).mul_const V₀).mul (hasDerivAt_rpE z V₀ x)
  convert h using 1
  have e : diagonal (fun p ↦ -rpD z V₀ p) = -(diagonal (rpD z V₀) : 𝕄) := by rw [← diagonal_neg]
  rw [e]; noncomm_ring

theorem hasDerivAt_rpA (z : Fin d → ℂ) (V₀ : 𝕄) {φ φ₁ : ℝ → ℝ} (hφ : ∀ s, HasDerivAt φ (φ₁ s) s) (s : ℝ) :
    HasDerivAt (rpA z V₀ φ) ((φ₁ s : ℝ) • (diagonal z * rpA z V₀ φ s - rpA z V₀ φ s * diagonal (rpD z V₀))) s :=
  (hasDerivAt_rpA0 z V₀ (φ s)).scomp s (hφ s)

theorem rpA_unitary {z : Fin d → ℂ} (hz : ∀ p, star (z p) = -z p) {V₀ : 𝕄} (hV : star V₀ * V₀ = 1 ∧ V₀ * star V₀ = 1) (φ : ℝ → ℝ) (s : ℝ) : star (rpA z V₀ φ s) * rpA z V₀ φ s = 1 ∧
    rpA z V₀ φ s * star (rpA z V₀ φ s) = 1 := by
  have hW := rotWm_unitary hz (φ s)
  have hE := rpE_unitary hz (V₀ := V₀) (φ s)
  simp only [rpA, Matrix.star_mul]
  constructor
  · calc _ = star (diagonal (rpE z V₀ (φ s))) * (star V₀ * (star (rotWm z (φ s)) * rotWm z (φ s)) * V₀) *
          diagonal (rpE z V₀ (φ s)) := by noncomm_ring
      _ = 1 := by rw [hW.1, Matrix.mul_one, hV.1, Matrix.mul_one, hE.1]
  · calc _ = rotWm z (φ s) * (V₀ * (diagonal (rpE z V₀ (φ s)) * star (diagonal (rpE z V₀ (φ s)))) * star V₀) *
          star (rotWm z (φ s)) := by noncomm_ring
      _ = 1 := by rw [hE.2, Matrix.mul_one, hV.2, Matrix.mul_one, hW.2]

/-- The letters: `A_φ⋆ ρ(φ(s)) A_φ = E⋆ (V₀⋆ ρ V₀) E` for every rotated matrix `ρ`. -/
theorem rpA_letter {z : Fin d → ℂ} (hz : ∀ p, star (z p) = -z p) (V₀ : 𝕄) (φ : ℝ → ℝ) (ρ : 𝕄) (s : ℝ) :
    star (rpA z V₀ φ s) * rotC z ρ (φ s) * rpA z V₀ φ s =
      star (diagonal (rpE z V₀ (φ s))) * (star V₀ * ρ * V₀) * diagonal (rpE z V₀ (φ s)) := by
  have hW := rotWm_unitary hz (φ s)
  rw [rotC_eq_conj hz, rpA, Matrix.star_mul, Matrix.star_mul]
  calc _ = star (diagonal (rpE z V₀ (φ s))) * (star V₀ * (star (rotWm z (φ s)) * rotWm z (φ s)) * ρ *
        (star (rotWm z (φ s)) * rotWm z (φ s)) * V₀) * diagonal (rpE z V₀ (φ s)) := by noncomm_ring
    _ = _ := by rw [hW.1, Matrix.mul_one, Matrix.mul_one]

/-- The frame is parallel: `diag(A⋆A') = 0`. -/
theorem rpA_parallel {z : Fin d → ℂ} (hz : ∀ p, star (z p) = -z p) {V₀ : 𝕄} (hV : star V₀ * V₀ = 1 ∧ V₀ * star V₀ = 1) {φ φ₁ : ℝ → ℝ} (hφ : ∀ s, HasDerivAt φ (φ₁ s) s) (s : ℝ) (p : Fin d) :
    (star (rpA z V₀ φ s) * deriv (rpA z V₀ φ) s) p p = 0 := by
  rw [(hasDerivAt_rpA z V₀ hφ s).deriv, Matrix.mul_smul, Matrix.mul_sub]
  simp only [← Matrix.mul_assoc]
  rw [(rpA_unitary hz hV φ s).1, Matrix.one_mul]
  have hZ : star (rpA z V₀ φ s) * diagonal z * rpA z V₀ φ s =
      star (diagonal (rpE z V₀ (φ s))) * (star V₀ * diagonal z * V₀) * diagonal (rpE z V₀ (φ s)) := by
    have h := rpA_letter hz V₀ φ (diagonal z) s
    have hc : rotC z (diagonal z) (φ s) = diagonal z := by
      ext a b; by_cases hab : a = b
      · subst hab; simp [rotC]
      · simp [rotC, diagonal_apply_ne _ hab]
    rwa [hc] at h
  rw [Matrix.smul_apply, Matrix.sub_apply, hZ, conjDiag_apply, Matrix.diagonal_apply_eq]
  have hu := rpE_unit hz (V₀ := V₀) (φ s) p
  rw [show star (rpE z V₀ (φ s) p) * (star V₀ * diagonal z * V₀) p p * rpE z V₀ (φ s) p =
    (star (rpE z V₀ (φ s) p) * rpE z V₀ (φ s) p) * rpD z V₀ p by rw [rpD]; ring, hu, one_mul, sub_self, smul_zero]

end Frame

section Density

theorem rotWm_eq_sum (z : Fin d → ℂ) (x : ℝ) : rotWm z x = ∑ p, cexp ((x : ℂ) * z p) • (single p p 1 : 𝕄) := by
  rw [rotWm]
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, single_apply, diagonal_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab; simp
  · simp only [hab, if_false]
    symm; exact Finset.sum_eq_zero fun i _ ↦ by aesop

theorem contDiff_rotWm (z : Fin d → ℂ) : ContDiff ℝ ∞ (rotWm z) := by
  have e : rotWm z = fun x : ℝ ↦ ∑ p, cexp ((x : ℂ) * z p) • (single p p 1 : 𝕄) := funext (rotWm_eq_sum z)
  rw [e]
  refine ContDiff.sum fun p _ ↦ ?_
  have h1 : ContDiff ℝ ∞ (fun x : ℝ ↦ (x : ℂ) * z p) := Complex.ofRealCLM.contDiff.mul contDiff_const
  have h2 : ContDiff ℝ ∞ (fun x : ℝ ↦ cexp ((x : ℂ) * z p)) :=
    (Complex.contDiff_exp.restrict_scalars (𝕜 := ℝ) (𝕜' := ℂ)).comp h1
  exact h2.smul contDiff_const

theorem contDiff_rotC {z : Fin d → ℂ} (hz : ∀ p, star (z p) = -z p) (G : 𝕄) : ContDiff ℝ ∞ (rotC z G) := by
  have e : rotC z G = fun x ↦ rotWm z x * G * rotWm z (-x) := funext fun x ↦ by rw [rotC_eq_conj hz, star_rotWm hz]
  rw [e]
  exact ((contDiff_rotWm z).mul contDiff_const).mul ((contDiff_rotWm z).comp contDiff_neg)

/-- The constant letters `C_j = V₀⋆ ρ_j(G) V₀`. -/
def rpC (z : Fin d → ℂ) (V₀ G : 𝕄) (j : ℕ) : 𝕄 := star V₀ * rotRho z j G * V₀

theorem rotRho_zero (z : Fin d → ℂ) (G : 𝕄) : rotRho z 0 G = G := by ext p q; simp [rotRho]

/-- The hypotheses of (F1) hold for the reparametrized family in the frame `A_φ`, and the drift number is the
integral of the walk density. -/
theorem rp_F1 {z : Fin d → ℂ} (hz : ∀ p, star (z p) = -z p) {V₀ G : 𝕄} {μ : Fin d → ℝ}
    (hV : star V₀ * V₀ = 1 ∧ V₀ * star V₀ = 1) (hG : G * V₀ = V₀ * diagonal (fun p ↦ ((μ p : ℝ) : ℂ)))
    (hμ : Function.Injective μ) (hw : ∀ p q, |μ p - μ q| < 2 * π)
    {φ φ₁ : ℝ → ℝ} (hφs : ContDiff ℝ ∞ φ) (hφ : ∀ s, HasDerivAt φ (φ₁ s) s) (p : Fin d) (n : ℕ) :
    (∀ t ∈ driftKer n, t.1.sum = n ∧ StratSmooth (ΩNA d) t.2) ∧
      nfDrift (fun q _ ↦ μ q) (rpA z V₀ φ) (PhiOn (Icc 0 1) (fun s ↦ rotC z G (φ s))) p n =
        ∫ s in (0 : ℝ)..1, ((driftKer n).map fun t ↦ walkE (fun q ↦ μ q)
          (fun k ↦ star (rpA z V₀ φ s) * iteratedDerivWithin k (fun s ↦ rotC z G (φ s)) (Icc 0 1) s *
            rpA z V₀ φ s) t.1 t.2 p p).sum := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hHA : ∀ s, rotC z G (φ s) * rpA z V₀ φ s = rpA z V₀ φ s * diagonal (fun q ↦ ((μ q : ℝ) : ℂ)) := fun s ↦ by
    rw [rotC_eq_conj hz, rpA]
    have hW := rotWm_unitary hz (φ s)
    calc rotWm z (φ s) * G * star (rotWm z (φ s)) * (rotWm z (φ s) * V₀ * diagonal (rpE z V₀ (φ s)))
        = rotWm z (φ s) * G * (star (rotWm z (φ s)) * rotWm z (φ s)) * V₀ * diagonal (rpE z V₀ (φ s)) := by
          noncomm_ring
      _ = rotWm z (φ s) * (G * V₀) * diagonal (rpE z V₀ (φ s)) := by rw [hW.1, Matrix.mul_one]; noncomm_ring
      _ = rotWm z (φ s) * V₀ * diagonal (rpE z V₀ (φ s)) * diagonal (fun q ↦ ((μ q : ℝ) : ℂ)) := by
          rw [hG]
          simp only [Matrix.mul_assoc, diagonal_mul_diagonal]
          congr 3; funext q; exact mul_comm _ _
  refine nfDrift_PhiOn_eq_driftKer ((contDiff_rotC hz G).comp hφs).contDiffOn
    (fun s _ ↦ (hasDerivAt_rpA z V₀ hφ s).differentiableAt.differentiableWithinAt)
    (fun _ _ _ ↦ differentiableWithinAt_const _) (fun _ _ q r hqr h ↦ hqr (hμ h))
    (fun s _ ↦ (rpA_unitary hz hV φ s).1) (fun s _ ↦ (rpA_unitary hz hV φ s).2) (fun s _ ↦ hHA s)
    (fun s _ ↦ ?_) (fun s hs q ↦ ?_) p n
  · have hU := rotWm_unitary hz (φ s)
    have hUV : star (rotWm z (φ s) * V₀) * (rotWm z (φ s) * V₀) = 1 ∧
        (rotWm z (φ s) * V₀) * star (rotWm z (φ s) * V₀) = 1 := by
      rw [Matrix.star_mul]
      constructor
      · rw [show star V₀ * star (rotWm z (φ s)) * (rotWm z (φ s) * V₀) =
          star V₀ * (star (rotWm z (φ s)) * rotWm z (φ s)) * V₀ by noncomm_ring, hU.1, Matrix.mul_one, hV.1]
      · rw [show rotWm z (φ s) * V₀ * (star V₀ * star (rotWm z (φ s))) =
          rotWm z (φ s) * (V₀ * star V₀) * star (rotWm z (φ s)) by noncomm_ring, hV.2, Matrix.mul_one, hU.2]
    refine isUnit_cellAvgL hUV.1 hUV.2 ?_ hw
    have hG' : G = V₀ * diagonal (fun q ↦ ((μ q : ℝ) : ℂ)) * star V₀ := by
      rw [← hG, Matrix.mul_assoc, hV.2, Matrix.mul_one]
    rw [Function.comp_apply, rotC_eq_conj hz, hG', Matrix.star_mul]; noncomm_ring
  · rw [(hasDerivAt_rpA z V₀ hφ s).hasDerivWithinAt.derivWithin (hD s hs), ← (hasDerivAt_rpA z V₀ hφ s).deriv]
    exact rpA_parallel hz hV hφ s q

/-- **The weight-three density of a reparametrized rotating family** (F3, steps 2–3). There are constants
`K₁, K₂, K₃` (depending on `z, V₀, G, μ, p` only) such that for every smooth reparametrization `φ`,
`ω^{(3)}_p = ∫₀¹ (K₁ φ′³ + K₂ φ′φ″ + K₃ φ‴)` in the parallel frame `A_φ`. -/
theorem nfDrift_reparam_three {z : Fin d → ℂ} (hz : ∀ p, star (z p) = -z p) {V₀ G : 𝕄} {μ : Fin d → ℝ}
    (hV : star V₀ * V₀ = 1 ∧ V₀ * star V₀ = 1) (hG : G * V₀ = V₀ * diagonal (fun p ↦ ((μ p : ℝ) : ℂ)))
    (hμ : Function.Injective μ) (hw : ∀ p q, |μ p - μ q| < 2 * π) (p : Fin d) :
    ∃ K : Fin 3 → ℂ, ∀ {φ φ₁ φ₂ φ₃ : ℝ → ℝ}, ContDiff ℝ ∞ φ → (∀ s, HasDerivAt φ (φ₁ s) s) →
      (∀ s, HasDerivAt φ₁ (φ₂ s) s) → (∀ s, HasDerivAt φ₂ (φ₃ s) s) →
      nfDrift (fun q _ ↦ μ q) (rpA z V₀ φ) (PhiOn (Icc 0 1) (fun s ↦ rotC z G (φ s))) p 3 =
        ∫ s in (0 : ℝ)..1, (K 0 * ((φ₁ s : ℝ) : ℂ) ^ 3 + K 1 * (((φ₁ s : ℝ) : ℂ) * ((φ₂ s : ℝ) : ℂ)) +
          K 2 * ((φ₃ s : ℝ) : ℂ)) := by
  have hsum : ∀ t ∈ driftKer 3, t.1.sum = 3 := fun t ht ↦
    ((rp_F1 hz hV hG hμ hw contDiff_id (fun s ↦ hasDerivAt_id s) p 3).1 t ht).1
  obtain ⟨K, hK⟩ := walkE_jet_three (fun q ↦ μ q) (rpC z V₀ G) (driftKer 3) hsum p p
  refine ⟨K, fun {φ φ₁ φ₂ φ₃} hφs hφ hφ₁ hφ₂ ↦ ?_⟩
  rw [(rp_F1 hz hV hG hμ hw hφs hφ p 3).2]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le zero_le_one] at hs
  have hHs : ContDiff ℝ ∞ (fun s ↦ rotC z G (φ s)) := (contDiff_rotC hz G).comp hφs
  have hlet : ∀ k ≤ 3, star (rpA z V₀ φ s) * iteratedDerivWithin k (fun s ↦ rotC z G (φ s)) (Icc 0 1) s *
      rpA z V₀ φ s = star (diagonal (rpE z V₀ (φ s))) *
        jetL (rpC z V₀ G) (φ₁ s) (φ₂ s) (φ₃ s) k * diagonal (rpE z V₀ (φ s)) := by
    intro k hk
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hHs.of_le (by exact_mod_cast le_top)).contDiffAt hs]
    interval_cases k
    · simp only [iteratedDeriv_zero, jetL, rpC, rotRho_zero]
      exact rpA_letter hz V₀ φ G s
    · rw [iteratedDeriv_rotC_comp_one z G hφ]
      simp only [jetL, rpC, Matrix.mul_smul, Matrix.smul_mul, rpA_letter hz V₀ φ]
    · rw [iteratedDeriv_rotC_comp_two z G hφ hφ₁]
      simp only [jetL, rpC, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, rpA_letter hz V₀ φ]
    · rw [iteratedDeriv_rotC_comp_three z G hφ hφ₁ hφ₂]
      simp only [jetL, rpC, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, rpA_letter hz V₀ φ]
  have hterm : ∀ t ∈ driftKer 3, walkE (fun q ↦ μ q)
      (fun k ↦ star (rpA z V₀ φ s) * iteratedDerivWithin k (fun s ↦ rotC z G (φ s)) (Icc 0 1) s *
        rpA z V₀ φ s) t.1 t.2 p p =
      walkE (fun q ↦ μ q) (jetL (rpC z V₀ G) (φ₁ s) (φ₂ s) (φ₃ s)) t.1 t.2 p p := by
    intro t ht
    rw [walkE_congr_letters _ _ (fun k ↦ star (diagonal (rpE z V₀ (φ s))) *
      jetL (rpC z V₀ G) (φ₁ s) (φ₂ s) (φ₃ s) k * diagonal (rpE z V₀ (φ s))) t.1
      (fun k hk ↦ hlet k (hsum t ht ▸ List.le_sum_of_mem hk)),
      walkE_conjDiag _ _ _ (fun q ↦ rpE_unit hz (φ s) q), rpE_unit hz (φ s) p, one_mul]
  rw [List.map_congr_left hterm, hK]

end Density

end RoundedClocksExt
