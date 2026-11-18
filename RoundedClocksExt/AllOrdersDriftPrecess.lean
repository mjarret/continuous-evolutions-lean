/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDriftSeries
public import RoundedClocksExt.AllOrdersRemainder

/-!
# Rotating families: the cell identity for the corrections of Definition 1 (F3, step 2)

A rotating family `H(s) = W(s) G₀ W(s)⋆`, `W(s) = diag(e^{s z_p})` (`z_p` imaginary), written entrywise as
`rotC z G₀ s = (G₀_{pq} e^{s(z_p − z_q)})`. Its corrections rotate with it (`Phi_rotC`), their Taylor coefficients at
`0` are `ρ_j(G)_{pq} = G_{pq}(z_p − z_q)^j` (`iteratedDeriv_rotC`), so the Dyson generator of the cell at `s = 0` is
`rotGen` (`vCoeff_rotC`). With `cellSolution_half` this gives `precess_cell_identity`: for formal eigenvectors `B`
of `M_ε = G_ε − iεZ` (`G_ε = H(0) + Σ εⁿ Φₙ(0)`), the formal solution has equal values at the two ends of the
cell, i.e. normalform.tex "Step (i) without logarithms", items 2-3.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real Matrix PowerSeries
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The rotating family `s ↦ W(s) G W(s)⋆`, entrywise. -/
def rotC (z : Fin d → ℂ) (G : 𝕄) (s : ℝ) : 𝕄 := Matrix.of fun p q ↦ G p q * cexp ((s : ℂ) * (z p - z q))

/-- `W(s) = diag(e^{s z_p})`. -/
def rotWm (z : Fin d → ℂ) (s : ℝ) : 𝕄 := diagonal fun p ↦ cexp ((s : ℂ) * z p)

/-- `ρ_j(G)_{pq} = G_{pq}(z_p − z_q)^j`. -/
def rotRho (z : Fin d → ℂ) (j : ℕ) (G : 𝕄) : 𝕄 := Matrix.of fun p q ↦ G p q * (z p - z q) ^ j

theorem star_rotWm {z : Fin d → ℂ} (hz : ∀ p, star (z p) = -z p) (s : ℝ) : star (rotWm z s) = rotWm z (-s) := by
  rw [rotWm, rotWm, star_eq_conjTranspose, diagonal_conjTranspose]
  congr 1
  funext p
  rw [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]
  have h2 : (starRingEnd ℂ) (z p) = -z p := by simpa [Complex.star_def] using hz p
  rw [h2]
  push_cast; ring_nf

theorem rotWm_mul_rotWm (z : Fin d → ℂ) (a b : ℝ) : rotWm z a * rotWm z b = rotWm z (a + b) := by
  rw [rotWm, rotWm, rotWm, diagonal_mul_diagonal]
  congr 1; funext p
  rw [← Complex.exp_add]; push_cast; ring_nf

theorem rotWm_zero (z : Fin d → ℂ) : rotWm z 0 = 1 := by
  simp [rotWm]

theorem rotWm_unitary {z : Fin d → ℂ} (hz : ∀ p, star (z p) = -z p) (s : ℝ) :
    star (rotWm z s) * rotWm z s = 1 ∧ rotWm z s * star (rotWm z s) = 1 := by
  rw [star_rotWm hz, rotWm_mul_rotWm, rotWm_mul_rotWm, neg_add_cancel, add_neg_cancel, rotWm_zero]
  exact ⟨rfl, rfl⟩

theorem rotC_eq_conj {z : Fin d → ℂ} (hz : ∀ p, star (z p) = -z p) (G : 𝕄) (s : ℝ) :
    rotC z G s = rotWm z s * G * star (rotWm z s) := by
  rw [star_rotWm hz]
  ext p q
  simp only [rotC, rotWm, Matrix.of_apply, diagonal_mul, mul_diagonal]
  rw [show (s : ℂ) * (z p - z q) = (s : ℂ) * z p + ((-s : ℝ) : ℂ) * z q by push_cast; ring, Complex.exp_add]
  ring

theorem rotC_zero (z : Fin d → ℂ) (G : 𝕄) : rotC z G 0 = G := by
  ext p q; simp [rotC]

theorem rotC_add {z : Fin d → ℂ} (hz : ∀ p, star (z p) = -z p) (G : 𝕄) (s a : ℝ) :
    rotC z G (s + a) = rotWm z a * rotC z G s * star (rotWm z a) := by
  rw [rotC_eq_conj hz, rotC_eq_conj hz, star_rotWm hz, star_rotWm hz, star_rotWm hz,
    show s + a = a + s by ring, ← rotWm_mul_rotWm z a s, show -(a + s) = -s + -a by ring,
    ← rotWm_mul_rotWm z (-s) (-a)]
  simp only [Matrix.mul_assoc]

/-- **The corrections of a rotating family rotate with it.** -/
theorem Phi_rotC {z : Fin d → ℂ} (hz : ∀ p, star (z p) = -z p) (G₀ : 𝕄) (n : ℕ) (s : ℝ) :
    Phi (rotC z G₀) n s = rotC z (Phi (rotC z G₀) n 0) s := by
  rw [Phi_rotating_zero (Wf := rotWm z) (fun a ↦ (rotWm_unitary hz a).1) (fun a ↦ (rotWm_unitary hz a).2)
    (fun s a ↦ rotC_add hz G₀ s a) n s, rotC_eq_conj hz]

theorem hasDerivAt_rotC (z : Fin d → ℂ) (G : 𝕄) (s : ℝ) :
    HasDerivAt (rotC z G) (rotC z (rotRho z 1 G) s) s := by
  have e : ∀ (f : Fin d → Fin d → ℂ), Matrix.of f = ∑ p, ∑ q, f p q • single p q (1 : ℂ) := fun f ↦ by
    conv_lhs => rw [matrix_eq_sum_single (Matrix.of f)]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [smul_single, smul_eq_mul, mul_one, Matrix.of_apply]
  have hs : ∀ p q, HasDerivAt (fun t : ℝ ↦ G p q * cexp ((t : ℂ) * (z p - z q)))
      (G p q * (z p - z q) ^ 1 * cexp ((s : ℂ) * (z p - z q))) s := fun p q ↦ by
    have h := (((hasDerivAt_id s).ofReal_comp.mul_const (z p - z q)).cexp).const_mul (G p q)
    refine h.congr_deriv ?_
    simp only [id, Complex.ofReal_one, one_mul, pow_one]
    ring
  have hf : rotC z G = fun t : ℝ ↦ ∑ p, ∑ q, (G p q * cexp ((t : ℂ) * (z p - z q))) • single p q (1 : ℂ) :=
    funext fun t ↦ by unfold rotC; rw [e]
  rw [hf]
  unfold rotC rotRho
  rw [e]
  simp only [Matrix.of_apply]
  exact HasDerivAt.fun_sum fun p _ ↦ HasDerivAt.fun_sum fun q _ ↦ (hs p q).smul_const _

theorem rotRho_rotRho (z : Fin d → ℂ) (i j : ℕ) (G : 𝕄) : rotRho z i (rotRho z j G) = rotRho z (j + i) G := by
  ext p q; simp [rotRho, pow_add, mul_assoc]

theorem iteratedDeriv_rotC (z : Fin d → ℂ) (G : 𝕄) :
    ∀ j, iteratedDeriv j (rotC z G) = rotC z (rotRho z j G)
  | 0 => by
    rw [iteratedDeriv_zero]
    congr 1; ext p q; simp [rotRho]
  | j + 1 => by
    rw [iteratedDeriv_succ, iteratedDeriv_rotC z G j]
    funext s
    rw [(hasDerivAt_rotC z _ s).deriv, rotRho_rotRho]

theorem iteratedDeriv_rotC_zero (z : Fin d → ℂ) (G : 𝕄) (j : ℕ) :
    iteratedDeriv j (rotC z G) 0 = rotRho z j G := by
  rw [iteratedDeriv_rotC, rotC_zero]

/-- **The Dyson generator of a rotating family is `rotGen`.** -/
theorem vCoeff_rotC {z : Fin d → ℂ} {Gs : ℕ → 𝕄} {Φ : ℕ → ℝ → 𝕄} (hΦ : ∀ l, 1 ≤ l → Φ l = rotC z (Gs l))
    {i : ℕ} (hi : 1 ≤ i) (τ : ℝ) :
    vCoeff (rotC z (Gs 0)) Φ i 0 τ = coeff i (rotGen z Gs τ) := by
  rw [rotGen, coeff_mk, if_neg (by omega), vCoeff, Finset.sum_range_succ', iteratedDeriv_rotC_zero, Nat.sub_zero,
    add_comm]
  congr 1
  · rw [show Finset.Icc 1 i = Finset.Ico 1 (i + 1) by ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega, Finset.sum_Ico_eq_sum_range,
      Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_range] at hl
    rw [hΦ (1 + l) (by omega), iteratedDeriv_rotC_zero, add_comm 1 l]
    rfl

/-- The cell coefficients of Definition 1 vanish at a sample where `S(ad_H)` is invertible. -/
theorem cellCoeff_Phi_eq_zero_at (H : ℝ → 𝕄) {s : ℝ} (hunit : IsUnit (cellAvgL (H s))) :
    ∀ q, 1 ≤ q → cellCoeff H (Phi H) q s = 0 := by
  intro q hq
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  rw [cellCoeff_succ_eq H (fun l _ _ ↦ rfl) s, Phi_succ, cellAvgL_smul, cellAvgL_cellAvgInv hunit,
    smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, sub_self]

/-- The value series of the corrections at `0`: `G_0 = G₀`, `G_l = Φ_l(0)`. -/
def rotGs (z : Fin d → ℂ) (G₀ : 𝕄) (l : ℕ) : 𝕄 := if l = 0 then G₀ else Phi (rotC z G₀) l 0

/-- **The cell identity for a rotating family (normalform.tex, step (i), items 2-3).** Let `B` be formal
eigenvectors of `M_ε = G_ε − ε iZ` with formal eigenvalues `D + Θ` (`Θ₀ = 0`, `Θ_n` commuting with `D`). If
`S(ad_{G₀})` is invertible, then `e^{iG₀/2} W(ε/2) B e^{−iD} σ(1/2) = e^{−iG₀/2} W(−ε/2) B`. -/
theorem precess_cell_identity {z : Fin d → ℂ} (hz : ∀ p, star (z p) = -z p) {G₀ Dm : 𝕄} {B Θ : PowerSeries 𝕄}
    (hunit : IsUnit (cellAvgL G₀)) (hΘ0 : coeff 0 Θ = 0) (hΘD : ∀ n, Commute (coeff n Θ) Dm)
    (heig : (mk (rotGs z G₀) - X * PowerSeries.C (I • diagonal z)) * B = B * (PowerSeries.C Dm + Θ)) :
    PowerSeries.C (evol G₀ (-(1 / 2))) * wSer z (1 / 2) * B * PowerSeries.C (evol Dm (1 / 2 + 1 / 2)) *
        sSer Θ (1 / 2) =
      PowerSeries.C (evol G₀ (-(-1 / 2))) * wSer z (-1 / 2) * B * PowerSeries.C (evol Dm (-1 / 2 + 1 / 2)) *
        sSer Θ (-1 / 2) := by
  set H : ℝ → 𝕄 := rotC z G₀ with hH
  have hG0 : rotGs z G₀ 0 = G₀ := by simp [rotGs]
  have hH0 : H 0 = G₀ := rotC_zero z G₀
  have hΦ : ∀ l, 1 ≤ l → Phi H l = rotC z (rotGs z G₀ l) := fun l hl ↦ by
    funext s
    rw [hH, Phi_rotC hz G₀ l s, rotGs, if_neg (by omega)]
  have hHG : H = rotC z (rotGs z G₀ 0) := by rw [hG0]
  -- the generator coefficients agree with Definition 1 from order 1 on
  have hgu : ∀ m, 1 ≤ m → (fun τ ↦ conjH G₀ (coeff m (rotGen z (rotGs z G₀) τ)) τ) =
      fun τ ↦ uCoeff H (Phi H) m 0 τ := fun m hm ↦ by
    funext τ
    rw [uCoeff, hH0, hHG, vCoeff_rotC (by rwa [← hHG]) hm τ]
  refine cellSolution_half (v := rotGen z (rotGs z G₀)) hΘ0 hΘD heig
    (fun τ ↦ by have := rotGen_identity z (rotGs z G₀) τ; rwa [hG0] at this)
    (fun τ ↦ by rw [rotGen, coeff_mk, if_pos rfl]) (fun m ↦ ?_) (fun j hj ↦ ?_)
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [rotGen, coeff_mk, if_true, conjH, Matrix.mul_zero, Matrix.zero_mul]
      exact continuous_const
    · rw [hgu m hm]; exact continuous_uCoeff H (Phi H) m 0
  · rw [dysonG_congr_gen j (fun m hm _ ↦ hgu m hm) (1 / 2)]
    exact cellCoeff_Phi_eq_zero_at H (by rwa [hH0]) j hj

end RoundedClocksExt
