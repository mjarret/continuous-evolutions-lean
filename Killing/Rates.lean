/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import Killing.Kato

/-!
# Explicit rates for the cluster adiabatic theorem

`cluster_adiabatic` leaves `‖Y‖` and `∫ ‖Ẏ + Y [Π̇, Π]‖` implicit. Here they are bounded by `‖Ȧ‖` and `‖Ä‖`
alone, with the cluster's separation `g ≤ δ − 4γ²/δ` and the frame factor `κ ≥ 1 + (2γ/δ)²`.

* `offdiag_sylv`: for `Z = Π^⊥ Z Π`, `‖Z‖ ≤ (1 + ‖X‖²) ‖[A, Z]‖ / (δ − 2γ‖X‖)`. The far block is solved in graph
  coordinates (`sylvester_bound`), so the gap is not lost; the only price is `‖Q − X⋆‖ ‖P + X‖ ≤ 1 + ‖X‖²`.
* `rates_alg`: from `[A, Π] = 0`, `[A, Y] = i [Π̇, Π]` and their derivatives, `‖Π̇‖ ≤ κ ‖Ȧ‖ / g`,
  `‖Y‖ ≤ κ ‖Π̇‖ / g`, and the integrand of `kato_compare` is at most `κ (κ (‖Ä‖ + 4‖Ȧ‖‖Π̇‖)/g + 2‖Ȧ‖‖Y‖)/g + ‖Π̇‖‖Y‖`.
* `cluster_adiabatic_explicit`:
  `‖U(b) v − U_K(b) v‖ ≤ (κ² (‖Ȧ(a)‖ + ‖Ȧ(b)‖)/g² + ∫ (κ² ‖Ä‖/g² + 7 κ³ ‖Ȧ‖²/g³)) / T`.
  This is the Jansen–Ruskai–Seiler form with constants `1, 1, 7`, for a cluster of any rank, with the cluster's
  separation in place of the global gap, and no dependence on `Ṗ`.
* `cluster_leak_explicit`: leakage out of `ran P(b)` from `v ∈ ran P(a)` is at most `4γ/δ` plus the same `1/T`
  term. Nothing grows with `T`.
-/

@[expose] public section

open Matrix Complex

noncomputable section

namespace Killing

open scoped Matrix.Norms.L2Operator NNReal
open Set MeasureTheory UnitaryProducts.Paper

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ### Block norms -/

theorem dot_orth {M N : 𝕄} (hM : star M = M) (hMN : M * N = 0) (x y : Fin d → ℂ) :
    star (M *ᵥ x) ⬝ᵥ (N *ᵥ y) = 0 := by
  rw [star_mulVec_dotProduct, hM, Matrix.mulVec_mulVec, hMN, Matrix.zero_mulVec, dotProduct_zero]

theorem en_sq_add_orth {p q : Fin d → ℂ} (hpq : star p ⬝ᵥ q = 0) (hqp : star q ⬝ᵥ p = 0) :
    en (p + q) ^ 2 = en p ^ 2 + en q ^ 2 := by
  rw [en_sq_re, en_sq_re, en_sq_re]
  simp only [star_add, add_dotProduct, dotProduct_add, hpq, hqp, add_zero, zero_add, Complex.add_re]

theorem en_sq_split {S₁ S₂ : 𝕄} (hS₁ : star S₁ = S₁) (hS₂ : star S₂ = S₂) (hS12 : S₁ * S₂ = 0)
    (hS21 : S₂ * S₁ = 0) (hS : S₁ + S₂ = 1) (x : Fin d → ℂ) :
    en x ^ 2 = en (S₁ *ᵥ x) ^ 2 + en (S₂ *ᵥ x) ^ 2 := by
  have hx : x = S₁ *ᵥ x + S₂ *ᵥ x := by rw [← Matrix.add_mulVec, hS, Matrix.one_mulVec]
  conv_lhs => rw [hx]
  exact en_sq_add_orth (dot_orth hS₁ hS12 x x) (dot_orth hS₂ hS21 x x)

/-- Two blocks with orthogonal ranges and orthogonal domains: `‖G₁ + G₂‖ ≤ max ‖G₁‖ ‖G₂‖`. -/
theorem norm_two_blocks {R₁ R₂ S₁ S₂ G₁ G₂ : 𝕄} (hR₁ : star R₁ = R₁) (hR₂ : star R₂ = R₂)
    (hRR₁ : R₁ * R₁ = R₁) (hRR₂ : R₂ * R₂ = R₂) (hR12 : R₁ * R₂ = 0) (hR21 : R₂ * R₁ = 0)
    (hS₁ : star S₁ = S₁) (hS₂ : star S₂ = S₂) (hSS₁ : S₁ * S₁ = S₁) (hSS₂ : S₂ * S₂ = S₂)
    (hS12 : S₁ * S₂ = 0) (hS21 : S₂ * S₁ = 0) (hS : S₁ + S₂ = 1)
    (h1 : R₁ * G₁ * S₁ = G₁) (h2 : R₂ * G₂ * S₂ = G₂) : ‖G₁ + G₂‖ ≤ max ‖G₁‖ ‖G₂‖ := by
  have hG1R : R₁ * G₁ = G₁ := by rw [← h1]; simp only [Matrix.mul_assoc, absorb_r hRR₁]
  have hG1S : G₁ * S₁ = G₁ := by rw [← h1]; simp only [Matrix.mul_assoc, hSS₁]
  have hG2R : R₂ * G₂ = G₂ := by rw [← h2]; simp only [Matrix.mul_assoc, absorb_r hRR₂]
  have hG2S : G₂ * S₂ = G₂ := by rw [← h2]; simp only [Matrix.mul_assoc, hSS₂]
  have hM : 0 ≤ max ‖G₁‖ ‖G₂‖ := le_max_of_le_left (norm_nonneg _)
  refine norm_le_of_en hM fun v ↦ ?_
  have e1 : G₁ *ᵥ v = R₁ *ᵥ (G₁ *ᵥ v) := by rw [Matrix.mulVec_mulVec, hG1R]
  have e2 : G₂ *ᵥ v = R₂ *ᵥ (G₂ *ᵥ v) := by rw [Matrix.mulVec_mulVec, hG2R]
  have horth : en ((G₁ + G₂) *ᵥ v) ^ 2 = en (G₁ *ᵥ v) ^ 2 + en (G₂ *ᵥ v) ^ 2 := by
    rw [Matrix.add_mulVec]
    refine en_sq_add_orth ?_ ?_
    · rw [e1, e2]; exact dot_orth hR₁ hR12 _ _
    · rw [e1, e2]; exact dot_orth hR₂ hR21 _ _
  have hb1 : en (G₁ *ᵥ v) ≤ ‖G₁‖ * en (S₁ *ᵥ v) := by
    have e : G₁ *ᵥ v = G₁ *ᵥ (S₁ *ᵥ v) := by rw [Matrix.mulVec_mulVec, hG1S]
    rw [e]; exact en_mulVec_le _ _
  have hb2 : en (G₂ *ᵥ v) ≤ ‖G₂‖ * en (S₂ *ᵥ v) := by
    have e : G₂ *ᵥ v = G₂ *ᵥ (S₂ *ᵥ v) := by rw [Matrix.mulVec_mulVec, hG2S]
    rw [e]; exact en_mulVec_le _ _
  have hsv := en_sq_split hS₁ hS₂ hS12 hS21 hS v
  have c1 : en (G₁ *ᵥ v) ^ 2 ≤ (max ‖G₁‖ ‖G₂‖ * en (S₁ *ᵥ v)) ^ 2 :=
    pow_le_pow_left₀ (en_nonneg _) (hb1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (en_nonneg _))) 2
  have c2 : en (G₂ *ᵥ v) ^ 2 ≤ (max ‖G₁‖ ‖G₂‖ * en (S₂ *ᵥ v)) ^ 2 :=
    pow_le_pow_left₀ (en_nonneg _) (hb2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (en_nonneg _))) 2
  have hsq : en ((G₁ + G₂) *ᵥ v) ^ 2 ≤ (max ‖G₁‖ ‖G₂‖ * en v) ^ 2 := by
    rw [horth, mul_pow, hsv, mul_add]
    rw [mul_pow] at c1 c2
    linarith
  exact (pow_le_pow_iff_left₀ (en_nonneg _) (mul_nonneg hM (en_nonneg _)) two_ne_zero).mp hsq

theorem compl_facts {R Q : 𝕄} (hRs : star R = R) (hRR : R * R = R) (hQ : Q = 1 - R) :
    star Q = Q ∧ Q * Q = Q ∧ R * Q = 0 ∧ Q * R = 0 ∧ R + Q = 1 := by
  subst hQ
  exact ⟨by rw [star_sub, star_one, hRs], one_sub_idem hRR, by rw [Matrix.mul_sub, Matrix.mul_one, hRR, sub_self],
    by rw [Matrix.sub_mul, Matrix.one_mul, hRR, sub_self], by abel⟩

/-- A Hermitian or anti-Hermitian matrix that is block off-diagonal has the norm of one block. -/
theorem norm_offdiag_le {R Q M : 𝕄} (hRs : star R = R) (hRR : R * R = R) (hQ : Q = 1 - R)
    (hM : M = Q * M * R + R * M * Q) (hst : ‖R * M * Q‖ = ‖Q * M * R‖) : ‖M‖ ≤ ‖Q * M * R‖ := by
  obtain ⟨hQs, hQQ, hRQ0, hQR0, hRQ⟩ := compl_facts hRs hRR hQ
  have h := norm_two_blocks (G₁ := Q * M * R) (G₂ := R * M * Q) hQs hRs hQQ hRR hQR0 hRQ0 hRs hQs hRR hQQ
    hRQ0 hQR0 hRQ (sand_blk hQQ hRR) (sand_blk hRR hQQ)
  rw [hst, max_self, ← hM] at h
  exact h

theorem four_blocks {R Q : 𝕄} (hRQ : R + Q = 1) (M : 𝕄) :
    M = (Q * M * R + R * M * Q) + (R * M * R + Q * M * Q) := by
  have h : M = (R + Q) * M * (R + Q) := by rw [hRQ, Matrix.one_mul, Matrix.mul_one]
  conv_lhs => rw [h]
  simp only [Matrix.mul_add, Matrix.add_mul]
  abel

/-! ### The off-diagonal Sylvester bound in graph coordinates -/

theorem comm_sand_gen {A Q R M : 𝕄} (hQ : A * Q = Q * A) (hR : A * R = R * A) :
    A * (Q * M * R) - Q * M * R * A = Q * (A * M - M * A) * R := by
  calc A * (Q * M * R) - Q * M * R * A = (A * Q) * M * R - Q * M * (R * A) := by simp only [Matrix.mul_assoc]
    _ = Q * A * M * R - Q * M * (A * R) := by rw [hQ, hR]
    _ = _ := by simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

theorem norm_frame_mul_le {P X : 𝕄} (hPh : star P = P) (hPP : P * P = P) (hXb : (1 - P) * X * P = X) :
    ‖(1 - P) - star X‖ * ‖P + X‖ ≤ 1 + ‖X‖ ^ 2 := by
  obtain ⟨hQX, hXP, hPX⟩ := graph_blk hPP hXb
  have hQQ := one_sub_idem hPP
  have hXQ : X * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hXP, sub_self]
  have hsXP : star X * P = 0 := by
    have := congrArg star hPX; rwa [Matrix.star_mul, hPh, star_zero] at this
  have hQsX : (1 - P) * star X = 0 := by
    have := congrArg star hXQ; rwa [Matrix.star_mul, star_sub, star_one, hPh, star_zero] at this
  have hPn : ‖P‖ ≤ 1 := norm_proj_le (herm_of_star hPh) hPP
  have hQn : ‖1 - P‖ ≤ 1 := norm_proj_le (Matrix.isHermitian_one.sub (herm_of_star hPh)) hQQ
  have hXX : ‖star X * X‖ ≤ ‖X‖ ^ 2 := (norm_mul_le _ _).trans (le_of_eq (by rw [norm_star_eq, sq]))
  have hXX' : ‖X * star X‖ ≤ ‖X‖ ^ 2 := (norm_mul_le _ _).trans (le_of_eq (by rw [norm_star_eq, sq]))
  have hE : ‖P + X‖ * ‖P + X‖ ≤ 1 + ‖X‖ ^ 2 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.star_eq_conjTranspose]
    have e : star (P + X) * (P + X) = P + star X * X := by
      rw [star_add, hPh, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hPP, hPX, hsXP]; abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add hPn hXX)
  have hF : ‖(1 - P) - star X‖ * ‖(1 - P) - star X‖ ≤ 1 + ‖X‖ ^ 2 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.star_eq_conjTranspose]
    have e : star ((1 - P) - star X) * ((1 - P) - star X) = (1 - P) + X * star X := by
      rw [star_sub, star_sub, star_one, hPh, star_star, Matrix.sub_mul, Matrix.mul_sub (1 - P) (1 - P) (star X),
        Matrix.mul_sub X (1 - P) (star X), hQQ, hQsX, hXQ]
      abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add hQn hXX')
  have h0 : 0 ≤ ‖(1 - P) - star X‖ * ‖P + X‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h1 : 0 ≤ 1 + ‖X‖ ^ 2 := by positivity
  refine (pow_le_pow_iff_left₀ h0 h1 two_ne_zero).mp ?_
  calc (‖(1 - P) - star X‖ * ‖P + X‖) ^ 2 = (‖(1 - P) - star X‖ * ‖(1 - P) - star X‖) * (‖P + X‖ * ‖P + X‖) := by
        ring
    _ ≤ (1 + ‖X‖ ^ 2) * (1 + ‖X‖ ^ 2) :=
        mul_le_mul hF hE (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h1
    _ = (1 + ‖X‖ ^ 2) ^ 2 := by ring

/-- **Off-diagonal Sylvester bound.** For `Z = Π^⊥ Z Π` with `Π` the orthogonal projection onto the Riccati
subspace: `‖Z‖ ≤ (1 + ‖X‖²) ‖A Z − Z A‖ / (δ − 2γ‖X‖)`. -/
theorem offdiag_sylv {A P X Z : 𝕄} (m : ℂ) {w δ γ : ℝ} (hPh : star P = P) (hPP : P * P = P)
    (hXb : (1 - P) * X * P = X) (hR : ric A P (1 - P) X = 0) (hB : ‖P * (A - m • 1) * P‖ ≤ w)
    (hC : ∀ u, (1 - P) *ᵥ u = u → (w + δ) * en u ≤ en (((1 - P) * (A - m • 1) * (1 - P)) *ᵥ u))
    (hΓ : ‖(1 - P) * A * P‖ ≤ γ) (hΓ' : ‖P * A * (1 - P)‖ ≤ γ) (hg : 0 < δ - 2 * γ * ‖X‖)
    (hZ : (1 - proj (P + X)) * Z * proj (P + X) = Z) :
    ‖Z‖ ≤ (1 + ‖X‖ ^ 2) * ‖A * Z - Z * A‖ / (δ - 2 * γ * ‖X‖) := by
  obtain ⟨hQX, hXP, hPX⟩ := graph_blk hPP hXb
  have hE := graph_idem hPP hPX hXP
  have hQQ := one_sub_idem hPP
  have hPii := proj_idem hE
  have hR1 : (1 - proj (P + X)) * Z = Z := by
    rw [← hZ]; simp only [Matrix.mul_assoc, absorb_r (one_sub_idem hPii)]
  have hR2 : Z * proj (P + X) = Z := by rw [← hZ]; simp only [Matrix.mul_assoc, hPii]
  have hXQ' : star X * (1 - P) = star X := by
    have := congrArg star hQX; rwa [Matrix.star_mul, star_sub, star_one, hPh] at this
  have hF : ((1 - P) - star X) * (1 - P) = (1 - P) - star X := by rw [Matrix.sub_mul, hQQ, hXQ']
  have hsE : (P + star X) * (1 - proj (P + X)) = 0 := by
    have := one_sub_star_proj hE; rwa [star_add, hPh] at this
  have hFZ : ((1 - P) - star X) * Z = Z := by
    calc ((1 - P) - star X) * Z = Z - (P + star X) * Z := by
          simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.add_mul]; abel
      _ = Z - (P + star X) * ((1 - proj (P + X)) * Z) := by rw [hR1]
      _ = Z := by rw [← Matrix.mul_assoc, hsE, Matrix.zero_mul, sub_zero]
  obtain ⟨Zt, hZt⟩ : ∃ Zt, Zt = (1 - P) * Z * (P + X) * P := ⟨_, rfl⟩
  have hEP : (P + X) * P = P + X := by rw [Matrix.add_mul, hPP, hXP]
  have hZtQ : (1 - P) * Zt = Zt := by rw [hZt]; simp only [Matrix.mul_assoc, absorb_r hQQ]
  have hZtP : Zt * P = Zt := by rw [hZt]; simp only [Matrix.mul_assoc, hPP]
  have hZrec : Z = ((1 - P) - star X) * Zt * proj (P + X) := by
    rw [hZt]
    calc Z = ((1 - P) - star X) * (1 - P) * Z * (P + X) * P * proj (P + X) :=
          (corr_id hPh hPP hXb hE hR1 hR2).symm
      _ = _ := by simp only [Matrix.mul_assoc]
  have hinv := riccati_invariant A P X hPP hXP hR
  have hPH : P * (P * A * P + P * A * X) = P * A * P + P * A * X := by
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, hPP]
  have hS1 : (1 - P) * A * ((1 - P) - star X) * Zt = (1 - P) * A * Z * (P + X) * P := by
    rw [hZt]
    calc (1 - P) * A * ((1 - P) - star X) * ((1 - P) * Z * (P + X) * P)
        = (1 - P) * A * ((((1 - P) - star X) * (1 - P)) * Z) * (P + X) * P := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hF, hFZ]
  have hS2 : Zt * (P * A * P + P * A * X) = (1 - P) * Z * A * (P + X) * P := by
    rw [hZt]
    calc (1 - P) * Z * (P + X) * P * (P * A * P + P * A * X)
        = (1 - P) * Z * ((P + X) * (P * (P * A * P + P * A * X))) := by simp only [Matrix.mul_assoc]
      _ = (1 - P) * Z * (A * (P + X)) := by rw [hPH, ← hinv]
      _ = (1 - P) * Z * A * ((P + X) * P) := by rw [hEP]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  have key : ∀ Q M N L R : 𝕄, Q * M * L * R - Q * N * L * R = Q * (M - N) * L * R := by
    intros; simp only [Matrix.mul_sub, Matrix.sub_mul]
  have hsyl : ((1 - P) * (A - m • 1) * (1 - P) - (1 - P) * A * star X) * Zt -
      Zt * (P * (A - m • 1) * P + P * A * X) = (1 - P) * (A * Z - Z * A) * (P + X) * P := by
    rw [sylv_HZ m hZtQ hZtP, hS1, hS2, ← key]
    simp only [Matrix.mul_assoc]
  have hZtn : ‖Zt‖ ≤ ‖(1 - P) * (A * Z - Z * A) * (P + X) * P‖ / (δ - 2 * γ * ‖X‖) :=
    sylvester_bound hg (B1_bound hB hΓ' hQX) (C2_bound hPh hXP hC hΓ) hZtQ hsyl
  have hPn : ‖P‖ ≤ 1 := norm_proj_le (herm_of_star hPh) hPP
  have hQn : ‖1 - P‖ ≤ 1 := norm_proj_le (Matrix.isHermitian_one.sub (herm_of_star hPh)) hQQ
  have hW : ‖(1 - P) * (A * Z - Z * A) * (P + X) * P‖ ≤ ‖A * Z - Z * A‖ * ‖P + X‖ := by
    calc _ ≤ ‖1 - P‖ * ‖A * Z - Z * A‖ * ‖P + X‖ * ‖P‖ := norm_mul4_le _ _ _ _
      _ ≤ 1 * ‖A * Z - Z * A‖ * ‖P + X‖ * 1 := by gcongr
      _ = _ := by ring
  have hPin : ‖proj (P + X)‖ ≤ 1 := norm_proj_le (herm_of_star (proj_herm hE)) hPii
  have h1 : ‖Z‖ ≤ ‖(1 - P) - star X‖ * ‖Zt‖ := by
    calc ‖Z‖ = ‖((1 - P) - star X) * Zt * proj (P + X)‖ := by rw [← hZrec]
      _ ≤ ‖((1 - P) - star X) * Zt‖ * ‖proj (P + X)‖ := norm_mul_le _ _
      _ ≤ ‖((1 - P) - star X) * Zt‖ * 1 := mul_le_mul_of_nonneg_left hPin (norm_nonneg _)
      _ ≤ ‖(1 - P) - star X‖ * ‖Zt‖ := by rw [mul_one]; exact norm_mul_le _ _
  have h2 : ‖Zt‖ ≤ ‖A * Z - Z * A‖ * ‖P + X‖ / (δ - 2 * γ * ‖X‖) :=
    hZtn.trans (div_le_div_of_nonneg_right hW hg.le)
  calc ‖Z‖ ≤ ‖(1 - P) - star X‖ * (‖A * Z - Z * A‖ * ‖P + X‖ / (δ - 2 * γ * ‖X‖)) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    _ = (‖(1 - P) - star X‖ * ‖P + X‖) * ‖A * Z - Z * A‖ / (δ - 2 * γ * ‖X‖) := by ring
    _ ≤ (1 + ‖X‖ ^ 2) * ‖A * Z - Z * A‖ / (δ - 2 * γ * ‖X‖) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (norm_frame_mul_le hPh hPP hXb) (norm_nonneg _)) hg.le

/-! ### The rates, algebraically -/

theorem sylv_sand {A R Q : 𝕄} {κ g : ℝ} (hc : A * R = R * A) (hcQ : A * Q = Q * A) (hRR : R * R = R)
    (hQQ : Q * Q = Q) (hsyl : ∀ Z, Q * Z * R = Z → ‖Z‖ ≤ κ * ‖A * Z - Z * A‖ / g) (N : 𝕄) :
    ‖Q * N * R‖ ≤ κ * ‖Q * (A * N - N * A) * R‖ / g := by
  have h := hsyl (Q * N * R) (sand_blk hQQ hRR)
  rwa [comm_sand_gen hcQ hc] at h

theorem sand_comm_proj {R Q : 𝕄} (hQR : Q * R = 0) (hRR : R * R = R) (N : 𝕄) :
    Q * (R * N - N * R) * R = -(Q * N * R) := by
  calc Q * (R * N - N * R) * R = (Q * R) * N * R - Q * N * (R * R) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = _ := by rw [hQR, hRR, Matrix.zero_mul, Matrix.zero_mul, zero_sub]

theorem sand_comm_proj' {R Q : 𝕄} (hQR : Q * R = 0) (hRR : R * R = R) (N : 𝕄) :
    Q * (N * R - R * N) * R = Q * N * R := by
  calc Q * (N * R - R * N) * R = Q * N * (R * R) - (Q * R) * N * R := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = _ := by rw [hQR, hRR, Matrix.zero_mul, Matrix.zero_mul, sub_zero]

/-- The off-diagonal blocks of the integrand `Ẏ + Y [Π̇, Π]` are those of `Ẏ`. -/
theorem blocks_off {R Q Pd Y Yd : 𝕄} (hRQ0 : R * Q = 0) (hPdR : Pd * R = Q * Pd * R)
    (hPd0 : R * Pd * R = 0) (hYR : R * Y * R = 0) (hYQ : Q * Y * Q = 0) :
    Q * (Yd + Y * (Pd * R - R * Pd)) * R = Q * Yd * R ∧ R * (Yd + Y * (Pd * R - R * Pd)) * Q = R * Yd * Q := by
  refine ⟨?_, ?_⟩
  · calc Q * (Yd + Y * (Pd * R - R * Pd)) * R
        = Q * Yd * R + Q * Y * (Pd * R) * R - Q * Y * (R * Pd * R) := by noncomm_ring
      _ = Q * Yd * R + Q * Y * Q * Pd * (R * R) - Q * Y * (R * Pd * R) := by rw [hPdR]; noncomm_ring
      _ = Q * Yd * R := by rw [hYQ, hPd0]; noncomm_ring
  · calc R * (Yd + Y * (Pd * R - R * Pd)) * Q
        = R * Yd * Q + R * Y * Pd * (R * Q) - R * Y * R * Pd * Q := by noncomm_ring
      _ = R * Yd * Q := by rw [hRQ0, hYR]; noncomm_ring

/-- The `Π Π` block of the integrand is `−Π Π̇ Y Π`. -/
theorem block_R {R Pd Y Yd : 𝕄} (hRR : R * R = R) (hYR : R * Y * R = 0)
    (hYdR : (Pd * Y + R * Yd) * R + R * Y * Pd = 0) :
    R * (Yd + Y * (Pd * R - R * Pd)) * R = R * (-(Pd * Y)) * R := by
  have hRYdR : R * Yd * R = -(R * (Pd * Y) * R) - R * Y * Pd * R := by
    calc R * Yd * R = -(R * (Pd * Y) * R) - R * Y * Pd * R +
          (R * (Pd * Y) * (R * R) + R * R * Yd * (R * R) + R * R * Y * Pd * R) := by rw [hRR]; noncomm_ring
      _ = -(R * (Pd * Y) * R) - R * Y * Pd * R + R * ((Pd * Y + R * Yd) * R + R * Y * Pd) * R := by
          noncomm_ring
      _ = _ := by rw [hYdR]; noncomm_ring
  calc R * (Yd + Y * (Pd * R - R * Pd)) * R
      = R * Yd * R + R * Y * Pd * (R * R) - R * Y * R * Pd * R := by noncomm_ring
    _ = R * (-(Pd * Y)) * R := by rw [hRR, hYR, hRYdR]; noncomm_ring

/-- The `Π^⊥ Π^⊥` block of the integrand is `Π^⊥ Π̇ Y Π^⊥`. -/
theorem block_Q {R Q Pd Y Yd : 𝕄} (hQQ : Q * Q = Q) (hRQ : R + Q = 1) (hRQ0 : R * Q = 0)
    (hYQ : Q * Y * Q = 0) (hYdQ : ((0 - Pd) * Y + Q * Yd) * Q + Q * Y * (0 - Pd) = 0) :
    Q * (Yd + Y * (Pd * R - R * Pd)) * Q = Q * (Pd * Y) * Q := by
  have hQYPdQ : Q * Y * Pd * Q = Q * Y * R * Pd * Q := by
    calc Q * Y * Pd * Q = Q * Y * (R + Q) * Pd * Q := by rw [hRQ, Matrix.mul_one]
      _ = Q * Y * R * Pd * Q + Q * Y * Q * Pd * Q := by noncomm_ring
      _ = _ := by rw [hYQ]; noncomm_ring
  have hQYdQ : Q * Yd * Q = Q * (Pd * Y) * Q + Q * Y * Pd * Q := by
    calc Q * Yd * Q = Q * (Pd * Y) * Q + Q * Y * Pd * Q +
          (-(Q * (Pd * Y) * (Q * Q)) + Q * Q * Yd * (Q * Q) - Q * Q * Y * Pd * Q) := by rw [hQQ]; noncomm_ring
      _ = Q * (Pd * Y) * Q + Q * Y * Pd * Q + Q * (((0 - Pd) * Y + Q * Yd) * Q + Q * Y * (0 - Pd)) * Q := by
          noncomm_ring
      _ = _ := by rw [hYdQ]; noncomm_ring
  calc Q * (Yd + Y * (Pd * R - R * Pd)) * Q
      = Q * Yd * Q + Q * Y * Pd * (R * Q) - Q * Y * R * Pd * Q := by noncomm_ring
    _ = Q * (Pd * Y) * Q := by rw [hRQ0, hQYdQ, hQYPdQ]; noncomm_ring

/-- **The rates, pointwise.** `R = Π`, `Q = 1 − Π`; `Pd, Pdd` the derivatives of `Π`, `Ad, Add` those of `A`,
`Yd` that of the corrector `Y`. The hypotheses are the identities `[A, Π] = 0`, `[A, Y] = i [Π̇, Π]`,
`Π Y Π = 0 = Q Y Q`, differentiated; `hsyl` is the off-diagonal Sylvester bound. -/
theorem rates_alg {A Ad Add R Q Pd Pdd Y Yd : 𝕄} {κ g : ℝ} (hκ : 0 ≤ κ) (hg : 0 < g)
    (hRs : star R = R) (hRR : R * R = R) (hQ : Q = 1 - R) (hc : A * R = R * A)
    (hPds : star Pd = Pd) (hPd : Pd = Pd * R + R * Pd) (hPd0 : R * Pd * R = 0)
    (hd1 : Ad * R + A * Pd - (Pd * A + R * Ad) = 0)
    (hd2 : Add * R + Ad * Pd + (Ad * Pd + A * Pdd) - (Pdd * A + Pd * Ad + (Pd * Ad + R * Add)) = 0)
    (hYc : A * Y - Y * A = I • (Pd * R - R * Pd))
    (hYd : Ad * Y + A * Yd - (Yd * A + Y * Ad) - I • (Pdd * R + Pd * Pd - (Pd * Pd + R * Pdd)) = 0)
    (hYs : star Y = -Y) (hYds : star Yd = -Yd) (hYR : R * Y * R = 0) (hYQ : Q * Y * Q = 0)
    (hYdR : (Pd * Y + R * Yd) * R + R * Y * Pd = 0)
    (hYdQ : ((0 - Pd) * Y + Q * Yd) * Q + Q * Y * (0 - Pd) = 0)
    (hsyl : ∀ Z, Q * Z * R = Z → ‖Z‖ ≤ κ * ‖A * Z - Z * A‖ / g) :
    ‖Pd‖ ≤ κ * ‖Ad‖ / g ∧ ‖Y‖ ≤ κ * ‖Pd‖ / g ∧
      ‖Yd + Y * (Pd * R - R * Pd)‖ ≤
        κ * (κ * (‖Add‖ + 4 * ‖Ad‖ * ‖Pd‖) / g + 2 * ‖Ad‖ * ‖Y‖) / g + ‖Pd‖ * ‖Y‖ := by
  obtain ⟨hQs, hQQ, hRQ0, hQR0, hRQ⟩ := compl_facts hRs hRR hQ
  have hRH := herm_of_star hRs
  have hQH := herm_of_star hQs
  have hcQ : A * Q = Q * A := by
    rw [hQ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hc]
  have hsand : ∀ N, ‖Q * N * R‖ ≤ κ * ‖Q * (A * N - N * A) * R‖ / g := sylv_sand hc hcQ hRR hQQ hsyl
  have hscale : ∀ {x y : ℝ}, x ≤ y → κ * x / g ≤ κ * y / g := fun h ↦
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hκ) hg.le
  have hsw : ∀ N, ‖Q * N * R‖ ≤ ‖N‖ := norm_sandwich_le hRH hRR hQH hQQ
  -- `Π̇`
  have h1' : A * Pd - Pd * A = R * Ad - Ad * R := by rw [← sub_eq_zero, ← hd1]; abel
  have hPdQR : Q * Pd * R = Pd * R := by
    rw [hQ, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, hPd0, sub_zero]
  have hPdRQ : R * Pd * Q = R * Pd := by rw [hQ, Matrix.mul_sub, Matrix.mul_one, hPd0, sub_zero]
  have hQPd : ‖Q * Pd * R‖ ≤ κ * ‖Ad‖ / g := by
    have h := hsand Pd
    rw [h1', sand_comm_proj hQR0 hRR, norm_neg] at h
    exact h.trans (hscale (hsw Ad))
  have hp : ‖Pd‖ ≤ κ * ‖Ad‖ / g := by
    refine (norm_offdiag_le hRs hRR hQ (by rw [hPdQR, hPdRQ]; exact hPd) ?_).trans hQPd
    rw [← norm_star_eq (Q * Pd * R)]
    simp only [Matrix.star_mul, hQs, hRs, hPds, Matrix.mul_assoc]
  -- `Y`
  have hYblk : Y = Q * Y * R + R * Y * Q := by
    have h := four_blocks hRQ Y
    rwa [hYR, hYQ, add_zero, add_zero] at h
  have hYst : ‖R * Y * Q‖ = ‖Q * Y * R‖ := by
    rw [← norm_star_eq (Q * Y * R)]
    simp only [Matrix.star_mul, hQs, hRs, hYs, Matrix.neg_mul, Matrix.mul_neg, norm_neg, Matrix.mul_assoc]
  have hQY : ‖Q * Y * R‖ ≤ κ * ‖Pd‖ / g := by
    have h := hsand Y
    rw [hYc, Matrix.mul_smul, Matrix.smul_mul, sand_comm_proj' hQR0 hRR, norm_smul, Complex.norm_I,
      one_mul] at h
    exact h.trans (hscale (hsw Pd))
  have hy : ‖Y‖ ≤ κ * ‖Pd‖ / g := (norm_offdiag_le hRs hRR hQ hYblk hYst).trans hQY
  refine ⟨hp, hy, ?_⟩
  -- the off-diagonal blocks of `Π̈` and `Ẏ`
  have h2' : A * Pdd - Pdd * A = (Pd * Ad - Ad * Pd) + (Pd * Ad - Ad * Pd) + (R * Add - Add * R) := by
    rw [← sub_eq_zero, ← hd2]; abel
  have hcn : ‖Pd * Ad - Ad * Pd‖ ≤ 2 * (‖Ad‖ * ‖Pd‖) := by
    refine (norm_sub_le _ _).trans ?_
    nlinarith [norm_mul_le Pd Ad, norm_mul_le Ad Pd]
  have hQPdd : ‖Q * Pdd * R‖ ≤ κ * (‖Add‖ + 4 * ‖Ad‖ * ‖Pd‖) / g := by
    have h := hsand Pdd
    rw [h2', Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, sand_comm_proj hQR0 hRR] at h
    refine h.trans (hscale ?_)
    calc ‖Q * (Pd * Ad - Ad * Pd) * R + Q * (Pd * Ad - Ad * Pd) * R + -(Q * Add * R)‖
        ≤ ‖Q * (Pd * Ad - Ad * Pd) * R‖ + ‖Q * (Pd * Ad - Ad * Pd) * R‖ + ‖Q * Add * R‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_neg]
          exact add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ‖Add‖ + 4 * ‖Ad‖ * ‖Pd‖ := by
          linarith [(hsw (Pd * Ad - Ad * Pd)).trans hcn, hsw Add]
  have hYd' : A * Yd - Yd * A = I • (Pdd * R - R * Pdd) - (Ad * Y - Y * Ad) := by
    have e : Pdd * R + Pd * Pd - (Pd * Pd + R * Pdd) = Pdd * R - R * Pdd := by abel
    rw [e] at hYd
    rw [← sub_eq_zero, ← hYd]; abel
  have hQYd : ‖Q * Yd * R‖ ≤ κ * (‖Q * Pdd * R‖ + 2 * ‖Ad‖ * ‖Y‖) / g := by
    have h := hsand Yd
    rw [hYd', Matrix.mul_sub Q, Matrix.sub_mul _ _ R, Matrix.mul_smul, Matrix.smul_mul,
      sand_comm_proj' hQR0 hRR] at h
    refine h.trans (hscale ?_)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Complex.norm_I, one_mul]
    have hc2 : ‖Ad * Y - Y * Ad‖ ≤ 2 * ‖Ad‖ * ‖Y‖ := by
      refine (norm_sub_le _ _).trans ?_
      nlinarith [norm_mul_le Ad Y, norm_mul_le Y Ad]
    linarith [(hsw (Ad * Y - Y * Ad)).trans hc2]
  -- the four blocks of the integrand `K = Ẏ + Y [Π̇, Π]`
  obtain ⟨F1, F2⟩ := blocks_off hRQ0 hPdQR.symm hPd0 hYR hYQ
  have F3 := block_R hRR hYR hYdR
  have F4 := block_Q hQQ hRQ hRQ0 hYQ hYdQ
  have hsplit := four_blocks hRQ (Yd + Y * (Pd * R - R * Pd))
  rw [F1, F2, F3, F4] at hsplit
  have hoff : ‖Q * Yd * R + R * Yd * Q‖ ≤ ‖Q * Yd * R‖ := by
    have h := norm_two_blocks (G₁ := Q * Yd * R) (G₂ := R * Yd * Q) hQs hRs hQQ hRR hQR0 hRQ0 hRs hQs hRR hQQ
      hRQ0 hQR0 hRQ (sand_blk hQQ hRR) (sand_blk hRR hQQ)
    have hst : ‖R * Yd * Q‖ = ‖Q * Yd * R‖ := by
      rw [← norm_star_eq (Q * Yd * R)]
      simp only [Matrix.star_mul, hQs, hRs, hYds, Matrix.neg_mul, Matrix.mul_neg, norm_neg, Matrix.mul_assoc]
    rwa [hst, max_self] at h
  have hdiag : ‖R * (-(Pd * Y)) * R + Q * (Pd * Y) * Q‖ ≤ ‖Pd‖ * ‖Y‖ := by
    have h := norm_two_blocks (G₁ := R * (-(Pd * Y)) * R) (G₂ := Q * (Pd * Y) * Q) hRs hQs hRR hQQ hRQ0 hQR0
      hRs hQs hRR hQQ hRQ0 hQR0 hRQ (sand_blk hRR hRR) (sand_blk hQQ hQQ)
    refine h.trans (max_le ?_ ?_)
    · exact (norm_sandwich_le hRH hRR hRH hRR _).trans (by rw [norm_neg]; exact norm_mul_le _ _)
    · exact (norm_sandwich_le hQH hQQ hQH hQQ _).trans (norm_mul_le _ _)
  rw [hsplit]
  calc _ ≤ ‖Q * Yd * R + R * Yd * Q‖ + ‖R * (-(Pd * Y)) * R + Q * (Pd * Y) * Q‖ := norm_add_le _ _
    _ ≤ ‖Q * Yd * R‖ + ‖Pd‖ * ‖Y‖ := add_le_add hoff hdiag
    _ ≤ _ := by
        have h := hQYd.trans (hscale (y := κ * (‖Add‖ + 4 * ‖Ad‖ * ‖Pd‖) / g + 2 * ‖Ad‖ * ‖Y‖)
          (by linarith [hQPdd]))
        linarith

/-- The rates, numerically: `‖Y‖ ≤ κ² a / g²` and the integrand is at most `κ² b / g² + 7 κ³ a² / g³`. -/
theorem rates_num {κ g a b p y k : ℝ} (hκ : 0 ≤ κ) (hg : 0 < g) (ha : 0 ≤ a) (hy0 : 0 ≤ y)
    (hp : p ≤ κ * a / g) (hy : y ≤ κ * p / g)
    (hk : k ≤ κ * (κ * (b + 4 * a * p) / g + 2 * a * y) / g + p * y) :
    y ≤ κ ^ 2 * a / g ^ 2 ∧ k ≤ κ ^ 2 * b / g ^ 2 + 7 * κ ^ 3 * a ^ 2 / g ^ 3 := by
  have hu : 0 ≤ g⁻¹ := inv_nonneg.mpr hg.le
  simp only [div_eq_mul_inv] at hp hy hk
  have hy' : y ≤ κ ^ 2 * a * g⁻¹ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hp (mul_nonneg hκ hu)
    nlinarith
  have hpa : 0 ≤ κ * a * g⁻¹ := mul_nonneg (mul_nonneg hκ ha) hu
  have t1 : 4 * κ ^ 2 * a * g⁻¹ ^ 2 * p ≤ 4 * κ ^ 2 * a * g⁻¹ ^ 2 * (κ * a * g⁻¹) :=
    mul_le_mul_of_nonneg_left hp (by positivity)
  have t2 : 2 * κ * a * g⁻¹ * y ≤ 2 * κ * a * g⁻¹ * (κ ^ 2 * a * g⁻¹ ^ 2) :=
    mul_le_mul_of_nonneg_left hy' (by positivity)
  have t3 : p * y ≤ (κ * a * g⁻¹) * (κ ^ 2 * a * g⁻¹ ^ 2) := mul_le_mul hp hy' hy0 hpa
  refine ⟨by rw [div_eq_mul_inv, ← inv_pow]; exact hy', ?_⟩
  have e : κ ^ 2 * b / g ^ 2 + 7 * κ ^ 3 * a ^ 2 / g ^ 3 =
      κ ^ 2 * b * g⁻¹ ^ 2 + 7 * κ ^ 3 * a ^ 2 * g⁻¹ ^ 3 := by ring
  rw [e]
  nlinarith [hk, t1, t2, t3]

theorem deriv_zero_of_const {f : ℝ → 𝕄} {f' : 𝕄} {t : ℝ} (hf : ∀ s, f s = 0) (h : HasDerivAt f f' t) :
    f' = 0 := by
  have hf' : f = fun _ ↦ 0 := funext hf
  subst hf'
  exact h.unique (hasDerivAt_const t 0)

/-! ### The explicit cluster adiabatic theorem -/

/-- **The cluster adiabatic theorem with explicit rates.** Hypotheses of `cluster_adiabatic`, and constants
`κ ≥ 1 + (2γ/δ)²`, `0 < g ≤ δ − 4γ²/δ`. Then `‖Π̇‖ ≤ κ ‖Ȧ‖ / g`, and for every unit `v`
`‖U(b) v − U_K(b) v‖ ≤ (κ² (‖Ȧ(a)‖ + ‖Ȧ(b)‖)/g² + ∫ (κ² ‖Ä‖/g² + 7 κ³ ‖Ȧ‖²/g³)) / T`.
Only `Ȧ, Ä` and the cluster's separation enter: no derivative of `P`, no gap inside the cluster, no gap inside the
rest, no absolute energy. -/
theorem cluster_adiabatic_explicit {A P : ℝ → 𝕄} (hA : ContDiff ℝ 2 A) (hP : ContDiff ℝ 2 P)
    (hAh : ∀ t, (A t).IsHermitian) (hPh : ∀ t, (P t).IsHermitian) (hPP : ∀ t, P t * P t = P t)
    (m : ℝ → ℂ) {w δ γ : ℝ} (hγδ : 2 * γ < δ) (hB : ∀ t, ‖P t * (A t - m t • 1) * P t‖ ≤ w)
    (hC : ∀ t u, (1 - P t) *ᵥ u = u →
      (w + δ) * en u ≤ en (((1 - P t) * (A t - m t • 1) * (1 - P t)) *ᵥ u))
    (hΓ : ∀ t, ‖(1 - P t) * A t * P t‖ ≤ γ) {κ g : ℝ} (hκ : 1 + (2 * γ / δ) ^ 2 ≤ κ) (hg : 0 < g)
    (hgδ : g ≤ δ - 4 * γ ^ 2 / δ) {a b T : ℝ} (hab : a ≤ b) (hT : 0 < T) {U : ℝ → 𝕄}
    (hU : IsEvolution (fun t ↦ (T : ℂ) • A t) U a b) :
    ∃ X Pi UK : ℝ → 𝕄,
      (∀ t, (1 - P t) * X t * P t = X t ∧ ‖X t‖ ≤ 2 * γ / δ ∧
        A t * (P t + X t) = (P t + X t) * (P t * A t * P t + P t * A t * X t)) ∧
      ContDiff ℝ 2 Pi ∧
      (∀ t, star (Pi t) = Pi t ∧ Pi t * Pi t = Pi t ∧ Pi t * (P t + X t) = P t + X t ∧
        (P t + X t) * Pi t = Pi t ∧ A t * Pi t = Pi t * A t ∧ ‖deriv Pi t‖ ≤ κ * ‖deriv A t‖ / g) ∧
      IsEvolution (katoGen T A Pi) UK a b ∧ UK b * Pi a = Pi b * UK b ∧
      ∀ v : Fin d → ℂ, star v ⬝ᵥ v = 1 →
        en (U b *ᵥ v - UK b *ᵥ v) ≤
          (κ ^ 2 * (‖deriv A a‖ + ‖deriv A b‖) / g ^ 2 +
            ∫ t in a..b, (κ ^ 2 * ‖deriv (deriv A) t‖ / g ^ 2 + 7 * κ ^ 3 * ‖deriv A t‖ ^ 2 / g ^ 3)) / T := by
  obtain ⟨X, Pi, Y, UK, hXs, hPi, hPis, hUK, hint, hY, -, hstr, hcmp⟩ :=
    cluster_adiabatic hA hP hAh hPh hPP m hγδ hB hC hΓ hab hT hU
  have hγ : 0 ≤ γ := (norm_nonneg _).trans (hΓ 0)
  have hκ0 : 0 ≤ κ := by nlinarith [sq_nonneg (2 * γ / δ)]
  have hAs : ∀ t, star (A t) = A t := fun t ↦ star_of_herm (hAh t)
  have hPs : ∀ t, star (P t) = P t := fun t ↦ star_of_herm (hPh t)
  have hΓ' : ∀ t, ‖P t * A t * (1 - P t)‖ ≤ γ := fun t ↦ by
    have e : P t * A t * (1 - P t) = star ((1 - P t) * A t * P t) := by
      rw [Matrix.star_mul, Matrix.star_mul, hPs, hAs, star_sub, star_one, hPs, Matrix.mul_assoc]
    rw [e, norm_star_eq]; exact hΓ t
  have hPih : ∀ t, star (Pi t) = Pi t := fun t ↦ (hPis t).1
  have hPii : ∀ t, Pi t * Pi t = Pi t := fun t ↦ (hPis t).2.1
  have hcomm : ∀ t, A t * Pi t = Pi t * A t := fun t ↦ (hPis t).2.2.2.2
  -- the off-diagonal Sylvester bound, uniformly in `t`
  have hsyl : ∀ t Z, (1 - Pi t) * Z * Pi t = Z → ‖Z‖ ≤ κ * ‖A t * Z - Z * A t‖ / g := by
    intro t Z hZ
    obtain ⟨hPid, hric, -⟩ := hstr t
    have hXn := (hXs t).2.1
    have h2X : 2 * γ * ‖X t‖ ≤ 4 * γ ^ 2 / δ := by
      calc 2 * γ * ‖X t‖ ≤ 2 * γ * (2 * γ / δ) := mul_le_mul_of_nonneg_left hXn (by linarith)
        _ = 4 * γ ^ 2 / δ := by ring
    have hgt : g ≤ δ - 2 * γ * ‖X t‖ := by linarith
    have hκX : 1 + ‖X t‖ ^ 2 ≤ κ := by
      have := pow_le_pow_left₀ (norm_nonneg _) hXn 2; linarith
    rw [hPid] at hZ
    exact (offdiag_sylv (m t) (hPs t) (hPP t) (hXs t).1 hric (hB t) (hC t) (hΓ t) (hΓ' t)
      (hg.trans_le hgt) hZ).trans
      (div_le_div₀ (mul_nonneg hκ0 (norm_nonneg _)) (mul_le_mul_of_nonneg_right hκX (norm_nonneg _)) hg hgt)
  -- derivatives
  have hA1 : ∀ t, HasDerivAt A (deriv A t) t := fun t ↦ ((hA.differentiable (by norm_num)) t).hasDerivAt
  have hAd : ContDiff ℝ 1 (deriv A) := hA.deriv'
  have hA2 : ∀ t, HasDerivAt (deriv A) (deriv (deriv A) t) t := fun t ↦
    ((hAd.differentiable (by norm_num)) t).hasDerivAt
  have hPi1 : ∀ t, HasDerivAt Pi (deriv Pi t) t := fun t ↦ ((hPi.differentiable (by norm_num)) t).hasDerivAt
  have hPd1 : ContDiff ℝ 1 (deriv Pi) := hPi.deriv'
  have hPi2 : ∀ t, HasDerivAt (deriv Pi) (deriv (deriv Pi) t) t := fun t ↦
    ((hPd1.differentiable (by norm_num)) t).hasDerivAt
  have hY1 : ∀ t, HasDerivAt Y (deriv Y t) t := fun t ↦ ((hY.differentiable (by norm_num)) t).hasDerivAt
  have hd1 : ∀ t, deriv A t * Pi t + A t * deriv Pi t - (deriv Pi t * A t + Pi t * deriv A t) = 0 := fun t ↦
    deriv_zero_of_const (f := fun s ↦ A s * Pi s - Pi s * A s) (fun s ↦ sub_eq_zero.mpr (hcomm s))
      (((hA1 t).mul (hPi1 t)).sub ((hPi1 t).mul (hA1 t)))
  have hd2 : ∀ t, deriv (deriv A) t * Pi t + deriv A t * deriv Pi t +
      (deriv A t * deriv Pi t + A t * deriv (deriv Pi) t) -
      (deriv (deriv Pi) t * A t + deriv Pi t * deriv A t + (deriv Pi t * deriv A t + Pi t * deriv (deriv A) t)) =
        0 := fun t ↦
    deriv_zero_of_const
      (f := fun s ↦ deriv A s * Pi s + A s * deriv Pi s - (deriv Pi s * A s + Pi s * deriv A s)) hd1
      ((((hA2 t).mul (hPi1 t)).add ((hA1 t).mul (hPi2 t))).sub
        (((hPi2 t).mul (hA1 t)).add ((hPi1 t).mul (hA2 t))))
  have hYd : ∀ t, deriv A t * Y t + A t * deriv Y t - (deriv Y t * A t + Y t * deriv A t) -
      I • (deriv (deriv Pi) t * Pi t + deriv Pi t * deriv Pi t -
        (deriv Pi t * deriv Pi t + Pi t * deriv (deriv Pi) t)) = 0 := fun t ↦
    deriv_zero_of_const
      (f := fun s ↦ A s * Y s - Y s * A s - I • (deriv Pi s * Pi s - Pi s * deriv Pi s))
      (fun s ↦ sub_eq_zero.mpr (hstr s).2.2.1)
      ((((hA1 t).mul (hY1 t)).sub ((hY1 t).mul (hA1 t))).sub
        ((((hPi2 t).mul (hPi1 t)).sub ((hPi1 t).mul (hPi2 t))).fun_const_smul I))
  have hYdR : ∀ t, (deriv Pi t * Y t + Pi t * deriv Y t) * Pi t + Pi t * Y t * deriv Pi t = 0 := fun t ↦
    deriv_zero_of_const (f := fun s ↦ Pi s * Y s * Pi s) (fun s ↦ (hstr s).2.2.2.2.1)
      (((hPi1 t).mul (hY1 t)).mul (hPi1 t))
  have hQ1 : ∀ t, HasDerivAt (fun s ↦ 1 - Pi s) (0 - deriv Pi t) t := fun t ↦
    (hasDerivAt_const t 1).sub (hPi1 t)
  have hYdQ : ∀ t, ((0 - deriv Pi t) * Y t + (1 - Pi t) * deriv Y t) * (1 - Pi t) +
      (1 - Pi t) * Y t * (0 - deriv Pi t) = 0 := fun t ↦
    deriv_zero_of_const (f := fun s ↦ (1 - Pi s) * Y s * (1 - Pi s)) (fun s ↦ (hstr s).2.2.2.2.2)
      (((hQ1 t).mul (hY1 t)).mul (hQ1 t))
  have hYds : ∀ t, star (deriv Y t) = -deriv Y t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ star (Y s)) (star (deriv Y t)) t := (hY1 t).star
    have h2 : HasDerivAt (fun s ↦ star (Y s)) (-deriv Y t) t := by
      rw [show (fun s ↦ star (Y s)) = fun s ↦ -Y s from funext fun s ↦ (hstr s).2.2.2.1]
      exact (hY1 t).neg
    exact h1.unique h2
  -- the rates
  have hrate : ∀ t, ‖deriv Pi t‖ ≤ κ * ‖deriv A t‖ / g ∧ ‖Y t‖ ≤ κ * ‖deriv Pi t‖ / g ∧
      ‖deriv Y t + Y t * (deriv Pi t * Pi t - Pi t * deriv Pi t)‖ ≤
        κ * (κ * (‖deriv (deriv A) t‖ + 4 * ‖deriv A t‖ * ‖deriv Pi t‖) / g + 2 * ‖deriv A t‖ * ‖Y t‖) / g +
          ‖deriv Pi t‖ * ‖Y t‖ := fun t ↦ by
    obtain ⟨hPds, hPd, hPd0⟩ := proj_deriv hPi hPih hPii t
    exact rates_alg hκ0 hg (hPih t) (hPii t) rfl (hcomm t) hPds hPd hPd0 (hd1 t) (hd2 t) (hstr t).2.2.1 (hYd t)
      (hstr t).2.2.2.1 (hYds t) (hstr t).2.2.2.2.1 (hstr t).2.2.2.2.2 (hYdR t) (hYdQ t) (hsyl t)
  have hnum : ∀ t, ‖Y t‖ ≤ κ ^ 2 * ‖deriv A t‖ / g ^ 2 ∧
      ‖deriv Y t + Y t * (deriv Pi t * Pi t - Pi t * deriv Pi t)‖ ≤
        κ ^ 2 * ‖deriv (deriv A) t‖ / g ^ 2 + 7 * κ ^ 3 * ‖deriv A t‖ ^ 2 / g ^ 3 := fun t ↦
    rates_num hκ0 hg (norm_nonneg _) (norm_nonneg _) (hrate t).1 (hrate t).2.1 (hrate t).2.2
  -- integrate
  have hKc : Continuous fun t ↦ ‖deriv Y t + Y t * (deriv Pi t * Pi t - Pi t * deriv Pi t)‖ := by
    have h1 := hY.continuous_deriv le_rfl
    have h2 := hPi.continuous_deriv (by norm_num)
    have h3 := hY.continuous
    have h4 := hPi.continuous
    exact (h1.add (h3.mul ((h2.mul h4).sub (h4.mul h2)))).norm
  have hRc : Continuous fun t ↦ κ ^ 2 * ‖deriv (deriv A) t‖ / g ^ 2 + 7 * κ ^ 3 * ‖deriv A t‖ ^ 2 / g ^ 3 := by
    have h1 := hAd.continuous_deriv le_rfl
    have h2 := hA.continuous_deriv (by norm_num)
    fun_prop
  refine ⟨X, Pi, UK, hXs, hPi, fun t ↦ ⟨hPih t, hPii t, (hPis t).2.2.1, (hPis t).2.2.2.1, hcomm t, (hrate t).1⟩,
    hUK, hint, fun v hv ↦ (hcmp v hv).trans (div_le_div_of_nonneg_right ?_ hT.le)⟩
  have hI := intervalIntegral.integral_mono_on hab (hKc.intervalIntegrable (μ := volume) a b)
    (hRc.intervalIntegrable (μ := volume) a b)
    fun t _ ↦ (hnum t).2
  have hend : ‖Y a‖ + ‖Y b‖ ≤ κ ^ 2 * (‖deriv A a‖ + ‖deriv A b‖) / g ^ 2 := by
    calc ‖Y a‖ + ‖Y b‖ ≤ κ ^ 2 * ‖deriv A a‖ / g ^ 2 + κ ^ 2 * ‖deriv A b‖ / g ^ 2 :=
          add_le_add (hnum a).1 (hnum b).1
      _ = _ := by ring
  linarith

/-- **Leakage out of the cluster.** For `v ∈ ran P(a)` a unit vector, under the hypotheses of
`cluster_adiabatic_explicit`, `‖(1 − P(b)) U(b) v‖ ≤ 4γ/δ + (κ² (‖Ȧ(a)‖ + ‖Ȧ(b)‖)/g² + ∫ (κ² ‖Ä‖/g² +
7 κ³ ‖Ȧ‖²/g³)) / T`. No term grows with `T`. -/
theorem cluster_leak_explicit {A P : ℝ → 𝕄} (hA : ContDiff ℝ 2 A) (hP : ContDiff ℝ 2 P)
    (hAh : ∀ t, (A t).IsHermitian) (hPh : ∀ t, (P t).IsHermitian) (hPP : ∀ t, P t * P t = P t)
    (m : ℝ → ℂ) {w δ γ : ℝ} (hγδ : 2 * γ < δ) (hB : ∀ t, ‖P t * (A t - m t • 1) * P t‖ ≤ w)
    (hC : ∀ t u, (1 - P t) *ᵥ u = u →
      (w + δ) * en u ≤ en (((1 - P t) * (A t - m t • 1) * (1 - P t)) *ᵥ u))
    (hΓ : ∀ t, ‖(1 - P t) * A t * P t‖ ≤ γ) {κ g : ℝ} (hκ : 1 + (2 * γ / δ) ^ 2 ≤ κ) (hg : 0 < g)
    (hgδ : g ≤ δ - 4 * γ ^ 2 / δ) {a b T : ℝ} (hab : a ≤ b) (hT : 0 < T) {U : ℝ → 𝕄}
    (hU : IsEvolution (fun t ↦ (T : ℂ) • A t) U a b) {v : Fin d → ℂ} (hv : star v ⬝ᵥ v = 1)
    (hPv : P a *ᵥ v = v) :
    en ((1 - P b) *ᵥ (U b *ᵥ v)) ≤ 4 * γ / δ +
      (κ ^ 2 * (‖deriv A a‖ + ‖deriv A b‖) / g ^ 2 +
        ∫ t in a..b, (κ ^ 2 * ‖deriv (deriv A) t‖ / g ^ 2 + 7 * κ ^ 3 * ‖deriv A t‖ ^ 2 / g ^ 3)) / T := by
  obtain ⟨X, Pi, UK, hXs, -, hPis, hUK, hint, hcmp⟩ :=
    cluster_adiabatic_explicit hA hP hAh hPh hPP m hγδ hB hC hΓ hκ hg hgδ hab hT hU
  have hv1 := en_unit hv
  have hQbH : (1 - P b).IsHermitian := Matrix.isHermitian_one.sub (hPh b)
  have hQbn : ‖1 - P b‖ ≤ 1 := norm_proj_le hQbH (one_sub_idem (hPP b))
  have hPan : ‖P a‖ ≤ 1 := norm_proj_le (hPh a) (hPP a)
  have hUKu : star (UK b) * UK b = 1 := hUK.2.2.1 b ⟨hab, le_rfl⟩
  have hUKn : ‖UK b‖ ≤ 1 := norm_le_of_en zero_le_one fun x ↦ by rw [en_unitary hUKu, one_mul]
  have hPibn : ‖Pi b‖ ≤ 1 := norm_proj_le (herm_of_star (hPis b).1) (hPis b).2.1
  have hPia : (1 - Pi a).IsHermitian := Matrix.isHermitian_one.sub (herm_of_star (hPis a).1)
  have hQan : ‖1 - Pi a‖ ≤ 1 := norm_proj_le hPia (one_sub_idem (hPis a).2.1)
  -- `(1 − P) Π = X Π` and `(1 − Π) P = −(1 − Π) X`
  have hQPi : (1 - P b) * Pi b = X b * Pi b := by
    have hQX := (graph_blk (hPP b) (hXs b).1).1
    calc (1 - P b) * Pi b = (1 - P b) * ((P b + X b) * Pi b) := by rw [(hPis b).2.2.2.1]
      _ = ((1 - P b) * (P b + X b)) * Pi b := by rw [Matrix.mul_assoc]
      _ = X b * Pi b := by
          rw [Matrix.mul_add, hQX, Matrix.sub_mul, Matrix.one_mul, hPP b, sub_self, zero_add]
  have hPa : (1 - Pi a) * P a = -((1 - Pi a) * X a) := by
    have h0 : (1 - Pi a) * (P a + X a) = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, (hPis a).2.2.1, sub_self]
    rw [eq_neg_iff_add_eq_zero, ← Matrix.mul_add, h0]
  have hM : (1 - P b) * UK b * P a = X b * Pi b * UK b * P a + (1 - P b) * UK b * ((1 - Pi a) * P a) := by
    calc (1 - P b) * UK b * P a = (1 - P b) * (UK b * Pi a) * P a + (1 - P b) * UK b * ((1 - Pi a) * P a) := by
          noncomm_ring
      _ = ((1 - P b) * Pi b) * UK b * P a + (1 - P b) * UK b * ((1 - Pi a) * P a) := by rw [hint]; noncomm_ring
      _ = _ := by rw [hQPi]
  have hMn : ‖(1 - P b) * UK b * P a‖ ≤ ‖X b‖ + ‖X a‖ := by
    rw [hM]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · calc _ ≤ ‖X b‖ * ‖Pi b‖ * ‖UK b‖ * ‖P a‖ := norm_mul4_le _ _ _ _
        _ ≤ ‖X b‖ * 1 * 1 * 1 := by gcongr
        _ = _ := by ring
    · calc _ ≤ ‖(1 - P b) * UK b‖ * ‖(1 - Pi a) * P a‖ := norm_mul_le _ _
        _ ≤ (1 * 1) * (1 * ‖X a‖) := by
            gcongr
            · exact (norm_mul_le _ _).trans (mul_le_mul hQbn hUKn (norm_nonneg _) zero_le_one)
            · rw [hPa, norm_neg]
              exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hQan (norm_nonneg _))
        _ = _ := by ring
  have e1 : (1 - P b) *ᵥ (U b *ᵥ v) = (1 - P b) *ᵥ (U b *ᵥ v - UK b *ᵥ v) + (1 - P b) *ᵥ (UK b *ᵥ v) := by
    rw [← Matrix.mulVec_add, sub_add_cancel]
  have e2 : (1 - P b) *ᵥ (UK b *ᵥ v) = ((1 - P b) * UK b * P a) *ᵥ v := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPv]
  have h1 : en ((1 - P b) *ᵥ (U b *ᵥ v - UK b *ᵥ v)) ≤ en (U b *ᵥ v - UK b *ᵥ v) :=
    en_proj_le hQbH (one_sub_idem (hPP b)) _
  have h2 : en ((1 - P b) *ᵥ (UK b *ᵥ v)) ≤ ‖X b‖ + ‖X a‖ := by
    rw [e2]
    have := en_mulVec_le ((1 - P b) * UK b * P a) v
    rw [hv1, mul_one] at this
    exact this.trans hMn
  have hX : ‖X b‖ + ‖X a‖ ≤ 4 * γ / δ := by
    have := (hXs a).2.1; have := (hXs b).2.1
    calc ‖X b‖ + ‖X a‖ ≤ 2 * γ / δ + 2 * γ / δ := by linarith
      _ = 4 * γ / δ := by ring
  rw [e1]
  refine (en_add_le _ _).trans ?_
  have := hcmp v hv
  linarith

end Killing
