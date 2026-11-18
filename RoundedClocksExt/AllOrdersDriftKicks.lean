/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDriftAverage

/-!
# The kicks of the proof of Theorem `thm:drift` (item (11))

The tuned clock is the untuned one with a unitary kick `1 + k_l` to the left of each factor `E_l`
(samples.tex, Section 4: since `χ H_φ` commutes with `H_φ`, `e^{−i(1 + T^{-2}χ)H_φ} = (1 + k_l) e^{−iH_φ}`).
`norm_orderedProd_kick_sub_le` is the telescoping step with its quadratic error:
`‖Π_l (1 + k_l) E_l − Π_l E_l − Σ_l (Π_{j>l} E_j) k_l (Π_{j≤l} E_j)‖ ≤ (Σ_l ‖k_l‖)²` for contractions
(the sum is `kickSum`, defined by recursion on the number of factors like `orderedProd`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator
open Matrix Complex Set
open UnitaryProducts UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `Σ_l (Π_{j>l} E_j) k_l (Π_{j≤l} E_j)`, later factors on the left. -/
def kickSum : (n : ℕ) → (Fin n → 𝕄) → (Fin n → 𝕄) → 𝕄
  | 0, _, _ => 0
  | n + 1, E, k => E (Fin.last n) * kickSum n (fun j ↦ E j.castSucc) (fun j ↦ k j.castSucc) +
      k (Fin.last n) * orderedProd (n + 1) E

/-- **The kicks, to first order.** For contractions `E_l` and `(1 + k_l) E_l` with `‖k_l‖ ≤ κ_l`,
`‖Π (1 + k_l) E_l − Π E_l − Σ_l (Π_{j>l} E_j) k_l (Π_{j≤l} E_j)‖ ≤ (Σ κ_l)²`. -/
theorem norm_orderedProd_kick_sub_le : ∀ (n : ℕ) (E k : Fin n → 𝕄) (κ : Fin n → ℝ),
    (∀ j, ‖E j‖ ≤ 1) → (∀ j, ‖(1 + k j) * E j‖ ≤ 1) → (∀ j, ‖k j‖ ≤ κ j) →
    ‖orderedProd n (fun j ↦ (1 + k j) * E j) - orderedProd n E - kickSum n E k‖ ≤ (∑ j, κ j) ^ 2
  | 0, E, k, κ, _, _, _ => by simp [orderedProd, kickSum]
  | n + 1, E, k, κ, hE, hKE, hk => by
    have ih := norm_orderedProd_kick_sub_le n (fun j ↦ E j.castSucc) (fun j ↦ k j.castSucc)
      (fun j ↦ κ j.castSucc) (fun j ↦ hE _) (fun j ↦ hKE _) (fun j ↦ hk _)
    set P := orderedProd n (fun j ↦ (1 + k j.castSucc) * E j.castSucc) with hPdef
    set Q := orderedProd n (fun j ↦ E j.castSucc) with hQdef
    set F := kickSum n (fun j ↦ E j.castSucc) (fun j ↦ k j.castSucc) with hFdef
    have hκ0 : ∀ j, 0 ≤ κ j := fun j ↦ (norm_nonneg _).trans (hk j)
    have hdiff : ∀ j, ‖(1 + k j) * E j - E j‖ ≤ κ j := fun j ↦ by
      rw [add_mul, one_mul, add_sub_cancel_left]
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hE j)).trans (hk j))
    have hPQ : ‖P - Q‖ ≤ ∑ j : Fin n, κ j.castSucc :=
      (norm_orderedProd_sub_le norm_one_le' n (fun j ↦ (1 + k j.castSucc) * E j.castSucc)
        (fun j ↦ E j.castSucc) (fun j ↦ hKE _) (fun j ↦ hE _)).1.trans
        (Finset.sum_le_sum fun j _ ↦ hdiff _)
    have hP : orderedProd (n + 1) (fun j ↦ (1 + k j) * E j) = (1 + k (Fin.last n)) * E (Fin.last n) * P := rfl
    have hQ : orderedProd (n + 1) E = E (Fin.last n) * Q := rfl
    have hF : kickSum (n + 1) E k = E (Fin.last n) * F + k (Fin.last n) * orderedProd (n + 1) E := rfl
    have key : (1 + k (Fin.last n)) * E (Fin.last n) * P - E (Fin.last n) * Q -
        (E (Fin.last n) * F + k (Fin.last n) * (E (Fin.last n) * Q)) =
        E (Fin.last n) * (P - Q - F) + k (Fin.last n) * E (Fin.last n) * (P - Q) := by
      noncomm_ring
    rw [hF, hP, hQ, key, Fin.sum_univ_castSucc]
    have e1 : ‖E (Fin.last n) * (P - Q - F)‖ ≤ ‖P - Q - F‖ :=
      (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hE _))
    have e2 : ‖k (Fin.last n) * E (Fin.last n) * (P - Q)‖ ≤ κ (Fin.last n) * ∑ j : Fin n, κ j.castSucc :=
      (norm_mul_le _ _).trans (mul_le_mul (((norm_mul_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (hE _))).trans (hk _)) hPQ (norm_nonneg _) (hκ0 _))
    have hs0 : 0 ≤ ∑ j : Fin n, κ j.castSucc := Finset.sum_nonneg fun j _ ↦ hκ0 _
    calc _ ≤ ‖E (Fin.last n) * (P - Q - F)‖ + ‖k (Fin.last n) * E (Fin.last n) * (P - Q)‖ := norm_add_le _ _
      _ ≤ (∑ j : Fin n, κ j.castSucc) ^ 2 + κ (Fin.last n) * ∑ j : Fin n, κ j.castSucc :=
          add_le_add (e1.trans ih) e2
      _ ≤ (∑ j : Fin n, κ j.castSucc + κ (Fin.last n)) ^ 2 := by nlinarith [hκ0 (Fin.last n)]

/-- `‖e^{-itG} − 1‖ ≤ t ‖G‖` for Hermitian `G`, `t ≥ 0`. -/
theorem norm_evol_sub_one_le_mul {G : 𝕄} (hG : G.IsHermitian) {t : ℝ} (ht : 0 ≤ t) :
    ‖evol G t - 1‖ ≤ t * ‖G‖ := by
  have hd : ∀ u ∈ Icc (0 : ℝ) t, HasDerivWithinAt (evol G) ((-I • G) * evol G u) (Icc 0 t) u :=
    fun u _ ↦ (hasDerivAt_evol G u).hasDerivWithinAt
  have hb : ∀ u ∈ Icc (0 : ℝ) t, ‖(-I • G) * evol G u‖ ≤ ‖G‖ := fun u _ ↦ by
    refine (norm_mul_le _ _).trans ?_
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_evol_le hG u)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc 0 t)
    (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  rw [evol_zero, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht, mul_comm] at h
  exact h

/-- `‖e^{-iG} − 1 + iG‖ ≤ ‖G‖²` for Hermitian `G`. -/
theorem norm_evol_one_sub_one_add_le {G : 𝕄} (hG : G.IsHermitian) :
    ‖evol G 1 - 1 + I • G‖ ≤ ‖G‖ ^ 2 := by
  set f : ℝ → 𝕄 := fun u ↦ evol G u + u • (I • G) with hf
  have hd : ∀ u ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt f ((-I • G) * evol G u + (1 : ℝ) • (I • G)) (Icc 0 1) u :=
    fun u _ ↦ ((hasDerivAt_evol G u).add ((hasDerivAt_id u).smul_const (I • G))).hasDerivWithinAt
  have hb : ∀ u ∈ Icc (0 : ℝ) 1, ‖(-I • G) * evol G u + (1 : ℝ) • (I • G)‖ ≤ ‖G‖ ^ 2 := fun u hu ↦ by
    have e : (-I • G) * evol G u + (1 : ℝ) • (I • G) = (-I • G) * (evol G u - 1) := by
      rw [one_smul, Matrix.mul_sub, Matrix.mul_one, sub_eq_add_neg, neg_smul, neg_neg]
    rw [e]
    calc ‖(-I • G) * (evol G u - 1)‖ ≤ ‖G‖ * (u * ‖G‖) := by
          refine (norm_mul_le _ _).trans
            (mul_le_mul ?_ (norm_evol_sub_one_le_mul hG hu.1) (norm_nonneg _) (norm_nonneg _))
          rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
      _ ≤ ‖G‖ ^ 2 := by nlinarith [norm_nonneg G, hu.2]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc 0 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have h1 : f 1 - f 0 = evol G 1 - 1 + I • G := by
    simp only [hf, evol_zero, one_smul, zero_smul, add_zero]; abel
  rw [h1, sub_zero, norm_one, mul_one] at h
  exact h

/-- **The kick of one tuned factor.** `e^{-i(1 + δ)G} = (1 + k) e^{-iG}` with `k = e^{-iδG} − 1`,
`‖k + iδG‖ ≤ δ² ‖G‖²` and `‖k‖ ≤ |δ| ‖G‖`, for Hermitian `G`. -/
theorem evol_kick {G : 𝕄} (hG : G.IsHermitian) (δ : ℝ) :
    evol ((((1 + δ : ℝ)) : ℂ) • G) 1 = (1 + (evol G δ - 1)) * evol G 1 ∧
      ‖evol G δ - 1 + (((δ : ℝ) : ℂ) * I) • G‖ ≤ δ ^ 2 * ‖G‖ ^ 2 ∧ ‖evol G δ - 1‖ ≤ |δ| * ‖G‖ := by
  have hZ : (δ • G).IsHermitian := by rw [IsHermitian, conjTranspose_smul, hG.eq]; simp
  have hev : evol G δ = evol (δ • G) 1 := by rw [evol_real_smul, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [Complex.coe_smul, evol_real_smul, mul_one, add_comm 1 δ, evol_add]
    congr 1; abel
  · have e : (((δ : ℝ) : ℂ) * I) • G = I • (δ • G) := by rw [mul_comm, SemigroupAction.mul_smul, Complex.coe_smul]
    rw [hev, e]
    refine (norm_evol_one_sub_one_add_le hZ).trans (le_of_eq ?_)
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  · rw [hev]
    have := norm_evol_sub_one_le_mul hZ zero_le_one
    rwa [one_mul, norm_smul, Real.norm_eq_abs] at this

theorem kickSum_sub : ∀ (n : ℕ) (E k k' : Fin n → 𝕄),
    kickSum n E k - kickSum n E k' = kickSum n E (k - k')
  | 0, _, _, _ => by simp [kickSum]
  | n + 1, E, k, k' => by
    have ih := kickSum_sub n (fun j ↦ E j.castSucc) (fun j ↦ k j.castSucc) (fun j ↦ k' j.castSucc)
    have h1 : kickSum (n + 1) E k = E (Fin.last n) * kickSum n (fun j ↦ E j.castSucc) (fun j ↦ k j.castSucc) +
      k (Fin.last n) * orderedProd (n + 1) E := rfl
    have h2 : kickSum (n + 1) E k' = E (Fin.last n) * kickSum n (fun j ↦ E j.castSucc) (fun j ↦ k' j.castSucc) +
      k' (Fin.last n) * orderedProd (n + 1) E := rfl
    have h3 : kickSum (n + 1) E (k - k') = E (Fin.last n) * kickSum n (fun j ↦ E j.castSucc)
      ((fun j ↦ k j.castSucc) - (fun j ↦ k' j.castSucc)) +
      (k (Fin.last n) - k' (Fin.last n)) * orderedProd (n + 1) E := rfl
    rw [h1, h2, h3, ← ih]
    noncomm_ring

theorem norm_kickSum_le : ∀ (n : ℕ) (E k : Fin n → 𝕄), (∀ j, ‖E j‖ ≤ 1) → ‖kickSum n E k‖ ≤ ∑ j, ‖k j‖
  | 0, _, _, _ => by simp [kickSum]
  | n + 1, E, k, hE => by
    have ih := norm_kickSum_le n (fun j ↦ E j.castSucc) (fun j ↦ k j.castSucc) (fun j ↦ hE _)
    have hP : ‖orderedProd (n + 1) E‖ ≤ 1 := (norm_orderedProd_sub_le norm_one_le' (n + 1) E E hE hE).2.1
    have h1 : kickSum (n + 1) E k = E (Fin.last n) * kickSum n (fun j ↦ E j.castSucc) (fun j ↦ k j.castSucc) +
      k (Fin.last n) * orderedProd (n + 1) E := rfl
    rw [h1, Fin.sum_univ_castSucc]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hE _)).trans ih))
      ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hP)))

/-- The tick times `(j + 1)/T` of the clock. -/
def tickTime (T : ℕ) (j : ℕ) : ℝ := (((j + 1 : ℕ) : ℝ) / T)

theorem tickTime_mem {T j : ℕ} (hj : j < T - 1) : tickTime T j ∈ Icc (0 : ℝ) 1 := by
  have hT : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  refine ⟨div_nonneg (Nat.cast_nonneg _) hT.le, (div_le_one hT).mpr ?_⟩
  exact_mod_cast (show j + 1 ≤ T by omega)

/-- The tuned clock as the untuned factors `e^{-iH_φ}` with the kicks `e^{-iT^{-2}χH_φ}` on their left. -/
theorem tunedClock_eq_kick {H : ℝ → 𝕄} (hH : ∀ s, (H s).IsHermitian) (φ χ : ℝ → ℝ) (T : ℕ) :
    tunedClock H φ χ T = orderedProd (T - 1) (fun j ↦
      (1 + (evol (Hphi H φ (tickTime T j)) (χ (tickTime T j) / (T : ℝ) ^ 2) - 1)) *
        evol (Hphi H φ (tickTime T j)) 1) := by
  unfold tunedClock
  congr 1
  funext j
  exact (evol_kick (isHermitian_Hphi hH φ _) _).1

theorem tunedClock_zero_eq {H : ℝ → 𝕄} (hH : ∀ s, (H s).IsHermitian) (φ : ℝ → ℝ) (T : ℕ) :
    tunedClock H φ (fun _ ↦ 0) T = orderedProd (T - 1) (fun j ↦ evol (Hphi H φ (tickTime T j)) 1) := by
  rw [tunedClock_eq_kick hH]
  simp only [zero_div, evol_zero, sub_self, add_zero, one_mul]

/-- **The kicks of the proof of Theorem `thm:drift`.** If `|χ| ‖H_φ‖ ≤ B` on `[0, 1]`, the tuned clock is the untuned
one plus the first-order kick sum `Σ_l (Π_{j>l} E_j)(−iT^{-2}χ H_φ)(t_l)(Π_{j≤l} E_j)`, up to `B²/T² + B²/T³`. -/
theorem norm_tunedClock_sub_kickSum_le {H : ℝ → 𝕄} (hH : ∀ s, (H s).IsHermitian) (φ χ : ℝ → ℝ) {B : ℝ}
    (hB : ∀ s ∈ Icc (0 : ℝ) 1, |χ s| * ‖Hphi H φ s‖ ≤ B) (T : ℕ) (hT : 1 ≤ T) :
    ‖tunedClock H φ χ T - tunedClock H φ (fun _ ↦ 0) T -
        kickSum (T - 1) (fun j ↦ evol (Hphi H φ (tickTime T j)) 1)
          (fun j ↦ (-(((χ (tickTime T j) / (T : ℝ) ^ 2 : ℝ) : ℂ) * I)) • Hphi H φ (tickTime T j))‖ ≤
      B ^ 2 / (T : ℝ) ^ 2 + B ^ 2 / (T : ℝ) ^ 3 := by
  set G : Fin (T - 1) → 𝕄 := fun j ↦ Hphi H φ (tickTime T j) with hG
  set δ : Fin (T - 1) → ℝ := fun j ↦ χ (tickTime T j) / (T : ℝ) ^ 2 with hδ
  set E : Fin (T - 1) → 𝕄 := fun j ↦ evol (G j) 1 with hE
  set k : Fin (T - 1) → 𝕄 := fun j ↦ evol (G j) (δ j) - 1 with hk
  set k' : Fin (T - 1) → 𝕄 := fun j ↦ (-(((δ j : ℝ) : ℂ) * I)) • G j with hk'
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hGh : ∀ j, (G j).IsHermitian := fun j ↦ isHermitian_Hphi hH φ _
  have hB0 : 0 ≤ B := (mul_nonneg (abs_nonneg _) (norm_nonneg _)).trans (hB 0 (left_mem_Icc.mpr zero_le_one))
  have hbd : ∀ j : Fin (T - 1), |δ j| * ‖G j‖ ≤ B / (T : ℝ) ^ 2 := fun j ↦ by
    have := hB _ (tickTime_mem j.2)
    rw [hδ, abs_div, abs_of_pos (pow_pos hTpos 2), div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right this (pow_pos hTpos 2).le
  have hEn : ∀ j, ‖E j‖ ≤ 1 := fun j ↦ norm_evol_le (hGh j) 1
  have hKEn : ∀ j, ‖(1 + k j) * E j‖ ≤ 1 := fun j ↦ by
    rw [hk, show (1 : 𝕄) + (evol (G j) (δ j) - 1) = evol (G j) (δ j) by abel]
    exact (norm_mul_le _ _).trans (mul_le_one₀ (norm_evol_le (hGh j) _) (norm_nonneg _) (hEn j))
  have hkn : ∀ j, ‖k j‖ ≤ B / (T : ℝ) ^ 2 := fun j ↦ (evol_kick (hGh j) (δ j)).2.2.trans (hbd j)
  have hkk : ∀ j, ‖(k - k') j‖ ≤ (B / (T : ℝ) ^ 2) ^ 2 := fun j ↦ by
    have h := (evol_kick (hGh j) (δ j)).2.1
    have e : (k - k') j = evol (G j) (δ j) - 1 + (((δ j : ℝ) : ℂ) * I) • G j := by
      simp only [Pi.sub_apply, hk, hk', neg_smul, sub_neg_eq_add]
    rw [e]
    refine h.trans ?_
    rw [← sq_abs (δ j), ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (hbd j) 2
  have hV : tunedClock H φ χ T = orderedProd (T - 1) (fun j ↦ (1 + k j) * E j) := tunedClock_eq_kick hH φ χ T
  have hV0 : tunedClock H φ (fun _ ↦ 0) T = orderedProd (T - 1) E := tunedClock_zero_eq hH φ T
  have h1 := norm_orderedProd_kick_sub_le (T - 1) E k (fun _ ↦ B / (T : ℝ) ^ 2) hEn hKEn hkn
  have h2 : ‖kickSum (T - 1) E k - kickSum (T - 1) E k'‖ ≤ ∑ _j : Fin (T - 1), (B / (T : ℝ) ^ 2) ^ 2 := by
    rw [kickSum_sub]
    exact (norm_kickSum_le _ _ _ hEn).trans (Finset.sum_le_sum fun j _ ↦ hkk j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1 h2
  have hT1 : ((T - 1 : ℕ) : ℝ) ≤ T := by exact_mod_cast Nat.sub_le T 1
  have hT1' : (0 : ℝ) ≤ ((T - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have b1 : (((T - 1 : ℕ) : ℝ) * (B / (T : ℝ) ^ 2)) ^ 2 ≤ B ^ 2 / (T : ℝ) ^ 2 := by
    have : ((T - 1 : ℕ) : ℝ) * (B / (T : ℝ) ^ 2) ≤ B / T := by
      rw [show B / (T : ℝ) = T * (B / (T : ℝ) ^ 2) by field_simp]
      exact mul_le_mul_of_nonneg_right hT1 (div_nonneg hB0 (pow_pos hTpos 2).le)
    calc _ ≤ (B / T) ^ 2 := pow_le_pow_left₀ (mul_nonneg hT1' (div_nonneg hB0 (pow_pos hTpos 2).le)) this 2
      _ = B ^ 2 / (T : ℝ) ^ 2 := by rw [div_pow]
  have b2 : ((T - 1 : ℕ) : ℝ) * (B / (T : ℝ) ^ 2) ^ 2 ≤ B ^ 2 / (T : ℝ) ^ 3 := by
    calc _ ≤ (T : ℝ) * (B / (T : ℝ) ^ 2) ^ 2 := mul_le_mul_of_nonneg_right hT1 (sq_nonneg _)
      _ = B ^ 2 / (T : ℝ) ^ 3 := by field_simp
  rw [hV, hV0]
  calc _ = ‖(orderedProd (T - 1) (fun j ↦ (1 + k j) * E j) - orderedProd (T - 1) E - kickSum (T - 1) E k) +
        (kickSum (T - 1) E k - kickSum (T - 1) E k')‖ := by congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (h1.trans b1) (h2.trans b2))

end RoundedClocksExt
