/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersApproxInverseEnds
public import RoundedClocksExt.AllOrdersDimFree
public import RoundedClocksExt.AllOrdersMajorant

/-!
# The unchanged rounded clock of the approximate inverse at order one (target H5)

Target H5 asks for `‖V[H^{(T)}] − U_G(T)‖ ≤ C/T^K` for the unchanged rounded clock of
`H^{(T)} = G − Σ_{n ≤ K} T^{-n} Ψₙ`. It is proved for flat ends (`approx_inverse_clock_flat`) and refuted
for `K = 2` without flat ends (`approx_inverse_clock_not_flat`). This file settles the remaining order:

* `approx_inverse_full_pred`: the sampled end cells need only `N = T^{K−1}` exponentials (not `T^K`),
  for `K ≥ 1`;
* `endCell_one`: with `N = 1` the end cell is the single half step `e^{−iG(a/T)/2}`;
* `approx_inverse_clock_one`: **for `K = 1` the literal unchanged clock holds for every non-aliased `G`,
  no flatness**: `‖e^{−iH^{(T)}(1)/2} ∏ e^{−iH^{(T)}(j/T)} e^{−iH^{(T)}(0)/2} − U_G(T)‖ ≤ C/T`.

So the literal H5 claim holds for `K ≤ 1` and fails from `K = 2` on (at nonflat ends).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff Nat
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

section ClockOne

/-- **Fewer end exponentials.** As `approx_inverse_full`, but each end cell is a product of `T^{K−1}`
sampled exponentials of `G` (`K ≥ 1`). -/
theorem approx_inverse_full_pred {G : ℝ → 𝕄} (hG : ContDiffOn ℝ ∞ G (Icc 0 1))
    (hGh : ∀ s ∈ Icc (0 : ℝ) 1, (G s).IsHermitian) (hna : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), NonAliased (hGh s hs))
    {K : ℕ} (hK : 1 ≤ K) :
    ∃ T₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, T₀ ≤ T → ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ G (t / T)) U 0 T →
      ‖endCell G T (T ^ (K - 1)) ((T : ℝ) - 1 / 2) *
          orderedProd (T - 1) (fun j ↦ evol (invFam G (psiInv G) K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) *
          endCell G T (T ^ (K - 1)) 0 - U T‖ ≤ C / T ^ K := by
  obtain ⟨T₀, C₁, hC₁, hint⟩ := approx_inverse hG hGh hna K
  obtain ⟨C₂, hC₂, hcell⟩ := endCell_le hG hGh
  refine ⟨max T₀ 2, C₁ + 2 * C₂, by positivity, fun T hT U hU ↦ ?_⟩
  have hT2 : 2 ≤ T := le_of_max_le_right hT
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT2
  have hTpos : (0 : ℝ) < T := by linarith
  have hN : 1 ≤ T ^ (K - 1) := Nat.one_le_pow _ _ (by omega)
  have hI := hint T (le_of_max_le_left hT) U hU
  obtain ⟨h0, hA0⟩ := hcell T hT2 (T ^ (K - 1)) hN 0 le_rfl (by linarith) U hU
  obtain ⟨h1, hA1⟩ := hcell T hT2 (T ^ (K - 1)) hN ((T : ℝ) - 1 / 2) (by linarith) (by linarith) U hU
  rw [zero_add, hU.2.1, star_one, mul_one] at h0
  rw [show (T : ℝ) - 1 / 2 + 1 / 2 = T by ring] at h1
  have hpow : C₂ / ((T : ℝ) * ((T ^ (K - 1) : ℕ) : ℝ)) = C₂ / T ^ K := by
    push_cast
    rw [← pow_succ', Nat.sub_add_cancel hK]
  rw [hpow] at h0 h1
  set X := orderedProd (T - 1) (fun j ↦ evol (invFam G (psiInv G) K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1)
  set A1 := endCell G T (T ^ (K - 1)) ((T : ℝ) - 1 / 2)
  set A0 := endCell G T (T ^ (K - 1)) 0
  set B1 := U T * star (U ((T : ℝ) - 1 / 2))
  set Y := U ((T : ℝ) - 1 / 2) * star (U (1 / 2))
  set B0 := U (1 / 2)
  have hb : (T : ℝ) - 1 / 2 ∈ Icc (0 : ℝ) T := ⟨by linarith, by linarith⟩
  have ha : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) T := ⟨by norm_num, by linarith⟩
  have hTT : (T : ℝ) ∈ Icc (0 : ℝ) T := ⟨hTpos.le, le_rfl⟩
  have hUT : U T = B1 * Y * B0 := by
    have e1 : star (U ((T : ℝ) - 1 / 2)) * U ((T : ℝ) - 1 / 2) = 1 := hU.2.2.1 _ hb
    have e2 : star (U (1 / 2)) * U (1 / 2) = 1 := hU.2.2.1 _ ha
    simp only [B1, Y, B0, mul_assoc]
    rw [e2, mul_one, e1, mul_one]
  have hn : ∀ t ∈ Icc (0 : ℝ) T, ‖U t‖ ≤ 1 := fun t ht ↦ norm_le_one_of_evolution hU ht
  have hns : ∀ t ∈ Icc (0 : ℝ) T, ‖star (U t)‖ ≤ 1 := fun t ht ↦ by rw [norm_star]; exact hn t ht
  have hY : ‖Y‖ ≤ 1 := (norm_mul_le _ _).trans (by
    have := mul_le_mul (hn _ hb) (hns _ ha) (norm_nonneg _) zero_le_one; linarith)
  have hB1 : ‖B1‖ ≤ 1 := (norm_mul_le _ _).trans (by
    have := mul_le_mul (hn _ hTT) (hns _ hb) (norm_nonneg _) zero_le_one; linarith)
  have e : A1 * X * A0 - U T = A1 * (X - Y) * A0 + (A1 - B1) * Y * A0 + B1 * Y * (A0 - B0) := by
    rw [hUT]; noncomm_ring
  rw [e]
  have k1 : ‖A1 * (X - Y) * A0‖ ≤ C₁ / T ^ K := by
    refine (norm_mul_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_
    have := mul_le_mul (mul_le_mul hA1 hI (norm_nonneg _) zero_le_one) hA0 (norm_nonneg _) (by positivity)
    simpa using this
  have k2 : ‖(A1 - B1) * Y * A0‖ ≤ C₂ / T ^ K := by
    refine (norm_mul_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_
    have hAB : ‖A1 - B1‖ ≤ C₂ / T ^ K := by rw [norm_sub_rev]; exact h1
    have := mul_le_mul (mul_le_mul hAB hY (norm_nonneg _) (by positivity)) hA0 (norm_nonneg _) (by positivity)
    simpa using this
  have k3 : ‖B1 * Y * (A0 - B0)‖ ≤ C₂ / T ^ K := by
    refine (norm_mul_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_
    have hAB : ‖A0 - B0‖ ≤ C₂ / T ^ K := by rw [norm_sub_rev]; exact h0
    have := mul_le_mul (mul_le_mul hB1 hY (norm_nonneg _) zero_le_one) hAB (norm_nonneg _) (by norm_num)
    simpa using this
  have : (C₁ + 2 * C₂) / (T : ℝ) ^ K = C₁ / T ^ K + C₂ / T ^ K + C₂ / T ^ K := by ring
  rw [this]
  exact (norm_add₃_le).trans (by linarith)

/-- With one sub-step the end cell is the single half step `e^{−iG(a/T)/2}`. -/
theorem endCell_one (G : ℝ → 𝕄) (T : ℕ) (a : ℝ) : endCell G T 1 a = evol (G (a / T)) (1 / 2) := by
  simp [endCell, orderedProd]

/-- **The literal unchanged rounded clock at order one (target H5, `K = 1`, no flat ends).** Let `G` be
`C^∞`, Hermitian and non-aliased on `[0, 1]`, and `H^{(T)} = G − T^{-1} Ψ₁`. There are `T₀` and `C ≥ 0`,
chosen before `T`, such that for every integer `T ≥ T₀` and every evolution `U` of `t ↦ G(t/T)` on `[0, T]`:
`‖e^{−iH^{(T)}(1)/2} · e^{−iH^{(T)}((T−1)/T)} ⋯ e^{−iH^{(T)}(1/T)} · e^{−iH^{(T)}(0)/2} − U(T)‖ ≤ C/T`.
(For `K = 2` the same statement is false: `approx_inverse_clock_not_flat`.) -/
theorem approx_inverse_clock_one {G : ℝ → 𝕄} (hG : ContDiffOn ℝ ∞ G (Icc 0 1))
    (hGh : ∀ s ∈ Icc (0 : ℝ) 1, (G s).IsHermitian) (hna : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), NonAliased (hGh s hs)) :
    ∃ T₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, T₀ ≤ T → ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ G (t / T)) U 0 T →
      ‖evol (invFam G (psiInv G) 1 (1 / T) 1) (1 / 2) *
          orderedProd (T - 1) (fun j ↦ evol (invFam G (psiInv G) 1 (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) *
          evol (invFam G (psiInv G) 1 (1 / T) 0) (1 / 2) - U T‖ ≤ C / T ^ 1 := by
  have hGu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (G s)) :=
    fun s hs ↦ (isUnit_cellAvgL_iff_nonAliased (hGh s hs)).2 (hna s hs)
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  obtain ⟨T₀, C₁, hC₁, hfull⟩ := approx_inverse_full_pred hG hGh hna le_rfl
  -- Lipschitz constant of `G` and a bound for `Ψ₁` on `[0, 1]`
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hG.continuousOn_iteratedDerivWithin (m := 1) (by exact_mod_cast le_top) hD)
  set Mk : ℝ := max M 0 with hMk
  have hMk0 : 0 ≤ Mk := le_max_right _ _
  have hMb : ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin (0 + 1) G (Icc 0 1) y‖ ≤ Mk :=
    fun y hy ↦ (hM y hy).trans (le_max_left _ _)
  have hlip : ∀ s₀ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ‖G s - G s₀‖ ≤ Mk * |s - s₀| := by
    intro s₀ hs₀ s hs
    have h := norm_taylor_remainder_within_le_finite_I (lo := 0) (hi := 1) zero_lt_one 0
      (hG.of_le (by exact_mod_cast le_top)) hMb s₀ hs₀ s hs
    simpa using h
  obtain ⟨P, hP⟩ := isCompact_Icc.exists_bound_of_continuousOn (psiInv_contDiffOn hG hGh hGu 1).continuousOn
  set Pk : ℝ := max P 0 with hPk
  have hPk0 : 0 ≤ Pk := le_max_right _ _
  have hPb : ∀ s ∈ Icc (0 : ℝ) 1, ‖psiInv G 1 s‖ ≤ Pk := fun s hs ↦ (hP s hs).trans (le_max_left _ _)
  have hΨh := psiInv_isHermitian hG hGh hGu (n := 1) le_rfl
  have hHh : ∀ c : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, (invFam G (psiInv G) 1 c s).IsHermitian :=
    invFam_isHermitian hGh (fun l hl1 hl2 ↦ by
      obtain rfl : l = 1 := le_antisymm hl2 hl1
      exact hΨh)
  have hfam : ∀ c s, invFam G (psiInv G) 1 c s = G s - c • psiInv G 1 s := by
    intro c s; simp [invFam]
  refine ⟨max T₀ 2, C₁ + Mk / 4 + Pk, by positivity, fun T hT U hU ↦ ?_⟩
  have hT2 : 2 ≤ T := le_of_max_le_right hT
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT2
  have hTpos : (0 : ℝ) < T := by linarith
  have hF := hfull T (le_of_max_le_left hT) U hU
  simp only [Nat.sub_self, pow_zero, endCell_one] at hF
  set X := orderedProd (T - 1) (fun j ↦ evol (invFam G (psiInv G) 1 (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1)
  set H := invFam G (psiInv G) 1 (1 / T)
  set A1 := evol (H 1) (1 / 2)
  set A0 := evol (H 0) (1 / 2)
  set E1 := evol (G (((T : ℝ) - 1 / 2) / T)) (1 / 2)
  set E0 := evol (G (0 / T)) (1 / 2)
  have h1m : ((T : ℝ) - 1 / 2) / T ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hTpos.le, (div_le_one hTpos).mpr (by linarith)⟩
  have h0m : (0 : ℝ) / T ∈ Icc (0 : ℝ) 1 := by rw [zero_div]; exact ⟨le_rfl, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hX : ‖X‖ ≤ 1 := by
    have hj : ∀ j : Fin (T - 1), ‖evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1‖ ≤ 1 := by
      intro j
      refine norm_evol_le (hHh _ _ ⟨by positivity, (div_le_one hTpos).mpr ?_⟩) _
      have := j.2; push_cast; exact_mod_cast (by omega : (j : ℕ) + 1 ≤ T)
    exact (norm_orderedProd_sub_le norm_one_le' (T - 1) _ _ hj hj).2.1
  have hE1n : ‖E1‖ ≤ 1 := norm_evol_le (hGh _ h1m) _
  have hA0n : ‖A0‖ ≤ 1 := norm_evol_le (hHh _ _ hI0) _
  have hInv : (0 : ℝ) ≤ 1 / T := by positivity
  have hd1 : ‖A1 - E1‖ ≤ (Mk / 4 + Pk / 2) / T := by
    refine (norm_evol_sub_evol_le_mul (hHh _ _ hI1) (hGh _ h1m) _).trans ?_
    rw [hfam]
    have e : G 1 - (1 / (T : ℝ)) • psiInv G 1 1 - G (((T : ℝ) - 1 / 2) / T) =
        (G 1 - G (((T : ℝ) - 1 / 2) / T)) - (1 / (T : ℝ)) • psiInv G 1 1 := by abel
    rw [e]
    have hl := hlip _ h1m 1 hI1
    have hs : |(1 : ℝ) - ((T : ℝ) - 1 / 2) / T| = 1 / (2 * T) := by
      rw [abs_of_nonneg] <;> field_simp <;> ring_nf <;> positivity
    rw [hs] at hl
    have hp : ‖(1 / (T : ℝ)) • psiInv G 1 1‖ ≤ Pk / T := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hInv]
      calc 1 / (T : ℝ) * ‖psiInv G 1 1‖ ≤ 1 / T * Pk := by gcongr; exact hPb 1 hI1
        _ = Pk / T := by ring
    have := norm_sub_le (G 1 - G (((T : ℝ) - 1 / 2) / T)) ((1 / (T : ℝ)) • psiInv G 1 1)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc 1 / 2 * ‖G 1 - G (((T : ℝ) - 1 / 2) / T) - (1 / (T : ℝ)) • psiInv G 1 1‖
        ≤ 1 / 2 * (Mk * (1 / (2 * T)) + Pk / T) := by gcongr; linarith
      _ = (Mk / 4 + Pk / 2) / T := by field_simp; ring
  have hd0 : ‖A0 - E0‖ ≤ (Pk / 2) / T := by
    refine (norm_evol_sub_evol_le_mul (hHh _ _ hI0) (hGh _ h0m) _).trans ?_
    rw [hfam, zero_div, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hInv,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc 1 / 2 * (1 / (T : ℝ) * ‖psiInv G 1 0‖) ≤ 1 / 2 * (1 / T * Pk) := by gcongr; exact hPb 0 hI0
      _ = (Pk / 2) / T := by ring
  have e : A1 * X * A0 - U T = (A1 - E1) * X * A0 + E1 * X * (A0 - E0) + (E1 * X * E0 - U T) := by
    noncomm_ring
  rw [e]
  have k1 : ‖(A1 - E1) * X * A0‖ ≤ (Mk / 4 + Pk / 2) / T := by
    refine (norm_mul_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_
    have := mul_le_mul (mul_le_mul hd1 hX (norm_nonneg _) (by positivity)) hA0n (norm_nonneg _) (by positivity)
    simpa using this
  have k2 : ‖E1 * X * (A0 - E0)‖ ≤ (Pk / 2) / T := by
    refine (norm_mul_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_
    have := mul_le_mul (mul_le_mul hE1n hX (norm_nonneg _) zero_le_one) hd0 (norm_nonneg _) (by norm_num)
    simpa using this
  have : (C₁ + Mk / 4 + Pk) / (T : ℝ) ^ 1 = (Mk / 4 + Pk / 2) / T + (Pk / 2) / T + C₁ / T ^ 1 := by ring
  rw [this]
  exact (norm_add₃_le).trans (by linarith)

end ClockOne

end RoundedClocksExt
