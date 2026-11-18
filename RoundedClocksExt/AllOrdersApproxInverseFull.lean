/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersApproxInverse

/-!
# The approximate inverse against the full evolution `U_G(T)` (target H5, full clock)

`approx_inverse` compares the interior product `e^{−iH^{(T)}((T−1)/T)} ⋯ e^{−iH^{(T)}(1/T)}` with
`U_G(T − 1/2) U_G(1/2)^†`. The full comparison with `U_G(T)` needs the two end half cells. They cannot be the
half steps `e^{−iH^{(T)}(0)/2}`, `e^{−iH^{(T)}(1)/2}` of the unchanged rounded clock for general `G`: for `d = 1`,
`G(s) = s²`, `K = 2` the unchanged clock misses `U_G(T)` by a phase `e^{−i/(4T)}` (FORKS.md, H5 endpoint
counterexample). With `G` flat at both ends (every derivative of order `≥ 1` vanishes at `0` and `1`) the half
cells of `U_G` are `e^{−iG(0)/2}`, `e^{−iG(1)/2}` up to `O(T^{-K-1})`, so the clock with end half steps
`e^{−iG(0)/2}`, `e^{−iG(1)/2}` and interior steps `e^{−iH^{(T)}(j/T)}` follows `U_G(T)` to `O(T^{-K})`.

* `half_cells_flat`: the half cells of the evolution of `t ↦ G(t/T)` at flat ends.
* `approx_inverse_full_flat`: `‖e^{−iG(1)/2} · ∏_{j=1}^{T−1} e^{−iH^{(T)}(j/T)} · e^{−iG(0)/2} − U_G(T)‖ ≤ C/T^K`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff Nat
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

section InverseFull

theorem norm_le_one_of_evolution {G U : ℝ → 𝕄} {a b t : ℝ} (hU : IsEvolution G U a b) (ht : t ∈ Icc a b) :
    ‖U t‖ ≤ 1 :=
  norm_le_one_of_star_mul_self (hU.2.2.1 t ht)

/-- **Half cells at flat ends.** If `G` is `C^∞` and Hermitian on `[0, 1]` and all derivatives of order `≥ 1`
vanish at `0` and at `1`, then for every `K` there is `C` such that for every integer `T ≥ 2` and every evolution
`U` of `t ↦ G(t/T)` on `[0, T]`: `‖U(1/2) − e^{−iG(0)/2}‖ ≤ C/T^{K+1}` and
`‖U(T) U(T − 1/2)^† − e^{−iG(1)/2}‖ ≤ C/T^{K+1}`. -/
theorem half_cells_flat {G : ℝ → 𝕄} (hG : ContDiffOn ℝ ∞ G (Icc 0 1))
    (hGh : ∀ s ∈ Icc (0 : ℝ) 1, (G s).IsHermitian)
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m G (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m G (Icc 0 1) 1 = 0) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ G (t / T)) U 0 T →
      ‖U (1 / 2) - evol (G 0) (1 / 2)‖ ≤ C / (T : ℝ) ^ (K + 1) ∧
      ‖U T * star (U ((T : ℝ) - 1 / 2)) - evol (G 1) (1 / 2)‖ ≤ C / (T : ℝ) ^ (K + 1) := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hG.continuousOn_iteratedDerivWithin (m := K + 1) (by exact_mod_cast le_top) hD)
  set Mk : ℝ := max M 0 with hMk
  have hMk0 : 0 ≤ Mk := le_max_right _ _
  have hMb : ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin (K + 1) G (Icc 0 1) y‖ ≤ Mk :=
    fun y hy ↦ (hM y hy).trans (le_max_left _ _)
  -- Taylor at a flat end
  have htay : ∀ s₀ ∈ Icc (0 : ℝ) 1, (∀ m, 1 ≤ m → iteratedDerivWithin m G (Icc 0 1) s₀ = 0) →
      ∀ s ∈ Icc (0 : ℝ) 1, ‖G s - G s₀‖ ≤ Mk * |s - s₀| ^ (K + 1) := by
    intro s₀ hs₀ hfl s hs
    have h := norm_taylor_remainder_within_le_finite_I (lo := 0) (hi := 1) zero_lt_one K
      (hG.of_le (by exact_mod_cast le_top)) hMb s₀ hs₀ s hs
    rwa [Finset.sum_range_succ', Finset.sum_eq_zero (fun k _ ↦ by rw [hfl (k + 1) (by omega), smul_zero]),
      zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, iteratedDerivWithin_zero] at h
  refine ⟨Mk, hMk0, fun T hT U hU ↦ ?_⟩
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by linarith
  have hmaps : MapsTo (fun t : ℝ ↦ t / T) (Icc 0 T) (Icc 0 1) := fun t ht ↦
    ⟨div_nonneg ht.1 hTpos.le, (div_le_one hTpos).mpr ht.2⟩
  have hGc : ContinuousOn (fun t ↦ G (t / T)) (Icc 0 T) :=
    hG.continuousOn.comp (continuous_id.div_const _).continuousOn hmaps
  have hhalf : ∀ (a : ℝ) (s₀ : ℝ), 0 ≤ a → a + 1 / 2 ≤ T → s₀ ∈ Icc (0 : ℝ) 1 →
      (∀ m, 1 ≤ m → iteratedDerivWithin m G (Icc 0 1) s₀ = 0) →
      (∀ t ∈ Icc a (a + 1 / 2), |t / T - s₀| ≤ 1 / (2 * T)) →
      ‖U (a + 1 / 2) * star (U a) - evol (G s₀) (1 / 2)‖ ≤ Mk / T ^ (K + 1) := by
    intro a s₀ ha haT hs₀ hfl hclose
    have hV : IsEvolution (fun t ↦ G (t / T)) (fun t ↦ U t * star (U a)) a (a + 1 / 2) :=
      IsEvolution.restart hU ha (by linarith) haT
    have hW : IsEvolution (fun _ ↦ G s₀) (fun t ↦ evol (G s₀) (t - a)) a (a + 1 / 2) :=
      isEvolution_evol_sub (hGh s₀ hs₀) a (a + 1 / 2)
    have hsub : Icc a (a + 1 / 2) ⊆ Icc 0 T := Icc_subset_Icc ha haT
    have hdu := UnitaryProducts.Paper.duhamel (by linarith : a ≤ a + 1 / 2)
      (UnitaryProducts.Prose.regulated_of_continuousOn (hGc.mono hsub))
      (UnitaryProducts.Prose.regulated_of_continuousOn (continuousOn_const (c := G s₀))) hV hW
    simp only [add_sub_cancel_left] at hdu
    refine hdu.trans ?_
    have hpt : ∀ t ∈ Icc a (a + 1 / 2), ‖G (t / T) - G s₀‖ ≤ Mk * (1 / (2 * T)) ^ (K + 1) := by
      intro t ht
      refine (htay s₀ hs₀ hfl (t / T) (hmaps (hsub ht))).trans ?_
      gcongr
      exact hclose t ht
    have hint : (∫ t in a..a + 1 / 2, ‖G (t / T) - G s₀‖) ≤
        Mk * (1 / (2 * T)) ^ (K + 1) * |a + 1 / 2 - a| := by
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
      rw [uIoc_of_le (by linarith)] at ht
      rw [norm_norm]
      exact hpt t ⟨ht.1.le, ht.2⟩
    refine hint.trans ?_
    rw [show a + 1 / 2 - a = (1 / 2 : ℝ) by ring, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h2 : (1 / (2 * (T : ℝ))) ^ (K + 1) ≤ (1 / (T : ℝ)) ^ (K + 1) := by
      gcongr
      linarith
    calc Mk * (1 / (2 * T)) ^ (K + 1) * (1 / 2) ≤ Mk * (1 / (T : ℝ)) ^ (K + 1) * 1 := by
          gcongr
          norm_num
      _ = Mk / T ^ (K + 1) := by rw [mul_one, _root_.one_div_pow, mul_one_div]
  constructor
  · have h := hhalf 0 0 le_rfl (by linarith) ⟨le_rfl, zero_le_one⟩ hflat0 (fun t ht ↦ by
      rw [sub_zero, abs_of_nonneg (div_nonneg ht.1 hTpos.le)]
      rw [div_le_div_iff₀ hTpos (by positivity)]
      have := mul_le_mul_of_nonneg_right ht.2 hTpos.le
      linarith)
    rwa [hU.2.1, star_one, mul_one, zero_add] at h
  · have h := hhalf ((T : ℝ) - 1 / 2) 1 (by linarith) (by linarith) ⟨zero_le_one, le_rfl⟩ hflat1
      (fun t ht ↦ by
        rw [abs_sub_comm,
          abs_of_nonneg (by rw [sub_nonneg, div_le_one hTpos]; linarith [ht.2])]
        rw [show (1 : ℝ) - t / T = (T - t) / T by field_simp, div_le_div_iff₀ hTpos (by positivity)]
        have := mul_le_mul_of_nonneg_right (show (T : ℝ) - t ≤ 1 / 2 by linarith [ht.1]) hTpos.le
        linarith)
    rwa [show (T : ℝ) - 1 / 2 + 1 / 2 = T by ring] at h

/-- **The approximate inverse against the full evolution (target H5, flat ends).** Let `G` be `C^∞`,
Hermitian and non-aliased on `[0, 1]`, with every derivative of order `≥ 1` vanishing at `0` and at `1`, and
`K ∈ ℕ`. With the explicit family `H^{(T)} = G − Σ_{n=1}^{K} T^{-n} Ψₙ` (`Ψₙ = psiInv G n`) there are `T₀` and
`C ≥ 0`, chosen before `T`, such that for every integer `T ≥ T₀` and every evolution `U` of `t ↦ G(t/T)` on
`[0, T]`:
`‖e^{−iG(1)/2} · e^{−iH^{(T)}((T−1)/T)} ⋯ e^{−iH^{(T)}(1/T)} · e^{−iG(0)/2} − U(T)‖ ≤ C/T^K`. -/
theorem approx_inverse_full_flat {G : ℝ → 𝕄} (hG : ContDiffOn ℝ ∞ G (Icc 0 1))
    (hGh : ∀ s ∈ Icc (0 : ℝ) 1, (G s).IsHermitian) (hna : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), NonAliased (hGh s hs))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m G (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m G (Icc 0 1) 1 = 0) (K : ℕ) :
    ∃ T₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, T₀ ≤ T → ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ G (t / T)) U 0 T →
      ‖evol (G 1) (1 / 2) *
          orderedProd (T - 1) (fun j ↦ evol (invFam G (psiInv G) K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) *
          evol (G 0) (1 / 2) - U T‖ ≤ C / T ^ K := by
  obtain ⟨T₀, C₁, hC₁, hint⟩ := approx_inverse hG hGh hna K
  obtain ⟨C₂, hC₂, hhalf⟩ := half_cells_flat hG hGh hflat0 hflat1 K
  refine ⟨max T₀ 2, C₁ + 2 * C₂, by positivity, fun T hT U hU ↦ ?_⟩
  have hT2 : 2 ≤ T := le_of_max_le_right hT
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT2
  have hTpos : (0 : ℝ) < T := by linarith
  have hI := hint T (le_of_max_le_left hT) U hU
  obtain ⟨h0, h1⟩ := hhalf T hT2 U hU
  set X := orderedProd (T - 1) (fun j ↦ evol (invFam G (psiInv G) K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1)
  set A1 := evol (G 1) (1 / 2)
  set A0 := evol (G 0) (1 / 2)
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
  have hA1 : ‖A1‖ ≤ 1 := norm_evol_le (hGh 1 ⟨zero_le_one, le_rfl⟩) _
  have hA0 : ‖A0‖ ≤ 1 := norm_evol_le (hGh 0 ⟨le_rfl, zero_le_one⟩) _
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
  have hTK : (1 : ℝ) ≤ T := by linarith
  have hpow : C₂ / (T : ℝ) ^ (K + 1) ≤ C₂ / T ^ K := by
    gcongr
    · exact hTK
    · exact Nat.le_succ K
  have k2 : ‖(A1 - B1) * Y * A0‖ ≤ C₂ / T ^ K := by
    refine (norm_mul_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_
    have hAB : ‖A1 - B1‖ ≤ C₂ / T ^ K := by rw [norm_sub_rev]; exact h1.trans hpow
    have := mul_le_mul (mul_le_mul hAB hY (norm_nonneg _) (by positivity)) hA0 (norm_nonneg _) (by positivity)
    simpa using this
  have k3 : ‖B1 * Y * (A0 - B0)‖ ≤ C₂ / T ^ K := by
    refine (norm_mul_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_
    have hAB : ‖A0 - B0‖ ≤ C₂ / T ^ K := by rw [norm_sub_rev]; exact h0.trans hpow
    have := mul_le_mul (mul_le_mul hB1 hY (norm_nonneg _) zero_le_one) hAB (norm_nonneg _) (by norm_num)
    simpa using this
  have : (C₁ + 2 * C₂) / (T : ℝ) ^ K = C₁ / T ^ K + C₂ / T ^ K + C₂ / T ^ K := by ring
  rw [this]
  exact (norm_add₃_le).trans (by linarith)

end InverseFull

end RoundedClocksExt
