/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersSplitIntegral
public import RoundedClocksExt.AllOrdersFold

/-!
# Theorem `split`, second display, the case `K' = 0` (corrected; FORKS F37)

The draft's `K' = 0` case runs `H(t/T)` on the cells of `I`. Then the generators of `Ucell` and of the order-`K` fold
evolution differ there by `2πQ − Σ_n T^{-n} Φ_n[F]`, which is not small, so the draft's third term does not follow.
The corrected statement runs the fold at order `0`, `F(t/T) = corrGen F Φ 0 (1/T) (t/T)`, on those cells. Then the
proof of resonance.tex goes through with `K' = 0`.

* `clock_sub_norm_eq_fold`: the half-step clocks of `H = F + 2πQ` and of `F` are at the same distance from
  `e^{-iX(1)/2} Y e^{-iX(0)/2}` (`X = H`, resp. `F`), for every `Y`.
* **`thm_split_integral_zero`** (`K ≥ 1`): with `B` bounding `‖F^{(m)}‖` on `I(s)`,
  `‖V(T) − e^{-iH(1)/2} U_K e^{-iH(0)/2}‖ ≤ T^{-K} ∫_{I^c} C_K(W, B) + ∫_I B/4 + Σ_{j∈S} Σ_{n=1}^K T^{-n} B_n`.
  The second integrand is `¼‖F'‖` (the draft has `¼‖H'‖`). No regularity of `H` is used.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The half-step clock against `e^{-iH(1)/2} Y e^{-iH(0)/2}` is the bulk product against `Y`. -/
theorem clock_sub_norm_eq (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) (T' : ℕ) (Y : 𝕄) :
    ‖evol (H 1) (1 / 2) * (unitProduct H (T' + 1)).1 * evol (H 0) (-(1 / 2)) -
        evol (H 1) (1 / 2) * Y * evol (H 0) (1 / 2)‖ =
      ‖orderedProd T' (fun j : Fin T' ↦ evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / (T' + 1 : ℕ))) 1) - Y‖ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hV : evol (H 1) (1 / 2) * (unitProduct H (T' + 1)).1 * evol (H 0) (-(1 / 2)) =
      evol (H 1) (1 / 2) * orderedProd T' (fun j : Fin T' ↦
        evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / (T' + 1 : ℕ))) 1) * evol (H 0) (1 / 2) := by
    rw [unitProduct_eq_orderedProd, show ∀ A B C D : 𝕄,
      A * (B * C) * D = A * B * (C * D) from fun A B C D ↦ by simp only [mul_assoc], ← evol_add]
    norm_num
  rw [hV, ← sub_mul, ← mul_sub, norm_evol_mul_mul_evol (hH 1 h1) (hH 0 h0)]

/-- **The clock of `H = F + 2πQ` against the clock of `F`**: both are at the same distance from
`e^{-iX(1)/2} Y e^{-iX(0)/2}`. -/
theorem clock_sub_norm_eq_fold {H F Q : ℝ → 𝕄} (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, (F s).IsHermitian)
    (hHF : ∀ s ∈ Icc (0 : ℝ) 1, H s = F s + ((2 * π : ℝ) : ℂ) • Q s)
    (hFQ : ∀ s ∈ Icc (0 : ℝ) 1, Commute (F s) (Q s))
    (hQ : ∀ s ∈ Icc (0 : ℝ) 1, NormedSpace.exp ((2 * π * I : ℂ) • Q s) = 1) {T : ℕ} (hT : 1 ≤ T) (Y : 𝕄) :
    ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) -
        evol (H 1) (1 / 2) * Y * evol (H 0) (1 / 2)‖ =
      ‖evol (F 1) (1 / 2) * (unitProduct F T).1 * evol (F 0) (-(1 / 2)) -
        evol (F 1) (1 / 2) * Y * evol (F 0) (1 / 2)‖ := by
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  rw [clock_sub_norm_eq H hH, clock_sub_norm_eq F hF, unitProduct_fold hHF hFQ hQ]

/-- **Theorem `split`, second display, `K' = 0`, corrected (FORKS F37).** `H = F + 2πQ` is a cut with fold `F`. The
cells `j ∈ S` (their union is `I = cellUnion T S`) run the fold at order `0`, `F(t/T)`; the others run its order-`K`
corrected Hamiltonian. If `W(s)` and `B(s)` bound the width of `F` and `‖F^{(m)}‖`, `1 ≤ m ≤ K+1`, on
`I(s) = [s − 1/T, s + 1/T] ∩ [0, 1]`, and `Bₙ` bounds `‖Φₙ[F]‖` on the cells of `I`, then
`‖V(T) − e^{-iH(1)/2} Ũ_K(T−½ ← ½) e^{-iH(0)/2}‖ ≤ T^{-K} ∫_{I^c} C_K(W, B) + ∫_I B/4 + Σ_{j∈S} Σ_{n=1}^K T^{-n} Bₙ`. -/
theorem thm_split_integral_zero [NeZero d] (H F Q : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (T : ℕ) (hT : 2 ≤ T) (S : Finset (Fin (T - 1))) (K : ℕ) (hK : 1 ≤ K)
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, (F s).IsHermitian)
    (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) F (Icc 0 1))
    (hcut : ∀ s ∈ Icc (0 : ℝ) 1, H s = F s + ((2 * π : ℝ) : ℂ) • Q s)
    (hFQ : ∀ s ∈ Icc (0 : ℝ) 1, Commute (F s) (Q s))
    (hQ : ∀ s ∈ Icc (0 : ℝ) 1, NormedSpace.exp ((2 * π * I : ℂ) • Q s) = 1)
    (W B : ℝ → ℝ) (hW : ∀ s ∈ Icc (0 : ℝ) 1, W s < 2 * π) (hW0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ W s)
    (hWw : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y (hy : y ∈ Icc (0 : ℝ) 1), |y - s| ≤ 1 / T → ∀ p q,
      |(hF y hy).eigenvalues p - (hF y hy).eigenvalues q| ≤ W s)
    (hBb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |y - s| ≤ 1 / T → ∀ m, 1 ≤ m → m ≤ K + 1 →
      ‖iteratedDerivWithin m F (Icc 0 1) y‖ ≤ B s)
    (hint : IntegrableOn (fun s ↦ locConstMono K (W s) (B s)) (Icc 0 1))
    (hint' : IntegrableOn (fun s ↦ B s / 4) (Icc 0 1))
    (Bn : ℕ → ℝ)
    (hBn : ∀ j ∈ S, ∀ n, 0 < n → n ≤ K → ∀ s ∈ cellInt T j, ‖PhiOn (cellInt T j) F n s‖ ≤ Bn n)
    (Hc U GK V : ℝ → 𝕄)
    (hHc : ∀ j : Fin (T - 1), ∀ t ∈ Ico (((j : ℕ) : ℝ) + 1 / 2) (((j : ℕ) : ℝ) + 3 / 2),
      Hc t = corrGen F (PhiOn (cellInt T j) F) (if j ∈ S then 0 else K) (1 / T) (t / T))
    (hGK : ∀ j : Fin (T - 1), ∀ t ∈ Ico (((j : ℕ) : ℝ) + 1 / 2) (((j : ℕ) : ℝ) + 3 / 2),
      GK t = corrGen F (PhiOn (cellInt T j) F) K (1 / T) (t / T))
    (hU : IsEvolution Hc U 0 T) (hV : IsEvolution GK V 0 T) :
    ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) -
        evol (H 1) (1 / 2) * (V ((T : ℝ) - 1 / 2) * star (V (1 / 2))) * evol (H 0) (1 / 2)‖ ≤
      (1 / (T : ℝ)) ^ K * (∫ s in cellUnion T Sᶜ, locConstMono K (W s) (B s)) +
        (∫ s in cellUnion T S, B s / 4) +
        ∑ j ∈ S, ∑ n ∈ Finset.Ioc 0 K, (1 / (T : ℝ)) ^ n * Bn n := by
  have hTpos : (0 : ℝ) < T := lt_of_lt_of_le (by norm_num) (by exact_mod_cast hT : (2:ℝ) ≤ T)
  set Kj : Fin (T - 1) → ℕ := fun j ↦ if j ∈ S then 0 else K with hKjdef
  have hKjle : ∀ j, Kj j ≤ K := fun j ↦ by simp only [hKjdef]; split_ifs <;> omega
  have hsub : ∀ j : Fin (T - 1), cellInt T j ⊆ Icc (0 : ℝ) 1 := fun j ↦
    (cellInt_subset_Ioo hT j.isLt).trans Ioo_subset_Icc_self
  have hcellU : ∀ j : Fin (T - 1), UniqueDiffOn ℝ (cellInt T j) := fun j ↦ by
    rw [cellInt_eq_Icc hTpos]
    exact uniqueDiffOn_Icc (div_lt_div_of_pos_right (by linarith) hTpos)
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  -- cell infima of `W` and `B`
  have hmemc : ∀ j : Fin (T - 1), ∀ y ∈ cellInt T j, ∀ s ∈ cellInt T j, |y - s| ≤ 1 / T := by
    intro j y hy s hs
    rw [cellInt_eq_Icc hTpos] at hy hs
    have e : (((j : ℕ) : ℝ) + 3 / 2) / T - (((j : ℕ) : ℝ) + 1 / 2) / T = 1 / T := by field_simp; ring
    rw [abs_sub_le_iff]
    constructor <;> linarith [hy.1, hy.2, hs.1, hs.2]
  have hne : ∀ j : Fin (T - 1), (cellInt T j).Nonempty := fun j ↦
    ⟨_, by rw [cellInt_eq_Icc hTpos]; exact left_mem_Icc.mpr (div_le_div_of_nonneg_right (by linarith) hTpos.le)⟩
  have hB0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ B s := fun s hs ↦
    (norm_nonneg _).trans (hBb s hs s hs (by rw [sub_self, abs_zero]; positivity) 1 le_rfl (by omega))
  have hbddW : ∀ j : Fin (T - 1), BddBelow (W '' cellInt T j) := fun j ↦
    ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact hW0 s (hsub j hs)⟩
  have hbddB : ∀ j : Fin (T - 1), BddBelow (B '' cellInt T j) := fun j ↦
    ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact hB0 s (hsub j hs)⟩
  set wc : Fin (T - 1) → ℝ := fun j ↦ sInf (W '' cellInt T j) with hwcdef
  set bc : Fin (T - 1) → ℝ := fun j ↦ sInf (B '' cellInt T j) with hbcdef
  have hwc_le : ∀ j : Fin (T - 1), ∀ s ∈ cellInt T j, wc j ≤ W s := fun j s hs ↦
    csInf_le (hbddW j) ⟨s, hs, rfl⟩
  have hbc_le : ∀ j : Fin (T - 1), ∀ s ∈ cellInt T j, bc j ≤ B s := fun j s hs ↦
    csInf_le (hbddB j) ⟨s, hs, rfl⟩
  have hwc : ∀ j, wc j < 2 * π := fun j ↦ by
    obtain ⟨c, hc⟩ := hne j
    exact (hwc_le j c hc).trans_lt (hW c (hsub j hc))
  have hwidthc : ∀ (j : Fin (T - 1)) y (hy : y ∈ cellInt T j) p q,
      |(hF y (hsub j hy)).eigenvalues p - (hF y (hsub j hy)).eigenvalues q| ≤ wc j :=
    fun j y hy p q ↦ le_csInf ((hne j).image W) (by
      rintro _ ⟨s, hs, rfl⟩
      exact hWw s (hsub j hs) y (hsub j hy) (hmemc j y hy s hs) p q)
  have hbI : ∀ (j : Fin (T - 1)) m, 1 ≤ m → m ≤ K + 1 → ∀ y ∈ cellInt T j,
      ‖iteratedDerivWithin m F (Icc 0 1) y‖ ≤ bc j :=
    fun j m h1 h2 y hy ↦ le_csInf ((hne j).image B) (by
      rintro _ ⟨s, hs, rfl⟩
      exact hBb s (hsub j hs) y (hsub j hy) (hmemc j y hy s hs) m h1 h2)
  have hb : ∀ j : Fin (T - 1), 1 ≤ Kj j → ∀ m, 1 ≤ m → m ≤ Kj j + 1 → ∀ y ∈ cellInt T j,
      ‖iteratedDerivWithin m F (cellInt T j) y‖ ≤ bc j := by
    intro j _ m h1 h2 y hy
    have hmK : m ≤ K + 1 := h2.trans (by have := hKjle j; omega)
    rw [iteratedDerivWithin_eq_of_subset_interior (hcellU j) hD (cellInt_subset_interior hT j.isLt)
      (hsm.of_le (by exact_mod_cast hmK)) hy]
    exact hbI j m h1 hmK y hy
  have hsmc : ∀ j : Fin (T - 1), 1 ≤ Kj j →
      ContDiffOn ℝ ((Kj j + 1 : ℕ) : WithTop ℕ∞) F (cellInt T j) := fun j _ ↦
    (hsm.of_le (by exact_mod_cast (show Kj j + 1 ≤ K + 1 by have := hKjle j; omega))).mono (hsub j)
  have hsm1 : ContDiffOn ℝ 1 F (Icc 0 1) := hsm.of_le (by exact_mod_cast (show 1 ≤ K + 1 by omega))
  -- the first display for the Hamiltonian `F` (its own cut, `Q = 0`), in the clock of `F`
  have hRF := thm_split_evol_mono F hF hsm1 T hT Kj bc
    (fun j y hy ↦ by
      have := hbI j 1 le_rfl (by omega) y hy
      rwa [iteratedDerivWithin_one] at this)
    (fun _ ↦ F) (fun _ ↦ 0) wc bc
    (fun j _ ↦ hwc j) (fun j _ s hs ↦ hF s (hsub j hs))
    (fun j _ s hs p q ↦ hwidthc j s hs p q) hsmc hb
    (fun j _ ↦ by simp) (fun j _ ↦ Commute.zero_right _)
    (fun j _ ↦ by simp) Hc U
    (fun j t ht ↦ by
      rw [hHc j t ht]
      by_cases h : j ∈ S
      · have h' : ¬1 ≤ Kj j := by simp [hKjdef, h]
        rw [if_pos h, if_neg h', corrGen, Finset.Icc_eq_empty (by norm_num), Finset.sum_empty, add_zero]
      · have h' : 1 ≤ Kj j := by simp [hKjdef, h, hK]
        have e : Kj j = K := by simp [hKjdef, h]
        rw [if_neg h, if_pos h', e]) hU
  -- transfer to the clock of `H`
  have hR := (clock_sub_norm_eq_fold hH hF hcut hFQ hQ (by omega : 1 ≤ T)
    (U ((T : ℝ) - 1 / 2) * star (U (1 / 2)))).trans_le hRF
  have hRe : ∑ j, (if 1 ≤ Kj j then locConstMono (Kj j) (wc j) (bc j) * (1 / (T : ℝ)) ^ (Kj j + 1)
        else bc j / 4 * (1 / (T : ℝ))) =
      ∑ j, (if j ∈ S then bc j / 4 * (1 / (T : ℝ)) ^ (0 + 1)
        else locConstMono K (wc j) (bc j) * (1 / (T : ℝ)) ^ (K + 1)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : j ∈ S
    · simp [hKjdef, h]
    · have : 1 ≤ Kj j := by simp [hKjdef, h, hK]
      rw [if_pos this]
      simp [hKjdef, h]
  have hI := split_integral_comparison hT S K 0 (fun j ↦ locConstMono K (wc j) (bc j))
    (fun j ↦ bc j / 4) _ _ hint hint'
    (fun j _ s hs ↦ locConstMono_mono K (hwc_le j s hs) (hW s (hsub j hs)) (hbc_le j s hs))
    (fun j _ s hs ↦ by have := hbc_le j s hs; simp only; linarith)
  rw [pow_zero, one_mul] at hI
  -- the order-lowering cost
  have hu : ∀ j : Fin (T - 1), ∀ s ∈ cellInt T j, IsUnit (cellAvgL (F s)) := fun j s hs ↦
    isUnit_cellAvgL_of_hermitian (hF s (hsub j hs)) (hW s (hsub j hs))
      (hWw s (hsub j hs) s (hsub j hs) (by rw [sub_self, abs_zero]; positivity))
  have hS := split_compare_orders hT K Kj hKjle (fun _ ↦ F) (fun j ↦ PhiOn (cellInt T j) F) (fun _ n ↦ Bn n)
    (fun j ↦ hsm.continuousOn.mono (hsub j))
    (fun j n _ hn ↦ (contDiffOn_PhiOn_finite_of_isUnit (hcellU j) F (hu j) (K + 1) (hsm.mono (hsub j)) n
      (by omega)).continuousOn)
    (fun j n hn1 hn2 s hs ↦ by
      by_cases h : j ∈ S
      · exact hBn j h n (by simpa [hKjdef, h] using hn1) hn2 s hs
      · exfalso; simp [hKjdef, h] at hn1; omega)
    hHc hGK hU hV
  have hSe : ∑ j, ∑ n ∈ Finset.Ioc (Kj j) K, (1 / (T : ℝ)) ^ n * Bn n =
      ∑ j ∈ S, ∑ n ∈ Finset.Ioc 0 K, (1 / (T : ℝ)) ^ n * Bn n := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ S), ∑ n ∈ Finset.Ioc (Kj j) K,
        (1 / (T : ℝ)) ^ n * Bn n = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have h : j ∉ S := (Finset.mem_filter.mp hj).2
        simp [hKjdef, h]
    rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [hKjdef, hj]
  have h2 := thm_split_second H hH U V _ _ (hR.trans (le_of_eq hRe)) (hS.trans (le_of_eq hSe))
  exact h2.trans (by linarith [hI])

/-- **Theorem `split`, second display, `K' = 0`, with the first-derivative integrand** (resonance.tex, as printed).
As `thm_split_integral_zero`, but the order-`0` cells are charged `¼ B₁` where `B₁(s)` bounds only `‖F'‖` on `I(s)`,
not all derivatives up to order `K + 1`. `H = F + 2πQ` is a cut with fold `F`. The
cells `j ∈ S` (their union is `I = cellUnion T S`) run the fold at order `0`, `F(t/T)`; the others run its order-`K`
corrected Hamiltonian. If `W(s)` and `B(s)` bound the width of `F` and `‖F^{(m)}‖`, `1 ≤ m ≤ K+1`, on
`I(s) = [s − 1/T, s + 1/T] ∩ [0, 1]`, and `Bₙ` bounds `‖Φₙ[F]‖` on the cells of `I`, then
`‖V(T) − e^{-iH(1)/2} Ũ_K(T−½ ← ½) e^{-iH(0)/2}‖ ≤ T^{-K} ∫_{I^c} C_K(W, B) + ∫_I B/4 + Σ_{j∈S} Σ_{n=1}^K T^{-n} Bₙ`. -/
theorem thm_split_integral_zero_first [NeZero d] (H F Q : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (T : ℕ) (hT : 2 ≤ T) (S : Finset (Fin (T - 1))) (K : ℕ) (hK : 1 ≤ K)
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, (F s).IsHermitian)
    (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) F (Icc 0 1))
    (hcut : ∀ s ∈ Icc (0 : ℝ) 1, H s = F s + ((2 * π : ℝ) : ℂ) • Q s)
    (hFQ : ∀ s ∈ Icc (0 : ℝ) 1, Commute (F s) (Q s))
    (hQ : ∀ s ∈ Icc (0 : ℝ) 1, NormedSpace.exp ((2 * π * I : ℂ) • Q s) = 1)
    (W B : ℝ → ℝ) (hW : ∀ s ∈ Icc (0 : ℝ) 1, W s < 2 * π) (hW0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ W s)
    (hWw : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y (hy : y ∈ Icc (0 : ℝ) 1), |y - s| ≤ 1 / T → ∀ p q,
      |(hF y hy).eigenvalues p - (hF y hy).eigenvalues q| ≤ W s)
    (hBb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |y - s| ≤ 1 / T → ∀ m, 1 ≤ m → m ≤ K + 1 →
      ‖iteratedDerivWithin m F (Icc 0 1) y‖ ≤ B s)
    (hint : IntegrableOn (fun s ↦ locConstMono K (W s) (B s)) (Icc 0 1))
    (B1 : ℝ → ℝ)
    (hB1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |y - s| ≤ 1 / T → ‖derivWithin F (Icc 0 1) y‖ ≤ B1 s)
    (hint' : IntegrableOn (fun s ↦ B1 s / 4) (Icc 0 1))
    (Bn : ℕ → ℝ)
    (hBn : ∀ j ∈ S, ∀ n, 0 < n → n ≤ K → ∀ s ∈ cellInt T j, ‖PhiOn (cellInt T j) F n s‖ ≤ Bn n)
    (Hc U GK V : ℝ → 𝕄)
    (hHc : ∀ j : Fin (T - 1), ∀ t ∈ Ico (((j : ℕ) : ℝ) + 1 / 2) (((j : ℕ) : ℝ) + 3 / 2),
      Hc t = corrGen F (PhiOn (cellInt T j) F) (if j ∈ S then 0 else K) (1 / T) (t / T))
    (hGK : ∀ j : Fin (T - 1), ∀ t ∈ Ico (((j : ℕ) : ℝ) + 1 / 2) (((j : ℕ) : ℝ) + 3 / 2),
      GK t = corrGen F (PhiOn (cellInt T j) F) K (1 / T) (t / T))
    (hU : IsEvolution Hc U 0 T) (hV : IsEvolution GK V 0 T) :
    ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) -
        evol (H 1) (1 / 2) * (V ((T : ℝ) - 1 / 2) * star (V (1 / 2))) * evol (H 0) (1 / 2)‖ ≤
      (1 / (T : ℝ)) ^ K * (∫ s in cellUnion T Sᶜ, locConstMono K (W s) (B s)) +
        (∫ s in cellUnion T S, B1 s / 4) +
        ∑ j ∈ S, ∑ n ∈ Finset.Ioc 0 K, (1 / (T : ℝ)) ^ n * Bn n := by
  have hTpos : (0 : ℝ) < T := lt_of_lt_of_le (by norm_num) (by exact_mod_cast hT : (2:ℝ) ≤ T)
  set Kj : Fin (T - 1) → ℕ := fun j ↦ if j ∈ S then 0 else K with hKjdef
  have hKjle : ∀ j, Kj j ≤ K := fun j ↦ by simp only [hKjdef]; split_ifs <;> omega
  have hsub : ∀ j : Fin (T - 1), cellInt T j ⊆ Icc (0 : ℝ) 1 := fun j ↦
    (cellInt_subset_Ioo hT j.isLt).trans Ioo_subset_Icc_self
  have hcellU : ∀ j : Fin (T - 1), UniqueDiffOn ℝ (cellInt T j) := fun j ↦ by
    rw [cellInt_eq_Icc hTpos]
    exact uniqueDiffOn_Icc (div_lt_div_of_pos_right (by linarith) hTpos)
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  -- cell infima of `W` and `B`
  have hmemc : ∀ j : Fin (T - 1), ∀ y ∈ cellInt T j, ∀ s ∈ cellInt T j, |y - s| ≤ 1 / T := by
    intro j y hy s hs
    rw [cellInt_eq_Icc hTpos] at hy hs
    have e : (((j : ℕ) : ℝ) + 3 / 2) / T - (((j : ℕ) : ℝ) + 1 / 2) / T = 1 / T := by field_simp; ring
    rw [abs_sub_le_iff]
    constructor <;> linarith [hy.1, hy.2, hs.1, hs.2]
  have hne : ∀ j : Fin (T - 1), (cellInt T j).Nonempty := fun j ↦
    ⟨_, by rw [cellInt_eq_Icc hTpos]; exact left_mem_Icc.mpr (div_le_div_of_nonneg_right (by linarith) hTpos.le)⟩
  have hB0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ B s := fun s hs ↦
    (norm_nonneg _).trans (hBb s hs s hs (by rw [sub_self, abs_zero]; positivity) 1 le_rfl (by omega))
  have hbddW : ∀ j : Fin (T - 1), BddBelow (W '' cellInt T j) := fun j ↦
    ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact hW0 s (hsub j hs)⟩
  have hbddB : ∀ j : Fin (T - 1), BddBelow (B '' cellInt T j) := fun j ↦
    ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact hB0 s (hsub j hs)⟩
  have hB10 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ B1 s := fun s hs ↦
    (norm_nonneg _).trans (hB1 s hs s hs (by rw [sub_self, abs_zero]; positivity))
  have hbddB1 : ∀ j : Fin (T - 1), BddBelow (B1 '' cellInt T j) := fun j ↦
    ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact hB10 s (hsub j hs)⟩
  set b1c : Fin (T - 1) → ℝ := fun j ↦ sInf (B1 '' cellInt T j) with hb1cdef
  have hb1c_le : ∀ j : Fin (T - 1), ∀ s ∈ cellInt T j, b1c j ≤ B1 s := fun j s hs ↦
    csInf_le (hbddB1 j) ⟨s, hs, rfl⟩
  set wc : Fin (T - 1) → ℝ := fun j ↦ sInf (W '' cellInt T j) with hwcdef
  set bc : Fin (T - 1) → ℝ := fun j ↦ sInf (B '' cellInt T j) with hbcdef
  have hwc_le : ∀ j : Fin (T - 1), ∀ s ∈ cellInt T j, wc j ≤ W s := fun j s hs ↦
    csInf_le (hbddW j) ⟨s, hs, rfl⟩
  have hbc_le : ∀ j : Fin (T - 1), ∀ s ∈ cellInt T j, bc j ≤ B s := fun j s hs ↦
    csInf_le (hbddB j) ⟨s, hs, rfl⟩
  have hwc : ∀ j, wc j < 2 * π := fun j ↦ by
    obtain ⟨c, hc⟩ := hne j
    exact (hwc_le j c hc).trans_lt (hW c (hsub j hc))
  have hwidthc : ∀ (j : Fin (T - 1)) y (hy : y ∈ cellInt T j) p q,
      |(hF y (hsub j hy)).eigenvalues p - (hF y (hsub j hy)).eigenvalues q| ≤ wc j :=
    fun j y hy p q ↦ le_csInf ((hne j).image W) (by
      rintro _ ⟨s, hs, rfl⟩
      exact hWw s (hsub j hs) y (hsub j hy) (hmemc j y hy s hs) p q)
  have hbI : ∀ (j : Fin (T - 1)) m, 1 ≤ m → m ≤ K + 1 → ∀ y ∈ cellInt T j,
      ‖iteratedDerivWithin m F (Icc 0 1) y‖ ≤ bc j :=
    fun j m h1 h2 y hy ↦ le_csInf ((hne j).image B) (by
      rintro _ ⟨s, hs, rfl⟩
      exact hBb s (hsub j hs) y (hsub j hy) (hmemc j y hy s hs) m h1 h2)
  have hb : ∀ j : Fin (T - 1), 1 ≤ Kj j → ∀ m, 1 ≤ m → m ≤ Kj j + 1 → ∀ y ∈ cellInt T j,
      ‖iteratedDerivWithin m F (cellInt T j) y‖ ≤ bc j := by
    intro j _ m h1 h2 y hy
    have hmK : m ≤ K + 1 := h2.trans (by have := hKjle j; omega)
    rw [iteratedDerivWithin_eq_of_subset_interior (hcellU j) hD (cellInt_subset_interior hT j.isLt)
      (hsm.of_le (by exact_mod_cast hmK)) hy]
    exact hbI j m h1 hmK y hy
  have hsmc : ∀ j : Fin (T - 1), 1 ≤ Kj j →
      ContDiffOn ℝ ((Kj j + 1 : ℕ) : WithTop ℕ∞) F (cellInt T j) := fun j _ ↦
    (hsm.of_le (by exact_mod_cast (show Kj j + 1 ≤ K + 1 by have := hKjle j; omega))).mono (hsub j)
  have hsm1 : ContDiffOn ℝ 1 F (Icc 0 1) := hsm.of_le (by exact_mod_cast (show 1 ≤ K + 1 by omega))
  -- the first display for the Hamiltonian `F` (its own cut, `Q = 0`), in the clock of `F`
  have hRF := thm_split_evol_mono F hF hsm1 T hT Kj b1c
    (fun j y hy ↦ le_csInf ((hne j).image B1) (by
      rintro _ ⟨s, hs, rfl⟩
      exact hB1 s (hsub j hs) y (hsub j hy) (hmemc j y hy s hs)))
    (fun _ ↦ F) (fun _ ↦ 0) wc bc
    (fun j _ ↦ hwc j) (fun j _ s hs ↦ hF s (hsub j hs))
    (fun j _ s hs p q ↦ hwidthc j s hs p q) hsmc hb
    (fun j _ ↦ by simp) (fun j _ ↦ Commute.zero_right _)
    (fun j _ ↦ by simp) Hc U
    (fun j t ht ↦ by
      rw [hHc j t ht]
      by_cases h : j ∈ S
      · have h' : ¬1 ≤ Kj j := by simp [hKjdef, h]
        rw [if_pos h, if_neg h', corrGen, Finset.Icc_eq_empty (by norm_num), Finset.sum_empty, add_zero]
      · have h' : 1 ≤ Kj j := by simp [hKjdef, h, hK]
        have e : Kj j = K := by simp [hKjdef, h]
        rw [if_neg h, if_pos h', e]) hU
  -- transfer to the clock of `H`
  have hR := (clock_sub_norm_eq_fold hH hF hcut hFQ hQ (by omega : 1 ≤ T)
    (U ((T : ℝ) - 1 / 2) * star (U (1 / 2)))).trans_le hRF
  have hRe : ∑ j, (if 1 ≤ Kj j then locConstMono (Kj j) (wc j) (bc j) * (1 / (T : ℝ)) ^ (Kj j + 1)
        else b1c j / 4 * (1 / (T : ℝ))) =
      ∑ j, (if j ∈ S then b1c j / 4 * (1 / (T : ℝ)) ^ (0 + 1)
        else locConstMono K (wc j) (bc j) * (1 / (T : ℝ)) ^ (K + 1)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : j ∈ S
    · simp [hKjdef, h]
    · have : 1 ≤ Kj j := by simp [hKjdef, h, hK]
      rw [if_pos this]
      simp [hKjdef, h]
  have hI := split_integral_comparison hT S K 0 (fun j ↦ locConstMono K (wc j) (bc j))
    (fun j ↦ b1c j / 4) _ _ hint hint'
    (fun j _ s hs ↦ locConstMono_mono K (hwc_le j s hs) (hW s (hsub j hs)) (hbc_le j s hs))
    (fun j _ s hs ↦ by have := hb1c_le j s hs; simp only; linarith)
  rw [pow_zero, one_mul] at hI
  -- the order-lowering cost
  have hu : ∀ j : Fin (T - 1), ∀ s ∈ cellInt T j, IsUnit (cellAvgL (F s)) := fun j s hs ↦
    isUnit_cellAvgL_of_hermitian (hF s (hsub j hs)) (hW s (hsub j hs))
      (hWw s (hsub j hs) s (hsub j hs) (by rw [sub_self, abs_zero]; positivity))
  have hS := split_compare_orders hT K Kj hKjle (fun _ ↦ F) (fun j ↦ PhiOn (cellInt T j) F) (fun _ n ↦ Bn n)
    (fun j ↦ hsm.continuousOn.mono (hsub j))
    (fun j n _ hn ↦ (contDiffOn_PhiOn_finite_of_isUnit (hcellU j) F (hu j) (K + 1) (hsm.mono (hsub j)) n
      (by omega)).continuousOn)
    (fun j n hn1 hn2 s hs ↦ by
      by_cases h : j ∈ S
      · exact hBn j h n (by simpa [hKjdef, h] using hn1) hn2 s hs
      · exfalso; simp [hKjdef, h] at hn1; omega)
    hHc hGK hU hV
  have hSe : ∑ j, ∑ n ∈ Finset.Ioc (Kj j) K, (1 / (T : ℝ)) ^ n * Bn n =
      ∑ j ∈ S, ∑ n ∈ Finset.Ioc 0 K, (1 / (T : ℝ)) ^ n * Bn n := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ S), ∑ n ∈ Finset.Ioc (Kj j) K,
        (1 / (T : ℝ)) ^ n * Bn n = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have h : j ∉ S := (Finset.mem_filter.mp hj).2
        simp [hKjdef, h]
    rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [hKjdef, hj]
  have h2 := thm_split_second H hH U V _ _ (hR.trans (le_of_eq hRe)) (hS.trans (le_of_eq hSe))
  exact h2.trans (by linarith [hI])

end RoundedClocksExt
