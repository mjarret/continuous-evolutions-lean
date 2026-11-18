/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDriftAssembly

/-!
# The Riemann sum of the kicks (item (11), proof of Theorem `thm:drift`)

In the proof of Theorem `thm:drift` (samples.tex, Section 4) the kick sum becomes `U(T) T^{-1} Σ_l f(l/T)` with
`f(s) = W(s)⁻¹ χ(s) H_φ(s) W(s)`; since `H_φ` commutes with `χ H_φ`, `f' = W⁻¹ (χ H_φ)' W` is bounded independently
of `T`, so the Riemann sum is within `‖(χ H_φ)'‖_∞ / T` of `∫₀¹ f`. `norm_riemann_sub_integral_le` is the Riemann-sum
bound for a function with bounded derivative; `norm_riemann_conj_sub_le` is its conjugated form.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

/-- **Riemann sums.** If `‖g'‖ ≤ L` inside `[0, 1]`, the right-endpoint Riemann sum with `n` cells is within `L/n` of
`∫₀¹ g`. -/
theorem norm_riemann_sub_integral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g g' : ℝ → E} {L : ℝ} (hgc : ContinuousOn g (Icc 0 1))
    (hgd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' s) s) (hL : ∀ s ∈ Ioo (0 : ℝ) 1, ‖g' s‖ ≤ L)
    (n : ℕ) (hn : 0 < n) :
    ‖(1 / (n : ℝ)) • ∑ l ∈ Finset.range n, g (((l : ℝ) + 1) / n) - ∫ s in (0 : ℝ)..1, g s‖ ≤ L / n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set a : ℕ → ℝ := fun k ↦ (k : ℝ) / n with ha
  have hak : ∀ k ≤ n, a k ∈ Icc (0 : ℝ) 1 := fun k hk ↦
    ⟨div_nonneg (Nat.cast_nonneg _) hnpos.le, (div_le_one hnpos).mpr (by exact_mod_cast hk)⟩
  have hsub : ∀ k < n, Icc (a k) (a (k + 1)) ⊆ Icc (0 : ℝ) 1 := fun k hk ↦
    Icc_subset_Icc (hak k hk.le).1 (hak (k + 1) hk).2
  have hlen : ∀ k, a (k + 1) - a k = 1 / n := fun k ↦ by
    simp only [ha]; push_cast; field_simp; ring
  have hle : ∀ k, a k ≤ a (k + 1) := fun k ↦ by
    have := hlen k; have : (0 : ℝ) ≤ 1 / n := by positivity
    linarith
  have hint : ∀ k < n, IntervalIntegrable g MeasureTheory.volume (a k) (a (k + 1)) := fun k hk ↦
    (hgc.mono ((uIcc_of_le (hle k)).subset.trans (hsub k hk))).intervalIntegrable
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := n) hint
  have ha0 : a 0 = 0 := by simp [ha]
  have han : a n = 1 := by simp [ha, hnpos.ne']
  rw [ha0, han] at hsplit
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL (1 / 2) ⟨by norm_num, by norm_num⟩)
  have hterm : ∀ k ∈ Finset.range n,
      ‖(1 / (n : ℝ)) • g (((k : ℝ) + 1) / n) - ∫ s in a k..a (k + 1), g s‖ ≤ L / n * (1 / n) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hconst : (1 / (n : ℝ)) • g (((k : ℝ) + 1) / n) = ∫ _ in a k..a (k + 1), g (a (k + 1)) := by
      rw [intervalIntegral.integral_const, hlen]
      congr 2
      simp only [ha]; push_cast; ring
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hint k hk')]
    have hb : ∀ s ∈ Set.uIoc (a k) (a (k + 1)), ‖g (a (k + 1)) - g s‖ ≤ L / n := by
      intro s hs
      rw [uIoc_of_le (hle k)] at hs
      have hIoo : ∀ t ∈ Ioo s (a (k + 1)), t ∈ Ioo (0 : ℝ) 1 := fun t ht ↦
        ⟨(hak k hk'.le).1.trans_lt (hs.1.trans ht.1), ht.2.trans_le (hak (k + 1) hk').2⟩
      have hmv := norm_sub_le_integral_off_countable (f := g) (B := fun _ ↦ L) ∅ Set.countable_empty hs.2
        (hgc.mono ((Icc_subset_Icc_left hs.1.le).trans (hsub k hk')))
        (fun t ht _ ↦ (hgd t (hIoo t ht)).differentiableAt)
        (fun t ht _ ↦ by rw [(hgd t (hIoo t ht)).deriv]; exact hL t (hIoo t ht))
        intervalIntegrable_const
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmv
      calc ‖g (a (k + 1)) - g s‖ ≤ (a (k + 1) - s) * L := hmv
        _ ≤ (1 / n) * L := by
            apply mul_le_mul_of_nonneg_right _ hL0
            linarith [hs.1, hlen k]
        _ = L / n := by ring
    have := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rwa [abs_of_nonneg (sub_nonneg.mpr (hle k)), hlen] at this
  rw [← hsplit, Finset.smul_sum, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ k ∈ Finset.range n, L / n * (1 / n) := norm_sum_le_of_le _ hterm
    _ = L / n := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **The Riemann sum of the kicks.** If `∂_s W = −iT G W`, `W` unitary, `[G, K] = 0` and `‖K'‖ ≤ L` inside `[0, 1]`,
then `‖n⁻¹ Σ_l W⁻¹ K W ((l+1)/n) − ∫₀¹ W⁻¹ K W‖ ≤ L/n`, independently of `T`. -/
theorem norm_riemann_conj_sub_le {W G K K' : ℝ → 𝕄} {T L : ℝ} (hWc : ContinuousOn W (Icc 0 1))
    (hWu : ∀ s ∈ Icc (0 : ℝ) 1, star (W s) * W s = 1)
    (hWd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt W (-((T : ℂ) * I) • (G s * W s)) s)
    (hG : ∀ s ∈ Ioo (0 : ℝ) 1, (G s).IsHermitian) (hKc : ContinuousOn K (Icc 0 1))
    (hKd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt K (K' s) s) (hGK : ∀ s ∈ Ioo (0 : ℝ) 1, G s * K s - K s * G s = 0)
    (hL : ∀ s ∈ Ioo (0 : ℝ) 1, ‖K' s‖ ≤ L) (n : ℕ) (hn : 0 < n) :
    ‖(1 / (n : ℝ)) • ∑ l ∈ Finset.range n, star (W (((l : ℝ) + 1) / n)) * K (((l : ℝ) + 1) / n) *
        W (((l : ℝ) + 1) / n) - ∫ s in (0 : ℝ)..1, star (W s) * K s * W s‖ ≤ L / n := by
  refine norm_riemann_sub_integral_le (g := fun s ↦ star (W s) * K s * W s)
    (g' := fun s ↦ star (W s) * K' s * W s) ((hWc.star.mul hKc).mul hWc) (fun s hs ↦ ?_)
    (fun s hs ↦ (norm_star_mul_mul_le (hWu s (Ioo_subset_Icc_self hs))).trans (hL s hs)) n hn
  have h := hasDerivAt_conj_evol (hWd s hs) (hG s hs) (hKd s hs)
  rwa [hGK s hs, Matrix.mul_zero, Matrix.zero_mul, smul_zero, add_zero] at h

/-- Ordered products of co-isometries are co-isometries. -/
theorem orderedProd_mul_star (E : ℕ → 𝕄) (hE : ∀ j, E j * star (E j) = 1) :
    ∀ n, orderedProd n (fun j : Fin n ↦ E j) * star (orderedProd n (fun j : Fin n ↦ E j)) = 1
  | 0 => by simp [orderedProd]
  | n + 1 => by
    have ih := orderedProd_mul_star E hE n
    have h1 : orderedProd (n + 1) (fun j : Fin (n + 1) ↦ E j) = E n * orderedProd n (fun j : Fin n ↦ E j) := rfl
    rw [h1, Matrix.star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (orderedProd n _), ih, Matrix.one_mul, hE]

/-- **The kicks in half-step form.** If `E_j = h_j h_j` with `h_j` unitary and every kick `k_j` commutes with its
`h_j`, then `Σ_l (Π_{j>l} E_j) k_l (Π_{j≤l} E_j) = Σ_l (V Q_l⁻¹) k_l Q_l` with `V = Π_j E_j` and the partial products
`Q_l = h_l Π_{j<l} E_j` (samples.tex, Section 4: the half steps on either side of the kick). -/
theorem kickSum_eq_sum_halfstep (E h k : ℕ → 𝕄) (hE : ∀ j, E j = h j * h j)
    (hh : ∀ j, star (h j) * h j = 1) (hhk : ∀ j, h j * k j = k j * h j) :
    ∀ n, kickSum n (fun j : Fin n ↦ E j) (fun j : Fin n ↦ k j) =
      ∑ l ∈ Finset.range n, (orderedProd n (fun j : Fin n ↦ E j) *
        star (h l * orderedProd l (fun j : Fin l ↦ E j))) * k l * (h l * orderedProd l (fun j : Fin l ↦ E j))
  | 0 => by simp [kickSum]
  | n + 1 => by
    have hh' : ∀ j, h j * star (h j) = 1 := fun j ↦ mul_eq_one_comm.mp (hh j)
    have hEu : ∀ j, E j * star (E j) = 1 := fun j ↦ by
      rw [hE, Matrix.star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (h j) (star (h j)), hh', Matrix.one_mul, hh']
    have ih := kickSum_eq_sum_halfstep E h k hE hh hhk n
    set Q' := orderedProd n (fun j : Fin n ↦ E j) with hQ'
    have hk1 : kickSum (n + 1) (fun j : Fin (n + 1) ↦ E j) (fun j : Fin (n + 1) ↦ k j) =
        E n * kickSum n (fun j : Fin n ↦ E j) (fun j : Fin n ↦ k j) +
          k n * orderedProd (n + 1) (fun j : Fin (n + 1) ↦ E j) := rfl
    have hp1 : orderedProd (n + 1) (fun j : Fin (n + 1) ↦ E j) = E n * Q' := rfl
    have hPu : Q' * star Q' = 1 := orderedProd_mul_star E hEu n
    rw [hk1, ih, Finset.sum_range_succ, hp1, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [Matrix.mul_assoc]
    · rw [Matrix.star_mul, hE n]
      calc k n * (h n * h n * Q') = h n * k n * h n * Q' := by rw [hhk]; simp only [Matrix.mul_assoc]
        _ = (h n * h n * Q' * (star Q' * star (h n))) * k n * (h n * Q') := by
            rw [show h n * h n * Q' * (star Q' * star (h n)) = h n by
              rw [Matrix.mul_assoc (h n * h n), ← Matrix.mul_assoc Q', hPu, Matrix.one_mul, Matrix.mul_assoc,
                hh', Matrix.mul_one]]
            simp only [Matrix.mul_assoc]

end RoundedClocksExt
