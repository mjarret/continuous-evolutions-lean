/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersMajorant

/-!
# Gevrey bounds for the corrections: the weighted Dyson majorant

For a generator family with weighted bounds `‖g_m(σ)‖ t^m ≤ G_m` on the cell, the Dyson coefficients obey
`‖U_q(τ)‖ t^q ≤ D_q`, where `D` is the scalar Dyson recursion `D₀ = 1`, `D_{q+1} = Σ_{m ≤ q} G_{m+1} D_{q-m}`
(`dysonMaj`, `norm_dysonG_mul_pow_le`). The Gevrey bookkeeping then separates the factorials
(`dysonMaj_le_factorial`: `G_m ≤ m! g_m` ⇒ `D_q ≤ q! D_q(g)`) and bounds the partial sums of the generating
function (`dysonMaj_partial_sum_le`: `Σ_{q ≤ Q} D_q(g) x^q ≤ 1/(1 - Σ_{m=1}^{Q} g_m x^m)`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator
open Complex Set

noncomputable section

namespace RoundedClocksExt

/-- The scalar Dyson recursion: `D₀ = 1`, `D_{q+1} = Σ_{m ≤ q} G_{m+1} D_{q-m}`. -/
def dysonMaj (G : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | q + 1 => ∑ m ∈ Finset.range (q + 1), G (m + 1) * dysonMaj G (q - m)
decreasing_by all_goals first | omega | (simp_wf; omega)

theorem dysonMaj_zero (G : ℕ → ℝ) : dysonMaj G 0 = 1 := by rw [dysonMaj]

theorem dysonMaj_succ (G : ℕ → ℝ) (q : ℕ) :
    dysonMaj G (q + 1) = ∑ m ∈ Finset.range (q + 1), G (m + 1) * dysonMaj G (q - m) := by
  rw [dysonMaj]

theorem dysonMaj_nonneg {G : ℕ → ℝ} (hG : ∀ m, 1 ≤ m → 0 ≤ G m) : ∀ q, 0 ≤ dysonMaj G q := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    cases q with
    | zero => rw [dysonMaj_zero]; exact zero_le_one
    | succ q =>
      rw [dysonMaj_succ]
      exact Finset.sum_nonneg fun m hm ↦
        mul_nonneg (hG _ (by omega)) (ih _ (by have := Finset.mem_range.mp hm; omega))

/-- `D_q` depends only on `G_1, …, G_q`. -/
theorem dysonMaj_congr {G G' : ℕ → ℝ} {Q : ℕ} (hGG' : ∀ m, 1 ≤ m → m ≤ Q → G m = G' m) :
    ∀ q, q ≤ Q → dysonMaj G q = dysonMaj G' q := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro hq
    cases q with
    | zero => rw [dysonMaj_zero, dysonMaj_zero]
    | succ q =>
      rw [dysonMaj_succ, dysonMaj_succ]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm' := Finset.mem_range.mp hm
      rw [hGG' _ (by omega) (by omega), ih _ (by omega) (by omega)]

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **The weighted Dyson bound.** If `‖g_m(σ)‖ t^m ≤ G_m` on the cell for `m ≥ 1` (`t ≥ 0`), then
`‖U_q(τ)‖ t^q ≤ D_q` on the cell. -/
theorem norm_dysonG_mul_pow_le {g : ℕ → ℝ → 𝕄} (hg : ∀ m, Continuous (g m)) {G : ℕ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hG : ∀ m, 1 ≤ m → ∀ σ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖g m σ‖ * t ^ m ≤ G m) :
    ∀ q, ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖dysonG g q τ‖ * t ^ q ≤ dysonMaj G q := by
  have hG0 : ∀ m, 1 ≤ m → 0 ≤ G m := fun m hm ↦
    (mul_nonneg (norm_nonneg _) (pow_nonneg ht m)).trans (hG m hm 0 (by norm_num))
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro τ hτ
    cases q with
    | zero =>
      rw [dysonG_zero, dysonMaj_zero, pow_zero, mul_one]
      exact norm_one_le'
    | succ q =>
      rw [dysonG_succ, norm_smul, norm_neg, Complex.norm_I, one_mul, dysonMaj_succ]
      have hle : ∀ σ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
          ‖∑ m ∈ Finset.range (q + 1), g (m + 1) σ * dysonG g (q - m) σ‖ * t ^ (q + 1) ≤
            ∑ m ∈ Finset.range (q + 1), G (m + 1) * dysonMaj G (q - m) := by
        intro σ hσ
        refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg ht _)).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hm' := Finset.mem_range.mp hm
        have h1 := hG (m + 1) (by omega) σ hσ
        have h2 := ih (q - m) (by omega) σ hσ
        have hsplit : t ^ (q + 1) = t ^ (m + 1) * t ^ (q - m) := by
          rw [← pow_add]; congr 1; omega
        calc ‖g (m + 1) σ * dysonG g (q - m) σ‖ * t ^ (q + 1)
            ≤ (‖g (m + 1) σ‖ * t ^ (m + 1)) * (‖dysonG g (q - m) σ‖ * t ^ (q - m)) := by
              rw [hsplit]
              have := norm_mul_le (g (m + 1) σ) (dysonG g (q - m) σ)
              have ht' : 0 ≤ t ^ (m + 1) * t ^ (q - m) := by positivity
              nlinarith
          _ ≤ G (m + 1) * dysonMaj G (q - m) :=
              mul_le_mul h1 h2 (by positivity) (hG0 _ (by omega))
      have hcont : Continuous fun σ ↦ ∑ m ∈ Finset.range (q + 1), g (m + 1) σ * dysonG g (q - m) σ :=
        continuous_finset_sum _ fun m _ ↦ (hg (m + 1)).mul (continuous_dysonG hg (q - m))
      have hτ1 : τ - (-1 / 2) ≤ 1 := by linarith [hτ.2]
      have hS0 : 0 ≤ ∑ m ∈ Finset.range (q + 1), G (m + 1) * dysonMaj G (q - m) :=
        Finset.sum_nonneg fun m hm ↦ mul_nonneg (hG0 _ (by omega)) (dysonMaj_nonneg hG0 _)
      rcases eq_or_lt_of_le ht with ht0 | htpos
      · rw [← ht0, zero_pow (Nat.succ_ne_zero _), mul_zero]
        exact hS0
      · have hle' : ∀ σ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
            ‖∑ m ∈ Finset.range (q + 1), g (m + 1) σ * dysonG g (q - m) σ‖ ≤
              (∑ m ∈ Finset.range (q + 1), G (m + 1) * dysonMaj G (q - m)) / t ^ (q + 1) := by
          intro σ hσ
          rw [le_div_iff₀ (pow_pos htpos _)]
          exact hle σ hσ
        have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 / 2 : ℝ)) (b := τ)
          (fun σ hσ ↦ hle' σ (by
            rw [uIoc_of_le hτ.1] at hσ
            exact ⟨hσ.1.le, hσ.2.trans hτ.2⟩))
        rw [abs_of_nonneg (by linarith [hτ.1])] at hint
        have hdiv0 : 0 ≤ (∑ m ∈ Finset.range (q + 1), G (m + 1) * dysonMaj G (q - m)) /
            t ^ (q + 1) := by positivity
        calc ‖∫ σ in (-1 / 2 : ℝ)..τ, ∑ m ∈ Finset.range (q + 1), g (m + 1) σ * dysonG g (q - m) σ‖ *
              t ^ (q + 1)
            ≤ ((∑ m ∈ Finset.range (q + 1), G (m + 1) * dysonMaj G (q - m)) / t ^ (q + 1) *
                (τ - (-1 / 2))) * t ^ (q + 1) := mul_le_mul_of_nonneg_right hint (pow_nonneg ht _)
          _ ≤ ((∑ m ∈ Finset.range (q + 1), G (m + 1) * dysonMaj G (q - m)) / t ^ (q + 1) * 1) *
                t ^ (q + 1) := by gcongr
          _ = ∑ m ∈ Finset.range (q + 1), G (m + 1) * dysonMaj G (q - m) := by
              rw [mul_one, div_mul_cancel₀ _ (pow_pos htpos _).ne']

/-- **Factorials separate:** `G_m ≤ m! g_m` (`m ≥ 1`) ⇒ `D_q(G) ≤ q! D_q(g)`. -/
theorem dysonMaj_le_factorial {G g : ℕ → ℝ} (hG : ∀ m, 1 ≤ m → 0 ≤ G m)
    (hGg : ∀ m, 1 ≤ m → G m ≤ m.factorial * g m) :
    ∀ q, dysonMaj G q ≤ q.factorial * dysonMaj g q := by
  have hg : ∀ m, 1 ≤ m → 0 ≤ g m := fun m hm ↦ by
    have h1 := (hG m hm).trans (hGg m hm)
    have h2 : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    exact nonneg_of_mul_nonneg_right (by linarith) h2
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    cases q with
    | zero => rw [dysonMaj_zero, dysonMaj_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
    | succ q =>
      rw [dysonMaj_succ, dysonMaj_succ, Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm ↦ ?_
      have hm' := Finset.mem_range.mp hm
      have hfac : ((m + 1).factorial : ℝ) * (q - m).factorial ≤ (q + 1).factorial := by
        have h := Nat.factorial_mul_factorial_dvd_factorial_add (m + 1) (q - m)
        rw [show m + 1 + (q - m) = q + 1 by omega] at h
        exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) h
      have h1 := hGg (m + 1) (by omega)
      have h2 := ih (q - m) (by omega)
      have hgm := hg (m + 1) (by omega)
      have hdm := dysonMaj_nonneg hg (q - m)
      calc G (m + 1) * dysonMaj G (q - m)
          ≤ ((m + 1).factorial * g (m + 1)) * ((q - m).factorial * dysonMaj g (q - m)) :=
            mul_le_mul h1 h2 (dysonMaj_nonneg hG _) (by positivity)
        _ = (((m + 1).factorial : ℝ) * (q - m).factorial) * (g (m + 1) * dysonMaj g (q - m)) := by
            ring
        _ ≤ (q + 1).factorial * (g (m + 1) * dysonMaj g (q - m)) := by gcongr

/-- **The generating function:** for `x ≥ 0` with `S = Σ_{m=1}^{Q} g_m x^m < 1`,
`Σ_{q ≤ Q} D_q x^q ≤ 1/(1 - S)`. -/
theorem dysonMaj_partial_sum_le {g : ℕ → ℝ} (hg : ∀ m, 1 ≤ m → 0 ≤ g m) {x : ℝ} (hx : 0 ≤ x)
    (Q : ℕ) (hS : ∑ m ∈ Finset.Icc 1 Q, g m * x ^ m < 1) :
    ∑ q ∈ Finset.range (Q + 1), dysonMaj g q * x ^ q ≤
      1 / (1 - ∑ m ∈ Finset.Icc 1 Q, g m * x ^ m) := by
  set S := ∑ m ∈ Finset.Icc 1 Q, g m * x ^ m with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun m hm ↦
    mul_nonneg (hg m (Finset.mem_Icc.mp hm).1) (pow_nonneg hx m)
  have hpos : 0 < 1 - S := by linarith
  -- `P_k = Σ_{q ≤ k} D_q x^q ≤ 1 + S P_{k-1}`, by induction `P_k ≤ 1/(1-S)` for `k ≤ Q`
  have hstep : ∀ k, k ≤ Q → ∑ q ∈ Finset.range (k + 1), dysonMaj g q * x ^ q ≤ 1 / (1 - S) := by
    intro k
    induction k with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, dysonMaj_zero, pow_zero, mul_one]
      intro _
      rw [le_div_iff₀ hpos]
      linarith
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      -- `Σ_{q ≤ k+1} D_q x^q = 1 + Σ_{q ≤ k} D_{q+1} x^{q+1}`
      rw [Finset.sum_range_succ', dysonMaj_zero, pow_zero, mul_one]
      -- `Σ_{q ≤ k} D_{q+1} x^{q+1} = Σ_{q ≤ k} Σ_{m ≤ q} (g_{m+1} x^{m+1}) (D_{q-m} x^{q-m})`
      have hexp : ∑ q ∈ Finset.range (k + 1), dysonMaj g (q + 1) * x ^ (q + 1) =
          ∑ q ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (q + 1),
            (g (m + 1) * x ^ (m + 1)) * (dysonMaj g (q - m) * x ^ (q - m)) := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [dysonMaj_succ, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm' := Finset.mem_range.mp hm
        have : x ^ (q + 1) = x ^ (m + 1) * x ^ (q - m) := by rw [← pow_add]; congr 1; omega
        rw [this]; ring
      -- reindex as a sum over `m ≤ k`, `j ≤ k - m`, and bound the inner sum by `P_k`
      have hreidx : ∑ q ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (q + 1),
            (g (m + 1) * x ^ (m + 1)) * (dysonMaj g (q - m) * x ^ (q - m)) =
          ∑ m ∈ Finset.range (k + 1), (g (m + 1) * x ^ (m + 1)) *
            ∑ j ∈ Finset.range (k - m + 1), dysonMaj g j * x ^ j := by
        rw [Finset.sum_comm' (t' := Finset.range (k + 1)) (s' := fun m ↦ Finset.Icc m k)
          (h := by
            intro q m; simp only [Finset.mem_range, Finset.mem_Icc]
            constructor <;> rintro ⟨h1, h2⟩ <;> omega)]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Finset.mul_sum]
        have hm' := Finset.mem_range.mp hm
        -- `q ∈ [m, k]` ↔ `j = q - m ∈ [0, k - m]`
        refine Finset.sum_bij' (fun q _ ↦ q - m) (fun j _ ↦ j + m) ?_ ?_ ?_ ?_ ?_
        · intro q hq; simp only [Finset.mem_Icc, Finset.mem_range] at hq ⊢; omega
        · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
        · intro q hq; simp only [Finset.mem_Icc] at hq; show q - m + m = q; omega
        · intro j _; show j + m - m = j; omega
        · intro q _; rfl
      have hP : ∀ m ∈ Finset.range (k + 1),
          ∑ j ∈ Finset.range (k - m + 1), dysonMaj g j * x ^ j ≤ 1 / (1 - S) := by
        intro m hm
        refine le_trans ?_ ih'
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.mpr (by omega)) fun j _ _ ↦
            mul_nonneg (dysonMaj_nonneg hg j) (pow_nonneg hx j)
      have hgx : ∀ m ∈ Finset.range (k + 1), 0 ≤ g (m + 1) * x ^ (m + 1) := fun m _ ↦
        mul_nonneg (hg _ (by omega)) (pow_nonneg hx _)
      have hsumS : ∑ m ∈ Finset.range (k + 1), g (m + 1) * x ^ (m + 1) ≤ S := by
        rw [hSdef]
        have : ∑ m ∈ Finset.range (k + 1), g (m + 1) * x ^ (m + 1) =
            ∑ m ∈ Finset.Icc 1 (k + 1), g m * x ^ m := by
          rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun m ↦ g m * x ^ m) 0 (k + 1) 1]
          rfl
        rw [this]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc_right (by omega)) fun m hm _ ↦
            mul_nonneg (hg m (Finset.mem_Icc.mp hm).1) (pow_nonneg hx m)
      rw [hexp, hreidx, add_comm]
      calc 1 + ∑ m ∈ Finset.range (k + 1), (g (m + 1) * x ^ (m + 1)) *
              ∑ j ∈ Finset.range (k - m + 1), dysonMaj g j * x ^ j
          ≤ 1 + ∑ m ∈ Finset.range (k + 1), (g (m + 1) * x ^ (m + 1)) * (1 / (1 - S)) := by
            gcongr with m hm
            · exact hgx m hm
            · exact hP m hm
        _ = 1 + (∑ m ∈ Finset.range (k + 1), g (m + 1) * x ^ (m + 1)) * (1 / (1 - S)) := by
            rw [Finset.sum_mul]
        _ ≤ 1 + S * (1 / (1 - S)) := by gcongr
        _ = 1 / (1 - S) := by field_simp; ring
  exact hstep Q le_rfl

end RoundedClocksExt
