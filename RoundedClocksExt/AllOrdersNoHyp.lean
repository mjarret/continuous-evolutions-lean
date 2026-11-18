/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersL1

/-!
# No spectral hypothesis (resonance.tex, Corollary `nohyp`)

* `exists_free_arc`: `d` real numbers leave a free arc of length `2π/d` modulo `2π`: there is `θ` with
  `|λ_p - θ - 2πm| ≥ π/d` for every `p` and every integer `m` (pigeonhole on the `d` arcs of length
  `2π/d` starting at `λ_0`; the arc containing `λ_0` in its left end is never blocked by `λ_0`).
* `abs_eigenvalues_sub_shift_ge`: the free arc survives a perturbation of norm `η` with margin `ρ - η`,
  by Weyl's inequality of the earlier paper (`UnitaryProducts.abs_eigenvalues_sub_le`, cited).
* `exists_window_of_free`: a margin `ρ` around `θ + 2πℤ` gives the window `[θ + ρ, θ + 2π - ρ]` of the
  arc condition (every eigenvalue moved by a multiple of `2π` into it).
* `cor_nohyp_windows`: **the windows of Corollary `nohyp`.** If `H ∈ C^1([0,1])` is Hermitian with
  `‖H'‖ ≤ L` and `L/T ≤ π/(2d)`, then every cell `I_j` has a constant window `[a_j, a_j + 2π - π/d]`
  containing, modulo `2π`, every eigenvalue of every `H(s)`, `s ∈ I_j`.
* `cor_nohyp_cells`: **Corollary `nohyp`, cell-propagator form.** With per-cell folds `F_j` of `H` whose
  spectrum lies in such windows (width `2π - π/d`) on `I_j` and whose derivatives are bounded by `b`,
  `‖∏ P_j(1/2) - ∏ e^{-iH(j/T)}‖ ≤ T^{-K} C_K(2π - π/d, b)` (Proposition `switch` and
  `T^{-1} Σ_j ≤ max_j`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **A free arc of length `2π/d`.** For `d ≥ 1` real numbers `λ_p` there is `θ` with
`|λ_p - θ - 2πm| ≥ π/d` for all `p` and all integers `m`. -/
theorem exists_free_arc (hd : 0 < d) (lam : Fin d → ℝ) :
    ∃ θ : ℝ, ∀ p (m : ℤ), π / d ≤ |lam p - θ - 2 * π * m| := by
  set i0 : Fin d := ⟨0, hd⟩
  set x := lam i0
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  set δ : ℝ := 2 * π / d with hδdef
  have hδ : 0 < δ := by positivity
  have h2π : (0 : ℝ) < 2 * π := by positivity
  set n : Fin d → ℤ := fun p ↦ ⌊(lam p - x) / (2 * π)⌋ with hn
  set z : Fin d → ℝ := fun p ↦ lam p - x - 2 * π * n p with hz
  have hz0 : ∀ p, 0 ≤ z p := by
    intro p
    have h := Int.floor_le ((lam p - x) / (2 * π))
    rw [le_div_iff₀ h2π] at h
    simp only [hz, hn]
    linarith
  have hz1 : ∀ p, z p < 2 * π := by
    intro p
    have h := Int.lt_floor_add_one ((lam p - x) / (2 * π))
    rw [div_lt_iff₀ h2π] at h
    simp only [hz, hn]
    linarith
  have hzi0 : z i0 = 0 := by simp [hz, hn, x]
  set B : Finset ℕ := (Finset.univ.erase i0).image (fun p ↦ ⌊z p / δ⌋.toNat) with hB
  have hBc : B.card < d := by
    refine Finset.card_image_le.trans_lt ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨k, hk, hkB⟩ : ∃ k ∈ Finset.range d, k ∉ B := by
    by_contra hcon
    push_neg at hcon
    have h := Finset.card_le_card (fun k hk ↦ hcon k hk : Finset.range d ⊆ B)
    rw [Finset.card_range] at h
    omega
  refine ⟨x + δ * k + δ / 2, fun p m ↦ ?_⟩
  have hk' : (k : ℝ) + 1 ≤ d := by
    have := Finset.mem_range.mp hk
    exact_mod_cast this
  have hδd : δ * d = 2 * π := by rw [hδdef]; field_simp
  have hπ : π / d = δ / 2 := by rw [hδdef]; field_simp
  rw [hπ]
  have e : lam p - (x + δ * k + δ / 2) - 2 * π * m =
      (z p - (δ * k + δ / 2)) - 2 * π * ((m - n p : ℤ) : ℝ) := by
    simp only [hz]; push_cast; ring
  rw [e]
  have hnot : z p ≤ δ * k ∨ δ * (k + 1) ≤ z p := by
    by_cases hp : p = i0
    · left; rw [hp, hzi0]; positivity
    · by_contra hcon
      push_neg at hcon
      obtain ⟨h1, h2⟩ := hcon
      apply hkB
      rw [Finset.mem_image]
      refine ⟨p, Finset.mem_erase.mpr ⟨hp, Finset.mem_univ _⟩, ?_⟩
      have : ⌊z p / δ⌋ = (k : ℤ) := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor
        · rw [le_div_iff₀ hδ]; linarith
        · rw [div_lt_iff₀ hδ]; linarith
      rw [this, Int.toNat_natCast]
  have hc1 : 0 ≤ δ * k := by positivity
  have hc2 : δ * k + δ / 2 ≤ 2 * π - δ / 2 := by
    have : δ * k ≤ δ * (d - 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
    nlinarith
  set j : ℤ := m - n p
  rcases lt_trichotomy j 0 with hj | hj | hj
  · have hj' : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    have : 2 * π * (j : ℝ) ≤ 2 * π * (-1) := mul_le_mul_of_nonneg_left hj' h2π.le
    exact le_abs.mpr (Or.inl (by linarith [hz0 p]))
  · rw [hj]
    push_cast
    rcases hnot with h | h
    · exact le_abs.mpr (Or.inr (by linarith))
    · exact le_abs.mpr (Or.inl (by linarith))
  · have hj' : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    have : 2 * π * 1 ≤ 2 * π * (j : ℝ) := mul_le_mul_of_nonneg_left hj' h2π.le
    exact le_abs.mpr (Or.inr (by linarith [hz1 p]))

/-- The free arc survives a perturbation (Weyl's inequality of the earlier paper). -/
theorem abs_eigenvalues_sub_shift_ge {A B : 𝕄} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {θ ρ η : ℝ} (hfree : ∀ p (m : ℤ), ρ ≤ |hA.eigenvalues p - θ - 2 * π * m|)
    (hη : ‖A - B‖ ≤ η) : ∀ p (m : ℤ), ρ - η ≤ |hB.eigenvalues p - θ - 2 * π * m| := by
  intro p m
  have hW := (UnitaryProducts.abs_eigenvalues_sub_le hA hB p).trans hη
  have h1 := hfree p m
  have h2 : |hA.eigenvalues p - θ - 2 * π * m| ≤
      |hA.eigenvalues p - hB.eigenvalues p| + |hB.eigenvalues p - θ - 2 * π * m| := by
    have := abs_add_le (hA.eigenvalues p - hB.eigenvalues p) (hB.eigenvalues p - θ - 2 * π * m)
    rwa [show hA.eigenvalues p - hB.eigenvalues p + (hB.eigenvalues p - θ - 2 * π * m) =
      hA.eigenvalues p - θ - 2 * π * m by ring] at this
  linarith

/-- A margin `ρ` around `θ + 2πℤ` gives the window `[θ + ρ, θ + 2π - ρ]`. -/
theorem exists_window_of_free {μ θ ρ : ℝ}
    (hfree : ∀ m : ℤ, ρ ≤ |μ - θ - 2 * π * m|) :
    ∃ k : ℤ, μ - 2 * π * k ∈ Icc (θ + ρ) (θ + ρ + (2 * π - 2 * ρ)) := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  set k : ℤ := ⌊(μ - θ) / (2 * π)⌋ with hk
  have hk0 := Int.floor_le ((μ - θ) / (2 * π))
  have hk1 := Int.lt_floor_add_one ((μ - θ) / (2 * π))
  rw [le_div_iff₀ h2π] at hk0
  rw [div_lt_iff₀ h2π] at hk1
  rw [← hk] at hk0 hk1
  refine ⟨k, ?_, ?_⟩
  · have h := hfree k
    rw [abs_of_nonneg (by linarith)] at h
    linarith
  · have h := hfree (k + 1)
    push_cast at h
    rw [abs_of_neg (by linarith)] at h
    linarith

/-- **The windows of Corollary `nohyp`.** For `H ∈ C^1([0,1])` Hermitian with `‖H'‖ ≤ L` and
`L/T ≤ π/(2d)`, each cell `I_j` has a constant window `[a_j, a_j + (2π - π/d)]` that contains, modulo
`2π`, every eigenvalue of `H(s)` for every `s ∈ I_j`. -/
theorem cor_nohyp_windows [NeZero d] (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hsm : ContDiffOn ℝ 1 H (Icc 0 1)) {L : ℝ}
    (hL : ∀ y ∈ Icc (0 : ℝ) 1, ‖derivWithin H (Icc 0 1) y‖ ≤ L) (T : ℕ) (hT : 2 ≤ T)
    (hLT : L / T ≤ π / (2 * d)) (j : Fin (T - 1)) :
    ∃ a : ℝ, ∀ s (hs : s ∈ cellInt T j) p, ∃ k : ℤ,
      (hH s (Ioo_subset_Icc_self (cellInt_subset_Ioo hT j.isLt hs))).eigenvalues p - 2 * π * k ∈
        Icc a (a + (2 * π - π / d)) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by linarith
  have hsub : cellInt T j ⊆ Icc (0 : ℝ) 1 := (cellInt_subset_Ioo hT j.isLt).trans Ioo_subset_Icc_self
  set s0 := cellSample T j with hs0
  have hs0mem : s0 ∈ cellInt T j := by
    unfold cellInt
    have : (0 : ℝ) < 1 / (2 * T) := by positivity
    constructor <;> linarith
  have hs0I : s0 ∈ Icc (0 : ℝ) 1 := hsub hs0mem
  have hA := hH s0 hs0I
  obtain ⟨θ, hθ⟩ := exists_free_arc (Nat.pos_of_ne_zero (NeZero.ne d)) hA.eigenvalues
  refine ⟨θ + π / (2 * d), fun s hs p ↦ ?_⟩
  have hsI := hsub hs
  have hB := hH s hsI
  -- `‖H(s) - H(s₀)‖ ≤ L/(2T) ≤ π/(4d)`
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 (by norm_num))
  have hdist : ‖s - s0‖ ≤ 1 / (2 * T) := by
    unfold cellInt at hs
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hs.1, hs.2]
  have hmv := Convex.norm_image_sub_le_of_norm_derivWithin_le
    (hsm.differentiableOn (by norm_num)) hL (convex_Icc 0 1) hs0I hsI
  have hη : ‖H s0 - H s‖ ≤ π / (4 * d) := by
    rw [norm_sub_rev]
    refine hmv.trans ?_
    calc L * ‖s - s0‖ ≤ L * (1 / (2 * T)) := mul_le_mul_of_nonneg_left hdist hL0
      _ = (L / T) / 2 := by field_simp
      _ ≤ (π / (2 * d)) / 2 := by linarith
      _ = π / (4 * d) := by field_simp; ring
  have hfree := abs_eigenvalues_sub_shift_ge hA hB hθ hη p
  have hρ : π / (2 * d) ≤ π / d - π / (4 * d) := by
    rw [div_sub_div _ _ hdpos.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos Real.pi_pos (mul_pos hdpos hdpos)]
  obtain ⟨k, hk⟩ := exists_window_of_free (fun m ↦ hρ.trans (hfree m))
  refine ⟨k, ?_⟩
  have e : θ + π / (2 * d) + (2 * π - 2 * (π / (2 * d))) = θ + π / (2 * d) + (2 * π - π / d) := by
    field_simp
  rw [← e]
  exact hk

/-- **Corollary `nohyp` of resonance.tex, cell-propagator form.** Let the per-cell folds `F_j` of `H`
(at the samples) have spectrum in windows `[a_j, a_j + (2π - π/d)]` on the cells — which exist by
`cor_nohyp_windows` when `‖H'‖/T ≤ π/(2d)` — be `C^{K+1}` there with `‖F_j^{(m)}‖ ≤ b`, and let `P_j`
be the cell propagators of their corrected Hamiltonians built on the cells. Then
`‖∏ P_j(1/2) - ∏ e^{-iH(j/T)}‖ ≤ T^{-K} C_K(2π - π/d, b)`. -/
theorem cor_nohyp_cells [NeZero d] (K : ℕ) (H : ℝ → 𝕄) (T : ℕ) (hT : 2 ≤ T)
    (F Q : Fin (T - 1) → ℝ → 𝕄) (a : Fin (T - 1) → ℝ) {b : ℝ} (hb0 : 0 ≤ b)
    (hF : ∀ j : Fin (T - 1), ∀ s ∈ cellInt T j, (F j s).IsHermitian)
    (hwin : ∀ (j : Fin (T - 1)) s (hs : s ∈ cellInt T j) p,
      (hF j s hs).eigenvalues p ∈ Icc (a j) (a j + (2 * π - π / d)))
    (hsm : ∀ j : Fin (T - 1), ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) (F j) (cellInt T j))
    (hb : ∀ j : Fin (T - 1), ∀ m, 1 ≤ m → m ≤ K + 1 → ∀ y ∈ cellInt T j,
      ‖iteratedDerivWithin m (F j) (cellInt T j) y‖ ≤ b)
    (hfold : ∀ j : Fin (T - 1), H (cellSample T j) =
      F j (cellSample T j) + ((2 * π : ℝ) : ℂ) • Q j (cellSample T j))
    (hFQ : ∀ j : Fin (T - 1), Commute (F j (cellSample T j)) (Q j (cellSample T j)))
    (hQ : ∀ j : Fin (T - 1), NormedSpace.exp ((2 * π * I : ℂ) • Q j (cellSample T j)) = 1)
    (P : Fin (T - 1) → ℝ → 𝕄) (hPc : ∀ j, ContinuousOn (P j) (Icc (-1 / 2 : ℝ) (1 / 2)))
    (hP0 : ∀ j, P j (-1 / 2) = 1)
    (hP : ∀ j, ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt (P j)
      (-I • (corrGen (F j) (PhiOn (cellInt T j) (F j)) K (1 / T)
        (cellSample T j + (1 / T) * τ) * P j τ)) τ) :
    ‖orderedProd (T - 1) (fun j ↦ P j (1 / 2)) -
        orderedProd (T - 1) (fun j ↦ evol (H (cellSample T j)) 1)‖ ≤
      (1 / (T : ℝ)) ^ K * locConst K (2 * π - π / d) b := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by linarith
  have hw : 2 * π - π / d < 2 * π := by
    have : 0 < π / d := by positivity
    linarith
  have hw0 : 0 ≤ 2 * π - π / d := by
    have : π / d ≤ π := by
      rw [div_le_iff₀ hdpos]
      have : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
      nlinarith [Real.pi_pos]
    linarith [Real.pi_pos]
  have h := prop_switch K H T hT F Q (fun _ ↦ 2 * π - π / d) (fun _ ↦ b) (fun _ ↦ hw) (fun _ ↦ hw0)
    (fun _ ↦ hb0) hF (fun j s hs p q ↦ by
      have hp := hwin j s hs p
      have hq := hwin j s hs q
      rw [abs_le]
      constructor <;> linarith [hp.1, hp.2, hq.1, hq.2])
    hsm hb hfold hFQ hQ P hPc hP0 hP
  refine h.trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub (by omega), Nat.cast_one]
  have hC := locConst_nonneg K (2 * π - π / d) b
  have hfac : ((T : ℝ) - 1) * (1 / T) ≤ 1 := by
    rw [← div_eq_mul_one_div, div_le_one hTpos]; linarith
  have hε0 : (0 : ℝ) ≤ 1 / T := by positivity
  calc (1 / (T : ℝ)) ^ (K + 1) * (((T : ℝ) - 1) * locConst K (2 * π - π / d) b)
      = (1 / (T : ℝ)) ^ K * locConst K (2 * π - π / d) b * (((T : ℝ) - 1) * (1 / T)) := by ring
    _ ≤ (1 / (T : ℝ)) ^ K * locConst K (2 * π - π / d) b * 1 :=
        mul_le_mul_of_nonneg_left hfac (mul_nonneg (pow_nonneg hε0 _) hC)
    _ = (1 / (T : ℝ)) ^ K * locConst K (2 * π - π / d) b := mul_one _

end RoundedClocksExt
