/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersSamples
public import RoundedClocksExt.AllOrdersNonAliased
public import RoundedClocksExt.AllOrdersApproxInverseJetSpec

/-!
# Optimized samples under non-aliasing (driver 12, target S1)

`samples_one_cell_dimfree` and `samples_global_dimfree` assume the width `‖ad_{H(s)}‖ ≤ w < 2π`. The width
enters their proofs at one place only: the bound `‖S(ad_{H(s)})⁻¹‖ ≤ khatScalar w` on the inverse cell average
used to bound the optimized corrections `γ_n` (`norm_gammaOn_le`). Here that bound is made a hypothesis.

* `norm_gammaOn_le_inv`, `samples_one_cell_of_inv`, `samples_global_of_inv`: the samples theorem with a bound
  `‖S(ad_{H(s)})⁻¹‖ ≤ κ` (for `H` and for `½H`) in place of the width. The constant depends only on `K`, `κ` and
  the jet bound `b`, not on the dimension.
* `isUnit_cellAvgL_half_of_nonAliased`: if `H` is non-aliased, so is `½H` (its eigenvalue differences are
  halved; `x/2 ∈ 2π(ℤ∖0)` forces `x ∈ 4π(ℤ∖0)`).
* `exists_cellAvgInv_bound_of_margin`: in a fixed dimension, on the compact set of Hermitian matrices with
  `‖X‖ ≤ A` and spectral non-aliasing margin `η`, both `‖S(ad_X)⁻¹‖` and `‖S(ad_{X/2})⁻¹‖` are bounded.
* `samples_one_cell_nonaliased`, `samples_global_nonaliased`: the samples theorem under non-aliasing with
  margin `η` and jet bound `A`, `C` chosen before `H` and `T` (it depends on `K`, `d`, `A`, `η`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff Interval
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## The samples bounds with an abstract bound on the inverse cell average -/

/-- The cumulative majorant with `κ ≥ ‖S(ad_H)⁻¹‖` in place of `khatScalar w`. -/
def gammaSumBoundInv (κ b : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => gammaSumBoundInv κ b n +
      κ * ((Real.exp ((n + 1 : ℕ) * b) - 1) + (Real.exp (gammaSumBoundInv κ b n) - 1))

theorem gammaSumBoundInv_nonneg {κ b : ℝ} (hκ0 : 0 ≤ κ) (hb0 : 0 ≤ b) :
    ∀ n, 0 ≤ gammaSumBoundInv κ b n := by
  intro n
  induction n with
  | zero => simp [gammaSumBoundInv]
  | succ n ih =>
    rw [gammaSumBoundInv]
    have h1 : 0 ≤ Real.exp ((n + 1 : ℕ) * b) - 1 := by
      linarith [Real.one_le_exp (mul_nonneg (Nat.cast_nonneg (n + 1)) hb0)]
    have h2 : 0 ≤ Real.exp (gammaSumBoundInv κ b n) - 1 := by linarith [Real.one_le_exp ih]
    have := mul_nonneg hκ0 (add_nonneg h1 h2)
    linarith

/-- **Bounds on the optimized samples from a bound on the inverse cell average:** for `H(s)` Hermitian with
`‖S(ad_{H(s)})⁻¹‖ ≤ κ` and `‖H^{(m)}(s)‖ ≤ b` for `1 ≤ m ≤ n`, `Σ_{l ≤ n} ‖γ_l(s)‖ ≤ gammaSumBoundInv κ b n`. -/
theorem norm_gammaOn_le_inv {D : Set ℝ} {H : ℝ → 𝕄} {s : ℝ} (hHs : (H s).IsHermitian)
    {κ b : ℝ} (hκ0 : 0 ≤ κ) (hb0 : 0 ≤ b) (hκ : ‖cellAvgInv (H s)‖ ≤ κ) :
    ∀ n, (∀ m, 1 ≤ m → m ≤ n → ‖iteratedDerivWithin m H D s‖ ≤ b) →
      ∑ l ∈ Finset.range (n + 1), ‖gammaOn D H l s‖ ≤ gammaSumBoundInv κ b n := by
  intro n
  induction n with
  | zero => intro _; simp [gammaOn_zero, gammaSumBoundInv]
  | succ n ih =>
    intro hb
    have hIH := ih fun m hm1 hm2 ↦ hb m hm1 (by omega)
    rw [Finset.sum_range_succ, gammaSumBoundInv]
    have hc := norm_cellCoeffOn_zero_le (D := D) hHs hb0 (q := n + 1) (by omega) hb
    have hd := norm_sampCoeff_truncGammaOn_le D H hHs (n + 1) (q := n + 1) (by omega) hIH
    have hk : ‖gammaOn D H (n + 1) s‖ ≤ κ *
        ((Real.exp ((n + 1 : ℕ) * b) - 1) + (Real.exp (gammaSumBoundInv κ b n) - 1)) := by
      rw [gammaOn_succ, norm_smul, Complex.norm_I, one_mul]
      exact ((cellAvgInv (H s)).le_opNorm _).trans
        (mul_le_mul hκ ((norm_sub_le _ _).trans (add_le_add hc hd)) (norm_nonneg _) hκ0)
    linarith

/-- **Theorem `vals` (1) with a bound on the inverse cell average in place of the width.** For every `K`,
`κ ≥ 0` and `b ≥ 0` there is `C`, independent of the dimension, such that for every `H ∈ C^{K+1}([0, 1])`
Hermitian with `S(ad_{H(s)})` invertible, `‖S(ad_{H(s)})⁻¹‖ ≤ κ` and `‖H^{(m)}‖ ≤ b` on `[0, 1]`
(`1 ≤ m ≤ K+1`), every sample `s` and `0 < ε ≤ 1/2` with the cell `s + ε[-1/2, 1/2]` inside `[0, 1]`, and every
propagator `P` of `τ ↦ H(s + ετ)` on the cell: `‖e^{-i(H + Σ_{n ≤ K} ε^n γ_n)(s)} - P(1/2)‖ ≤ C ε^{K+1}`. -/
theorem samples_one_cell_of_inv (K : ℕ) {κ b : ℝ} (hκ0 : 0 ≤ κ) (hb0 : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) (H : ℝ → Matrix (Fin d) (Fin d) ℂ),
      (∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) → (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s))) →
      (∀ s ∈ Icc (0 : ℝ) 1, ‖cellAvgInv (H s)‖ ≤ κ) →
      ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1) →
      (∀ j, 1 ≤ j → j ≤ K + 1 → ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin j H (Icc 0 1) y‖ ≤ b) →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      (∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), s + ε * τ ∈ Icc (0 : ℝ) 1) →
      ∀ P : ℝ → Matrix (Fin d) (Fin d) ℂ, ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2)) →
        P (-1 / 2) = 1 →
        (∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt P (-I • (H (s + ε * τ) * P τ)) τ) →
        ‖evol (H s + ∑ n ∈ Finset.Icc 1 K, (ε ^ n) • gammaOn (Icc 0 1) H n s) 1 - P (1 / 2)‖ ≤
          C * ε ^ (K + 1) := by
  set S := gammaSumBoundInv κ b K with hS
  have hS0 : 0 ≤ S := gammaSumBoundInv_nonneg hκ0 hb0 K
  have hKb : 0 ≤ (K : ℝ) * b := mul_nonneg (Nat.cast_nonneg K) hb0
  have he1 : 0 ≤ Real.exp ((K : ℝ) * b) - 1 := by linarith [Real.one_le_exp hKb]
  have he2 : 0 ≤ Real.exp S - 1 := by linarith [Real.one_le_exp hS0]
  refine ⟨b + 2 * (Real.exp ((K : ℝ) * b) - 1) + 2 * (Real.exp S - 1), by positivity, ?_⟩
  intro d H hH hunitAll hκ hsm hb s hs ε hε hεhalf hcell P hPc hP0 hP
  have hHs := hH s hs
  have hunit : IsUnit (cellAvgL (H s)) := hunitAll s hs
  have hε1 : ε < 1 := by linarith
  have hεK : 0 ≤ ε ^ (K + 1) := pow_nonneg hε.le _
  -- the true cell: expansion with every `Φ_l = 0`
  have hA := one_cell_interaction_on_expansion_finite (Φ := 0) (s := s) hH
    (fun l t _ ↦ Matrix.isHermitian_zero) hsm (fun n _ ↦ contDiffOn_const) (M := fun _ ↦ b)
    (B := K * b) hKb
    (fun m hm1 hmK τ hτ ↦ (norm_uCoeffOn_zero_le hHs m hτ).trans (hb m hm1 (by omega) s hs))
    (by simp) (CH := b) (CΦ := fun _ ↦ 0) (fun y hy ↦ hb (K + 1) (by omega) le_rfl y hy)
    (fun n _ y _ ↦ by rw [Pi.zero_apply, iteratedDerivWithin_zero_fun', norm_zero])
    hε.le hε1 hs hcell hPc hP0 (fun τ hτ ↦ by rw [corrGen_zero_family]; exact hP τ hτ)
  simp only [Finset.sum_const_zero, add_zero] at hA
  -- the optimized sample: expansion of the constant generator, exact (η = 0)
  set γt := truncGammaOn (Icc 0 1) H (K + 1) s with hγt
  set Xs : Matrix (Fin d) (Fin d) ℂ := ∑ n ∈ Finset.Icc 1 K, (ε ^ n) • gammaOn (Icc 0 1) H n s with hXs
  set Q : ℝ → Matrix (Fin d) (Fin d) ℂ := fun τ ↦ evol (H s + Xs) (τ + 1 / 2) with hQ
  have hQc : ContinuousOn Q (Icc (-1 / 2 : ℝ) (1 / 2)) :=
    ((continuous_evol' _).comp (continuous_id.add continuous_const)).continuousOn
  have hQ0 : Q (-1 / 2) = 1 := by simp only [hQ]; norm_num [evol_zero]
  have hQ' : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt Q (-I • ((fun _ : ℝ ↦ H s + Xs) τ * Q τ)) τ := by
    intro τ _
    have h := HasDerivAt.comp_add_const τ (1 / 2) (hasDerivAt_evol (H s + Xs) (τ + 1 / 2))
    convert h using 1
    rw [smul_mul_assoc]
  have hu : ContinuousOn (fun τ ↦ conjH (H s) ((H s + Xs) - H s) τ) (Icc (-1 / 2 : ℝ) (1 / 2)) :=
    (continuous_conjH _ _).continuousOn
  have hγb : ∑ l ∈ Finset.range (K + 1), ‖gammaOn (Icc 0 1) H l s‖ ≤ S :=
    norm_gammaOn_le_inv hHs hκ0 hb0 (hκ s hs) K fun m hm1 hm2 ↦ hb m hm1 (by omega) s hs
  have hgM : ∀ m, 1 ≤ m → m ≤ K → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      ‖sampG (H s) γt m τ‖ ≤ ‖γt m‖ := fun m _ _ τ _ ↦ by rw [sampG, norm_conjH hHs]
  have hMB : ∑ m ∈ Finset.range K, ‖γt (m + 1)‖ ≤ S :=
    (sum_norm_truncGammaOn_le _ H (K + 1) s K).trans hγb
  have hsum : ∀ τ : ℝ, ∑ k ∈ Finset.range K,
      conjH (H s) (ε ^ (k + 1) • gammaOn (Icc 0 1) H (k + 1) s) τ =
      ∑ m ∈ Finset.range K, (ε ^ (m + 1)) • sampG (H s) γt (m + 1) τ := fun τ ↦
    Finset.sum_congr rfl fun m hm ↦ by
      have hm' := Finset.mem_range.mp hm
      rw [conjH_real_smul, sampG, hγt, truncGammaOn, if_pos (by omega)]
  have hη : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖conjH (H s) ((H s + Xs) - H s) τ -
      ∑ m ∈ Finset.range K, (ε ^ (m + 1)) • sampG (H s) γt (m + 1) τ‖ ≤ 0 := by
    intro τ _
    rw [add_sub_cancel_left, hXs, conjH_sum, sum_Icc_one, hsum τ, sub_self, norm_zero]
  have hUd : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt (interPict (H s) Q)
      (-I • (conjH (H s) ((H s + Xs) - H s) τ * interPict (H s) Q τ)) τ :=
    fun τ hτ ↦ hasDerivAt_interPict (G := H s) (K := fun _ ↦ H s + Xs) (P := Q) (τ := τ)
      (hQ' τ hτ)
  have hY := one_cell_interaction_gen_expansion_general (continuous_sampG (H s) γt) hS0 hgM hMB
    hε.le hε1 hu hη (continuousOn_interPict _ hQc) (interPict_start _ hQ0) hUd
  simp only [mul_zero, zero_add] at hY
  -- the coefficients agree through order `K`
  have hcoef : ∑ q ∈ Finset.range (K + 1), (ε ^ q) • dysonG (sampG (H s) γt) q (1 / 2) =
      ∑ q ∈ Finset.range (K + 1), (ε ^ q) • cellCoeffOn (Icc 0 1) H 0 q s := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq' := Finset.mem_range.mp hq
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · simp [dysonG_zero, cellCoeffOn, dysonOn]
    · have := sampCoeff_truncGammaOn (Icc 0 1) H hunit K q hq0 (by omega)
      rw [sampCoeff] at this
      rw [this]
  rw [hcoef] at hY
  -- back to the Schrödinger picture
  have hdiff : evol (H s + Xs) 1 - P (1 / 2) =
      evol (H s) (1 / 2) * (interPict (H s) Q (1 / 2) - interPict (H s) P (1 / 2)) *
        evol (H s) (1 / 2) := by
    have h1 := cellProp_sub_evol (H s) Q
    have h2 := cellProp_sub_evol (H s) P
    have hQh : Q (1 / 2) = evol (H s + Xs) 1 := by simp only [hQ]; norm_num
    rw [hQh] at h1
    calc evol (H s + Xs) 1 - P (1 / 2) =
        (evol (H s + Xs) 1 - evol (H s) 1) - (P (1 / 2) - evol (H s) 1) := by abel
      _ = _ := by rw [h1, h2]; noncomm_ring
  have htail : ∀ c : ℝ, 0 ≤ c → c * ε ^ (K + 1) / (1 - ε) ≤ 2 * c * ε ^ (K + 1) := by
    intro c hc
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hc hεK]
  rw [hdiff, norm_evol_mul_mul_evol hHs hHs]
  calc ‖interPict (H s) Q (1 / 2) - interPict (H s) P (1 / 2)‖
      ≤ ‖interPict (H s) Q (1 / 2) -
            ∑ q ∈ Finset.range (K + 1), (ε ^ q) • cellCoeffOn (Icc 0 1) H 0 q s‖ +
        ‖interPict (H s) P (1 / 2) -
            ∑ q ∈ Finset.range (K + 1), (ε ^ q) • cellCoeffOn (Icc 0 1) H 0 q s‖ := by
        rw [← norm_neg (interPict (H s) P (1 / 2) - _)]
        exact (norm_add_le _ _).trans_eq' (by abel_nf)
    _ ≤ (Real.exp S - 1) * ε ^ (K + 1) / (1 - ε) +
        (b * ε ^ (K + 1) + (Real.exp (K * b) - 1) * ε ^ (K + 1) / (1 - ε)) := add_le_add hY hA
    _ ≤ 2 * (Real.exp S - 1) * ε ^ (K + 1) +
        (b * ε ^ (K + 1) + 2 * (Real.exp (K * b) - 1) * ε ^ (K + 1)) := by
        gcongr
        · exact htail _ he2
        · exact htail _ he1
    _ = (b + 2 * (Real.exp ((K : ℝ) * b) - 1) + 2 * (Real.exp S - 1)) * ε ^ (K + 1) := by ring


set_option maxHeartbeats 1600000 in
/-- **Theorem `vals` (2) with a bound on the inverse cell average in place of the width.** For every `K`,
`κ ≥ 0` and `b ≥ 0` there is `C`, independent of the dimension, such that for every `H ∈ C^{K+1}([0, 1])`
Hermitian with `S(ad_{H(s)})` and `S(ad_{H(s)/2})` invertible with inverses of norm `≤ κ` and
`‖H^{(m)}‖ ≤ b` (`1 ≤ m ≤ K + 1`), every integer `T ≥ 2` and every evolution `U` of `t ↦ H(t/T)` on `[0, T]`:
(window) `‖∏_{j=1}^{T-1} e^{-i(H + Σ T^{-n} γ_n)(j/T)} - U(T - 1/2) U(1/2)⋆‖ ≤ C / T^K`, and
(full) with the end factors built from `½H` with `2T` steps at `1/(4T)` and `1 - 1/(4T)`,
`‖E₁ ∏_{j=1}^{T-1} e^{-i(H + Σ T^{-n} γ_n)(j/T)} E₀ - U(T)‖ ≤ C / T^K`. -/
theorem samples_global_of_inv (K : ℕ) {κ b : ℝ} (hκ0 : 0 ≤ κ) (hb0 : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) (H : ℝ → Matrix (Fin d) (Fin d) ℂ),
      (∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) →
      (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s))) → (∀ s ∈ Icc (0 : ℝ) 1, ‖cellAvgInv (H s)‖ ≤ κ) →
      (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (((1 : ℝ) / 2) • H s))) →
      (∀ s ∈ Icc (0 : ℝ) 1, ‖cellAvgInv (((1 : ℝ) / 2) • H s)‖ ≤ κ) →
      ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1) →
      (∀ j, 1 ≤ j → j ≤ K + 1 → ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin j H (Icc 0 1) y‖ ≤ b) →
      ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → Matrix (Fin d) (Fin d) ℂ,
        IsEvolution (fun t ↦ H (t / T)) U 0 T →
        ‖orderedProd (T - 1) (fun j : Fin (T - 1) ↦
              sampExp H K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) -
            U (T - 1 / 2) * star (U (1 / 2))‖ ≤ C / T ^ K ∧
        ‖sampExp (fun t ↦ ((1 : ℝ) / 2) • H t) K (1 / (2 * T)) (1 - 1 / (4 * T)) *
            orderedProd (T - 1) (fun j : Fin (T - 1) ↦
              sampExp H K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) *
            sampExp (fun t ↦ ((1 : ℝ) / 2) • H t) K (1 / (2 * T)) (1 / (4 * T)) - U T‖ ≤
          C / T ^ K := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := samples_one_cell_of_inv K hκ0 hb0
  refine ⟨3 * C₁, by positivity, ?_⟩
  intro d H hH hunit hκ hunit2 hκ2 hsm hb T hT U hU
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  -- the family `½H`
  set H2 : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t ↦ ((1 : ℝ) / 2) • H t with hH2def
  have hH2 : ∀ s ∈ Icc (0 : ℝ) 1, (H2 s).IsHermitian := fun s hs ↦
    isHermitian_real_smul' _ (hH s hs)
  have hsm2 : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H2 (Icc 0 1) := hsm.const_smul _
  have hb2 : ∀ j, 1 ≤ j → j ≤ K + 1 → ∀ y ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin j H2 (Icc 0 1) y‖ ≤ b := by
    intro j hj1 hj2 y hy
    rw [hH2def, iteratedDerivWithin_fun_const_smul_field, norm_smul, Real.norm_eq_abs]
    have := hb j hj1 hj2 y hy
    have h0 := norm_nonneg (iteratedDerivWithin j H (Icc 0 1) y)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  -- the evolution solves its equation at interior times
  have hG : ∀ t ∈ Icc (0 : ℝ) T, (H (t / T)).IsHermitian := fun t ht ↦
    hH _ ⟨div_nonneg ht.1 hTpos.le, (div_le_one hTpos).mpr ht.2⟩
  have hGc : ContinuousOn (fun t ↦ H (t / T)) (Icc (0 : ℝ) T) :=
    hsm.continuousOn.comp (continuous_id.div_const _).continuousOn fun t ht ↦
      ⟨div_nonneg ht.1 hTpos.le, (div_le_one hTpos).mpr ht.2⟩
  have hder := hasDerivAt_of_isEvolution hTpos hG hGc hU
  have hε : (0 : ℝ) < 1 / T := by positivity
  have hεhalf : (1 : ℝ) / T ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hTpos (by norm_num)]; linarith
  have hε2 : (0 : ℝ) < 1 / (2 * T) := by positivity
  have hε2half : (1 : ℝ) / (2 * T) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hpow : (1 / (2 * (T : ℝ))) ^ (K + 1) ≤ (1 / (T : ℝ)) ^ (K + 1) := by
    refine pow_le_pow_left₀ hε2.le ?_ _
    rw [div_le_div_iff₀ (by positivity) hTpos]; linarith
  set δ : ℝ := C₁ * (1 / (T : ℝ)) ^ (K + 1) with hδ
  -- the first half cell: `U(1/2)`
  set P₀ : ℝ → Matrix (Fin d) (Fin d) ℂ := fun σ ↦ U (1 / 4 + σ / 2) with hP₀
  have hA₀ : ‖sampExp H2 K (1 / (2 * T)) (1 / (4 * T)) - U (1 / 2)‖ ≤ δ := by
    have hs : (1 : ℝ) / (4 * T) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
      rw [div_le_one (by positivity)]; linarith⟩
    have hcell : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), 1 / (4 * T) + 1 / (2 * T) * τ ∈ Icc (0 : ℝ) 1 := by
      intro τ hτ
      have e : (1 : ℝ) / (4 * T) + 1 / (2 * T) * τ = (1 / 4 + τ / 2) / T := by
        field_simp
        try ring
      rw [e]
      exact ⟨div_nonneg (by linarith [hτ.1]) hTpos.le, (div_le_one hTpos).mpr (by linarith [hτ.2])⟩
    have hPc : ContinuousOn P₀ (Icc (-1 / 2 : ℝ) (1 / 2)) :=
      hU.1.comp (f := fun σ : ℝ ↦ 1 / 4 + σ / 2)
        (continuous_const.add (continuous_id.div_const _)).continuousOn fun σ hσ ↦ by
        simp only [Set.mem_Icc]; constructor <;> linarith [hσ.1, hσ.2]
    have hP0 : P₀ (-1 / 2) = 1 := by
      simp only [hP₀]; rw [show (1 : ℝ) / 4 + -1 / 2 / 2 = 0 by norm_num]; exact hU.2.1
    have hP' : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
        HasDerivAt P₀ (-I • (H2 (1 / (4 * T) + 1 / (2 * T) * τ) * P₀ τ)) τ := by
      intro τ hτ
      have hmem : (1 : ℝ) / 4 + τ / 2 ∈ Ioo (0 : ℝ) T :=
        ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have h := (hder _ hmem).scomp τ (((hasDerivAt_id τ).div_const 2).const_add (1 / 4))
      have e : (1 : ℝ) / (4 * T) + 1 / (2 * T) * τ = (1 / 4 + τ / 2) / T := by
        field_simp
        try ring
      convert h using 1
      simp only [hH2def, e, smul_mul_assoc]
      rw [smul_comm]
    have := hC₁ d H2 hH2 hunit2 hκ2 hsm2 hb2 _ hs _ hε2 hε2half hcell P₀ hPc hP0 hP'
    have hPhalf : P₀ (1 / 2) = U (1 / 2) := by simp only [hP₀]; norm_num
    rw [hPhalf] at this
    exact this.trans (mul_le_mul_of_nonneg_left hpow hC₁0)
  -- the last half cell: `U(T) U(T - 1/2)⋆`
  set P₁ : ℝ → Matrix (Fin d) (Fin d) ℂ := fun σ ↦ U (T - 1 / 4 + σ / 2) * star (U (T - 1 / 2))
    with hP₁
  have hA₁ : ‖sampExp H2 K (1 / (2 * T)) (1 - 1 / (4 * T)) - U T * star (U (T - 1 / 2))‖ ≤ δ := by
    have hs : (1 : ℝ) - 1 / (4 * T) ∈ Icc (0 : ℝ) 1 := by
      have : (1 : ℝ) / (4 * T) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      exact ⟨by linarith, by linarith [show (0 : ℝ) < 1 / (4 * T) by positivity]⟩
    have e : ∀ τ : ℝ, (1 : ℝ) - 1 / (4 * T) + 1 / (2 * T) * τ = (T - 1 / 4 + τ / 2) / T := by
      intro τ; field_simp; try ring
    have hcell : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
        1 - 1 / (4 * T) + 1 / (2 * T) * τ ∈ Icc (0 : ℝ) 1 := by
      intro τ hτ
      rw [e]
      exact ⟨div_nonneg (by linarith [hτ.1]) hTpos.le, (div_le_one hTpos).mpr (by linarith [hτ.2])⟩
    have hPc : ContinuousOn P₁ (Icc (-1 / 2 : ℝ) (1 / 2)) :=
      (hU.1.comp (f := fun σ : ℝ ↦ (T : ℝ) - 1 / 4 + σ / 2)
        (continuous_const.add (continuous_id.div_const _)).continuousOn fun σ hσ ↦ by
        simp only [Set.mem_Icc]; constructor <;> linarith [hσ.1, hσ.2]).mul
        continuousOn_const
    have hP0 : P₁ (-1 / 2) = 1 := by
      simp only [hP₁]
      rw [show (T : ℝ) - 1 / 4 + -1 / 2 / 2 = T - 1 / 2 by ring]
      exact IsEvolution.mul_star hU _ ⟨by linarith, by linarith⟩
    have hP' : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
        HasDerivAt P₁ (-I • (H2 (1 - 1 / (4 * T) + 1 / (2 * T) * τ) * P₁ τ)) τ := by
      intro τ hτ
      have hmem : (T : ℝ) - 1 / 4 + τ / 2 ∈ Ioo (0 : ℝ) T :=
        ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have h := ((hder _ hmem).scomp τ
        (((hasDerivAt_id τ).div_const 2).const_add ((T : ℝ) - 1 / 4))).mul_const
        (star (U (T - 1 / 2)))
      convert h using 1
      simp only [hP₁, hH2def, e, smul_mul_assoc, mul_assoc]
      rw [smul_comm]
    have := hC₁ d H2 hH2 hunit2 hκ2 hsm2 hb2 _ hs _ hε2 hε2half hcell P₁ hPc hP0 hP'
    have hPhalf : P₁ (1 / 2) = U T * star (U (T - 1 / 2)) := by
      simp only [hP₁]; norm_num
    rw [hPhalf] at this
    exact this.trans (mul_le_mul_of_nonneg_left hpow hC₁0)
  -- the bulk cells
  have hcells : ∀ j : Fin (T - 1),
      ‖sampExp H K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T) - cellOf U j (1 / 2)‖ ≤ δ := by
    intro j
    have hj : (j : ℕ) + 2 ≤ T := by have := j.2; omega
    have hjr : ((j : ℕ) : ℝ) + 2 ≤ T := by exact_mod_cast hj
    have hs : ((((j : ℕ) + 1 : ℕ) : ℝ) / T) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hTpos).mpr (by push_cast; linarith)⟩
    have e : ∀ τ : ℝ, ((((j : ℕ) + 1 : ℕ) : ℝ) / T) + 1 / T * τ = (((j : ℕ) : ℝ) + 1 + τ) / T := by
      intro τ; push_cast; field_simp
    have hcell : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
        ((((j : ℕ) + 1 : ℕ) : ℝ) / T) + 1 / T * τ ∈ Icc (0 : ℝ) 1 := by
      intro τ hτ
      rw [e]
      exact ⟨div_nonneg (by linarith [hτ.1, (Nat.cast_nonneg (j : ℕ) : (0 : ℝ) ≤ (j : ℕ))])
        hTpos.le, (div_le_one hTpos).mpr (by linarith [hτ.2])⟩
    have hP' : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt (cellOf U j)
        (-I • (H ((((j : ℕ) + 1 : ℕ) : ℝ) / T + 1 / T * τ) * cellOf U j τ)) τ := by
      intro τ hτ
      rw [e]
      exact cellOf_hasDerivAt hTpos hG hGc hU (by linarith) τ hτ
    have := hC₁ d H hH hunit hκ hsm hb _ hs _ hε hεhalf hcell (cellOf U j)
      (continuousOn_cellOf hU (by linarith)) (cellOf_start hU ⟨by positivity, by linarith⟩) hP'
    exact this
  -- telescoping
  have hsamp : ∀ j : Fin (T - 1), ‖sampExp H K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)‖ ≤ 1 := by
    intro j
    have hj : (j : ℕ) + 2 ≤ T := by have := j.2; omega
    exact norm_sampExp_le_one hH hunit K _
      ⟨by positivity, (div_le_one hTpos).mpr (by push_cast; exact_mod_cast (by omega : (j : ℕ) + 1 ≤ T))⟩
  have hcell1 : ∀ j : Fin (T - 1), ‖cellOf U j (1 / 2)‖ ≤ 1 := by
    intro j
    have hj : ((j : ℕ) : ℝ) + 2 ≤ T := by exact_mod_cast (show (j : ℕ) + 2 ≤ T by have := j.2; omega)
    exact norm_mul_star_le_one hU ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩
  have hmid := norm_orderedProd_sub_le_mul norm_one_le' (T - 1) _ _ hsamp hcell1 hcells
  have hM1 := (norm_orderedProd_sub_le norm_one_le' (T - 1) _ _ hsamp hcell1).2.1
  have hN := orderedProd_cellOf hU (T - 1) (by
    have : ((T - 1 : ℕ) : ℝ) = T - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [this]; linarith)
  have hTm : (((T - 1 : ℕ) : ℝ) + 1 / 2) = (T : ℝ) - 1 / 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hTm] at hN
  have hA₀1 : ‖sampExp H2 K (1 / (2 * T)) (1 / (4 * T))‖ ≤ 1 :=
    norm_sampExp_le_one hH2 hunit2 K _ ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
  have hB₁1 : ‖U T * star (U (T - 1 / 2))‖ ≤ 1 :=
    norm_mul_star_le_one hU ⟨by linarith, le_rfl⟩ ⟨by linarith, by linarith⟩
  have hN1 : ‖U (T - 1 / 2) * star (U (1 / 2))‖ ≤ 1 :=
    norm_mul_star_le_one hU ⟨by linarith, by linarith⟩ ⟨by norm_num, by linarith⟩
  have hUT : U T = (U T * star (U (T - 1 / 2))) * (U (T - 1 / 2) * star (U (1 / 2))) * U (1 / 2) := by
    have hm1 : (T : ℝ) - 1 / 2 ∈ Icc (0 : ℝ) T := by constructor <;> linarith
    have hm2 : (1 : ℝ) / 2 ∈ Icc (0 : ℝ) T := by constructor <;> linarith
    have h1 : star (U (T - 1 / 2)) * U (T - 1 / 2) = 1 := hU.2.2.1 ((T : ℝ) - 1 / 2) hm1
    have h2 : star (U (1 / 2)) * U (1 / 2) = 1 := hU.2.2.1 (1 / 2) hm2
    calc U T = U T * (star (U (T - 1 / 2)) * U (T - 1 / 2)) *
          (star (U (1 / 2)) * U (1 / 2)) := by rw [h1, h2, mul_one, mul_one]
      _ = _ := by simp only [mul_assoc]
  set A₁ := sampExp H2 K (1 / (2 * T)) (1 - 1 / (4 * T))
  set A₀ := sampExp H2 K (1 / (2 * T)) (1 / (4 * T))
  set M := orderedProd (T - 1) (fun j : Fin (T - 1) ↦ sampExp H K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T))
  set B₁ := U T * star (U (T - 1 / 2))
  set N := U (T - 1 / 2) * star (U (1 / 2))
  set B₀ := U (1 / 2)
  rw [← hN] at hN1
  have hδ0 : 0 ≤ δ := by positivity
  have hcount : (((T - 1 : ℕ) : ℝ)) * δ ≤ ((T : ℝ) - 1) * δ := by
    rw [Nat.cast_sub (by omega)]; simp
  have hfin : ((T : ℝ) + 1) * δ ≤ 3 * C₁ / T ^ K := by
    rw [hδ, one_div, inv_pow, pow_succ, mul_inv]
    have hTK : (0 : ℝ) < (T : ℝ) ^ K := by positivity
    rw [div_eq_mul_inv]
    have : ((T : ℝ) + 1) * (C₁ * (((T : ℝ) ^ K)⁻¹ * (T : ℝ)⁻¹)) =
        C₁ * ((T : ℝ) ^ K)⁻¹ * (((T : ℝ) + 1) / T) := by ring
    rw [this]
    have h3 : ((T : ℝ) + 1) / T ≤ 3 := by rw [div_le_iff₀ hTpos]; linarith
    have hc : 0 ≤ C₁ * ((T : ℝ) ^ K)⁻¹ := by positivity
    calc C₁ * ((T : ℝ) ^ K)⁻¹ * (((T : ℝ) + 1) / T) ≤ C₁ * ((T : ℝ) ^ K)⁻¹ * 3 :=
          mul_le_mul_of_nonneg_left h3 hc
      _ = 3 * C₁ * ((T : ℝ) ^ K)⁻¹ := by ring
  refine ⟨?_, ?_⟩
  · rw [← hN]
    have h3 : ((T : ℝ) - 1) * δ ≤ ((T : ℝ) + 1) * δ := by nlinarith
    exact (hmid.trans hcount).trans (h3.trans hfin)
  rw [hUT, ← hN]
  set N' := orderedProd (T - 1) (fun j : Fin (T - 1) ↦ cellOf U j (1 / 2))
  have hsplit : A₁ * M * A₀ - B₁ * N' * B₀ =
      (A₁ - B₁) * M * A₀ + B₁ * (M - N') * A₀ + B₁ * N' * (A₀ - B₀) := by noncomm_ring
  rw [hsplit]
  calc ‖(A₁ - B₁) * M * A₀ + B₁ * (M - N') * A₀ + B₁ * N' * (A₀ - B₀)‖
      ≤ ‖(A₁ - B₁) * M * A₀‖ + ‖B₁ * (M - N') * A₀‖ + ‖B₁ * N' * (A₀ - B₀)‖ := norm_add₃_le
    _ ≤ δ + ((T : ℝ) - 1) * δ + δ := by
        refine add_le_add_three ?_ ?_ ?_
        · calc ‖(A₁ - B₁) * M * A₀‖ ≤ ‖A₁ - B₁‖ * ‖M‖ * ‖A₀‖ := by
                refine (norm_mul_le _ _).trans ?_; gcongr; exact norm_mul_le _ _
            _ ≤ δ * 1 * 1 := by gcongr
            _ = δ := by ring
        · calc ‖B₁ * (M - N') * A₀‖ ≤ ‖B₁‖ * ‖M - N'‖ * ‖A₀‖ := by
                refine (norm_mul_le _ _).trans ?_; gcongr; exact norm_mul_le _ _
            _ ≤ 1 * (((T : ℝ) - 1) * δ) * 1 :=
                mul_le_mul (mul_le_mul hB₁1 (hmid.trans hcount) (norm_nonneg _) zero_le_one) hA₀1
                  (norm_nonneg _) (mul_nonneg zero_le_one (mul_nonneg (by linarith) hδ0))
            _ = ((T : ℝ) - 1) * δ := by ring
        · calc ‖B₁ * N' * (A₀ - B₀)‖ ≤ ‖B₁‖ * ‖N'‖ * ‖A₀ - B₀‖ := by
                refine (norm_mul_le _ _).trans ?_; gcongr; exact norm_mul_le _ _
            _ ≤ 1 * 1 * δ := by gcongr
            _ = δ := by ring
    _ = ((T : ℝ) + 1) * δ := by ring
    _ ≤ 3 * C₁ / T ^ K := hfin


/-! ## Bounds on the inverse cell average from the non-aliasing margin -/

/-- **Halving keeps non-aliasing.** If no eigenvalue difference of `X` lies in `2π(ℤ ∖ {0})`, then `S(ad_{X/2})`
is invertible: the roots of `ad_{X/2}` are the halved differences, and `x/2 = 2πk` gives `x = 2π(2k)`. -/
theorem isUnit_cellAvgL_half_of_nonAliased {X : 𝕄} (hX : X.IsHermitian) (hna : NonAliased hX) :
    IsUnit (cellAvgL (((1 : ℝ) / 2) • X)) := by
  set U : 𝕄 := (hX.eigenvectorUnitary : 𝕄) with hUdef
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hdiag : diagonal (fun i ↦ ((hX.eigenvalues i / 2 : ℝ) : ℂ)) =
      (((1 : ℝ) / 2 : ℝ) : ℂ) • diagonal (fun i ↦ (hX.eigenvalues i : ℂ)) := by
    ext i j
    simp only [diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> push_cast <;> ring
  have hH : ((1 : ℝ) / 2) • X = U * diagonal (fun i ↦ ((hX.eigenvalues i / 2 : ℝ) : ℂ)) * star U := by
    calc ((1 : ℝ) / 2) • X =
        ((1 : ℝ) / 2) • (U * diagonal (fun i ↦ (hX.eigenvalues i : ℂ)) * star U) := by
          rw [hUdef]
          exact congrArg (fun Y : 𝕄 ↦ ((1 : ℝ) / 2) • Y) (eigen_decomp_of_isHermitian hX)
      _ = _ := by
          rw [hdiag, RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.mul_smul, Matrix.smul_mul]
          rfl
  refine isUnit_cellAvgL_of_cellSinc_ne
    (Killing.Resolution.ofUnitary hUU hUU' fun i ↦ hX.eigenvalues i / 2)
    (Killing.Resolution.ofUnitary_H hUU hUU' _ hH) fun p q hz ↦ ?_
  obtain ⟨k, hk, he⟩ := (cellSinc_eq_zero_iff _).mp hz
  simp only [Killing.Resolution.ofUnitary_μ] at he
  refine hna p q (2 * k) (mul_ne_zero two_ne_zero hk) ?_
  push_cast
  linarith

set_option maxHeartbeats 1600000 in
/-- **A uniform bound on the inverse cell average from the margin** (fixed dimension). For `A` and `η > 0` there
is `κ ≥ 0` such that every Hermitian `X` with `‖X‖ ≤ A` whose eigenvalue differences are at distance `≥ η` from
`2π(ℤ ∖ {0})` has `‖S(ad_X)⁻¹‖ ≤ κ` and `‖S(ad_{X/2})⁻¹‖ ≤ κ`. Proof: these `X` form a compact set (closed by
Weyl, `margin_of_tendsto`; bounded), on which both cell averages are invertible, and `Ring.inverse` is
continuous at units. -/
theorem exists_cellAvgInv_bound_of_margin (A : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ X : 𝕄, ∀ hX : X.IsHermitian, ‖X‖ ≤ A → SpecMargin hX η →
      ‖cellAvgInv X‖ ≤ κ ∧ ‖cellAvgInv (((1 : ℝ) / 2) • X)‖ ≤ κ := by
  set S : Set 𝕄 := {X | ‖X‖ ≤ A ∧ ∃ hX : X.IsHermitian, SpecMargin hX η} with hSdef
  have hunitS : ∀ X ∈ S, IsUnit (cellAvgL X) ∧ IsUnit (cellAvgL (((1 : ℝ) / 2) • X)) := by
    rintro X ⟨-, hX, hm⟩
    have hna := nonAliased_of_margin hX hη hm
    exact ⟨(isUnit_cellAvgL_iff_nonAliased hX).mpr hna, isUnit_cellAvgL_half_of_nonAliased hX hna⟩
  have hclosed : IsClosed S := by
    refine IsSeqClosed.isClosed fun X Y hXS hlim ↦ ?_
    have hc : IsClosed {Z : 𝕄 | star Z = Z} := isClosed_eq continuous_star continuous_id
    have hY : Y.IsHermitian := hc.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ (hXS n).2.1)
    refine ⟨?_, hY, margin_of_tendsto (fun n ↦ (hXS n).2.1) hY (fun n ↦ (hXS n).2.2) hlim⟩
    exact le_of_tendsto' ((continuous_norm.tendsto Y).comp hlim) fun n ↦ (hXS n).1
  have hK : IsCompact S := Metric.isCompact_of_isClosed_isBounded hclosed
    ((Metric.isBounded_closedBall (x := (0 : 𝕄)) (r := A)).subset fun X hX ↦
      mem_closedBall_zero_iff.mpr hX.1)
  have hc1 : ContinuousOn (fun X : 𝕄 ↦ cellAvgInv X) S := fun X hX ↦ by
    have h := NormedRing.inverse_continuousAt (R := Matrix (Fin d) (Fin d) ℂ →L[ℝ] Matrix (Fin d) (Fin d) ℂ)
      (hunitS X hX).1.unit
    rw [IsUnit.unit_spec] at h
    exact (h.comp (contDiff_cellAvgL_mat (d := d)).continuous.continuousAt).continuousWithinAt
  have hc2 : ContinuousOn (fun X : 𝕄 ↦ cellAvgInv (((1 : ℝ) / 2) • X)) S := fun X hX ↦ by
    have h := NormedRing.inverse_continuousAt (R := Matrix (Fin d) (Fin d) ℂ →L[ℝ] Matrix (Fin d) (Fin d) ℂ)
      (hunitS X hX).2.unit
    rw [IsUnit.unit_spec] at h
    have hL : ContinuousAt (fun Y : 𝕄 ↦ cellAvgL (((1 : ℝ) / 2) • Y)) X :=
      ((contDiff_cellAvgL_mat (d := d)).comp
        (contDiff_const_smul ((1 : ℝ) / 2))).continuous.continuousAt
    exact (ContinuousAt.comp (f := fun Y : 𝕄 ↦ cellAvgL (((1 : ℝ) / 2) • Y)) (x := X) h
      hL).continuousWithinAt
  obtain ⟨κ₁, hκ₁⟩ := hK.exists_bound_of_continuousOn (f := fun X : 𝕄 ↦ cellAvgInv X) hc1
  obtain ⟨κ₂, hκ₂⟩ := hK.exists_bound_of_continuousOn
    (f := fun X : 𝕄 ↦ cellAvgInv (((1 : ℝ) / 2) • X)) hc2
  refine ⟨max (max κ₁ κ₂) 0, le_max_right _ _, fun X hX hA hm ↦ ?_⟩
  have hXS : X ∈ S := ⟨hA, hX, hm⟩
  exact ⟨(hκ₁ X hXS).trans ((le_max_left _ _).trans (le_max_left _ _)),
    (hκ₂ X hXS).trans ((le_max_right _ _).trans (le_max_left _ _))⟩

/-! ## The samples theorem under non-aliasing -/

/-- **Theorem `vals` (1) under non-aliasing with margin `η`.** Fix `K`, the dimension `d`, a jet bound `A` and
a margin `η > 0`. There is `C ≥ 0` such that for every `H ∈ C^{K+1}([0, 1])` (nothing is assumed off `[0, 1]`),
Hermitian on `[0, 1]` with every eigenvalue difference of `H(s)` at distance `≥ η` from `2π(ℤ ∖ {0})` and
`‖H^{(m)}‖ ≤ A` on `[0, 1]` for `m ≤ K + 1`, every sample `s` and `0 < ε ≤ 1/2` with the cell
`s + ε[-1/2, 1/2]` inside `[0, 1]`, and every propagator `P` of `τ ↦ H(s + ετ)` on the cell
(`P(1/2) = U(Ts + 1/2 ← Ts - 1/2)` for `ε = 1/T`): `‖e^{-i(H + Σ_{n ≤ K} ε^n γ_n)(s)} - P(1/2)‖ ≤ C ε^{K+1}`. -/
theorem samples_one_cell_nonaliased (K : ℕ) (A : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian),
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1), SpecMargin (hH s hs) η) →
      ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1) →
      (∀ j, j ≤ K + 1 → ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin j H (Icc 0 1) y‖ ≤ A) →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      (∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), s + ε * τ ∈ Icc (0 : ℝ) 1) →
      ∀ P : ℝ → 𝕄, ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2)) →
        P (-1 / 2) = 1 →
        (∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt P (-I • (H (s + ε * τ) * P τ)) τ) →
        ‖evol (H s + ∑ n ∈ Finset.Icc 1 K, (ε ^ n) • gammaOn (Icc 0 1) H n s) 1 - P (1 / 2)‖ ≤
          C * ε ^ (K + 1) := by
  obtain ⟨κ, hκ0, hκ⟩ := exists_cellAvgInv_bound_of_margin (d := d) A hη
  obtain ⟨C, hC0, hC⟩ := samples_one_cell_of_inv K hκ0 (b := max A 0) (le_max_right _ _)
  refine ⟨C, hC0, fun H hH hm hsm hA ↦ hC d H hH
    (fun s hs ↦ (isUnit_cellAvgL_iff_nonAliased _).mpr (nonAliased_of_margin _ hη (hm s hs)))
    (fun s hs ↦ (hκ _ (hH s hs) (by simpa using hA 0 (Nat.zero_le _) s hs) (hm s hs)).1) hsm
    (fun j _ hj2 y hy ↦ (hA j hj2 y hy).trans (le_max_left _ _))⟩

/-- **Theorem `vals` (2) under non-aliasing with margin `η`.** Fix `K`, the dimension `d`, a jet bound `A` and
a margin `η > 0`. There is `C ≥ 0` such that for every `H ∈ C^{K+1}([0, 1])` (nothing assumed off `[0, 1]`),
Hermitian on `[0, 1]` with every eigenvalue difference of `H(s)` at distance `≥ η` from `2π(ℤ ∖ {0})` and
`‖H^{(m)}‖ ≤ A` on `[0, 1]` for `m ≤ K + 1`, every integer `T ≥ 2` and every evolution `U` of `t ↦ H(t/T)` on
`[0, T]`: (window) the product of the `T - 1` corrected bulk samples is within `C/T^K` of `U(T - 1/2) U(1/2)⋆`;
(full) with the end factors built from `γ_n[½H]` with `2T` steps at `1/(4T)` and `1 - 1/(4T)`, as in
`samples_global_dimfree`, the product is within `C/T^K` of `U(T)`. -/
theorem samples_global_nonaliased (K : ℕ) (A : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian),
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1), SpecMargin (hH s hs) η) →
      ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1) →
      (∀ j, j ≤ K + 1 → ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin j H (Icc 0 1) y‖ ≤ A) →
      ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ H (t / T)) U 0 T →
        ‖orderedProd (T - 1) (fun j : Fin (T - 1) ↦
              sampExp H K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) -
            U (T - 1 / 2) * star (U (1 / 2))‖ ≤ C / T ^ K ∧
        ‖sampExp (fun t ↦ ((1 : ℝ) / 2) • H t) K (1 / (2 * T)) (1 - 1 / (4 * T)) *
            orderedProd (T - 1) (fun j : Fin (T - 1) ↦
              sampExp H K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) *
            sampExp (fun t ↦ ((1 : ℝ) / 2) • H t) K (1 / (2 * T)) (1 / (4 * T)) - U T‖ ≤
          C / T ^ K := by
  obtain ⟨κ, hκ0, hκ⟩ := exists_cellAvgInv_bound_of_margin (d := d) A hη
  obtain ⟨C, hC0, hC⟩ := samples_global_of_inv K hκ0 (b := max A 0) (le_max_right _ _)
  have hnorm : ∀ H : ℝ → 𝕄,
      (∀ j, j ≤ K + 1 → ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin j H (Icc 0 1) y‖ ≤ A) →
      ∀ s ∈ Icc (0 : ℝ) 1, ‖H s‖ ≤ A := fun H hA s hs ↦ by simpa using hA 0 (Nat.zero_le _) s hs
  exact ⟨C, hC0, fun H hH hm hsm hA ↦ hC d H hH
    (fun s hs ↦ (isUnit_cellAvgL_iff_nonAliased _).mpr (nonAliased_of_margin _ hη (hm s hs)))
    (fun s hs ↦ (hκ _ (hH s hs) (hnorm H hA s hs) (hm s hs)).1)
    (fun s hs ↦ isUnit_cellAvgL_half_of_nonAliased (hH s hs) (nonAliased_of_margin _ hη (hm s hs)))
    (fun s hs ↦ (hκ _ (hH s hs) (hnorm H hA s hs) (hm s hs)).2) hsm
    (fun j _ hj2 y hy ↦ (hA j hj2 y hy).trans (le_max_left _ _))⟩

end RoundedClocksExt
