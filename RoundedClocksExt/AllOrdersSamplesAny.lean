/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersSamplesNA
public import RoundedClocksExt.AllOrdersQuadDuhamel

/-!
# Corrected samples with no spectral hypothesis (samples-any.tex)

The optimized samples of `AllOrdersSamples` start from `H(s)` and need `S(ad_{H(s)})` invertible. Here the
sample starts from another Hermitian logarithm `F` of `e^{-iH(s)}`: with `e^{-iH(s)/2} = e^{-iF/2} S`,
`S` commuting with `e^{-iF/2}` (for `F = Σ_p (λ_p - 2π n_p) P_p`, `S = Σ_p (-1)^{n_p} P_p`), the true cell is
`P(1/2) = e^{-iF/2} (S Y S) e^{-iF/2}`, `Y` the interaction-picture cell of `H` around `s`, whose
coefficients `c_q` need no spectral hypothesis. Matching `e^{iF/2} e^{-i(F + Σ z^n γ̃_n)} e^{iF/2}` with
`S Y S` order by order needs only `S(ad_F)` invertible.

* `gammaGen G t` — the corrections for an arbitrary base `G` and arbitrary target coefficients `t`;
  `sampCoeff_gammaGen`: the `z^q` coefficients of `e^{iG/2} e^{-i(G + Σ z^l γ_l)} e^{iG/2}` are `t q`.
* `norm_gammaGen_le_inv` — `Σ_{l ≤ n} ‖γ_l‖ ≤ gammaSumBoundInv κ b n` when `‖t q‖ ≤ e^{qb} - 1`.
* `gammaGen_isHermitian` — Hermitian when the targets are the Dyson coefficients of a Hermitian family.
* `gammaAny H F S s` — the sample corrections at `s` from the logarithm `F` (targets `S c_q S`);
  `gammaAny_isHermitian`.
* `samples_one_cell_any` — samples-any.tex, Theorem `thm:anycell`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff Interval
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## Conjugating a Dyson series by an involution -/

/-- For `S² = 1`, the Dyson coefficients of the family `S g_m S` are `S U_q S`. -/
theorem dysonG_conj {g : ℕ → ℝ → 𝕄} (hg : ∀ m, Continuous (g m)) {S : 𝕄} (hS : S * S = 1) :
    ∀ q τ, dysonG (fun m σ ↦ S * g m σ * S) q τ = S * dysonG g q τ * S := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro τ
    cases q with
    | zero => rw [dysonG_zero, dysonG_zero, mul_one, hS]
    | succ q =>
      rw [dysonG_succ, dysonG_succ]
      have hsum : ∀ σ, ∑ m ∈ Finset.range (q + 1),
          S * g (m + 1) σ * S * dysonG (fun m σ ↦ S * g m σ * S) (q - m) σ =
          S * (∑ m ∈ Finset.range (q + 1), g (m + 1) σ * dysonG g (q - m) σ) * S := by
        intro σ
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [ih (q - m) (by omega) σ]
        calc S * g (m + 1) σ * S * (S * dysonG g (q - m) σ * S) =
            S * g (m + 1) σ * (S * S) * dysonG g (q - m) σ * S := by noncomm_ring
          _ = S * (g (m + 1) σ * dysonG g (q - m) σ) * S := by rw [hS, mul_one]; noncomm_ring
      simp_rw [hsum]
      have hc : Continuous fun σ ↦ ∑ m ∈ Finset.range (q + 1), g (m + 1) σ * dysonG g (q - m) σ :=
        continuous_finset_sum _ fun m _ ↦ (hg (m + 1)).mul (continuous_dysonG hg (q - m))
      have := (ContinuousLinearMap.mulLeftRight ℂ 𝕄 S S).intervalIntegral_comp_comm
        (μ := volume) (hc.intervalIntegrable (-1 / 2 : ℝ) τ)
      simp only [ContinuousLinearMap.mulLeftRight_apply] at this
      rw [this, Matrix.mul_smul, Matrix.smul_mul]

/-! ## Corrections for an arbitrary base and arbitrary targets -/

/-- **Sample corrections for a base `G` and target coefficients `t`:** `γ_0 = 0` and
`γ_{n+1} = i S(ad_G)⁻¹ (t_{n+1} - [z^{n+1}] e^{iG/2} e^{-i(G + Σ_{l ≤ n} z^l γ_l)} e^{iG/2})`. -/
def gammaGen (G : 𝕄) (t : ℕ → 𝕄) : ℕ → 𝕄
  | 0 => 0
  | n + 1 => I • cellAvgInv G
      (t (n + 1) - dysonG (sampG G (fun l ↦ if h : l < n + 1 then gammaGen G t l else 0)) (n + 1) (1 / 2))
decreasing_by all_goals first | omega | (simp_wf; omega)

/-- The first `n` corrections, with `γ_l = 0` for `l ≥ n`. -/
def truncGammaGen (G : 𝕄) (t : ℕ → 𝕄) (n : ℕ) : ℕ → 𝕄 :=
  fun l ↦ if l < n then gammaGen G t l else 0

theorem gammaGen_zero (G : 𝕄) (t : ℕ → 𝕄) : gammaGen G t 0 = 0 := by rw [gammaGen]

theorem gammaGen_succ (G : 𝕄) (t : ℕ → 𝕄) (n : ℕ) :
    gammaGen G t (n + 1) = I • cellAvgInv G
      (t (n + 1) - sampCoeff G (truncGammaGen G t (n + 1)) (n + 1)) := by
  rw [gammaGen]
  first | rfl | simp only [sampCoeff, truncGammaGen, dite_eq_ite]

/-- **The defining property:** the `z^q` coefficients of `e^{iG/2} e^{-i(G + Σ z^l γ_l)} e^{iG/2}` are the
targets `t q`, `q ≥ 1`. -/
theorem sampCoeff_gammaGen (G : 𝕄) (t : ℕ → 𝕄) (hunit : IsUnit (cellAvgL G)) :
    ∀ q, 1 ≤ q → sampCoeff G (gammaGen G t) q = t q := by
  intro q hq
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  rw [sampCoeff_succ_split]
  have htr : sampCoeff G (Function.update (gammaGen G t) (n + 1) 0) (n + 1) =
      sampCoeff G (truncGammaGen G t (n + 1)) (n + 1) := by
    refine sampCoeff_congr _ (n + 1) fun m _ hm ↦ ?_
    rcases eq_or_lt_of_le hm with rfl | hlt
    · simp [truncGammaGen]
    · rw [Function.update_of_ne hlt.ne, truncGammaGen, if_pos hlt]
  rw [htr, gammaGen_succ, cellAvgL_smul, cellAvgL_cellAvgInv hunit, smul_smul, Complex.I_mul_I,
    neg_one_smul, sub_neg_eq_add, add_sub_cancel]

theorem sampCoeff_truncGammaGen (G : 𝕄) (t : ℕ → 𝕄) (hunit : IsUnit (cellAvgL G)) (K : ℕ) :
    ∀ q, 1 ≤ q → q ≤ K → sampCoeff G (truncGammaGen G t (K + 1)) q = t q := by
  intro q hq1 hqK
  rw [← sampCoeff_gammaGen G t hunit q hq1]
  exact sampCoeff_congr _ q fun m _ hm ↦ by rw [truncGammaGen, if_pos (by omega)]

theorem sum_norm_truncGammaGen_le (G : 𝕄) (t : ℕ → 𝕄) (n q : ℕ) :
    ∑ m ∈ Finset.range q, ‖truncGammaGen G t n (m + 1)‖ ≤
      ∑ l ∈ Finset.range n, ‖gammaGen G t l‖ := by
  set f : ℕ → ℝ := fun l ↦ if l < n then ‖gammaGen G t l‖ else 0 with hf
  have hf' : ∀ l, ‖truncGammaGen G t n l‖ = f l := fun l ↦ by
    simp only [truncGammaGen, hf]; split_ifs <;> simp
  have hf0 : 0 ≤ f 0 := by rw [← hf' 0]; exact norm_nonneg _
  calc ∑ m ∈ Finset.range q, ‖truncGammaGen G t n (m + 1)‖
      = ∑ m ∈ Finset.range q, f (m + 1) := Finset.sum_congr rfl fun m _ ↦ hf' _
    _ ≤ ∑ l ∈ Finset.range (q + 1), f l := by rw [Finset.sum_range_succ']; linarith
    _ = ∑ l ∈ (Finset.range (q + 1)).filter (· < n), ‖gammaGen G t l‖ := by
        rw [Finset.sum_filter]
    _ ≤ ∑ l ∈ Finset.range n, ‖gammaGen G t l‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun l hl ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hl ⊢; exact hl.2)
          fun l _ _ ↦ norm_nonneg _

theorem norm_sampCoeff_truncGammaGen_le {G : 𝕄} (hG : G.IsHermitian) (t : ℕ → 𝕄)
    (n : ℕ) {q : ℕ} (hq : 1 ≤ q) {B : ℝ} (hB : ∑ l ∈ Finset.range n, ‖gammaGen G t l‖ ≤ B) :
    ‖sampCoeff G (truncGammaGen G t n) q‖ ≤ Real.exp B - 1 := by
  have hB0 : 0 ≤ B := (Finset.sum_nonneg fun l _ ↦ norm_nonneg _).trans hB
  have hM : ∀ m, 1 ≤ m → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      ‖sampG G (truncGammaGen G t n) m τ‖ ≤ ‖truncGammaGen G t n m‖ := fun m _ τ _ ↦ by
    rw [sampG, norm_conjH hG]
  have h := norm_dysonG_le hB0 hM
    (fun r ↦ (sum_norm_truncGammaGen_le G t n r).trans hB) q (1 / 2) (by norm_num)
  rw [if_neg (by omega)] at h
  rw [sampCoeff]
  convert h using 3
  ring

/-- **Bounds on the corrections:** for `G` Hermitian with `‖S(ad_G)⁻¹‖ ≤ κ` and targets with
`‖t q‖ ≤ e^{qb} - 1` (`1 ≤ q ≤ n`), `Σ_{l ≤ n} ‖γ_l‖ ≤ gammaSumBoundInv κ b n`. -/
theorem norm_gammaGen_le_inv {G : 𝕄} (hG : G.IsHermitian) {t : ℕ → 𝕄} {κ b : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : ‖cellAvgInv G‖ ≤ κ) :
    ∀ n, (∀ q, 1 ≤ q → q ≤ n → ‖t q‖ ≤ Real.exp (q * b) - 1) →
      ∑ l ∈ Finset.range (n + 1), ‖gammaGen G t l‖ ≤ gammaSumBoundInv κ b n := by
  intro n
  induction n with
  | zero => intro _; simp [gammaGen_zero, gammaSumBoundInv]
  | succ n ih =>
    intro ht
    have hIH := ih fun q hq1 hq2 ↦ ht q hq1 (by omega)
    rw [Finset.sum_range_succ, gammaSumBoundInv]
    have hc := ht (n + 1) (by omega) le_rfl
    have hd := norm_sampCoeff_truncGammaGen_le hG t (n + 1) (q := n + 1) (by omega) hIH
    have hk : ‖gammaGen G t (n + 1)‖ ≤ κ *
        ((Real.exp ((n + 1 : ℕ) * b) - 1) + (Real.exp (gammaSumBoundInv κ b n) - 1)) := by
      rw [gammaGen_succ, norm_smul, Complex.norm_I, one_mul]
      exact ((cellAvgInv G).le_opNorm _).trans
        (mul_le_mul hκ ((norm_sub_le _ _).trans (add_le_add hc hd)) (norm_nonneg _) hκ0)
    linarith

/-- **The corrections are Hermitian** when the targets are the Dyson coefficients of a continuous
Hermitian generator family. -/
theorem gammaGen_isHermitian {G : 𝕄} (hG : G.IsHermitian) (hunit : IsUnit (cellAvgL G))
    {g' : ℕ → ℝ → 𝕄} (hc' : ∀ m, Continuous (g' m)) (hg' : ∀ m τ, (g' m τ).IsHermitian)
    {t : ℕ → 𝕄} (ht : ∀ q, 1 ≤ q → t q = dysonG g' q (1 / 2)) :
    ∀ n, (gammaGen G t n).IsHermitian := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [gammaGen_zero]; exact Matrix.isHermitian_zero
    | succ n =>
      have hγ : ∀ m τ, (sampG G (truncGammaGen G t (n + 1)) m τ).IsHermitian := by
        intro m τ
        refine conjH_isHermitian hG ?_ τ
        unfold truncGammaGen
        split_ifs with h
        · exact ih m h
        · exact Matrix.isHermitian_zero
      have hc := dysonG_succ_sub_add_star (g := g')
        (g' := sampG G (truncGammaGen G t (n + 1)))
        hc' (continuous_sampG _ _) hg' hγ n
        (fun a ha1 ha2 ↦ (ht a ha1).symm.trans (sampCoeff_truncGammaGen G t hunit n a ha1 ha2).symm)
      have hc2 : t (n + 1) - sampCoeff G (truncGammaGen G t (n + 1)) (n + 1) +
          star (t (n + 1) - sampCoeff G (truncGammaGen G t (n + 1)) (n + 1)) = 0 := by
        rw [ht (n + 1) (by omega)]; exact hc
      rw [gammaGen_succ]
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_smul, ← Matrix.star_eq_conjTranspose,
        ← cellAvgInv_star hunit hG, eq_neg_of_add_eq_zero_right hc2, map_neg,
        smul_neg, Complex.star_def, Complex.conj_I, neg_smul, neg_neg]

/-! ## The sample corrections from another logarithm -/

/-- **Sample corrections from the logarithm `F` (samples-any.tex):** the corrections for the base `F`
with targets `S c_q(s) S`, `c_q(s)` the Dyson coefficients of the true cell of `H` around `s`. -/
def gammaAny (H : ℝ → 𝕄) (F S : 𝕄) (s : ℝ) : ℕ → 𝕄 :=
  gammaGen F (fun q ↦ S * cellCoeffOn (Icc 0 1) H 0 q s * S)

theorem isHermitian_mul_mul_self {S X : 𝕄} (hS : S.IsHermitian) (hX : X.IsHermitian) :
    (S * X * S).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hS.eq, hX.eq, mul_assoc]

/-- **The corrections from `F` are Hermitian**, for `F` Hermitian with `S(ad_F)` invertible and `S`
Hermitian with `S² = 1`. -/
theorem gammaAny_isHermitian {H : ℝ → 𝕄} (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) {F S : 𝕄}
    (hF : F.IsHermitian) (hunit : IsUnit (cellAvgL F)) (hS : S.IsHermitian) (hSS : S * S = 1)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (n : ℕ) : (gammaAny H F S s n).IsHermitian :=
  gammaGen_isHermitian hF hunit (g' := fun m τ ↦ S * uCoeffOn (Icc 0 1) H 0 m s τ * S)
    (fun m ↦ (continuous_const.mul (continuous_uCoeffOn _ H 0 m s)).mul continuous_const)
    (fun m τ ↦ isHermitian_mul_mul_self hS
      (uCoeffOn_isHermitian hH (fun _ _ _ ↦ Matrix.isHermitian_zero) m hs τ))
    (fun q _ ↦ (dysonG_conj (fun m ↦ continuous_uCoeffOn _ H 0 m s) hSS q (1 / 2)).symm) n

set_option maxHeartbeats 1600000 in
/-- **One cell, any Hamiltonian (samples-any.tex, Theorem `thm:anycell`).** For every `K`, `κ ≥ 0`, `b ≥ 0`
there is `C`, independent of the dimension, such that for every `H ∈ C^{K+1}([0, 1])` Hermitian with
`‖H^{(m)}‖ ≤ b` (`1 ≤ m ≤ K + 1`), every sample `s`, every Hermitian `F` with `S(ad_F)` invertible and
`‖S(ad_F)⁻¹‖ ≤ κ`, every `S` with `‖S‖ ≤ 1`, `S² = 1`, `S e^{-iF/2} = e^{-iF/2} S` and
`e^{-iH(s)/2} = e^{-iF/2} S`, every `0 < ε ≤ 1/2` with the cell inside `[0, 1]` and every propagator `P` of
`τ ↦ H(s + ετ)` on the cell: `‖e^{-i(F + Σ_{n ≤ K} ε^n γ̃_n)} - P(1/2)‖ ≤ C ε^{K+1}`. No spectral
hypothesis on `H`. -/
theorem samples_one_cell_any (K : ℕ) {κ b : ℝ} (hκ0 : 0 ≤ κ) (hb0 : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) (H : ℝ → Matrix (Fin d) (Fin d) ℂ),
      (∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) →
      ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1) →
      (∀ j, 1 ≤ j → j ≤ K + 1 → ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin j H (Icc 0 1) y‖ ≤ b) →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ F S : Matrix (Fin d) (Fin d) ℂ, F.IsHermitian →
        IsUnit (cellAvgL F) → ‖cellAvgInv F‖ ≤ κ → ‖S‖ ≤ 1 → S * S = 1 →
        S * evol F (1 / 2) = evol F (1 / 2) * S → evol (H s) (1 / 2) = evol F (1 / 2) * S →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      (∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), s + ε * τ ∈ Icc (0 : ℝ) 1) →
      ∀ P : ℝ → Matrix (Fin d) (Fin d) ℂ, ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2)) →
        P (-1 / 2) = 1 →
        (∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt P (-I • (H (s + ε * τ) * P τ)) τ) →
        ‖evol (F + ∑ n ∈ Finset.Icc 1 K, (ε ^ n) • gammaAny H F S s n) 1 - P (1 / 2)‖ ≤
          C * ε ^ (K + 1) := by
  set Sb := gammaSumBoundInv κ b K with hSb
  have hS0 : 0 ≤ Sb := gammaSumBoundInv_nonneg hκ0 hb0 K
  have hKb : 0 ≤ (K : ℝ) * b := mul_nonneg (Nat.cast_nonneg K) hb0
  have he1 : 0 ≤ Real.exp ((K : ℝ) * b) - 1 := by linarith [Real.one_le_exp hKb]
  have he2 : 0 ≤ Real.exp Sb - 1 := by linarith [Real.one_le_exp hS0]
  refine ⟨b + 2 * (Real.exp ((K : ℝ) * b) - 1) + 2 * (Real.exp Sb - 1), by positivity, ?_⟩
  intro d H hH hsm hb s hs F S hF hunit hκ hS1 hSS hcomm heH ε hε hεhalf hcell P hPc hP0 hP
  have hHs := hH s hs
  have hε1 : ε < 1 := by linarith
  have hεK : 0 ≤ ε ^ (K + 1) := pow_nonneg hε.le _
  -- the true cell: expansion with every `Φ_l = 0`, no spectral hypothesis
  have hA := one_cell_interaction_on_expansion_finite (Φ := 0) (s := s) hH
    (fun l t _ ↦ Matrix.isHermitian_zero) hsm (fun n _ ↦ contDiffOn_const) (M := fun _ ↦ b)
    (B := K * b) hKb
    (fun m hm1 hmK τ hτ ↦ (norm_uCoeffOn_zero_le hHs m hτ).trans (hb m hm1 (by omega) s hs))
    (by simp) (CH := b) (CΦ := fun _ ↦ 0) (fun y hy ↦ hb (K + 1) (by omega) le_rfl y hy)
    (fun n _ y _ ↦ by rw [Pi.zero_apply, iteratedDerivWithin_zero_fun', norm_zero])
    hε.le hε1 hs hcell hPc hP0 (fun τ hτ ↦ by rw [corrGen_zero_family]; exact hP τ hτ)
  simp only [Finset.sum_const_zero, add_zero] at hA
  -- the targets `S c_q S`
  set t : ℕ → Matrix (Fin d) (Fin d) ℂ := fun q ↦ S * cellCoeffOn (Icc 0 1) H 0 q s * S with ht
  have htb : ∀ q, 1 ≤ q → q ≤ K → ‖t q‖ ≤ Real.exp (q * b) - 1 := by
    intro q hq1 hqK
    have hc := norm_cellCoeffOn_zero_le (D := Icc (0 : ℝ) 1) hHs hb0 (q := q) hq1
      (fun m hm1 hm2 ↦ hb m hm1 (by omega) s hs)
    calc ‖t q‖ ≤ ‖S‖ * ‖cellCoeffOn (Icc 0 1) H 0 q s‖ * ‖S‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖cellCoeffOn (Icc 0 1) H 0 q s‖ * 1 := by gcongr
      _ ≤ _ := by rw [one_mul, mul_one]; exact hc
  -- the corrected sample: expansion of the constant generator in the frame of `F`, exact (η = 0)
  set γt := truncGammaGen F t (K + 1) with hγt
  set Xs : Matrix (Fin d) (Fin d) ℂ := ∑ n ∈ Finset.Icc 1 K, (ε ^ n) • gammaGen F t n with hXs
  have hXs' : ∑ n ∈ Finset.Icc 1 K, (ε ^ n) • gammaAny H F S s n = Xs := rfl
  rw [hXs']
  set Q : ℝ → Matrix (Fin d) (Fin d) ℂ := fun τ ↦ evol (F + Xs) (τ + 1 / 2) with hQ
  have hQc : ContinuousOn Q (Icc (-1 / 2 : ℝ) (1 / 2)) :=
    ((continuous_evol' _).comp (continuous_id.add continuous_const)).continuousOn
  have hQ0 : Q (-1 / 2) = 1 := by simp only [hQ]; norm_num [evol_zero]
  have hQ' : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt Q (-I • ((fun _ : ℝ ↦ F + Xs) τ * Q τ)) τ := by
    intro τ _
    have h := HasDerivAt.comp_add_const τ (1 / 2) (hasDerivAt_evol (F + Xs) (τ + 1 / 2))
    convert h using 1
    rw [smul_mul_assoc]
  have hu : ContinuousOn (fun τ ↦ conjH F ((F + Xs) - F) τ) (Icc (-1 / 2 : ℝ) (1 / 2)) :=
    (continuous_conjH _ _).continuousOn
  have hγb : ∑ l ∈ Finset.range (K + 1), ‖gammaGen F t l‖ ≤ Sb :=
    norm_gammaGen_le_inv hF hκ0 hκ K htb
  have hgM : ∀ m, 1 ≤ m → m ≤ K → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      ‖sampG F γt m τ‖ ≤ ‖γt m‖ := fun m _ _ τ _ ↦ by rw [sampG, norm_conjH hF]
  have hMB : ∑ m ∈ Finset.range K, ‖γt (m + 1)‖ ≤ Sb :=
    (sum_norm_truncGammaGen_le F t (K + 1) K).trans hγb
  have hsum : ∀ τ : ℝ, ∑ k ∈ Finset.range K, conjH F (ε ^ (k + 1) • gammaGen F t (k + 1)) τ =
      ∑ m ∈ Finset.range K, (ε ^ (m + 1)) • sampG F γt (m + 1) τ := fun τ ↦
    Finset.sum_congr rfl fun m hm ↦ by
      have hm' := Finset.mem_range.mp hm
      rw [conjH_real_smul, sampG, hγt, truncGammaGen, if_pos (by omega)]
  have hη : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖conjH F ((F + Xs) - F) τ -
      ∑ m ∈ Finset.range K, (ε ^ (m + 1)) • sampG F γt (m + 1) τ‖ ≤ 0 := by
    intro τ _
    rw [add_sub_cancel_left, hXs, conjH_sum, sum_Icc_one, hsum τ, sub_self, norm_zero]
  have hUd : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt (interPict F Q)
      (-I • (conjH F ((F + Xs) - F) τ * interPict F Q τ)) τ :=
    fun τ hτ ↦ hasDerivAt_interPict (G := F) (K := fun _ ↦ F + Xs) (P := Q) (τ := τ) (hQ' τ hτ)
  have hY := one_cell_interaction_gen_expansion_general (continuous_sampG F γt) hS0 hgM hMB
    hε.le hε1 hu hη (continuousOn_interPict _ hQc) (interPict_start _ hQ0) hUd
  simp only [mul_zero, zero_add] at hY
  -- the coefficients agree through order `K`
  set c : Matrix (Fin d) (Fin d) ℂ :=
    ∑ q ∈ Finset.range (K + 1), (ε ^ q) • cellCoeffOn (Icc 0 1) H 0 q s with hc
  have hcoef : ∑ q ∈ Finset.range (K + 1), (ε ^ q) • dysonG (sampG F γt) q (1 / 2) = S * c * S := by
    rw [hc, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq' := Finset.mem_range.mp hq
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · simp [dysonG_zero, cellCoeffOn, dysonOn, hSS]
    · have := sampCoeff_truncGammaGen F t hunit K q hq0 (by omega)
      rw [sampCoeff] at this
      rw [this]
  rw [hcoef] at hY
  -- back to the Schrödinger picture, in the frame of `F`
  set eF := evol F (1 / 2) with heF
  set Y := interPict (H s) P (1 / 2) with hYdef
  set Yt := interPict F Q (1 / 2) with hYt
  have hsand : ∀ (G : Matrix (Fin d) (Fin d) ℂ) (R : ℝ → Matrix (Fin d) (Fin d) ℂ),
      R (1 / 2) = evol G (1 / 2) * interPict G R (1 / 2) * evol G (1 / 2) := by
    intro G R
    have h2 := cellProp_sub_evol G R
    have he : evol G 1 = evol G (1 / 2) * evol G (1 / 2) := by rw [← evol_add]; norm_num
    rw [he, mul_sub, sub_mul, mul_one] at h2
    rw [sub_eq_iff_eq_add.mp h2]
    abel
  have hPY : P (1 / 2) = eF * (S * Y * S) * eF := by
    calc P (1 / 2) = evol (H s) (1 / 2) * Y * evol (H s) (1 / 2) := hsand (H s) P
      _ = eF * S * Y * (S * eF) := by rw [hcomm, ← heH]
      _ = eF * (S * Y * S) * eF := by noncomm_ring
  have hQY : evol (F + Xs) 1 = eF * Yt * eF := by
    have hQh : Q (1 / 2) = evol (F + Xs) 1 := by simp only [hQ]; norm_num
    rw [← hQh]; exact hsand F Q
  have hdiff : evol (F + Xs) 1 - P (1 / 2) = eF * (Yt - S * Y * S) * eF := by
    rw [hQY, hPY]; noncomm_ring
  have htail : ∀ c : ℝ, 0 ≤ c → c * ε ^ (K + 1) / (1 - ε) ≤ 2 * c * ε ^ (K + 1) := by
    intro c hc
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hc hεK]
  have hSYS : ‖S * Y * S - S * c * S‖ ≤ ‖Y - c‖ := by
    have e : S * Y * S - S * c * S = S * (Y - c) * S := by noncomm_ring
    rw [e]
    calc ‖S * (Y - c) * S‖ ≤ ‖S‖ * ‖Y - c‖ * ‖S‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖Y - c‖ * 1 := by gcongr
      _ = ‖Y - c‖ := by ring
  rw [hdiff, norm_evol_mul_mul_evol hF hF]
  calc ‖Yt - S * Y * S‖
      ≤ ‖Yt - S * c * S‖ + ‖S * Y * S - S * c * S‖ := by
        rw [← norm_neg (S * Y * S - S * c * S)]
        exact (norm_add_le _ _).trans_eq' (by abel_nf)
    _ ≤ (Real.exp Sb - 1) * ε ^ (K + 1) / (1 - ε) +
        (b * ε ^ (K + 1) + (Real.exp (K * b) - 1) * ε ^ (K + 1) / (1 - ε)) :=
        add_le_add hY (hSYS.trans hA)
    _ ≤ 2 * (Real.exp Sb - 1) * ε ^ (K + 1) +
        (b * ε ^ (K + 1) + 2 * (Real.exp (K * b) - 1) * ε ^ (K + 1)) := by
        gcongr
        · exact htail _ he2
        · exact htail _ he1
    _ = (b + 2 * (Real.exp ((K : ℝ) * b) - 1) + 2 * (Real.exp Sb - 1)) * ε ^ (K + 1) := by ring

/-! ## The global product -/

/-- **A half logarithm of `e^{-iH}` (samples-any.tex §1):** `F` Hermitian, `S` Hermitian with `S² = 1`,
`S` commuting with `e^{-iF/2}`, and `e^{-iH/2} = e^{-iF/2} S`. For `H = Σ_p λ_p P_p`,
`F = Σ_p (λ_p - 2π n_p) P_p` and `S = Σ_p (-1)^{n_p} P_p` with integers `n_p`. -/
structure IsHalfLog (H F S : 𝕄) : Prop where
  herm_F : F.IsHermitian
  herm_S : S.IsHermitian
  sq : S * S = 1
  comm : S * evol F (1 / 2) = evol F (1 / 2) * S
  split : evol H (1 / 2) = evol F (1 / 2) * S

theorem IsHalfLog.norm_le_one {H F S : 𝕄} (h : IsHalfLog H F S) : ‖S‖ ≤ 1 :=
  norm_le_one_of_star_mul_self (by rw [Matrix.star_eq_conjTranspose, h.herm_S.eq]; exact h.sq)

/-- The sample factor `e^{-i(F(s) + Σ_{n ≤ K} ε^n γ̃_n(s))}` built from the logarithm `F(s)`. -/
def sampExpAny (H F S : ℝ → 𝕄) (K : ℕ) (ε s : ℝ) : 𝕄 :=
  evol (F s + ∑ n ∈ Finset.Icc 1 K, (ε ^ n) • gammaAny H (F s) (S s) s n) 1

theorem norm_sampExpAny_le_one {H F S : ℝ → 𝕄} (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hL : ∀ s ∈ Icc (0 : ℝ) 1, IsHalfLog (H s) (F s) (S s))
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (F s))) (K : ℕ) (ε : ℝ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : ‖sampExpAny H F S K ε s‖ ≤ 1 := by
  have hLs := hL s hs
  refine norm_evol_le (hLs.herm_F.add ?_) 1
  exact Finset.sum_induction _ (fun A : 𝕄 ↦ A.IsHermitian) (fun A B hA hB ↦ hA.add hB)
    Matrix.isHermitian_zero fun n _ ↦ isHermitian_real_smul' _
      (gammaAny_isHermitian hH hLs.herm_F (hunit s hs) hLs.herm_S hLs.sq hs n)

/-- `samples_one_cell_any` with the logarithm data as functions of the sample, bundled in `IsHalfLog`. -/
theorem samples_one_cell_any' (K : ℕ) {κ b : ℝ} (hκ0 : 0 ≤ κ) (hb0 : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) (H F S : ℝ → Matrix (Fin d) (Fin d) ℂ),
      (∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) →
      (∀ s ∈ Icc (0 : ℝ) 1, IsHalfLog (H s) (F s) (S s)) →
      (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (F s))) → (∀ s ∈ Icc (0 : ℝ) 1, ‖cellAvgInv (F s)‖ ≤ κ) →
      ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1) →
      (∀ j, 1 ≤ j → j ≤ K + 1 → ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin j H (Icc 0 1) y‖ ≤ b) →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      (∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), s + ε * τ ∈ Icc (0 : ℝ) 1) →
      ∀ P : ℝ → Matrix (Fin d) (Fin d) ℂ, ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2)) →
        P (-1 / 2) = 1 →
        (∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt P (-I • (H (s + ε * τ) * P τ)) τ) →
        ‖sampExpAny H F S K ε s - P (1 / 2)‖ ≤ C * ε ^ (K + 1) := by
  obtain ⟨C, hC0, hC⟩ := samples_one_cell_any K hκ0 hb0
  refine ⟨C, hC0, ?_⟩
  intro d H F S hH hL hunit hκ hsm hb s hs ε hε hεh hcell P hPc hP0 hP
  have hLs := hL s hs
  exact hC d H hH hsm hb s hs (F s) (S s) hLs.herm_F (hunit s hs) (hκ s hs) hLs.norm_le_one hLs.sq
    hLs.comm hLs.split ε hε hεh hcell P hPc hP0 hP

set_option maxHeartbeats 1600000 in
/-- **Theorem C with no spectral hypothesis on `H` (samples-any.tex, Theorem `thm:anyH`), abstract form.**
For every `K`, `κ ≥ 0`, `b ≥ 0` there is `C`, independent of the dimension, such that for every
`H ∈ C^{K+1}([0, 1])` Hermitian with `‖H^{(m)}‖ ≤ b` (`1 ≤ m ≤ K + 1`), every choice of half logarithms
`(F(s), S(s))` of `e^{-iH(s)}` and `(F₂(s), S₂(s))` of `e^{-iH(s)/2}` with `S(ad_F)`, `S(ad_{F₂})`
invertible with inverses of norm `≤ κ` (no continuity in `s`), every integer `T ≥ 2` and every evolution `U`
of `t ↦ H(t/T)` on `[0, T]`: (window) `‖∏_{j=1}^{T-1} e^{-i(F + Σ T^{-n} γ̃_n)(j/T)} - U(T - 1/2) U(1/2)⋆‖ ≤ C/T^K`
and (full) with the end factors from `½H` at `2T` steps, `‖E₁ ∏ ⋯ E₀ - U(T)‖ ≤ C / T^K`. -/
theorem samples_global_any (K : ℕ) {κ b : ℝ} (hκ0 : 0 ≤ κ) (hb0 : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) (H F S F₂ S₂ : ℝ → Matrix (Fin d) (Fin d) ℂ),
      (∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) →
      (∀ s ∈ Icc (0 : ℝ) 1, IsHalfLog (H s) (F s) (S s)) →
      (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (F s))) → (∀ s ∈ Icc (0 : ℝ) 1, ‖cellAvgInv (F s)‖ ≤ κ) →
      (∀ s ∈ Icc (0 : ℝ) 1, IsHalfLog (((1 : ℝ) / 2) • H s) (F₂ s) (S₂ s)) →
      (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (F₂ s))) →
      (∀ s ∈ Icc (0 : ℝ) 1, ‖cellAvgInv (F₂ s)‖ ≤ κ) →
      ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1) →
      (∀ j, 1 ≤ j → j ≤ K + 1 → ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin j H (Icc 0 1) y‖ ≤ b) →
      ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → Matrix (Fin d) (Fin d) ℂ,
        IsEvolution (fun t ↦ H (t / T)) U 0 T →
        ‖orderedProd (T - 1) (fun j : Fin (T - 1) ↦
              sampExpAny H F S K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) -
            U (T - 1 / 2) * star (U (1 / 2))‖ ≤ C / T ^ K ∧
        ‖sampExpAny (fun t ↦ ((1 : ℝ) / 2) • H t) F₂ S₂ K (1 / (2 * T)) (1 - 1 / (4 * T)) *
            orderedProd (T - 1) (fun j : Fin (T - 1) ↦
              sampExpAny H F S K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) *
            sampExpAny (fun t ↦ ((1 : ℝ) / 2) • H t) F₂ S₂ K (1 / (2 * T)) (1 / (4 * T)) - U T‖ ≤
          C / T ^ K := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := samples_one_cell_any' K hκ0 hb0
  refine ⟨3 * C₁, by positivity, ?_⟩
  intro d H F S F₂ S₂ hH hL hunit hκ hL2 hunit2 hκ2 hsm hb T hT U hU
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
  have hA₀ : ‖sampExpAny H2 F₂ S₂ K (1 / (2 * T)) (1 / (4 * T)) - U (1 / 2)‖ ≤ δ := by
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
    have := hC₁ d H2 F₂ S₂ hH2 hL2 hunit2 hκ2 hsm2 hb2 _ hs _ hε2 hε2half hcell P₀ hPc hP0 hP'
    have hPhalf : P₀ (1 / 2) = U (1 / 2) := by simp only [hP₀]; norm_num
    rw [hPhalf] at this
    exact this.trans (mul_le_mul_of_nonneg_left hpow hC₁0)
  -- the last half cell: `U(T) U(T - 1/2)⋆`
  set P₁ : ℝ → Matrix (Fin d) (Fin d) ℂ := fun σ ↦ U (T - 1 / 4 + σ / 2) * star (U (T - 1 / 2))
    with hP₁
  have hA₁ : ‖sampExpAny H2 F₂ S₂ K (1 / (2 * T)) (1 - 1 / (4 * T)) - U T * star (U (T - 1 / 2))‖ ≤ δ := by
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
    have := hC₁ d H2 F₂ S₂ hH2 hL2 hunit2 hκ2 hsm2 hb2 _ hs _ hε2 hε2half hcell P₁ hPc hP0 hP'
    have hPhalf : P₁ (1 / 2) = U T * star (U (T - 1 / 2)) := by
      simp only [hP₁]; norm_num
    rw [hPhalf] at this
    exact this.trans (mul_le_mul_of_nonneg_left hpow hC₁0)
  -- the bulk cells
  have hcells : ∀ j : Fin (T - 1),
      ‖sampExpAny H F S K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T) - cellOf U j (1 / 2)‖ ≤ δ := by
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
    have := hC₁ d H F S hH hL hunit hκ hsm hb _ hs _ hε hεhalf hcell (cellOf U j)
      (continuousOn_cellOf hU (by linarith)) (cellOf_start hU ⟨by positivity, by linarith⟩) hP'
    exact this
  -- telescoping
  have hsamp : ∀ j : Fin (T - 1), ‖sampExpAny H F S K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)‖ ≤ 1 := by
    intro j
    have hj : (j : ℕ) + 2 ≤ T := by have := j.2; omega
    exact norm_sampExpAny_le_one hH hL hunit K _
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
  have hA₀1 : ‖sampExpAny H2 F₂ S₂ K (1 / (2 * T)) (1 / (4 * T))‖ ≤ 1 :=
    norm_sampExpAny_le_one hH2 hL2 hunit2 K _ ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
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
  set A₁ := sampExpAny H2 F₂ S₂ K (1 / (2 * T)) (1 - 1 / (4 * T))
  set A₀ := sampExpAny H2 F₂ S₂ K (1 / (2 * T)) (1 / (4 * T))
  set M := orderedProd (T - 1) (fun j : Fin (T - 1) ↦ sampExpAny H F S K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T))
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

/-! ## Half logarithms from the spectral decomposition -/

/-- **A free arc of width `w`:** every eigenvalue of `A` is congruent modulo `2π` to a point of one interval
`[m, m + w]`; equivalently the eigenvalues `e^{-iλ}` of `e^{-iA}` leave free an open arc of length `2π - w`. -/
def FreeArc {A : 𝕄} (hA : A.IsHermitian) (w : ℝ) : Prop :=
  ∃ m : ℝ, ∀ p, ∃ n : ℤ, hA.eigenvalues p - 2 * π * n ∈ Icc m (m + w)

theorem evol_unitary_conj {W : 𝕄} (hWW : star W * W = 1) (hWW' : W * star W = 1) (X : 𝕄) (t : ℝ) :
    evol (W * X * star W) t = W * evol X t * star W := by
  have h := evol_conj (W := star W) (by rw [star_star]; exact hWW') (by rw [star_star]; exact hWW) X t
  rwa [star_star] at h

theorem unitary_conj_mul {W : 𝕄} (hWW : star W * W = 1) (X Y : 𝕄) :
    (W * X * star W) * (W * Y * star W) = W * (X * Y) * star W := by
  calc (W * X * star W) * (W * Y * star W) = W * X * (star W * W) * Y * star W := by
        simp only [mul_assoc]
    _ = W * (X * Y) * star W := by rw [hWW, mul_one]; simp only [mul_assoc]

theorem norm_unitary_conj_le {W : 𝕄} (hWW : star W * W = 1) (hWW' : W * star W = 1) (X : 𝕄) :
    ‖W * X * star W‖ ≤ ‖X‖ := by
  have h1 : ‖W‖ ≤ 1 := norm_le_one_of_star_mul_self hWW
  have h2 : ‖star W‖ ≤ 1 := norm_le_one_of_star_mul_self (by rw [star_star]; exact hWW')
  calc ‖W * X * star W‖ ≤ ‖W‖ * ‖X‖ * ‖star W‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖X‖ * 1 := by gcongr
    _ = ‖X‖ := by ring

/-- `e^{-i(λ - 2πn)/2} cos(πn) = e^{-iλ/2}` for an integer `n`. -/
theorem exp_half_shift (lam : ℝ) (n : ℤ) :
    Complex.exp (-I * (((1 / 2 : ℝ) * (lam - 2 * π * n) : ℝ) : ℂ)) * ((Real.cos (n * π) : ℝ) : ℂ) =
      Complex.exp (-I * (((1 / 2 : ℝ) * lam : ℝ) : ℂ)) := by
  have hs : Real.sin (n * π) = 0 := Real.sin_int_mul_pi n
  have hc : Real.cos (n * π) ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq ((n : ℝ) * π)]
  have e : -I * (((1 / 2 : ℝ) * (lam - 2 * π * n) : ℝ) : ℂ) =
      -I * (((1 / 2 : ℝ) * lam : ℝ) : ℂ) + (((n : ℝ) * π : ℝ) : ℂ) * I := by
    push_cast; ring
  have hcI : Complex.exp ((((n : ℝ) * π : ℝ) : ℂ) * I) = ((Real.cos (n * π) : ℝ) : ℂ) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hs]
    simp
  rw [e, Complex.exp_add, hcI, mul_assoc, ← Complex.ofReal_mul, ← sq, hc, Complex.ofReal_one, mul_one]

/-- The logarithm `F = W diag(λ_p - 2π n_p) W⋆` of `e^{-iA}`. -/
def halfLogF {A : 𝕄} (hA : A.IsHermitian) (n : Fin d → ℤ) : 𝕄 :=
  (hA.eigenvectorUnitary : 𝕄) * diagonal (fun p ↦ ((hA.eigenvalues p - 2 * π * n p : ℝ) : ℂ)) *
    star (hA.eigenvectorUnitary : 𝕄)

/-- The involution `S = W diag(cos(π n_p)) W⋆ = W diag((-1)^{n_p}) W⋆`. -/
def halfLogS {A : 𝕄} (hA : A.IsHermitian) (n : Fin d → ℤ) : 𝕄 :=
  (hA.eigenvectorUnitary : 𝕄) * diagonal (fun p ↦ ((Real.cos (n p * π) : ℝ) : ℂ)) *
    star (hA.eigenvectorUnitary : 𝕄)

theorem isHalfLog_halfLog {A : 𝕄} (hA : A.IsHermitian) (n : Fin d → ℤ) :
    IsHalfLog A (halfLogF hA n) (halfLogS hA n) := by
  set W : 𝕄 := (hA.eigenvectorUnitary : 𝕄) with hW
  have hWW : star W * W = 1 := Unitary.coe_star_mul_self _
  have hWW' : W * star W = 1 := Unitary.coe_mul_star_self _
  have hreal : ∀ v : Fin d → ℝ, (diagonal fun p ↦ ((v p : ℝ) : ℂ)).IsHermitian := fun v ↦
    isHermitian_diagonal_of_self_adjoint _ (funext fun p ↦ Complex.conj_ofReal _)
  refine ⟨isHermitian_mul_mul_conjTranspose W (hreal _),
    isHermitian_mul_mul_conjTranspose W (hreal _), ?_, ?_, ?_⟩
  · rw [halfLogS, unitary_conj_mul hWW, diagonal_mul_diagonal]
    have : (fun p ↦ ((Real.cos (n p * π) : ℝ) : ℂ) * ((Real.cos (n p * π) : ℝ) : ℂ)) = fun _ ↦ 1 := by
      funext p
      have hs : Real.sin (n p * π) = 0 := Real.sin_int_mul_pi (n p)
      have hc : Real.cos (n p * π) ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq ((n p : ℝ) * π)]
      rw [← Complex.ofReal_mul, ← sq, hc, Complex.ofReal_one]
    rw [this, diagonal_one, mul_one, hWW']
  · rw [halfLogS, halfLogF, evol_unitary_conj hWW hWW', evol_diagonal_real, unitary_conj_mul hWW,
      unitary_conj_mul hWW, diagonal_mul_diagonal, diagonal_mul_diagonal]
    exact congrArg (fun D ↦ W * D * star W) (congrArg diagonal (funext fun p ↦ mul_comm _ _))
  · conv_lhs => rw [eigen_decomp_of_isHermitian hA]
    rw [halfLogS, halfLogF, evol_unitary_conj hWW hWW', evol_unitary_conj hWW hWW',
      evol_diagonal_real, evol_diagonal_real, unitary_conj_mul hWW, diagonal_mul_diagonal]
    exact congrArg (fun D ↦ W * D * star W)
      (congrArg diagonal (funext fun p ↦ (exp_half_shift (hA.eigenvalues p) (n p)).symm))

/-- **The width of the logarithm:** if every `λ_p - 2π n_p` lies in `[m, m + w]`, `‖ad_F‖ ≤ w`. -/
theorem norm_adL_halfLogF_le {A : 𝕄} (hA : A.IsHermitian) (n : Fin d → ℤ) {m w : ℝ} (hw0 : 0 ≤ w)
    (hmn : ∀ p, hA.eigenvalues p - 2 * π * n p ∈ Icc m (m + w)) : ‖adL (halfLogF hA n)‖ ≤ w := by
  set W : 𝕄 := (hA.eigenvectorUnitary : 𝕄) with hW
  have hWW : star W * W = 1 := Unitary.coe_star_mul_self _
  have hWW' : W * star W = 1 := Unitary.coe_mul_star_self _
  set c : ℝ := m + w / 2 with hc
  have e : halfLogF hA n - ((c : ℝ) : ℂ) • 1 =
      W * diagonal (fun p ↦ ((hA.eigenvalues p - 2 * π * n p - c : ℝ) : ℂ)) * star W := by
    have h1 : ((c : ℝ) : ℂ) • (1 : 𝕄) = W * diagonal (fun _ ↦ ((c : ℝ) : ℂ)) * star W := by
      rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, mul_one, Matrix.smul_mul, hWW']
    rw [h1, halfLogF, ← hW, ← sub_mul, ← mul_sub, diagonal_sub]
    congr 3
    funext p
    push_cast; ring
  have hD : ‖halfLogF hA n - ((c : ℝ) : ℂ) • 1‖ ≤ w / 2 := by
    rw [e]
    refine (norm_unitary_conj_le hWW hWW' _).trans ?_
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun p ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    have := hmn p
    constructor <;> linarith [this.1, this.2]
  refine ContinuousLinearMap.opNorm_le_bound _ hw0 fun E ↦ ?_
  refine (norm_adL_apply_le _ E (((c : ℝ)) : ℂ)).trans ?_
  have hE := norm_nonneg E
  nlinarith

/-- **Half logarithms exist under a free arc:** for `A` Hermitian with `FreeArc hA w` there are `F`, `S` with
`IsHalfLog A F S` and `‖ad_F‖ ≤ w`. -/
theorem exists_halfLog {A : 𝕄} (hA : A.IsHermitian) {w : ℝ} (hw0 : 0 ≤ w) (hfree : FreeArc hA w) :
    ∃ F S : 𝕄, IsHalfLog A F S ∧ ‖adL F‖ ≤ w := by
  obtain ⟨m, hm⟩ := hfree
  choose n hn using hm
  exact ⟨halfLogF hA n, halfLogS hA n, isHalfLog_halfLog hA n, norm_adL_halfLogF_le hA n hw0 hn⟩

/-- Width `≤ w < 2π` gives an invertible cell average with `‖S(ad_F)⁻¹‖ ≤ κ̂(w)`. -/
theorem cellAvgInv_bound_of_norm_adL [NeZero d] {F : 𝕄} {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hF : ‖adL F‖ ≤ w) : IsUnit (cellAvgL F) ∧ ‖cellAvgInv F‖ ≤ khatScalar w := by
  have hF' : ‖adL F‖ < 2 * π := hF.trans_lt hw
  refine ⟨isUnit_cellAvgL_of_norm_adL hF', ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (khatScalar_nonneg hw0) fun Y ↦ ?_
  rw [cellAvgInv_eq_khatOp hF']
  exact norm_khatOp_le hF hw Y

/-- **Pigeonhole: a free arc always exists.** The `d` eigenvalues of a Hermitian `A`, taken modulo `2π`, miss one
of the `d + 1` arcs `[2πj/(d+1), 2π(j+1)/(d+1))`, so `FreeArc hA (2πd/(d+1))`. -/
theorem freeArc_of_dim {A : 𝕄} (hA : A.IsHermitian) : FreeArc hA (2 * π * d / (d + 1)) := by
  have hπ : 0 < 2 * π := by positivity
  set δ : ℝ := 2 * π / (d + 1) with hδ
  have hd1 : (0 : ℝ) < d + 1 := by positivity
  have hδ0 : 0 < δ := by positivity
  have h2π : 2 * π = (d + 1) * δ := by rw [hδ]; field_simp
  have e : 2 * π * d / (d + 1) = d * δ := by rw [hδ]; field_simp
  set x : Fin d → ℝ := fun p ↦ toIcoMod hπ 0 (hA.eigenvalues p) with hx
  have hxI : ∀ p, x p ∈ Ico 0 (2 * π) := fun p ↦ by
    simpa using toIcoMod_mem_Ico hπ 0 (hA.eigenvalues p)
  have hxn : ∀ p, hA.eigenvalues p - 2 * π * (toIcoDiv hπ 0 (hA.eigenvalues p) : ℤ) = x p := by
    intro p
    simp only [hx]
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
    ring
  have hfl : ∀ p, ⌊x p / δ⌋₊ < d + 1 := fun p ↦ by
    rw [Nat.floor_lt (div_nonneg (hxI p).1 hδ0.le), div_lt_iff₀ hδ0]
    push_cast
    linarith [(hxI p).2]
  set f : Fin d → Fin (d + 1) := fun p ↦ ⟨⌊x p / δ⌋₊, hfl p⟩ with hf
  have hns : ¬ Function.Surjective f := fun h ↦ by
    have := Fintype.card_le_of_surjective f h
    simp at this
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, ∀ p, f p ≠ j₀ := by
    by_contra h
    push_neg at h
    exact hns h
  have hj₀d : ((j₀ : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.lt_succ_iff.mp j₀.2
  have hj₀δ : ((j₀ : ℕ) : ℝ) * δ ≤ d * δ := mul_le_mul_of_nonneg_right hj₀d hδ0.le
  have hj₀0 : 0 ≤ ((j₀ : ℕ) : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ0.le
  refine ⟨(((j₀ : ℕ) : ℝ) + 1) * δ, fun p ↦ ?_⟩
  have hout : ¬ (x p ∈ Ico (((j₀ : ℕ) : ℝ) * δ) ((((j₀ : ℕ) : ℝ) + 1) * δ)) := by
    intro hin
    apply hj₀ p
    apply Fin.ext
    show ⌊x p / δ⌋₊ = (j₀ : ℕ)
    rw [Nat.floor_eq_iff (div_nonneg (hxI p).1 hδ0.le), le_div_iff₀ hδ0, div_lt_iff₀ hδ0]
    exact ⟨hin.1, hin.2⟩
  rw [e]
  have hx0 := (hxI p).1
  have hx2 := (hxI p).2
  by_cases hge : (((j₀ : ℕ) : ℝ) + 1) * δ ≤ x p
  · refine ⟨toIcoDiv hπ 0 (hA.eigenvalues p), ?_⟩
    rw [hxn p]
    exact ⟨hge, by linarith⟩
  · push_neg at hge
    have hlt : x p < ((j₀ : ℕ) : ℝ) * δ := by
      by_contra h
      push_neg at h
      exact hout ⟨h, hge⟩
    refine ⟨toIcoDiv hπ 0 (hA.eigenvalues p) - 1, ?_⟩
    have e2 : hA.eigenvalues p - 2 * π * ((toIcoDiv hπ 0 (hA.eigenvalues p) - 1 : ℤ) : ℝ) =
        x p + 2 * π := by
      rw [← hxn p]; push_cast; ring
    rw [e2]
    constructor <;> linarith

set_option maxHeartbeats 1600000 in
/-- **Theorem C under a free arc (samples-any.tex, Theorem `thm:anyH`), dimension-free.** For every `K`,
`0 ≤ w < 2π` and `b ≥ 0` there is `C` (depending on `K`, `w`, `b` only) such that for every dimension `d ≥ 1`
and every Hermitian `H ∈ C^{K+1}([0, 1])` with `‖H^{(m)}‖ ≤ b` (`1 ≤ m ≤ K + 1`) such that every `e^{-iH(s)}` and
`e^{-iH(s)/2}` leaves free an arc of length `2π - w` (`FreeArc`): there are half logarithms `F(s)` of
`e^{-iH(s)}` and `F₂(s)` of `e^{-iH(s)/2}` of width `≤ w` such that for every integer `T ≥ 2` and every
evolution `U` of `t ↦ H(t/T)` on `[0, T]` the corrected product with one factor per unit time,
`E₁ ∏_{j=1}^{T-1} e^{-i(F + Σ_{n ≤ K} T^{-n} γ̃_n)(j/T)} E₀`, is within `C / T^K` of `U(T)` (and the bulk
product within `C / T^K` of `U(T - 1/2) U(1/2)⋆`). No non-aliasing and no width hypothesis on `H`. -/
theorem samples_global_freeArc (K : ℕ) {w b : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) (hb0 : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero d] (H : ℝ → Matrix (Fin d) (Fin d) ℂ)
      (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian),
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1), FreeArc (hH s hs) w) →
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1), FreeArc (isHermitian_real_smul' ((1 : ℝ) / 2) (hH s hs)) w) →
      ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1) →
      (∀ j, 1 ≤ j → j ≤ K + 1 → ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin j H (Icc 0 1) y‖ ≤ b) →
      ∃ F S F₂ S₂ : ℝ → Matrix (Fin d) (Fin d) ℂ,
        (∀ s ∈ Icc (0 : ℝ) 1, IsHalfLog (H s) (F s) (S s) ∧ ‖adL (F s)‖ ≤ w) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, IsHalfLog (((1 : ℝ) / 2) • H s) (F₂ s) (S₂ s) ∧ ‖adL (F₂ s)‖ ≤ w) ∧
        ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → Matrix (Fin d) (Fin d) ℂ,
          IsEvolution (fun t ↦ H (t / T)) U 0 T →
          ‖orderedProd (T - 1) (fun j : Fin (T - 1) ↦
                sampExpAny H F S K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) -
              U (T - 1 / 2) * star (U (1 / 2))‖ ≤ C / T ^ K ∧
          ‖sampExpAny (fun t ↦ ((1 : ℝ) / 2) • H t) F₂ S₂ K (1 / (2 * T)) (1 - 1 / (4 * T)) *
              orderedProd (T - 1) (fun j : Fin (T - 1) ↦
                sampExpAny H F S K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) *
              sampExpAny (fun t ↦ ((1 : ℝ) / 2) • H t) F₂ S₂ K (1 / (2 * T)) (1 / (4 * T)) - U T‖ ≤
            C / T ^ K := by
  obtain ⟨C, hC0, hC⟩ := samples_global_any K (khatScalar_nonneg hw0) hb0
  refine ⟨C, hC0, ?_⟩
  intro d _ H hH hfree hfree2 hsm hb
  have ex1 : ∀ s, ∃ FS : Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ,
      s ∈ Icc (0 : ℝ) 1 → IsHalfLog (H s) FS.1 FS.2 ∧ ‖adL FS.1‖ ≤ w := by
    intro s
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · obtain ⟨F, S, h1, h2⟩ := exists_halfLog (hH s hs) hw0 (hfree s hs)
      exact ⟨(F, S), fun _ ↦ ⟨h1, h2⟩⟩
    · exact ⟨(0, 0), fun h ↦ absurd h hs⟩
  have ex2 : ∀ s, ∃ FS : Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ,
      s ∈ Icc (0 : ℝ) 1 → IsHalfLog (((1 : ℝ) / 2) • H s) FS.1 FS.2 ∧ ‖adL FS.1‖ ≤ w := by
    intro s
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · obtain ⟨F, S, h1, h2⟩ := exists_halfLog _ hw0 (hfree2 s hs)
      exact ⟨(F, S), fun _ ↦ ⟨h1, h2⟩⟩
    · exact ⟨(0, 0), fun h ↦ absurd h hs⟩
  choose FS hFS using ex1
  choose FS2 hFS2 using ex2
  refine ⟨fun s ↦ (FS s).1, fun s ↦ (FS s).2, fun s ↦ (FS2 s).1, fun s ↦ (FS2 s).2,
    fun s hs ↦ hFS s hs, fun s hs ↦ hFS2 s hs, ?_⟩
  intro T hT U hU
  exact hC d H _ _ _ _ hH (fun s hs ↦ (hFS s hs).1)
    (fun s hs ↦ (cellAvgInv_bound_of_norm_adL hw0 hw (hFS s hs).2).1)
    (fun s hs ↦ (cellAvgInv_bound_of_norm_adL hw0 hw (hFS s hs).2).2)
    (fun s hs ↦ (hFS2 s hs).1)
    (fun s hs ↦ (cellAvgInv_bound_of_norm_adL hw0 hw (hFS2 s hs).2).1)
    (fun s hs ↦ (cellAvgInv_bound_of_norm_adL hw0 hw (hFS2 s hs).2).2) hsm hb T hT U hU

/-- **Theorem C for any Hamiltonian (owner target S6).** For every `K`, `b ≥ 0` and dimension `d ≥ 1` there
is `C` such that for every Hermitian `H ∈ C^{K+1}([0, 1])` with `‖H^{(m)}‖ ≤ b` (`1 ≤ m ≤ K + 1`) — no spectral
hypothesis at all — there are half logarithms `F(s)`, `F₂(s)` of width `≤ 2πd/(d+1)` for which the corrected
product with one factor per unit time is within `C / T^K` of `U(T)` for every integer `T ≥ 2`. -/
theorem samples_global_any_hamiltonian (K : ℕ) {b : ℝ} (hb0 : 0 ≤ b) (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (H : ℝ → Matrix (Fin d) (Fin d) ℂ),
      (∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) →
      ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1) →
      (∀ j, 1 ≤ j → j ≤ K + 1 → ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin j H (Icc 0 1) y‖ ≤ b) →
      ∃ F S F₂ S₂ : ℝ → Matrix (Fin d) (Fin d) ℂ,
        (∀ s ∈ Icc (0 : ℝ) 1, IsHalfLog (H s) (F s) (S s) ∧ ‖adL (F s)‖ ≤ 2 * π * d / (d + 1)) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, IsHalfLog (((1 : ℝ) / 2) • H s) (F₂ s) (S₂ s) ∧
          ‖adL (F₂ s)‖ ≤ 2 * π * d / (d + 1)) ∧
        ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → Matrix (Fin d) (Fin d) ℂ,
          IsEvolution (fun t ↦ H (t / T)) U 0 T →
          ‖sampExpAny (fun t ↦ ((1 : ℝ) / 2) • H t) F₂ S₂ K (1 / (2 * T)) (1 - 1 / (4 * T)) *
              orderedProd (T - 1) (fun j : Fin (T - 1) ↦
                sampExpAny H F S K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) *
              sampExpAny (fun t ↦ ((1 : ℝ) / 2) • H t) F₂ S₂ K (1 / (2 * T)) (1 / (4 * T)) - U T‖ ≤
            C / T ^ K := by
  have hd1 : (0 : ℝ) < d + 1 := by positivity
  have hw0 : 0 ≤ 2 * π * d / (d + 1) := by positivity
  have hw : 2 * π * d / (d + 1) < 2 * π := by
    rw [div_lt_iff₀ hd1]; nlinarith [Real.pi_pos]
  obtain ⟨C, hC0, hC⟩ := samples_global_freeArc K hw0 hw hb0
  refine ⟨C, hC0, fun H hH hsm hb ↦ ?_⟩
  obtain ⟨F, S, F₂, S₂, h1, h2, h3⟩ := hC d H hH (fun s hs ↦ freeArc_of_dim (hH s hs))
    (fun s hs ↦ freeArc_of_dim _) hsm hb
  exact ⟨F, S, F₂, S₂, h1, h2, fun T hT U hU ↦ (h3 T hT U hU).2⟩

end RoundedClocksExt
