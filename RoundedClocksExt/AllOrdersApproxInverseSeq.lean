/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersApproxInverseUniform

/-!
# One constant for a fast-converging sequence of targets (target H5 (d), the gluing step)

`approx_inverse_full_uniform` gives one pair `(T₀, C)` for a compact smooth finite-dimensional family of targets.
Here the targets are a sequence `G k` converging to a non-aliased limit `G∞` fast in every `C^j`
(`‖D^j (G k − G∞)‖ ≤ 4^{-k²}` on `ℝ` for `j ≤ k`). One pair `(T₀, C)` serves every `G k`.

The proof glues the tail of the sequence into one family on `Λ = [0, 1]`,
`F(θ, s) = G∞(s) + Σ_{k ≥ k₀} χ(2^k θ) (G k − G∞)(s)`, with `χ` a bump equal to `1` at `1` and supported in
`(3/4, 5/4)`. The bumps have disjoint supports, so `F(2^{-k}, ·) = G k`; the fast convergence makes the series of
derivatives summable, so `F` is jointly `C^∞` (`contDiff_tsum_of_eventually`); and for `k₀` large every value of
`F` lies within the non-aliasing neighbourhood of the compact set `G∞([0, 1])`. The finitely many `k < k₀` are
handled one at a time by `approx_inverse_full`.

* `approx_inverse_full_seq`: the full-evolution estimate with sampled end cells, `T₀, C` chosen before `k` and `T`.

This is the Lean form of the gluing step of `linear-identity.tex` prop:H5jet. The remaining step there (extract a
fast-converging subsequence by Arzelà–Ascoli from a class with given jet bounds and margin) is not formalized.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff Nat
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

section InverseSeq

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- Two dilates `2^k θ`, `2^m θ` in `(3/4, 5/4)` force `k = m`. -/
theorem dilate_ball_inj {θ : ℝ} {k m : ℕ} (hk : (2 : ℝ) ^ k * θ ∈ Metric.ball (1 : ℝ) (1 / 4))
    (hm : (2 : ℝ) ^ m * θ ∈ Metric.ball (1 : ℝ) (1 / 4)) : k = m := by
  have key : ∀ {a b : ℕ}, a < b → (2 : ℝ) ^ a * θ ∈ Metric.ball (1 : ℝ) (1 / 4) →
      (2 : ℝ) ^ b * θ ∈ Metric.ball (1 : ℝ) (1 / 4) → False := by
    intro a b hab ha hb
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ha hb
    have h2 : (2 : ℝ) ^ b * θ = 2 ^ (b - a) * (2 ^ a * θ) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hab.le]
    have h3 : (2 : ℝ) ≤ 2 ^ (b - a) := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (b - a) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h4 : 2 * (2 ^ a * θ) ≤ 2 ^ (b - a) * (2 ^ a * θ) :=
      mul_le_mul_of_nonneg_right h3 (by linarith)
    linarith
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact key h hk hm
  · exact key h hm hk

theorem two_pow_mul_quarter_le (k n : ℕ) (hnk : n ≤ k) :
    (2 : ℝ) ^ (k * n) * (1 / 4) ^ (k ^ 2) ≤ (1 / 2) ^ k := by
  have h1 : (2 : ℝ) ^ (k * n) ≤ 2 ^ (k ^ 2) :=
    pow_le_pow_right₀ (by norm_num) (by rw [sq]; exact Nat.mul_le_mul_left k hnk)
  have h2 : (1 / 4 : ℝ) ^ (k ^ 2) = (1 / 2) ^ (k ^ 2) * (1 / 2) ^ (k ^ 2) := by
    rw [← mul_pow]; norm_num
  have h3 : (2 : ℝ) ^ (k ^ 2) * (1 / 2) ^ (k ^ 2) = 1 := by rw [← mul_pow]; norm_num
  have h4 : (1 / 2 : ℝ) ^ (k ^ 2) ≤ (1 / 2) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
  calc (2 : ℝ) ^ (k * n) * (1 / 4) ^ (k ^ 2) ≤ 2 ^ (k ^ 2) * (1 / 4) ^ (k ^ 2) := by gcongr
    _ = (1 / 2) ^ (k ^ 2) := by rw [h2, ← mul_assoc, h3, one_mul]
    _ ≤ (1 / 2) ^ k := h4

theorem norm_iteratedFDeriv_comp_fst_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}
    (hf : ContDiff ℝ ∞ f) (i : ℕ) (p : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ i (fun p : ℝ × ℝ ↦ f p.1) p‖ ≤ ‖iteratedFDeriv ℝ i f p.1‖ := by
  have e : (fun p : ℝ × ℝ ↦ f p.1) = f ∘ (ContinuousLinearMap.fst ℝ ℝ ℝ) := rfl
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ hf p (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  calc ‖iteratedFDeriv ℝ i f p.1‖ * ∏ _j : Fin i, ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖
      ≤ ‖iteratedFDeriv ℝ i f p.1‖ * 1 := by
        gcongr
        exact Finset.prod_le_one (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ ContinuousLinearMap.norm_fst_le ..
    _ = _ := mul_one _

theorem norm_iteratedFDeriv_comp_snd_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}
    (hf : ContDiff ℝ ∞ f) (i : ℕ) (p : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ i (fun p : ℝ × ℝ ↦ f p.2) p‖ ≤ ‖iteratedFDeriv ℝ i f p.2‖ := by
  have e : (fun p : ℝ × ℝ ↦ f p.2) = f ∘ (ContinuousLinearMap.snd ℝ ℝ ℝ) := rfl
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ hf p (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  calc ‖iteratedFDeriv ℝ i f p.2‖ * ∏ _j : Fin i, ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖
      ≤ ‖iteratedFDeriv ℝ i f p.2‖ * 1 := by
        gcongr
        exact Finset.prod_le_one (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ ContinuousLinearMap.norm_snd_le ..
    _ = _ := mul_one _

/-- The derivative bound for one glued term `χ(2^k θ) D(s)`. -/
theorem norm_iteratedFDeriv_bump_term_le {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {n : ℕ} {B : ℝ}
    (hB : ∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ B) {D : ℝ → 𝕄} (hD : ContDiff ℝ ∞ D) {k : ℕ}
    (hnk : n ≤ k) (hDb : ∀ j ≤ k, ∀ s, ‖iteratedFDeriv ℝ j D s‖ ≤ (1 / 4) ^ (k ^ 2)) (p : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ n (fun p : ℝ × ℝ ↦ χ ((2 : ℝ) ^ k * p.1) • D p.2) p‖ ≤ 2 ^ n * B * (1 / 2) ^ k := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) 0)
  have hχk : ContDiff ℝ ∞ (fun x : ℝ ↦ χ ((2 : ℝ) ^ k * x)) := hχ.comp (contDiff_const.mul contDiff_id)
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ χ ((2 : ℝ) ^ k * p.1)) := hχk.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ D p.2) := hD.comp contDiff_snd
  have ha : ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun p : ℝ × ℝ ↦ χ ((2 : ℝ) ^ k * p.1)) p‖ ≤ 2 ^ (k * n) * B := by
    intro i hi
    refine (norm_iteratedFDeriv_comp_fst_le hχk i p).trans ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_comp_const_mul (hχ.of_le (by exact_mod_cast le_top)),
      norm_mul, norm_pow, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_of_nonneg (by positivity),
      ← pow_mul]
    have hpow : (2 : ℝ) ^ (k * i) ≤ 2 ^ (k * n) :=
      pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left k hi)
    exact mul_le_mul hpow (hB i hi _) (norm_nonneg _) (by positivity)
  have hb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun p : ℝ × ℝ ↦ D p.2) p‖ ≤ (1 / 4) ^ (k ^ 2) := fun i hi ↦
    (norm_iteratedFDeriv_comp_snd_le hD i p).trans (hDb i (hi.trans hnk) _)
  refine (norm_iteratedFDeriv_smul_le h1 h2 p (n := n) (by exact_mod_cast le_top)).trans ?_
  calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun p : ℝ × ℝ ↦ χ ((2 : ℝ) ^ k * p.1)) p‖ *
        ‖iteratedFDeriv ℝ (n - i) (fun p : ℝ × ℝ ↦ D p.2) p‖
      ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (2 ^ (k * n) * B) * (1 / 4) ^ (k ^ 2) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (ha i hi') (by positivity))
          (hb (n - i) (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)
    _ = 2 ^ n * B * ((2 : ℝ) ^ (k * n) * (1 / 4) ^ (k ^ 2)) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        have : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) = 2 ^ n := by
          exact_mod_cast Nat.sum_range_choose n
        rw [this]; ring
    _ ≤ 2 ^ n * B * (1 / 2) ^ k := by
        gcongr
        exact two_pow_mul_quarter_le k n hnk

/-- The bump: `1` on `[7/8, 9/8]`, support `(3/4, 5/4)`. -/
def seqBump : ContDiffBump (1 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

/-- The glued family `F(θ, s) = G∞(s) + Σ_{k ≥ k₀} χ(2^k θ) (G k − G∞)(s)`. -/
def glueFam (G : ℕ → ℝ → 𝕄) (G₀ : ℝ → 𝕄) (k₀ : ℕ) (θ s : ℝ) : 𝕄 :=
  G₀ s + ∑' k, (if k₀ ≤ k then seqBump ((2 : ℝ) ^ k * θ) • (G k s - G₀ s) else 0)

theorem glueFam_eq (G : ℕ → ℝ → 𝕄) (G₀ : ℝ → 𝕄) (k₀ : ℕ) (θ s : ℝ) :
    ∃ k, k₀ ≤ k ∧ ∃ t : ℝ, |t| ≤ 1 ∧ glueFam G G₀ k₀ θ s = G₀ s + t • (G k s - G₀ s) := by
  by_cases h : ∃ k, k₀ ≤ k ∧ (2 : ℝ) ^ k * θ ∈ Metric.ball (1 : ℝ) (1 / 4)
  · obtain ⟨k, hk, hkb⟩ := h
    refine ⟨k, hk, seqBump ((2 : ℝ) ^ k * θ), ?_, ?_⟩
    · rw [abs_of_nonneg seqBump.nonneg]; exact seqBump.le_one
    · unfold glueFam
      rw [tsum_eq_single k, if_pos hk]
      intro m hm
      split_ifs with hm0
      · have : seqBump ((2 : ℝ) ^ m * θ) = 0 := by
          by_contra hne
          have hmem : (2 : ℝ) ^ m * θ ∈ Function.support seqBump := hne
          rw [seqBump.support_eq] at hmem
          exact hm (dilate_ball_inj hmem hkb)
        rw [this, zero_smul]
      · rfl
  · push_neg at h
    refine ⟨k₀, le_rfl, 0, by simp, ?_⟩
    unfold glueFam
    rw [zero_smul, add_zero]
    have : (fun k ↦ (if k₀ ≤ k then seqBump ((2 : ℝ) ^ k * θ) • (G k s - G₀ s) else 0 : 𝕄)) = fun _ ↦ 0 := by
      funext k
      split_ifs with hk
      · have : seqBump ((2 : ℝ) ^ k * θ) = 0 := by
          by_contra hne
          have hmem : (2 : ℝ) ^ k * θ ∈ Function.support seqBump := hne
          rw [seqBump.support_eq] at hmem
          exact h k hk hmem
        rw [this, zero_smul]
      · rfl
    rw [this, tsum_zero, add_zero]

theorem glueFam_at (G : ℕ → ℝ → 𝕄) (G₀ : ℝ → 𝕄) {k₀ k : ℕ} (hk : k₀ ≤ k) :
    glueFam G G₀ k₀ ((1 / 2) ^ k) = G k := by
  funext s
  have h1 : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
  unfold glueFam
  rw [tsum_eq_single k, if_pos hk, h1, seqBump.one_of_mem_closedBall (Metric.mem_closedBall_self seqBump.rIn_pos.le), one_smul, add_sub_cancel]
  intro m hm
  split_ifs with hm0
  · have : seqBump ((2 : ℝ) ^ m * (1 / 2) ^ k) = 0 := by
      by_contra hne
      have hmem : (2 : ℝ) ^ m * (1 / 2) ^ k ∈ Function.support seqBump := hne
      rw [seqBump.support_eq] at hmem
      refine hm (dilate_ball_inj hmem ?_)
      rw [h1]; exact Metric.mem_ball_self (by norm_num)
    rw [this, zero_smul]
  · rfl

theorem contDiff_glueFam {G : ℕ → ℝ → 𝕄} {G₀ : ℝ → 𝕄} (hG₀ : ContDiff ℝ ∞ G₀)
    (hG : ∀ k, ContDiff ℝ ∞ (G k))
    (hfast : ∀ k j, j ≤ k → ∀ s, ‖iteratedFDeriv ℝ j (fun s ↦ G k s - G₀ s) s‖ ≤ (1 / 4) ^ (k ^ 2))
    (k₀ : ℕ) : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ glueFam G G₀ k₀ p.1 p.2) := by
  have hχ : ContDiff ℝ ∞ (seqBump : ℝ → ℝ) := seqBump.contDiff
  have hbd : ∀ i : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ i (seqBump : ℝ → ℝ) x‖ ≤ C := fun i ↦
    (hχ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (seqBump.hasCompactSupport.iteratedFDeriv i)
  choose Cb hCb using hbd
  set B : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.range (n + 1), |Cb i| with hBdef
  have hB : ∀ n, ∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i (seqBump : ℝ → ℝ) x‖ ≤ B n := fun n i hi x ↦
    ((hCb i x).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i ↦ |Cb i|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
  have hD : ∀ k, ContDiff ℝ ∞ (fun s ↦ G k s - G₀ s) := fun k ↦ (hG k).sub hG₀
  set f : ℕ → ℝ × ℝ → 𝕄 := fun k ↦
    if k₀ ≤ k then (fun p : ℝ × ℝ ↦ seqBump ((2 : ℝ) ^ k * p.1) • (G k p.2 - G₀ p.2)) else 0 with hfdef
  have hf : ∀ k, ContDiff ℝ ∞ (f k) := by
    intro k
    simp only [hfdef]
    split_ifs
    · exact (hχ.comp (contDiff_const.mul contDiff_fst)).smul ((hD k).comp contDiff_snd)
    · exact contDiff_const
  have hsum : ContDiff ℝ ∞ (fun p ↦ ∑' k, f k p) := by
    refine contDiff_tsum_of_eventually (v := fun n k ↦ 2 ^ n * B n * (1 / 2) ^ k) hf
      (fun n _ ↦ (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _) ?_
    intro n _
    rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop]
    refine ⟨max n k₀, fun k hk p ↦ ?_⟩
    have hfk : f k = fun p : ℝ × ℝ ↦ seqBump ((2 : ℝ) ^ k * p.1) • (G k p.2 - G₀ p.2) := by
      simp only [hfdef]; rw [if_pos (le_of_max_le_right hk)]
    rw [hfk]
    exact norm_iteratedFDeriv_bump_term_le hχ (hB n) (hD k) (le_of_max_le_left hk) (hfast k) p
  have : (fun p : ℝ × ℝ ↦ glueFam G G₀ k₀ p.1 p.2) = fun p ↦ G₀ p.2 + ∑' k, f k p := by
    funext p
    unfold glueFam
    congr 1
    refine tsum_congr fun k ↦ ?_
    simp only [hfdef]
    split_ifs <;> rfl
  rw [this]
  exact (hG₀.comp contDiff_snd).add hsum

set_option maxHeartbeats 800000 in
/-- **The approximate inverse, one constant for a fast-converging sequence of targets.** Let `G∞` and every
`G k` be `C^∞` on `ℝ`, Hermitian and non-aliased on `[0, 1]`, with `‖D^j (G k − G∞)(s)‖ ≤ 4^{-k²}` for all
`s ∈ ℝ` and `j ≤ k`. Then for every `K` there are `T₀` and `C ≥ 0`, chosen before `k` and `T`, such that for every
`k`, integer `T ≥ T₀` and evolution `U` of `t ↦ G k (t/T)` on `[0, T]`:
`‖E_1 · e^{−iH_k^{(T)}((T−1)/T)} ⋯ e^{−iH_k^{(T)}(1/T)} · E_0 − U(T)‖ ≤ C/T^K`, with
`H_k^{(T)} = G k − Σ_{n ≤ K} T^{-n} psiInv (G k) n` and the sampled end cells `E_0`, `E_1` of `G k`. -/
theorem approx_inverse_full_seq {G : ℕ → ℝ → 𝕄} {G₀ : ℝ → 𝕄} (hG₀ : ContDiff ℝ ∞ G₀)
    (hG : ∀ k, ContDiff ℝ ∞ (G k))
    (hG₀h : ∀ s ∈ Icc (0 : ℝ) 1, (G₀ s).IsHermitian)
    (hna₀ : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), NonAliased (hG₀h s hs))
    (hGh : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, (G k s).IsHermitian)
    (hna : ∀ k s (hs : s ∈ Icc (0 : ℝ) 1), NonAliased (hGh k s hs))
    (hfast : ∀ k j, j ≤ k → ∀ s, ‖iteratedFDeriv ℝ j (fun s ↦ G k s - G₀ s) s‖ ≤ (1 / 4) ^ (k ^ 2))
    (K : ℕ) :
    ∃ T₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ T : ℕ, T₀ ≤ T → ∀ U : ℝ → 𝕄,
      IsEvolution (fun t ↦ G k (t / T)) U 0 T →
      ‖endCell (G k) T (T ^ K) ((T : ℝ) - 1 / 2) *
          orderedProd (T - 1)
            (fun j ↦ evol (invFam (G k) (psiInv (G k)) K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) *
          endCell (G k) T (T ^ K) 0 - U T‖ ≤ C / T ^ K := by
  -- the non-aliasing neighbourhood of the compact set `G∞([0, 1])`
  have hO : IsOpen {X : 𝕄 | IsUnit (cellAvgL X)} :=
    (Units.isOpen (R := 𝕄 →L[ℝ] 𝕄)).preimage (contDiff_cellAvgL_mat (d := d)).continuous
  have hS : IsCompact (G₀ '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hG₀.continuous.continuousOn
  have hSO : G₀ '' Icc 0 1 ⊆ {X : 𝕄 | IsUnit (cellAvgL X)} := by
    rintro _ ⟨s, hs, rfl⟩
    exact (isUnit_cellAvgL_iff_nonAliased (hG₀h s hs)).2 (hna₀ s hs)
  obtain ⟨δ, hδ, hδO⟩ := hS.exists_cthickening_subset_open hO hSO
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one hδ (show (1 / 4 : ℝ) < 1 by norm_num)
  -- the glued family on `Λ = [0, 1]`
  set F := glueFam G G₀ k₀ with hFdef
  have hDs : ∀ k s, ‖G k s - G₀ s‖ ≤ (1 / 4) ^ (k ^ 2) := fun k s ↦ by
    simpa [norm_iteratedFDeriv_zero] using hfast k 0 (Nat.zero_le _) s
  have hFh : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, (F θ s).IsHermitian := by
    intro θ _ s hs
    obtain ⟨k, _, t, _, he⟩ := glueFam_eq G G₀ k₀ θ s
    rw [hFdef, he]
    have hD : (G k s - G₀ s).IsHermitian := (hGh k s hs).sub (hG₀h s hs)
    refine (hG₀h s hs).add ?_
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, star_trivial, hD.eq]
  have hFna : ∀ θ (hθ : θ ∈ Icc (0 : ℝ) 1) s (hs : s ∈ Icc (0 : ℝ) 1), NonAliased (hFh θ hθ s hs) := by
    intro θ hθ s hs
    refine (isUnit_cellAvgL_iff_nonAliased _).1 (hδO ?_)
    obtain ⟨k, hk, t, ht, he⟩ := glueFam_eq G G₀ k₀ θ s
    refine Metric.mem_cthickening_of_dist_le _ (G₀ s) δ _ ⟨s, hs, rfl⟩ ?_
    rw [hFdef, he, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    calc |t| * ‖G k s - G₀ s‖ ≤ 1 * (1 / 4) ^ (k ^ 2) :=
          mul_le_mul ht (hDs k s) (norm_nonneg _) zero_le_one
      _ ≤ (1 / 4) ^ k₀ := by
          rw [one_mul]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
            (hk.trans (Nat.le_self_pow two_ne_zero k))
      _ ≤ δ := hk₀.le
  have hFsm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ F p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc 0 1) :=
    (contDiff_glueFam hG₀ hG hfast k₀).contDiffOn
  obtain ⟨T₁, C₁, hC₁, hglue⟩ := approx_inverse_full_uniform (E := ℝ) isCompact_Icc (convex_Icc 0 1)
    (uniqueDiffOn_Icc zero_lt_one) hFsm hFh hFna K
  -- the finitely many `k < k₀`, one at a time
  choose Tk Ck hCk hone using fun k ↦ approx_inverse_full (hG k).contDiffOn (hGh k) (hna k) K
  refine ⟨max T₁ ((Finset.range k₀).sup Tk), C₁ + ∑ k ∈ Finset.range k₀, Ck k,
    add_nonneg hC₁ (Finset.sum_nonneg fun k _ ↦ hCk k), fun k T hT U hU ↦ ?_⟩
  have hTpow : (0 : ℝ) ≤ (T : ℝ) ^ K := by positivity
  rcases Nat.lt_or_ge k k₀ with hk | hk
  · have hTk : Tk k ≤ T :=
      (Finset.le_sup (f := Tk) (Finset.mem_range.2 hk)).trans (le_of_max_le_right hT)
    refine (hone k T hTk U hU).trans (div_le_div_of_nonneg_right ?_ hTpow)
    have : Ck k ≤ ∑ k ∈ Finset.range k₀, Ck k :=
      Finset.single_le_sum (f := Ck) (fun k _ ↦ hCk k) (Finset.mem_range.2 hk)
    linarith
  · have hθ : ((1 : ℝ) / 2) ^ k ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
    have hFk : F ((1 / 2) ^ k) = G k := glueFam_at G G₀ hk
    have hU' : IsEvolution (fun t ↦ F ((1 / 2) ^ k) (t / T)) U 0 T := by rw [hFk]; exact hU
    have h := hglue _ hθ T (le_of_max_le_left hT) U hU'
    rw [hFk] at h
    refine h.trans (div_le_div_of_nonneg_right ?_ hTpow)
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range k₀) ↦ hCk k]

end InverseSeq

end RoundedClocksExt
