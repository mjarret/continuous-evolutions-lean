/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersBlockDiag

/-!
# Lemma `unif` (item (10)): the cited JRS theorem, uniform over a bounded family

`jrs_uniform_family`: the cited theorem of Jansen–Ruskai–Seiler (`JRSSecondAdiabatic`, a hypothesis) implies
`LemUnif d K` for every `K ≥ 1` (allorders.tex, Lemma `lem:unif`), by applying it once to the block-diagonal family
`s ↦ ⨁ᵢ Fᵢ(s)` on `ℓ²(ι; ℂ^d)`:

* `hasDerivWithinAt_blockDiag`: a uniform first-order Taylor bound on the blocks makes `⨁ fᵢ` differentiable in the
  operator norm with derivative `⨁ fᵢ'`; `norm_taylor1_le`, `norm_sub_le_of_hasDerivWithinAt` supply the bounds;
* `contDiffOn_of_hasDerivWithinAt_seq_finite`: a finite chain of derivatives gives `C^n`;
* `contDiffOn_blockDiag`: uniform `C^{K+2}` bounds make `⨁ Fᵢ` of class `C^{K+1}` in the operator norm;
* `isPropagator_blockDiag`: `⨁ᵢ Uᵢ(Ts)` is the propagator of `⨁ Fᵢ` at the time scale `T`;
* `jrs_uniform_family`: Lemma `unif`; then `cor_dat` is Corollary `cor:dat` with the cited JRS theorem as its only
  hypothesis beyond the .tex's.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff InnerProductSpace ENNReal
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

section Calc

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- Mean value bound on `[0, 1]`. -/
theorem norm_sub_le_of_hasDerivWithinAt {g g' : ℝ → 𝕄}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Icc 0 1) t) {M : ℝ}
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖g' t‖ ≤ M) {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    ‖g r - g s‖ ≤ M * |r - s| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg hM (convex_Icc 0 1) hs hr
  rwa [Real.norm_eq_abs] at h

/-- First-order Taylor bound from a Lipschitz derivative. -/
theorem norm_taylor1_le {g g' : ℝ → 𝕄} {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Icc 0 1) t) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ t ∈ Icc (0 : ℝ) 1, ‖g' t - g' s‖ ≤ L * |t - s|) :
    ‖g r - g s - (r - s) • g' s‖ ≤ L * (r - s) ^ 2 := by
  set h : ℝ → 𝕄 := fun t ↦ g t - g s - (t - s) • g' s with hhdef
  have hsub : uIcc s r ⊆ Icc 0 1 := uIcc_subset_Icc hs hr
  have hh : ∀ t ∈ uIcc s r, HasDerivWithinAt h (g' t - g' s) (uIcc s r) t := by
    intro t ht
    have h1 := (hg t (hsub ht)).mono hsub
    have h2 : HasDerivWithinAt (fun t : ℝ ↦ (t - s) • g' s) ((1 : ℝ) • g' s) (uIcc s r) t :=
      ((hasDerivWithinAt_id t _).sub_const s).smul_const (g' s)
    have h3 := (h1.sub_const (g s)).sub h2
    rw [one_smul] at h3
    exact h3
  have hbound : ∀ t ∈ uIcc s r, ‖g' t - g' s‖ ≤ L * |r - s| := fun t ht ↦
    (hL t (hsub ht)).trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc ht) hL0)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hh hbound (convex_uIcc s r)
    left_mem_uIcc right_mem_uIcc
  have hs0 : h s = 0 := by simp [hhdef]
  rw [hs0, sub_zero, Real.norm_eq_abs] at hmv
  calc ‖g r - g s - (r - s) • g' s‖ = ‖h r‖ := rfl
    _ ≤ L * |r - s| * |r - s| := hmv
    _ = L * (r - s) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- A finite chain of derivatives within `D` gives `C^n` on `D`. -/
theorem contDiffOn_of_hasDerivWithinAt_seq_finite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set ℝ} (hD : UniqueDiffOn ℝ D) (n : ℕ) :
    ∀ g : ℕ → ℝ → E, (∀ m < n, ∀ s ∈ D, HasDerivWithinAt (g m) (g (m + 1) s) D s) →
      ContinuousOn (g n) D → ContDiffOn ℝ n (g 0) D := by
  induction n with
  | zero =>
    intro g _ hc
    rw [Nat.cast_zero, contDiffOn_zero]
    exact hc
  | succ n ih =>
    intro g hg hc
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hD]
    refine ⟨fun s hs ↦ (hg 0 (by omega) s hs).differentiableWithinAt, by simp, ?_⟩
    have h1 : ContDiffOn ℝ n (g 1) D :=
      ih (fun m ↦ g (m + 1)) (fun m hm s hs ↦ hg (m + 1) (by omega) s hs) hc
    exact h1.congr fun s hs ↦ (hg 0 (by omega) s hs).derivWithin (hD s hs)

variable {ι : Type}

/-- The real normed-space structure of the bounded operators on `ℓ²(ι; ℂ^d)` (restriction of scalars; given
explicitly because instance search times out on this type). -/
abbrev blockCLMRealSpace : NormedSpace ℝ (BlockSpace ι d →L[ℂ] BlockSpace ι d) := NormedSpace.complexToReal

/-- Its underlying real module structure. -/
abbrev blockCLMRealModule : Module ℝ (BlockSpace ι d →L[ℂ] BlockSpace ι d) := blockCLMRealSpace.toModule

attribute [local instance high] blockCLMRealSpace blockCLMRealModule

/-- **Blockwise derivative**: a uniform first-order Taylor bound on the blocks makes `r ↦ ⨁ᵢ fᵢ(r)`
differentiable within `D` in the operator norm, with derivative `⨁ᵢ fᵢ'(s)`. -/
theorem hasDerivWithinAt_blockDiag {f f' : ι → ℝ → 𝕄} {D : Set ℝ} {s : ℝ}
    (hbd : ∀ r ∈ D, ∃ M, ∀ i, ‖f i r‖ ≤ M) (hbd' : ∃ M, ∀ i, ‖f' i s‖ ≤ M) (hs : s ∈ D) {L : ℝ}
    (htay : ∀ i, ∀ r ∈ D, ‖f i r - f i s - (r - s) • f' i s‖ ≤ L * (r - s) ^ 2) :
    HasDerivWithinAt (fun r ↦ blockDiag (fun i ↦ f i r)) (blockDiag (fun i ↦ f' i s)) D s := by
  rw [hasDerivWithinAt_iff_isLittleO]
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  have hball : Metric.ball s (c / (|L| + 1)) ∈ 𝓝 s := Metric.ball_mem_nhds _ (by positivity)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hball] with r hr hrb
  rw [Metric.mem_ball, Real.dist_eq] at hrb
  have hbdr := hbd r hr
  have hbds := hbd s hs
  have hsm : ∀ X : BlockSpace ι d →L[ℂ] BlockSpace ι d, (r - s) • X = ((r - s : ℝ) : ℂ) • X :=
    fun X ↦ RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
  have hsm' : ∀ i, (r - s) • f' i s = ((r - s : ℝ) : ℂ) • f' i s :=
    fun i ↦ RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
  have he : blockDiag (fun i ↦ f i r) - blockDiag (fun i ↦ f i s) - (r - s) • blockDiag (fun i ↦ f' i s) =
      blockDiag (fun i ↦ f i r - f i s - (r - s) • f' i s) := by
    simp only [hsm, hsm']
    rw [blockDiag_sub (bdd_sub hbdr hbds) (bdd_smul hbd' _), blockDiag_sub hbdr hbds, blockDiag_smul hbd']
  rw [he]
  have h1 : |L| * |r - s| ≤ c := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < |L| + 1)).mp hrb
    nlinarith [abs_nonneg L, abs_nonneg (r - s)]
  refine (norm_blockDiag_le (by positivity : 0 ≤ |L| * (r - s) ^ 2) fun i ↦
    (htay i r hr).trans (mul_le_mul_of_nonneg_right (le_abs_self L) (sq_nonneg _))).trans ?_
  rw [Real.norm_eq_abs]
  calc |L| * (r - s) ^ 2 = (|L| * |r - s|) * |r - s| := by rw [mul_assoc, ← sq, sq_abs]
    _ ≤ c * |r - s| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)

/-- A uniformly Lipschitz block family is continuous in the operator norm. -/
theorem continuousOn_blockDiag {f : ι → ℝ → 𝕄} (hbd : ∀ r ∈ Icc (0 : ℝ) 1, ∃ M, ∀ i, ‖f i r‖ ≤ M)
    {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ‖f i r - f i s‖ ≤ L * |r - s|) :
    ContinuousOn (fun r ↦ blockDiag (fun i ↦ f i r)) (Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro s hs ε hε
  refine ⟨ε / (L + 1), by positivity, fun r hr hrs ↦ ?_⟩
  rw [Real.dist_eq] at hrs
  rw [dist_eq_norm, ← blockDiag_sub (hbd r hr) (hbd s hs)]
  refine (norm_blockDiag_le (by positivity : 0 ≤ L * |r - s|) fun i ↦ hL i r hr s hs).trans_lt ?_
  have := (lt_div_iff₀ (by positivity : (0 : ℝ) < L + 1)).mp hrs
  nlinarith [abs_nonneg (r - s)]

/-- **Smoothness of the block family**: uniform bounds on the derivatives of order `≤ K + 2` of `C^∞` blocks make
`s ↦ ⨁ᵢ Fᵢ(s)` of class `C^{K+1}` on `[0, 1]` in the operator norm. -/
theorem contDiffOn_blockDiag (F : ι → ℝ → 𝕄) (K : ℕ) (hsm : ∀ i, ContDiffOn ℝ ∞ (F i) (Icc 0 1))
    (hbd : ∀ m ≤ K + 2, ∃ M : ℝ, ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin m (F i) (Icc 0 1) s‖ ≤ M) :
    ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) (fun s ↦ blockDiag (fun i ↦ F i s)) (Icc 0 1) := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  set f : ℕ → ι → ℝ → 𝕄 := fun m i ↦ iteratedDerivWithin m (F i) (Icc 0 1) with hfdef
  have hf : ∀ m i, ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (f m i) (f (m + 1) i x) (Icc 0 1) x := by
    intro m i x hx
    have h := (((hsm i).of_le (natCast_le_infty (m + 1))).differentiableOn_iteratedDerivWithin (m := m)
      (by exact_mod_cast (show m < m + 1 by omega)) hD x hx).hasDerivWithinAt
    rwa [← iteratedDerivWithin_succ] at h
  choose! M hM using hbd
  have hM0 : ∀ m ≤ K + 2, 0 ≤ max (M m) 0 := fun _ _ ↦ le_max_right _ _
  have hM' : ∀ m ≤ K + 2, ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ‖f m i s‖ ≤ max (M m) 0 :=
    fun m hm i s hs ↦ (hM m hm i s hs).trans (le_max_left _ _)
  set g : ℕ → ℝ → BlockSpace ι d →L[ℂ] BlockSpace ι d := fun m s ↦ blockDiag (fun i ↦ f m i s) with hgdef
  have hg0 : g 0 = fun s ↦ blockDiag (fun i ↦ F i s) := by
    funext s
    simp only [hgdef, hfdef, iteratedDerivWithin_zero]
  -- Lipschitz bounds from the next derivative
  have hlip : ∀ m ≤ K + 1, ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖f m i r - f m i s‖ ≤ max (M (m + 1)) 0 * |r - s| := fun m hm i r hr s hs ↦
    norm_sub_le_of_hasDerivWithinAt (hf m i) (fun t ht ↦ hM' (m + 1) (by omega) i t ht) hs hr
  have hchain : ∀ m < K + 1, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (g m) (g (m + 1) s) (Icc 0 1) s := by
    intro m hm s hs
    refine hasDerivWithinAt_blockDiag (fun r hr ↦ ⟨_, fun i ↦ hM' m (by omega) i r hr⟩)
      ⟨_, fun i ↦ hM' (m + 1) (by omega) i s hs⟩ hs (L := max (M (m + 2)) 0) fun i r hr ↦ ?_
    exact norm_taylor1_le hs hr (hf m i) (le_max_right _ _)
      (fun t ht ↦ hlip (m + 1) (by omega) i t ht s hs)
  have hcont : ContinuousOn (g (K + 1)) (Icc 0 1) :=
    continuousOn_blockDiag (fun r hr ↦ ⟨_, fun i ↦ hM' (K + 1) (by omega) i r hr⟩) (le_max_right _ _)
      (fun i r hr s hs ↦ hlip (K + 1) le_rfl i r hr s hs)
  have h := contDiffOn_of_hasDerivWithinAt_seq_finite hD (K + 1) g hchain hcont
  rwa [hg0] at h

/-- **The block propagator**: if `Uᵢ` is the evolution of `Fᵢ(t/T)` on `[0, T]` for every block, then
`s ↦ ⨁ᵢ Uᵢ(Ts)` is the propagator of `s ↦ ⨁ᵢ Fᵢ(s)` at the time scale `T` (JRS eq. (2), slow time). -/
theorem isPropagator_blockDiag (F : ι → ℝ → 𝕄) (hF : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (F i s).IsHermitian)
    (hsm : ∀ i, ContDiffOn ℝ ∞ (F i) (Icc 0 1))
    (hbd0 : ∃ M, ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ‖F i s‖ ≤ M)
    (hbd1 : ∃ M, ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin 1 (F i) (Icc 0 1) s‖ ≤ M)
    {T : ℝ} (hT : 0 < T) (U : ι → ℝ → 𝕄) (hU : ∀ i, IsEvolution (fun t ↦ F i (t / T)) (U i) 0 T) :
    IsPropagator T (fun s ↦ blockDiag (fun i ↦ F i s)) (fun s ↦ blockDiag (fun i ↦ U i (T * s))) := by
  obtain ⟨M0', hM0'⟩ := hbd0
  obtain ⟨M1', hM1'⟩ := hbd1
  set M0 := max M0' 0
  set M1 := max M1' 0
  have hM0 : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ‖F i s‖ ≤ M0 := fun i s hs ↦ (hM0' i s hs).trans (le_max_left _ _)
  have hM1 : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin 1 (F i) (Icc 0 1) s‖ ≤ M1 :=
    fun i s hs ↦ (hM1' i s hs).trans (le_max_left _ _)
  have hM00 : 0 ≤ M0 := le_max_right _ _
  have hM10 : 0 ≤ M1 := le_max_right _ _
  have hmapsT : MapsTo (fun s : ℝ ↦ T * s) (Icc 0 1) (Icc 0 T) := fun s hs ↦
    ⟨mul_nonneg hT.le hs.1, by nlinarith [hs.2]⟩
  have hmaps' : MapsTo (fun t : ℝ ↦ t / T) (Icc 0 T) (Icc 0 1) := fun t ht ↦
    ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩
  have hUd : ∀ i, ∀ t ∈ Icc 0 T, HasDerivWithinAt (U i) (-I • (F i (t / T) * U i t)) (Icc 0 T) t :=
    fun i ↦ hasDerivWithinAt_of_isEvolution hT (fun t ht ↦ hF i _ (hmaps' ht))
      ((hsm i).continuousOn.comp (continuous_id.div_const _).continuousOn hmaps') (hU i)
  set V : ι → ℝ → 𝕄 := fun i s ↦ U i (T * s) with hVdef
  set W : ι → ℝ → 𝕄 := fun i s ↦ (-(I * (T : ℂ))) • (F i s * V i s) with hWdef
  have hV : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (V i) (W i s) (Icc 0 1) s := by
    intro i s hs
    have hl : HasDerivWithinAt (fun s : ℝ ↦ T * s) T (Icc 0 1) s := by
      simpa using (hasDerivWithinAt_id s (Icc (0 : ℝ) 1)).const_mul T
    have h1 := (hUd i (T * s) (hmapsT hs)).scomp s hl hmapsT
    refine h1.congr_deriv ?_
    rw [mul_div_cancel_left₀ s hT.ne', RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
    congr 1
    simp only [mul_neg, neg_inj]
    exact mul_comm _ _
  have hVn : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ‖V i s‖ ≤ 1 := fun i s hs ↦
    norm_le_one_of_star_mul_self ((hU i).2.2.1 _ (hmapsT hs))
  have hnormT : ‖(-(I * (T : ℂ)))‖ = T := by
    rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
  have hWn : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ‖W i s‖ ≤ T * M0 := by
    intro i s hs
    rw [hWdef, norm_smul, hnormT]
    refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) hT.le
    calc ‖F i s‖ * ‖V i s‖ ≤ M0 * 1 := mul_le_mul (hM0 i s hs) (hVn i s hs) (norm_nonneg _) hM00
      _ = M0 := mul_one _
  have hFd : ∀ i, ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (F i) (iteratedDerivWithin 1 (F i) (Icc 0 1) x)
      (Icc 0 1) x := by
    intro i x hx
    have h := ((hsm i).differentiableOn (by simp) x hx).hasDerivWithinAt
    rwa [show derivWithin (F i) (Icc 0 1) x = iteratedDerivWithin 1 (F i) (Icc 0 1) x by
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_zero]] at h
  have hVlip : ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ‖V i r - V i s‖ ≤ T * M0 * |r - s| :=
    fun i r hr s hs ↦ norm_sub_le_of_hasDerivWithinAt (hV i) (hWn i) hs hr
  have hFlip : ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ‖F i r - F i s‖ ≤ M1 * |r - s| :=
    fun i r hr s hs ↦ norm_sub_le_of_hasDerivWithinAt (hFd i) (hM1 i) hs hr
  set L := T * (M1 + M0 * (T * M0)) with hL
  have hL0 : 0 ≤ L := by positivity
  have hWlip : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖W i t - W i s‖ ≤ L * |t - s| := by
    intro i s hs t ht
    rw [hWdef, ← smul_sub, norm_smul, hnormT]
    have he : F i t * V i t - F i s * V i s = (F i t - F i s) * V i t + F i s * (V i t - V i s) := by
      noncomm_ring
    rw [he, hL, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hT.le
    have h1 : ‖(F i t - F i s) * V i t‖ ≤ M1 * |t - s| :=
      (norm_mul_le _ _).trans (by
        simpa using mul_le_mul (hFlip i t ht s hs) (hVn i t ht) (norm_nonneg _) (by positivity))
    have h2 : ‖F i s * (V i t - V i s)‖ ≤ M0 * (T * M0 * |t - s|) :=
      (norm_mul_le _ _).trans (mul_le_mul (hM0 i s hs) (hVlip i t ht s hs) (norm_nonneg _) hM00)
    nlinarith [abs_nonneg (t - s)]
  have hVbd : ∀ r ∈ Icc (0 : ℝ) 1, ∃ M, ∀ i, ‖V i r‖ ≤ M := fun r hr ↦ ⟨1, fun i ↦ hVn i r hr⟩
  have hFbd : ∀ r ∈ Icc (0 : ℝ) 1, ∃ M, ∀ i, ‖F i r‖ ≤ M := fun r hr ↦ ⟨M0, fun i ↦ hM0 i r hr⟩
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s ↦ blockDiag (fun i ↦ V i s))
      ((-(I * (T : ℂ))) • (blockDiag (fun i ↦ F i s) * blockDiag (fun i ↦ V i s))) (Icc 0 1) s := by
    intro s hs
    have h := hasDerivWithinAt_blockDiag (f := V) (f' := W) hVbd ⟨T * M0, fun i ↦ hWn i s hs⟩ hs
      (L := L) fun i r hr ↦ norm_taylor1_le hs hr (hV i) hL0 (fun t ht ↦ hWlip i s hs t ht)
    convert h using 1
    rw [hWdef, ← blockDiag_mul (hFbd s hs) (hVbd s hs),
      ← blockDiag_smul (bdd_mul (hFbd s hs) (hVbd s hs))]
  refine ⟨fun s hs ↦ (hder s hs).continuousWithinAt, ?_, hder⟩
  show blockDiag (fun i ↦ U i (T * 0)) = 1
  simp only [mul_zero, (hU _).2.1]
  exact blockDiag_one

/-- **Lemma `lem:unif`** (allorders.tex), from the cited theorem of Jansen–Ruskai–Seiler: JRS's Theorem 2 (a
hypothesis), applied once to the block-diagonal family `s ↦ ⨁ᵢ Fᵢ(s)` on `ℓ²(ι; ℂ^d)`, is uniform over every
family with uniform `C^{K+2}` bounds, constant ends and a common band at a uniform distance `η` from the spectra. -/
theorem jrs_uniform_family (hJRS : JRSSecondAdiabatic) (K : ℕ) (hK : 1 ≤ K) : LemUnif d K := by
  intro ι F hF hsm hbd hconst bm bp hband η hη hdist
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, le_rfl, fun i ↦ isEmptyElim i⟩
  obtain ⟨i₀⟩ := hι
  obtain ⟨M0, hM0⟩ := hbd 0 (by omega)
  obtain ⟨M1, hM1⟩ := hbd 1 (by omega)
  have hbd0 : ∃ M, ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ‖F i s‖ ≤ M :=
    ⟨M0, fun i s hs ↦ by simpa only [iteratedDerivWithin_zero] using hM0 i s hs⟩
  have hbd0s : ∀ s ∈ Icc (0 : ℝ) 1, ∃ M, ∀ i, ‖F i s‖ ≤ M := fun s hs ↦
    ⟨M0, fun i ↦ by simpa only [iteratedDerivWithin_zero] using hM0 i s hs⟩
  set Hs : ℝ → BlockSpace ι d →L[ℂ] BlockSpace ι d := fun s ↦ blockDiag (fun i ↦ F i s) with hHsdef
  have hsa : ∀ s ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (Hs s) := fun s hs ↦
    isSelfAdjoint_blockDiag (hbd0s s hs) (fun i ↦ hF i s hs)
  -- block eigenvalues keep the distance `η` from the edges
  have hevd : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ i j,
      η ≤ |(hF i s hs).eigenvalues j - bm s| ∧ η ≤ |(hF i s hs).eigenvalues j - bp s| := by
    intro s hs i j
    have hmem : (((hF i s hs).eigenvalues j : ℝ) : ℂ) ∈ spectrum ℂ (F i s) := by
      rw [(hF i s hs).spectrum_eq_image_range]
      exact ⟨_, ⟨j, rfl⟩, rfl⟩
    have h := hdist i s hs _ hmem
    simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  have hgap : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ spectrum ℂ (Hs s),
      η / 2 < ‖z - (bm s : ℂ)‖ ∧ η / 2 < ‖z - (bp s : ℂ)‖ := by
    intro s hs z hz
    obtain ⟨hre, hmem⟩ := re_mem_spectrum_real (hsa s hs) hz
    have ha := spectrum_blockDiag_dist (hbd0s s hs) (fun i ↦ hF i s hs) hη
      (fun i j ↦ (hevd s hs i j).1) z.re hmem
    have hb := spectrum_blockDiag_dist (hbd0s s hs) (fun i ↦ hF i s hs) hη
      (fun i j ↦ (hevd s hs i j).2) z.re hmem
    rw [hre, ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    constructor <;> linarith
  have hbandne : ∀ s ∈ Icc (0 : ℝ) 1, ∃ x : ℝ, (x : ℂ) ∈ spectrum ℂ (Hs s) ∧ x ∈ Icc (bm s) (bp s) := by
    intro s hs
    obtain ⟨-, ⟨z, hzs, hzw⟩, -⟩ := (hband i₀).2.2 s hs
    rw [(hF i₀ s hs).spectrum_eq_image_range] at hzs
    obtain ⟨x, ⟨j, rfl⟩, rfl⟩ := hzs
    have hx : (hF i₀ s hs).eigenvalues j ∈ Ioo (bm s) (bp s) := by
      simp only [spectralWindowSet, Bool.false_eq_true, if_false, Set.mem_image] at hzw
      obtain ⟨θ, hθ, hθe⟩ := hzw
      have : θ = (hF i₀ s hs).eigenvalues j := Complex.ofReal_injective hθe
      rwa [← this]
    exact ⟨_, mem_spectrum_blockDiag (hbd0s s hs) (fun i ↦ hF i s hs) i₀ j, Ioo_subset_Icc_self hx⟩
  have hsupp : ∃ α β : ℝ, 0 < α ∧ β < 1 ∧
      ∀ s ∈ Icc (0 : ℝ) 1, s ∉ Icc α β → derivWithin Hs (Icc 0 1) s = 0 := by
    refine ⟨1 / 4, 3 / 4, by norm_num, by norm_num, fun s hs hsn ↦ ?_⟩
    rcases lt_or_ge s (1 / 4) with h1 | h1
    · have hev : Hs =ᶠ[𝓝[Icc 0 1] s] fun _ ↦ Hs 0 := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h1)] with r hr hr'
        show blockDiag (fun i ↦ F i r) = blockDiag (fun i ↦ F i 0)
        congr 1
        funext i
        exact (hconst i).1 r ⟨hr.1, (mem_Iio.mp hr').le⟩
      rw [hev.derivWithin_eq (hev.eq_of_nhdsWithin hs)]
      simp
    · have h2 : 3 / 4 < s := by
        by_contra h
        exact hsn ⟨h1, not_lt.mp h⟩
      have hev : Hs =ᶠ[𝓝[Icc 0 1] s] fun _ ↦ Hs 1 := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h2)] with r hr hr'
        show blockDiag (fun i ↦ F i r) = blockDiag (fun i ↦ F i 1)
        congr 1
        funext i
        exact (hconst i).2 r ⟨(mem_Ioi.mp hr').le, hr.2⟩
      rw [hev.derivWithin_eq (hev.eq_of_nhdsWithin hs)]
      simp
  have hsmooth : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) Hs (Icc 0 1) := contDiffOn_blockDiag F K hsm hbd
  obtain ⟨C, τ₀, hJ⟩ := hJRS (K + 1) (by omega) (BlockSpace ι d) Hs bm bp (η / 2) hsa hsmooth
    (hband i₀).1 (hband i₀).2.1 (half_pos hη) hgap hbandne hsupp
  -- the band projections at the ends are block diagonal
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hP0 : bandProj (Hs 0) (bm 0) (bp 0) =
      blockDiag (fun i ↦ spectralWindowProjector false (F i 0) (bm 0) (bp 0)) :=
    bandProj_blockDiag (hbd0s 0 h0I) (fun i ↦ hF i 0 h0I) hη (fun i j ↦ (hevd 0 h0I i j).1)
      (fun i j ↦ (hevd 0 h0I i j).2)
  have hP1 : bandProj (Hs 1) (bm 1) (bp 1) =
      blockDiag (fun i ↦ spectralWindowProjector false (F i 1) (bm 1) (bp 1)) :=
    bandProj_blockDiag (hbd0s 1 h1I) (fun i ↦ hF i 1 h1I) hη (fun i j ↦ (hevd 1 h1I i j).1)
      (fun i j ↦ (hevd 1 h1I i j).2)
  have hPbd : ∀ s ∈ Icc (0 : ℝ) 1, ∃ M, ∀ i, ‖spectralWindowProjector false (F i s) (bm s) (bp s)‖ ≤ M :=
    fun s hs ↦ ⟨1, fun i ↦
      norm_le_one_of_isStarProjection (isStarProjection_spectralWindowProjector_false (hF i s hs) _ _)⟩
  set τ₁ : ℝ := max τ₀ 1 with hτ₁
  refine ⟨max C (τ₁ ^ K), le_trans (by positivity) (le_max_right _ _), fun i T hT U hUi ↦ ?_⟩
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by linarith
  have hTK : (0 : ℝ) < (T : ℝ) ^ K := by positivity
  have hmaps' : MapsTo (fun t : ℝ ↦ t / T) (Icc 0 T) (Icc 0 1) := fun t ht ↦
    ⟨div_nonneg ht.1 hTpos.le, (div_le_one hTpos).mpr ht.2⟩
  have hGh : ∀ j, ∀ t ∈ Icc (0 : ℝ) T, (F j (t / T)).IsHermitian := fun j t ht ↦ hF j _ (hmaps' ht)
  have hGc : ∀ j, ContinuousOn (fun t ↦ F j (t / T)) (Icc 0 T) := fun j ↦
    (hsm j).continuousOn.comp (continuous_id.div_const _).continuousOn hmaps'
  have hUu : star (U T) * U T = 1 := hUi.2.2.1 T ⟨hTpos.le, le_rfl⟩
  have hPi := isStarProjection_spectralWindowProjector_false (hF i 0 h0I) (bm 0) (bp 0)
  have hQi := isStarProjection_spectralWindowProjector_false (hF i 1 h1I) (bm 1) (bp 1)
  by_cases hτ : τ₀ ≤ T
  · choose Ue hUe using fun j ↦ exists_unique_evolution (fun t ↦ F j (t / T)) T hTpos (hGh j)
      (UnitaryProducts.Prose.regulated_of_continuousOn (hGc j))
    have hprop := isPropagator_blockDiag F hF hsm hbd0
      ⟨M1, fun j s hs ↦ hM1 j s hs⟩ hTpos Ue (fun j ↦ (hUe j).1)
    have h := hJ T hτ _ hprop
    have hUebd : ∃ M, ∀ j, ‖Ue j (T * 1)‖ ≤ M :=
      ⟨1, fun j ↦ norm_le_one_of_star_mul_self ((hUe j).1.2.2.1 _ ⟨by positivity, by rw [mul_one]⟩)⟩
    rw [hP0, hP1, star_blockDiag hUebd, ← blockDiag_mul hUebd (hPbd 0 h0I),
      ← blockDiag_mul (bdd_mul hUebd (hPbd 0 h0I)) (bdd_star hUebd),
      ← blockDiag_sub (bdd_mul (bdd_mul hUebd (hPbd 0 h0I)) (bdd_star hUebd)) (hPbd 1 h1I),
      Nat.add_sub_cancel] at h
    have hblock := (norm_le_norm_blockDiag (bdd_sub (bdd_mul (bdd_mul hUebd (hPbd 0 h0I)) (bdd_star hUebd))
      (hPbd 1 h1I)) i).trans h
    simp only [mul_one] at hblock
    have hUeq : U T = Ue i T := isEvolution_end_eq hTpos (hGh i) (hGc i) hUi (hUe i).1
    rw [hUeq]
    have hUeu : Ue i T ∈ unitary 𝕄 := by
      rw [Unitary.mem_iff]
      have h1 := (hUe i).1.2.2.1 T ⟨hTpos.le, le_rfl⟩
      exact ⟨h1, mul_eq_one_comm.mp h1⟩
    refine (leak_le_proj_sub hUeu hPi).trans (hblock.trans ?_)
    exact div_le_div_of_nonneg_right (le_max_left _ _) hTK.le
  · have hlt : (T : ℝ) ≤ τ₁ := (le_of_lt (not_le.mp hτ)).trans (le_max_left _ _)
    have hUn : ‖U T‖ ≤ 1 := norm_le_one_of_star_mul_self hUu
    have h1 : ‖(1 - spectralWindowProjector false (F i 1) (bm 1) (bp 1)) * U T *
        spectralWindowProjector false (F i 0) (bm 0) (bp 0)‖ ≤ 1 := by
      have hA : ‖(1 - spectralWindowProjector false (F i 1) (bm 1) (bp 1)) * U T‖ ≤ 1 :=
        (norm_mul_le _ _).trans (by
          simpa using mul_le_mul (norm_le_one_of_isStarProjection hQi.one_sub) hUn (norm_nonneg _) zero_le_one)
      exact (norm_mul_le _ _).trans (by
        simpa using mul_le_mul hA (norm_le_one_of_isStarProjection hPi) (norm_nonneg _) zero_le_one)
    refine h1.trans ?_
    rw [le_div_iff₀ hTK, one_mul]
    exact (pow_le_pow_left₀ hTpos.le hlt K).trans (le_max_right _ _)

end Calc

/-- Non-aliased form of `cor_dat`: the width hypothesis is replaced by invertibility of the cell average
`S(ad_{H(s)})` (`cellAvgL`) for every `s`; see `isUnit_cellAvgL_iff_nonAliased`. -/
theorem cor_dat_of_isUnit {d : ℕ} (hJRS : JRSSecondAdiabatic) (H : ℝ → Matrix (Fin d) (Fin d) ℂ)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s)))
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0)
    {a b : ℝ → ℝ} (hband : spectralWindowFamily false H a b) (K : ℕ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T →
      ‖(1 - spectralWindowProjector false (H 1) (a 1) (b 1)) * (unitProduct H T).1 *
          spectralWindowProjector false (H 0) (a 0) (b 0)‖ ≤ C / (T : ℝ) ^ K :=
  cor_dat_of_lemUnif_of_isUnit K (jrs_uniform_family hJRS K hK) H hH hunit hsm hflat0 hflat1 hband

/-- **Corollary `cor:dat` (allorders.tex; An–Costa–Berry, Conjecture 10, for walks with a free arc), with the cited
Jansen–Ruskai–Seiler Theorem 2 as its only external hypothesis.** For `H` `C^∞` on `[0, 1]`, Hermitian of width
`w < 2π`, with all derivatives of order `≥ 1` vanishing at `0` and `1`, and a band `(a, b)` of the family
([RC] Def 2.5) with endpoint projectors `P`, `Q`: for every `K ≥ 1` there is `C` with `‖(1 − Q) W_T P‖ ≤ C T^{-K}`
for every integer `T ≥ 2`, where `W_T = (unitProduct H T).1 = e^{-iH((T-1)/T)} ⋯ e^{-iH(0)}`. No gap hypothesis
beyond the band itself is needed. -/
theorem cor_dat {d : ℕ} (hJRS : JRSSecondAdiabatic) (H : ℝ → Matrix (Fin d) (Fin d) ℂ)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0)
    {a b : ℝ → ℝ} (hband : spectralWindowFamily false H a b) (K : ℕ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T →
      ‖(1 - spectralWindowProjector false (H 1) (a 1) (b 1)) * (unitProduct H T).1 *
          spectralWindowProjector false (H 0) (a 0) (b 0)‖ ≤ C / (T : ℝ) ^ K :=
  cor_dat_of_isUnit (hJRS := hJRS) (H := H) (hH := hH) (hsm := hsm) (hflat0 := hflat0) (hflat1 := hflat1) (hband := hband) (K := K) (hK := hK)
    (hunit := fun s hs ↦ isUnit_cellAvgL_of_hermitian (hH s hs) hw (hwidth s hs))

end RoundedClocksExt
