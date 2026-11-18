/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersUniform
public import RoundedClocksExt.AllOrdersTuneConstruct

/-!
# The approximate inverse (target H5)

Theorem 1 says that the rounded clock of `H` follows, to `O(T^{-K})`, the evolution of the corrected generator
`H_K = H + Σ_{n=1}^{K} T^{-n} Φₙ[H]`. Here it is inverted: given a target `G` (smooth, Hermitian, non-aliased on
`[0, 1]`), the family

  `H^{(T)} = G − Σ_{n=1}^{K} T^{-n} Ψₙ`  (`invFam G (psiInv G) K (1/T)`)

has corrected generator `G + O(T^{-K-1})` uniformly on `[0, 1]`, so its rounded clock follows the evolution of `G`
itself to `O(T^{-K})`.

The `Ψₙ` are defined recursively (`psiInv`, `psiInv_succ`): `Ψₙ(s)` is the `n`-th Taylor coefficient at `c = 0`
of the defect `c ↦ (G − Σ_{l<n} c^l Ψ_l)_n(s) − G(s)` of the family built from the lower `Ψ_l`, where
`(X)_n = X + Σ_{m ≤ n} c^m Φ_m[X]` (`psiStepInv`, `invDefect`). So `Ψ₁ = Φ₁[G]`, and in general `Ψₙ` is
`Φₙ[G]` plus terms from the lower `Ψ_l` and the parameter derivatives of the `Φ_m`.

* `invDefect_le`: `‖(H^{(c)})_K(s) − G(s)‖ ≤ C c^{K+1}` for `c ∈ [0, ε]`, `s ∈ [0, 1]`; the `Ψₙ` are smooth and
  Hermitian (`psiInv_contDiffOn`, `psiInv_isHermitian`).
* `approx_inverse`: the rounded clock of `H^{(T)}` (steps `exp(−i H^{(T)}(j/T))`, `j = 1, …, T−1`) equals
  `U_G(T − 1/2) U_G(1/2)^†` up to `C/T^K`, for every evolution `U_G` of `t ↦ G(t/T)` and every integer
  `T ≥ T₀`; `T₀` and `C` are chosen before `T`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff Nat
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

/-! ## One-variable Taylor facts on `[0, ε]` -/

section Taylor

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A vector with `‖v‖ ≤ C c` for all small `c > 0` is zero. -/
theorem eq_zero_of_norm_le_mul {v : F} {δ C : ℝ} (hδ : 0 < δ) (h : ∀ c ∈ Ioc (0 : ℝ) δ, ‖v‖ ≤ C * c) :
    v = 0 := by
  by_contra hv
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hC : 0 < C := by
    have h1 := h δ ⟨hδ, le_rfl⟩
    by_contra hC
    push_neg at hC
    nlinarith
  set c := min δ (‖v‖ / (2 * C)) with hcdef
  have hc0 : 0 < c := lt_min hδ (by positivity)
  have h1 := h c ⟨hc0, min_le_left _ _⟩
  have h2 : C * c ≤ ‖v‖ / 2 := by
    calc C * c ≤ C * (‖v‖ / (2 * C)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
      _ = ‖v‖ / 2 := by field_simp
  linarith

/-- If `‖f(c)‖ ≤ C cⁿ` on `[0, ε]` (`ε ≤ 1`), the derivatives of order `< n` of `f` vanish at `0`. -/
theorem iteratedDerivWithin_eq_zero_of_norm_le {f : ℝ → F} {ε C : ℝ} {n : ℕ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hf : ContDiffOn ℝ ∞ f (Icc 0 ε)) (hC : ∀ c ∈ Icc (0 : ℝ) ε, ‖f c‖ ≤ C * c ^ n) :
    ∀ j < n, iteratedDerivWithin j f (Icc 0 ε) 0 = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn_iteratedDerivWithin (m := j + 1) (by exact_mod_cast le_top) (uniqueDiffOn_Icc hε))
  have htay : ∀ c, taylorWithinEval f j (Icc 0 ε) 0 c =
      ((j ! : ℝ)⁻¹ * c ^ j) • iteratedDerivWithin j f (Icc 0 ε) 0 := by
    intro c
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_eq_zero (fun k hk ↦ by
      rw [ih k (Finset.mem_range.mp hk) (by have := Finset.mem_range.mp hk; omega), smul_zero]),
      zero_add, sub_zero]
  set a := iteratedDerivWithin j f (Icc 0 ε) 0
  have key : ∀ c ∈ Ioc (0 : ℝ) ε, ‖(j ! : ℝ)⁻¹ • a‖ ≤ (|C| + |M|) * c := by
    intro c hc
    have hc' : c ∈ Icc 0 ε := Ioc_subset_Icc_self hc
    have h1 := taylor_mean_remainder_bound (n := j) hε.le (hf.of_le (by exact_mod_cast le_top)) hc' hM
    rw [htay, sub_zero] at h1
    have h2 := hC c hc'
    have h3 : ‖((j ! : ℝ)⁻¹ * c ^ j) • a‖ ≤ C * c ^ n + M * c ^ (j + 1) / j ! := by
      have := norm_sub_le (f c) (f c - ((j ! : ℝ)⁻¹ * c ^ j) • a)
      rw [sub_sub_cancel] at this
      linarith
    have hc0 : 0 ≤ c := hc.1.le
    have hc1 : c ≤ 1 := hc.2.trans hε1
    have hcn : c ^ n ≤ c ^ (j + 1) := pow_le_pow_of_le_one hc.1.le hc1 hj
    have hcj : 0 < c ^ j := pow_pos hc.1 j
    have hfac : (1 : ℝ) ≤ j ! := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero j)
    have h4 : C * c ^ n ≤ |C| * c ^ (j + 1) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
        (mul_le_mul_of_nonneg_left hcn (abs_nonneg C))
    have h5 : M * c ^ (j + 1) / j ! ≤ |M| * c ^ (j + 1) := by
      rw [div_le_iff₀ (by positivity)]
      have : M * c ^ (j + 1) ≤ |M| * c ^ (j + 1) :=
        mul_le_mul_of_nonneg_right (le_abs_self M) (by positivity)
      have h6 : |M| * c ^ (j + 1) ≤ |M| * c ^ (j + 1) * j ! := by
        nlinarith [mul_nonneg (abs_nonneg M) (pow_nonneg hc0 (j + 1))]
      linarith
    have he : ‖((j ! : ℝ)⁻¹ * c ^ j) • a‖ = c ^ j * ‖(j ! : ℝ)⁻¹ • a‖ := by
      rw [mul_comm, SemigroupAction.mul_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hcj]
    rw [he] at h3
    have h7 : c ^ j * ‖(j ! : ℝ)⁻¹ • a‖ ≤ c ^ j * ((|C| + |M|) * c) := by
      calc c ^ j * ‖(j ! : ℝ)⁻¹ • a‖ ≤ C * c ^ n + M * c ^ (j + 1) / j ! := h3
        _ ≤ |C| * c ^ (j + 1) + |M| * c ^ (j + 1) := add_le_add h4 h5
        _ = c ^ j * ((|C| + |M|) * c) := by rw [pow_succ]; ring
    exact le_of_mul_le_mul_left h7 hcj
  have h0 := eq_zero_of_norm_le_mul hε key
  exact (smul_eq_zero.mp h0).resolve_left (by positivity)

/-- **Leading Taylor term.** If `‖f(c)‖ ≤ C cⁿ` on `[0, ε]` and the `(n+1)`-st derivative is bounded by `M`, then
`f(c) = cⁿ aₙ + O(c^{n+1})` with `aₙ = f⁽ⁿ⁾(0)/n!` and remainder at most `M c^{n+1}/n!`. -/
theorem norm_sub_leading_le {f : ℝ → F} {ε C M : ℝ} {n : ℕ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hf : ContDiffOn ℝ ∞ f (Icc 0 ε)) (hC : ∀ c ∈ Icc (0 : ℝ) ε, ‖f c‖ ≤ C * c ^ n)
    (hM : ∀ y ∈ Icc (0 : ℝ) ε, ‖iteratedDerivWithin (n + 1) f (Icc 0 ε) y‖ ≤ M) :
    ∀ c ∈ Icc (0 : ℝ) ε,
      ‖f c - (c ^ n) • ((n ! : ℝ)⁻¹ • iteratedDerivWithin n f (Icc 0 ε) 0)‖ ≤ M * c ^ (n + 1) / n ! := by
  intro c hc
  have h := taylor_mean_remainder_bound (n := n) hε.le (hf.of_le (by exact_mod_cast le_top)) hc hM
  have hz := iteratedDerivWithin_eq_zero_of_norm_le hε hε1 hf hC
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_eq_zero (fun k hk ↦ by
    rw [hz k (Finset.mem_range.mp hk), smul_zero]), zero_add, sub_zero] at h
  rwa [smul_smul, mul_comm (c ^ n)]

/-- `‖Σ_{m ∈ S} c^m Y_m‖ ≤ c^k Σ ‖Y_m‖` when every `m ∈ S` is `≥ k` and `0 ≤ c ≤ 1`. -/
theorem norm_sum_pow_smul_le_of_ge {S : Finset ℕ} {k : ℕ} (hS : ∀ m ∈ S, k ≤ m) {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (Y : ℕ → F) : ‖∑ m ∈ S, c ^ m • Y m‖ ≤ c ^ k * ∑ m ∈ S, ‖Y m‖ := by
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hc0 m)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hc0 hc1 (hS m hm)) (norm_nonneg _)

end Taylor

/-! ## Derivatives in the second variable within `[0, b]` -/

section SliceB

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative in the second variable of a function of `(p, c)`, as a derivative within `S`. -/
def cDerivB {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Set (E × ℝ)) (f : E × ℝ → F) :
    E × ℝ → F :=
  fun p ↦ fderivWithin ℝ f S p ((0 : E), (1 : ℝ))

theorem derivWithin_sliceB {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {Λ : Set E} {b : ℝ}
    (hb : 0 < b) {f : E × ℝ → F} (hf : DifferentiableOn ℝ f (Λ ×ˢ Icc 0 b)) {p : E} (hp : p ∈ Λ) {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) b) :
    derivWithin (fun c ↦ f (p, c)) (Icc 0 b) c = cDerivB (Λ ×ˢ Icc 0 b) f (p, c) := by
  have h1 : HasFDerivWithinAt f (fderivWithin ℝ f (Λ ×ˢ Icc 0 b) (p, c)) (Λ ×ˢ Icc 0 b) (p, c) :=
    (hf _ (Set.mk_mem_prod hp hc)).hasFDerivWithinAt
  have h2 : HasDerivWithinAt (fun c : ℝ ↦ (p, c)) ((0 : E), (1 : ℝ)) (Icc 0 b) c :=
    (hasDerivWithinAt_const c _ p).prodMk (hasDerivWithinAt_id c _)
  exact (h1.comp_hasDerivWithinAt c h2 fun t ht ↦ Set.mk_mem_prod hp ht).derivWithin
    ((uniqueDiffOn_Icc hb) c hc)

theorem contDiffOn_cDerivB {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {Λ : Set E} {b : ℝ}
    (hb : 0 < b) (hΛ : UniqueDiffOn ℝ Λ) {f : E × ℝ → F} (hf : ContDiffOn ℝ ∞ f (Λ ×ˢ Icc 0 b)) :
    ContDiffOn ℝ ∞ (cDerivB (Λ ×ˢ Icc 0 b) f) (Λ ×ˢ Icc 0 b) :=
  (((contDiffOn_infty_iff_fderivWithin (hΛ.prod (uniqueDiffOn_Icc hb))).1 hf).2).clm_apply
    contDiffOn_const

/-- The derivatives within `[0, b]` in the second variable of a jointly smooth function are jointly smooth. -/
theorem contDiffOn_iteratedDerivWithin_sliceB {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Λ : Set E} {b : ℝ} (hb : 0 < b) (hΛ : UniqueDiffOn ℝ Λ) :
    ∀ (k : ℕ) (f : E × ℝ → F), ContDiffOn ℝ ∞ f (Λ ×ˢ Icc 0 b) →
      ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ iteratedDerivWithin k (fun c ↦ f (p.1, c)) (Icc 0 b) p.2)
        (Λ ×ˢ Icc 0 b)
  | 0, f, hf => by simpa only [iteratedDerivWithin_zero] using hf
  | k + 1, f, hf => by
    refine (contDiffOn_iteratedDerivWithin_sliceB hb hΛ k _ (contDiffOn_cDerivB hb hΛ hf)).congr
      fun p hp ↦ ?_
    rw [iteratedDerivWithin_succ']
    exact iteratedDerivWithin_congr
      (fun t ht ↦ derivWithin_sliceB hb (hf.differentiableOn (by simp)) hp.1 ht) hp.2

end SliceB

/-- Derivatives at `0` within `[0, 1]` and within `[0, ε]` agree (`0 < ε ≤ 1`). -/
theorem iteratedDerivWithin_Icc_zero_eq {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (n : ℕ) :
    iteratedDerivWithin n f (Icc 0 1) 0 = iteratedDerivWithin n f (Icc 0 ε) 0 := by
  have hset : Icc (0 : ℝ) 1 ∩ Icc (-1) ε = Icc 0 ε := by
    ext x; simp only [mem_inter_iff, mem_Icc]; constructor
    · rintro ⟨⟨h1, -⟩, -, h4⟩; exact ⟨h1, h4⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans hε1⟩, by linarith, h2⟩
  have hu : Icc (-1 : ℝ) ε ∈ 𝓝[Icc 0 1] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by norm_num) hε)
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin, ← hset,
    iteratedFDerivWithin_inter' hu]


/-- For `f` jointly smooth on `[0, ε] × [0, 1]`, `s ↦ ∂_c^k f(0, s)` (derivative within `[0, ε]`) is smooth. -/
theorem contDiffOn_iteratedDerivWithin_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {ε : ℝ} (hε : 0 < ε) (hf : ContDiffOn ℝ ∞ f (Icc 0 ε ×ˢ Icc 0 1)) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun s ↦ iteratedDerivWithin k (fun c ↦ f (c, s)) (Icc 0 ε) 0) (Icc 0 1) := by
  have hsw : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ f (p.2, p.1)) (Icc 0 1 ×ˢ Icc 0 ε) :=
    hf.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun p hp ↦ ⟨hp.2, hp.1⟩)
  have hD := contDiffOn_iteratedDerivWithin_sliceB (E := ℝ) hε (uniqueDiffOn_Icc zero_lt_one) k _ hsw
  exact hD.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun s hs ↦ (⟨hs, ⟨le_rfl, hε.le⟩⟩ : (s, (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 ε))

/-- The `c`-derivatives of a jointly smooth function are bounded on `[0, ε] × [0, 1]`. -/
theorem exists_bound_iteratedDerivWithin {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {ε : ℝ} (hε : 0 < ε) (hf : ContDiffOn ℝ ∞ f (Icc 0 ε ×ˢ Icc 0 1)) (k : ℕ) :
    ∃ M : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) ε,
      ‖iteratedDerivWithin k (fun c ↦ f (c, s)) (Icc 0 ε) y‖ ≤ M := by
  have hsw : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ f (p.2, p.1)) (Icc 0 1 ×ˢ Icc 0 ε) :=
    hf.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun p hp ↦ ⟨hp.2, hp.1⟩)
  have hD := contDiffOn_iteratedDerivWithin_sliceB (E := ℝ) hε (uniqueDiffOn_Icc zero_lt_one) k _ hsw
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hD.continuousOn
  exact ⟨M, fun s hs y hy ↦ hM (s, y) ⟨hs, hy⟩⟩

/-- Leading Taylor term, uniformly in a second variable. -/
theorem norm_sub_leading_le_joint {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {ε C : ℝ} {n : ℕ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hf : ContDiffOn ℝ ∞ f (Icc 0 ε ×ˢ Icc 0 1))
    (hC : ∀ c ∈ Icc (0 : ℝ) ε, ∀ s ∈ Icc (0 : ℝ) 1, ‖f (c, s)‖ ≤ C * c ^ n) :
    ∃ M : ℝ, ∀ c ∈ Icc (0 : ℝ) ε, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖f (c, s) - (c ^ n) • ((n ! : ℝ)⁻¹ • iteratedDerivWithin n (fun c ↦ f (c, s)) (Icc 0 ε) 0)‖ ≤
        M * c ^ (n + 1) := by
  obtain ⟨M, hM⟩ := exists_bound_iteratedDerivWithin hε hf (n + 1)
  refine ⟨M / n !, fun c hc s hs ↦ ?_⟩
  have hfs : ContDiffOn ℝ ∞ (fun c ↦ f (c, s)) (Icc 0 ε) :=
    hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun c hc ↦ ⟨hc, hs⟩)
  exact (norm_sub_leading_le hε hε1 hfs (fun c hc ↦ hC c hc s hs) (hM s hs) c hc).trans_eq (by ring)

/-! ## The construction -/

section Inverse

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The family `G − Σ_{l=1}^{N} c^l Ψ_l`. -/
def invFam (G : ℝ → 𝕄) (Ψ : ℕ → ℝ → 𝕄) (N : ℕ) (c : ℝ) : ℝ → 𝕄 :=
  fun s ↦ G s - ∑ l ∈ Finset.Icc 1 N, c ^ l • Ψ l s

/-- The defect `(G − Σ_{l ≤ N} c^l Ψ_l)_K(s) − G(s)` of the corrected generator at parameter `ε = c`. -/
def invDefect (G : ℝ → 𝕄) (Ψ : ℕ → ℝ → 𝕄) (N K : ℕ) (c s : ℝ) : 𝕄 :=
  corrGen (invFam G Ψ N c) (PhiOn (Icc 0 1) (invFam G Ψ N c)) K c s - G s

/-- The recursion step: `Ψₙ(s)` is the `n`-th Taylor coefficient at `c = 0` of the defect of the family built
from `Ψ₁, …, Ψ_{n−1}`, truncated at order `n`. -/
def psiStepInv (G : ℝ → 𝕄) (Ψ : ℕ → ℝ → 𝕄) (n : ℕ) (s : ℝ) : 𝕄 :=
  ((n ! : ℝ)⁻¹) • iteratedDerivWithin n (fun c ↦ invDefect G Ψ (n - 1) n c s) (Icc 0 1) 0

/-- The table `(Ψ₁, …, Ψ_N, 0, 0, …)`. -/
def psiTabInv (G : ℝ → 𝕄) : ℕ → ℕ → ℝ → 𝕄
  | 0 => fun _ _ ↦ 0
  | n + 1 => fun l ↦ if l = n + 1 then psiStepInv G (psiTabInv G n) (n + 1) else psiTabInv G n l

/-- **The inverse corrections** `Ψₙ`. -/
def psiInv (G : ℝ → 𝕄) (n : ℕ) : ℝ → 𝕄 := psiTabInv G n n

theorem psiTabInv_eq (G : ℝ → 𝕄) : ∀ N l, 1 ≤ l → l ≤ N → psiTabInv G N l = psiInv G l
  | 0, l, h1, h2 => by omega
  | N + 1, l, h1, h2 => by
    by_cases h : l = N + 1
    · subst h; rfl
    · simp only [psiTabInv, if_neg h]
      exact psiTabInv_eq G N l h1 (by omega)

theorem invFam_psiTab (G : ℝ → 𝕄) (N : ℕ) : invFam G (psiTabInv G N) N = invFam G (psiInv G) N := by
  funext c s
  simp only [invFam]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have := Finset.mem_Icc.mp hl
  rw [psiTabInv_eq G N l this.1 this.2]

/-- The recursion: `Ψ_{n+1} = step(Ψ₁, …, Ψₙ)`. -/
theorem psiInv_succ (G : ℝ → 𝕄) (n : ℕ) : psiInv G (n + 1) = psiStepInv G (psiInv G) (n + 1) := by
  show psiTabInv G (n + 1) (n + 1) = _
  simp only [psiTabInv, if_pos rfl]
  unfold psiStepInv invDefect
  simp only [Nat.add_sub_cancel, invFam_psiTab, ite_true]

theorem invFam_succ (G : ℝ → 𝕄) (Ψ : ℕ → ℝ → 𝕄) (N : ℕ) (c : ℝ) :
    invFam G Ψ (N + 1) c = fun s ↦ invFam G Ψ N c s - c ^ (N + 1) • Ψ (N + 1) s := by
  funext s
  simp only [invFam, Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
  abel

theorem invFam_zero (G : ℝ → 𝕄) (Ψ : ℕ → ℝ → 𝕄) (c : ℝ) : invFam G Ψ 0 c = G := by
  funext s; simp [invFam]

/-- **Non-aliasing on a tube.** If `S(ad_{G(s)})` is invertible on `[0, 1]`, there is `r > 0` with
`S(ad_{G(s) + X})` invertible for all `s ∈ [0, 1]` and `‖X‖ < r`. -/
theorem exists_tube_isUnit {G : ℝ → 𝕄} (hc : ContinuousOn G (Icc 0 1))
    (hu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (G s))) :
    ∃ r > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ X : 𝕄, ‖X‖ < r → IsUnit (cellAvgL (G s + X)) := by
  have hK : IsCompact (G '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hc
  have hO : IsOpen {Y : 𝕄 | IsUnit (cellAvgL Y)} :=
    (Units.isOpen (R := 𝕄 →L[ℝ] 𝕄)).preimage (contDiff_cellAvgL_mat (d := d)).continuous
  obtain ⟨r, hr, hsub⟩ := hK.exists_thickening_subset_open hO (by
    rintro _ ⟨s, hs, rfl⟩; exact hu s hs)
  refine ⟨r, hr, fun s hs X hX ↦ hsub (Metric.mem_thickening_iff.mpr ⟨G s, ⟨s, hs, rfl⟩, ?_⟩)⟩
  rwa [dist_eq_norm, add_sub_cancel_left]

theorem contDiffOn_invFam {G : ℝ → 𝕄} {Ψ : ℕ → ℝ → 𝕄} {N : ℕ} (hG : ContDiffOn ℝ ∞ G (Icc 0 1))
    (hΨ : ∀ l, 1 ≤ l → l ≤ N → ContDiffOn ℝ ∞ (Ψ l) (Icc 0 1)) (Λ : Set ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ invFam G Ψ N p.1 p.2) (Λ ×ˢ Icc 0 1) := by
  have hs : ∀ {g : ℝ → 𝕄}, ContDiffOn ℝ ∞ g (Icc 0 1) →
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ g p.2) (Λ ×ˢ Icc 0 1) :=
    fun hg ↦ hg.comp contDiff_snd.contDiffOn (fun p hp ↦ hp.2)
  simp only [invFam]
  refine (hs hG).sub (ContDiffOn.sum fun l hl ↦ ?_)
  have := Finset.mem_Icc.mp hl
  exact ((contDiff_fst.pow l).contDiffOn).smul (hs (hΨ l this.1 this.2))

theorem invFam_isHermitian {G : ℝ → 𝕄} {Ψ : ℕ → ℝ → 𝕄} {N : ℕ}
    (hGh : ∀ s ∈ Icc (0 : ℝ) 1, (G s).IsHermitian)
    (hΨ : ∀ l, 1 ≤ l → l ≤ N → ∀ s ∈ Icc (0 : ℝ) 1, (Ψ l s).IsHermitian) (c : ℝ) :
    ∀ s ∈ Icc (0 : ℝ) 1, (invFam G Ψ N c s).IsHermitian := by
  intro s hs
  refine (hGh s hs).sub ?_
  exact Finset.sum_induction _ (fun A : 𝕄 ↦ A.IsHermitian) (fun A B hA hB ↦ hA.add hB)
    Matrix.isHermitian_zero fun l hl ↦ by
      have := Finset.mem_Icc.mp hl
      exact isHermitian_real_smul' _ (hΨ l this.1 this.2 s hs)

theorem contDiffOn_invDefect {G : ℝ → 𝕄} {Ψ : ℕ → ℝ → 𝕄} {N K : ℕ} {Λ : Set ℝ} (hΛ : UniqueDiffOn ℝ Λ)
    (hG : ContDiffOn ℝ ∞ G (Icc 0 1)) (hΨ : ∀ l, 1 ≤ l → l ≤ N → ContDiffOn ℝ ∞ (Ψ l) (Icc 0 1))
    (hna : ∀ c ∈ Λ, ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (invFam G Ψ N c s))) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ invDefect G Ψ N K p.1 p.2) (Λ ×ˢ Icc 0 1) := by
  have hfam := contDiffOn_invFam (N := N) hG hΨ Λ
  have hPhi := contDiffOn_PhiOn_joint (E := ℝ) (H := invFam G Ψ N) hΛ hfam
    (fun p hp ↦ hna p.1 hp.1 p.2 hp.2)
  simp only [invDefect, corrGen]
  exact (hfam.add (ContDiffOn.sum fun m _ ↦ ((contDiff_fst.pow m).contDiffOn).smul (hPhi m))).sub
    (hG.comp contDiff_snd.contDiffOn (fun p hp ↦ hp.2))

theorem invDefect_isHermitian {G : ℝ → 𝕄} {Ψ : ℕ → ℝ → 𝕄} {N K : ℕ}
    (hGh : ∀ s ∈ Icc (0 : ℝ) 1, (G s).IsHermitian)
    (hΨ : ∀ l, 1 ≤ l → l ≤ N → ∀ s ∈ Icc (0 : ℝ) 1, (Ψ l s).IsHermitian) {c : ℝ}
    (hna : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (invFam G Ψ N c s))) :
    ∀ s ∈ Icc (0 : ℝ) 1, (invDefect G Ψ N K c s).IsHermitian := by
  intro s hs
  have hF := invFam_isHermitian (N := N) hGh hΨ c
  have hΦ := PhiOn_isHermitian_of_isUnit (D := Icc 0 1) (invFam G Ψ N c) hF hna
  exact (corrGen_isHermitian_on hF hΦ K c hs).sub (hGh s hs)

/-- The good-step property at stage `N`: `Ψ₁, …, Ψ_N` are smooth and Hermitian on `[0, 1]`, and for every
`K ≥ N` the family `G − Σ_{l ≤ N} c^l Ψ_l` is non-aliased for small `c ≥ 0` with defect `O(c^{N+1})`. -/
def InvGood (G : ℝ → 𝕄) (N : ℕ) : Prop :=
  (∀ l, 1 ≤ l → l ≤ N → ContDiffOn ℝ ∞ (psiInv G l) (Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, (psiInv G l s).IsHermitian) ∧
  ∀ K, N ≤ K → ∃ ε > 0, ε ≤ 1 ∧ ∃ C : ℝ,
    (∀ c ∈ Icc (0 : ℝ) ε, ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (invFam G (psiInv G) N c s))) ∧
    ∀ c ∈ Icc (0 : ℝ) ε, ∀ s ∈ Icc (0 : ℝ) 1, ‖invDefect G (psiInv G) N K c s‖ ≤ C * c ^ (N + 1)

theorem invGood_zero {G : ℝ → 𝕄} (hG : ContDiffOn ℝ ∞ G (Icc 0 1))
    (hGu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (G s))) : InvGood G 0 := by
  refine ⟨fun l h1 h2 ↦ by omega, fun K _ ↦ ?_⟩
  have hΦ := contDiffOn_PhiOn_of_isUnit (uniqueDiffOn_Icc zero_lt_one) G hGu hG
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_finset_sum (Finset.Icc 1 K) fun m _ ↦ (hΦ m).continuousOn.norm)
  refine ⟨1, one_pos, le_rfl, B, fun c _ s hs ↦ by rw [invFam_zero]; exact hGu s hs, fun c hc s hs ↦ ?_⟩
  have e : invDefect G (psiInv G) 0 K c s = ∑ m ∈ Finset.Icc 1 K, c ^ m • PhiOn (Icc 0 1) G m s := by
    simp only [invDefect, invFam_zero, corrGen]; abel
  rw [e, zero_add, pow_one]
  refine (norm_sum_pow_smul_le_of_ge (k := 1) (fun m hm ↦ (Finset.mem_Icc.mp hm).1) hc.1 hc.2 _).trans ?_
  rw [pow_one]
  have h := hB s hs
  rw [Real.norm_eq_abs] at h
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) hc.1).trans_eq (mul_comm _ _)

/-- The defect of stage `N + 1` = (leading-term remainder of stage `N`) + (omitted orders) + `c · Δ`. -/
theorem invDefect_succ_decomp (G : ℝ → 𝕄) (Ψ : ℕ → ℝ → 𝕄) {N K : ℕ} (hK : N + 1 ≤ K) (c s : ℝ) :
    invDefect G Ψ (N + 1) K c s =
      (invDefect G Ψ N (N + 1) c s - c ^ (N + 1) • Ψ (N + 1) s) +
      ∑ m ∈ Finset.Icc 1 K \ Finset.Icc 1 (N + 1), c ^ m • PhiOn (Icc 0 1) (invFam G Ψ N c) m s +
      c • ((∑ m ∈ Finset.Icc 1 K, c ^ (m - 1) • PhiOn (Icc 0 1) (invFam G Ψ (N + 1) c) m s) -
        ∑ m ∈ Finset.Icc 1 K, c ^ (m - 1) • PhiOn (Icc 0 1) (invFam G Ψ N c) m s) := by
  have hS : ∀ Φ : ℕ → ℝ → 𝕄, ∑ m ∈ Finset.Icc 1 K, c ^ m • Φ m s =
      c • ∑ m ∈ Finset.Icc 1 K, c ^ (m - 1) • Φ m s := by
    intro Φ
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [smul_smul, ← pow_succ', Nat.sub_add_cancel (Finset.mem_Icc.mp hm).1]
  have hsplit := Finset.sum_sdiff (Finset.Icc_subset_Icc le_rfl hK : Finset.Icc 1 (N + 1) ⊆ Finset.Icc 1 K)
    (f := fun m ↦ c ^ m • PhiOn (Icc 0 1) (invFam G Ψ N c) m s)
  rw [smul_sub, ← hS, ← hS]
  unfold invDefect corrGen
  rw [← hsplit]
  have e : invFam G Ψ (N + 1) c s = invFam G Ψ N c s - c ^ (N + 1) • Ψ (N + 1) s := by
    rw [invFam_succ]
  rw [e]
  abel

set_option maxHeartbeats 800000 in
/-- **The new coefficient.** Under the stage-`N` hypotheses, `Ψ_{N+1}` (the `(N+1)`-st Taylor coefficient of the
stage-`N` defect) is smooth and Hermitian, and the defect is `c^{N+1} Ψ_{N+1} + O(c^{N+2})`. -/
theorem invStep_coeff {G : ℝ → 𝕄} {Ψ : ℕ → ℝ → 𝕄} {N : ℕ} (hG : ContDiffOn ℝ ∞ G (Icc 0 1))
    (hGh : ∀ s ∈ Icc (0 : ℝ) 1, (G s).IsHermitian)
    (hΨs : ∀ l, 1 ≤ l → l ≤ N → ContDiffOn ℝ ∞ (Ψ l) (Icc 0 1))
    (hΨh : ∀ l, 1 ≤ l → l ≤ N → ∀ s ∈ Icc (0 : ℝ) 1, (Ψ l s).IsHermitian)
    {ε₁ C₁ : ℝ} (hε₁ : 0 < ε₁) (hε₁1 : ε₁ ≤ 1)
    (hna₁ : ∀ c ∈ Icc (0 : ℝ) ε₁, ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (invFam G Ψ N c s)))
    (hE₁ : ∀ c ∈ Icc (0 : ℝ) ε₁, ∀ s ∈ Icc (0 : ℝ) 1, ‖invDefect G Ψ N (N + 1) c s‖ ≤ C₁ * c ^ (N + 1))
    (hpsi0 : ∀ s, Ψ (N + 1) s = ((N + 1)! : ℝ)⁻¹ •
      iteratedDerivWithin (N + 1) (fun c ↦ invDefect G Ψ N (N + 1) c s) (Icc 0 1) 0) :
    ContDiffOn ℝ ∞ (Ψ (N + 1)) (Icc 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1, (Ψ (N + 1) s).IsHermitian) ∧
    ∃ M : ℝ, ∀ c ∈ Icc (0 : ℝ) ε₁, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖invDefect G Ψ N (N + 1) c s - c ^ (N + 1) • Ψ (N + 1) s‖ ≤ M / (N + 1)! * c ^ (N + 2) := by
  have he : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ invDefect G Ψ N (N + 1) p.1 p.2) (Icc 0 ε₁ ×ˢ Icc 0 1) :=
    contDiffOn_invDefect (uniqueDiffOn_Icc hε₁) hG hΨs hna₁
  have hpsi : ∀ s, Ψ (N + 1) s = ((N + 1)! : ℝ)⁻¹ •
      iteratedDerivWithin (N + 1) (fun c ↦ invDefect G Ψ N (N + 1) c s) (Icc 0 ε₁) 0 := by
    intro s
    rw [hpsi0, iteratedDerivWithin_Icc_zero_eq _ hε₁ hε₁1]
  have hΨsm : ContDiffOn ℝ ∞ (Ψ (N + 1)) (Icc 0 1) :=
    ((contDiffOn_iteratedDerivWithin_zero hε₁ he (N + 1)).const_smul (((N + 1)! : ℝ)⁻¹)).congr
      fun s _ ↦ hpsi s
  obtain ⟨M', hM'⟩ := norm_sub_leading_le_joint hε₁ hε₁1 he hE₁
  have hlead : ∀ c ∈ Icc (0 : ℝ) ε₁, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖invDefect G Ψ N (N + 1) c s - c ^ (N + 1) • Ψ (N + 1) s‖ ≤ M' * (N + 1)! / (N + 1)! * c ^ (N + 2) := by
    intro c hc s hs
    have h := hM' c hc s hs
    rw [← hpsi] at h
    have hf : ((N + 1)! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    rw [mul_div_cancel_right₀ _ hf]
    exact h
  set M := M' * (N + 1)! with hMdef
  refine ⟨hΨsm, fun s hs ↦ ?_, M, hlead⟩
  -- Hermiticity: the defect is Hermitian, so `Ψ_{N+1}ᴴ` is also a leading coefficient
  have key : ∀ c ∈ Ioc (0 : ℝ) ε₁, ‖Ψ (N + 1) s - (Ψ (N + 1) s)ᴴ‖ ≤ (2 * |M| / (N + 1)!) * c := by
    intro c hc
    have hc' : c ∈ Icc 0 ε₁ := Ioc_subset_Icc_self hc
    have h1 := hlead c hc' s hs
    have hEh := invDefect_isHermitian (K := N + 1) hGh hΨh (hna₁ c hc') s hs
    have h2 : ‖invDefect G Ψ N (N + 1) c s - c ^ (N + 1) • (Ψ (N + 1) s)ᴴ‖ ≤
        M / (N + 1)! * c ^ (N + 2) := by
      have : (invDefect G Ψ N (N + 1) c s - c ^ (N + 1) • Ψ (N + 1) s)ᴴ =
          invDefect G Ψ N (N + 1) c s - c ^ (N + 1) • (Ψ (N + 1) s)ᴴ := by
        rw [conjTranspose_sub, conjTranspose_smul, hEh.eq, star_trivial]
      rw [← this, l2_opNorm_conjTranspose]; exact h1
    have hcp : 0 < c ^ (N + 1) := pow_pos hc.1 _
    have h3 : c ^ (N + 1) * ‖Ψ (N + 1) s - (Ψ (N + 1) s)ᴴ‖ ≤ 2 * (M / (N + 1)! * c ^ (N + 2)) := by
      have h4 := norm_sub_le (invDefect G Ψ N (N + 1) c s - c ^ (N + 1) • (Ψ (N + 1) s)ᴴ)
        (invDefect G Ψ N (N + 1) c s - c ^ (N + 1) • Ψ (N + 1) s)
      rw [sub_sub_sub_cancel_left, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hcp] at h4
      linarith
    have h5 : 2 * (M / (N + 1)! * c ^ (N + 2)) ≤ c ^ (N + 1) * ((2 * |M| / (N + 1)!) * c) := by
      have hf : (0 : ℝ) < (N + 1)! := by exact_mod_cast Nat.factorial_pos _
      have h6 : M / (N + 1)! ≤ |M| / (N + 1)! := div_le_div_of_nonneg_right (le_abs_self M) hf.le
      have h7 : 2 * (M / (N + 1)! * c ^ (N + 2)) ≤ 2 * (|M| / (N + 1)! * c ^ (N + 2)) := by
        have := mul_le_mul_of_nonneg_right h6 (pow_nonneg hc.1.le (N + 2)); linarith
      refine h7.trans_eq ?_
      rw [pow_succ c (N + 1)]; ring
    exact le_of_mul_le_mul_left (h3.trans h5) hcp
  have h0 := eq_zero_of_norm_le_mul hε₁ key
  exact (sub_eq_zero.mp h0).symm

set_option maxHeartbeats 800000 in
/-- **The new bound.** With `Ψ₁, …, Ψ_{N+1}` smooth and the leading-term estimate of stage `N`, the family of stage
`N + 1` is non-aliased for small `c` and its defect is `O(c^{N+2})`, for every truncation `K ≥ N + 1`. -/
theorem invStep_bound {G : ℝ → 𝕄} {Ψ : ℕ → ℝ → 𝕄} {N : ℕ} (hG : ContDiffOn ℝ ∞ G (Icc 0 1))
    (hGu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (G s)))
    (hΨs' : ∀ l, 1 ≤ l → l ≤ N + 1 → ContDiffOn ℝ ∞ (Ψ l) (Icc 0 1))
    {ε₁ M : ℝ} (hε₁ : 0 < ε₁) (hε₁1 : ε₁ ≤ 1)
    (hna₁ : ∀ c ∈ Icc (0 : ℝ) ε₁, ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (invFam G Ψ N c s)))
    (hlead : ∀ c ∈ Icc (0 : ℝ) ε₁, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖invDefect G Ψ N (N + 1) c s - c ^ (N + 1) • Ψ (N + 1) s‖ ≤ M / (N + 1)! * c ^ (N + 2))
    (K : ℕ) (hK : N + 1 ≤ K) :
    ∃ ε > 0, ε ≤ 1 ∧ ∃ C : ℝ,
      (∀ c ∈ Icc (0 : ℝ) ε, ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (invFam G Ψ (N + 1) c s))) ∧
      ∀ c ∈ Icc (0 : ℝ) ε, ∀ s ∈ Icc (0 : ℝ) 1, ‖invDefect G Ψ (N + 1) K c s‖ ≤ C * c ^ (N + 1 + 1) := by
  have hΨs : ∀ l, 1 ≤ l → l ≤ N → ContDiffOn ℝ ∞ (Ψ l) (Icc 0 1) := fun l h1 h2 ↦ hΨs' l h1 (by omega)
  have hΨsm : ContDiffOn ℝ ∞ (Ψ (N + 1)) (Icc 0 1) := hΨs' (N + 1) (by omega) le_rfl
  obtain ⟨r, hr, htube⟩ := exists_tube_isUnit hG.continuousOn hGu
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_finset_sum (Finset.Icc 1 (N + 1)) fun l hl ↦
      (hΨs' l (Finset.mem_Icc.mp hl).1 (Finset.mem_Icc.mp hl).2).continuousOn.norm)
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = min ε₁ (r / (2 * (|B| + 1))) := ⟨_, rfl⟩
  have hε : 0 < ε := hεdef ▸ lt_min hε₁ (by positivity)
  have hεε₁ : ε ≤ ε₁ := hεdef ▸ min_le_left _ _
  have hε1 : ε ≤ 1 := hεε₁.trans hε₁1
  have hεr : ε * (|B| + 1) < r := by
    have : ε ≤ r / (2 * (|B| + 1)) := hεdef ▸ min_le_right _ _
    have h2 : r / (2 * (|B| + 1)) * (|B| + 1) = r / 2 := by field_simp
    nlinarith [abs_nonneg B]
  -- the two-parameter family `A(c, a) = G − Σ_{l ≤ N} c^l Ψ_l − a Ψ_{N+1}` on `Λ₂ = [0, ε]²`
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ × ℝ → ℝ → 𝕄, A = fun q s ↦ invFam G Ψ N q.1 s - q.2 • Ψ (N + 1) s :=
    ⟨_, rfl⟩
  have hΛ₂u : UniqueDiffOn ℝ (Icc 0 ε ×ˢ Icc 0 ε) := (uniqueDiffOn_Icc hε).prod (uniqueDiffOn_Icc hε)
  have hAna : ∀ q ∈ Icc 0 ε ×ˢ Icc 0 ε, ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (A q s)) := by
    intro q hq s hs
    have e : A q s = G s + -(∑ l ∈ Finset.Icc 1 N, q.1 ^ l • Ψ l s + q.2 • Ψ (N + 1) s) := by
      rw [hAdef]; simp only [invFam]; abel
    rw [e]
    refine htube s hs _ ?_
    rw [norm_neg]
    have h1 := norm_sum_pow_smul_le_of_ge (k := 1) (S := Finset.Icc 1 N)
      (fun m hm ↦ (Finset.mem_Icc.mp hm).1) hq.1.1 (hq.1.2.trans hε1) (fun l ↦ Ψ l s)
    have h2 : ‖q.2 • Ψ (N + 1) s‖ ≤ ε * ‖Ψ (N + 1) s‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hq.2.1]
      exact mul_le_mul_of_nonneg_right hq.2.2 (norm_nonneg _)
    have h3 : ∑ l ∈ Finset.Icc 1 (N + 1), ‖Ψ l s‖ = ∑ l ∈ Finset.Icc 1 N, ‖Ψ l s‖ + ‖Ψ (N + 1) s‖ :=
      Finset.sum_Icc_succ_top (by omega) _
    have h4 := hB s hs
    rw [Real.norm_eq_abs, h3] at h4
    have h5 : 0 ≤ ∑ l ∈ Finset.Icc 1 N, ‖Ψ l s‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have h6 : q.1 ^ 1 * ∑ l ∈ Finset.Icc 1 N, ‖Ψ l s‖ ≤ ε * ∑ l ∈ Finset.Icc 1 N, ‖Ψ l s‖ := by
      rw [pow_one]; exact mul_le_mul_of_nonneg_right hq.1.2 h5
    have h7 : ε * (∑ l ∈ Finset.Icc 1 N, ‖Ψ l s‖ + ‖Ψ (N + 1) s‖) ≤ ε * (|B| + 1) :=
      mul_le_mul_of_nonneg_left
        (by linarith [le_abs_self (∑ l ∈ Finset.Icc 1 N, ‖Ψ l s‖ + ‖Ψ (N + 1) s‖), le_abs_self B]) hε.le
    calc ‖∑ l ∈ Finset.Icc 1 N, q.1 ^ l • Ψ l s + q.2 • Ψ (N + 1) s‖
        ≤ ‖∑ l ∈ Finset.Icc 1 N, q.1 ^ l • Ψ l s‖ + ‖q.2 • Ψ (N + 1) s‖ := norm_add_le _ _
      _ < r := by nlinarith
  have hA0 : ∀ c, A (c, 0) = invFam G Ψ N c := fun c ↦ by
    funext s; rw [hAdef]; simp only [zero_smul, sub_zero]
  have hA1 : ∀ c, A (c, c ^ (N + 1)) = invFam G Ψ (N + 1) c := fun c ↦ by
    rw [hAdef, invFam_succ]
  have hna_new : ∀ c ∈ Icc (0 : ℝ) ε, ∀ s ∈ Icc (0 : ℝ) 1,
      IsUnit (cellAvgL (invFam G Ψ (N + 1) c s)) := by
    intro c hc s hs
    rw [← hA1]
    exact hAna _ ⟨hc, pow_nonneg hc.1 _, (pow_le_of_le_one hc.1 (hc.2.trans hε1) (by omega)).trans hc.2⟩ s hs
  have hna_old : ∀ c ∈ Icc (0 : ℝ) ε, ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (invFam G Ψ N c s)) :=
    fun c hc s hs ↦ hna₁ c ⟨hc.1, hc.2.trans hεε₁⟩ s hs
  have hAsm : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ) × ℝ ↦ A p.1 p.2) ((Icc 0 ε ×ˢ Icc 0 ε) ×ˢ Icc 0 1) := by
    have h1 := (contDiffOn_invFam (N := N) hG hΨs (Icc 0 ε)).comp
      (((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd :
        ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ ↦ (p.1.1, p.2)))).contDiffOn
      (fun (p : (ℝ × ℝ) × ℝ) (hp : p ∈ (Icc (0 : ℝ) ε ×ˢ Icc (0 : ℝ) ε) ×ˢ Icc (0 : ℝ) 1) ↦
        (⟨hp.1.1, hp.2⟩ : (p.1.1, p.2) ∈ Icc (0 : ℝ) ε ×ˢ Icc 0 1))
    have h2 : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ) × ℝ ↦ Ψ (N + 1) p.2) ((Icc 0 ε ×ˢ Icc 0 ε) ×ˢ Icc 0 1) :=
      hΨsm.comp contDiff_snd.contDiffOn (fun p hp ↦ hp.2)
    rw [hAdef]
    exact h1.sub ((contDiff_snd.comp contDiff_fst).contDiffOn.smul h2)
  have hPhiA := contDiffOn_PhiOn_joint (E := ℝ × ℝ) (H := A) hΛ₂u hAsm
    (fun (p : (ℝ × ℝ) × ℝ) (hp : p ∈ (Icc (0 : ℝ) ε ×ˢ Icc (0 : ℝ) ε) ×ˢ Icc (0 : ℝ) 1) ↦
      hAna p.1 hp.1 p.2 hp.2)
  have hfL : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ) × ℝ ↦
      ∑ m ∈ Finset.Icc 1 K, p.1.1 ^ (m - 1) • PhiOn (Icc 0 1) (A p.1) m p.2)
      ((Icc 0 ε ×ˢ Icc 0 ε) ×ˢ Icc 0 1) :=
    ContDiffOn.sum fun m _ ↦
      (((contDiff_fst.comp contDiff_fst).pow (m - 1)).contDiffOn).smul (hPhiA m)
  obtain ⟨L, hL⟩ := exists_lipschitz_joint (isCompact_Icc.prod isCompact_Icc)
    ((convex_Icc 0 ε).prod (convex_Icc 0 ε)) hΛ₂u hfL
  have hPhiN := contDiffOn_PhiOn_joint (E := ℝ) (H := invFam G Ψ N) (uniqueDiffOn_Icc hε)
    (contDiffOn_invFam (N := N) hG hΨs (Icc 0 ε)) (fun p hp ↦ hna_old p.1 hp.1 p.2 hp.2)
  obtain ⟨B₂, hB₂⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (continuousOn_finset_sum (Finset.Icc 1 K) fun m _ ↦ (hPhiN m).continuousOn.norm)
  refine ⟨ε, hε, hε1, M / (N + 1)! + |B₂| + |L|, hna_new, fun c hc s hs ↦ ?_⟩
  have hc0 := hc.1
  have hc1 : c ≤ 1 := hc.2.trans hε1
  have hR_le : ‖∑ m ∈ Finset.Icc 1 K \ Finset.Icc 1 (N + 1), c ^ m • PhiOn (Icc 0 1) (invFam G Ψ N c) m s‖ ≤
      |B₂| * c ^ (N + 2) := by
    have h1 := norm_sum_pow_smul_le_of_ge (k := N + 2) (S := Finset.Icc 1 K \ Finset.Icc 1 (N + 1))
      (fun m hm ↦ by
        have := Finset.mem_sdiff.mp hm
        have h1 := Finset.mem_Icc.mp this.1
        have h2 : ¬ (1 ≤ m ∧ m ≤ N + 1) := fun h ↦ this.2 (Finset.mem_Icc.mpr h)
        omega) hc0 hc1 (fun m ↦ PhiOn (Icc 0 1) (invFam G Ψ N c) m s)
    have h2 : ∑ m ∈ Finset.Icc 1 K \ Finset.Icc 1 (N + 1), ‖PhiOn (Icc 0 1) (invFam G Ψ N c) m s‖ ≤
        ∑ m ∈ Finset.Icc 1 K, ‖PhiOn (Icc 0 1) (invFam G Ψ N c) m s‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ norm_nonneg _
    have h3 := hB₂ (c, s) ⟨hc, hs⟩
    rw [Real.norm_eq_abs] at h3
    have h4 : ∑ m ∈ Finset.Icc 1 K, ‖PhiOn (Icc 0 1) (invFam G Ψ N c) m s‖ ≤ |B₂| :=
      (le_abs_self _).trans (h3.trans (le_abs_self _))
    refine h1.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (h2.trans h4) (by positivity)
  have hΔ_le : ‖c • ((∑ m ∈ Finset.Icc 1 K, c ^ (m - 1) • PhiOn (Icc 0 1) (invFam G Ψ (N + 1) c) m s) -
        ∑ m ∈ Finset.Icc 1 K, c ^ (m - 1) • PhiOn (Icc 0 1) (invFam G Ψ N c) m s)‖ ≤
      |L| * c ^ (N + 2) := by
    have hq1 : ((c, c ^ (N + 1)) : ℝ × ℝ) ∈ Icc 0 ε ×ˢ Icc 0 ε :=
      ⟨hc, pow_nonneg hc0 _, (pow_le_of_le_one hc0 hc1 (by omega)).trans hc.2⟩
    have hq0 : ((c, 0) : ℝ × ℝ) ∈ Icc 0 ε ×ˢ Icc 0 ε := ⟨hc, le_rfl, hε.le⟩
    have h := hL _ hq1 _ hq0 s hs
    simp only [hA1, hA0] at h
    have hn : ‖((c, c ^ (N + 1)) : ℝ × ℝ) - (c, 0)‖ = c ^ (N + 1) := by
      rw [Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_def, norm_zero, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg hc0 (N + 1))]
      exact max_eq_right (pow_nonneg hc0 _)
    rw [hn] at h
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0, pow_succ]
    calc _ ≤ c * (L * c ^ (N + 1)) := mul_le_mul_of_nonneg_left h hc0
      _ ≤ c * (|L| * c ^ (N + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self L) (by positivity)) hc0
      _ = |L| * (c ^ (N + 1) * c) := by ring
  have hlead' := hlead c ⟨hc0, hc.2.trans hεε₁⟩ s hs
  rw [invDefect_succ_decomp G Ψ hK c s]
  refine (norm_add₃_le).trans ?_
  have : (M / (N + 1)! + |B₂| + |L|) * c ^ (N + 1 + 1) =
      M / (N + 1)! * c ^ (N + 2) + |B₂| * c ^ (N + 2) + |L| * c ^ (N + 2) := by ring
  rw [this]
  linarith

/-- **The induction step.** -/
theorem invGood_succ {G : ℝ → 𝕄} (hG : ContDiffOn ℝ ∞ G (Icc 0 1))
    (hGh : ∀ s ∈ Icc (0 : ℝ) 1, (G s).IsHermitian) (hGu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (G s)))
    {N : ℕ} (ih : InvGood G N) : InvGood G (N + 1) := by
  have hΨs : ∀ l, 1 ≤ l → l ≤ N → ContDiffOn ℝ ∞ (psiInv G l) (Icc 0 1) := fun l h1 h2 ↦ (ih.1 l h1 h2).1
  have hΨh : ∀ l, 1 ≤ l → l ≤ N → ∀ s ∈ Icc (0 : ℝ) 1, (psiInv G l s).IsHermitian :=
    fun l h1 h2 ↦ (ih.1 l h1 h2).2
  obtain ⟨ε₁, hε₁, hε₁1, C₁, hna₁, hE₁⟩ := ih.2 (N + 1) (by omega)
  have hpsi0 : ∀ s, psiInv G (N + 1) s = ((N + 1)! : ℝ)⁻¹ •
      iteratedDerivWithin (N + 1) (fun c ↦ invDefect G (psiInv G) N (N + 1) c s) (Icc 0 1) 0 := by
    intro s
    rw [psiInv_succ]
    unfold psiStepInv
    rw [Nat.add_sub_cancel]
  obtain ⟨hsm, hh, M, hlead⟩ := invStep_coeff hG hGh hΨs hΨh hε₁ hε₁1 hna₁ hE₁ hpsi0
  have hΨs' : ∀ l, 1 ≤ l → l ≤ N + 1 → ContDiffOn ℝ ∞ (psiInv G l) (Icc 0 1) := fun l h1 h2 ↦ by
    rcases Nat.lt_or_ge l (N + 1) with h | h
    · exact hΨs l h1 (by omega)
    · rw [show l = N + 1 by omega]; exact hsm
  refine ⟨fun l h1 h2 ↦ ⟨hΨs' l h1 h2, ?_⟩, fun K hK ↦
    invStep_bound hG hGu hΨs' hε₁ hε₁1 hna₁ hlead K hK⟩
  rcases Nat.lt_or_ge l (N + 1) with h | h
  · exact hΨh l h1 (by omega)
  · rw [show l = N + 1 by omega]; exact hh

theorem invGood {G : ℝ → 𝕄} (hG : ContDiffOn ℝ ∞ G (Icc 0 1))
    (hGh : ∀ s ∈ Icc (0 : ℝ) 1, (G s).IsHermitian) (hGu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (G s))) :
    ∀ N, InvGood G N
  | 0 => invGood_zero hG hGu
  | N + 1 => invGood_succ hG hGh hGu (invGood hG hGh hGu N)

/-- **The corrected generator of the inverse family is the target.** For `G` smooth, Hermitian and non-aliased on
`[0, 1]` and every `K`, there are `ε ∈ (0, 1]` and `C` such that for `c ∈ [0, ε]` the family
`H^{(c)} = G − Σ_{n=1}^{K} c^n Ψₙ` is non-aliased on `[0, 1]` and `‖(H^{(c)})_K(s) − G(s)‖ ≤ C c^{K+1}`,
where `(X)_K = X + Σ_{n ≤ K} c^n Φₙ[X]`. -/
theorem invFam_corrGen_le {G : ℝ → 𝕄} (hG : ContDiffOn ℝ ∞ G (Icc 0 1))
    (hGh : ∀ s ∈ Icc (0 : ℝ) 1, (G s).IsHermitian) (hGu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (G s)))
    (K : ℕ) :
    ∃ ε > 0, ε ≤ 1 ∧ ∃ C : ℝ,
      (∀ c ∈ Icc (0 : ℝ) ε, ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (invFam G (psiInv G) K c s))) ∧
      ∀ c ∈ Icc (0 : ℝ) ε, ∀ s ∈ Icc (0 : ℝ) 1,
        ‖corrGen (invFam G (psiInv G) K c) (PhiOn (Icc 0 1) (invFam G (psiInv G) K c)) K c s - G s‖ ≤
          C * c ^ (K + 1) :=
  (invGood hG hGh hGu K).2 K le_rfl

theorem psiInv_contDiffOn {G : ℝ → 𝕄} (hG : ContDiffOn ℝ ∞ G (Icc 0 1))
    (hGh : ∀ s ∈ Icc (0 : ℝ) 1, (G s).IsHermitian) (hGu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (G s)))
    (n : ℕ) : ContDiffOn ℝ ∞ (psiInv G n) (Icc 0 1) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; exact contDiffOn_const
  · exact ((invGood hG hGh hGu n).1 n h le_rfl).1

theorem psiInv_isHermitian {G : ℝ → 𝕄} (hG : ContDiffOn ℝ ∞ G (Icc 0 1))
    (hGh : ∀ s ∈ Icc (0 : ℝ) 1, (G s).IsHermitian) (hGu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (G s)))
    {n : ℕ} (hn : 1 ≤ n) : ∀ s ∈ Icc (0 : ℝ) 1, (psiInv G n s).IsHermitian :=
  ((invGood hG hGh hGu n).1 n hn le_rfl).2

set_option maxHeartbeats 800000 in
/-- **The approximate inverse (target H5).** Let `G` be `C^∞`, Hermitian and non-aliased on `[0, 1]`, and `K ∈ ℕ`.
With the explicit family `H^{(T)}(s) = G(s) − Σ_{n=1}^{K} T^{-n} Ψₙ(s)` (`Ψₙ = psiInv G n`, defined recursively by
`psiInv_succ`), there are `T₀` and `C ≥ 0`, chosen before `T`, such that for every integer `T ≥ T₀` and every
evolution `U` of `t ↦ G(t/T)` on `[0, T]`, the rounded clock of `H^{(T)}` satisfies
`‖e^{−i H^{(T)}((T−1)/T)} ⋯ e^{−i H^{(T)}(1/T)} − U(T − 1/2) U(1/2)^†‖ ≤ C / T^K`. -/
theorem approx_inverse {G : ℝ → 𝕄} (hG : ContDiffOn ℝ ∞ G (Icc 0 1))
    (hGh : ∀ s ∈ Icc (0 : ℝ) 1, (G s).IsHermitian) (hna : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), NonAliased (hGh s hs))
    (K : ℕ) :
    ∃ T₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, T₀ ≤ T → ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ G (t / T)) U 0 T →
      ‖orderedProd (T - 1) (fun j ↦ evol (invFam G (psiInv G) K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) -
        U ((T : ℝ) - 1 / 2) * star (U (1 / 2))‖ ≤ C / T ^ K := by
  have hGu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (G s)) := fun s hs ↦
    (isUnit_cellAvgL_iff_nonAliased (hGh s hs)).mpr (hna s hs)
  have hgood := (invGood hG hGh hGu K).1
  obtain ⟨ε, hε, hε1, C₀, hnaK, hdef⟩ := invFam_corrGen_le hG hGh hGu K
  have hHsm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ invFam G (psiInv G) K p.1 p.2) (Icc 0 ε ×ˢ Icc 0 1) :=
    contDiffOn_invFam hG (fun l h1 h2 ↦ (hgood l h1 h2).1) _
  have hHh : ∀ c ∈ Icc (0 : ℝ) ε, ∀ s ∈ Icc (0 : ℝ) 1, (invFam G (psiInv G) K c s).IsHermitian :=
    fun c _ ↦ invFam_isHermitian hGh (fun l h1 h2 ↦ (hgood l h1 h2).2) c
  obtain ⟨C₁, hC₁, hthm⟩ := thm_all_uniform (E := ℝ) isCompact_Icc (uniqueDiffOn_Icc hε)
    (invFam G (psiInv G) K) hHsm hHh
    (fun c hc s hs ↦ (isUnit_cellAvgL_iff_nonAliased (hHh c hc s hs)).mp (hnaK c hc s hs)) K
  refine ⟨max 2 ⌈1 / ε⌉₊, C₁ + 2 * |C₀|, by positivity, fun T hT U hU ↦ ?_⟩
  have hT2 : 2 ≤ T := le_of_max_le_left hT
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hc : 1 / (T : ℝ) ∈ Icc (0 : ℝ) ε := by
    refine ⟨by positivity, ?_⟩
    have h1 : 1 / ε ≤ T := (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hT)
    rw [div_le_iff₀ hTpos]
    rw [div_le_iff₀ hε] at h1
    linarith
  set c : ℝ := 1 / (T : ℝ) with hcdef
  have hHc : ContDiffOn ℝ ∞ (invFam G (psiInv G) K c) (Icc 0 1) :=
    hHsm.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun s hs ↦ ⟨hc, hs⟩)
  have hΦh := PhiOn_isHermitian_of_isUnit (D := Icc 0 1) (invFam G (psiInv G) K c) (hHh c hc) (hnaK c hc)
  have hΦs := contDiffOn_PhiOn_of_isUnit (uniqueDiffOn_Icc zero_lt_one) (invFam G (psiInv G) K c)
    (hnaK c hc) hHc
  have hmaps : ∀ {b : ℝ}, b ≤ T → MapsTo (fun t : ℝ ↦ t / T) (Icc 0 b) (Icc 0 1) := fun hb t ht ↦
    ⟨div_nonneg ht.1 hTpos.le, (div_le_one hTpos).mpr (ht.2.trans hb)⟩
  have hKc : ∀ {b : ℝ}, b ≤ T → ContinuousOn (fun t ↦ corrGen (invFam G (psiInv G) K c)
      (PhiOn (Icc 0 1) (invFam G (psiInv G) K c)) K (1 / T) (t / T)) (Icc 0 b) := fun hb ↦
    (continuousOn_corrGen hHc hΦs K (1 / T)).comp (continuousOn_id.div_const _) (hmaps hb)
  have hGc : ∀ {b : ℝ}, b ≤ T → ContinuousOn (fun t ↦ G (t / T)) (Icc 0 b) := fun hb ↦
    hG.continuousOn.comp (continuousOn_id.div_const _) (hmaps hb)
  obtain ⟨UK, hUK, -⟩ := exists_unique_evolution (fun t ↦ corrGen (invFam G (psiInv G) K c)
      (PhiOn (Icc 0 1) (invFam G (psiInv G) K c)) K (1 / T) (t / T)) T hTpos
    (fun t ht ↦ corrGen_isHermitian_on (hHh c hc) hΦh K (1 / T) (hmaps le_rfl ht))
    (UnitaryProducts.Prose.regulated_of_continuousOn (hKc le_rfl))
  have h1 := (hthm c hc T hT2 UK hUK).1
  -- Duhamel: the corrected generator is `G + O(T^{-K-1})`
  have hduh : ∀ b ∈ Icc (0 : ℝ) T, ‖UK b - U b‖ ≤ |C₀| / T ^ K := by
    intro b hb
    have h := UnitaryProducts.Paper.duhamel hb.1 (UnitaryProducts.Prose.regulated_of_continuousOn (hKc hb.2))
      (UnitaryProducts.Prose.regulated_of_continuousOn (hGc hb.2)) (IsEvolution.restrict hUK hb.2) (IsEvolution.restrict hU hb.2)
    refine h.trans ?_
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := b)
      (f := fun t ↦ ‖corrGen (invFam G (psiInv G) K c) (PhiOn (Icc 0 1) (invFam G (psiInv G) K c)) K (1 / T)
        (t / T) - G (t / T)‖) (C := |C₀| * c ^ (K + 1)) (fun t ht ↦ by
          rw [Set.uIoc_of_le hb.1] at ht
          rw [norm_norm]
          have := hdef c hc (t / T) (hmaps hb.2 (Ioc_subset_Icc_self ht))
          exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hc.1 _)))
    rw [Real.norm_eq_abs] at hint
    refine (le_abs_self _).trans (hint.trans ?_)
    rw [sub_zero, abs_of_nonneg hb.1, hcdef]
    have hTK : (0 : ℝ) < (T : ℝ) ^ K := pow_pos hTpos K
    calc |C₀| * (1 / (T : ℝ)) ^ (K + 1) * b ≤ |C₀| * (1 / (T : ℝ)) ^ (K + 1) * T :=
          mul_le_mul_of_nonneg_left hb.2 (by positivity)
      _ = |C₀| / T ^ K := by
          have hT0 : (T : ℝ) ≠ 0 := hTpos.ne'
          rw [one_div, inv_pow, pow_succ]
          field_simp
  have hb : (T : ℝ) - 1 / 2 ∈ Icc (0 : ℝ) T := by
    have : (2 : ℝ) ≤ T := by exact_mod_cast hT2
    constructor <;> linarith
  have ha : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) T := by
    have : (2 : ℝ) ≤ T := by exact_mod_cast hT2
    constructor <;> linarith
  have hUKa : star (UK (1 / 2)) * star (star (UK (1 / 2))) = 1 := by rw [star_star]; exact hUK.2.2.1 _ ha
  have hUb : star (U ((T : ℝ) - 1 / 2)) * U ((T : ℝ) - 1 / 2) = 1 := hU.2.2.1 _ hb
  have e : orderedProd (T - 1) (fun j ↦ evol (invFam G (psiInv G) K c ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) -
      U ((T : ℝ) - 1 / 2) * star (U (1 / 2)) =
      (orderedProd (T - 1) (fun j ↦ evol (invFam G (psiInv G) K c ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) -
        UK ((T : ℝ) - 1 / 2) * star (UK (1 / 2))) +
      (UK ((T : ℝ) - 1 / 2) - U ((T : ℝ) - 1 / 2)) * star (UK (1 / 2)) +
      U ((T : ℝ) - 1 / 2) * star (UK (1 / 2) - U (1 / 2)) := by
    rw [star_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
  rw [e]
  refine (norm_add₃_le).trans ?_
  rw [norm_mul_unitary hUKa, norm_unitary_mul hUb, norm_star]
  have h2 := hduh _ hb
  have h3 := hduh _ ha
  have : (C₁ + 2 * |C₀|) / (T : ℝ) ^ K = C₁ / T ^ K + |C₀| / T ^ K + |C₀| / T ^ K := by ring
  rw [this]
  linarith

end Inverse

end RoundedClocksExt
