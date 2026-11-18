/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersApproxInverseSeq

/-!
# Constants from jet bounds and margin alone (target H5 (d), the extraction step)

`approx_inverse_full_seq` gives one pair `(T₀, C)` for a sequence of targets converging fast in every `C^j`.
Here that is combined with a compactness argument (Arzelà–Ascoli on every derivative, then a diagonal and a
fast extraction) into the jet-uniform statement of `linear-identity.tex` prop:H5jet.

The class of targets: `G : ℝ → 𝕄` smooth, vanishing for `|s| > R` (any smooth family on `[0, 1]` that extends
smoothly to `ℝ` can be cut off this way without changing it on `[0, 1]`), with `‖D^j G‖ ≤ A j` on `ℝ` for every
`j`, Hermitian on `[0, 1]`, and with margin `η`: every `G s`, `s ∈ [0, 1]`, is at distance at least `η` from the
closed set of matrices `X` for which `S(ad_X)` is not invertible.

* `exists_fast_subseq`: every sequence in such a jet class has a subsequence converging fast in every `C^j`.
* `approx_inverse_jet`: one `(T₀, C)`, depending only on `K`, `R`, `A` and `η`, for every target in the class.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff Nat NNReal BoundedContinuousFunction
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

section Extraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every derivative of a smooth map vanishing for `|s| > R` vanishes there. -/
theorem iteratedDeriv_eq_zero_of_vanish {f : ℝ → E} {R : ℝ} (hz : ∀ s, R < |s| → f s = 0) (j : ℕ)
    {s : ℝ} (hs : R < |s|) : iteratedDeriv j f s = 0 := by
  have he : f =ᶠ[𝓝 s] fun _ ↦ (0 : E) := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hs] with t ht using hz t ht
  rw [he.iteratedDeriv_eq, iteratedDeriv_const]
  split_ifs <;> rfl

/-- **Fast extraction (Arzelà–Ascoli on every derivative).** A sequence of smooth maps `ℝ → E` (`E` proper),
all vanishing for `|s| > R`, with `‖D^j G k‖ ≤ A j` on `ℝ` for all `k, j`, has a subsequence `G (σ k)` and a
smooth limit `G∞` with `‖D^j (G (σ k) − G∞)‖ ≤ 4^{-k²}` on `ℝ` for `j ≤ k`. -/
theorem exists_fast_subseq [ProperSpace E] {G : ℕ → ℝ → E} (hG : ∀ k, ContDiff ℝ ∞ (G k)) {R : ℝ}
    (hz : ∀ k s, R < |s| → G k s = 0) (A : ℕ → ℝ≥0)
    (hA : ∀ k j s, ‖iteratedDeriv j (G k) s‖ ≤ A j) :
    ∃ G₀ : ℝ → E, ContDiff ℝ ∞ G₀ ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ k j, j ≤ k → ∀ s, ‖iteratedFDeriv ℝ j (fun s ↦ G (σ k) s - G₀ s) s‖ ≤ (1 / 4) ^ (k ^ 2) := by
  set b : ℝ := |R| + 1 with hb
  have hab : -b ≤ b := by have := abs_nonneg R; linarith
  have hRb : R < b := by have := le_abs_self R; linarith
  have hb0 : 0 < b := by have := abs_nonneg R; linarith
  have hRle := le_abs_self R
  -- the derivatives, as bounded continuous functions on the compact interval `[-b, b]`
  let F : ℕ → ℕ → (Icc (-b) b →ᵇ E) := fun j k ↦ BoundedContinuousFunction.mkOfCompact
    ⟨fun x : Icc (-b) b ↦ iteratedDeriv j (G k) (x : ℝ),
      ((hG k).continuous_iteratedDeriv j (by exact_mod_cast le_top)).comp continuous_subtype_val⟩
  have hF : ∀ j k x, F j k x = iteratedDeriv j (G k) x := fun _ _ _ ↦ rfl
  have hlip : ∀ j k, LipschitzWith (A (j + 1)) (fun x : ℝ ↦ iteratedDeriv j (G k) x) := by
    intro j k
    refine lipschitzWith_of_nnnorm_deriv_le
      ((hG k).differentiable_iteratedDeriv j (by exact_mod_cast WithTop.coe_lt_top _)) fun x ↦ ?_
    rw [← iteratedDeriv_succ, ← NNReal.coe_le_coe, coe_nnnorm]
    exact hA k (j + 1) x
  have hcpt : ∀ j, IsCompact (closure (range (F j))) := by
    intro j
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 (A j))
      (isCompact_closedBall 0 _) _ ?_ ?_
    · rintro f x ⟨k, rfl⟩
      rw [mem_closedBall_zero_iff, hF]
      exact hA k j x
    · refine (LipschitzWith.uniformEquicontinuous _ (A (j + 1)) ?_).equicontinuous
      rintro ⟨f, k, rfl⟩
      simpa using (hlip j k).comp (LipschitzWith.subtype_val (Icc (-b) b))
  -- a subsequence along which every derivative converges
  obtain ⟨L, -, σ, hσ, hL⟩ := (isCompact_univ_pi hcpt).tendsto_subseq
    (x := fun k j ↦ F j k) fun k j _ ↦ subset_closure ⟨k, rfl⟩
  have hLj : ∀ j, Tendsto (fun k ↦ F j (σ k)) atTop (𝓝 (L j)) := fun j ↦
    (continuous_apply j).continuousAt.tendsto.comp hL
  -- the limits, extended to `ℝ` through the projection onto `[-b, b]`
  set ℓ : ℕ → ℝ → E := fun j s ↦ L j (projIcc (-b) b hab s) with hℓ
  have hclose : ∀ j k s, ‖iteratedDeriv j (G (σ k)) s - ℓ j s‖ ≤ dist (F j (σ k)) (L j) := by
    intro j k s
    have hp : iteratedDeriv j (G (σ k)) s = F j (σ k) (projIcc (-b) b hab s) := by
      rw [hF]
      by_cases hs : s ∈ Icc (-b) b
      · rw [projIcc_of_mem hab hs]
      · have hs' : R < |s| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hs
          rcases hs with hs | hs
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have hq : R < |((projIcc (-b) b hab s : Icc (-b) b) : ℝ)| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hs
          rcases hs with hs | hs
          · rw [projIcc_of_le_left hab hs.le, Subtype.coe_mk, abs_neg, abs_of_pos (by linarith)]
            exact hRb
          · rw [projIcc_of_right_le hab hs.le, Subtype.coe_mk, abs_of_pos (by linarith)]
            exact hRb
        rw [iteratedDeriv_eq_zero_of_vanish (hz _) j hs', iteratedDeriv_eq_zero_of_vanish (hz _) j hq]
    rw [hp, ← dist_eq_norm]
    exact BoundedContinuousFunction.dist_coe_le_dist _
  have hunif : ∀ j, TendstoUniformly (fun k s ↦ iteratedDeriv j (G (σ k)) s) (ℓ j) atTop := by
    intro j
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.1 (hLj j)) ε hε] with k hk s
    rw [dist_comm, dist_eq_norm]
    exact (hclose j k s).trans_lt hk
  -- each limit is the derivative of the previous one
  have hder : ∀ j s, HasDerivAt (ℓ j) (ℓ (j + 1) s) s := by
    intro j
    refine hasDerivAt_of_tendstoUniformly (hunif (j + 1)) (Eventually.of_forall fun k x ↦ ?_)
      (fun x ↦ (hunif j).tendsto_at x)
    rw [iteratedDeriv_succ]
    exact ((hG (σ k)).differentiable_iteratedDeriv j
      (by exact_mod_cast WithTop.coe_lt_top _) x).hasDerivAt
  have hit : ∀ j, iteratedDeriv j (ℓ 0) = ℓ j := by
    intro j
    induction j with
    | zero => exact iteratedDeriv_zero
    | succ j ih =>
        rw [iteratedDeriv_succ, ih]
        funext s
        exact (hder j s).deriv
  have hsm : ContDiff ℝ ∞ (ℓ 0) := contDiff_of_differentiable_iteratedDeriv fun m _ ↦ by
    rw [hit m]
    exact fun s ↦ (hder m s).differentiableAt
  -- the fast extraction
  have hev : ∀ n, ∀ᶠ k in atTop, ∀ j ≤ n, ∀ s,
      ‖iteratedDeriv j (G (σ k)) s - ℓ j s‖ ≤ (1 / 4) ^ (n ^ 2) := by
    intro n
    have hpos : (0 : ℝ) < (1 / 4) ^ (n ^ 2) := by positivity
    have hall := (Filter.eventually_all_finset (Finset.range (n + 1))).2 fun j _ ↦
      (Metric.tendstoUniformly_iff.1 (hunif j)) _ hpos
    filter_upwards [hall] with k hk j hj s
    rw [← dist_eq_norm, dist_comm]
    exact (hk j (Finset.mem_range.2 (by omega)) s).le
  choose N hN using fun n ↦ eventually_atTop.1 (hev n)
  set ψ : ℕ → ℕ := fun n ↦ (Finset.range (n + 1)).sup N + n with hψ
  have hψm : StrictMono ψ := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    have : (Finset.range (n + 1)).sup N ≤ (Finset.range (n + 1 + 1)).sup N :=
      Finset.sup_mono (Finset.range_mono (Nat.le_succ _))
    simp only [hψ]
    omega
  have hψN : ∀ n, N n ≤ ψ n := fun n ↦
    (Finset.le_sup (f := N) (Finset.self_mem_range_succ n)).trans (Nat.le_add_right _ _)
  refine ⟨ℓ 0, hsm, σ ∘ ψ, hσ.comp hψm, fun n j hj s ↦ ?_⟩
  have hsub : (fun s ↦ G ((σ ∘ ψ) n) s - ℓ 0 s) = G ((σ ∘ ψ) n) - ℓ 0 := rfl
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hsub,
    iteratedDeriv_sub ((hG _).of_le (by exact_mod_cast le_top)).contDiffAt
      (hsm.of_le (by exact_mod_cast le_top)).contDiffAt, hit j]
  exact hN n (ψ n) (hψN n) j hj s

end Extraction

section Jet

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The aliased matrices: those `X` for which the cell average `S(ad_X)` is not invertible. -/
def aliasedSet : Set 𝕄 := {X | ¬ IsUnit (cellAvgL X)}

theorem isUnit_of_infDist_pos {X : 𝕄} (h : 0 < Metric.infDist X (aliasedSet (d := d))) :
    IsUnit (cellAvgL X) := by
  by_contra hX
  rw [Metric.infDist_zero_of_mem (show X ∈ aliasedSet from hX)] at h
  exact lt_irrefl _ h

set_option maxHeartbeats 800000 in
/-- **The approximate inverse with a constant from jet bounds and margin alone** (prop:H5jet).
Fix `K`, a radius `R`, bounds `A j` and a margin `η > 0`. There are `T₀` and `C ≥ 0` such that for every
`C^∞` target `G : ℝ → 𝕄` vanishing for `|s| > R`, with `‖D^j G‖ ≤ A j` on `ℝ` for every `j`, Hermitian on `[0, 1]`
and at distance `≥ η` from the aliased matrices at every `s ∈ [0, 1]`, every integer `T ≥ T₀` and every evolution
`U` of `t ↦ G(t/T)` on `[0, T]`:
`‖E_1 · e^{−iH^{(T)}((T−1)/T)} ⋯ e^{−iH^{(T)}(1/T)} · E_0 − U(T)‖ ≤ C/T^K`. -/
theorem approx_inverse_jet (K : ℕ) (R : ℝ) (A : ℕ → ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ∃ T₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ G : ℝ → 𝕄, ContDiff ℝ ∞ G → (∀ s, R < |s| → G s = 0) →
      (∀ j s, ‖iteratedFDeriv ℝ j G s‖ ≤ A j) → (∀ s ∈ Icc (0 : ℝ) 1, (G s).IsHermitian) →
      (∀ s ∈ Icc (0 : ℝ) 1, η ≤ Metric.infDist (G s) (aliasedSet (d := d))) →
      ∀ T : ℕ, T₀ ≤ T → ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ G (t / T)) U 0 T →
      ‖endCell G T (T ^ K) ((T : ℝ) - 1 / 2) *
          orderedProd (T - 1)
            (fun j ↦ evol (invFam G (psiInv G) K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) *
          endCell G T (T ^ K) 0 - U T‖ ≤ C / T ^ K := by
  by_contra hcon
  push_neg at hcon
  -- a counterexample `G k` at `T₀ = k`, `C = k`
  choose G hGs hGz hGA hGh hGm T hT U hU hbad using fun k : ℕ ↦ hcon k k (Nat.cast_nonneg k)
  have hA' : ∀ k j s, ‖iteratedDeriv j (G k) s‖ ≤ A j := fun k j s ↦ by
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hGA k j s
  haveI : ProperSpace 𝕄 := FiniteDimensional.proper_real 𝕄
  obtain ⟨G₀, hG₀, σ, hσ, hfast⟩ := exists_fast_subseq hGs hGz A hA'
  -- pointwise convergence, Hermiticity and margin of the limit
  have hpt : ∀ s, Tendsto (fun k ↦ G (σ k) s) atTop (𝓝 (G₀ s)) := by
    intro s
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num))
    calc ‖G (σ k) s - G₀ s‖ ≤ (1 / 4) ^ (k ^ 2) := by
          simpa [norm_iteratedFDeriv_zero] using hfast k 0 (Nat.zero_le _) s
      _ ≤ (1 / 4) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_self_pow two_ne_zero k)
  have hG₀h : ∀ s ∈ Icc (0 : ℝ) 1, (G₀ s).IsHermitian := by
    intro s hs
    have hc : IsClosed {X : 𝕄 | Xᴴ = X} := isClosed_eq continuous_id.matrix_conjTranspose continuous_id
    exact hc.mem_of_tendsto (hpt s) (Eventually.of_forall fun k ↦ (hGh (σ k) s hs).eq)
  have hna₀ : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), NonAliased (hG₀h s hs) := by
    intro s hs
    refine (isUnit_cellAvgL_iff_nonAliased _).1 (isUnit_of_infDist_pos (hη.trans_le ?_))
    exact ge_of_tendsto ((Metric.continuous_infDist_pt _).continuousAt.tendsto.comp (hpt s))
      (Eventually.of_forall fun k ↦ hGm (σ k) s hs)
  have hna : ∀ k s (hs : s ∈ Icc (0 : ℝ) 1), NonAliased (hGh (σ k) s hs) := fun k s hs ↦
    (isUnit_cellAvgL_iff_nonAliased _).1 (isUnit_of_infDist_pos (hη.trans_le (hGm (σ k) s hs)))
  obtain ⟨T₁, C₁, hC₁, hseq⟩ := approx_inverse_full_seq hG₀ (fun k ↦ hGs (σ k)) hG₀h hna₀
    (fun k ↦ hGh (σ k)) hna hfast K
  -- a large index contradicts the common constant
  obtain ⟨k, hk⟩ := exists_nat_gt (max (T₁ : ℝ) C₁)
  have hkσ : k ≤ σ k := hσ.id_le k
  have hTk : T₁ ≤ T (σ k) := by
    have : (T₁ : ℝ) < k := (le_max_left _ _).trans_lt hk
    have h1 : T₁ < k := by exact_mod_cast this
    exact (h1.le.trans hkσ).trans (hT (σ k))
  have hle := hseq k (T (σ k)) hTk (U (σ k)) (hU (σ k))
  have hpos : (0 : ℝ) < (T (σ k) : ℝ) ^ K := by
    have : (0 : ℝ) < T (σ k) := by
      have h1 : (C₁ : ℝ) < k := (le_max_right _ _).trans_lt hk
      have h2 : (0 : ℝ) ≤ C₁ := hC₁
      have : (0 : ℝ) < k := h2.trans_lt h1
      have h3 : (k : ℝ) ≤ T (σ k) := by exact_mod_cast hkσ.trans (hT (σ k))
      linarith
    positivity
  have hCk : C₁ ≤ (σ k : ℝ) := ((le_max_right _ _).trans hk.le).trans (by exact_mod_cast hkσ)
  have := (hbad (σ k)).trans_le hle
  have h2 : (σ k : ℝ) / T (σ k) ^ K < C₁ / T (σ k) ^ K := this
  rw [div_lt_div_iff_of_pos_right hpos] at h2
  linarith

end Jet

end RoundedClocksExt
