/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersRatesAll
public import UnitaryProducts.Paper.SpectralWindow

/-!
# Corollary `dat` (item (10)): bricks

Proofs of the bricks of the draft `analysis/higher-order/cor-dat-statements.lean` that do not involve the cited
Jansen–Ruskai–Seiler theorem: the corrected Hamiltonian `H_K = corrGen H Φ K ε` is `ε`-close to `H`, uniformly in
`ε ∈ [0, 1]` (`corrGen_sub_le`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

/-! ## The cited theorem: Jansen–Ruskai–Seiler, Theorem 2 (bounded-operator case)

Source: /jfs/library/doi-10-1063-1-2798382-14c98ca1/src/adiab-rev-arx.tex, standing hypotheses (i)–(iii) at
lines 283–303, Theorem 2 (`adiab2`) at lines 332–341; J. Math. Phys. 48, 102111 (2007), Sec. II, p. 102111-4.
Form of the constant: `O(1/τ^{k-1})` as `τ → ∞` for ONE fixed family; the constant is not given and may depend on
everything (the family, the band, `g`, `k`, the Hilbert space). We therefore state it as `∃ C τ₀` after all data.
Bounded case: JRS's domain `D` is all of `E`, and the graph norm of `H(0)` is equivalent to the operator norm.
JRS's `P(s)` is the spectral projection on `σ(H(s)) ∩ [b₋(s), b₊(s)]`; we write it with the continuous
functional calculus of the indicator, which is continuous on the spectrum because `b₋, b₊ ∉ σ(H(s))`. -/

section JRS

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Spectral projection of a bounded self-adjoint `A` on `σ(A) ∩ [b₋, b₊]`. -/
def bandProj (A : E →L[ℂ] E) (bm bp : ℝ) : E →L[ℂ] E :=
  cfc (Set.indicator (Icc bm bp) (fun _ ↦ (1 : ℝ))) A

/-- `U` is the propagator of `i ∂_s ψ = τ H(s) ψ` on `[0, 1]` (JRS eq. (2)), `U(0) = 1`. -/
def IsPropagator (τ : ℝ) (H U : ℝ → (E →L[ℂ] E)) : Prop :=
  ContinuousOn U (Icc 0 1) ∧ U 0 = 1 ∧
    ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt U ((-(I * (τ : ℂ))) • (H s * U s)) (Icc 0 1) s

end JRS

/-- **Jansen–Ruskai–Seiler, Theorem 2 (second adiabatic theorem / switching theorem)**, at `s = 1`, bounded case,
exactly in the form of the source: for every `k ≥ 2`, every Hilbert space, every `C^k` self-adjoint family on
`I = [0, 1]` whose derivative vanishes outside a compact subset of `]0, 1[`, with continuous band edges `b₋, b₊`
at distance `> g > 0` from the spectrum and a nonempty band, `‖P_τ(1) − P(1)‖ = O(τ^{-(k-1)})`.
A cited literature theorem: it enters `cor_dat` as a hypothesis. -/
def JRSSecondAdiabatic : Prop :=
  ∀ (k : ℕ), 2 ≤ k →
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (H : ℝ → (E →L[ℂ] E)) (bm bp : ℝ → ℝ) (g : ℝ),
    (∀ s ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (H s)) →
    ContDiffOn ℝ k H (Icc 0 1) →
    ContinuousOn bm (Icc 0 1) → ContinuousOn bp (Icc 0 1) → 0 < g →
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ spectrum ℂ (H s), g < ‖z - (bm s : ℂ)‖ ∧ g < ‖z - (bp s : ℂ)‖) →
    (∀ s ∈ Icc (0 : ℝ) 1, ∃ x : ℝ, (x : ℂ) ∈ spectrum ℂ (H s) ∧ x ∈ Icc (bm s) (bp s)) →
    (∃ α β : ℝ, 0 < α ∧ β < 1 ∧
      ∀ s ∈ Icc (0 : ℝ) 1, s ∉ Icc α β → derivWithin H (Icc 0 1) s = 0) →
    ∃ C τ₀ : ℝ, ∀ τ : ℝ, τ₀ ≤ τ → ∀ U : ℝ → (E →L[ℂ] E), IsPropagator τ H U →
      ‖U 1 * bandProj (H 0) (bm 0) (bp 0) * star (U 1) - bandProj (H 1) (bm 1) (bp 1)‖ ≤ C / τ ^ (k - 1)

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **Closeness of `H_K` to `H`** (draft `corrGen_sub_le`): `‖H_K(s) − H(s)‖ ≤ ε M` for `ε ∈ [0, 1]`, with
`M = Σₙ sup ‖Φₙ‖`, for any family `Φ` of corrections continuous on `[0, 1]`. -/
theorem corrGen_sub_le_of_continuousOn (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄)
    (hΦ : ∀ n, ContinuousOn (Φ n) (Icc 0 1)) (K : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ε ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖corrGen H Φ K ε s - H s‖ ≤ ε * M := by
  have hb : ∀ n, ∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ‖Φ n s‖ ≤ C := fun n ↦
    isCompact_Icc.exists_bound_of_continuousOn (hΦ n)
  choose C hC using hb
  refine ⟨∑ n ∈ Finset.Ioc 0 K, max (C n) 0,
    Finset.sum_nonneg fun _ _ ↦ le_max_right _ _, fun ε hε s hs ↦ ?_⟩
  have h0 : corrGen H Φ 0 ε s = H s := by simp [corrGen]
  calc ‖corrGen H Φ K ε s - H s‖ = ‖corrGen H Φ 0 ε s - corrGen H Φ K ε s‖ := by
        rw [h0, norm_sub_rev]
    _ ≤ ∑ n ∈ Finset.Ioc 0 K, ε ^ n * ‖Φ n s‖ := norm_corrGen_sub_le H Φ (Nat.zero_le K) hε.1 s
    _ ≤ ∑ n ∈ Finset.Ioc 0 K, ε * max (C n) 0 := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hn0 : n ≠ 0 := (Finset.mem_Ioc.mp hn).1.ne'
        exact mul_le_mul (pow_le_of_le_one hε.1 hε.2 hn0)
          ((hC n s hs).trans (le_max_left _ _)) (norm_nonneg _) hε.1
    _ = ε * ∑ n ∈ Finset.Ioc 0 K, max (C n) 0 := by rw [Finset.mul_sum]

/-- Non-aliased form of `corrGen_sub_le`: the width hypothesis is replaced by invertibility of the cell average
`S(ad_{H(s)})` (`cellAvgL`) for every `s`; see `isUnit_cellAvgL_iff_nonAliased`. -/
theorem corrGen_sub_le_of_isUnit (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s)))
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) (K : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ε ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖corrGen H (PhiOn (Icc 0 1) H) K ε s - H s‖ ≤ ε * M :=
  corrGen_sub_le_of_continuousOn H _
    (fun n ↦ (contDiffOn_PhiOn_of_isUnit (uniqueDiffOn_Icc zero_lt_one) H hunit hsm n).continuousOn) K

/-- **Draft `corrGen_sub_le`**, for the corrections `Φₙ = PhiOn [0,1] H n` of a smooth Hermitian `H` of width
`w < 2π`: `‖H_K(s) − H(s)‖ ≤ ε M` for `ε ∈ [0, 1]`. -/
theorem corrGen_sub_le (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) (K : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ε ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖corrGen H (PhiOn (Icc 0 1) H) K ε s - H s‖ ≤ ε * M :=
  corrGen_sub_le_of_isUnit (H := H) (hH := hH) (hsm := hsm) (K := K)
    (hunit := fun s hs ↦ isUnit_cellAvgL_of_hermitian (hH s hs) hw (hwidth s hs))

/-- Derivatives of `H_K` are linear in the corrections: `H_K^{(m)} = H^{(m)} + Σₙ εⁿ Φₙ^{(m)}`. -/
theorem iteratedDerivWithin_corrGen {D : Set ℝ} (hD : UniqueDiffOn ℝ D) (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄)
    {m : ℕ} (hH : ContDiffOn ℝ m H D) (hΦ : ∀ n, ContDiffOn ℝ m (Φ n) D) (K : ℕ) (ε : ℝ) {s : ℝ}
    (hs : s ∈ D) :
    iteratedDerivWithin m (corrGen H Φ K ε) D s =
      iteratedDerivWithin m H D s + ∑ n ∈ Finset.Icc 1 K, ε ^ n • iteratedDerivWithin m (Φ n) D s := by
  have hfun : corrGen H Φ K ε = H + fun t ↦ ∑ n ∈ Finset.Icc 1 K, (ε ^ n) • Φ n t := rfl
  have hsum : ContDiffWithinAt ℝ m (fun t ↦ ∑ n ∈ Finset.Icc 1 K, (ε ^ n) • Φ n t) D s :=
    (ContDiffOn.sum fun n _ ↦ (hΦ n).const_smul (ε ^ n)) s hs
  rw [hfun, iteratedDerivWithin_add hs hD (hH s hs) hsum]
  congr 1
  simp_rw [iteratedDerivWithin, iteratedFDerivWithin_sum_apply hD hs
    (fun n _ ↦ ((hΦ n).const_smul (ε ^ n)) s hs), ContinuousMultilinearMap.sum_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← iteratedDerivWithin_eq_iteratedFDerivWithin, ← iteratedDerivWithin_eq_iteratedFDerivWithin]
  exact iteratedDerivWithin_const_smul_field (ε ^ n) (Φ n)

/-- **Draft `corrGen_iteratedDerivWithin_bound`**, general form: derivative bounds on `H_K` uniform in
`ε ∈ [0, 1]`, for `H` and corrections `Φₙ` of class `C^m` on `[0, 1]`. -/
theorem corrGen_iteratedDerivWithin_bound_of_contDiffOn (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (K m : ℕ)
    (hH : ContDiffOn ℝ m H (Icc 0 1)) (hΦ : ∀ n, ContDiffOn ℝ m (Φ n) (Icc 0 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ε ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin m (corrGen H Φ K ε) (Icc 0 1) s‖ ≤ M := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hH.continuousOn_iteratedDerivWithin le_rfl hD)
  have hb : ∀ n, ∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin m (Φ n) (Icc 0 1) s‖ ≤ C := fun n ↦
    isCompact_Icc.exists_bound_of_continuousOn ((hΦ n).continuousOn_iteratedDerivWithin le_rfl hD)
  choose C hC using hb
  have hS : 0 ≤ ∑ n ∈ Finset.Icc 1 K, max (C n) 0 := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  refine ⟨max B 0 + ∑ n ∈ Finset.Icc 1 K, max (C n) 0, add_nonneg (le_max_right _ _) hS,
    fun ε hε s hs ↦ ?_⟩
  rw [iteratedDerivWithin_corrGen hD H Φ hH hΦ K ε hs]
  refine (norm_add_le _ _).trans (add_le_add ((hB s hs).trans (le_max_left _ _)) ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hε.1 n)]
  calc ε ^ n * ‖iteratedDerivWithin m (Φ n) (Icc 0 1) s‖ ≤ 1 * max (C n) 0 :=
        mul_le_mul (pow_le_one₀ hε.1 hε.2) ((hC n s hs).trans (le_max_left _ _)) (norm_nonneg _)
          zero_le_one
    _ = max (C n) 0 := one_mul _

/-- Non-aliased form of `corrGen_iteratedDerivWithin_bound`: the width hypothesis is replaced by invertibility of the cell average
`S(ad_{H(s)})` (`cellAvgL`) for every `s`; see `isUnit_cellAvgL_iff_nonAliased`. -/
theorem corrGen_iteratedDerivWithin_bound_of_isUnit (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s)))
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) (K m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ε ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin m (corrGen H (PhiOn (Icc 0 1) H) K ε) (Icc 0 1) s‖ ≤ M :=
  corrGen_iteratedDerivWithin_bound_of_contDiffOn H _ K m (hsm.of_le (by exact_mod_cast le_top))
    (fun n ↦ (contDiffOn_PhiOn_of_isUnit (uniqueDiffOn_Icc zero_lt_one) H hunit hsm n).of_le
      (by exact_mod_cast le_top))

/-- **Draft `corrGen_iteratedDerivWithin_bound`**: for a smooth Hermitian `H` of width `w < 2π` and its corrections
`Φₙ = PhiOn [0,1] H n`, every derivative of `H_K` is bounded on `[0, 1]` uniformly in `ε = 1/T ∈ [0, 1]`. -/
theorem corrGen_iteratedDerivWithin_bound (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) {w : ℝ}
    (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) (K m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ε ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin m (corrGen H (PhiOn (Icc 0 1) H) K ε) (Icc 0 1) s‖ ≤ M :=
  corrGen_iteratedDerivWithin_bound_of_isUnit (H := H) (hH := hH) (hsm := hsm) (K := K) (m := m)
    (hunit := fun s hs ↦ isUnit_cellAvgL_of_hermitian (hH s hs) hw (hwidth s hs))

/-- The spectrum of a Hermitian matrix is real. -/
theorem exists_ofReal_of_mem_spectrum {A : 𝕄} (hA : A.IsHermitian) {z : ℂ} (hz : z ∈ spectrum ℂ A) :
    ∃ x : ℝ, z = (x : ℂ) := by
  rw [hA.spectrum_eq_image_range] at hz
  obtain ⟨x, -, rfl⟩ := hz
  exact ⟨x, rfl⟩

/-- **Draft `spectralWindowGap_ge`: the gap is automatic.** If the edges of a Hermitian band are at distance `≥ η`
from the spectrum, the gap `Γ` of [RC, Definition 2.5] is `≥ 2η`. -/
theorem spectralWindowGap_ge (A : 𝕄) {a b η : ℝ} (hband : spectralWindowBand false A a b)
    (hdist : ∀ z ∈ spectrum ℂ A, η ≤ ‖z - (a : ℂ)‖ ∧ η ≤ ‖z - (b : ℂ)‖) :
    2 * η ≤ spectralWindowGap false A a b := by
  obtain ⟨hH, ⟨z1, hz1s, hz1w⟩, ⟨z2, hz2s, hz2w⟩, -, -⟩ := hband
  simp only [Bool.false_eq_true, if_false] at hH
  have hwin : ∀ x : ℝ, (x : ℂ) ∈ spectralWindowSet false a b ↔ x ∈ Ioo a b := fun x ↦ by
    simp [spectralWindowSet]
  unfold spectralWindowGap
  simp only [Bool.false_eq_true, if_false]
  apply le_csInf
  · obtain ⟨x1, rfl⟩ := exists_ofReal_of_mem_spectrum hH hz1s
    obtain ⟨x2, rfl⟩ := exists_ofReal_of_mem_spectrum hH hz2s
    exact ⟨|x1 - x2|, x1, x2, ⟨hz1s, hz1w⟩, ⟨hz2s, hz2w⟩, rfl⟩
  · rintro r ⟨x, y, ⟨hxs, hxw⟩, ⟨hys, hyw⟩, rfl⟩
    rw [hwin] at hxw hyw
    have hx := hdist _ hxs
    have hy := hdist _ hys
    simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hx hy
    simp only [mem_Ioo, not_and_or, not_lt] at hyw
    rcases hyw with hya | hyb
    · have h1 : η ≤ x - a := by have := hx.1; rwa [abs_of_pos (sub_pos.2 hxw.1)] at this
      have h2 : η ≤ a - y := by
        have := hy.1; rwa [abs_of_nonpos (sub_nonpos.2 hya), neg_sub] at this
      linarith [le_abs_self (x - y)]
    · have h1 : η ≤ b - x := by
        have := hx.2; rwa [abs_of_neg (sub_neg.2 hxw.2), neg_sub] at this
      have h2 : η ≤ y - b := by have := hy.2; rwa [abs_of_nonneg (sub_nonneg.2 hyb)] at this
      linarith [neg_abs_le (x - y)]

/-- **Draft `band_dist_pos`: the band edges stay away from the spectrum.** For a continuous Hermitian band family,
the distance from the edges `a(s), b(s)` to `σ(H(s))` is bounded below on `[0, 1]` (compactness, and continuity of
the eigenvalues by Weyl's inequality of the earlier paper, `UnitaryProducts.abs_eigenvalues_sub_le`, cited). -/
theorem band_dist_pos (H : ℝ → 𝕄) (hc : ContinuousOn H (Icc 0 1)) {a b : ℝ → ℝ}
    (hband : spectralWindowFamily false H a b) :
    ∃ η : ℝ, 0 < η ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ spectrum ℂ (H s),
      η ≤ ‖z - (a s : ℂ)‖ ∧ η ≤ ‖z - (b s : ℂ)‖ := by
  obtain ⟨ha, hb, hB⟩ := hband
  have hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian := fun s hs ↦ by
    have := (hB s hs).1; simp only [Bool.false_eq_true, if_false] at this; exact this
  have hna : ∀ s ∈ Icc (0 : ℝ) 1, ((a s : ℝ) : ℂ) ∉ spectrum ℂ (H s) := fun s hs ↦ by
    have := (hB s hs).2.2.2.1; simp only [Bool.false_eq_true, if_false] at this; exact this
  have hnb : ∀ s ∈ Icc (0 : ℝ) 1, ((b s : ℝ) : ℂ) ∉ spectrum ℂ (H s) := fun s hs ↦ by
    have := (hB s hs).2.2.2.2; simp only [Bool.false_eq_true, if_false] at this; exact this
  have hmem : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) i, (((hH s hs).eigenvalues i : ℝ) : ℂ) ∈ spectrum ℂ (H s) :=
    fun s hs i ↦ by rw [(hH s hs).spectrum_eq_image_range]; exact ⟨_, ⟨i, rfl⟩, rfl⟩
  haveI : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hcH : Continuous fun s : Icc (0 : ℝ) 1 ↦ H s.1 := continuousOn_iff_continuous_restrict.mp hc
  have ha' : Continuous fun s : Icc (0 : ℝ) 1 ↦ a s.1 := continuousOn_iff_continuous_restrict.mp ha
  have hb' : Continuous fun s : Icc (0 : ℝ) 1 ↦ b s.1 := continuousOn_iff_continuous_restrict.mp hb
  have hev : ∀ i, Continuous fun s : Icc (0 : ℝ) 1 ↦ (hH s.1 s.2).eigenvalues i := by
    intro i
    rw [Metric.continuous_iff]
    intro s ε hε
    obtain ⟨δ, hδ, hδH⟩ := Metric.continuous_iff.mp hcH s ε hε
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    have h := hδH t ht
    rw [dist_eq_norm] at h
    rw [Real.dist_eq]
    exact (UnitaryProducts.abs_eigenvalues_sub_le (hH t.1 t.2) (hH s.1 s.2) i).trans_lt h
  have hmin : ∀ i : Fin d, ∃ m : ℝ, 0 < m ∧ ∀ s : Icc (0 : ℝ) 1,
      m ≤ min |(hH s.1 s.2).eigenvalues i - a s.1| |(hH s.1 s.2).eigenvalues i - b s.1| := by
    intro i
    have hFc : Continuous fun s : Icc (0 : ℝ) 1 ↦
        min |(hH s.1 s.2).eigenvalues i - a s.1| |(hH s.1 s.2).eigenvalues i - b s.1| :=
      (((hev i).sub ha').abs).min (((hev i).sub hb').abs)
    obtain ⟨s0, -, hs0⟩ := isCompact_univ.exists_isMinOn
      (⟨⟨0, left_mem_Icc.2 zero_le_one⟩, mem_univ _⟩ : (univ : Set (Icc (0 : ℝ) 1)).Nonempty)
      hFc.continuousOn
    refine ⟨_, ?_, fun s ↦ isMinOn_iff.mp hs0 s (mem_univ _)⟩
    have hia : (hH s0.1 s0.2).eigenvalues i ≠ a s0.1 := fun h ↦
      hna s0.1 s0.2 (by rw [← h]; exact hmem s0.1 s0.2 i)
    have hib : (hH s0.1 s0.2).eigenvalues i ≠ b s0.1 := fun h ↦
      hnb s0.1 s0.2 (by rw [← h]; exact hmem s0.1 s0.2 i)
    exact lt_min (abs_pos.2 (sub_ne_zero.2 hia)) (abs_pos.2 (sub_ne_zero.2 hib))
  choose m hm0 hm using hmin
  have hS : 0 ≤ ∑ i, (m i)⁻¹ := Finset.sum_nonneg fun i _ ↦ (inv_pos.2 (hm0 i)).le
  have hpos : 0 < 1 + ∑ i, (m i)⁻¹ := by linarith
  have hle : ∀ i, (1 + ∑ i, (m i)⁻¹)⁻¹ ≤ m i := fun i ↦ by
    rw [inv_le_comm₀ hpos (hm0 i)]
    have : (m i)⁻¹ ≤ ∑ j, (m j)⁻¹ :=
      Finset.single_le_sum (f := fun j ↦ (m j)⁻¹) (fun j _ ↦ (inv_pos.2 (hm0 j)).le) (Finset.mem_univ i)
    linarith
  refine ⟨(1 + ∑ i, (m i)⁻¹)⁻¹, inv_pos.2 hpos, fun s hs z hz ↦ ?_⟩
  rw [(hH s hs).spectrum_eq_image_range] at hz
  obtain ⟨x, ⟨i, rfl⟩, rfl⟩ := hz
  have h := hm i ⟨s, hs⟩
  change (1 + ∑ i, (m i)⁻¹)⁻¹ ≤ ‖(((hH s hs).eigenvalues i : ℝ) : ℂ) - (a s : ℂ)‖ ∧
    (1 + ∑ i, (m i)⁻¹)⁻¹ ≤ ‖(((hH s hs).eigenvalues i : ℝ) : ℂ) - (b s : ℂ)‖
  simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact ⟨(hle i).trans (h.trans (min_le_left _ _)), (hle i).trans (h.trans (min_le_right _ _))⟩

/-- Sign preservation at an edge `c`: if `|x - c| ≥ η`, `x ≠ c` and `|y - x| ≤ η/2`, then `y` lies strictly on the same
side of `c` as `x`, at distance `≥ η/2`. -/
theorem same_side_of_near {η c x y : ℝ} (hxc : x ≠ c) (hη : η ≤ |x - c|) (hyx : |y - x| ≤ η / 2) :
    η / 2 ≤ |y - c| ∧ (c < x ↔ c < y) ∧ y ≠ c := by
  rw [abs_le] at hyx
  rcases lt_or_gt_of_ne hxc with h | h
  · rw [abs_of_neg (sub_neg.2 h)] at hη
    have hy : y < c := by rcases le_or_gt η 0 with hη0 | hη0 <;> linarith
    refine ⟨?_, ⟨fun h' ↦ absurd h' (not_lt.2 h.le), fun h' ↦ absurd h' (not_lt.2 hy.le)⟩, hy.ne⟩
    rw [abs_of_neg (sub_neg.2 hy)]; linarith
  · rw [abs_of_pos (sub_pos.2 h)] at hη
    have hy : c < y := by rcases le_or_gt η 0 with hη0 | hη0 <;> linarith
    refine ⟨?_, ⟨fun _ ↦ hy, fun _ ↦ h⟩, hy.ne'⟩
    rw [abs_of_pos (sub_pos.2 hy)]; linarith

/-- **Draft `band_of_near`: a band survives a small perturbation.** A Hermitian band of `A` whose edges are at
distance `≥ η` from `σ(A)` is a band of every Hermitian `B` with `‖B − A‖ ≤ η/2`, with edges at distance `≥ η/2`
from `σ(B)` and the same eigenvalue count (Weyl's inequality of the earlier paper, cited). -/
theorem band_of_near {A B : 𝕄} (hB : B.IsHermitian) {a b η : ℝ}
    (hband : spectralWindowBand false A a b)
    (hdist : ∀ z ∈ spectrum ℂ A, η ≤ ‖z - (a : ℂ)‖ ∧ η ≤ ‖z - (b : ℂ)‖) (hnear : ‖B - A‖ ≤ η / 2) :
    spectralWindowBand false B a b ∧
      (∀ z ∈ spectrum ℂ B, η / 2 ≤ ‖z - (a : ℂ)‖ ∧ η / 2 ≤ ‖z - (b : ℂ)‖) ∧
      spectralWindowCount false B a b = spectralWindowCount false A a b := by
  obtain ⟨hA, hin, hout, hna, hnb⟩ := hband
  simp only [Bool.false_eq_true, if_false] at hA hna hnb
  have hwin : ∀ x : ℝ, (x : ℂ) ∈ spectralWindowSet false a b ↔ x ∈ Ioo a b := fun x ↦ by
    simp [spectralWindowSet]
  have hmemA : ∀ i, ((hA.eigenvalues i : ℝ) : ℂ) ∈ spectrum ℂ A := fun i ↦ by
    rw [hA.spectrum_eq_image_range]; exact ⟨_, ⟨i, rfl⟩, rfl⟩
  have hmemB : ∀ i, ((hB.eigenvalues i : ℝ) : ℂ) ∈ spectrum ℂ B := fun i ↦ by
    rw [hB.spectrum_eq_image_range]; exact ⟨_, ⟨i, rfl⟩, rfl⟩
  have hW : ∀ i, |hB.eigenvalues i - hA.eigenvalues i| ≤ η / 2 :=
    fun i ↦ (UnitaryProducts.abs_eigenvalues_sub_le hB hA i).trans hnear
  have hdA : ∀ i, η ≤ |hA.eigenvalues i - a| ∧ η ≤ |hA.eigenvalues i - b| := fun i ↦ by
    have h := hdist _ (hmemA i)
    simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  have hAa : ∀ i, hA.eigenvalues i ≠ a := fun i h ↦ hna (by rw [← h]; exact hmemA i)
  have hAb : ∀ i, hA.eigenvalues i ≠ b := fun i h ↦ hnb (by rw [← h]; exact hmemA i)
  have hsa := fun i ↦ same_side_of_near (hAa i) (hdA i).1 (hW i)
  have hsb := fun i ↦ same_side_of_near (hAb i) (hdA i).2 (hW i)
  have hiff : ∀ i, hA.eigenvalues i ∈ Ioo a b ↔ hB.eigenvalues i ∈ Ioo a b := fun i ↦ by
    simp only [mem_Ioo]
    have h1 := (hsa i).2.1
    have h2 := (hsb i).2.1
    constructor
    · rintro ⟨h3, h4⟩
      refine ⟨h1.1 h3, ?_⟩
      rcases lt_or_gt_of_ne (hsb i).2.2 with h5 | h5
      · exact h5
      · exact absurd (h2.2 h5) (not_lt.2 h4.le)
    · rintro ⟨h3, h4⟩
      refine ⟨h1.2 h3, ?_⟩
      rcases lt_or_gt_of_ne (hAb i) with h5 | h5
      · exact h5
      · exact absurd (h2.1 h5) (not_lt.2 h4.le)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [Bool.false_eq_true, if_false]; exact hB
  · obtain ⟨z, hzs, hzw⟩ := hin
    rw [hA.spectrum_eq_image_range] at hzs
    obtain ⟨x, ⟨i, rfl⟩, rfl⟩ := hzs
    exact ⟨_, hmemB i, (hwin _).2 ((hiff i).1 ((hwin _).1 hzw))⟩
  · obtain ⟨z, hzs, hzw⟩ := hout
    rw [hA.spectrum_eq_image_range] at hzs
    obtain ⟨x, ⟨i, rfl⟩, rfl⟩ := hzs
    exact ⟨_, hmemB i, fun h ↦ hzw ((hwin _).2 ((hiff i).2 ((hwin _).1 h)))⟩
  · simp only [Bool.false_eq_true, if_false]
    intro h
    rw [hB.spectrum_eq_image_range] at h
    obtain ⟨x, ⟨i, rfl⟩, hx⟩ := h
    exact (hsa i).2.2 (Complex.ofReal_injective hx)
  · simp only [Bool.false_eq_true, if_false]
    intro h
    rw [hB.spectrum_eq_image_range] at h
    obtain ⟨x, ⟨i, rfl⟩, hx⟩ := h
    exact (hsb i).2.2 (Complex.ofReal_injective hx)
  · intro z hz
    rw [hB.spectrum_eq_image_range] at hz
    obtain ⟨x, ⟨i, rfl⟩, rfl⟩ := hz
    change η / 2 ≤ ‖((hB.eigenvalues i : ℝ) : ℂ) - (a : ℂ)‖ ∧
      η / 2 ≤ ‖((hB.eigenvalues i : ℝ) : ℂ) - (b : ℂ)‖
    simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact ⟨(hsa i).1, (hsb i).1⟩
  · classical
    unfold spectralWindowCount
    rw [hB.roots_charpoly_eq_eigenvalues, hA.roots_charpoly_eq_eigenvalues, Multiset.filter_map,
      Multiset.filter_map, Multiset.card_map, Multiset.card_map]
    congr 1
    apply Multiset.filter_congr
    intro i _
    exact ((hwin _).trans ((hiff i).symm.trans (hwin _).symm))

/-- **Draft `leak_le_proj_sub`: leakage is bounded by the projection difference.** For `U` unitary and `P₀` an
orthogonal projection, `‖(1 − P₁) U P₀‖ ≤ ‖U P₀ U* − P₁‖`, for every `P₁` (no hypothesis on `P₁` is needed:
`(1 − P₁) U P₀ = (U P₀ U* − P₁) U P₀`). -/
theorem leak_le_proj_sub {U P₀ P₁ : 𝕄} (hU : U ∈ unitary 𝕄) (hP₀ : IsStarProjection P₀) :
    ‖(1 - P₁) * U * P₀‖ ≤ ‖U * P₀ * star U - P₁‖ := by
  have hUU : star U * U = 1 := Unitary.star_mul_self_of_mem hU
  have hP2 : P₀ * P₀ = P₀ := hP₀.isIdempotentElem.eq
  have hPs : star P₀ = P₀ := hP₀.isSelfAdjoint.star_eq
  have hUP : U * P₀ * star U * (U * P₀) = U * P₀ := by
    calc U * P₀ * star U * (U * P₀) = U * P₀ * (star U * U) * P₀ := by simp only [mul_assoc]
      _ = U * P₀ := by rw [hUU, mul_one, mul_assoc, hP2]
  have key : (1 - P₁) * U * P₀ = (U * P₀ * star U - P₁) * (U * P₀) := by
    rw [show (U * P₀ * star U - P₁) * (U * P₀) = U * P₀ * star U * (U * P₀) - P₁ * (U * P₀) from
      sub_mul _ _ _, hUP]
    noncomm_ring
  have hP1 : ‖P₀‖ ≤ 1 := by
    have h := CStarRing.norm_star_mul_self (x := P₀)
    rw [hPs, hP2] at h
    nlinarith [norm_nonneg P₀]
  rw [key]
  calc ‖(U * P₀ * star U - P₁) * (U * P₀)‖ ≤ ‖U * P₀ * star U - P₁‖ * ‖U * P₀‖ := norm_mul_le _ _
    _ ≤ ‖U * P₀ * star U - P₁‖ * 1 := by
        gcongr
        rw [CStarRing.norm_mem_unitary_mul _ hU]; exact hP1
    _ = ‖U * P₀ * star U - P₁‖ := mul_one _

/-- **Draft `iteratedDerivWithin_comp_flat` (lem:flat, chain rule).** If every derivative of order `≥ 1` of `J`
vanishes at `s₀`, so does every derivative of order `≥ 1` of `G ∘ J`, for `G` smooth on an open set containing
`J(D)`: `(G ∘ J)^{(n+1)} = (DG(J) J')^{(n)}`, and by Leibniz every term carries a derivative of `J` of order `≥ 1`. -/
theorem iteratedDerivWithin_comp_flat {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {G : F₁ → F₂} {J : ℝ → F₁} {D : Set ℝ} {O : Set F₁}
    (hD : UniqueDiffOn ℝ D) (hO : IsOpen O) (hG : ContDiffOn ℝ ∞ G O) (hJ : ContDiffOn ℝ ∞ J D)
    (hJO : MapsTo J D O) {s₀ : ℝ} (hs₀ : s₀ ∈ D)
    (hflat : ∀ m, 1 ≤ m → iteratedDerivWithin m J D s₀ = 0) :
    ∀ m, 1 ≤ m → iteratedDerivWithin m (G ∘ J) D s₀ = 0 := by
  intro m hm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hchain : EqOn (derivWithin (G ∘ J) D) (fun s ↦ fderiv ℝ G (J s) (derivWithin J D s)) D := by
    intro s hs
    have hGd : DifferentiableAt ℝ G (J s) :=
      (hG.differentiableOn (by simp)).differentiableAt (hO.mem_nhds (hJO hs))
    have h := fderivWithin_comp_derivWithin (t := univ) s hGd.differentiableWithinAt
      ((hJ.differentiableOn (by simp)) s hs) (mapsTo_univ _ _)
    rwa [fderivWithin_univ] at h
  rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hchain hs₀, ← norm_eq_zero,
    ← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
  refine le_antisymm ?_ (norm_nonneg _)
  have hf : ContDiffOn ℝ n (fun s ↦ fderiv ℝ G (J s)) D :=
    (hG.fderiv_of_isOpen hO (m := n) (by exact_mod_cast le_top)).comp
      (hJ.of_le (by exact_mod_cast le_top)) hJO
  have hg : ContDiffOn ℝ n (derivWithin J D) D := hJ.derivWithin hD (by exact_mod_cast le_top)
  refine (norm_iteratedFDerivWithin_clm_apply hf hg hD hs₀ le_rfl).trans (le_of_eq ?_)
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h0 : iteratedFDerivWithin ℝ (n - i) (derivWithin J D) D s₀ = 0 := by
    rw [← norm_eq_zero, norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, ← iteratedDerivWithin_succ',
      hflat _ (by omega), norm_zero]
  rw [h0, norm_zero, mul_zero]

/-- `iteratedDerivWithin` of the zero function. -/
theorem iteratedDerivWithin_zero_fun_flat {D : Set ℝ} (j : ℕ) (s : ℝ) :
    iteratedDerivWithin j (fun _ : ℝ ↦ (0 : 𝕄)) D s = 0 := by
  have h : ∀ j, (fun g : ℝ → 𝕄 ↦ derivWithin g D)^[j] (fun _ ↦ 0) = fun _ ↦ 0 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih]; funext x; simp
  rw [iteratedDerivWithin_eq_iterate, h]

/-- Iterated derivatives within `D` compose: `(f^{(k)})^{(m)} = f^{(m+k)}`. -/
theorem iteratedDerivWithin_iteratedDerivWithin_flat {D : Set ℝ} (f : ℝ → 𝕄) (k m : ℕ) :
    iteratedDerivWithin m (iteratedDerivWithin k f D) D = iteratedDerivWithin (m + k) f D := by
  have e : ∀ j (g : ℝ → 𝕄), iteratedDerivWithin j g D = (fun g : ℝ → 𝕄 ↦ derivWithin g D)^[j] g :=
    fun j g ↦ funext fun x ↦ iteratedDerivWithin_eq_iterate
  simp only [e, Function.iterate_add_apply]

/-- A continuous linear map commutes with iterated derivatives within `D`. -/
theorem iteratedDerivWithin_clm_comp_flat {D : Set ℝ} (hD : UniqueDiffOn ℝ D) {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] (g : F →L[ℝ] G)
    {f : ℝ → F} {x : ℝ} (hf : ContDiffWithinAt ℝ ∞ f D x) (hx : x ∈ D) (m : ℕ) :
    iteratedDerivWithin m (g ∘ f) D x = g (iteratedDerivWithin m f D x) := by
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
    g.iteratedFDerivWithin_comp_left hf hD hx (natCast_le_infty m)]
  rfl

/-- Non-aliased form of `PhiOn_flat_on`: the width hypothesis is replaced by invertibility of the cell average
`S(ad_{H(s)})` (`cellAvgL`) for every `s`; see `isUnit_cellAvgL_iff_nonAliased`. -/
theorem PhiOn_flat_on_of_isUnit {D : Set ℝ} (hD : UniqueDiffOn ℝ D) (H : ℝ → 𝕄)
    (hH : ∀ s ∈ D, (H s).IsHermitian) (hunit : ∀ s ∈ D, IsUnit (cellAvgL (H s)))
    (hsm : ContDiffOn ℝ ∞ H D) {s₀ : ℝ} (hs₀ : s₀ ∈ D)
    (hflat : ∀ m, 1 ≤ m → iteratedDerivWithin m H D s₀ = 0) :
    ∀ n m, iteratedDerivWithin m (PhiOn D H n) D s₀ = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  cases n with
  | zero =>
    intro m
    rw [show PhiOn D H 0 = fun _ ↦ 0 from funext (PhiOn_zero D H)]
    exact iteratedDerivWithin_zero_fun_flat m s₀
  | succ n =>
    have hΦt : ∀ l, ContDiffOn ℝ ∞ (truncPhiOn D H (n + 1) l) D := fun l ↦ by
      unfold truncPhiOn
      split_ifs
      · exact contDiffOn_PhiOn_of_isUnit hD H hunit hsm l
      · exact contDiffOn_const
    have hΦtflat : ∀ l j, iteratedDerivWithin j (truncPhiOn D H (n + 1) l) D s₀ = 0 := fun l j ↦ by
      unfold truncPhiOn
      split_ifs with h
      · exact ih l h j
      · exact iteratedDerivWithin_zero_fun_flat j s₀
    -- the cell coefficient vanishes at `s₀`
    have hv : ∀ j σ, vCoeffOn D H (truncPhiOn D H (n + 1)) (j + 1) s₀ σ = 0 := by
      intro j σ
      unfold vCoeffOn
      rw [hflat (j + 1) (by omega), smul_zero, zero_add]
      exact Finset.sum_eq_zero fun l _ ↦ by rw [hΦtflat l, smul_zero]
    have hu : ∀ j σ, uCoeffOn D H (truncPhiOn D H (n + 1)) (j + 1) s₀ σ = 0 := by
      intro j σ
      unfold uCoeffOn
      rw [hv]
      simp [conjH]
    have hc0 : cellCoeffOn D H (truncPhiOn D H (n + 1)) (n + 1) s₀ = 0 := by
      unfold cellCoeffOn
      rw [dysonOn_succ]
      simp [hu]
    -- the cell coefficient is flat at `s₀`: it is a smooth function of `(H, jet)`, and the jet is flat
    have hJ : ContDiffOn ℝ ∞ (fun s ↦ (H s, jetOn D H (truncPhiOn D H (n + 1)) (n + 2) s)) D :=
      hsm.prodMk (contDiffOn_jetOn hD hsm hΦt (n + 2))
    have hJflat : ∀ m, 1 ≤ m →
        iteratedDerivWithin m (fun s ↦ (H s, jetOn D H (truncPhiOn D H (n + 1)) (n + 2) s)) D s₀ = 0 := by
      intro m hm
      refine Prod.ext ?_ (funext fun l ↦ funext fun k ↦ ?_)
      · have h := iteratedDerivWithin_clm_comp_flat hD (ContinuousLinearMap.fst ℝ 𝕄 _) (hJ s₀ hs₀) hs₀ m
        change (ContinuousLinearMap.fst ℝ 𝕄 _) (iteratedDerivWithin m _ D s₀) = 0
        rw [← h]
        exact hflat m hm
      · have h := iteratedDerivWithin_clm_comp_flat hD
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) ↦ 𝕄) k).comp
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) ↦ Fin (n + 2) → 𝕄) l).comp
              (ContinuousLinearMap.snd ℝ 𝕄 _))) (hJ s₀ hs₀) hs₀ m
        change ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) ↦ 𝕄) k).comp
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) ↦ Fin (n + 2) → 𝕄) l).comp
              (ContinuousLinearMap.snd ℝ 𝕄 _))) (iteratedDerivWithin m _ D s₀) = 0
        rw [← h]
        change iteratedDerivWithin m (fun s ↦ jetOn D H (truncPhiOn D H (n + 1)) (n + 2) s l k) D s₀ = 0
        unfold jetOn
        by_cases hlk : (l : ℕ) + k < n + 2
        · simp only [hlk, if_true]
          rw [iteratedDerivWithin_iteratedDerivWithin_flat]
          by_cases hl : (l : ℕ) = 0
          · simp only [hl, if_true]; exact hflat _ (by omega)
          · simp only [hl, if_false]; exact hΦtflat _ _
        · simp only [hlk, if_false]
          exact iteratedDerivWithin_zero_fun_flat m s₀
    have h1 : ContDiff ℝ ∞ (fun x : 𝕄 × (Fin (n + 2) → Fin (n + 2) → 𝕄) ↦
        ((x, (1 / 2 : ℝ)) : (𝕄 × (Fin (n + 2) → Fin (n + 2) → 𝕄)) × ℝ)) :=
      contDiff_id.prodMk contDiff_const
    have hF := (contDiff_dysonG_param (fun m ↦ contDiff_genJet (d := d) (n + 2) m) (n + 1)).comp h1
    have hceq : cellCoeffOn D H (truncPhiOn D H (n + 1)) (n + 1) =
        ((fun p : (𝕄 × (Fin (n + 2) → Fin (n + 2) → 𝕄)) × ℝ ↦
          dysonG (fun m τ ↦ genJet (n + 2) m (p.1, τ)) (n + 1) p.2) ∘
          (fun x : 𝕄 × (Fin (n + 2) → Fin (n + 2) → 𝕄) ↦
            ((x, (1 / 2 : ℝ)) : (𝕄 × (Fin (n + 2) → Fin (n + 2) → 𝕄)) × ℝ))) ∘
          (fun s ↦ (H s, jetOn D H (truncPhiOn D H (n + 1)) (n + 2) s)) :=
      funext fun s ↦ dysonOn_eq_jet H (truncPhiOn D H (n + 1)) (by omega) s (1 / 2)
    have hcflat : ∀ j, iteratedDerivWithin j (cellCoeffOn D H (truncPhiOn D H (n + 1)) (n + 1)) D s₀ = 0 := by
      intro j
      rcases Nat.eq_zero_or_pos j with hj | hj
      · subst hj; rw [iteratedDerivWithin_zero]; exact hc0
      · rw [hceq]
        exact iteratedDerivWithin_comp_flat hD isOpen_univ hF.contDiffOn hJ (mapsTo_univ _ _) hs₀ hJflat j hj
    -- Leibniz: `Φ_{n+1} = -i · cellAvgInv(H) c`, and every term carries a derivative of `c`
    intro m
    have hfun : PhiOn D H (n + 1) =
        (-I : ℂ) • fun s ↦ cellAvgInv (H s) (cellCoeffOn D H (truncPhiOn D H (n + 1)) (n + 1) s) :=
      funext fun s ↦ PhiOn_succ D H n s
    rw [hfun, iteratedDerivWithin_const_smul_field]
    suffices h : iteratedDerivWithin m (fun s ↦ cellAvgInv (H s)
        (cellCoeffOn D H (truncPhiOn D H (n + 1)) (n + 1) s)) D s₀ = 0 by rw [h, smul_zero]
    have hf : ContDiffOn ℝ m (fun s ↦ cellAvgInv (H s)) D := fun s hs ↦
      (contDiffWithinAt_cellAvgInv_on hsm hs
        (hunit s hs)).of_le (natCast_le_infty m)
    have hg : ContDiffOn ℝ m (cellCoeffOn D H (truncPhiOn D H (n + 1)) (n + 1)) D :=
      (contDiffOn_cellCoeffOn hD hsm hΦt (n + 1)).of_le (natCast_le_infty m)
    rw [← norm_eq_zero, ← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
    refine le_antisymm ?_ (norm_nonneg _)
    refine (norm_iteratedFDerivWithin_clm_apply hf hg hD hs₀ le_rfl).trans
      (le_of_eq (Finset.sum_eq_zero fun i _ ↦ ?_))
    have h0 : iteratedFDerivWithin ℝ (m - i) (cellCoeffOn D H (truncPhiOn D H (n + 1)) (n + 1)) D s₀ = 0 := by
      rw [← norm_eq_zero, norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, hcflat, norm_zero]
    rw [h0, norm_zero, mul_zero]

/-- **Lemma `lem:flat`, on `D`.** If all derivatives of order `≥ 1` of `H` vanish at `s₀ ∈ D`, every correction
`Φₙ` is flat at `s₀`: all its derivatives of order `≥ 0` vanish there. -/
theorem PhiOn_flat_on {D : Set ℝ} (hD : UniqueDiffOn ℝ D) (H : ℝ → 𝕄)
    (hH : ∀ s ∈ D, (H s).IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ D) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hsm : ContDiffOn ℝ ∞ H D) {s₀ : ℝ} (hs₀ : s₀ ∈ D)
    (hflat : ∀ m, 1 ≤ m → iteratedDerivWithin m H D s₀ = 0) :
    ∀ n m, iteratedDerivWithin m (PhiOn D H n) D s₀ = 0 :=
  PhiOn_flat_on_of_isUnit (hD := hD) (H := H) (hH := hH) (hsm := hsm) (hs₀ := hs₀) (hflat := hflat)
    (hunit := fun s hs ↦ isUnit_cellAvgL_of_hermitian (hH s hs) hw (hwidth s hs))

/-- Non-aliased form of `PhiOn_flat`: the width hypothesis is replaced by invertibility of the cell average
`S(ad_{H(s)})` (`cellAvgL`) for every `s`; see `isUnit_cellAvgL_iff_nonAliased`. -/
theorem PhiOn_flat_of_isUnit (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s)))
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (hflat : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) s₀ = 0) :
    ∀ n m, iteratedDerivWithin m (PhiOn (Icc 0 1) H n) (Icc 0 1) s₀ = 0 :=
  PhiOn_flat_on_of_isUnit (uniqueDiffOn_Icc zero_lt_one) H hH hunit hsm hs₀ hflat

/-- **Draft `PhiOn_flat` (Lemma `lem:flat`).** If all derivatives of order `≥ 1` of `H` vanish at `s₀ ∈ [0, 1]`
(one-sided at the ends), every correction `Φₙ` is flat at `s₀`. -/
theorem PhiOn_flat (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (hflat : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) s₀ = 0) :
    ∀ n m, iteratedDerivWithin m (PhiOn (Icc 0 1) H n) (Icc 0 1) s₀ = 0 :=
  PhiOn_flat_of_isUnit (H := H) (hH := hH) (hsm := hsm) (hs₀ := hs₀) (hflat := hflat)
    (hunit := fun s hs ↦ isUnit_cellAvgL_of_hermitian (hH s hs) hw (hwidth s hs))

/-- Non-aliased form of `corrGen_flat`: the width hypothesis is replaced by invertibility of the cell average
`S(ad_{H(s)})` (`cellAvgL`) for every `s`; see `isUnit_cellAvgL_iff_nonAliased`. -/
theorem corrGen_flat_of_isUnit (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s)))
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (hflat : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) s₀ = 0) (K : ℕ) (ε : ℝ) :
    corrGen H (PhiOn (Icc 0 1) H) K ε s₀ = H s₀ ∧
      ∀ m, 1 ≤ m → iteratedDerivWithin m (corrGen H (PhiOn (Icc 0 1) H) K ε) (Icc 0 1) s₀ = 0 := by
  have hΦ := PhiOn_flat_of_isUnit H hH hunit hsm hs₀ hflat
  refine ⟨?_, fun m hm ↦ ?_⟩
  · unfold corrGen
    have h0 : ∀ n, PhiOn (Icc 0 1) H n s₀ = 0 := fun n ↦ by
      have h := hΦ n 0
      rwa [iteratedDerivWithin_zero] at h
    rw [Finset.sum_eq_zero fun n _ ↦ by rw [h0 n, smul_zero], add_zero]
  · rw [iteratedDerivWithin_corrGen (uniqueDiffOn_Icc zero_lt_one) H _ (hsm.of_le (natCast_le_infty m))
      (fun n ↦ (contDiffOn_PhiOn_of_isUnit (uniqueDiffOn_Icc zero_lt_one) H hunit hsm n).of_le
        (natCast_le_infty m)) K ε hs₀, hflat m hm, zero_add]
    exact Finset.sum_eq_zero fun n _ ↦ by rw [hΦ n m, smul_zero]

/-- **Draft `corrGen_flat`.** At a flat point the corrected Hamiltonian `H_K = corrGen H Φ K ε` equals `H` and is
flat, for every `ε`. -/
theorem corrGen_flat (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (hflat : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) s₀ = 0) (K : ℕ) (ε : ℝ) :
    corrGen H (PhiOn (Icc 0 1) H) K ε s₀ = H s₀ ∧
      ∀ m, 1 ≤ m → iteratedDerivWithin m (corrGen H (PhiOn (Icc 0 1) H) K ε) (Icc 0 1) s₀ = 0 :=
  corrGen_flat_of_isUnit (H := H) (hH := hH) (hsm := hsm) (hs₀ := hs₀) (hflat := hflat) (K := K) (ε := ε)
    (hunit := fun s hs ↦ isUnit_cellAvgL_of_hermitian (hH s hs) hw (hwidth s hs))

end RoundedClocksExt
