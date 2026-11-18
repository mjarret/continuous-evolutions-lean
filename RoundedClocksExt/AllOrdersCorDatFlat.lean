/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersCorDat
public import RoundedClocksExt.AllOrdersSwitchEvol
public import UnitaryProducts.PaperProof.WalkBandProjector
public import UnitaryProducts.Evolution.RoundedTransfer
public import UnitaryProducts.Paper.EvolutionAndFineSteps

/-!
# Corollary `dat` (item (10)): the flat end half cells and the slowed clock

Bricks of the proof of Corollary `cor:dat` (allorders.tex, Section 3) that live in `ℂ^d`:

* `spectralWindowProjector_false_eq_specProj`, `commute_spectralWindowProjector_evol`: the endpoint projectors of a
  Hermitian band ([RC] Def 2.5) are spectral projectors, so they commute with the phases `e^{-iuA}`;
* `end_factors_sub_one_le_flat`: when `H` is flat at the two ends, the end half cells of the corrected evolution are
  the half-step phases up to `O(T^{-K-1})` (Taylor + Duhamel, as in the proof of the corollary);
* `clampHalf`, `contDiffOn_comp_clampHalf`: slowing the clock at the two ends, `s ↦ X(min 1 (max 0 (2s − 1/2)))`, is
  `C^∞` with `m`-th derivative `2^m X^{(m)}(clampHalf s)` when `X` is flat at both ends;
* `evolution_clampHalf`: over time `2T` the slowed family ends at `e^{-iTX(1)/2} U(T) e^{-iTX(0)/2}`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff InnerProductSpace
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## Endpoint projectors of a Hermitian band -/

open Classical in
/-- The Hermitian band projector of [RC] Def 2.5 is the spectral projector on the eigenvalues in `]a, b[`. -/
theorem spectralWindowProjector_false_eq_specProj {A : 𝕄} (hA : A.IsHermitian) (a b : ℝ) :
    spectralWindowProjector false A a b =
      specProj hA {x : ℝ | (x : ℂ) ∈ spectralWindowSet false a b} := by
  unfold spectralWindowProjector specProj
  apply congrArg (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)).symm
  convert starProjection_eigenspaces_eq_proj hA.eigenvectorBasis hA.eigenvalues (fun x : ℝ ↦ (x : ℂ))
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) A) (spectralWindowSet false a b)
    (isDiag_eigenvectorBasis hA)

/-- The band projector of a Hermitian matrix is an orthogonal projection. -/
theorem isStarProjection_spectralWindowProjector_false {A : 𝕄} (hA : A.IsHermitian) (a b : ℝ) :
    IsStarProjection (spectralWindowProjector false A a b) := by
  classical
  rw [spectralWindowProjector_false_eq_specProj hA]
  exact isStarProjection_specProj hA _

/-- The band projector of `A` commutes with every phase `e^{-iuA}`. -/
theorem commute_spectralWindowProjector_evol {A : 𝕄} (hA : A.IsHermitian) (a b u : ℝ) :
    Commute (spectralWindowProjector false A a b) (evol A u) := by
  classical
  rw [spectralWindowProjector_false_eq_specProj hA]
  exact commute_evol_right (commute_specProj hA _) u

/-! ## The end half cells when `H` is flat at the ends -/

/-- `end_factors_sub_one_le_flat_of_isUnit` with the constant explicit: a bound `Mk` on the `(K+1)`-st derivative
of `H_K` over `[0, 1]`, uniform in `ε ∈ [0, 1]`. -/
theorem end_factors_sub_one_le_flat_of_bound (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s)))
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0) (K : ℕ)
    {Mk : ℝ} (hMk : ∀ ε ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (K + 1) (corrGen H (PhiOn (Icc 0 1) H) K ε) (Icc 0 1) s‖ ≤ Mk) :
    ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄,
      IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T →
      ‖star (U (1 / 2)) * evol (H 0) (1 / 2) - 1‖ ≤ Mk / (T : ℝ) ^ (K + 1) ∧
      ‖evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T)) - 1‖ ≤ Mk / (T : ℝ) ^ (K + 1) := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hΦsm := contDiffOn_PhiOn_of_isUnit hD H hunit hsm
  have hgsm : ∀ ε : ℝ, ContDiffOn ℝ ∞ (corrGen H (PhiOn (Icc 0 1) H) K ε) (Icc 0 1) := by
    intro ε
    unfold corrGen
    exact hsm.add (ContDiffOn.sum fun n _ ↦ (hΦsm n).const_smul _)
  have hMk0 : 0 ≤ Mk := (norm_nonneg _).trans (hMk 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩)
  -- Taylor at a flat point: `‖K̃_K(s) - H(s₀)‖ ≤ Mk |s - s₀|^{K+1}`
  have htay : ∀ ε ∈ Icc (0 : ℝ) 1, ∀ s₀ ∈ Icc (0 : ℝ) 1,
      (∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) s₀ = 0) → ∀ s ∈ Icc (0 : ℝ) 1,
      ‖corrGen H (PhiOn (Icc 0 1) H) K ε s - H s₀‖ ≤ Mk * |s - s₀| ^ (K + 1) := by
    intro ε hε s₀ hs₀ hfl s hs
    obtain ⟨h0, hm⟩ := corrGen_flat_of_isUnit H hH hunit hsm hs₀ hfl K ε
    have h := norm_taylor_remainder_within_le_finite_I (lo := 0) (hi := 1) zero_lt_one K
      ((hgsm ε).of_le (natCast_le_infty _)) (fun y hy ↦ hMk ε hε y hy) s₀ hs₀ s hs
    rwa [Finset.sum_range_succ', Finset.sum_eq_zero (fun k _ ↦ by rw [hm (k + 1) (by omega), smul_zero]),
      zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, iteratedDerivWithin_zero,
      h0] at h
  intro T hT U hU
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hε : 1 / (T : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hTpos).mpr hT1⟩
  set G : ℝ → 𝕄 := fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T) with hGdef
  have hmaps : MapsTo (fun t : ℝ ↦ t / T) (Icc 0 T) (Icc 0 1) := fun t ht ↦
    ⟨div_nonneg ht.1 hTpos.le, (div_le_one hTpos).mpr ht.2⟩
  have hGc : ContinuousOn G (Icc 0 T) :=
    (continuousOn_corrGen hsm hΦsm K _).comp (continuous_id.div_const _).continuousOn hmaps
  -- the Duhamel bound on a half cell `[a, a + 1/2]` next to a flat end `s₀`
  have hhalf : ∀ (a : ℝ) (s₀ : ℝ), 0 ≤ a → a + 1 / 2 ≤ T → s₀ ∈ Icc (0 : ℝ) 1 →
      (∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) s₀ = 0) →
      (∀ t ∈ Icc a (a + 1 / 2), |t / T - s₀| ≤ 1 / (2 * T)) →
      ‖U (a + 1 / 2) * star (U a) - evol (H s₀) (1 / 2)‖ ≤ Mk / T ^ (K + 1) := by
    intro a s₀ ha haT hs₀ hfl hclose
    have hV : IsEvolution G (fun t ↦ U t * star (U a)) a (a + 1 / 2) :=
      IsEvolution.restart hU ha (by linarith) haT
    have hW : IsEvolution (fun _ ↦ H s₀) (fun t ↦ evol (H s₀) (t - a)) a (a + 1 / 2) :=
      isEvolution_evol_sub (hH s₀ hs₀) a (a + 1 / 2)
    have hsub : Icc a (a + 1 / 2) ⊆ Icc 0 T := Icc_subset_Icc ha haT
    have hdu := UnitaryProducts.Paper.duhamel (by linarith : a ≤ a + 1 / 2)
      (UnitaryProducts.Prose.regulated_of_continuousOn (hGc.mono hsub))
      (UnitaryProducts.Prose.regulated_of_continuousOn (continuousOn_const (c := H s₀))) hV hW
    simp only [add_sub_cancel_left] at hdu
    refine hdu.trans ?_
    have hpt : ∀ t ∈ Icc a (a + 1 / 2), ‖G t - H s₀‖ ≤ Mk * (1 / (2 * T)) ^ (K + 1) := by
      intro t ht
      refine (htay _ hε s₀ hs₀ hfl (t / T) (hmaps (hsub ht))).trans ?_
      gcongr
      exact hclose t ht
    have hint : (∫ t in a..a + 1 / 2, ‖G t - H s₀‖) ≤ Mk * (1 / (2 * T)) ^ (K + 1) * |a + 1 / 2 - a| := by
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
      rw [uIoc_of_le (by linarith)] at ht
      rw [norm_norm]
      exact hpt t ⟨ht.1.le, ht.2⟩
    refine hint.trans ?_
    rw [show a + 1 / 2 - a = (1 / 2 : ℝ) by ring, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h2 : (1 / (2 * (T : ℝ))) ^ (K + 1) ≤ (1 / (T : ℝ)) ^ (K + 1) := by
      gcongr
      linarith
    calc Mk * (1 / (2 * T)) ^ (K + 1) * (1 / 2) ≤ Mk * (1 / (T : ℝ)) ^ (K + 1) * 1 := by
          gcongr
          norm_num
      _ = Mk / T ^ (K + 1) := by rw [mul_one, _root_.one_div_pow, mul_one_div]
  constructor
  · -- `F₀`
    have hU0 : U 0 = 1 := hU.2.1
    have h := hhalf 0 0 le_rfl (by linarith) ⟨le_rfl, zero_le_one⟩ hflat0 (fun t ht ↦ by
      rw [sub_zero, abs_of_nonneg (div_nonneg ht.1 hTpos.le)]
      rw [div_le_div_iff₀ hTpos (by positivity)]
      have := mul_le_mul_of_nonneg_right ht.2 hTpos.le
      linarith)
    rw [hU0, star_one, mul_one, zero_add] at h
    have hUhalf : star (U (1 / 2)) * U (1 / 2) = 1 := hU.2.2.1 _ ⟨by norm_num, by linarith⟩
    have hF0 : star (U (1 / 2)) * evol (H 0) (1 / 2) - 1 =
        star (U (1 / 2)) * (evol (H 0) (1 / 2) - U (1 / 2)) := by
      rw [mul_sub, hUhalf]
    rw [hF0]
    calc ‖star (U (1 / 2)) * (evol (H 0) (1 / 2) - U (1 / 2))‖
        ≤ ‖star (U (1 / 2))‖ * ‖evol (H 0) (1 / 2) - U (1 / 2)‖ := norm_mul_le _ _
      _ ≤ 1 * ‖evol (H 0) (1 / 2) - U (1 / 2)‖ := by
          gcongr
          exact norm_le_one_of_star_mul_self (by rw [star_star]; exact mul_eq_one_comm.mp hUhalf)
      _ ≤ Mk / T ^ (K + 1) := by rw [one_mul, norm_sub_rev]; exact h
  · -- `F₁`
    have h := hhalf ((T : ℝ) - 1 / 2) 1 (by linarith) (by linarith) ⟨zero_le_one, le_rfl⟩ hflat1
      (fun t ht ↦ by
        rw [abs_sub_comm,
          abs_of_nonneg (by rw [sub_nonneg, div_le_one hTpos]; linarith [ht.2])]
        rw [show (1 : ℝ) - t / T = (T - t) / T by field_simp, div_le_div_iff₀ hTpos (by positivity)]
        have := mul_le_mul_of_nonneg_right (show (T : ℝ) - t ≤ 1 / 2 by linarith [ht.1]) hTpos.le
        linarith)
    rw [show (T : ℝ) - 1 / 2 + 1 / 2 = T by ring] at h
    set Z : 𝕄 := U T * star (U ((T : ℝ) - 1 / 2)) with hZ
    have hZZ : star Z * Z = 1 :=
      (IsEvolution.restart hU (a := (T : ℝ) - 1 / 2) (b := T) (by linarith) (by linarith)
        le_rfl).2.2.1 T
        ⟨by linarith, le_rfl⟩
    have hZZ' : Z * star Z = 1 := mul_eq_one_comm.mp hZZ
    have hstarZ : U ((T : ℝ) - 1 / 2) * star (U T) = star Z := by rw [hZ, StarMul.star_mul, star_star]
    have hF1 : evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T)) - 1 =
        (evol (H 1) (1 / 2) - Z) * star Z := by
      rw [hstarZ, sub_mul, hZZ']
    rw [hF1]
    calc ‖(evol (H 1) (1 / 2) - Z) * star Z‖ ≤ ‖evol (H 1) (1 / 2) - Z‖ * ‖star Z‖ := norm_mul_le _ _
      _ ≤ ‖evol (H 1) (1 / 2) - Z‖ * 1 := by
          gcongr
          exact norm_le_one_of_star_mul_self (by rw [star_star]; exact hZZ')
      _ ≤ Mk / T ^ (K + 1) := by rw [mul_one, norm_sub_rev]; exact h

/-- Non-aliased form of `end_factors_sub_one_le_flat`: the width hypothesis is replaced by invertibility of the cell average
`S(ad_{H(s)})` (`cellAvgL`) for every `s`; see `isUnit_cellAvgL_iff_nonAliased`. -/
theorem end_factors_sub_one_le_flat_of_isUnit (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s)))
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄,
      IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T →
      ‖star (U (1 / 2)) * evol (H 0) (1 / 2) - 1‖ ≤ C / (T : ℝ) ^ (K + 1) ∧
      ‖evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T)) - 1‖ ≤ C / (T : ℝ) ^ (K + 1) := by
  obtain ⟨Mk, hMk0, hMk⟩ := corrGen_iteratedDerivWithin_bound_of_isUnit H hH hunit hsm K (K + 1)
  exact ⟨Mk, hMk0, end_factors_sub_one_le_flat_of_bound H hH hunit hsm hflat0 hflat1 K hMk⟩

/-- **The end half cells, flat case** (proof of Corollary `cor:dat`): if every derivative of order `≥ 1` of `H`
vanishes at `0` and at `1`, the end factors `F₀ = Ũ_K(1/2)⋆ e^{-iH(0)/2}` and
`F₁ = e^{-iH(1)/2} Ũ_K(T - 1/2) Ũ_K(T)⋆` of Theorem `all` are `1 + O(T^{-K-1})`, uniformly in `T ≥ 2` and in the
evolution `Ũ_K` of `t ↦ K̃_K(t/T)` (Taylor's formula at the flat end + Duhamel's bound [RC, (2.3)]). -/
theorem end_factors_sub_one_le_flat (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) {w : ℝ}
    (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q, |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄,
      IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T →
      ‖star (U (1 / 2)) * evol (H 0) (1 / 2) - 1‖ ≤ C / (T : ℝ) ^ (K + 1) ∧
      ‖evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T)) - 1‖ ≤ C / (T : ℝ) ^ (K + 1) :=
  end_factors_sub_one_le_flat_of_isUnit (H := H) (hH := hH) (hsm := hsm) (hflat0 := hflat0) (hflat1 := hflat1) (K := K)
    (hunit := fun s hs ↦ isUnit_cellAvgL_of_hermitian (hH s hs) hw (hwidth s hs))

/-! ## A chain of derivatives gives `C^∞` -/

/-- If each `g (m+1)` is the derivative within `D` of `g m`, all the `g m` are `C^∞` on `D`, and the iterated
derivatives of `g 0` within `D` are the `g m`. -/
theorem contDiffOn_of_hasDerivWithinAt_seq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set ℝ}
    (hD : UniqueDiffOn ℝ D) (g : ℕ → ℝ → E)
    (hg : ∀ m, ∀ s ∈ D, HasDerivWithinAt (g m) (g (m + 1) s) D s) :
    (∀ m, ContDiffOn ℝ ∞ (g m) D) ∧ ∀ m, EqOn (iteratedDerivWithin m (g 0) D) (g m) D := by
  have hder : ∀ m, EqOn (derivWithin (g m) D) (g (m + 1)) D :=
    fun m s hs ↦ (hg m s hs).derivWithin (hD s hs)
  have hn : ∀ n : ℕ, ∀ m, ContDiffOn ℝ n (g m) D := by
    intro n
    induction n with
    | zero =>
      intro m
      rw [Nat.cast_zero, contDiffOn_zero]
      exact fun s hs ↦ (hg m s hs).continuousWithinAt
    | succ n ih =>
      intro m
      rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hD]
      refine ⟨fun s hs ↦ (hg m s hs).differentiableWithinAt, by simp, ?_⟩
      exact (ih (m + 1)).congr (hder m)
  refine ⟨fun m ↦ contDiffOn_infty.mpr fun n ↦ hn n m, fun m ↦ ?_⟩
  induction m with
  | zero => intro s _; simp
  | succ m ih =>
    intro s hs
    rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih hs)]
    exact hder m hs

/-! ## Slowing the clock at the two ends -/

/-- `s ↦ min 1 (max 0 (2s − 1/2))`: `0` on `[0, 1/4]`, `2s − 1/2` on `[1/4, 3/4]`, `1` on `[3/4, 1]`. -/
def clampHalf (s : ℝ) : ℝ := min 1 (max 0 (2 * s - 1 / 2))

theorem clampHalf_mem (s : ℝ) : clampHalf s ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem clampHalf_of_le {s : ℝ} (hs : s ≤ 1 / 4) : clampHalf s = 0 := by
  unfold clampHalf
  rw [max_eq_left (by linarith), min_eq_right zero_le_one]

theorem clampHalf_of_ge {s : ℝ} (hs : 3 / 4 ≤ s) : clampHalf s = 1 := by
  unfold clampHalf
  rw [max_eq_right (by linarith), min_eq_left (by linarith)]

theorem clampHalf_of_mem {s : ℝ} (hs : s ∈ Icc (1 / 4 : ℝ) (3 / 4)) : clampHalf s = 2 * s - 1 / 2 := by
  unfold clampHalf
  rw [max_eq_right (by linarith [hs.1]), min_eq_right (by linarith [hs.2])]

theorem continuous_clampHalf : Continuous clampHalf :=
  continuous_const.min (continuous_const.max ((continuous_const.mul continuous_id).sub continuous_const))

/-- **Slowing the clock** (proof of Corollary `cor:dat`): if `X` is `C^∞` on `[0, 1]` and all its derivatives of
order `≥ 1` vanish at `0` and at `1`, then `s ↦ X(clampHalf s)` is `C^∞` on `[0, 1]`, with `m`-th derivative
`2^m X^{(m)}(clampHalf s)` (equal to `0` off `[1/4, 3/4]` when `m ≥ 1`). -/
theorem contDiffOn_comp_clampHalf (X : ℝ → 𝕄) (hsm : ContDiffOn ℝ ∞ X (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m X (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m X (Icc 0 1) 1 = 0) :
    ContDiffOn ℝ ∞ (fun s ↦ X (clampHalf s)) (Icc 0 1) ∧
      ∀ m, ∀ s ∈ Icc (0 : ℝ) 1, iteratedDerivWithin m (fun s ↦ X (clampHalf s)) (Icc 0 1) s =
        (2 : ℝ) ^ m • iteratedDerivWithin m X (Icc 0 1) (clampHalf s) := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  set f : ℕ → ℝ → 𝕄 := fun m ↦ iteratedDerivWithin m X (Icc 0 1) with hfdef
  have hf : ∀ m, ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (f m) (f (m + 1) x) (Icc 0 1) x := by
    intro m x hx
    have h := ((hsm.of_le (natCast_le_infty (m + 1))).differentiableOn_iteratedDerivWithin (m := m)
      (by exact_mod_cast (show m < m + 1 by omega)) hD x hx).hasDerivWithinAt
    rwa [← iteratedDerivWithin_succ] at h
  set g : ℕ → ℝ → 𝕄 := fun m s ↦ (2 : ℝ) ^ m • f m (clampHalf s) with hgdef
  have hg0 : g 0 = fun s ↦ X (clampHalf s) := by
    funext s
    simp [hgdef, hfdef]
  -- the three pieces
  have hA : ∀ m, ∀ s, s ≤ 1 / 4 → HasDerivWithinAt (g m) (g (m + 1) s) (Iic (1 / 4)) s := by
    intro m s hs
    have hv : g (m + 1) s = 0 := by
      simp only [hgdef, clampHalf_of_le hs, hfdef, hflat0 (m + 1) (by omega), smul_zero]
    rw [hv]
    refine (hasDerivWithinAt_const s (Iic (1 / 4)) ((2 : ℝ) ^ m • f m 0)).congr (fun x hx ↦ ?_) ?_
    · simp only [hgdef, clampHalf_of_le (mem_Iic.mp hx)]
    · simp only [hgdef, clampHalf_of_le hs]
  have hC : ∀ m, ∀ s, 3 / 4 ≤ s → HasDerivWithinAt (g m) (g (m + 1) s) (Ici (3 / 4)) s := by
    intro m s hs
    have hv : g (m + 1) s = 0 := by
      simp only [hgdef, clampHalf_of_ge hs, hfdef, hflat1 (m + 1) (by omega), smul_zero]
    rw [hv]
    refine (hasDerivWithinAt_const s (Ici (3 / 4)) ((2 : ℝ) ^ m • f m 1)).congr (fun x hx ↦ ?_) ?_
    · simp only [hgdef, clampHalf_of_ge (mem_Ici.mp hx)]
    · simp only [hgdef, clampHalf_of_ge hs]
  have hB : ∀ m, ∀ s ∈ Icc (1 / 4 : ℝ) (3 / 4),
      HasDerivWithinAt (g m) (g (m + 1) s) (Icc (1 / 4) (3 / 4)) s := by
    intro m s hs
    have hl : HasDerivWithinAt (fun x : ℝ ↦ 2 * x - 1 / 2) 2 (Icc (1 / 4) (3 / 4)) s := by
      simpa using ((hasDerivAt_id s).const_mul (2 : ℝ)).sub_const (1 / 2 : ℝ) |>.hasDerivWithinAt
    have hmaps : MapsTo (fun x : ℝ ↦ 2 * x - 1 / 2) (Icc (1 / 4) (3 / 4)) (Icc 0 1) := fun x hx ↦
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hc := (hf m (2 * s - 1 / 2) (hmaps hs)).scomp s hl hmaps
    have hc' := hc.const_smul ((2 : ℝ) ^ m)
    refine hc'.congr_of_mem (fun x hx ↦ ?_) hs |>.congr_deriv ?_
    · simp only [hgdef, Function.comp_apply, Pi.smul_apply, clampHalf_of_mem hx]
    · simp only [hgdef, clampHalf_of_mem hs, pow_succ, smul_smul]
  have hg : ∀ m, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (g m) (g (m + 1) s) (Icc 0 1) s := by
    intro m s _
    suffices h : HasDerivAt (g m) (g (m + 1) s) s from h.hasDerivWithinAt
    rcases lt_trichotomy s (1 / 4) with h1 | h1 | h1
    · exact (hA m s h1.le).hasDerivAt (Iic_mem_nhds h1)
    · subst h1
      have h := (hA m (1 / 4) le_rfl).union (hB m (1 / 4) ⟨le_rfl, by norm_num⟩)
      refine h.hasDerivAt (mem_of_superset (Iio_mem_nhds (by norm_num : (1 / 4 : ℝ) < 3 / 4))
        fun x hx ↦ ?_)
      rcases le_total x (1 / 4) with hx' | hx'
      · exact Or.inl hx'
      · exact Or.inr ⟨hx', (mem_Iio.mp hx).le⟩
    rcases lt_trichotomy s (3 / 4) with h2 | h2 | h2
    · exact (hB m s ⟨h1.le, h2.le⟩).hasDerivAt (Icc_mem_nhds h1 h2)
    · subst h2
      have h := (hB m (3 / 4) ⟨by norm_num, le_rfl⟩).union (hC m (3 / 4) le_rfl)
      refine h.hasDerivAt (mem_of_superset (Ioi_mem_nhds (by norm_num : (1 / 4 : ℝ) < 3 / 4))
        fun x hx ↦ ?_)
      rcases le_total x (3 / 4) with hx' | hx'
      · exact Or.inl ⟨(mem_Ioi.mp hx).le, hx'⟩
      · exact Or.inr hx'
    · exact (hC m s h2.le).hasDerivAt (Ici_mem_nhds h2)
  obtain ⟨hsmooth, hiter⟩ := contDiffOn_of_hasDerivWithinAt_seq hD g hg
  have hs0 := hsmooth 0
  rw [hg0] at hs0
  refine ⟨hs0, fun m s hs ↦ ?_⟩
  have h := hiter m hs
  rw [hg0] at h
  exact h

/-! ## The evolution of the slowed family -/

/-- Two evolutions of the same continuous Hermitian generator on `[0, L]` agree at `L` ([RC] §2, cited). -/
theorem isEvolution_end_eq {G V W : ℝ → 𝕄} {L : ℝ} (hL : 0 < L) (hG : ∀ t ∈ Icc 0 L, (G t).IsHermitian)
    (hGc : ContinuousOn G (Icc 0 L)) (hV : IsEvolution G V 0 L) (hW : IsEvolution G W 0 L) : V L = W L := by
  obtain ⟨U₀, -, huniq⟩ := exists_unique_evolution G L hL hG
    (UnitaryProducts.Prose.regulated_of_continuousOn hGc)
  have hLm : L ∈ Icc (0 : ℝ) L := ⟨hL.le, le_rfl⟩
  rw [huniq V hV hLm, huniq W hW hLm]

/-- **The slowed clock** (proof of Corollary `cor:dat`): over time `2T`, the evolution of
`t ↦ X(clampHalf(t/(2T)))` is `e^{-iX(0)t}` on `[0, T/2]`, then the evolution of `X((t − T/2)/T)`, then
`e^{-iX(1)(t − 3T/2)}`, so it ends at `e^{-iTX(1)/2} U(T) e^{-iTX(0)/2}`. -/
theorem evolution_clampHalf (X : ℝ → 𝕄) (hX : ∀ s ∈ Icc (0 : ℝ) 1, (X s).IsHermitian)
    (hXc : ContinuousOn X (Icc 0 1)) {T : ℝ} (hT : 0 < T) {U Ur : ℝ → 𝕄}
    (hU : IsEvolution (fun t ↦ X (t / T)) U 0 T)
    (hUr : IsEvolution (fun t ↦ X (clampHalf (t / (2 * T)))) Ur 0 (2 * T)) :
    Ur (2 * T) = evol (X 1) (T / 2) * U T * evol (X 0) (T / 2) := by
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hmapsT : MapsTo (fun t : ℝ ↦ t / T) (Icc 0 T) (Icc 0 1) := fun t ht ↦
    ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩
  have hUs := IsEvolution.mul_star hUr
  have hUu : ∀ t ∈ Icc (0 : ℝ) (2 * T), star (Ur t) * Ur t = 1 := hUr.2.2.1
  -- piece 1: `[0, T/2]`
  have h1 := isEvolution_shift (G' := fun _ ↦ X 0) hUr le_rfl (by linarith : (0 : ℝ) ≤ T / 2)
    (by linarith) (fun t ht ↦ by
      show X 0 = X (clampHalf (t / (2 * T)))
      rw [clampHalf_of_le (by rw [div_le_iff₀ (by positivity)]; linarith [ht.2])])
  have e1 := isEvolution_end_eq (by linarith) (fun _ _ ↦ hX 0 h0I) continuousOn_const h1
    (isEvolution_evol_sub (hX 0 h0I) 0 (T / 2 - 0))
  simp only [zero_add, sub_zero, hUr.2.1, star_one, mul_one] at e1
  -- piece 2: `[T/2, 3T/2]`
  have h2 := isEvolution_shift (G' := fun t ↦ X ((t - T / 2) / T)) hUr (by linarith : (0 : ℝ) ≤ T / 2)
    (by linarith : T / 2 ≤ 3 * T / 2) (by linarith) (fun t ht ↦ by
      show X ((t - T / 2) / T) = X (clampHalf (t / (2 * T)))
      have hm : t / (2 * T) ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
        constructor
        · rw [le_div_iff₀ (by positivity)]; linarith [ht.1]
        · rw [div_le_iff₀ (by positivity)]; linarith [ht.2]
      rw [clampHalf_of_mem hm]
      congr 1
      field_simp)
  have hgen2 : (fun t ↦ (fun t ↦ X ((t - T / 2) / T)) (T / 2 + t)) = fun t ↦ X (t / T) := by
    funext t
    simp only [add_sub_cancel_left]
  rw [hgen2, show 3 * T / 2 - T / 2 = T by ring] at h2
  have e2 := isEvolution_end_eq hT (fun t ht ↦ hX _ (hmapsT ht)) (hXc.comp
    (continuous_id.div_const _).continuousOn hmapsT) h2 hU
  rw [show T / 2 + T = 3 * T / 2 by ring] at e2
  -- piece 3: `[3T/2, 2T]`
  have h3 := isEvolution_shift (G' := fun _ ↦ X 1) hUr (by linarith : (0 : ℝ) ≤ 3 * T / 2)
    (by linarith : 3 * T / 2 ≤ 2 * T) le_rfl (fun t ht ↦ by
      show X 1 = X (clampHalf (t / (2 * T)))
      rw [clampHalf_of_ge (by rw [le_div_iff₀ (by positivity)]; linarith [ht.1])])
  rw [show 2 * T - 3 * T / 2 = T / 2 by ring] at h3
  have e3 := isEvolution_end_eq (by linarith) (fun _ _ ↦ hX 1 h1I) continuousOn_const h3
    (isEvolution_evol_sub (hX 1 h1I) 0 (T / 2))
  rw [show 3 * T / 2 + T / 2 = 2 * T by ring, sub_zero] at e3
  -- assemble
  have hu3 : star (Ur (3 * T / 2)) * Ur (3 * T / 2) = 1 := hUu _ ⟨by linarith, by linarith⟩
  have hu1 : star (Ur (T / 2)) * Ur (T / 2) = 1 := hUu _ ⟨by linarith, by linarith⟩
  calc Ur (2 * T) = (Ur (2 * T) * star (Ur (3 * T / 2))) * Ur (3 * T / 2) := by
        rw [mul_assoc, hu3, mul_one]
    _ = evol (X 1) (T / 2) * ((Ur (3 * T / 2) * star (Ur (T / 2))) * Ur (T / 2)) := by
        rw [e3, mul_assoc (Ur _), hu1, mul_one]
    _ = evol (X 1) (T / 2) * U T * evol (X 0) (T / 2) := by
        rw [e2, e1, mul_assoc]

end RoundedClocksExt
