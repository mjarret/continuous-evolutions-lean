/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Preliminaries

/-!
# The sinc series and the non-aliasing condition
-/

@[expose] public noncomputable section

open Complex Set MeasureTheory
open scoped Nat Topology ContDiff

namespace ContinuousEvolutions
open scoped ComplexStarModule Exponential

/-- The integrated exponential coefficient of order n on the centered unit. -/
def avgCoeff (n : ℕ) : ℂ :=
  ∫ τ in (-1 / 2 : ℝ)..(1 / 2), ((τ * I : ℂ) ^ n / (n.factorial : ℂ))

section AverageSeries
variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

/-- Integrating the exponential series term by term. -/
theorem hasSum_expIntegral (a : B) : HasSum (fun n ↦ avgCoeff n • a ^ n) (expIntegral a) := by
  have key := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := (-1 / 2 : ℝ)) (b := 1 / 2)
    (F := fun (n : ℕ) (τ : ℝ) ↦ ((τ * I : ℂ) ^ n / (n ! : ℂ)) • a ^ n)
    (f := fun τ : ℝ ↦ NormedSpace.exp ((τ * I : ℂ) • a))
    (fun n _ ↦ ‖(n ! : ℂ)⁻¹ • a ^ n‖)
    (fun n ↦ Continuous.aestronglyMeasurable (by fun_prop))
    (fun n ↦ Filter.Eventually.of_forall fun τ hτ ↦ ?_)
    (Filter.Eventually.of_forall fun _ _ ↦ NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) a)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun τ _ ↦ ?_)
  · simpa only [avgCoeff, intervalIntegral.integral_smul_const] using key
  · rw [uIoc_of_le (by norm_num)] at hτ
    have ht : |τ| ≤ 1 := abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    dsimp only
    rw [div_eq_mul_inv, mul_smul, norm_smul, norm_pow, norm_mul, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) ht)
  · simpa only [smul_pow, smul_smul, div_eq_inv_mul] using
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((τ * I : ℂ) • a)

/-- The integral of the Taylor monomial on the centered unit. -/
def moment (j : ℕ) : ℝ :=
  if Even j then 1 / (2 ^ j * (j + 1).factorial : ℝ) else 0

/-- The zeroth moment is one. -/
theorem moment_zero : moment 0 = 1 := by norm_num [moment]

/-- The odd moments vanish and the even moments have the factorial weight. -/
theorem moment_integral (j : ℕ) :
    (∫ t in (-1 / 2 : ℝ)..(1 / 2), t ^ j / j.factorial) = moment j := by
  rw [intervalIntegral.integral_div, integral_pow, neg_div, pow_succ, pow_succ, moment]
  rcases Nat.even_or_odd j with h | h
  · rw [h.neg_pow, if_pos h, Nat.factorial_succ]
    rw [div_pow, one_pow]
    push_cast
    field_simp
    ring
  rw [h.neg_pow, if_neg (Nat.not_even_iff_odd.mpr h)]
  ring

/-- Each integrated exponential coefficient is the corresponding moment times iⁿ. -/
theorem avgCoeff_eq (j : ℕ) : avgCoeff j = (moment j : ℂ) * I ^ j := by
  rw [avgCoeff, ← moment_integral, ← intervalIntegral.integral_ofReal,
    ← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro t _
  push_cast
  ring

omit [CompleteSpace B] in
/-- Only the even powers survive, giving the series for sinc at half the argument. -/
theorem tsum_avgCoeff_eq_sinc (X : B) :
    ∑' n, avgCoeff n • X ^ n = sinc ((2 : ℂ)⁻¹ • X) := by
  have even : Function.support (fun n ↦ avgCoeff n • X ^ n) ⊆ Set.range (fun k ↦ 2 * k) := by
    intro n hn
    by_contra h
    have odd : ¬Even n := fun e ↦ h ((even_iff_exists_two_mul.mp e).imp fun _ he ↦ he.symm)
    exact hn (by simp [avgCoeff_eq, moment, odd])
  rw [← (mul_right_injective₀ (two_ne_zero : (2 : ℕ) ≠ 0)).tsum_eq even, sinc]
  refine tsum_congr fun k ↦ ?_
  simp only [avgCoeff_eq, moment, if_pos (even_two_mul k), pow_mul I, I_sq,
    smul_pow, smul_smul]
  push_cast
  rw [one_div, mul_inv, inv_pow, div_eq_mul_inv]
  congr 1
  ring

/-- **Equation (3.12)**. The integral of the exponential on the centered unit
is the sinc of half the operator. -/
theorem integral_exp_eq_sinc {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] (X : B) :
    (∫ τ in (-1 / 2 : ℝ)..(1 / 2), NormedSpace.exp ((τ * I : ℂ) • X)) =
      sinc ((2 : ℂ)⁻¹ • X) := by
  calc
    _ = ∑' n, avgCoeff n • X ^ n := (hasSum_expIntegral X).tsum_eq.symm
    _ = sinc ((2 : ℂ)⁻¹ • X) := tsum_avgCoeff_eq_sinc X

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- **Equation (3.12)** for the adjoint map of H. -/
theorem integral_exp_adjointMap (H : A) :
    (∫ τ in (-1 / 2 : ℝ)..(1 / 2), NormedSpace.exp ((τ * I : ℂ) • adjointMap H)) = sincAd H :=
  integral_exp_eq_sinc _

/-- The operator sinc(ad H/2) is the integral of the exponential of the adjoint map. -/
theorem sincAd_eq_integral (H : A) : sincAd H = expIntegral (adjointMap H) :=
  (integral_exp_adjointMap H).symm

/-- The scalar integral equals sinc at half the frequency. -/
theorem expIntegral_real (x : ℝ) : expIntegral (x : ℂ) = (Real.sinc (x / 2) : ℂ) := by
  have h := integral_charFun_Icc (μ := Measure.dirac x) (by norm_num : (0 : ℝ) < 1/2)
  norm_num [charFun_dirac] at h
  rw [show (1/2 : ℝ)*x = x/2 by ring, ← neg_div] at h
  refine (intervalIntegral.integral_congr (fun t _ ↦ ?_)).trans h
  change NormedSpace.exp ((t * I : ℂ) • (x : ℂ)) = _
  rw [← Complex.exp_eq_exp_ℂ, smul_eq_mul]
  congr 1
  ring

/-- The adjoint exponential gives the change of frame. -/
theorem exp_adjointMap_eq_conjH (F X : A) (t : ℝ) :
    NormedSpace.exp ((t * I : ℂ) • adjointMap F) X = conjH F X t := by
  rw [exp_smul_adjointMap_apply, conjH, evol, evol, ← Complex.coe_smul,
    ← Complex.coe_smul]
  simp [smul_smul, ← neg_smul]

/-- The exponential of the adjoint map is continuous in time. -/
theorem continuous_exp_adjointMap (F : A) :
    Continuous fun τ : ℝ ↦ NormedSpace.exp ((τ * I : ℂ) • adjointMap F) :=
  NormedSpace.exp_continuous.comp (Continuous.smul (by fun_prop) continuous_const)

/-- The sinc of half the adjoint map averages conjugations on the unit. -/
theorem sincAd_eq_cellAvg (F X : A) : sincAd F X = cellAvg F X := by
  rw [sincAd_eq_integral, expIntegral, cellAvg,
    ContinuousLinearMap.intervalIntegral_apply
      ((continuous_exp_adjointMap F).intervalIntegrable ..)]
  exact intervalIntegral.integral_congr fun t _ ↦ exp_adjointMap_eq_conjH F X t

/-- The change of frame is continuous in time. -/
theorem continuous_conjH (F X : A) : Continuous (conjH F X) :=
  (((continuous_evol F).comp continuous_neg).mul continuous_const).mul (continuous_evol F)

omit [CompleteSpace A] in
/-- Inverting the average solves the matching equation. -/
theorem solve_average {F : A} (h : IsUnit (sincAd F)) (B X : A) :
    sincAd F X = B ↔ X = Ring.inverse (sincAd F) B := by
  constructor
  · rintro rfl
    exact (DFunLike.congr_fun (Ring.inverse_mul_cancel _ h) X).symm
  · rintro rfl
    exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ h) B

end AverageSeries

variable {A : Type*} [CStarAlgebra A]

/-- A non-aliased Hermitian logarithm of a specified sample. -/
def IsNonAliasedLog (F V : A) : Prop :=
  IsSelfAdjoint F ∧ NormedSpace.exp ((-I) • F) = V ∧ IsNonAliased F

/-- A continuous homomorphism of complex Banach algebras takes the integral of exp(ita) over
−1/2 ≤ t ≤ 1/2 to the same integral for the image of a. -/
private theorem map_expIntegral {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (f : A →ₐ[ℂ] B) (hf : Continuous f) (a : A) : f (expIntegral a) = expIntegral (f a) := by
  apply HasSum.unique _ (hasSum_expIntegral (f a))
  have h := (hasSum_expIntegral a).map f.toAddMonoidHom hf
  change HasSum (fun n ↦ f (avgCoeff n • a ^ n)) (f (expIntegral a)) at h
  simpa only [map_smul, map_pow] using h

/-- Characters of the joint bicommutant compute the spectra of both ad F and its average. -/
theorem average_spectrum (F : A) :
    spectrum ℂ (sincAd F) = expIntegral '' spectrum ℂ (adjointMap F) ∧
    ∀ z ∈ spectrum ℂ (adjointMap F), ∃ x ∈ spectrum ℂ F, ∃ y ∈ spectrum ℂ F, x - y = z := by
  rw [sincAd_eq_integral]
  rcases subsingleton_or_nontrivial A with _ | _
  · simp
  let L := ContinuousLinearMap.mul ℂ A F
  let R := (ContinuousLinearMap.mul ℂ A).flip F
  let S : Set (A →L[ℂ] A) := {L,R}
  let B := Subalgebra.centralizer ℂ S.centralizer
  have comm : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x := by
    have h : Commute L R := ContinuousLinearMap.ext fun X ↦ (mul_assoc F X F).symm
    simp only [S, Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq, true_and, and_true]
    exact ⟨h.eq, h.symm.eq⟩
  letI : NormedCommRing B :=
    { inferInstanceAs (NormedRing B) with
      mul_comm := fun x y ↦ Subtype.ext
        (Set.centralizer_centralizer_comm_of_comm comm _ x.prop _ y.prop) }
  letI : NormedAlgebra ℂ B := Subalgebra.toNormedAlgebra B
  letI : CompleteSpace B := (Set.isClosed_centralizer S.centralizer).completeSpace_coe
  let l : B := ⟨L, Set.subset_centralizer_centralizer (Set.mem_insert _ _)⟩
  let r : B := ⟨R, Set.subset_centralizer_centralizer
    (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  have spec (a : B) (z : ℂ) : z ∈ spectrum ℂ (B.val a) ↔
      ∃ f : WeakDual.characterSpace ℂ B, f a = z := by
    rw [← WeakDual.CharacterSpace.mem_spectrum_iff_exists (A := B)]
    refine ⟨fun hz ↦ AlgHom.spectrum_apply_subset B.val a hz, fun h hu ↦ h ?_⟩
    let b := algebraMap ℂ B z - a
    change IsUnit (B.val b) at hu
    have hi : (↑hu.unit⁻¹ : A →L[ℂ] A) ∈ B := fun X hX ↦
      (Commute.units_inv_right (u := hu.unit) (b.prop X hX)).eq
    exact isUnit_iff_exists_inv.mpr ⟨⟨_, hi⟩, Subtype.ext hu.unit.mul_inv⟩
  change spectrum ℂ (expIntegral (B.val (l-r))) = expIntegral '' spectrum ℂ (B.val (l-r)) ∧ _
  rw [← map_expIntegral B.val continuous_subtype_val (l-r)]
  constructor
  · have range (a : B) : spectrum ℂ (B.val a) =
        Set.range (fun f : WeakDual.characterSpace ℂ B ↦ f a) :=
      Set.ext (spec a)
    rw [range, range, ← Set.range_comp']
    exact congrArg Set.range (funext fun f ↦
      map_expIntegral (WeakDual.CharacterSpace.equivAlgHom f) f.val.continuous (l-r))
  · intro z hz
    obtain ⟨f, rfl⟩ := (spec (l-r) z).mp hz
    have values (b : B) := (spec b (f b)).mpr ⟨f, rfl⟩
    refine ⟨f l, AlgHom.spectrum_apply_subset leftMulHom F (values l),
      f r, ?_, (map_sub f l r).symm⟩
    exact fun u ↦ AlgHom.spectrum_apply_subset rightMulHom (MulOpposite.op F) (values r) u.op

/-- **Definition 3.2**. The spectral differences avoid the nonzero multiples of 2π. -/
theorem isNonAliased_iff_disjoint (H : A) :
    IsNonAliased H ↔ Disjoint (image2 (· - ·) (spectrum ℝ H) (spectrum ℝ H))
      ((fun k : ℤ ↦ 2 * Real.pi * (k : ℝ)) '' {k | k ≠ 0}) := by
  rw [disjoint_left]
  constructor
  · rintro h _ ⟨x, hx, y, hy, rfl⟩ ⟨k, hk, eq⟩
    exact h x hx y hy k hk eq.symm
  exact fun h x hx y hy k hk eq ↦ h ⟨x, hx, y, hy, rfl⟩ ⟨k, hk, eq.symm⟩

/-- Non-aliasing makes the sinc of half the adjoint map invertible. -/
theorem isUnit_sincAd_of_spectral {F : A} (hF : IsSelfAdjoint F)
    (hNA : IsNonAliased F) : IsUnit (sincAd F) := by
  obtain ⟨avg, diff⟩ := average_spectrum F
  rw [← spectrum.zero_notMem_iff ℂ, avg]
  rintro ⟨z, hz, h⟩
  obtain ⟨u, hu, v, hv, rfl⟩ := diff z hz
  obtain ⟨x, hx, rfl⟩ := hF.spectrumRestricts.algebraMap_image ▸ hu
  obtain ⟨y, hy, rfl⟩ := hF.spectrumRestricts.algebraMap_image ▸ hv
  change expIntegral ((x : ℂ) - (y : ℂ)) = 0 at h
  rw [← Complex.ofReal_sub, expIntegral_real] at h
  have hz := Complex.ofReal_injective h
  by_cases e : x - y = 0
  · simp [e] at hz
  rw [Real.sinc_of_ne_zero (div_ne_zero e two_ne_zero)] at hz
  exact div_ne_zero
    ((UnitaryProducts.Separation.zero_or_sin_half_ne_zero (hNA x hx y hy)).resolve_left e)
    (div_ne_zero e two_ne_zero) hz

section HilbertSpace
open InnerProductSpace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H

/-- Every spectral difference belongs to the commutator spectrum. -/
theorem sub_mem_adjointMap_spectrum {F : Op} (hF : IsSelfAdjoint F) {x y : ℝ}
    (hx : x ∈ spectrum ℝ F) (hy : y ∈ spectrum ℝ F) :
    ((x-y : ℝ) : ℂ) ∈ spectrum ℂ (adjointMap F) := by
    let T := algebraMap ℂ (Op →L[ℂ] Op) ((x-y : ℝ) : ℂ) - adjointMap F
    rintro (hu : IsUnit T)
    obtain ⟨ε, hε, bound⟩ := (antilipschitzWith_iff_exists_mul_le_norm (f := T)).mp
      ((T.bijective_iff_dense_range_and_antilipschitz.mp (isUnit_iff_bijective.mp hu)).2)
    have vector {z : ℝ} (hz : z ∈ spectrum ℝ F) :
        ∃ v : H, ‖(algebraMap ℝ Op z - F) v‖ < ε/2 * ‖v‖ := by
      let P := algebraMap ℝ Op z - F
      by_contra! h
      obtain ⟨c, hc⟩ := (antilipschitzWith_iff_exists_mul_le_norm (f := P)).mpr
        ⟨ε/2, half_pos hε, h⟩
      apply hz <| isUnit_iff_bijective.mpr <|
        P.bijective_iff_dense_range_and_antilipschitz.mpr ⟨?_, c, hc⟩
      have normal : IsSelfAdjoint P := (IsSelfAdjoint.algebraMap Op (.all z)).sub hF
      exact Submodule.topologicalClosure_eq_top_iff.mpr
        (normal.isStarNormal.orthogonal_range.trans (LinearMap.ker_eq_bot.mpr hc.injective))
    obtain ⟨u,hu⟩ := vector hx
    obtain ⟨v,hv⟩ := vector hy
    let X := rankOne ℂ u v
    let U := (algebraMap ℝ Op x - F) u
    let V := (algebraMap ℝ Op y - F) v
    have pos {z : H} {T : Op} (h : ‖T z‖ < ε / 2 * ‖z‖) : 0 < ‖z‖ :=
      (mul_pos_iff_of_pos_left (half_pos hε)).mp ((norm_nonneg _).trans_lt h)
    have split : T X = rankOne ℂ U v - rankOne ℂ u V := by
      change ((x-y : ℝ) : ℂ) • X - (F ∘L X - X ∘L F) = _
      rw [comp_rankOne, rankOne_comp, hF.adjoint_eq]
      change _ = rankOne ℂ ((x : ℂ) • u - F u) v - rankOne ℂ u ((y : ℂ) • v - F v)
      simp only [X, map_sub, ContinuousLinearMap.sub_apply, map_smulₛₗ,
        ContinuousLinearMap.smul_apply]
      simp only [RingHom.id_apply, Complex.conj_ofReal, Complex.ofReal_sub, sub_smul]
      abel
    apply lt_irrefl (ε * ‖X‖)
    calc
      ε * ‖X‖ ≤ ‖T X‖ := bound X
      _ ≤ ‖U‖ * ‖v‖ + ‖u‖ * ‖V‖ := by simpa [split, norm_rankOne] using
        (norm_sub_le (rankOne ℂ U v) (rankOne ℂ u V))
      _ < ε/2 * ‖u‖ * ‖v‖ + ‖u‖ * (ε/2 * ‖v‖) :=
        add_lt_add (mul_lt_mul_of_pos_right hu (pos hv)) (mul_lt_mul_of_pos_left hv (pos hu))
      _ = ε * ‖X‖ := by rw [show ‖X‖ = ‖u‖ * ‖v‖ from norm_rankOne ..]; ring

/-- For bounded operators on a complex Hilbert space the average is bijective exactly when
no spectral difference is a nonzero integer multiple of 2π. -/
theorem isUnit_sincAd_iff_spectral {F : Op} (hF : IsSelfAdjoint F) :
    IsUnit (sincAd F) ↔ IsNonAliased F := by
  refine ⟨fun hu ↦ (isNonAliased_iff_disjoint F).mpr ?_, isUnit_sincAd_of_spectral hF⟩
  rw [disjoint_left]
  rintro _ ⟨x, hx, y, hy, rfl⟩ ⟨k, hk, he⟩
  change 2 * Real.pi * (k : ℝ) = x - y at he
  have h : expIntegral ((x-y : ℝ) : ℂ) ∈ spectrum ℂ (sincAd F) :=
    (average_spectrum F).1 ▸ Set.mem_image_of_mem expIntegral (sub_mem_adjointMap_spectrum hF hx hy)
  have hne : 2 * Real.pi * (k : ℝ) ≠ 0 := mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hk)
  rw [expIntegral_real, ← he, Real.sinc_of_ne_zero (div_ne_zero hne two_ne_zero),
    show 2*Real.pi*(k : ℝ)/2 = k*Real.pi by ring,
    Real.sin_int_mul_pi, zero_div, Complex.ofReal_zero] at h
  exact spectrum.zero_notMem ℂ hu h
end HilbertSpace

open UnitaryProducts (argBranch continuousOn_argBranch exp_mul_I_mem_argDomain
  conj_argBranch exp_neg_I_mul_argBranch argBranch_exp_mul_I)

/-- Lift the spectrum of a unitary to the interval above a cut at α. -/
def logarithmAtCut (α : ℝ) (V : A) : A := cfc (argBranch (-(α + Real.pi))) V

/-- Every point of the spectrum of V is exp(−ix) for some x in the given set of angles. -/
abbrev HasAnglesIn (V : A) (angles : Set ℝ) : Prop :=
  ∀ z ∈ spectrum ℂ V, ∃ x ∈ angles, z = Complex.exp (-(x * Complex.I))

/-- The branch at a cut in a spectral gap gives a non-aliased logarithm. -/
theorem logarithmAtCut_spec {V : A} (hV : V ∈ unitary A) {α : ℝ} {angles : Set ℝ}
    (inside : angles ⊆ Ioo α (α + 2 * Real.pi))
    (h : HasAnglesIn V angles) :
    let F := logarithmAtCut α V
    IsNonAliasedLog F V ∧ spectrum ℝ F ⊆ angles := by
  let c := -(α + Real.pi)
  let f := argBranch c
  have angle {x : ℝ} (hx : x ∈ angles) : |-x - c| < Real.pi := by
    obtain ⟨lo, hi⟩ := inside hx
    exact abs_lt.mpr ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have hf : ContinuousOn f (spectrum ℂ V) := (continuousOn_argBranch c).mono (by
    rintro z hz
    obtain ⟨x, hx, rfl⟩ := h z hz
    simpa only [Complex.ofReal_neg, neg_mul] using exp_mul_I_mem_argDomain (angle hx))
  have normal := isStarNormal_of_mem_unitary hV
  have herm : IsSelfAdjoint (cfc f V) :=
    (cfc_star f V).symm.trans (cfc_congr fun z _ ↦ conj_argBranch c z)
  have spec : spectrum ℝ (cfc f V) ⊆ angles := by
    intro y hy
    obtain ⟨z, hz, he⟩ := cfc_map_spectrum f V normal hf ▸ spectrum.algebraMap_mem ℂ hy
    obtain ⟨x, hx, rfl⟩ := h z hz
    have ex : f (Complex.exp (-(x * Complex.I))) = (x : ℂ) := by
      simpa only [Complex.ofReal_neg, neg_mul, neg_neg] using argBranch_exp_mul_I (angle hx)
    exact (show x = y from Complex.ofReal_injective (ex.symm.trans he)) ▸ hx
  change IsNonAliasedLog (cfc f V) V ∧ _
  refine ⟨⟨herm, ?_, ?_⟩, spec⟩
  · haveI := herm.isStarNormal
    rw [← CFC.complex_exp_eq_normedSpace_exp, ← cfc_comp_const_mul (-I) Complex.exp (cfc f V)
      Complex.continuous_exp.continuousOn, ← cfc_comp _ f V normal (by fun_prop) hf]
    refine (cfc_congr (g := id) fun z hz ↦ ?_).trans (cfc_id ℂ V)
    exact exp_neg_I_mul_argBranch (α := c) (spectrum.norm_eq_one_of_unitary hV hz)
  · intro x hx y hy
    obtain ⟨xl, xu⟩ := inside (spec hx)
    obtain ⟨yl, yu⟩ := inside (spec hy)
    exact UnitaryProducts.Paper.ne_two_pi_mul_of_abs_lt (abs_lt.mpr ⟨by linarith, by linarith⟩)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- After Equation (3.12), sinc(ad_H(s)/2) is invertible for every s ∈ [0,1]
exactly when the Hamiltonian family H is non-aliased. -/
theorem isNonAliasedFamily_iff {H : ℝ → E →L[ℂ] E} (herm : IsTimeDependentHamiltonian H) :
    IsNonAliasedFamily H ↔ ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (sincAd (H s)) :=
  ⟨fun h s hs ↦ isUnit_sincAd_of_spectral (herm s hs) (h s hs),
    fun h s hs ↦ (isUnit_sincAd_iff_spectral (herm s hs)).mp (h s hs)⟩

end ContinuousEvolutions
end
