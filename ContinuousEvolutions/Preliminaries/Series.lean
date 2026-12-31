/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Preliminaries.Exponential

/-!
# Existence by the series of iterated integrals
-/

@[expose] public noncomputable section
open Complex Set
open scoped BigOperators ContDiff Topology
local notation "𝕁" => Icc (-1/2 : ℝ) (1/2)

namespace ContinuousEvolutions
variable {A : Type*} [CStarAlgebra A]
local notation "𝒞" => C(𝕁, A)
local notation "πB" => Set.projIcc (-1/2 : ℝ) (1/2) (by norm_num)

open MeasureTheory

/-- An orthogonal projection has norm at most one. -/
theorem norm_le_one_of_projection {p : A} (hp : IsStarProjection p) : ‖p‖ ≤ 1 := by
  letI := CStarAlgebra.spectralOrder A
  letI := CStarAlgebra.spectralOrderedRing A
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg p hp.nonneg).mpr hp.le_one

/-- On the unit the coefficient of order m + 1 satisfies ρ^(m+1) ‖Gₘ₊₁‖ ≤ Mₘ. -/
abbrev HasWeightedBound (G : ℕ → ℝ → A) (ρ : ℝ) (M : ℕ → ℝ) : Prop :=
  ∀ m t, t ∈ 𝕁 → ρ ^ (m + 1) * ‖G (m + 1) t‖ ≤ M m

/-- A scalar exponential dominates every coefficient of the Dyson recursion.
At twice the desired radius this gives a summable geometric bound on the whole unit. -/
theorem dyson_bound {G : ℕ → ℝ → A} {ρ : ℝ} {M : ℕ → ℝ}
    (hρ : 0 ≤ ρ) (sm : Summable M)
    (bound : HasWeightedBound G ρ M)
    (q : ℕ) (t : ℝ) (ht : t ∈ 𝕁) : ρ^q * ‖dysonCoeff G q t‖ ≤ Real.exp (∑' m, M m) := by
  let C := ∑' m, M m
  have pos (m : ℕ) : 0 ≤ M m := (mul_nonneg (pow_nonneg hρ _) (norm_nonneg _)).trans (bound m t ht)
  have nn : 0 ≤ C := tsum_nonneg pos
  let B (s : ℝ) := Real.exp (C * (s + 1/2))
  have deriv (s : ℝ) : HasDerivAt B (B s * C) s := by
    simpa only [B, mul_one] using (((hasDerivAt_id' s).add_const (1/2 : ℝ)).const_mul C).exp
  suffices ρ^q * ‖dysonCoeff G q t‖ ≤ B t from
    this.trans (Real.exp_le_exp.mpr (mul_le_of_le_one_right nn (by linarith [ht.2])))
  induction q using Nat.caseStrongRecOn generalizing t with
  | zero =>
    rw [dysonCoeff, pow_zero, one_mul]
    exact (norm_le_one_of_projection (IsStarProjection.one A)).trans
      (Real.one_le_exp (mul_nonneg nn (by linarith [ht.1])))
  | ind q ih =>
    have hi : IntervalIntegrable (fun u ↦ B u * C) volume (-1/2) t :=
      (show Continuous (fun u ↦ B u * C) by unfold B; fun_prop).intervalIntegrable _ _
    rw [dysonCoeff, norm_smul, norm_neg, Complex.norm_I, one_mul,
      ← Real.norm_of_nonneg (pow_nonneg hρ (q+1)), ← norm_smul, ← intervalIntegral.integral_smul]
    refine (intervalIntegral.norm_integral_le_of_norm_le ht.1
      (Filter.Eventually.of_forall fun u hu ↦ ?_) hi).trans ?_
    · have mem : u ∈ 𝕁 := ⟨hu.1.le, hu.2.trans ht.2⟩
      rw [Finset.smul_sum]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans
        (show (∑ m ∈ Finset.range (q+1), B u * M m) ≤ B u * C by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (sm.sum_le_tsum _ fun m _ ↦ pos m) (Real.exp_pos _).le))
      intro m hm
      have hmq := Finset.mem_range_succ_iff.mp hm
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hρ _)]
      refine (mul_le_mul_of_nonneg_left (norm_mul_le ..) (pow_nonneg hρ _)).trans ?_
      rw [show q+1 = m+1+(q-m) by omega, pow_add, mul_mul_mul_comm, mul_comm (B u)]
      exact mul_le_mul (bound m u mem) (ih (q-m) (Nat.sub_le ..) u mem) (by positivity) (pos m)
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ deriv u) hi]
      exact sub_le_self _ (Real.exp_pos _).le

/-- Continuous generator coefficients give continuous Dyson coefficients. -/
theorem dyson_continuous {G : ℕ → ℝ → A} (hc : ∀ m, Continuous (G m)) (q : ℕ) :
    Continuous (dysonCoeff G q) := by
  induction q using Nat.caseStrongRecOn with
  | zero => rw [dysonCoeff]; exact continuous_const
  | ind q ih =>
    rw [dysonCoeff]
    exact (intervalIntegral.continuous_primitive
      (continuous_finset_sum _ fun m _ ↦
        (hc (m+1)).mul (ih (q-m) (Nat.sub_le ..))).intervalIntegrable (-1/2)).const_smul (-I)

section Paths
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The primitive of a continuous path, anchored at the left endpoint. -/
def primitive : C(𝕁, E) →L[ℝ] C(𝕁, E) := by
  let ext (f : C(𝕁, E)) := fun t ↦ f (πB t)
  have hc (f : C(𝕁, E)) : Continuous (ext f) := f.continuous.comp continuous_projIcc
  let L : C(𝕁, E) →ₗ[ℝ] C(𝕁, E) :=
    { toFun := fun f ↦ ⟨fun t ↦ ∫ v in (-1/2 : ℝ)..t.val, ext f v,
        (intervalIntegral.continuous_primitive (hc f).intervalIntegrable (-1/2)).comp
          continuous_subtype_val⟩
      map_add' := fun f g ↦ ContinuousMap.ext fun _ ↦ intervalIntegral.integral_add
        ((hc f).intervalIntegrable ..) ((hc g).intervalIntegrable ..)
      map_smul' := fun c f ↦ ContinuousMap.ext fun _ ↦ intervalIntegral.integral_smul c _ }
  apply L.mkContinuous 1
  intro f
  rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg _)]
  intro t
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖f‖)
    (fun v _ ↦ f.norm_coe_le_norm (πB v))).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr t.property.1)]
  exact mul_le_of_le_one_right (norm_nonneg _) (by linarith [t.property.2])

omit [CompleteSpace E] in
/-- The primitive integrates the path up to the specified time. -/
theorem primitive_eval {g : ℝ → E} (f : C(𝕁, E)) (h : IsRestriction f g) (t : 𝕁) :
    primitive f t = ∫ v in (-1/2 : ℝ)..t.val, g v := by
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le t.property.1] at hv
  have e := h (πB v)
  simpa only [projIcc_of_mem _ (show v ∈ 𝕁 from ⟨hv.1, hv.2.trans t.property.2⟩)] using e

end Paths

/-- The Dyson recursion on continuous paths. For 1 ≤ q ≤ K the sum runs from 1 to q. -/
def pathDyson (G : ℕ → 𝒞) : ℕ → 𝒞
  | 0 => 1
  | n+1 => (-I) • primitive (∑ m ∈ Finset.range (n+1), G (m+1) * pathDyson G (n-m))
decreasing_by omega

/-- For i ≥ 1 the path Gᵢ is the restriction of Vᵢ to the unit. -/
abbrev AreRestrictions (G : ℕ → 𝒞) (V : ℕ → ℝ → A) : Prop :=
  ∀ i, 1 ≤ i → IsRestriction (G i) (V i)

/-- The continuous path recursion gives the Dyson coefficients pointwise. -/
theorem path_eval (G : ℕ → 𝒞) (V : ℕ → ℝ → A) (hv : AreRestrictions G V) (q : ℕ)
    (t : 𝕁) : pathDyson G q t = dysonCoeff V q t := by
  induction q using Nat.caseStrongRecOn generalizing t with
  | zero => simp [pathDyson, dysonCoeff]
  | ind n ih =>
    rw [pathDyson, dysonCoeff, ContinuousMap.smul_apply]
    apply congrArg ((-I) • ·)
    apply primitive_eval
    intro v
    simp only [ContinuousMap.sum_apply, ContinuousMap.mul_apply, hv _ (Nat.succ_pos _)]
    exact Finset.sum_congr rfl fun m _ ↦ congrArg (_ * ·) (ih (n-m) (Nat.sub_le ..) v)

/-- Multiply the Dyson recursion at order q + 1 by z^(q+1). -/
theorem weighted_dyson (g : ℕ → 𝒞) (z : ℝ) (q : ℕ) :
    z^(q+1) • pathDyson g (q+1) = ((-I) • primitive (E := A))
      (∑ i ∈ Finset.range (q+1), (z^(i+1) • g (i+1)) * (z^(q-i) • pathDyson g (q-i))) := by
  rw [pathDyson, smul_comm, ← map_smul, Finset.smul_sum]
  refine congrArg ((-I) • primitive (E := A)) (Finset.sum_congr rfl fun i hi ↦ ?_)
  rw [smul_mul_smul_comm, ← pow_add,
    show i + 1 + (q - i) = q + 1 by have := Finset.mem_range.mp hi; omega]

/-- Summing the Dyson recursion in the algebra of paths gives the evolution
of a finite generator polynomial, for every real parameter. -/
theorem polynomial_solution (G : ℕ → ℝ → A) (K : ℕ)
    (hc : ∀ m, ContinuousOn (G m) 𝕁) (z : ℝ) :
    ∃ V : ℝ → A, V (-1/2) = 1 ∧
      (∀ t ∈ 𝕁, HasDerivAt V (-I • ((∑ m ∈ Finset.Icc 1 K, z^m • G m t) * V t)) t) ∧
      (∀ τ ∈ 𝕁, HasSum (fun q ↦ z^q • dysonCoeff (before (K + 1) G) q τ) (V τ)) ∧
      ∃ c : ℕ → ℝ, Summable c ∧ ∀ q, ∀ τ ∈ 𝕁, ‖z^q • dysonCoeff (before (K + 1) G) q τ‖ ≤ c q := by
  let T := before (K + 1) G
  let g (m : ℕ) : 𝒞 := ⟨fun t ↦ T m t, (show ContinuousOn (T m) 𝕁 by
    unfold T before; split <;> first | exact hc m | exact continuousOn_const).restrict⟩
  let d (q : ℕ) := z^q • pathDyson g q
  let b (m : ℕ) := z^(m+1) • g (m+1)
  let integrate := (-I) • primitive (E := A)
  have val (q : ℕ) (t : 𝕁) : d q t = z^q • dysonCoeff T q t :=
    congrArg (z^q • ·) (path_eval g T (fun _ _ _ ↦ rfl) q t)
  have letter (m : ℕ) (hm : m ∈ Finset.range K) (t : 𝕁) : b m t = z^(m+1) • G (m+1) t := by
    simp [b, g, T, before, Finset.mem_range.mp hm]
  have cut (m : ℕ) (hm : m ∉ Finset.range K) : g (m+1) = 0 := by
    ext t; simp [g, T, before, mt Finset.mem_range.mpr hm]
  have sd : Summable (fun q ↦ ‖d q‖) := by
    let ρ := 2 * |z|
    have hρ : 0 ≤ ρ := by unfold ρ; positivity
    let M (m : ℕ) := ρ^(m+1) * ‖g (m+1)‖
    have sm : Summable M := summable_of_ne_finset_zero (s := Finset.range K) fun m hm ↦ by
      simp [M, cut m hm]
    refine (summable_geometric_two.mul_right (Real.exp (∑' m, M m))).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun q ↦ (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
    have h := dyson_bound (G := T) hρ sm (fun m u hu ↦
      mul_le_mul_of_nonneg_left ((g (m+1)).norm_coe_le_norm ⟨u, hu⟩) (pow_nonneg hρ _)) q t t.prop
    rw [val, norm_smul, Real.norm_eq_abs, abs_pow,
      ← show (1/2 : ℝ)*ρ = |z| by unfold ρ; ring, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  let U := ∑' q, d q
  let P := (∑ m ∈ Finset.range K, b m) * U
  have recurrence (q : ℕ) : d (q+1) = integrate (∑ m ∈ Finset.range (q+1), b m * d (q-m)) :=
    weighted_dyson g z q
  have integralEq : U = 1 + integrate P := by
    have cut (m : ℕ) (hm : m ∉ Finset.range K) : b m = 0 := by
      ext t; simp [b, cut m hm]
    have sb : Summable (fun m ↦ ‖b m‖) := summable_of_ne_finset_zero (s := Finset.range K)
      fun m hm ↦ by rw [cut m hm, norm_zero]
    have tail := integrate.hasSum (hasSum_sum_range_mul_of_summable_norm sb sd)
    simp only [← recurrence, tsum_eq_sum cut] at tail
    have start : d 0 = 1 := by simp [d, pathDyson]
    simpa only [start] using (HasSum.zero_add (f := d) tail).tsum_eq
  let V (t : ℝ) := 1 + (-I) • ∫ u in (-1/2 : ℝ)..t, P (πB u)
  have path (t : 𝕁) : V t = U t := (congrArg (fun W : 𝒞 ↦ W t) integralEq).symm
  refine ⟨V, by simp [V], ?_, ?_,
    ⟨fun q ↦ ‖d q‖, sd, fun q τ hτ ↦ by simpa only [val] using (d q).norm_coe_le_norm ⟨τ, hτ⟩⟩⟩
  · intro u hu
    have cp : Continuous fun v : ℝ ↦ P (πB v) := P.continuous.comp continuous_projIcc
    refine (((cp.integral_hasStrictDerivAt (-1/2 : ℝ) u).hasDerivAt.const_smul (-I)).const_add
      (1 : A)).congr_deriv ?_
    rw [projIcc_of_mem _ hu, UnitaryProducts.PaperProof.sum_Icc_one_eq_sum_range]
    simp only [P, ContinuousMap.mul_apply, ContinuousMap.sum_apply, ← path]
    rw [Finset.sum_congr (s₁ := Finset.range K) rfl (fun m hm ↦ letter m hm ⟨u, hu⟩)]
  · intro τ hτ
    simpa only [val, ← path] using
      ContinuousMap.hasSum_apply (show HasSum d U from sd.of_norm.hasSum) (⟨τ, hτ⟩ : 𝕁)

end ContinuousEvolutions
end
