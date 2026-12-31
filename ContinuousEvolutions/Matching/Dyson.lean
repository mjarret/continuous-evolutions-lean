/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Preliminaries.Paths
public import ContinuousEvolutions.Preliminaries.Series
public import ContinuousEvolutions.Matching.Spectrum

/-!
# The generator coefficients and the Dyson recursion
-/

@[expose] public noncomputable section
open Complex Set
open scoped BigOperators ContDiff Topology
local notation "I₀" => Icc (0 : ℝ) 1
local notation "𝕁" => Icc (-1/2 : ℝ) (1/2)

namespace ContinuousEvolutions
variable {A : Type*} [CStarAlgebra A]

/-- The coefficients of orders 1, …, n of G and G₂ are the same. -/
abbrev AgreeThrough (G G₂ : ℕ → ℝ → A) (n : ℕ) : Prop := ∀ m, 1 ≤ m → m ≤ n → G m = G₂ m

/-- The coefficient of order n uses only generator coefficients through n. -/
theorem dyson_congr {G G₂ : ℕ → ℝ → A} (n : ℕ)
    (h : AgreeThrough G G₂ n) : dysonCoeff G n = dysonCoeff G₂ n := by
  induction n using Nat.caseStrongRecOn with
  | zero => rw [dysonCoeff, dysonCoeff]
  | ind n ih =>
    funext t
    rw [dysonCoeff, dysonCoeff]
    refine congrArg ((-I) • ·) (intervalIntegral.integral_congr fun u _ ↦ ?_)
    exact Finset.sum_congr rfl fun m hm ↦ by
      rw [h _ (Nat.succ_pos _) (Finset.mem_range.mp hm),
        ih (n-m) (Nat.sub_le ..) fun l hl hle ↦ h l hl (by omega)]

/-- Conjugation by the evolution of a Hamiltonian preserves the norm. -/
theorem norm_conjH {F : A} (hF : IsSelfAdjoint F) (X : A) (t : ℝ) :
    ‖conjH F X t‖ = ‖X‖ := norm_sandwich (evol_mem_unitary hF _) (evol_mem_unitary hF _) X

/-- Each generator coefficient is continuous in time on the unit. -/
theorem entry_continuous (Y : ℕ → ℝ → A) (m : ℕ) (s : ℝ) :
    Continuous (generatorCoeff Y m s) := by
  unfold generatorCoeff
  simp only [exp_adjointMap_eq_conjH, conjH, taylorCoeff]
  have hc := continuous_evol (Y 0 s)
  fun_prop

/-- Continuous generator coefficients allow the sum to pass through the integral. -/
theorem dysonCoeff_eq_sum_integral {G : ℕ → ℝ → A} (cg : ∀ m, Continuous (G m)) :
    ∀ q, 1 ≤ q → ∀ τ, dysonCoeff G q τ =
      (-I) • ∑ m ∈ Finset.Icc 1 q,
        ∫ u in (-1 / 2 : ℝ)..τ, G m u * dysonCoeff G (q - m) u := by
  rintro (_ | q) hq τ
  · exact False.elim (Nat.not_succ_le_zero _ hq)
  rw [dysonCoeff, ← intervalIntegral.integral_finset_sum
    (f := fun m u ↦ G m u * dysonCoeff G (q + 1 - m) u)
    (fun m _ ↦ ((cg m).mul (dyson_continuous cg _)).intervalIntegrable ..)]
  refine congrArg ((-I) • ·) (intervalIntegral.integral_congr fun u _ ↦ ?_)
  rw [UnitaryProducts.PaperProof.sum_Icc_one_eq_sum_range]
  simp only [Nat.add_sub_add_right]

/-- **Equation (3.11)**. The Dyson coefficients start at one. The coefficient of order q
integrates the products of the mth generator coefficient and the coefficient of order q − m. -/
theorem dysonCoeff_recursion (Y : ℕ → ℝ → A) (s : ℝ) :
    let G := fun m ↦ generatorCoeff Y m s
    (∀ τ, dysonCoeff G 0 τ = 1) ∧
    ∀ q, 1 ≤ q → ∀ τ, dysonCoeff G q τ =
      (-I) • ∑ m ∈ Finset.Icc 1 q,
        ∫ u in (-1 / 2 : ℝ)..τ, G m u * dysonCoeff G (q - m) u := by
  exact ⟨fun τ ↦ by rw [dysonCoeff],
    dysonCoeff_eq_sum_integral fun m ↦ entry_continuous Y m s⟩

/-- H(s) is a Hamiltonian and sinc(ad H(s)/2) is invertible, for every s in [0,1]. -/
structure HasInverseAverage (H : ℝ → A) : Prop where
  /-- The family consists of Hermitian operators. -/
  herm : IsTimeDependentHamiltonian H
  /-- The operator sinc(ad H(s)/2) has an inverse for every s in [0,1]. -/
  nonAliased : ∀ s ∈ I₀, IsUnit (sincAd (H s))

/-- Non-aliasing makes sinc(ad H(s)/2) invertible at every point s. -/
theorem has_inverse {H : ℝ → A} (herm : IsTimeDependentHamiltonian H)
    (spec : IsNonAliasedFamily H) : HasInverseAverage H :=
  ⟨herm, fun s hs ↦ isUnit_sincAd_of_spectral (herm s hs) (spec s hs)⟩

/-- Group the Taylor terms of total degree m by correction order. -/
theorem taylorCoeff_eq_sum (Y : ℕ → ℝ → A) (m : ℕ) (s u : ℝ) :
    taylorCoeff Y m s u = ∑ l ∈ Finset.range (m+1),
      (u^(m-l) / (m-l).factorial : ℝ) • iteratedDerivWithin (m-l) (Y l) I₀ s := by
  rw [taylorCoeff, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- The generator coefficient uses only the indicated derivatives at the center. -/
theorem entry_congr {Y Z : ℕ → ℝ → A} {s : ℝ} (hs : s ∈ I₀)
    (h₀ : EqOn (Y 0) (Z 0) I₀) {m : ℕ} (h : ∀ l ∈ Finset.Icc 1 m, EqOn (Y l) (Z l) I₀) :
    generatorCoeff Y m s = generatorCoeff Z m s := by
  funext τ
  rw [generatorCoeff, generatorCoeff, h₀ hs, taylorCoeff_eq_sum, taylorCoeff_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ congrArg (_ • ·) (iteratedDerivWithin_congr ?_ hs)
  rcases l with _ | l
  · exact h₀
  exact h _ (Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Finset.mem_range_succ_iff.mp hl⟩)

/-- Taking adjoints of the corrections takes adjoints of the generator coefficients. -/
theorem generatorCoeff_adjoint {Y : ℕ → ℝ → A} {s : ℝ}
    (hH : IsTimeDependentHamiltonian (Y 0)) (hs : s ∈ I₀)
    (m : ℕ) (t : ℝ) :
    generatorCoeff (fun l x ↦ star (Y l x)) m s t = star (generatorCoeff Y m s t) := by
  have jet (f : ℝ → A) (j : ℕ) (x : ℝ) :
      iteratedDerivWithin j (fun t ↦ star (f t)) I₀ x = star (iteratedDerivWithin j f I₀ x) := by
    have comm : Function.Commute (fun g : ℝ → A ↦ derivWithin g I₀) star :=
      fun g ↦ funext fun _ ↦ derivWithin.star (f := g)
    rw [iteratedDerivWithin_eq_iterate, iteratedDerivWithin_eq_iterate]
    exact congrFun (comm.iterate_left j f) x
  simp only [generatorCoeff, exp_adjointMap_eq_conjH, (hH s hs).star_eq, taylorCoeff,
    derivOrder, conjH, star_mul, star_evol (hH s hs), neg_neg, star_sum, star_smul,
    star_trivial, jet, mul_assoc]

/-- Hermitian corrections give Hermitian generator coefficients. -/
theorem entry_herm {Y : ℕ → ℝ → A} (hH : IsTimeDependentHamiltonian (Y 0))
    {s : ℝ} (hs : s ∈ I₀) (m : ℕ) (hY : ∀ l ∈ Finset.Icc 1 m, IsTimeDependentHamiltonian (Y l))
    (u : ℝ) : IsSelfAdjoint (generatorCoeff Y m s u) := by
  exact (generatorCoeff_adjoint hH hs m u).symm.trans
    (congrFun (entry_congr hs (fun x hx ↦ (hH x hx).star_eq)
      fun l hl x hx ↦ (hY l hl x hx).star_eq) u)

/-- The norm of a derivative is at most its supremum on the unit interval. -/
theorem le_derivativeNorm {F : ℝ → A} {n : ℕ} (h : ContDiffOn ℝ n F I₀)
    {s : ℝ} (hs : s ∈ I₀) : ‖iteratedDerivWithin n F I₀ s‖ ≤ derivativeNorm F n := by
  exact (h.continuousOn_iteratedDerivWithin (m := n) le_rfl
    (uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1))).norm.le_sSup_image_Icc hs

/-- The coefficients of the Taylor polynomial grouped by total order. -/
theorem taylor_coefficients (Y : ℕ → ℝ → A) (K : ℕ) (s z u : ℝ) :
    (∑ m ∈ Finset.range (K + 1), z ^ m • ∑ l ∈ Finset.range (m + 1),
      (u ^ (m - l) / (m - l).factorial : ℝ) • iteratedDerivWithin (m - l) (Y l) I₀ s) =
      ∑ l ∈ Finset.range (K + 1), z ^ l • taylorWithinEval (Y l) (K - l) I₀ s (s + z * u) := by
  let b (l j : ℕ) := z ^ (l + j) •
    ((u ^ j / j.factorial : ℝ) • iteratedDerivWithin j (Y l) I₀ s)
  refine Eq.trans ?_ ((Finset.sum_range_diag_flip (K + 1) b).trans ?_)
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun l hl ↦ by
      simp only [b, Nat.add_sub_of_le (Finset.mem_range_succ_iff.mp hl)]
  · refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Nat.succ_sub (Finset.mem_range_succ_iff.mp hl), taylor_within_apply, Finset.smul_sum]
    simp only [b, add_sub_cancel_left, pow_add, mul_pow, smul_smul, div_eq_mul_inv,
      mul_assoc, mul_comm]

/-- The integral of a norm on the unit is nonnegative. -/
theorem cellL1_nonneg (f : ℝ → A) : 0 ≤ cellL1 f :=
  intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ norm_nonneg _

/-- In the frame rotating with B, the generator is the conjugate of P − B. -/
theorem IsUnitaryPath.in_rotating_frame {B : A} (hB : IsSelfAdjoint B) {P U : ℝ → A}
    (path : IsUnitaryPath P U (-1 / 2) (1 / 2)) :
    IsUnitaryPath (fun t ↦ conjH B (P t - B) t)
      (fun t ↦ star (evol B t) * U t * star (evol B (1 / 2))) (-1 / 2) (1 / 2) := by
  obtain ⟨hc, h0, hu, hd⟩ := path
  have unit t := Unitary.star_mem (evol_mem_unitary hB t)
  refine ⟨((continuous_evol B).continuousOn.star.mul hc).mul continuousOn_const,
    by dsimp only; rw [h0, mul_one, neg_div, star_evol hB, neg_neg,
      Unitary.mul_star_self_of_mem (evol_mem_unitary hB _)],
    fun t ht ↦ mul_mem (mul_mem (unit t) (hu t ht)) (unit _),
    fun t ht ↦ ?_⟩
  have cancel (Z : A) : evol B t * (evol B (-t) * Z) = Z := by
    rw [← mul_assoc, ← evol_add, add_neg_cancel, evol_zero, one_mul]
  refine (((hasDerivAt_evol B t).star.hasDerivWithinAt.mul (hd t ht)).mul_const
    (star (evol B (1 / 2)))).congr_deriv ?_
  simp [conjH, star_smul, hB.star_eq, star_evol hB, mul_assoc, cancel, add_mul, mul_add,
    smul_add, sub_eq_add_neg, add_comm]

/-- The Dyson series of the approximate evolution converges absolutely and uniformly
on the unit for every real parameter z. Extending G by zero above K gives the full
series, whose terms through order K use the recursion (3.11).
Here K denotes the largest retained order, K − 1 in Definition 3.4. -/
theorem dyson_series {Y : ℕ → ℝ → A} {K : ℕ} (hH : IsTimeDependentHamiltonian (Y 0))
    (hY : ∀ n ∈ Finset.Icc 1 K, IsTimeDependentHamiltonian (Y n)) {s : ℝ} (hs : s ∈ I₀) (z : ℝ) :
    let V := fun m ↦ generatorCoeff Y m s
    (∃ Q : ℝ → A, IsUnitaryPath (fun t ↦ ∑ m ∈ Finset.Icc 1 K, z^m • V m t) Q (-1/2) (1/2) ∧
      (∀ τ ∈ 𝕁, HasSum (fun q ↦ z^q • dysonCoeff (before (K + 1) V) q τ) (Q τ)) ∧
      ∃ c : ℕ → ℝ, Summable c ∧ ∀ q, ∀ τ ∈ 𝕁, ‖z^q • dysonCoeff (before (K + 1) V) q τ‖ ≤ c q) ∧
    (∀ τ, dysonCoeff (before (K + 1) V) 0 τ = 1) ∧
    ∀ q τ, dysonCoeff (before (K + 1) V) (q+1) τ = (-I) • ∫ σ in (-1/2 : ℝ)..τ,
      ∑ m ∈ Finset.range (q+1), before (K + 1) V (m+1) σ *
        dysonCoeff (before (K + 1) V) (q-m) σ := by
  intro V
  obtain ⟨Q, start, ode, series, uniform⟩ :=
    polynomial_solution V K (fun m ↦ (entry_continuous Y m s).continuousOn) z
  have herm (t : ℝ) (_ : t ∈ 𝕁) : IsSelfAdjoint (∑ m ∈ Finset.Icc 1 K, z^m • V m t) :=
    isSelfAdjoint_sum _ fun m hm ↦ (IsSelfAdjoint.all (z^m)).smul (entry_herm hH hs m
      (fun l hl ↦ hY l (Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hm).2 hl)) t)
  have ev := IsEvolution.unitary_path (H := fun t ↦ ∑ m ∈ Finset.Icc 1 K, z^m • V m t)
    (U := Q) ⟨start, fun t ht ↦ (ode t ht).hasDerivWithinAt⟩ herm
  exact ⟨⟨Q, ev, series, uniform⟩, fun τ ↦ by rw [dysonCoeff], fun q τ ↦ by rw [dysonCoeff]⟩

/-- The product inequality for unitary factors, including the empty product. -/
theorem interior_product_error {n : ℕ} (E V : Fin n → A)
    (he : ∀ j, E j ∈ unitary A) (hv : ∀ j, V j ∈ unitary A) :
    ‖orderedProd n E - orderedProd n V‖ ≤ ∑ j, ‖E j - V j‖ := by
  induction n with
  | zero => simp [orderedProd]
  | succ n ih =>
    rw [orderedProd, orderedProd, Fin.sum_univ_castSucc, add_comm]
    let P := orderedProd n (fun j ↦ E j.castSucc)
    let Q := orderedProd n (fun j ↦ V j.castSucc)
    let u := V (Fin.last n)
    calc
      _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (u * P) (u * Q)
      _ = ‖E (Fin.last n) - u‖ + ‖P - Q‖ := by
        have unit : P ∈ unitary A := orderedProd_mem _ (fun j ↦ he j.castSucc)
        rw [← sub_mul, ← mul_sub, CStarRing.norm_mem_unitary_mul _ (show u ∈ unitary A from hv _),
          CStarRing.norm_mul_mem_unitary _ unit]
      _ ≤ _ := add_le_add le_rfl (ih _ _ (fun j ↦ he j.castSucc) (fun j ↦ hv j.castSucc))

/-- The absolute Taylor monomial integrates to its weight. -/
theorem integral_taylor_weight (j : ℕ) :
    ∫ t in (-1 / 2 : ℝ)..(1 / 2), |t|^j / j.factorial = derivativeWeight j := by
  rw [neg_div, intervalIntegral.integral_div,
    UnitaryProducts.PaperProof.uniform_even_integral (continuous_abs.pow j) (fun t ↦ by simp),
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1/2)]
  have weight := integral_pow_abs_sub_uIoc (a := (0 : ℝ)) (b := 1/2) (n := j)
  rw [uIoc_of_le (by norm_num)] at weight
  simp only [sub_zero, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)] at weight
  rw [weight, derivativeWeight, Nat.factorial_succ, pow_succ, div_pow]
  push_cast
  field_simp; ring

end ContinuousEvolutions
end
