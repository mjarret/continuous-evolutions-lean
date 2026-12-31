/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Matching.Dyson
public import ContinuousEvolutions.Matching.Derivatives
public import ContinuousEvolutions.Matching.Root

/-!
# Cancellation and Hermiticity of the recursive corrections
-/

@[expose] public noncomputable section
namespace ContinuousEvolutions
open Complex Set
open scoped ContDiff

local notation "I₀" => Icc (0 : ℝ) 1

section
variable {A : Type*} [CStarAlgebra A] {n : ℕ}

/-- Order q in a product of two series. -/
def conv (f g : ℕ → A) (q : ℕ) : A :=
  ∑ a ∈ Finset.antidiagonal q, f a.1 * g a.2

/-- D starts with D₀ = 1 and satisfies the recursion of equation (3.11) for the generator
coefficients G. -/
abbrev IsDysonSequence (G D : ℕ → ℝ → A) : Prop :=
  (∀ τ, D 0 τ = 1) ∧ ∀ p, 1 ≤ p → ∀ τ, D p τ =
    (-I) • ∑ m ∈ Finset.Icc 1 p, ∫ u in (-1 / 2 : ℝ)..τ, G m u * D (p - m) u

/-- Differentiating the finite sum of integrals gives the convolution with the
generator coefficients. The constant term of the generator is zero. -/
theorem hasDerivAt_of_dyson_recursion {G D : ℕ → ℝ → A} (hc : ∀ m, Continuous (G m))
    (hd : ∀ q, Continuous (D q)) (q : ℕ) (t : ℝ)
    (recursion : IsDysonSequence G D) :
    HasDerivAt (D q) ((-I) • conv (fun m ↦ if m = 0 then 0 else G m t) (fun r ↦ D r t) q) t := by
  obtain ⟨base, step⟩ := recursion
  rw [conv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  cases q with
  | zero =>
    rw [funext base]
    simpa using hasDerivAt_const t (1 : A)
  | succ q =>
    have d (m : ℕ) := ((hc m).mul (hd (q + 1 - m))).integral_hasStrictDerivAt (-1 / 2 : ℝ) t
    rw [funext (step _ (Nat.succ_pos q)), Finset.sum_range_succ']
    have sum := HasDerivAt.fun_sum (u := Finset.Icc 1 (q + 1)) fun m _ ↦ (d m).hasDerivAt
    simpa [UnitaryProducts.PaperProof.sum_Icc_one_eq_sum_range] using sum.const_smul (-I)

/-- Equation (3.11) gives the derivative of the Dyson coefficient of order q. -/
theorem dyson_deriv (Y : ℕ → ℝ → A) (s : ℝ) (q : ℕ) (t : ℝ) :
    let G := fun m ↦ generatorCoeff Y m s
    HasDerivAt (dysonCoeff G q) ((-I) • conv (fun m ↦ if m = 0 then 0 else G m t)
      (fun r ↦ dysonCoeff G r t) q) t := by
  have hc (m : ℕ) := entry_continuous Y m s
  exact hasDerivAt_of_dyson_recursion hc (dyson_continuous hc) q t (dysonCoeff_recursion Y s)

/-- Only (n,0) and (0,n) contribute when the lower positive orders vanish. -/
private theorem dyson_endpoints (hn : 1 ≤ n) (D : ℕ → A) (base : D 0 = 1)
    (lower : VanishesFromOneBelow D n) :
    (∑ a ∈ Finset.antidiagonal n, star (D a.1) * D a.2) = star (D n) + D n := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have middle (p : ℕ) (hp : p ∈ Finset.range (n + 1)) (ne : p ≠ n ∧ p ≠ 0) :
      star (D p) * D (n - p) = 0 := by
    have le := Nat.le_of_lt_succ (Finset.mem_range.mp hp)
    rw [lower p (Nat.pos_of_ne_zero ne.2) (lt_of_le_of_ne le ne.1)]
    rw [star_zero, zero_mul]
  rw [Finset.sum_eq_add_of_mem n 0 (by simp) (by simp) (Nat.ne_of_gt hn) middle]
  simp only [Nat.sub_self, Nat.sub_zero, base, mul_one, star_one, one_mul]

/-- The summand in the derivative of the order n coefficient of V†V, apart from i. -/
private def dysonDefect (G : ℕ → ℝ → A) (p m q : ℕ) (t : ℝ) : A :=
  star (dysonCoeff G p t) * (star (G m t) - G m t) * dysonCoeff G q t

/-- Integrating the derivative gives the sum over p + m + q = n with m ≥ 1.
The outer pair is (p + m, q), so p ranges strictly below its first entry. -/
private theorem dyson_convolution (hn : 1 ≤ n) (Y : ℕ → ℝ → A) (s : ℝ) :
    let G := fun m ↦ generatorCoeff Y m s
    (∑ a ∈ Finset.antidiagonal n,
      star (dysonCoeff G a.1 (1 / 2)) * dysonCoeff G a.2 (1 / 2)) =
      I • ∑ a ∈ Finset.antidiagonal n, ∑ p ∈ Finset.range a.1,
        ∫ t in (-1 / 2 : ℝ)..(1 / 2), dysonDefect G p (a.1 - p) a.2 t := by
  intro G
  have hc (m : ℕ) : Continuous (G m) := entry_continuous Y m s
  let B (t : ℝ) (m : ℕ) := if m = 0 then 0 else G m t
  let D (t : ℝ) (q : ℕ) := dysonCoeff G q t
  let W (t : ℝ) (p : ℕ) := star (D t p)
  have dD (q : ℕ) (t : ℝ) : HasDerivAt (fun u ↦ D u q) ((-I) • conv (B t) (D t) q) t :=
    dyson_deriv Y s q t
  let Bstar (t : ℝ) (m : ℕ) := star (B t m)
  have dW (p : ℕ) (t : ℝ) : HasDerivAt (fun u ↦ W u p) (I • conv (W t) (Bstar t) p) t := by
    refine (dD p t).star.congr_deriv ?_
    simp only [conv, star_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
      star_sum, star_mul]
    exact congrArg (I • ·) (Finset.Nat.sum_antidiagonal_swap (n := p)
      (f := fun a ↦ W t a.1 * Bstar t a.2))
  let C (t : ℝ) := conv (W t) (D t) n
  let terms (a : ℕ × ℕ) (t : ℝ) :=
    ∑ p ∈ Finset.range a.1, dysonDefect G p (a.1 - p) a.2 t
  let F (t : ℝ) := I • ∑ a ∈ Finset.antidiagonal n, terms a t
  have derivative (t : ℝ) : HasDerivAt C (F t) t := by
    have triples : conv (conv (W t) (B t)) (D t) n = conv (W t) (conv (B t) (D t)) n := by
      simpa only [conv, PowerSeries.coeff_mul, PowerSeries.coeff_mk] using
        congrArg (PowerSeries.coeff n) (mul_assoc (PowerSeries.mk (W t))
          (PowerSeries.mk (B t)) (PowerSeries.mk (D t)))
    have prod : HasDerivAt C (∑ a ∈ Finset.antidiagonal n,
        ((I • conv (W t) (Bstar t) a.1) * D t a.2 +
          W t a.1 * ((-I) • conv (B t) (D t) a.2))) t :=
      HasDerivAt.fun_sum fun a _ ↦ (dW a.1 t).mul (dD a.2 t)
    refine prod.congr_deriv ?_
    calc
      _ = I • conv (conv (W t) (Bstar t)) (D t) n - I • conv (W t) (conv (B t) (D t)) n := by
        simp only [conv, Finset.sum_add_distrib, smul_mul_assoc, mul_smul_comm, ← Finset.smul_sum]
        rw [neg_smul, sub_eq_add_neg]
      _ = I • conv (conv (W t) (Bstar t - B t)) (D t) n := by
        rw [← triples]
        simp only [conv, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_mul, smul_sub]
      _ = F t := by
        refine congrArg (I • ·) (Finset.sum_congr rfl fun a _ ↦ ?_)
        rw [conv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
        simp only [Nat.sub_self, Pi.sub_apply, Bstar, B, if_true, star_zero, sub_zero,
          mul_zero, add_zero, Finset.sum_mul]
        exact Finset.sum_congr rfl fun p hp ↦ by
          rw [if_neg (Nat.sub_pos_of_lt (Finset.mem_range.mp hp)).ne']
          rfl
  have cont (p m q : ℕ) : Continuous (dysonDefect G p m q) :=
    ((dyson_continuous hc p).star.mul ((hc m).star.sub (hc m))).mul (dyson_continuous hc q)
  have ct (a : ℕ × ℕ) : Continuous (terms a) := continuous_finset_sum _ fun _ _ ↦ cont _ _ _
  have cf : Continuous F := (continuous_finset_sum _ fun a _ ↦ ct a).const_smul I
  have start : C (-1 / 2) = 0 := by
    obtain ⟨base, step⟩ := dysonCoeff_recursion Y s
    have initial (p : ℕ) (hp : 1 ≤ p) : D (-1 / 2) p = 0 := by
      change dysonCoeff (fun m ↦ generatorCoeff Y m s) p (-1 / 2) = 0
      rw [step p hp]
      simp
    change (∑ a ∈ Finset.antidiagonal n, star (D (-1 / 2) a.1) * D (-1 / 2) a.2) = 0
    rw [dyson_endpoints hn _ (base _) (fun p hp _ ↦ initial p hp)]
    rw [show D (-1 / 2) n = 0 from initial n hn, star_zero, zero_add]
  calc
    C (1 / 2) = ∫ t in (-1 / 2 : ℝ)..(1 / 2), F t := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ derivative t)
        (cf.intervalIntegrable ..), start, sub_zero]
    _ = _ := by
      unfold F
      rw [intervalIntegral.integral_smul,
        intervalIntegral.integral_finset_sum (fun a _ ↦ (ct a).intervalIntegrable ..)]
      refine congrArg (I • ·) (Finset.sum_congr rfl fun a _ ↦ ?_)
      exact intervalIntegral.integral_finset_sum
        (f := fun p ↦ dysonDefect G p (a.1 - p) a.2)
        (fun p _ ↦ (cont _ _ _).intervalIntegrable ..)

/-- The inverse sinc preserves adjoints because the cell average does. -/
private theorem star_inverse_sincAd {X : A} (hX : IsSelfAdjoint X)
    (unit : IsUnit (sincAd X)) (R : A) :
    star (Ring.inverse (sincAd X) R) = Ring.inverse (sincAd X) (star R) := by
  let Z := Ring.inverse (sincAd X) R
  apply (solve_average unit (star R) _).mp
  calc
    sincAd X (star Z) = star (sincAd X Z) := by
      rw [sincAd_eq_cellAvg, sincAd_eq_cellAvg, cellAvg, cellAvg]
      refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans
        ((starL ℝ : A ≃L[ℝ] A).toContinuousLinearMap.intervalIntegral_comp_comm
          ((continuous_conjH X Z).intervalIntegrable _ _))
      change conjH X (star Z) t = star (conjH X Z t)
      simp [conjH, star_evol hX, mul_assoc]
    _ = star R := congrArg star ((solve_average unit R Z).mpr rfl)

/-- Parts (ii) and (iii) hold simultaneously at every order. The endpoint values
in (i) remove the lower terms in the coefficient of V†V. -/
theorem corrections_jet_and_hermitian (n : ℕ) :
    HasJetFormula n (fun H : ℝ → A ↦ corrections H n) ∧
      ∀ H : ℝ → A, HasInverseAverage H → IsTimeDependentHamiltonian (corrections H n) := by
  induction n using Nat.caseStrongRecOn with
  | zero =>
    simp only [corrections_zero]
    exact ⟨reads_input 0, fun _ na ↦ na.herm⟩
  | ind q ih =>
    refine ⟨hasJetFormula_corrections_succ q (fun l hl ↦ (ih l hl).1), ?_⟩
    intro H na s hs
    let n := q + 1
    have hn : 1 ≤ n := Nat.succ_pos q
    let Y := before n (corrections H)
    let G (m : ℕ) := generatorCoeff Y m s
    let D (p : ℕ) := dysonCoeff G p (1 / 2)
    let R := dysonEndpoint Y n s
    have lower (p : ℕ) (hp : 1 ≤ p) (lt : p < n) : D p = 0 :=
      (congrFun (dysonCoeff_before hs lt) _).trans (dysonEndpoint_corrections_eq_zero na p hp s hs)
    have order : star R + R = 0 := by
      calc
        _ = ∑ a ∈ Finset.antidiagonal n, star (D a.1) * D a.2 :=
          (dyson_endpoints hn D ((dysonCoeff_recursion Y s).1 _) lower).symm
        _ = I • ∑ a ∈ Finset.antidiagonal n, ∑ p ∈ Finset.range a.1,
            ∫ t in (-1 / 2 : ℝ)..(1 / 2), dysonDefect G p (a.1 - p) a.2 t :=
          dyson_convolution hn Y s
        _ = 0 := by
          have truncated (l : ℕ) : IsTimeDependentHamiltonian (Y l) := by
            unfold Y before
            split
            · exact (ih l (Nat.le_of_lt_succ ‹l < n›)).2 H na
            exact fun _ _ ↦ IsSelfAdjoint.zero A
          have adj (m : ℕ) (t : ℝ) : star (G m t) = G m t :=
            (entry_herm (truncated 0) hs m (fun l _ ↦ truncated l) t).star_eq
          simp [dysonDefect, adj]
    have skew : star R = -R := eq_neg_of_add_eq_zero_left order
    rw [IsHamiltonian, IsHermitian, isSelfAdjoint_iff, correction_recursion H (Nat.succ_pos q)]
    rw [star_smul, star_inverse_sincAd (na.herm s hs) (na.nonAliased s hs), skew]
    rw [star_neg, Complex.star_def, Complex.conj_I, neg_neg, map_neg, smul_neg, neg_smul]

/-- The nth correction depends smoothly on H and its first n derivatives. -/
theorem reads_correction (n : ℕ) : HasJetFormula n (fun H : ℝ → A ↦ corrections H n) :=
  (corrections_jet_and_hermitian n).1

/-- The correction of order n has N − n continuous derivatives. -/
theorem correction_regular {H : ℝ → A} {N : ℕ} (na : HasInverseAverage H)
    (reg : ContDiffOn ℝ N H I₀) (n : ℕ) (hn : n ≤ N) :
      ContDiffOn ℝ (N - n : ℕ) (corrections H n) I₀ :=
  (reads_correction n).regular na reg hn

/-- Every correction of a smooth family is smooth. -/
theorem smooth_correction {F : ℝ → A} (na : HasInverseAverage F)
    (sm : ∀ k : ℕ, ContDiffOn ℝ k F I₀)
    (n k : ℕ) : ContDiffOn ℝ k (corrections F n) I₀ := by
  simpa using correction_regular na (sm (k + n)) n (by omega)

end

end ContinuousEvolutions
end
