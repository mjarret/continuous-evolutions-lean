/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Matching.Dyson

/-!
# The contribution of the new correction to the Dyson coefficient
-/

public section
namespace ContinuousEvolutions
open Complex Set

variable {A : Type*} [CStarAlgebra A] {Y : ℕ → ℝ → A} {s : ℝ} {m n : ℕ}

/-- Setting Yₙ and higher orders to zero leaves the generator coefficients of order below n
unchanged. -/
private theorem generatorCoeff_before (hs : s ∈ Icc 0 1) (hm : m < n) :
    generatorCoeff (before n Y) m s = generatorCoeff Y m s :=
  entry_congr hs (fun t _ ↦ congrFun (if_pos (Nat.zero_lt_of_lt hm)) t)
    fun _ hl t _ ↦ congrFun (if_pos ((Finset.mem_Icc.mp hl).2.trans_lt hm)) t

/-- Setting Yₙ and higher orders to zero leaves the lower Dyson coefficients unchanged. -/
theorem dysonCoeff_before (hs : s ∈ Icc 0 1) (hm : m < n) :
    dysonCoeff (fun l ↦ generatorCoeff (before n Y) l s) m =
      dysonCoeff (fun l ↦ generatorCoeff Y l s) m :=
  dyson_congr m fun _ _ le ↦ generatorCoeff_before hs (le.trans_lt hm)

/-- Only the term (l,j) = (n,0) of the nth generator coefficient contains Yₙ. -/
private theorem generatorCoeff_sub_before (hn : 1 ≤ n) (τ : ℝ) :
    generatorCoeff Y n s τ - generatorCoeff (before n Y) n s τ =
      NormedSpace.exp ((τ * I : ℂ) • adjointMap (Y 0 s)) (Y n s) := by
  have same (l : ℕ) (hl : l ∈ Finset.range n) : before n Y l = Y l :=
    if_pos (Finset.mem_range.mp hl)
  rw [generatorCoeff, generatorCoeff, show before n Y 0 = Y 0 from if_pos hn, ← map_sub]
  simp +contextual [taylorCoeff_eq_sum, Finset.sum_range_succ, same,
    show before n Y n = 0 from if_neg (lt_irrefl n)]

/-- In the difference of the two Dyson recursions only the term m = n remains.
The change in the generator coefficient multiplies D₀. -/
theorem dysonEndpoint_sub_before (hs : s ∈ Icc 0 1) (hn : 1 ≤ n) :
    dysonEndpoint Y n s - dysonEndpoint (before n Y) n s =
      (-I) • ∫ τ in (-1 / 2 : ℝ)..(1 / 2),
        NormedSpace.exp ((τ * I : ℂ) • adjointMap (Y 0 s)) (Y n s) *
          dysonCoeff (fun m ↦ generatorCoeff Y m s) 0 τ := by
  let Z := before n Y
  rw [dysonEndpoint, dysonEndpoint, (dysonCoeff_recursion Y s).2 n hn,
    (dysonCoeff_recursion Z s).2 n hn, ← smul_sub, ← Finset.sum_sub_distrib]
  refine congrArg ((-I) • ·) ?_
  rw [Finset.sum_eq_single_of_mem n (Finset.right_mem_Icc.mpr hn)]
  · dsimp only [Z]
    rw [Nat.sub_self, dysonCoeff_before hs hn]
    have cont (F : ℕ → ℝ → A) : Continuous fun u ↦
        generatorCoeff F n s u * dysonCoeff (fun l ↦ generatorCoeff Y l s) 0 u :=
      (entry_continuous F n s).mul
        (dyson_continuous (fun l ↦ entry_continuous Y l s) 0)
    rw [← intervalIntegral.integral_sub ((cont Y).intervalIntegrable ..)
      ((cont Z).intervalIntegrable ..)]
    exact intervalIntegral.integral_congr fun τ _ ↦ by rw [← sub_mul, generatorCoeff_sub_before hn]
  · intro m hm ne
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hm
    dsimp only [Z]
    rw [generatorCoeff_before hs (lt_of_le_of_ne hi ne),
      dysonCoeff_before hs (Nat.sub_lt hn lo), sub_self]

/-- **Equation (3.13)**. The nth Dyson coefficient is linear in the new correction
up to the remainder obtained by setting Yₙ and all later corrections to zero.
The later corrections do not occur in 𝒟ₙ. -/
theorem dysonEndpoint_eq_sincAd_add {Y : ℕ → ℝ → A} {s : ℝ}
    (hs : s ∈ Icc 0 1) {n : ℕ} (hn : 1 ≤ n) :
    dysonEndpoint Y n s = (-I) • sincAd (Y 0 s) (Y n s) +
      dysonEndpoint (before n Y) n s := by
  apply sub_eq_iff_eq_add.mp
  calc
    _ = (-I) • ∫ τ in (-1 / 2 : ℝ)..(1 / 2),
        NormedSpace.exp ((τ * I : ℂ) • adjointMap (Y 0 s)) (Y n s) :=
      by simpa only [(dysonCoeff_recursion Y s).1, mul_one] using
        dysonEndpoint_sub_before (Y := Y) hs hn
    _ = (-I) • sincAd (Y 0 s) (Y n s) := by
      rw [← ContinuousLinearMap.intervalIntegral_apply
        ((continuous_exp_adjointMap _).intervalIntegrable ..), integral_exp_adjointMap]

/-- **Equation (3.14)**. Applying the inverse sinc to the remainder with orders n
and higher set to zero gives the nth correction after multiplication by −i. -/
theorem correction_recursion (H : ℝ → A) {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    corrections H n s = (-I) • Ring.inverse (sincAd (H s))
      (dysonEndpoint (before n (corrections H)) n s) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [corrections]
  rfl

/-- **Lemma 3.6 (i)**. Substituting the correction in the Dyson difference cancels
every positive order at the right endpoint. -/
theorem dysonEndpoint_corrections_eq_zero {H : ℝ → A} (na : HasInverseAverage H)
    (n : ℕ) (hn : 1 ≤ n) (s : ℝ) (hs : s ∈ Icc 0 1) :
    dysonEndpoint (corrections H) n s = 0 := by
  rw [dysonEndpoint_eq_sincAd_add hs hn, corrections_zero, correction_recursion H hn,
    map_smul, (solve_average (na.nonAliased s hs) _ _).mpr rfl]
  simp [smul_smul]

end ContinuousEvolutions
