/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module

public import ContinuousEvolutions.Corrections.Jets
public import ContinuousEvolutions.Definitions.TaylorExpansion

/-!
# The formulas for Taylor polynomials
-/

public section
namespace ContinuousEvolutions
open Finset TaylorNorm
local notation "I₀" => Set.Icc (0 : ℝ) 1

/-- **Definition 4.2**. A Taylor polynomial in z = 1/T and x has continuous coefficients on [0,1].
The greatest power of z is k = K − 1 and x has weight r = 2κK/T₀. Multiplication
and T⁻¹ ∂ₓ, which differentiates in x and divides by T, drop all terms with n ≥ K or n + j > K. -/
theorem taylorPolynomial_spec {A : Type*} [CStarAlgebra A] {S : JetScale} {K : ℕ} {κ T₀ : ℝ}
    (scale : HasOrderAndTimeScale S K T₀ κ) (f g : TaylorPolynomial S A) :
    (∀ n j : ℕ, (f * g).coeff (n, j) = if n < K ∧ n + j ≤ K then
      ∑ m ∈ range (n + 1), ∑ l ∈ range (j + 1),
        f.coeff (m, l) * g.coeff (n - m, j - l) else 0) ∧
    (‖f‖ = ∑ n ∈ range K, (T₀ ^ n)⁻¹ * (K * ‖f.coeff (n, 0)‖ +
      ∑ j ∈ Icc 1 (K - n), (2 * κ * K / T₀) ^ j * ‖f.coeff (n, j)‖)) ∧
    (∀ n < K, Jet.normUpTo n f = ∑ m ∈ range (n + 1), (T₀ ^ m)⁻¹ * (K * ‖f.coeff (m, 0)‖ +
      ∑ j ∈ Icc 1 (K - m), (2 * κ * K / T₀) ^ j * ‖f.coeff (m, j)‖)) ∧
    (∀ n j : ℕ, (Jet.d (A := C(I₀, A)) S f).coeff (n, j) =
      if 1 ≤ n ∧ n < K ∧ n + j ≤ K then ((j : ℝ) + 1) • f.coeff (n - 1, j + 1) else 0) := by
  obtain ⟨order, time, hr⟩ := scale
  subst K T₀
  refine ⟨?_, by rw [Jet.norm_eq_sum, hr], fun n hn ↦ by rw [Jet.normUpTo_eq_sum hn, hr], ?_⟩
  · intro n j
    simp only [Nat.lt_succ_iff]
    split
    · next hp => exact Jet.coeff_mul f g (mem_tri.mpr hp)
    · next hp => exact dif_neg (mt mem_tri.mp hp)
  · rintro (_ | n) j
    · simpa using Jet.coeff_d_zero f j
    split
    · next h => exact Jet.coeff_d f (mem_tri.mpr ⟨Nat.le_of_lt_succ h.2.1, h.2.2⟩)
    · next h =>
        exact dif_neg fun hp ↦ h ⟨Nat.succ_pos _, Nat.lt_succ_of_le (mem_tri.mp hp).1,
          (mem_tri.mp hp).2⟩

end ContinuousEvolutions
