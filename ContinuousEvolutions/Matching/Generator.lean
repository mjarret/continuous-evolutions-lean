/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Matching.Regularity

/-!
# The approximate evolution and its Dyson series
-/

@[expose] public noncomputable section
namespace ContinuousEvolutions
open Complex Set

local notation "𝕁" => Icc (-1 / 2 : ℝ) (1 / 2)
local notation "I₀" => Icc (0 : ℝ) 1

variable {A : Type*} [CStarAlgebra A]

/-- The Dyson series converges absolutely and uniformly to the
approximate evolution on the centered unit. -/
theorem hasSum_approximateEvolution {H : ℝ → A} {Y : ℕ → ℝ → A} {K : ℕ} {s : ℝ}
    (herm : IsTimeDependentHamiltonian H) (hy : IsCorrections H Y K) (hs : s ∈ I₀) (T : ℝ) :
    let G := before K (fun m ↦ generatorCoeff Y m s)
    (∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      HasSum (fun q ↦ (1 / T) ^ q • dysonCoeff G q τ) (approximateEvolution Y K T s τ)) ∧
    ∃ c : ℕ → ℝ, Summable c ∧ ∀ q, ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      ‖(1 / T) ^ q • dysonCoeff G q τ‖ ≤ c q := by
  have cut : dysonCoeff (before K (fun m ↦ generatorCoeff Y m s)) =
      dysonCoeff (before (K - 1 + 1) (fun m ↦ generatorCoeff Y m s)) := by
    funext n
    refine dyson_congr n fun m hm _ ↦ ?_
    unfold before
    split_ifs <;> first | rfl | omega
  dsimp only
  rw [cut]
  obtain ⟨⟨V, path, series, uniform⟩, _⟩ := dyson_series (Y := Y) (K := K - 1)
    (by rw [hy.1]; exact herm) hy.2.1 hs (1 / T)
  have cont : ContinuousOn (truncatedGenerator Y K T s) 𝕁 :=
    (continuous_truncatedGenerator Y K T s).continuousOn
  have adj (t : ℝ) (_ : t ∈ 𝕁) := isHamiltonian_truncatedGenerator herm hy hs T t
  have gen : IsEvolution (truncatedGenerator Y K T s) V (-1 / 2) (1 / 2) := path.isEvolution
  have eq := gen.unique (isEvolution_evolution cont) adj
  refine ⟨fun τ hτ ↦ ?_, uniform⟩
  rw [approximateEvolution, ← eq hτ]
  exact series τ hτ

/-- **Definition 3.4**. The truncated generator is Hermitian. Its unitary evolution
satisfies the integral equation and is the absolutely and uniformly convergent Dyson
series. Below order K the Dyson recursion uses only the retained coefficients. -/
theorem generator_properties {K : ℕ} (T : ℝ)
    {H : ℝ → A} (herm : IsTimeDependentHamiltonian H)
    {Y : ℕ → ℝ → A} (hy : IsCorrections H Y K) {s : ℝ} (hs : s ∈ I₀) :
    let B := fun m ↦ taylorCoeff Y m s
    let G := fun m ↦ generatorCoeff Y m s
    let P := truncatedGenerator Y K T s
    let V := approximateEvolution Y K T s
    let d := dysonCoeff (before K G)
    (∀ m, cellL1 (G m) = alpha Y s m) ∧
    IsUnitaryPath P V (-1 / 2) (1 / 2) ∧
    (∀ τ ∈ 𝕁, V τ = 1 - I • ∫ u in (-1 / 2 : ℝ)..τ, P u * V u) ∧
    P = (∑ m ∈ Finset.Icc 1 (K - 1), (1 / T) ^ m • G m) ∧
    (∀ τ ∈ 𝕁, HasSum (fun q ↦ (1 / T) ^ q • d q τ) (V τ)) ∧
    (∃ c : ℕ → ℝ, Summable c ∧ ∀ q, ∀ τ ∈ 𝕁, ‖(1 / T) ^ q • d q τ‖ ≤ c q) ∧
    ∀ τ ∈ 𝕁,
      (∀ m ∈ Finset.Icc 1 (K - 1), G m τ =
        NormedSpace.exp ((τ * I : ℂ) • adjointMap (H s)) (B m τ) ∧
        ‖G m τ‖ = ‖B m τ‖ ∧ IsHermitian (G m τ)) ∧
      (∀ q : ℕ, q < K → d q τ = (if q = 0 then 1 else 0) - I • ∑ m ∈ Finset.Icc 1 q,
        ∫ u in (-1 / 2 : ℝ)..τ, G m u * d (q - m) u) ∧
      IsHamiltonian (P τ) ∧ V τ ∈ unitary A := by
  intro B G P V d
  have norm (m : ℕ) (τ : ℝ) : ‖G m τ‖ = ‖B m τ‖ := by
    simp only [G, generatorCoeff, exp_adjointMap_eq_conjH, hy.1, norm_conjH (herm s hs), B]
  have path := approximateEvolution_path herm hy hs T
  obtain ⟨series, uniform⟩ := hasSum_approximateEvolution herm hy hs T
  have same (q : ℕ) (hq : q < K) : d q = dysonCoeff G q :=
    dyson_congr q fun m _ hm ↦ if_pos (hm.trans_lt hq)
  refine ⟨fun m ↦ intervalIntegral.integral_congr fun t _ ↦ norm m t, path,
    fun _ ↦ path.integral (continuous_truncatedGenerator Y K T s).continuousOn,
    ?_, series, uniform, fun τ hτ ↦
    ⟨?_, ?_, isHamiltonian_truncatedGenerator herm hy hs T τ, path.2.2.1 τ hτ⟩⟩
  · funext u
    simp only [P, truncatedGenerator, G, Finset.sum_apply, Pi.smul_apply]
  · intro m hm
    refine ⟨by simp only [G, generatorCoeff, hy.1, B], norm m τ, ?_⟩
    exact entry_herm (Y := Y) (by rw [hy.1]; exact herm) hs m
      (fun l hl ↦ hy.2.1 l (Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hm).2 hl)) τ
  · intro q hq
    obtain ⟨start, step⟩ := dysonCoeff_recursion Y s
    rw [same q hq]
    by_cases zero : q = 0
    · subst q
      simp [G, start]
    rw [if_neg zero, zero_sub, ← neg_smul, step _ (Nat.pos_of_ne_zero zero)]
    refine congrArg ((-I) • ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
    rw [same (q - m) ((Nat.sub_le ..).trans_lt hq)]

end ContinuousEvolutions
end
