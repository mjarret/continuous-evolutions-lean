/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module

public import ContinuousEvolutions.Definitions.CorrectedEvolution
public import ContinuousEvolutions.Definitions.AdjointMap

/-!
# The approximate evolution
-/

@[expose] public noncomputable section

namespace ContinuousEvolutions
open Complex (I)
variable {A : Type*} [CStarAlgebra A]
variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

/-- **Definition 3.4**. The generator coefficient of order m in the rotating frame. -/
def generatorCoeff (Y : ℕ → ℝ → A) (m : ℕ) (s τ : ℝ) : A :=
  NormedSpace.exp ((τ * I : ℂ) • adjointMap (Y 0 s)) (taylorCoeff Y m s τ)

/-- **Definition 3.4**. The generator of the approximate evolution. -/
def truncatedGenerator (Y : ℕ → ℝ → A) (K : ℕ) (T s τ : ℝ) : A :=
  ∑ m ∈ Finset.Icc 1 (K - 1), (1 / T) ^ m • generatorCoeff Y m s τ

/-- **Definition 3.4**. The approximate evolution starts at −1/2. -/
def approximateEvolution (Y : ℕ → ℝ → A) (K : ℕ) (T s : ℝ) : ℝ → A :=
  evolution (truncatedGenerator Y K T s) (-1 / 2) (1 / 2)

/-- **Definition 3.4**. The Dyson coefficients start at one. Each positive order integrates
the products of generator coefficients with lower Dyson coefficients. -/
def dysonCoeff (g : ℕ → ℝ → B) : ℕ → ℝ → B
  | 0 => fun _ ↦ 1
  | q + 1 => fun τ ↦ (-I) • ∫ σ in (-1 / 2 : ℝ)..τ,
      ∑ m ∈ Finset.range (q + 1), g (m + 1) σ * dysonCoeff g (q - m) σ
decreasing_by omega

/-- The Dyson coefficient at the right endpoint of the unit. -/
def dysonEndpoint (Y : ℕ → ℝ → A) (q : ℕ) (s : ℝ) : A :=
  dysonCoeff (fun m τ ↦ generatorCoeff Y m s τ) q (1 / 2)

/-- The evolution over one unit in the frame rotating with H(s). -/
def rotatingEvolution (Y : ℕ → ℝ → A) (K T : ℕ) (s τ : ℝ) : A :=
  star (evol (Y 0 s) τ) *
    evolutionBetween (correctedEvolution Y K T) (T * s + τ) (T * s - 1 / 2) *
    star (evol (Y 0 s) (1 / 2))

end ContinuousEvolutions
end
