/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module

public import ContinuousEvolutions.Definitions.Evolution

/-!
# Samples and their product
-/

@[expose] public noncomputable section

namespace ContinuousEvolutions
variable {A : Type*} [CStarAlgebra A] {R : Type*}

/-- **Definition 2.2**. The sample at s is the unit-time evolution of H(s). -/
abbrev sample (H : ℝ → A) (s : ℝ) : A := evol (H s) 1

/-- The ordered product `A (n-1) * ... * A 0` (later factors on the left). -/
def orderedProd [One R] [Mul R] : (n : ℕ) → (Fin n → R) → R
  | 0, _ => 1
  | n + 1, A => A (Fin.last n) * orderedProd n (fun j ↦ A j.castSucc)

/-- **Definition 2.2**. The product of the samples, with later factors on the left. -/
abbrev product [One R] [Mul R] (W : ℝ → R) (T : ℕ) : R :=
  orderedProd T (fun j ↦ W ((j.val : ℝ) / T))

/-- **Definition 2.2**. The product without the first sample, one if T = 1. -/
abbrev interiorProduct [One R] [Mul R] (W : ℝ → R) (T : ℕ) : R :=
  orderedProd (T - 1) (fun j ↦ W ((j.val + 1 : ℝ) / T))

end ContinuousEvolutions
end
