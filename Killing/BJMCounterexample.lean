/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import Mathlib

/-!
# A counterexample to [BJM, Corollary `cor:deltaonPmubar`] at the zero-support boundary

Bringewatt–Jarret–Mooney (Proc. R. Soc. A 481:20240193) assume `P_S λ⃗ ≠ 0` and set the Cheeger ratio `h = 0` when
`⟨λ⃗, P_S̄ λ⃗⟩ = 0` (their Definition 2.1). Their Corollary `cor:deltaonPmubar` claims `‖Δ P_μ̄‖ ≤ √(hκ)`, by "the same
proof under interchange of S and S̄" — which needs `P_S̄ λ⃗ ≠ 0`. On `ℂ⁴ = S ⊕ S̄`, `S = span(e₀, e₁)`, take

  `H = diag(0, 2, 1, 3)` (block diagonal), `Δ = e₁e₂⋆ + e₂e₁⋆` (block antidiagonal), `A = H + Δ`.

Then `A ⪰ 0` with `⟨v, Av⟩ = |v₁|² + |v₁ + v₂|² + 3|v₃|²`, so `λ = 0` is the unique smallest eigenvalue with
eigenvector `e₀ ∈ S` (`P_S̄ λ⃗ = 0`, hence `h = 0`); the ground projection of `H_S̄` is `P_μ̄ = e₂e₂⋆`; and
`Δ P_μ̄ = e₁e₂⋆ ≠ 0 = √(hκ)`. Found by the relax-tighten referees (analysis/relax-tighten/prsa-leak, obstruction O1);
the repair is the two-sided support hypothesis `P_S̄ λ⃗ ≠ 0`.
-/

@[expose] public section

open Matrix

namespace Killing.BJM

/-- `H = diag(0, 2, 1, 3)`. -/
def H : Matrix (Fin 4) (Fin 4) ℂ := diagonal ![0, 2, 1, 3]

/-- `Δ = e₁e₂⋆ + e₂e₁⋆`. -/
def Δ : Matrix (Fin 4) (Fin 4) ℂ := single 1 2 1 + single 2 1 1

/-- `P_S = e₀e₀⋆ + e₁e₁⋆`. -/
def PS : Matrix (Fin 4) (Fin 4) ℂ := diagonal ![1, 1, 0, 0]

/-- `P_μ̄ = e₂e₂⋆`, the ground projection of `H` on `S̄ = span(e₂, e₃)` (eigenvalues `1 < 3`). -/
def Pν : Matrix (Fin 4) (Fin 4) ℂ := single 2 2 1

theorem H_comm_PS : H * PS = PS * H := by
  simp [H, PS, diagonal_mul_diagonal, mul_comm]

theorem PS_Δ_PS : PS * Δ * PS = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [PS, Δ, Matrix.mul_apply, Fin.sum_univ_four, single_apply]

theorem PSbar_Δ_PSbar : (1 - PS) * Δ * (1 - PS) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [PS, Δ, Matrix.mul_apply, single_apply, one_apply, diagonal_apply]

/-- `e₀` is in the kernel of `A = H + Δ`. -/
theorem A_e0 : (H + Δ) *ᵥ ![1, 0, 0, 0] = 0 := by
  ext i; fin_cases i <;> simp [H, Δ, mulVec, dotProduct, Fin.sum_univ_four, single_apply]

/-- `e₀` has no component in `S̄`. -/
theorem PSbar_e0 : (1 - PS) *ᵥ ![1, 0, 0, 0] = 0 := by
  ext i; fin_cases i <;> simp [PS, mulVec, dotProduct, one_apply, diagonal_apply]

/-- `⟨v, Av⟩ = |v₁|² + |v₁ + v₂|² + 3|v₃|²`: `A ⪰ 0`, and `⟨v, Av⟩ = 0` forces `v ∈ span e₀`. -/
theorem quad (v : Fin 4 → ℂ) :
    (star v ⬝ᵥ (H + Δ) *ᵥ v).re = Complex.normSq (v 1) + Complex.normSq (v 1 + v 2) + 3 * Complex.normSq (v 3) := by
  simp only [H, Δ, mulVec, dotProduct, Fin.sum_univ_four, add_apply, diagonal_apply, single_apply, Pi.star_apply]
  simp [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im]
  ring

/-- **The corollary fails**: `Δ P_μ̄ ≠ 0`, while `h = 0` makes its bound `√(hκ) = 0`. -/
theorem Δ_Pν_ne_zero : Δ * Pν ≠ 0 := by
  intro h
  have := congrFun (congrFun h 1) 2
  simp [Δ, Pν, Matrix.mul_apply, single_apply] at this

end Killing.BJM
