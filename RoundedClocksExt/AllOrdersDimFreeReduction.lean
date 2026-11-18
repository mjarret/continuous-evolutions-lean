/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersUniform

/-!
# Item (13c): reduction of dimension-free constants to bounds on the corrections

The constant `thmAllConst K A` of Theorem 1 (`thm_all_uniform_of_bounds`) depends only on the order `K` and on a
bound `A` for the first `K + 1` derivatives of `H` and of `Φ₁, …, Φ_K`; it does not involve the dimension.
`thm_all_dimFree_of_bounds` records this: one constant serves every dimension `d` and every non-aliased family
whose derivatives, and those of its corrections, are bounded by `A`. Dimension-free constants under non-aliasing
(item 13c) therefore reduce exactly to dimension-free `C^{K+1}` bounds on `Φ₁, …, Φ_K`; the zeroth-order bound
for `Φ₁` is `exists_dimFree_PhiOn_one_bound` (`AllOrdersDimFree.lean`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

/-- **Theorem 1 with a dimension-free constant, given dimension-free bounds on the corrections.** For every `K`
and `A` there is `C` (chosen before `d`, `H` and `T`) such that for every dimension `d`, every `C^∞` Hermitian
non-aliased family `H` on `[0, 1]` whose first `K + 1` derivatives and those of `Φ₁, …, Φ_K` are bounded by `A`,
every integer `T ≥ 2` and every evolution `U` of `H_K(t/T)`, the bounds of Theorem 1 hold with `C`. -/
theorem thm_all_dimFree_of_bounds (K : ℕ) (A : ℝ) :
    ∃ C : ℝ, ∀ (d : ℕ) (H : ℝ → Matrix (Fin d) (Fin d) ℂ),
      (∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) → (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s))) →
      ContDiffOn ℝ ∞ H (Icc 0 1) →
      (∀ j ≤ K + 1, ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin j H (Icc 0 1) y‖ ≤ A) →
      (∀ n ∈ Finset.Icc 1 K, ∀ j ≤ K + 1, ∀ y ∈ Icc (0 : ℝ) 1,
        ‖iteratedDerivWithin j (PhiOn (Icc 0 1) H n) (Icc 0 1) y‖ ≤ A) →
      ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → Matrix (Fin d) (Fin d) ℂ,
        IsEvolution (fun t ↦ corrGen H (PhiOn (Icc 0 1) H) K (1 / T) (t / T)) U 0 T →
        ‖orderedProd (T - 1) (fun j ↦ evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) -
            U ((T : ℝ) - 1 / 2) * star (U (1 / 2))‖ ≤ C / T ^ K ∧
          ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) -
            (evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T))) * U T *
              (star (U (1 / 2)) * evol (H 0) (1 / 2))‖ ≤ C / T ^ K ∧
          ‖star (U (1 / 2)) * evol (H 0) (1 / 2) - 1‖ ≤ C / T ∧
          ‖evol (H 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T)) - 1‖ ≤ C / T :=
  ⟨thmAllConst K A, fun _d H hH hunit hsm hA hAΦ ↦
    thm_all_uniform_of_bounds (Set.univ : Set Unit) (fun _ ↦ H) (fun _ _ ↦ hH) (fun _ _ ↦ hunit)
      (fun _ _ ↦ hsm) K (fun _ _ ↦ hA) (fun _ _ ↦ hAΦ) () (Set.mem_univ _)⟩

end RoundedClocksExt
