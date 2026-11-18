/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersLinearExplicit
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.RingTheory.Derivation.Lie

/-!
# Target G2: the jet-space operators of the local antiderivative (polynomial jets)

linear-identity.tex, Theorem `thm:antideriv`, on the algebra of polynomial differential expressions in one scalar jet
`u_0, u_1, u_2, …` (`MvPolynomial ℕ ℚ`, `X k = u_k`):

* `jD` the total derivative (`u_k ↦ u_{k+1}`), `jW` the weight (`u_k ↦ k u_k`), `jf` the index lowering
  (`u_k ↦ −k(k−1)/2 · u_{k−1}`), all derivations;
* `jet_comm_Df`: `[jD, jf] = jW`; `jet_comm_Wf`: `[jW, jf] = −jf`;
* `jW_monomial`, `coeff_jW`: `jW` multiplies the monomial `u^s` by its weight `Σ_k k s_k ≥ 0`;
* `jet_antideriv`: every expression `x` of weight `m ≥ 1` (`jW x = m x`) is
  `x = −Σ_{r ≤ m} β_r jD^r jf^{r+1}(jD x)`, `β_r = 2^{r+1}(2m−r−1)!/((r+1)!(2m)!)`.

This realizes the hypotheses of `sl2_antideriv_of_nilpotent` on actual jets (here scalar, polynomial in every `u_k`); the
matrix-valued jets with coefficients smooth in `u_0`, on which the diagonal of `Φ_m` lives, are paper.
-/

@[expose] public section

set_option linter.style.longLine false

open MvPolynomial

noncomputable section

namespace RoundedClocksExt

/-- The polynomial jet algebra in one scalar variable: `X k = u_k`. -/
abbrev Jet := MvPolynomial ℕ ℚ

/-- The total derivative `u_k ↦ u_{k+1}`. -/
def jD : Derivation ℚ Jet Jet := mkDerivation ℚ (fun k ↦ X (k + 1))

/-- The derivative weight `u_k ↦ k u_k`. -/
def jW : Derivation ℚ Jet Jet := mkDerivation ℚ (fun k ↦ (k : ℚ) • X k)

/-- The coefficient of the index lowering. -/
def jfc (k : ℕ) : ℚ := -((k : ℚ) * ((k : ℚ) - 1) / 2)

/-- The index lowering `u_k ↦ −k(k−1)/2 · u_{k−1}`. -/
def jf : Derivation ℚ Jet Jet := mkDerivation ℚ (fun k ↦ jfc k • X (k - 1))

theorem jfc_zero : jfc 0 = 0 := by simp [jfc]
theorem jfc_one : jfc 1 = 0 := by simp [jfc]

/-- `[D, f] = W`. -/
theorem jet_comm_Df : ⁅jD, jf⁆ = jW := by
  refine MvPolynomial.derivation_ext fun k ↦ ?_
  rw [Derivation.commutator_apply]
  simp only [jD, jf, jW, mkDerivation_X, Derivation.map_smul]
  rcases k with _ | n
  · simp [jfc_zero, jfc_one]
  · simp only [Nat.add_sub_cancel, mkDerivation_X, Derivation.map_smul]
    rw [← sub_smul]
    congr 1
    simp only [jfc]; push_cast; ring

/-- `[W, f] = −f`. -/
theorem jet_comm_Wf : ⁅jW, jf⁆ = -jf := by
  refine MvPolynomial.derivation_ext fun k ↦ ?_
  rw [Derivation.commutator_apply, Derivation.neg_apply]
  simp only [jf, jW, mkDerivation_X, Derivation.map_smul, smul_smul]
  rcases k with _ | n
  · simp [jfc_zero]
  · simp only [Nat.add_sub_cancel, mkDerivation_X, Derivation.map_smul, smul_smul]
    rw [← sub_smul, ← neg_smul]
    congr 1
    push_cast; ring

theorem jet_Df (v : Jet) : jD (jf v) - jf (jD v) = jW v := by
  rw [← Derivation.commutator_apply, jet_comm_Df]

theorem jet_Wf (v : Jet) : jW (jf v) = jf (jW v) - jf v := by
  have h := congrArg (fun δ : Derivation ℚ Jet Jet ↦ δ v) jet_comm_Wf
  simp only [Derivation.commutator_apply, Derivation.neg_apply] at h
  rw [← sub_eq_zero, sub_sub_eq_add_sub, add_sub_right_comm, h]; abel

/-- The weight of a monomial. -/
def jwt (s : ℕ →₀ ℕ) : ℚ := s.sum fun i k ↦ (i : ℚ) * k

theorem jwt_nonneg (s : ℕ →₀ ℕ) : 0 ≤ jwt s :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem jW_monomial (s : ℕ →₀ ℕ) (r : ℚ) : jW (monomial s r) = jwt s • monomial s r := by
  rw [jW, mkDerivation_monomial]
  have hterm : ∀ i ∈ s.support, monomial (s - Finsupp.single i 1) ((s i : ℕ) : ℚ) • ((i : ℚ) • (X i : Jet))
      = ((i : ℚ) * s i) • monomial s (1 : ℚ) := by
    intro i hi
    have hle : Finsupp.single i 1 ≤ s := by
      rw [Finsupp.single_le_iff]; exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
    rw [smul_eq_mul, mul_smul_comm, X, monomial_mul, tsub_add_cancel_of_le hle, mul_one, smul_monomial,
      smul_monomial]
    simp [mul_comm]
  rw [Finsupp.sum, Finset.sum_congr rfl hterm, ← Finset.sum_smul, smul_monomial, smul_monomial, smul_monomial]
  congr 1
  simp [jwt, Finsupp.sum, mul_comm]

theorem coeff_jW (y : Jet) (t : ℕ →₀ ℕ) : coeff t (jW y) = jwt t * coeff t y := by
  induction y using MvPolynomial.induction_on' with
  | monomial s r =>
    rw [jW_monomial, coeff_smul, coeff_monomial]
    split_ifs with h
    · subst h; simp
    · simp
  | add p q hp hq => rw [map_add, coeff_add, coeff_add, hp, hq, mul_add]

/-- An expression of negative weight vanishes. -/
theorem jet_eq_zero_of_jW_eq_neg {y : Jet} (hy : jW y = (-1 : ℚ) • y) : y = 0 := by
  ext t
  have h := congrArg (coeff t) hy
  rw [coeff_jW, coeff_smul] at h
  have hpos : jwt t + 1 ≠ 0 := by linarith [jwt_nonneg t]
  have : (jwt t + 1) * coeff t y = 0 := by rw [add_mul, h]; simp
  simpa [hpos] using this

/-- **The local antiderivative on polynomial jets.** Every expression `x` of derivative weight `m ≥ 1` is recovered
from its total derivative: `x = −Σ_{r ≤ m} β_r D^r f^{r+1}(D x)`, `β_r = 2^{r+1}(2m−r−1)!/((r+1)!(2m)!)`. -/
theorem jet_antideriv {x : Jet} {m : ℕ} (hm : 1 ≤ m) (hx : jW x = (m : ℚ) • x) :
    x = -∑ r ∈ Finset.range (m + 1),
      ((2 : ℚ) ^ (r + 1) * ((2 * m - r - 1).factorial : ℚ) / (((r + 1).factorial : ℚ) * ((2 * m).factorial : ℚ)))
        • (⇑jD)^[r] ((⇑jf)^[r + 1] (jD x)) := by
  -- weights along the lowering
  have hW : ∀ j : ℕ, jW ((⇑jf)^[j] x) = ((m : ℚ) - j) • (⇑jf)^[j] x := by
    intro j
    induction j with
    | zero => simp [hx]
    | succ j ih =>
      rw [Function.iterate_succ_apply', jet_Wf, ih, Derivation.map_smul]
      push_cast
      module
  have hnil : (⇑jf)^[m + 1] x = 0 := by
    refine jet_eq_zero_of_jW_eq_neg ?_
    rw [hW (m + 1)]
    congr 1
    push_cast; ring
  have hb := beta_closed (𝕜 := ℚ) hm
  refine sl2_antideriv_of_nilpotent (D := (jD : Jet →ₗ[ℚ] Jet)) (f := (jf : Jet →ₗ[ℚ] Jet)) (W := (jW : Jet →ₗ[ℚ] Jet))
    jet_Df jet_Wf hx _ ?_ m ?_ hnil
  · exact hb.1
  · intro r hr
    exact hb.2 r (by omega)

end RoundedClocksExt
