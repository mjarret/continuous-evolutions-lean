/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersNormalFormDuhamel
public import RoundedClocksExt.AllOrdersCorDat

/-!
# Item (15a): the normal-form gauge vanishes where the frame generator is flat

normalform.tex, Theorem `thm:nf` (flatness clause). If every correction `L_n` (`n ≥ 1`) of the frame generator
`D + Σ εⁿ L_n` is flat at `s₀ ∈ [0, 1]` (all derivatives of order `≥ 0` vanish, one-sided at the ends), then every
residual `R_n`, gauge term `X_n` and diagonal term `Γ_n` of the recursion (`nfRes`, `nfX`, `nfΓ`) is flat at `s₀`;
in particular `X_n(s₀) = 0`, so `G_T(s₀) = 1 + Σ T^{-n} X_n(s₀) = 1`. No flatness of the eigenvalues is needed:
every term of `R_n` carries a factor `L_m` or `X_k`, `k < n`, and `X_n = −ad_D⁻¹((1 − Π₀) R_n)` is a smooth
coefficient times entries of `R_n`.

* `flatAt_mul_left`, `flatAt_mul_right`: a smooth matrix function times a flat one is flat (Leibniz bound).
* `flatAt_homSolve`: `−ad_D⁻¹((1 − Π₀) R)` is flat where `R` is (under the gap).
* `nf_flat`: the flatness clause; `nfX_eq_zero_of_flat`: `X_n(s₀) = 0`; `nfGauge_eq_one_of_flat`: `G_T(s₀) = 1`.
* `nf_evolution_flat`: with the generator flat at both ends, the evolution `Z` of `T(D + Σ T^{-n} L_n)` is within
  `M T^{-K}` of the diagonal evolution `Ψ_T` of `T(D + Σ T^{-n} Γ_n)` at `s = 1`
  (from `nf_evolution_diag`).
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `f` is flat at `s₀` within `D`: all its derivatives of order `≥ 0` vanish there. -/
def FlatAt (D : Set ℝ) (f : ℝ → 𝕄) (s₀ : ℝ) : Prop := ∀ m, iteratedDerivWithin m f D s₀ = 0

theorem flatAt_iff_fderiv {D : Set ℝ} {f : ℝ → 𝕄} {s₀ : ℝ} :
    FlatAt D f s₀ ↔ ∀ m, iteratedFDerivWithin ℝ m f D s₀ = 0 := by
  refine forall_congr' fun m ↦ ?_
  rw [← norm_eq_zero, ← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, norm_eq_zero]

theorem FlatAt.apply {D : Set ℝ} {f : ℝ → 𝕄} {s₀ : ℝ} (h : FlatAt D f s₀) : f s₀ = 0 := by
  simpa using h 0

theorem flatAt_zero (D : Set ℝ) (s₀ : ℝ) : FlatAt D (fun _ ↦ (0 : 𝕄)) s₀ :=
  fun m ↦ iteratedDerivWithin_zero_fun_flat m s₀

theorem flatAt_const_smul {D : Set ℝ} {s₀ : ℝ} (c : ℂ) {f : ℝ → 𝕄} (h : FlatAt D f s₀) : FlatAt D (fun s ↦ c • f s) s₀ := by
  intro m
  rw [show (fun s ↦ c • f s) = c • f from rfl, iteratedDerivWithin_const_smul_field, h m, smul_zero]

theorem flatAt_derivWithin {D : Set ℝ} {s₀ : ℝ} {f : ℝ → 𝕄} (h : FlatAt D f s₀) : FlatAt D (derivWithin f D) s₀ := by
  intro m
  rw [← iteratedDerivWithin_succ']
  exact h (m + 1)

section
variable {D : Set ℝ} {s₀ : ℝ} (hD : UniqueDiffOn ℝ D) (hs₀ : s₀ ∈ D)
include hD hs₀

theorem flatAt_mul_left {f g : ℝ → 𝕄} (hf : ContDiffOn ℝ ∞ f D) (hg : ContDiffOn ℝ ∞ g D)
    (hflat : FlatAt D g s₀) : FlatAt D (fun s ↦ f s * g s) s₀ := by
  rw [flatAt_iff_fderiv] at hflat ⊢
  intro m
  rw [← norm_eq_zero]
  refine le_antisymm ?_ (norm_nonneg _)
  refine (norm_iteratedFDerivWithin_mul_le (hf.of_le (natCast_le_infty m)) (hg.of_le (natCast_le_infty m))
    hD hs₀ le_rfl).trans (le_of_eq (Finset.sum_eq_zero fun i _ ↦ ?_))
  rw [hflat, norm_zero, mul_zero]

theorem flatAt_mul_right {f g : ℝ → 𝕄} (hf : ContDiffOn ℝ ∞ f D) (hg : ContDiffOn ℝ ∞ g D)
    (hflat : FlatAt D f s₀) : FlatAt D (fun s ↦ f s * g s) s₀ := by
  rw [flatAt_iff_fderiv] at hflat ⊢
  intro m
  rw [← norm_eq_zero]
  refine le_antisymm ?_ (norm_nonneg _)
  refine (norm_iteratedFDerivWithin_mul_le (hf.of_le (natCast_le_infty m)) (hg.of_le (natCast_le_infty m))
    hD hs₀ le_rfl).trans (le_of_eq (Finset.sum_eq_zero fun i _ ↦ ?_))
  rw [hflat, norm_zero, mul_zero, zero_mul]

theorem flatAt_add {f g : ℝ → 𝕄} (hf : ContDiffOn ℝ ∞ f D) (hg : ContDiffOn ℝ ∞ g D)
    (h₁ : FlatAt D f s₀) (h₂ : FlatAt D g s₀) : FlatAt D (fun s ↦ f s + g s) s₀ := by
  rw [flatAt_iff_fderiv] at h₁ h₂ ⊢
  intro m
  rw [show (fun s ↦ f s + g s) = f + g from rfl, iteratedFDerivWithin_add_apply (hf s₀ hs₀ |>.of_le (natCast_le_infty m))
    (hg s₀ hs₀ |>.of_le (natCast_le_infty m)) hD hs₀, h₁, h₂, add_zero]

theorem flatAt_sub {f g : ℝ → 𝕄} (hf : ContDiffOn ℝ ∞ f D) (hg : ContDiffOn ℝ ∞ g D)
    (h₁ : FlatAt D f s₀) (h₂ : FlatAt D g s₀) : FlatAt D (fun s ↦ f s - g s) s₀ := by
  have e : (fun s ↦ f s - g s) = fun s ↦ f s + (-1 : ℂ) • g s := funext fun s ↦ by
    rw [neg_one_smul, sub_eq_add_neg]
  rw [e]
  exact flatAt_add hD hs₀ hf (hg.const_smul (-1 : ℂ)) h₁ (flatAt_const_smul (-1) h₂)

theorem flatAt_sum {ι : Type*} (t : Finset ι) {f : ι → ℝ → 𝕄} (hf : ∀ i ∈ t, ContDiffOn ℝ ∞ (f i) D)
    (h : ∀ i ∈ t, FlatAt D (f i) s₀) : FlatAt D (fun s ↦ ∑ i ∈ t, f i s) s₀ := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using flatAt_zero D s₀
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact flatAt_add hD hs₀ (hf a (by simp)) (ContDiffOn.sum fun i hi ↦ hf i (by simp [hi]))
      (h a (by simp)) (ih (fun i hi ↦ hf i (by simp [hi])) (fun i hi ↦ h i (by simp [hi])))

/-- **`−ad_D⁻¹((1 − Π₀) R)` is flat where `R` is** (smooth `λ_p` with a gap on `D`). -/
theorem flatAt_homSolve {lam : Fin d → ℝ → ℝ} {R : ℝ → 𝕄} (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) D)
    (hR : ContDiffOn ℝ ∞ R D) (hsep : ∀ s ∈ D, ∀ p q, p ≠ q → lam p s ≠ lam q s) (hflat : FlatAt D R s₀) :
    FlatAt D (fun s ↦ homSolve (fun p ↦ lam p s) (R s)) s₀ := by
  -- `homSolve λ R = Σ_{p,q} (c_{pq} • 1) * (E_pp * R * E_qq)`
  have e : (fun s ↦ homSolve (fun p ↦ lam p s) (R s)) = fun s ↦ ∑ p, ∑ q,
      ((if p = q then (0 : ℂ) else -(((lam p s - lam q s)⁻¹ : ℝ) : ℂ)) • (1 : 𝕄)) *
        (single p p (1 : ℂ) * R s * single q q (1 : ℂ)) := by
    funext s
    rw [homSolve_eq_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [smul_one_mul]
    have hE : single p p (1 : ℂ) * R s * single q q (1 : ℂ) = R s p q • single p q (1 : ℂ) := by
      rw [single_mul_mul_single]; simp
    rw [hE, smul_smul]
    split_ifs <;> ring_nf
  rw [e]
  refine flatAt_sum hD hs₀ _ (fun p _ ↦ ContDiffOn.sum fun q _ ↦ ?_) (fun p _ ↦ flatAt_sum hD hs₀ _
    (fun q _ ↦ ?_) (fun q _ ↦ ?_))
  rotate_left
  rotate_left
  all_goals
    have hc : ContDiffOn ℝ ∞ (fun s ↦ (if p = q then (0 : ℂ) else -(((lam p s - lam q s)⁻¹ : ℝ) : ℂ)) • (1 : 𝕄)) D := by
      refine (?_ : ContDiffOn ℝ ∞ (fun s ↦ (if p = q then (0 : ℂ) else -(((lam p s - lam q s)⁻¹ : ℝ) : ℂ))) D).smul
        contDiffOn_const
      by_cases hpq : p = q
      · simp only [hpq, if_true]; exact contDiffOn_const
      · simp only [hpq, if_false]
        exact (Complex.ofRealCLM.contDiff.comp_contDiffOn
          (((hlam p).sub (hlam q)).inv fun s hs ↦ sub_ne_zero.mpr (hsep s hs p q hpq))).neg
    have hm : ContDiffOn ℝ ∞ (fun s ↦ single p p (1 : ℂ) * R s * single q q (1 : ℂ)) D :=
      (contDiffOn_const.mul hR).mul contDiffOn_const
  · exact flatAt_mul_left hD hs₀ hc hm (flatAt_mul_right hD hs₀ (contDiffOn_const.mul hR) contDiffOn_const
      (flatAt_mul_left hD hs₀ contDiffOn_const hR hflat))
  · exact hc.mul hm
  · exact hc.mul hm

end

/-- **Theorem `thm:nf`, flatness clause.** For `λ_p`, `L_n` smooth on `[0, 1]` with pointwise distinct `λ_p`, if every
`L_n` (`n ≥ 1`) is flat at `s₀ ∈ [0, 1]`, then every `R_n`, `X_n`, `Γ_n` of the normal-form recursion is flat at `s₀`. -/
theorem nf_flat {lam : Fin d → ℝ → ℝ} {L : ℕ → ℝ → 𝕄} (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1))
    (hL : ∀ n, ContDiffOn ℝ ∞ (L n) (Icc 0 1))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (hLflat : ∀ n, 1 ≤ n → FlatAt (Icc 0 1) (L n) s₀) (n : ℕ) :
    FlatAt (Icc 0 1) (nfRes lam L n) s₀ ∧ FlatAt (Icc 0 1) (nfX lam L n) s₀ ∧
      FlatAt (Icc 0 1) (nfΓ lam L n) s₀ := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hsm := contDiffOn_nfRes hlam hL hsep
  have hXof : ∀ m, FlatAt (Icc 0 1) (nfRes lam L m) s₀ → FlatAt (Icc 0 1) (nfX lam L m) s₀ :=
    fun m h ↦ flatAt_homSolve hD hs₀ hlam (hsm m).1 hsep h
  have hΓof : ∀ m, FlatAt (Icc 0 1) (nfRes lam L m) s₀ → FlatAt (Icc 0 1) (nfΓ lam L m) s₀ := by
    intro m h
    have e : nfΓ lam L m = fun s ↦ ∑ p, single p p (1 : ℂ) * nfRes lam L m s * single p p (1 : ℂ) := by
      funext s
      rw [nfΓ, ← sum_single_eq_diagonal]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [single_mul_mul_single]; simp
    rw [e]
    exact flatAt_sum hD hs₀ _ (fun p _ ↦ (contDiffOn_const.mul (hsm m).1).mul contDiffOn_const) fun p _ ↦
      flatAt_mul_right hD hs₀ (contDiffOn_const.mul (hsm m).1) contDiffOn_const
        (flatAt_mul_left hD hs₀ contDiffOn_const (hsm m).1 h)
  have hR : ∀ n, FlatAt (Icc 0 1) (nfRes lam L n) s₀ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    rcases n with _ | n
    · have e0 : nfRes lam L 0 = fun _ ↦ 0 := by rw [nfRes]
      rw [e0]
      exact flatAt_zero _ s₀
    · have e : nfRes lam L (n + 1) = fun s ↦ L (n + 1) s +
          ∑ k ∈ Finset.Ico 1 (n + 1), (L (n + 1 - k) s * nfX lam L k s - nfX lam L k s * nfΓ lam L (n + 1 - k) s) -
          I • derivWithin (nfX lam L n) (Icc 0 1) s := funext fun s ↦ nfRes_succ lam L n s
      rw [e]
      have hterm : ∀ k ∈ Finset.Ico 1 (n + 1), ContDiffOn ℝ ∞
          (fun s ↦ L (n + 1 - k) s * nfX lam L k s - nfX lam L k s * nfΓ lam L (n + 1 - k) s) (Icc 0 1) :=
        fun k _ ↦ ((hL _).mul (hsm k).2.1).sub ((hsm k).2.1.mul (hsm _).2.2)
      have hdX : ContDiffOn ℝ ∞ (derivWithin (nfX lam L n) (Icc 0 1)) (Icc 0 1) :=
        (hsm n).2.1.derivWithin hD (by simp)
      refine flatAt_sub hD hs₀ ((hL _).add (ContDiffOn.sum hterm)) (hdX.const_smul I)
        (flatAt_add hD hs₀ (hL _) (ContDiffOn.sum hterm) (hLflat _ (by omega))
          (flatAt_sum hD hs₀ _ hterm fun k hk ↦ ?_))
        (flatAt_const_smul I (flatAt_derivWithin (hXof n (ih n (by omega)))))
      rw [Finset.mem_Ico] at hk
      exact flatAt_sub hD hs₀ ((hL _).mul (hsm k).2.1) ((hsm k).2.1.mul (hsm _).2.2)
        (flatAt_mul_left hD hs₀ (hL _) (hsm k).2.1 (hXof k (ih k (by omega))))
        (flatAt_mul_right hD hs₀ (hsm k).2.1 (hsm _).2.2 (hXof k (ih k (by omega))))
  exact ⟨hR n, hXof n (hR n), hΓof n (hR n)⟩

/-- At a point where the frame generator is flat, the gauge is trivial: `X_n(s₀) = 0` for every `n`, so
`G_T(s₀) = 1 + Σ_n T^{-n} X_n(s₀) = 1`. -/
theorem nfX_eq_zero_of_flat {lam : Fin d → ℝ → ℝ} {L : ℕ → ℝ → 𝕄} (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1))
    (hL : ∀ n, ContDiffOn ℝ ∞ (L n) (Icc 0 1))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (hLflat : ∀ n, 1 ≤ n → FlatAt (Icc 0 1) (L n) s₀) (n : ℕ) : nfX lam L n s₀ = 0 :=
  (nf_flat hlam hL hsep hs₀ hLflat n).2.1.apply

/-- The gauge `G_T = 1 + Σ_{n=1}^K T^{-n} X_n` equals `1` at a point where the frame generator is flat. -/
theorem nfGauge_eq_one_of_flat {lam : Fin d → ℝ → ℝ} {L : ℕ → ℝ → 𝕄} (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1))
    (hL : ∀ n, ContDiffOn ℝ ∞ (L n) (Icc 0 1))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (hLflat : ∀ n, 1 ≤ n → FlatAt (Icc 0 1) (L n) s₀) (K : ℕ) (T : ℝ) :
    1 + ∑ k ∈ Finset.Ioc 0 K, T⁻¹ ^ k • nfX lam L k s₀ = 1 := by
  rw [Finset.sum_eq_zero fun k _ ↦ by rw [nfX_eq_zero_of_flat hlam hL hsep hs₀ hLflat k, smul_zero], add_zero]

/-- The conclusion of `nf_evolution_diag` with a fixed constant `M`. -/
def NfDiagEvolBound (lam : Fin d → ℝ → ℝ) (L : ℕ → ℝ → 𝕄) (K : ℕ) (M : ℝ) : Prop :=
  ∀ T : ℝ, 1 ≤ T → ∃ Ψ : ℝ → 𝕄, (∀ s, ∃ v : Fin d → ℂ, Ψ s = diagonal v) ∧ Ψ 0 = 1 ∧
    (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Ψ (-I • (((T : ℝ) : ℂ) •
      ((diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • nfΓ lam L n s) * Ψ s)))
      (Icc 0 1) s) ∧
    ∀ Z : ℝ → 𝕄,
    (∀ s ∈ Icc (0 : ℝ) 1,
      (diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • L n s).IsHermitian) →
    IsEvolution (fun s ↦ ((T : ℝ) : ℂ) •
      (diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • L n s)) Z 0 1 →
    ‖(1 + ∑ k ∈ Finset.Ioc 0 K, T⁻¹ ^ k • nfX lam L k 1) * Ψ 1 -
        Z 1 * (1 + ∑ k ∈ Finset.Ioc 0 K, T⁻¹ ^ k • nfX lam L k 0)‖ ≤ M / T ^ K

/-- The conclusion of `nf_evolution_flat` with a fixed constant `M`. -/
def NfFlatEvolBound (lam : Fin d → ℝ → ℝ) (L : ℕ → ℝ → 𝕄) (K : ℕ) (M : ℝ) : Prop :=
  ∀ T : ℝ, 1 ≤ T → ∃ Ψ : ℝ → 𝕄, (∀ s, ∃ v : Fin d → ℂ, Ψ s = diagonal v) ∧ Ψ 0 = 1 ∧
    (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Ψ (-I • (((T : ℝ) : ℂ) •
      ((diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • nfΓ lam L n s) * Ψ s)))
      (Icc 0 1) s) ∧
    ∀ Z : ℝ → 𝕄,
    (∀ s ∈ Icc (0 : ℝ) 1,
      (diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • L n s).IsHermitian) →
    IsEvolution (fun s ↦ ((T : ℝ) : ℂ) •
      (diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • L n s)) Z 0 1 →
    ‖Ψ 1 - Z 1‖ ≤ M / T ^ K

/-- `nf_evolution_flat` with the constant of `nf_evolution_diag` passed through. -/
theorem nf_evolution_flat_of_const {lam : Fin d → ℝ → ℝ} {L : ℕ → ℝ → 𝕄}
    (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1)) (hL : ∀ n, ContDiffOn ℝ ∞ (L n) (Icc 0 1))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (h0 : ∀ n, 1 ≤ n → FlatAt (Icc 0 1) (L n) 0) (h1 : ∀ n, 1 ≤ n → FlatAt (Icc 0 1) (L n) 1) (K : ℕ)
    {M : ℝ} (hM : NfDiagEvolBound lam L K M) : NfFlatEvolBound lam L K M := by
  intro T hT
  obtain ⟨Ψ, hΨd, hΨ0, hΨ, hZ⟩ := hM T hT
  refine ⟨Ψ, hΨd, hΨ0, hΨ, fun Z hLh hZev ↦ ?_⟩
  have h := hZ Z hLh hZev
  rwa [nfGauge_eq_one_of_flat hlam hL hsep (right_mem_Icc.mpr zero_le_one) h1,
    nfGauge_eq_one_of_flat hlam hL hsep (left_mem_Icc.mpr zero_le_one) h0, one_mul, mul_one] at h

/-- **Item (15a) at flat ends.** If moreover every `L_n` (`n ≥ 1`) is flat at `0` and at `1`, then `G_T(0) = G_T(1) = 1`
and the evolution form of the normal form reads `‖Ψ_T(1) − Z(1)‖ ≤ M T^{-K}`: the evolution of
`T(D + Σ_{n≤K} T^{-n} L_n)` agrees to `O(T^{-K})` with the diagonal evolution of `T(D + Σ_{n≤K} T^{-n} Γ_n)`. -/
theorem nf_evolution_flat {lam : Fin d → ℝ → ℝ} {L : ℕ → ℝ → 𝕄} (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1))
    (hL : ∀ n, ContDiffOn ℝ ∞ (L n) (Icc 0 1))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (h0 : ∀ n, 1 ≤ n → FlatAt (Icc 0 1) (L n) 0) (h1 : ∀ n, 1 ≤ n → FlatAt (Icc 0 1) (L n) 1) (K : ℕ) :
    ∃ M : ℝ, ∀ T : ℝ, 1 ≤ T → ∃ Ψ : ℝ → 𝕄, (∀ s, ∃ v : Fin d → ℂ, Ψ s = diagonal v) ∧ Ψ 0 = 1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Ψ (-I • (((T : ℝ) : ℂ) •
        ((diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • nfΓ lam L n s) * Ψ s)))
        (Icc 0 1) s) ∧
      ∀ Z : ℝ → 𝕄,
      (∀ s ∈ Icc (0 : ℝ) 1,
        (diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • L n s).IsHermitian) →
      IsEvolution (fun s ↦ ((T : ℝ) : ℂ) •
        (diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) + ∑ n ∈ Finset.Ioc 0 K, T⁻¹ ^ n • L n s)) Z 0 1 →
      ‖Ψ 1 - Z 1‖ ≤ M / T ^ K := by
  obtain ⟨M, hM⟩ := nf_evolution_diag hlam hL hsep K
  exact ⟨M, nf_evolution_flat_of_const hlam hL hsep h0 h1 K hM⟩

end RoundedClocksExt
