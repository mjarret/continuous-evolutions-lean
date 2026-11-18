/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersNonAliased

/-!
# Target B1: Theorem 1 with constants uniform over a parameter set

The constants of Theorem 1 come from three places: the Taylor remainders of `H` and the `Φₙ` (bounds on
`∂ₛ^{K+1} H` and `∂ₛ^{K+1-n} Φₙ`), the Dyson tail of one cell (bounds on the interaction-picture coefficients
`uₘ`, which are conjugates of `vₘ`, so bounded by the derivatives of `H` and `Φₙ` at the sample), and the end
factors (bounds on `H'` and `Φₙ`). So one bound `A` on the first `K + 1` derivatives of `H` and of
`Φ₁, …, Φ_K` over `[0, 1]` fixes all of them (`oneCellConst K A`, `thmAllConst K A`).

* `oneCellBound_of_bound`: the one-cell bound of Lemma `cell` with the explicit constant `oneCellConst K A`;
* `thm_all_uniform_of_bounds`: Theorem 1 (both global bounds and the end factors) for a family `H c`, `c ∈ Λ`,
  non-aliased, with one constant for all `c` whose derivatives (and those of the corrections) are bounded by `A`;
* `thm_all_uniform_of_continuous`: for `Λ` compact and the `s`-derivatives of `H c` and of `Φₙ(H c)` jointly
  continuous on `Λ × [0, 1]`, there is one `C_K` for all `c ∈ Λ`, `T ≥ 2`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The one-cell constant of Lemma `cell` in terms of a bound `A` on the derivatives. -/
def oneCellConst (K : ℕ) (A : ℝ) : ℝ :=
  (A + ∑ _n ∈ Finset.Icc 1 K, A) + 2 * (Real.exp (∑ m ∈ Finset.range K, (((m + 1 : ℕ) : ℝ) + 1) * A) - 1)

/-- The constant of Theorem 1 (global bounds and end factors) in terms of a bound `A` on the derivatives. -/
def thmAllConst (K : ℕ) (A : ℝ) : ℝ :=
  max (oneCellConst K A) 0 + (A / 2 + ∑ _n ∈ Finset.Icc 1 K, A) / 2

theorem thmAllConst_nonneg (K : ℕ) {A : ℝ} (hA : 0 ≤ A) : 0 ≤ thmAllConst K A := by
  have : 0 ≤ ∑ _n ∈ Finset.Icc 1 K, A := Finset.sum_nonneg fun _ _ ↦ hA
  exact add_nonneg (le_max_right _ _) (by positivity)

theorem abs_pow_div_factorial_le_one {τ : ℝ} (hτ : τ ∈ Icc (-1 / 2 : ℝ) (1 / 2)) (k : ℕ) :
    |τ ^ k / k.factorial| ≤ 1 := by
  have h1 : |τ| ≤ 1 := abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  rw [abs_div, abs_pow, Nat.abs_cast]
  exact div_le_one_of_le₀ ((pow_le_one₀ (abs_nonneg _) h1).trans (by exact_mod_cast k.factorial_pos))
    (by positivity)

/-- The coefficients `vₘ` (hence `uₘ`) are bounded by `(m + 1) A` on the cell when the derivatives of `H` and
`Φ₁, …, Φₘ` are bounded by `A`. -/
theorem norm_vCoeffOn_le_of_bound {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} {K : ℕ} {A : ℝ}
    (hA : ∀ j ≤ K + 1, ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin j H (Icc 0 1) y‖ ≤ A)
    (hAΦ : ∀ n ∈ Finset.Icc 1 K, ∀ j ≤ K + 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin j (Φ n) (Icc 0 1) y‖ ≤ A)
    {m : ℕ} (hmK : m ≤ K) {s τ : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hτ : τ ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    ‖vCoeffOn (Icc 0 1) H Φ m s τ‖ ≤ ((m : ℝ) + 1) * A := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by omega) s hs)
  have hterm : ∀ (k : ℕ) (X : 𝕄), ‖X‖ ≤ A → ‖((τ ^ k / k.factorial : ℝ) : ℂ) • X‖ ≤ A := by
    intro k X hX
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc |τ ^ k / k.factorial| * ‖X‖ ≤ 1 * A :=
          mul_le_mul (abs_pow_div_factorial_le_one hτ k) hX (norm_nonneg _) zero_le_one
      _ = A := one_mul A
  unfold vCoeffOn
  refine (norm_add_le _ _).trans ?_
  have h1 := hterm m _ (hA m (by omega) s hs)
  have h2 : ‖∑ l ∈ Finset.Icc 1 m, ((τ ^ (m - l) / (m - l).factorial : ℝ) : ℂ) •
      iteratedDerivWithin (m - l) (Φ l) (Icc 0 1) s‖ ≤ ∑ _l ∈ Finset.Icc 1 m, A := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl ↦ hterm _ _ ?_)
    have hl' := Finset.mem_Icc.mp hl
    exact hAΦ l (Finset.mem_Icc.mpr ⟨hl'.1, hl'.2.trans hmK⟩) (m - l) (by omega) s hs
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h2
  linarith

/-- **Lemma `cell` with an explicit constant.** If `H` and `Φ` are `C^∞` and Hermitian on `[0, 1]`, solve the
cell condition, and the derivatives of order `≤ K + 1` of `H` and of `Φ₁, …, Φ_K` are bounded by `A` on
`[0, 1]`, the one-cell bound holds with the constant `oneCellConst K A`. -/
theorem oneCellBound_of_bound (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    {Φ : ℕ → ℝ → 𝕄} (hΦsm : ∀ n, ContDiffOn ℝ ∞ (Φ n) (Icc 0 1))
    (hΦh : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (Φ n s).IsHermitian)
    (hΦcell : ∀ q, 1 ≤ q → ∀ s ∈ Icc (0 : ℝ) 1, cellCoeffOn (Icc 0 1) H Φ q s = 0)
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) (K : ℕ) {A : ℝ}
    (hA : ∀ j ≤ K + 1, ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin j H (Icc 0 1) y‖ ≤ A)
    (hAΦ : ∀ n ∈ Finset.Icc 1 K, ∀ j ≤ K + 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin j (Φ n) (Icc 0 1) y‖ ≤ A) :
    OneCellBound H Φ K (oneCellConst K A) := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by omega) 0 ⟨le_rfl, zero_le_one⟩)
  intro s hs ε hε0 hε1 hcell P hPc hP0 hP
  set B := ∑ m ∈ Finset.range K, (((m + 1 : ℕ) : ℝ) + 1) * A with hBdef
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun m _ ↦ by positivity
  have h := one_cell_on hH hΦh hsm hΦsm (K := K) (M := fun m ↦ ((m : ℝ) + 1) * A)
    (fun q hq _ ↦ hΦcell q hq s hs) hB0
    (fun m _ hmK τ hτ ↦ by
      unfold uCoeffOn
      rw [norm_conjH (hH s hs)]
      exact norm_vCoeffOn_le_of_bound hA hAΦ hmK hs hτ) le_rfl
    (hA (K + 1) le_rfl) (fun n hn ↦ hAΦ n hn (K - n + 1) (by omega)) hε0 (by linarith) hs hcell
    hPc hP0 hP
  refine h.trans ?_
  have hexp : 0 ≤ Real.exp B - 1 := by linarith [Real.one_le_exp hB0]
  have hεK : 0 ≤ ε ^ (K + 1) := pow_nonneg hε0 _
  have htail : (Real.exp B - 1) * ε ^ (K + 1) / (1 - ε) ≤ 2 * (Real.exp B - 1) * ε ^ (K + 1) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hexp hεK]
  unfold oneCellConst
  rw [← hBdef]
  nlinarith [htail]

/-- **Theorem 1, uniform over a parameter set (target B1, quantitative form).** Let `H c`, `c ∈ Λ`, be `C^∞`,
Hermitian and non-aliased (`IsUnit (cellAvgL (H c s))`) on `[0, 1]`, with corrections `Φ = PhiOn (Icc 0 1) (H c)`.
If the derivatives of order `≤ K + 1` of every `H c` and of its corrections `Φ₁, …, Φ_K` are bounded by `A`
on `[0, 1]`, then the constant `thmAllConst K A` serves for every `c ∈ Λ`: for all `T ≥ 2` and every
evolution `Ũ_K` of `t ↦ K̃_K(t/T)` on `[0, T]` both global bounds `C/T^K` of `thm_all` and the end-factor
bounds `C/T` hold. -/
theorem thm_all_uniform_of_bounds {X : Type*} (Λ : Set X) (H : X → ℝ → 𝕄)
    (hH : ∀ c ∈ Λ, ∀ s ∈ Icc (0 : ℝ) 1, (H c s).IsHermitian)
    (hunit : ∀ c ∈ Λ, ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H c s)))
    (hsm : ∀ c ∈ Λ, ContDiffOn ℝ ∞ (H c) (Icc 0 1)) (K : ℕ) {A : ℝ}
    (hA : ∀ c ∈ Λ, ∀ j ≤ K + 1, ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin j (H c) (Icc 0 1) y‖ ≤ A)
    (hAΦ : ∀ c ∈ Λ, ∀ n ∈ Finset.Icc 1 K, ∀ j ≤ K + 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin j (PhiOn (Icc 0 1) (H c) n) (Icc 0 1) y‖ ≤ A) :
    ∀ c ∈ Λ, ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄,
      IsEvolution (fun t ↦ corrGen (H c) (PhiOn (Icc 0 1) (H c)) K (1 / T) (t / T)) U 0 T →
      ‖orderedProd (T - 1) (fun j ↦ evol (H c ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) -
        U ((T : ℝ) - 1 / 2) * star (U (1 / 2))‖ ≤ thmAllConst K A / T ^ K ∧
      ‖evol (H c 1) (1 / 2) * (unitProduct (H c) T).1 * evol (H c 0) (-(1 / 2)) -
        (evol (H c 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T))) * U T *
          (star (U (1 / 2)) * evol (H c 0) (1 / 2))‖ ≤ thmAllConst K A / T ^ K ∧
      ‖star (U (1 / 2)) * evol (H c 0) (1 / 2) - 1‖ ≤ thmAllConst K A / T ∧
      ‖evol (H c 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T)) - 1‖ ≤ thmAllConst K A / T := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hE0 : ∀ A' : ℝ, 0 ≤ A' → 0 ≤ (A' / 2 + ∑ _n ∈ Finset.Icc 1 K, A') / 2 := fun A' h ↦ by
    have : 0 ≤ ∑ _n ∈ Finset.Icc 1 K, A' := Finset.sum_nonneg fun _ _ ↦ h
    positivity
  intro c hc T hT U hU
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA c hc 0 (by omega) 0 ⟨le_rfl, zero_le_one⟩)
  have hΦsm := contDiffOn_PhiOn_of_isUnit hD (H c) (hunit c hc) (hsm c hc)
  have hΦh := PhiOn_isHermitian_of_isUnit (H c) (hH c hc) (hunit c hc)
  have hΦcell := cellCoeffOn_PhiOn_eq_zero_of_isUnit (H c) (hunit c hc)
  have h1 := oneCellBound_of_bound (H c) (hH c hc) hΦsm hΦh hΦcell (hsm c hc) K (hA c hc) (hAΦ c hc)
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hE := end_factors_sub_one_le_of_bound (H c) (hH c hc) hΦsm (hsm c hc) K (L := A) (M := fun _ ↦ A)
    (fun y hy ↦ by rw [← iteratedDerivWithin_one]; exact hA c hc 1 (by omega) y hy)
    (fun n hn y hy ↦ by
      have := hAΦ c hc n hn 0 (by omega) y hy
      rwa [iteratedDerivWithin_zero] at this) T hT U hU
  have hle1 : max (oneCellConst K A) 0 ≤ thmAllConst K A := le_add_of_nonneg_right (hE0 A hA0)
  have hle2 : (A / 2 + ∑ _n ∈ Finset.Icc 1 K, A) / 2 ≤ thmAllConst K A :=
    le_add_of_nonneg_left (le_max_right _ _)
  refine ⟨(all_orders_global_on_of_cell (H c) (hH c hc) hΦsm hΦh (hsm c hc) K h1 T hT U hU).trans ?_,
    (all_orders_global_halfstep_on_of_cell (H c) (hH c hc) hΦsm hΦh (hsm c hc) K h1 T hT U hU).trans ?_,
    hE.1.trans ?_, hE.2.trans ?_⟩
  · gcongr
  · gcongr
  · gcongr
  · gcongr

/-- **Theorem 1, uniform over a compact parameter set (target B1).** Let `Λ` be a compact subset of a
topological space and `H c`, `c ∈ Λ`, `C^∞`, Hermitian and non-aliased on `[0, 1]`. If for every `j` the
`s`-derivatives `(c, s) ↦ ∂ₛʲ H(c, s)` and `(c, s) ↦ ∂ₛʲ Φₙ(H c)(s)` (derivatives within `[0, 1]`) are
continuous on `Λ × [0, 1]`, then for every `K` there is one `C_K` such that for all `c ∈ Λ`, all `T ≥ 2` and all
evolutions `Ũ_K` of `t ↦ K̃_K(t/T)` the bounds of Theorem 1 hold with `C_K`. (Constants before `c` and `T`.) -/
theorem thm_all_uniform_of_continuous {X : Type*} [TopologicalSpace X] {Λ : Set X} (hΛ : IsCompact Λ)
    (H : X → ℝ → 𝕄) (hH : ∀ c ∈ Λ, ∀ s ∈ Icc (0 : ℝ) 1, (H c s).IsHermitian)
    (hunit : ∀ c ∈ Λ, ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H c s)))
    (hsm : ∀ c ∈ Λ, ContDiffOn ℝ ∞ (H c) (Icc 0 1))
    (hcH : ∀ j, ContinuousOn (fun p : X × ℝ ↦ iteratedDerivWithin j (H p.1) (Icc 0 1) p.2)
      (Λ ×ˢ Icc 0 1))
    (hcΦ : ∀ n j, ContinuousOn
      (fun p : X × ℝ ↦ iteratedDerivWithin j (PhiOn (Icc 0 1) (H p.1) n) (Icc 0 1) p.2) (Λ ×ˢ Icc 0 1))
    (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c ∈ Λ, ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄,
      IsEvolution (fun t ↦ corrGen (H c) (PhiOn (Icc 0 1) (H c)) K (1 / T) (t / T)) U 0 T →
      ‖orderedProd (T - 1) (fun j ↦ evol (H c ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) -
        U ((T : ℝ) - 1 / 2) * star (U (1 / 2))‖ ≤ C / T ^ K ∧
      ‖evol (H c 1) (1 / 2) * (unitProduct (H c) T).1 * evol (H c 0) (-(1 / 2)) -
        (evol (H c 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T))) * U T *
          (star (U (1 / 2)) * evol (H c 0) (1 / 2))‖ ≤ C / T ^ K ∧
      ‖star (U (1 / 2)) * evol (H c 0) (1 / 2) - 1‖ ≤ C / T ∧
      ‖evol (H c 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T)) - 1‖ ≤ C / T := by
  have hK := hΛ.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  choose bH hbH using fun j ↦ hK.exists_bound_of_continuousOn (hcH j)
  choose bΦ hbΦ using fun n j ↦ hK.exists_bound_of_continuousOn (hcΦ n j)
  set A : ℝ := ∑ j ∈ Finset.range (K + 2), (|bH j| + ∑ n ∈ Finset.range (K + 1), |bΦ n j|) with hAdef
  have hle : ∀ j ≤ K + 1, |bH j| + ∑ n ∈ Finset.range (K + 1), |bΦ n j| ≤ A := fun j hj ↦
    Finset.single_le_sum (f := fun j ↦ |bH j| + ∑ n ∈ Finset.range (K + 1), |bΦ n j|)
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by omega))
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hC := thm_all_uniform_of_bounds Λ H hH hunit hsm K (A := A)
    (fun c hc j hj y hy ↦ by
      have h1 := hbH j (c, y) (Set.mk_mem_prod hc hy)
      have h2 : 0 ≤ ∑ n ∈ Finset.range (K + 1), |bΦ n j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith [le_abs_self (bH j), hle j hj])
    (fun c hc n hn j hj y hy ↦ by
      have h1 := hbΦ n j (c, y) (Set.mk_mem_prod hc hy)
      have hn' : n ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by
        have := (Finset.mem_Icc.mp hn).2; omega)
      have h2 : |bΦ n j| ≤ ∑ n ∈ Finset.range (K + 1), |bΦ n j| :=
        Finset.single_le_sum (f := fun n ↦ |bΦ n j|) (fun _ _ ↦ abs_nonneg _) hn'
      linarith [le_abs_self (bΦ n j), hle j hj, abs_nonneg (bH j)])
  exact ⟨thmAllConst K A, thmAllConst_nonneg K hA0, hC⟩

/-! ## Joint smoothness of the corrections in a parameter

For `H` jointly `C^∞` in `(c, s)` on `Λ × [0, 1]`, the `s`-derivative within `[0, 1]` of a jointly smooth
function is the joint derivative within `Λ × [0, 1]` in the direction `(0, 1)` (`derivWithin_slice`), hence
again jointly smooth; the corrections are jointly smooth by the jet description of the cell coefficients
(`dysonOn_eq_jet`) and smoothness of `X ↦ S(ad_X)⁻¹` on the units. -/

section Joint

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `s`-derivative of a function of `(c, s)`, as the derivative within `S` in the direction `(0, 1)`. -/
def sDeriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Set (E × ℝ)) (f : E × ℝ → F) :
    E × ℝ → F :=
  fun p ↦ fderivWithin ℝ f S p ((0 : E), (1 : ℝ))

theorem derivWithin_slice {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {Λ : Set E}
    {f : E × ℝ → F} (hf : DifferentiableOn ℝ f (Λ ×ˢ Icc 0 1)) {c : E} (hc : c ∈ Λ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    derivWithin (fun s ↦ f (c, s)) (Icc 0 1) s = sDeriv (Λ ×ˢ Icc 0 1) f (c, s) := by
  have h1 : HasFDerivWithinAt f (fderivWithin ℝ f (Λ ×ˢ Icc 0 1) (c, s)) (Λ ×ˢ Icc 0 1) (c, s) :=
    (hf _ (Set.mk_mem_prod hc hs)).hasFDerivWithinAt
  have h2 : HasDerivWithinAt (fun s : ℝ ↦ (c, s)) ((0 : E), (1 : ℝ)) (Icc 0 1) s :=
    (hasDerivWithinAt_const s _ c).prodMk (hasDerivWithinAt_id s _)
  exact (h1.comp_hasDerivWithinAt s h2 fun t ht ↦ Set.mk_mem_prod hc ht).derivWithin
    ((uniqueDiffOn_Icc zero_lt_one) s hs)

theorem contDiffOn_sDeriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {Λ : Set E}
    (hΛ : UniqueDiffOn ℝ Λ) {f : E × ℝ → F} (hf : ContDiffOn ℝ ∞ f (Λ ×ˢ Icc 0 1)) :
    ContDiffOn ℝ ∞ (sDeriv (Λ ×ˢ Icc 0 1) f) (Λ ×ˢ Icc 0 1) :=
  (((contDiffOn_infty_iff_fderivWithin (hΛ.prod (uniqueDiffOn_Icc zero_lt_one))).1 hf).2).clm_apply
    contDiffOn_const

/-- The `s`-derivatives within `[0, 1]` of a jointly smooth function are jointly smooth. -/
theorem contDiffOn_iteratedDerivWithin_slice {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Λ : Set E} (hΛ : UniqueDiffOn ℝ Λ) :
    ∀ (k : ℕ) (f : E × ℝ → F), ContDiffOn ℝ ∞ f (Λ ×ˢ Icc 0 1) →
      ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ iteratedDerivWithin k (fun s ↦ f (p.1, s)) (Icc 0 1) p.2)
        (Λ ×ˢ Icc 0 1)
  | 0, f, hf => by simpa only [iteratedDerivWithin_zero] using hf
  | k + 1, f, hf => by
    refine (contDiffOn_iteratedDerivWithin_slice hΛ k _ (contDiffOn_sDeriv hΛ hf)).congr
      fun p hp ↦ ?_
    rw [iteratedDerivWithin_succ']
    exact iteratedDerivWithin_congr
      (fun t ht ↦ derivWithin_slice (hf.differentiableOn (by simp)) hp.1 ht) hp.2

variable [FiniteDimensional ℝ E]

/-- **The corrections are jointly smooth in a parameter.** If `(c, s) ↦ H c s` is `C^∞` on `Λ × [0, 1]`
(`Λ` with unique differentiability) and `S(ad_{H c s})` is invertible there, then
`(c, s) ↦ Φₙ(H c)(s)` (`PhiOn (Icc 0 1) (H c) n`) is `C^∞` on `Λ × [0, 1]`. -/
theorem contDiffOn_PhiOn_joint {Λ : Set E} (hΛ : UniqueDiffOn ℝ Λ) {H : E → ℝ → 𝕄}
    (hH : ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ H p.1 p.2) (Λ ×ˢ Icc 0 1))
    (hunit : ∀ p ∈ Λ ×ˢ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H p.1 p.2))) :
    ∀ n, ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ PhiOn (Icc 0 1) (H p.1) n p.2) (Λ ×ˢ Icc 0 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp only [PhiOn_zero]; exact contDiffOn_const
    | succ n =>
      have hjet : ContDiffOn ℝ ∞ (fun p : E × ℝ ↦
          jetOn (Icc 0 1) (H p.1) (truncPhiOn (Icc 0 1) (H p.1) (n + 1)) (n + 2) p.2)
          (Λ ×ˢ Icc 0 1) := by
        refine contDiffOn_pi.2 fun l ↦ contDiffOn_pi.2 fun k ↦ ?_
        unfold jetOn
        by_cases h : (l : ℕ) + k < n + 2
        · simp only [if_pos h]
          by_cases hl : (l : ℕ) = 0
          · simp only [if_pos hl]
            exact contDiffOn_iteratedDerivWithin_slice hΛ k _ hH
          · simp only [if_neg hl]
            unfold truncPhiOn
            by_cases hl2 : (l : ℕ) < n + 1
            · simp only [if_pos hl2]
              exact contDiffOn_iteratedDerivWithin_slice hΛ k
                (fun p : E × ℝ ↦ PhiOn (Icc 0 1) (H p.1) l p.2) (ih l (by omega))
            · simp only [if_neg hl2]
              exact contDiffOn_iteratedDerivWithin_slice hΛ k (fun _ : E × ℝ ↦ (0 : 𝕄))
                contDiffOn_const
        · simp only [if_neg h]
          exact contDiffOn_const
      have hc : ContDiffOn ℝ ∞ (fun p : E × ℝ ↦
          cellCoeffOn (Icc 0 1) (H p.1) (truncPhiOn (Icc 0 1) (H p.1) (n + 1)) (n + 1) p.2)
          (Λ ×ˢ Icc 0 1) := by
        have h1 : ContDiff ℝ ∞ (fun x : 𝕄 × (Fin (n + 2) → Fin (n + 2) → 𝕄) ↦
            ((x, (1 / 2 : ℝ)) : (𝕄 × (Fin (n + 2) → Fin (n + 2) → 𝕄)) × ℝ)) :=
          contDiff_id.prodMk contDiff_const
        have hout := (contDiff_dysonG_param (fun m ↦ contDiff_genJet (n + 2) m) (n + 1)).comp h1
        refine (hout.comp_contDiffOn (hH.prodMk hjet)).congr fun p _ ↦ ?_
        exact dysonOn_eq_jet _ _ (by omega) _ _
      have e : (fun p : E × ℝ ↦ PhiOn (Icc 0 1) (H p.1) (n + 1) p.2) = fun p ↦ (-I) •
          cellAvgInv (H p.1 p.2)
            (cellCoeffOn (Icc 0 1) (H p.1) (truncPhiOn (Icc 0 1) (H p.1) (n + 1)) (n + 1) p.2) :=
        funext fun p ↦ PhiOn_succ _ _ n _
      rw [e]
      intro p hp
      have hinv : ContDiffWithinAt ℝ ∞ (fun p : E × ℝ ↦ cellAvgInv (H p.1 p.2)) (Λ ×ˢ Icc 0 1) p := by
        have h1 := contDiffAt_ringInverse (𝕜 := ℝ) (R := 𝕄 →L[ℝ] 𝕄) (n := ∞) (hunit p hp).unit
        have h2 : ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ cellAvgL (H p.1 p.2)) (Λ ×ˢ Icc 0 1) :=
          (contDiff_cellAvgL_mat (d := d)).comp_contDiffOn hH
        exact h1.comp_contDiffWithinAt p (h2 p hp)
      exact (hinv.clm_apply (hc p hp)).const_smul (-I)

/-- **Theorem 1, uniform over a compact parameter set (target B1).** Let `E` be a finite-dimensional real
normed space, `Λ ⊆ E` compact with unique differentiability (e.g. a closed ball, `thm_all_uniform_ball`), and
`H : E → ℝ → 𝕄` with `(c, s) ↦ H c s` jointly `C^∞` on `Λ × [0, 1]`, Hermitian and non-aliased
(no eigenvalue difference of `H c s` in `2πℤ ∖ {0}`) at every `(c, s) ∈ Λ × [0, 1]`. Then for every `K` there is
one `C_K` such that for all `c ∈ Λ`, all integers `T ≥ 2` and every evolution `Ũ_K` of `t ↦ K̃_K(t/T)` on
`[0, T]` (corrections `Φₙ = PhiOn (Icc 0 1) (H c) n`): both global bounds `C_K/T^K` of Theorem 1 and the end-factor
bounds `‖F₀ − 1‖, ‖F₁ − 1‖ ≤ C_K/T` hold. The constant is chosen before `c` and `T`. -/
theorem thm_all_uniform {Λ : Set E} (hΛc : IsCompact Λ) (hΛ : UniqueDiffOn ℝ Λ) (H : E → ℝ → 𝕄)
    (hsm : ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ H p.1 p.2) (Λ ×ˢ Icc 0 1))
    (hH : ∀ c ∈ Λ, ∀ s ∈ Icc (0 : ℝ) 1, (H c s).IsHermitian)
    (hna : ∀ c (hc : c ∈ Λ) s (hs : s ∈ Icc (0 : ℝ) 1), NonAliased (hH c hc s hs)) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c ∈ Λ, ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄,
      IsEvolution (fun t ↦ corrGen (H c) (PhiOn (Icc 0 1) (H c)) K (1 / T) (t / T)) U 0 T →
      ‖orderedProd (T - 1) (fun j ↦ evol (H c ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) -
        U ((T : ℝ) - 1 / 2) * star (U (1 / 2))‖ ≤ C / T ^ K ∧
      ‖evol (H c 1) (1 / 2) * (unitProduct (H c) T).1 * evol (H c 0) (-(1 / 2)) -
        (evol (H c 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T))) * U T *
          (star (U (1 / 2)) * evol (H c 0) (1 / 2))‖ ≤ C / T ^ K ∧
      ‖star (U (1 / 2)) * evol (H c 0) (1 / 2) - 1‖ ≤ C / T ∧
      ‖evol (H c 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T)) - 1‖ ≤ C / T := by
  have hunit : ∀ c ∈ Λ, ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H c s)) := fun c hc s hs ↦
    (isUnit_cellAvgL_iff_nonAliased (hH c hc s hs)).mpr (hna c hc s hs)
  have hsc : ∀ c ∈ Λ, ContDiffOn ℝ ∞ (H c) (Icc 0 1) := fun c hc ↦
    hsm.comp (contDiffOn_const.prodMk contDiffOn_id) fun s hs ↦ Set.mk_mem_prod hc hs
  exact thm_all_uniform_of_continuous hΛc H hH hunit hsc
    (fun j ↦ (contDiffOn_iteratedDerivWithin_slice hΛ j _ hsm).continuousOn)
    (fun n j ↦ (contDiffOn_iteratedDerivWithin_slice hΛ j _
      (contDiffOn_PhiOn_joint hΛ hsm (fun p hp ↦ hunit p.1 hp.1 p.2 hp.2) n)).continuousOn) K

/-- `thm_all_uniform` for a closed ball of parameters `Λ = closedBall c₀ r`, `r > 0`. -/
theorem thm_all_uniform_ball {c₀ : E} {r : ℝ} (hr : 0 < r) (H : E → ℝ → 𝕄)
    (hsm : ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ H p.1 p.2) (Metric.closedBall c₀ r ×ˢ Icc 0 1))
    (hH : ∀ c ∈ Metric.closedBall c₀ r, ∀ s ∈ Icc (0 : ℝ) 1, (H c s).IsHermitian)
    (hna : ∀ c (hc : c ∈ Metric.closedBall c₀ r) s (hs : s ∈ Icc (0 : ℝ) 1), NonAliased (hH c hc s hs))
    (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c ∈ Metric.closedBall c₀ r, ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄,
      IsEvolution (fun t ↦ corrGen (H c) (PhiOn (Icc 0 1) (H c)) K (1 / T) (t / T)) U 0 T →
      ‖orderedProd (T - 1) (fun j ↦ evol (H c ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) -
        U ((T : ℝ) - 1 / 2) * star (U (1 / 2))‖ ≤ C / T ^ K ∧
      ‖evol (H c 1) (1 / 2) * (unitProduct (H c) T).1 * evol (H c 0) (-(1 / 2)) -
        (evol (H c 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T))) * U T *
          (star (U (1 / 2)) * evol (H c 0) (1 / 2))‖ ≤ C / T ^ K ∧
      ‖star (U (1 / 2)) * evol (H c 0) (1 / 2) - 1‖ ≤ C / T ∧
      ‖evol (H c 1) (1 / 2) * (U ((T : ℝ) - 1 / 2) * star (U T)) - 1‖ ≤ C / T := by
  have hU : UniqueDiffOn ℝ (Metric.closedBall c₀ r) :=
    uniqueDiffOn_convex (convex_closedBall c₀ r)
      (by rw [interior_closedBall c₀ hr.ne']; exact ⟨c₀, Metric.mem_ball_self hr⟩)
  exact thm_all_uniform (isCompact_closedBall c₀ r) hU H hsm hH hna K

end Joint

end RoundedClocksExt
