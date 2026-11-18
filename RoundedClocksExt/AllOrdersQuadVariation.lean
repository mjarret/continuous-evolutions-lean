/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersQuadJets
public import RoundedClocksExt.AllOrdersLinearParam
public import RoundedClocksExt.AllOrdersQuadUnfold

/-!
# Target G2, second order: the coefficient identity varied along a perturbation

Perturb the Hamiltonian along a smooth Hermitian direction, `H_δ(s) = H(s) + δ h(s)`, non-aliased for every `δ`.
The corrections `Φ_l[H_δ]` are jointly smooth in `(δ, s)` (`contDiff_PhiOn_param`), so their jets are
differentiable in `δ`, and the δ-derivative of a jet is the jet of the δ-derivative (`hasDerivAt_iteratedDeriv_param`, AllOrdersQuadUnfold).
Differentiating the coefficient identity in leading-operator form (`linear_identity_leadOp`) at `δ = 0` with the
product rules of `AllOrdersQuadLeading` gives the **varied identity** (`linear_identity_leadOp_variation`): the
first-order variations `Ψ_l = ∂_δ Φ_l[H_δ]|₀` satisfy the same leading-operator equation with an explicit right side
made of the operator changes (gap change and frame turning of `E_j` and of the cell average) applied to the known
jets of `H` and of `Φ_l[H]`. Base `H` arbitrary (not constant), every `d`, non-aliasing only.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator ContDiff
open Complex Matrix Finset
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The first-order variation of the `l`-th canonical correction along `H + δ h`. -/
def corrVar (H h : ℝ → 𝕄) (l : ℕ) (s : ℝ) : 𝕄 :=
  deriv (fun δ : ℝ ↦ PhiOn Set.univ (fun x ↦ H x + δ • h x) l s) 0

theorem deriv_line_apply (H h : ℝ → 𝕄) (x : ℝ) : deriv (fun t : ℝ ↦ H x + t • h x) 0 = h x := by
  simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (h x)).const_add (H x)).deriv

theorem isHermitian_line {H h : ℝ → 𝕄} (hherm : ∀ s, (H s).IsHermitian) (hhh : ∀ s, (h s).IsHermitian)
    (δ s : ℝ) : (H s + δ • h s).IsHermitian := by
  unfold Matrix.IsHermitian at *
  rw [conjTranspose_add, conjTranspose_smul, hherm s, hhh s, star_trivial]

/-- **The varied coefficient identity (Lean).** Let `H`, `h` be smooth and Hermitian with `H + δ h` non-aliased
for every `δ` and `s`, and `Ψ_l = ∂_δ Φ_l[H + δ h]|₀` (`corrVar`). Then at every order `m ≥ 1`, with
`A = ad_{H(s)}` and `A_δ = ad_{H(s) + δ h(s)}`,
`E_m(A) h^{(m)} + Σ_{l=1}^m E_{m−l}(A) Ψ_l^{(m−l)}
  = δ_{m,1}((∂_δ S(A_δ))|₀ H′ + S(A) h′) − (∂_δ E_m(A_δ))|₀ H^{(m)} − Σ_{l=1}^m (∂_δ E_{m−l}(A_δ))|₀ Φ_l^{(m−l)}`.
The same leading operators as in the identity itself act on the variations; the right side is explicit in the
known jets. -/
theorem linear_identity_leadOp_variation [NeZero d] {H h : ℝ → 𝕄} (hH : ContDiff ℝ ∞ H) (hh : ContDiff ℝ ∞ h)
    (hherm : ∀ s, (H s).IsHermitian) (hhh : ∀ s, (h s).IsHermitian)
    (hunit : ∀ δ s : ℝ, IsUnit (cellAvgL (H s + δ • h s))) {m : ℕ} (hm : 1 ≤ m) (s : ℝ) :
    leadOp m (H s) (iteratedDeriv m h s)
        + ∑ l ∈ Icc 1 m, leadOp (m - l) (H s) (iteratedDeriv (m - l) (corrVar H h l) s)
      = (if m = 1 then deriv (fun δ : ℝ ↦ cellAvgL (H s + δ • h s)) 0 (deriv H s) + cellAvgL (H s) (deriv h s)
          else 0)
        - (deriv (fun δ : ℝ ↦ leadOp m (H s + δ • h s) (iteratedDeriv m H s)) 0
          + ∑ l ∈ Icc 1 m, deriv (fun δ : ℝ ↦ leadOp (m - l) (H s + δ • h s)
              (iteratedDeriv (m - l) (PhiOn Set.univ H l) s)) 0) := by
  have hL : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ H p.2 + p.1 • h p.2) :=
    (hH.comp contDiff_snd).add (contDiff_fst.smul (hh.comp contDiff_snd))
  have h0 : (0 : ℕ) ∉ Icc 1 m := by simp
  have hne : ∀ l ∈ Icc 1 m, l ≠ 0 := fun l hl ↦ by simp only [Finset.mem_Icc] at hl; omega
  set Y : ℕ → ℝ → 𝕄 := fun l δ ↦ if l = 0 then iteratedDeriv m (fun x ↦ H x + δ • h x) s
    else iteratedDeriv (m - l) (PhiOn Set.univ (fun x ↦ H x + δ • h x) l) s with hYdef
  set Y' : ℕ → 𝕄 := fun l ↦ if l = 0 then iteratedDeriv m h s
    else iteratedDeriv (m - l) (corrVar H h l) s with hY'def
  set Z : ℝ → 𝕄 := fun δ ↦ if m = 1 then deriv (fun x ↦ H x + δ • h x) s else 0 with hZdef
  set Z' : 𝕄 := if m = 1 then deriv h s else 0 with hZ'def
  have hY : ∀ l ∈ insert 0 (Icc 1 m), HasDerivAt (Y l) (Y' l) 0 := by
    intro l _
    by_cases hl : l = 0
    · have := hasDerivAt_iteratedDeriv_param m hL 0 s
      simp only [deriv_line_apply] at this
      simpa [hYdef, hY'def, hl] using this
    · have hP := contDiff_PhiOn_param (E := ℝ) (fun p : ℝ × ℝ ↦ H p.2 + p.1 • h p.2) hL
        (fun p ↦ hunit p.1 p.2) l
      have := hasDerivAt_iteratedDeriv_param (m - l) hP 0 s
      simpa [hYdef, hY'def, hl, corrVar] using this
  have hZ : HasDerivAt Z Z' 0 := by
    by_cases hm1 : m = 1
    · have := hasDerivAt_iteratedDeriv_param 1 hL 0 s
      simp only [deriv_line_apply, iteratedDeriv_one] at this
      simpa [hZdef, hZ'def, hm1] using this
    · simpa [hZdef, hZ'def, hm1] using hasDerivAt_const (0 : ℝ) (0 : 𝕄)
  have hid : ∀ δ : ℝ, ∑ l ∈ insert 0 (Icc 1 m), leadOp (m - l) (H s + δ • h s) (Y l δ)
      = cellAvgL (H s + δ • h s) (Z δ) := by
    intro δ
    have hδc : ContDiff ℝ ∞ (fun x ↦ H x + δ • h x) :=
      hH.add ((contDiff_const (c := δ)).smul hh)
    have hδ := linear_identity_leadOp (H := fun x ↦ H x + δ • h x) hδc
      (isHermitian_line hherm hhh δ) (hunit δ) hm s
    rw [Finset.sum_insert h0]
    have hs : ∑ l ∈ Icc 1 m, leadOp (m - l) (H s + δ • h s) (Y l δ)
        = ∑ l ∈ Icc 1 m, leadOp (m - l) (H s + δ • h s)
            (iteratedDeriv (m - l) (PhiOn Set.univ (fun x ↦ H x + δ • h x) l) s) :=
      Finset.sum_congr rfl fun l hl ↦ by simp [hYdef, hne l hl]
    rw [hs]
    simp only [hYdef, if_pos rfl, Nat.sub_zero]
    rw [hδ]
    by_cases hm1 : m = 1
    · simp [hZdef, hm1, cellAvgL_apply]
    · simp [hZdef, hm1]
  have key := sum_leadOp_deriv_balance_cellAvg (insert 0 (Icc 1 m)) (fun l ↦ m - l) (H s) (h s) hY hZ hid
  rw [Finset.sum_insert h0, Finset.sum_insert h0] at key
  have hs1 : ∑ l ∈ Icc 1 m, leadOp (m - l) (H s) (Y' l)
      = ∑ l ∈ Icc 1 m, leadOp (m - l) (H s) (iteratedDeriv (m - l) (corrVar H h l) s) :=
    Finset.sum_congr rfl fun l hl ↦ by simp [hY'def, hne l hl]
  have hs2 : ∑ l ∈ Icc 1 m, deriv (fun δ : ℝ ↦ leadOp (m - l) (H s + δ • h s) (Y l 0)) 0
      = ∑ l ∈ Icc 1 m, deriv (fun δ : ℝ ↦ leadOp (m - l) (H s + δ • h s)
          (iteratedDeriv (m - l) (PhiOn Set.univ H l) s)) 0 :=
    Finset.sum_congr rfl fun l hl ↦ by simp [hYdef, hne l hl]
  rw [hs1, hs2] at key
  have hY0 : Y 0 0 = iteratedDeriv m H s := by simp [hYdef]
  have hY'0 : Y' 0 = iteratedDeriv m h s := by simp [hY'def]
  rw [hY0, hY'0] at key
  simp only [Nat.sub_zero] at key
  rw [key]
  by_cases hm1 : m = 1
  · simp [hZdef, hZ'def, hm1]
  · simp [hZdef, hZ'def, hm1]

/-- The balance with a moving right side, needing the identity only for `δ` near `0`. -/
theorem sum_leadOp_deriv_balance_cellAvg_nhds {ι : Type*} (M : Finset ι) (e : ι → ℕ) (H₀ X : 𝕄)
    {Y : ι → ℝ → 𝕄} {Y' : ι → 𝕄} (hY : ∀ m ∈ M, HasDerivAt (Y m) (Y' m) 0) {Z : ℝ → 𝕄} {Z' : 𝕄}
    (hZ : HasDerivAt Z Z' 0)
    (hid : ∀ᶠ δ in nhds (0 : ℝ),
      ∑ m ∈ M, leadOp (e m) (H₀ + δ • X) (Y m δ) = cellAvgL (H₀ + δ • X) (Z δ)) :
    ∑ m ∈ M, leadOp (e m) H₀ (Y' m) =
      deriv (fun δ : ℝ ↦ cellAvgL (H₀ + δ • X)) 0 (Z 0) + cellAvgL H₀ Z' -
        ∑ m ∈ M, deriv (fun δ : ℝ ↦ leadOp (e m) (H₀ + δ • X) (Y m 0)) 0 := by
  have hs := HasDerivAt.fun_sum (u := M) fun m hm ↦ hasDerivAt_leadOp_line_moving (e m) H₀ X (hY m hm)
  have hR' : HasDerivAt (fun δ : ℝ ↦ ∑ m ∈ M, leadOp (e m) (H₀ + δ • X) (Y m δ))
      (deriv (fun δ : ℝ ↦ cellAvgL (H₀ + δ • X)) 0 (Z 0) + cellAvgL H₀ Z') 0 :=
    (hasDerivAt_cellAvgL_line_moving H₀ X hZ).congr_of_eventuallyEq hid
  have := hs.unique hR'
  rw [Finset.sum_add_distrib] at this
  rw [eq_sub_iff_add_eq, add_comm, this]

/-- A smooth bounded reparameterization of the coupling: `θ(δ) = δ` for `|δ| < ε/4` and `|θ(δ)| < ε` for all `δ`. -/
theorem exists_bounded_reparam {ε : ℝ} (hε : 0 < ε) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ δ, |θ δ| < ε) ∧ ∀ᶠ δ in nhds (0 : ℝ), θ δ = δ := by
  let b : ContDiffBump (0 : ℝ) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨fun δ ↦ δ * b δ, contDiff_id.mul b.contDiff, fun δ ↦ ?_, ?_⟩
  · by_cases hδ : |δ| < ε / 2
    · rw [abs_mul, abs_of_nonneg b.nonneg]
      calc |δ| * b δ ≤ |δ| * 1 := mul_le_mul_of_nonneg_left b.le_one (abs_nonneg _)
        _ < ε := by linarith
    · have : b δ = 0 := b.zero_of_le_dist (by simpa [Real.dist_eq] using le_of_not_gt hδ)
      simp [this, hε]
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < ε / 4 by positivity)] with δ hδ
    rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hδ), mul_one]

/-- **The varied coefficient identity, local coupling (Lean).** As `linear_identity_leadOp_variation`, but
non-aliasing of `H + δ h` is assumed only for `|δ| < ε` (uniformly in `s`), not for every real `δ`. This admits
nonscalar directions `h`: e.g. bounded `H`, `h` with `H` uniformly non-aliased. The all-real-`δ` premise of the
earlier theorem forces `h(s)` scalar, so this is the form to use. -/
theorem linear_identity_leadOp_variation_local [NeZero d] {H h : ℝ → 𝕄} (hH : ContDiff ℝ ∞ H)
    (hh : ContDiff ℝ ∞ h) (hherm : ∀ s, (H s).IsHermitian) (hhh : ∀ s, (h s).IsHermitian) {ε : ℝ} (hε : 0 < ε)
    (hunit : ∀ δ : ℝ, |δ| < ε → ∀ s, IsUnit (cellAvgL (H s + δ • h s))) {m : ℕ} (hm : 1 ≤ m) (s : ℝ) :
    leadOp m (H s) (iteratedDeriv m h s)
        + ∑ l ∈ Icc 1 m, leadOp (m - l) (H s) (iteratedDeriv (m - l) (corrVar H h l) s)
      = (if m = 1 then deriv (fun δ : ℝ ↦ cellAvgL (H s + δ • h s)) 0 (deriv H s) + cellAvgL (H s) (deriv h s)
          else 0)
        - (deriv (fun δ : ℝ ↦ leadOp m (H s + δ • h s) (iteratedDeriv m H s)) 0
          + ∑ l ∈ Icc 1 m, deriv (fun δ : ℝ ↦ leadOp (m - l) (H s + δ • h s)
              (iteratedDeriv (m - l) (PhiOn Set.univ H l) s)) 0) := by
  obtain ⟨θ, hθ, hθb, hθ0⟩ := exists_bounded_reparam hε
  have hL : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ H p.2 + p.1 • h p.2) :=
    (hH.comp contDiff_snd).add (contDiff_fst.smul (hh.comp contDiff_snd))
  have hLθ : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ H p.2 + θ p.1 • h p.2) :=
    (hH.comp contDiff_snd).add ((hθ.comp contDiff_fst).smul (hh.comp contDiff_snd))
  have hP := contDiff_PhiOn_param (E := ℝ) (fun p : ℝ × ℝ ↦ H p.2 + θ p.1 • h p.2) hLθ
    (fun p ↦ hunit (θ p.1) (hθb p.1) p.2)
  -- near `δ = 0` the reparameterized corrections are the actual ones
  have hev : ∀ l x, (fun δ : ℝ ↦ PhiOn Set.univ (fun y ↦ H y + θ δ • h y) l x)
      =ᶠ[nhds 0] fun δ ↦ PhiOn Set.univ (fun y ↦ H y + δ • h y) l x := by
    intro l x; filter_upwards [hθ0] with δ hδ; rw [hδ]
  have hcv : ∀ l, (fun x ↦ deriv (fun δ : ℝ ↦ PhiOn Set.univ (fun y ↦ H y + θ δ • h y) l x) 0)
      = corrVar H h l := fun l ↦ funext fun x ↦ (hev l x).deriv_eq
  have h0 : (0 : ℕ) ∉ Icc 1 m := by simp
  have hne : ∀ l ∈ Icc 1 m, l ≠ 0 := fun l hl ↦ by simp only [Finset.mem_Icc] at hl; omega
  set Y : ℕ → ℝ → 𝕄 := fun l δ ↦ if l = 0 then iteratedDeriv m (fun x ↦ H x + δ • h x) s
    else iteratedDeriv (m - l) (PhiOn Set.univ (fun x ↦ H x + δ • h x) l) s with hYdef
  set Y' : ℕ → 𝕄 := fun l ↦ if l = 0 then iteratedDeriv m h s
    else iteratedDeriv (m - l) (corrVar H h l) s with hY'def
  set Z : ℝ → 𝕄 := fun δ ↦ if m = 1 then deriv (fun x ↦ H x + δ • h x) s else 0 with hZdef
  set Z' : 𝕄 := if m = 1 then deriv h s else 0 with hZ'def
  have hY : ∀ l ∈ insert 0 (Icc 1 m), HasDerivAt (Y l) (Y' l) 0 := by
    intro l _
    by_cases hl : l = 0
    · have := hasDerivAt_iteratedDeriv_param m hL 0 s
      simp only [deriv_line_apply] at this
      simpa [hYdef, hY'def, hl] using this
    · have := hasDerivAt_iteratedDeriv_param (m - l) (hP l) 0 s
      simp only [hcv] at this
      have hloc : (fun δ : ℝ ↦ iteratedDeriv (m - l)
            (fun x ↦ PhiOn Set.univ (fun y ↦ H y + θ δ • h y) l x) s) =ᶠ[nhds 0] Y l := by
        filter_upwards [hθ0] with δ hδ; simp [hYdef, hl, hδ]
      simpa [hY'def, hl] using this.congr_of_eventuallyEq hloc.symm
  have hZ : HasDerivAt Z Z' 0 := by
    by_cases hm1 : m = 1
    · have := hasDerivAt_iteratedDeriv_param 1 hL 0 s
      simp only [deriv_line_apply, iteratedDeriv_one] at this
      simpa [hZdef, hZ'def, hm1] using this
    · simpa [hZdef, hZ'def, hm1] using hasDerivAt_const (0 : ℝ) (0 : 𝕄)
  have hid : ∀ᶠ δ in nhds (0 : ℝ), ∑ l ∈ insert 0 (Icc 1 m), leadOp (m - l) (H s + δ • h s) (Y l δ)
      = cellAvgL (H s + δ • h s) (Z δ) := by
    filter_upwards [hθ0] with δ hδ
    have hδc : ContDiff ℝ ∞ (fun x ↦ H x + δ • h x) :=
      hH.add ((contDiff_const (c := δ)).smul hh)
    have hδ' := linear_identity_leadOp (H := fun x ↦ H x + δ • h x) hδc
      (isHermitian_line hherm hhh δ) (fun x ↦ by simpa [hδ] using hunit (θ δ) (hθb δ) x) hm s
    rw [Finset.sum_insert h0]
    have hs : ∑ l ∈ Icc 1 m, leadOp (m - l) (H s + δ • h s) (Y l δ)
        = ∑ l ∈ Icc 1 m, leadOp (m - l) (H s + δ • h s)
            (iteratedDeriv (m - l) (PhiOn Set.univ (fun x ↦ H x + δ • h x) l) s) :=
      Finset.sum_congr rfl fun l hl ↦ by simp [hYdef, hne l hl]
    rw [hs]
    simp only [hYdef, if_pos rfl, Nat.sub_zero]
    rw [hδ']
    by_cases hm1 : m = 1
    · simp [hZdef, hm1, cellAvgL_apply]
    · simp [hZdef, hm1]
  have key := sum_leadOp_deriv_balance_cellAvg_nhds (insert 0 (Icc 1 m)) (fun l ↦ m - l) (H s) (h s) hY hZ hid
  rw [Finset.sum_insert h0, Finset.sum_insert h0] at key
  have hs1 : ∑ l ∈ Icc 1 m, leadOp (m - l) (H s) (Y' l)
      = ∑ l ∈ Icc 1 m, leadOp (m - l) (H s) (iteratedDeriv (m - l) (corrVar H h l) s) :=
    Finset.sum_congr rfl fun l hl ↦ by simp [hY'def, hne l hl]
  have hs2 : ∑ l ∈ Icc 1 m, deriv (fun δ : ℝ ↦ leadOp (m - l) (H s + δ • h s) (Y l 0)) 0
      = ∑ l ∈ Icc 1 m, deriv (fun δ : ℝ ↦ leadOp (m - l) (H s + δ • h s)
          (iteratedDeriv (m - l) (PhiOn Set.univ H l) s)) 0 :=
    Finset.sum_congr rfl fun l hl ↦ by simp [hYdef, hne l hl]
  rw [hs1, hs2] at key
  have hY0 : Y 0 0 = iteratedDeriv m H s := by simp [hYdef]
  have hY'0 : Y' 0 = iteratedDeriv m h s := by simp [hY'def]
  rw [hY0, hY'0] at key
  simp only [Nat.sub_zero] at key
  rw [key]
  by_cases hm1 : m = 1
  · simp [hZdef, hZ'def, hm1]
  · simp [hZdef, hZ'def, hm1]

end RoundedClocksExt
