/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersLinearIdentity
public import RoundedClocksExt.AllOrdersDriftFormal

/-!
# Target G1: the canonical corrections satisfy the linear identity at every order

linear-identity.tex, Proposition `prop:coef`. Write `z = 1/T` and expand the corrected generator of one cell
in the local time `τ ∈ [−½, ½]`: `H_K(s + zτ) = Σ_m z^m κ_m(s, τ)` with
`κ_m(s, τ) = Σ_{n+j=m} τ^j/j! Φ_n^{(j)}(s)` (`Φ_0 = H`; this is `vCoeff`). The coefficient of `z^m` of the
linear identity is

    e^{(i/2) ad_H} κ_m(s, ½) − e^{−(i/2) ad_H} κ_m(s, −½) = δ_{m,1} S(ad_H) H'(s).

`linear_identity_coeff` proves it, for every `m ≥ 1`, for the canonical corrections (`PhiOn univ H`), under
non-aliasing alone (`S(ad_{H(s)})` invertible for every `s`); `H` is `C^∞` and Hermitian. Nothing is assumed
about the size of `H` or of its eigenvalue differences.

The proof is the formal (coefficientwise) version of Lemma `lem:two` (i). Let `X_q(s, τ)` be the `z^q`
coefficient of the cell propagator from `−½` to `τ` (full picture, `fullCoeff`). Then

* `hasDerivAt_fullCoeff`: `∂_τ X_q = −i Σ_{a ≤ q} κ_a X_{q−a}` (with `κ_0 = H(s)`);
* `hasDerivAt_fullCoeff_param`: `∂_s X_q(τ) = −i Σ_{a ≤ q+1} (κ_a(τ) X_{q+1−a}(τ) − X_{q+1−a}(τ) κ_a(−½))`,
  the coefficient form of `z ∂_s G = −i(H_K(s + zτ) G − G H_K(s − z/2))`. Both sides solve the same
  coefficient ODE in `τ` with the same value at `τ = −½` (`fullODE_eq_zero`); the key input is
  `∂_τ κ_{a+1} = ∂_s κ_a` (`hasDerivAt_vCoeff_succ`), and mixed partials commute (`hasDerivAt_partial_comm`).

At `τ = ½`, the cell condition (`X_q(s, ½) = 0` for `1 ≤ q`, `X_0(s, ½) = e^{−iH(s)}`, at every `s`) and
Duhamel's formula for `e^{−iH(s)}` give the identity.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix MeasureTheory
open UnitaryProducts UnitaryProducts.Corrector

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## Partial derivatives in two variables -/

section Partial

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem hasDerivAt_fst_partial {f : ℝ × ℝ → F} (hf : Differentiable ℝ f) (s τ : ℝ) :
    HasDerivAt (fun r ↦ f (r, τ)) (fderiv ℝ f (s, τ) ((1 : ℝ), (0 : ℝ))) s := by
  have h : HasDerivAt (fun r : ℝ ↦ ((r, τ) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s τ)
  exact (hf (s, τ)).hasFDerivAt.comp_hasDerivAt s h

theorem hasDerivAt_snd_partial {f : ℝ × ℝ → F} (hf : Differentiable ℝ f) (s τ : ℝ) :
    HasDerivAt (fun t ↦ f (s, t)) (fderiv ℝ f (s, τ) ((0 : ℝ), (1 : ℝ))) τ := by
  have h : HasDerivAt (fun t : ℝ ↦ ((s, t) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) τ :=
    (hasDerivAt_const τ s).prodMk (hasDerivAt_id τ)
  exact (hf (s, τ)).hasFDerivAt.comp_hasDerivAt τ h

/-- **Mixed partials commute** (`C²` in two real variables): `∂_τ ∂_s f = ∂_s ∂_τ f`. -/
theorem hasDerivAt_partial_comm {f : ℝ × ℝ → F} (hf : ContDiff ℝ 2 f) (s τ : ℝ) :
    HasDerivAt (fun t ↦ deriv (fun r ↦ f (r, t)) s)
      (deriv (fun r ↦ deriv (fun t ↦ f (r, t)) τ) s) τ := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf' : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have e1 : (fun t ↦ deriv (fun r ↦ f (r, t)) s) = fun t ↦ fderiv ℝ f (s, t) ((1 : ℝ), (0 : ℝ)) :=
    funext fun t ↦ (hasDerivAt_fst_partial hd s t).deriv
  have e2 : (fun r ↦ deriv (fun t ↦ f (r, t)) τ) = fun r ↦ fderiv ℝ f (r, τ) ((0 : ℝ), (1 : ℝ)) :=
    funext fun r ↦ (hasDerivAt_snd_partial hd r τ).deriv
  have hsym := (hf.contDiffAt (x := (s, τ))).isSymmSndFDerivAt (by simp)
  have ht := hasDerivAt_snd_partial hf' s τ
  have hs := hasDerivAt_fst_partial hf' s τ
  have A := (ContinuousLinearMap.apply ℝ F ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt τ ht
  have B := (ContinuousLinearMap.apply ℝ F ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt s hs
  rw [e1, e2]
  have hB : deriv (fun r ↦ fderiv ℝ f (r, τ) ((0 : ℝ), (1 : ℝ))) s
      = fderiv ℝ (fderiv ℝ f) (s, τ) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) := B.deriv
  rw [hB, hsym ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))]
  exact A

end Partial

/-! ## Uniqueness for the full-picture coefficient ODE -/

theorem evol_mul_evol_neg (B : 𝕄) (u : ℝ) : evol B u * evol B (-u) = 1 := by
  rw [← evol_add, add_neg_cancel, evol_zero]

theorem evol_commute_self (B : 𝕄) (u : ℝ) : B * evol B u = evol B u * B := by
  have h := ((commute_evol B u).smul_left I).eq
  rwa [smul_smul, mul_neg, I_mul_I, neg_neg, one_smul] at h

/-- **Uniqueness.** If `Y_q' = −i Σ_{a ≤ q} k_a Y_{q−a}` with `k_0 = B` constant and `Y_q(−½) = 0` for every
`q`, then `Y = 0`. -/
theorem fullODE_eq_zero {B : 𝕄} {k Y : ℕ → ℝ → 𝕄} (hk0 : ∀ τ, k 0 τ = B)
    (hY : ∀ q τ, HasDerivAt (Y q) ((-I) • ∑ a ∈ Finset.range (q + 1), k a τ * Y (q - a) τ) τ)
    (h0 : ∀ q, Y q (-1 / 2) = 0) : ∀ q τ, Y q τ = 0 := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    have hY' : ∀ τ, HasDerivAt (Y q) ((-I) • (B * Y q τ)) τ := by
      intro τ
      refine (hY q τ).congr_deriv ?_
      rw [Finset.sum_eq_single 0 (fun a ha ha0 ↦ by
        rw [Finset.mem_range] at ha
        rw [ih (q - a) (by omega) τ, Matrix.mul_zero]) (by simp), hk0, Nat.sub_zero]
    have hF : ∀ τ, HasDerivAt (fun t ↦ evol B (-t) * Y q t) 0 τ := by
      intro τ
      have he := (hasDerivAt_evol B (-τ)).scomp τ (hasDerivAt_neg τ)
      have h := he.mul (hY' τ)
      refine h.congr_deriv ?_
      have hc := evol_commute_self B (-τ)
      simp only [Function.comp_apply, neg_smul, one_smul, neg_mul, neg_neg, Matrix.smul_mul, Matrix.mul_neg,
        Matrix.mul_smul]
      rw [hc, Matrix.mul_assoc, add_neg_cancel]
    have hconst := is_const_of_deriv_eq_zero (fun τ ↦ (hF τ).differentiableAt) (fun τ ↦ (hF τ).deriv)
    intro τ
    have h1 := hconst τ (-1 / 2)
    simp only [h0 q, Matrix.mul_zero] at h1
    calc Y q τ = (evol B τ * evol B (-τ)) * Y q τ := by rw [evol_mul_evol_neg, Matrix.one_mul]
      _ = evol B τ * (evol B (-τ) * Y q τ) := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [h1, Matrix.mul_zero]

/-! ## The full-picture cell coefficients -/

/-- `X_q(s, τ) = e^{−iτH(s)} W_q(s, τ) e^{−iH(s)/2}`: the `z^q` coefficient of the cell propagator from local
time `−½` to `τ` (`W` the interaction-picture Dyson coefficients of the generator family `κ`). -/
def fullCoeff (H : ℝ → 𝕄) (κ : ℕ → ℝ → ℝ → 𝕄) (q : ℕ) (s τ : ℝ) : 𝕄 :=
  evol (H s) τ * dysonG (fun m t ↦ conjH (H s) (κ m s t) t) q τ * evol (H s) (1 / 2)

theorem continuous_conjH_fam (B : 𝕄) {f : ℝ → 𝕄} (hf : Continuous f) :
    Continuous (fun t ↦ conjH B (f t) t) := by
  unfold conjH
  exact (((continuous_evol' B).comp continuous_neg).mul hf).mul (continuous_evol' B)

/-- **The τ-equation.** `∂_τ X_q = −i Σ_{a ≤ q} κ_a X_{q−a}`, `κ_0 = H(s)`. -/
theorem hasDerivAt_fullCoeff {H : ℝ → 𝕄} {κ : ℕ → ℝ → ℝ → 𝕄} {s : ℝ} (hκ0 : ∀ τ, κ 0 s τ = H s)
    (hc : ∀ m, Continuous (κ m s)) (q : ℕ) (τ : ℝ) :
    HasDerivAt (fun t ↦ fullCoeff H κ q s t)
      ((-I) • ∑ a ∈ Finset.range (q + 1), κ a s τ * fullCoeff H κ (q - a) s τ) τ := by
  set B := H s with hB
  set g : ℕ → ℝ → 𝕄 := fun m t ↦ conjH B (κ m s t) t with hg
  set c := evol B (1 / 2)
  have hgc : ∀ m, Continuous (g m) := fun m ↦ continuous_conjH_fam B (hc m)
  have h := ((hasDerivAt_evol B τ).mul (hasDerivAt_dysonG hgc q τ)).mul_const c
  have hfun : (fun t ↦ fullCoeff H κ q s t) = fun t ↦ evol B t * dysonG g q t * c := rfl
  rw [hfun]
  refine h.congr_deriv ?_
  have hsum : evol B τ * dysonDerivG g q τ * c
      = (-I) • ∑ m ∈ Finset.range q, κ (m + 1) s τ * (evol B τ * dysonG g (q - (m + 1)) τ * c) := by
    rw [dysonDerivG, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    rw [show q - (m + 1) = q - 1 - m by omega]
    rw [show g (m + 1) τ = evol B (-τ) * κ (m + 1) s τ * evol B τ from rfl]
    calc evol B τ * (evol B (-τ) * κ (m + 1) s τ * evol B τ * dysonG g (q - 1 - m) τ) * c
        = (evol B τ * evol B (-τ)) * κ (m + 1) s τ * (evol B τ * dysonG g (q - 1 - m) τ * c) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [evol_mul_evol_neg, Matrix.one_mul]
  have hfc : ∀ a, fullCoeff H κ a s τ = evol B τ * dysonG g a τ * c := fun a ↦ rfl
  simp only [hfc]
  rw [Finset.sum_range_succ', hκ0, Nat.sub_zero, smul_add, ← hsum, Matrix.add_mul, add_comm]
  congr 1
  simp only [Matrix.smul_mul, Matrix.mul_assoc]

/-- Joint smoothness of `(s, τ) ↦ X_q(s, τ)`. -/
theorem contDiff_fullCoeff {H : ℝ → 𝕄} {κ : ℕ → ℝ → ℝ → 𝕄} (hH : ContDiff ℝ ∞ H)
    (hκ : ∀ m, ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ κ m p.1 p.2)) (q : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ fullCoeff H κ q p.1 p.2) := by
  unfold fullCoeff
  have hg : ∀ m, ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ conjH (H p.1) (κ m p.1 p.2) p.2) := fun m ↦ by
    unfold conjH
    exact ((contDiff_evol_param hH contDiff_snd.neg).mul (hκ m)).mul (contDiff_evol_param hH contDiff_snd)
  have hW := contDiff_dysonG_param (E := ℝ) hg q
  exact ((contDiff_evol_param hH contDiff_snd).mul hW).mul (contDiff_evol_param hH contDiff_const)

/-- The value at the start of the cell: `X_q(s, −½) = δ_{q,0}`. -/
theorem fullCoeff_start (H : ℝ → 𝕄) (κ : ℕ → ℝ → ℝ → 𝕄) (q : ℕ) (s : ℝ) :
    fullCoeff H κ q s (-1 / 2) = if q = 0 then 1 else 0 := by
  unfold fullCoeff
  split_ifs with hq
  · subst hq
    rw [dysonG_zero, Matrix.mul_one, ← evol_add]
    norm_num [evol_zero]
  · rw [dysonG_start_eq_zero _ (by omega), Matrix.mul_zero, Matrix.zero_mul]

/-! ## The algebraic step -/

/-- The triangle swap `Σ_{a ≤ N} Σ_{c ≤ N−a} F a c = Σ_{a ≤ N} Σ_{c ≤ N−a} F c a`. -/
theorem sum_triangle_swap (N : ℕ) (F : ℕ → ℕ → 𝕄) :
    ∑ a ∈ Finset.range (N + 1), ∑ c ∈ Finset.range (N + 1 - a), F a c
      = ∑ a ∈ Finset.range (N + 1), ∑ c ∈ Finset.range (N + 1 - a), F c a := by
  rw [Finset.sum_comm' (s' := fun c ↦ Finset.range (N + 1 - c)) (t' := Finset.range (N + 1))]
  intro a c
  simp only [Finset.mem_range]
  omega

/-- **The algebraic identity behind `∂_τ` of the two-endpoint formula.** For sequences with
`xd_b = −i Σ_{c ≤ b} k_c x_{b−c}`, `kτ_0 = 0`, `kτ_{a+1} = ks_a`, `km_0 = k_0` and `[k_0, x_0] = 0`. -/
theorem linCoef_alg (k km ks kτ x xd : ℕ → 𝕄) (q : ℕ)
    (hxd : ∀ b, xd b = (-I) • ∑ c ∈ Finset.range (b + 1), k c * x (b - c))
    (hkτ0 : kτ 0 = 0) (hkτ : ∀ a, kτ (a + 1) = ks a) (hkm0 : km 0 = k 0) (hcomm : k 0 * x 0 = x 0 * k 0) :
    ∑ a ∈ Finset.range (q + 2), (kτ a * x (q + 1 - a) + k a * xd (q + 1 - a) - xd (q + 1 - a) * km a)
      = ∑ a ∈ Finset.range (q + 1), ks a * x (q - a)
        + ∑ a ∈ Finset.range (q + 1), k a * ((-I) • ∑ c ∈ Finset.range (q + 2 - a),
            (k c * x (q + 1 - a - c) - x (q + 1 - a - c) * km c)) := by
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hP : ∑ a ∈ Finset.range (q + 2), kτ a * x (q + 1 - a) = ∑ a ∈ Finset.range (q + 1), ks a * x (q - a) := by
    rw [Finset.sum_range_succ', hkτ0, Matrix.zero_mul, add_zero]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hkτ, show q + 1 - (a + 1) = q - a by omega]
  rw [hP, add_sub_assoc]
  congr 1
  -- the double sums
  set F1 : ℕ → ℕ → 𝕄 := fun a c ↦ k a * (k c * x (q + 1 - a - c)) with hF1
  set F2 : ℕ → ℕ → 𝕄 := fun a c ↦ k c * x (q + 1 - a - c) * km a with hF2
  have hA1 : ∑ a ∈ Finset.range (q + 2), k a * xd (q + 1 - a)
      = (-I) • ∑ a ∈ Finset.range (q + 1 + 1), ∑ c ∈ Finset.range (q + 1 + 1 - a), F1 a c := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_range] at ha
    rw [hxd, Matrix.mul_smul, Finset.mul_sum, show q + 1 - a + 1 = q + 1 + 1 - a by omega]
  have hA2 : ∑ a ∈ Finset.range (q + 2), xd (q + 1 - a) * km a
      = (-I) • ∑ a ∈ Finset.range (q + 1 + 1), ∑ c ∈ Finset.range (q + 1 + 1 - a), F2 a c := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_range] at ha
    rw [hxd, Matrix.smul_mul, Finset.sum_mul, show q + 1 - a + 1 = q + 1 + 1 - a by omega]
  rw [hA1, hA2, sum_triangle_swap (q + 1) F2, ← smul_sub]
  rw [Finset.sum_range_succ (fun a ↦ ∑ c ∈ Finset.range (q + 1 + 1 - a), F1 a c),
    Finset.sum_range_succ (fun a ↦ ∑ c ∈ Finset.range (q + 1 + 1 - a), F2 c a)]
  simp only [show q + 1 + 1 - (q + 1) = 1 by omega, Finset.sum_range_one, hF1, hF2, Nat.sub_zero,
    Nat.sub_self, hkm0]
  rw [Matrix.mul_assoc (k (q + 1)) (x 0) (k 0), ← hcomm, ← Matrix.mul_assoc]
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.mem_range] at ha
  rw [show q + 1 + 1 - a = q + 2 - a by omega, ← Finset.sum_sub_distrib, Matrix.mul_smul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [Finset.mem_range] at hc
  rw [Matrix.mul_sub, show q + 1 - c - a = q + 1 - a - c by omega, Matrix.mul_assoc]

/-! ## The two-endpoint formula for `∂_s X_q` -/

/-- The right side of the two-endpoint formula: `−i Σ_{a ≤ q+1} (κ_a(τ) X_{q+1−a}(τ) − X_{q+1−a}(τ) κ_a(−½))`. -/
def fullR (H : ℝ → 𝕄) (κ : ℕ → ℝ → ℝ → 𝕄) (q : ℕ) (s τ : ℝ) : 𝕄 :=
  (-I) • ∑ a ∈ Finset.range (q + 2),
    (κ a s τ * fullCoeff H κ (q + 1 - a) s τ - fullCoeff H κ (q + 1 - a) s τ * κ a s (-1 / 2))

/-- **Lemma `lem:two` (i), coefficient form.** If `∂_τ κ_{a+1}(s, τ) = ∂_s κ_a(s, τ)` and `κ_0(s, τ) = H(s)`,
then `∂_s X_q(s, τ) = −i Σ_{a ≤ q+1} (κ_a(τ) X_{q+1−a}(τ) − X_{q+1−a}(τ) κ_a(−½))`. -/
theorem hasDerivAt_fullCoeff_param {H : ℝ → 𝕄} {κ : ℕ → ℝ → ℝ → 𝕄} (hH : ContDiff ℝ ∞ H)
    (hκ : ∀ m, ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ κ m p.1 p.2)) (hκ0 : ∀ s τ, κ 0 s τ = H s)
    (hshift : ∀ m s τ, HasDerivAt (fun t ↦ κ (m + 1) s t) (deriv (fun r ↦ κ m r τ) s) τ)
    (q : ℕ) (s τ : ℝ) :
    HasDerivAt (fun r ↦ fullCoeff H κ q r τ) (fullR H κ q s τ) s := by
  have hXc := contDiff_fullCoeff hH hκ
  have hXd : ∀ q, Differentiable ℝ (fun p : ℝ × ℝ ↦ fullCoeff H κ q p.1 p.2) :=
    fun q ↦ (hXc q).differentiable (by simp)
  have hκd : ∀ m, Differentiable ℝ (fun p : ℝ × ℝ ↦ κ m p.1 p.2) :=
    fun m ↦ (hκ m).differentiable (by simp)
  have hcont : ∀ r m, Continuous (κ m r) := fun r m ↦
    ((hκ m).continuous.comp (continuous_const.prodMk continuous_id) :)
  -- `Z q t = ∂_s X_q(s, t)`
  set Z : ℕ → ℝ → 𝕄 := fun q t ↦ deriv (fun r ↦ fullCoeff H κ q r t) s with hZ
  have hZs : ∀ q t, HasDerivAt (fun r ↦ fullCoeff H κ q r t) (Z q t) s := fun q t ↦
    ((hasDerivAt_fst_partial (hXd q) s t).differentiableAt).hasDerivAt
  have hκs : ∀ m t, HasDerivAt (fun r ↦ κ m r t) (deriv (fun r ↦ κ m r t) s) s := fun m t ↦
    ((hasDerivAt_fst_partial (hκd m) s t).differentiableAt).hasDerivAt
  -- `∂_τ Z_q = −i Σ (∂_s κ_a X_{q−a} + κ_a Z_{q−a})`
  have hZτ : ∀ q t, HasDerivAt (Z q) ((-I) • ∑ a ∈ Finset.range (q + 1),
      (deriv (fun r ↦ κ a r t) s * fullCoeff H κ (q - a) s t + κ a s t * Z (q - a) t)) t := by
    intro q t
    have h := hasDerivAt_partial_comm ((hXc q).of_le (by exact_mod_cast (natCast_le_infty 2))) s t
    have e : (fun r ↦ deriv (fun t' ↦ fullCoeff H κ q r t') t)
        = fun r ↦ (-I) • ∑ a ∈ Finset.range (q + 1), κ a r t * fullCoeff H κ (q - a) r t :=
      funext fun r ↦ (hasDerivAt_fullCoeff (hκ0 r) (hcont r) q t).deriv
    have hd : HasDerivAt (fun r ↦ (-I) • ∑ a ∈ Finset.range (q + 1), κ a r t * fullCoeff H κ (q - a) r t)
        ((-I) • ∑ a ∈ Finset.range (q + 1),
          (deriv (fun r ↦ κ a r t) s * fullCoeff H κ (q - a) s t + κ a s t * Z (q - a) t)) s := by
      refine HasDerivAt.const_smul (-I) ?_
      have := HasDerivAt.sum (u := Finset.range (q + 1)) fun a _ ↦ (hκs a t).mul (hZs (q - a) t)
      refine (this.congr_deriv rfl).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)
      simp
    simp only [e, hd.deriv] at h
    exact h
  -- `∂_τ R_q`
  set kτ : ℕ → ℝ → 𝕄 := fun a t ↦ match a with
    | 0 => 0
    | m + 1 => deriv (fun r ↦ κ m r t) s with hkτ
  have hκτ : ∀ a t, HasDerivAt (fun t' ↦ κ a s t') (kτ a t) t := by
    intro a t
    cases a with
    | zero =>
      have : (fun t' ↦ κ 0 s t') = fun _ ↦ H s := funext fun t' ↦ hκ0 s t'
      rw [this]; exact hasDerivAt_const t (H s)
    | succ m => exact hshift m s t
  have hX : ∀ b t, HasDerivAt (fun t' ↦ fullCoeff H κ b s t')
      ((-I) • ∑ c ∈ Finset.range (b + 1), κ c s t * fullCoeff H κ (b - c) s t) t :=
    fun b t ↦ hasDerivAt_fullCoeff (hκ0 s) (hcont s) b t
  have hRτ : ∀ q t, HasDerivAt (fun t' ↦ fullR H κ q s t')
      ((-I) • ∑ a ∈ Finset.range (q + 2),
        (kτ a t * fullCoeff H κ (q + 1 - a) s t
          + κ a s t * ((-I) • ∑ c ∈ Finset.range (q + 1 - a + 1), κ c s t * fullCoeff H κ (q + 1 - a - c) s t)
          - ((-I) • ∑ c ∈ Finset.range (q + 1 - a + 1), κ c s t * fullCoeff H κ (q + 1 - a - c) s t)
              * κ a s (-1 / 2))) t := by
    intro q t
    refine HasDerivAt.const_smul (-I) ?_
    have := HasDerivAt.sum (u := Finset.range (q + 2)) fun a _ ↦
      (((hκτ a t).mul (hX (q + 1 - a) t))).sub ((hX (q + 1 - a) t).mul_const (κ a s (-1 / 2)))
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      abel
    · simp
  -- `Y = Z − R` solves the homogeneous equation and starts at `0`
  have hY : ∀ q t, HasDerivAt (fun t' ↦ Z q t' - fullR H κ q s t')
      ((-I) • ∑ a ∈ Finset.range (q + 1), κ a s t * (Z (q - a) t - fullR H κ (q - a) s t)) t := by
    intro q t
    refine ((hZτ q t).sub (hRτ q t)).congr_deriv ?_
    have halg := linCoef_alg (fun a ↦ κ a s t) (fun a ↦ κ a s (-1 / 2)) (fun a ↦ deriv (fun r ↦ κ a r t) s)
      (fun a ↦ kτ a t) (fun b ↦ fullCoeff H κ b s t)
      (fun b ↦ (-I) • ∑ c ∈ Finset.range (b + 1), κ c s t * fullCoeff H κ (b - c) s t) q
      (fun b ↦ rfl) rfl (fun a ↦ rfl) (show κ 0 s (-1 / 2) = κ 0 s t by rw [hκ0, hκ0]) (by
        simp only [hκ0, fullCoeff, dysonG_zero, Matrix.mul_one]
        rw [← Matrix.mul_assoc, evol_commute_self, Matrix.mul_assoc, Matrix.mul_assoc, evol_commute_self,
          ← Matrix.mul_assoc])
    simp only at halg
    have hsplit : ∀ a ∈ Finset.range (q + 1), κ a s t * (Z (q - a) t - fullR H κ (q - a) s t)
        = κ a s t * Z (q - a) t - κ a s t * fullR H κ (q - a) s t := fun a _ ↦ Matrix.mul_sub _ _ _
    have hR : ∀ a ∈ Finset.range (q + 1), κ a s t * fullR H κ (q - a) s t
        = κ a s t * ((-I) • ∑ c ∈ Finset.range (q + 2 - a),
            (κ c s t * fullCoeff H κ (q + 1 - a - c) s t - fullCoeff H κ (q + 1 - a - c) s t * κ c s (-1 / 2))) := by
      intro a ha
      rw [Finset.mem_range] at ha
      rw [fullR, show q - a + 2 = q + 2 - a by omega]
      refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun c _ ↦ ?_))
      rw [show q - a + 1 - c = q + 1 - a - c by omega]
    have hRHS : ∑ a ∈ Finset.range (q + 1), κ a s t * (Z (q - a) t - fullR H κ (q - a) s t)
        = ∑ a ∈ Finset.range (q + 1), κ a s t * Z (q - a) t
          - ∑ a ∈ Finset.range (q + 1), κ a s t * ((-I) • ∑ c ∈ Finset.range (q + 2 - a),
            (κ c s t * fullCoeff H κ (q + 1 - a - c) s t - fullCoeff H κ (q + 1 - a - c) s t * κ c s (-1 / 2))) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a ha ↦ by rw [hsplit a ha, hR a ha]
    rw [hRHS, halg, Finset.sum_add_distrib, smul_add, smul_add, smul_sub]
    abel
  have hY0 : ∀ q, Z q (-1 / 2) - fullR H κ q s (-1 / 2) = 0 := by
    intro q
    have hZ0 : Z q (-1 / 2) = 0 := by
      simp only [hZ, fullCoeff_start]
      exact deriv_const _ _
    rw [hZ0, zero_sub, neg_eq_zero, fullR]
    refine (smul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ ↦ ?_))
    rw [fullCoeff_start]
    split_ifs <;> simp
  have hYz := fullODE_eq_zero (B := H s) (k := fun a t ↦ κ a s t)
    (Y := fun q t ↦ Z q t - fullR H κ q s t) (fun t ↦ hκ0 s t) hY hY0
  have := hZs q τ
  rwa [sub_eq_zero.mp (hYz q τ)] at this

/-! ## Instantiation: the corrected generator of the cell -/

theorem hasDerivAt_pow_div_factorial (n : ℕ) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ (n + 1) / ((n + 1).factorial : ℝ)) (t ^ n / (n.factorial : ℝ)) t := by
  have h := (hasDerivAt_pow (n + 1) t).div_const ((n + 1).factorial : ℝ)
  convert h using 1
  rw [Nat.factorial_succ]
  push_cast
  field_simp

/-- **`∂_τ κ_{m+1} = ∂_s κ_m`** for the cell generator `κ_m(s, τ) = Σ_{n+j=m} τ^j/j! Φ_n^{(j)}(s)` (`vCoeff`). -/
theorem hasDerivAt_vCoeff_succ {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} (hH : ContDiff ℝ ∞ H)
    (hΦ : ∀ l, ContDiff ℝ ∞ (Φ l)) (m : ℕ) (s τ : ℝ) :
    HasDerivAt (fun t ↦ vCoeff H Φ (m + 1) s t) (deriv (fun r ↦ vCoeff H Φ m r τ) s) τ := by
  have hdH : ∀ k, HasDerivAt (iteratedDeriv k H) (iteratedDeriv (k + 1) H s) s := fun k ↦ by
    rw [iteratedDeriv_succ]
    exact ((contDiff_iteratedDeriv hH k).differentiable (by simp) s).hasDerivAt
  have hdΦ : ∀ l k, HasDerivAt (iteratedDeriv k (Φ l)) (iteratedDeriv (k + 1) (Φ l) s) s := fun l k ↦ by
    rw [iteratedDeriv_succ]
    exact ((contDiff_iteratedDeriv (hΦ l) k).differentiable (by simp) s).hasDerivAt
  -- the `s`-derivative of `κ_m`
  have hs : HasDerivAt (fun r ↦ vCoeff H Φ m r τ)
      ((τ ^ m / m.factorial : ℝ) • iteratedDeriv (m + 1) H s +
        ∑ l ∈ Finset.Icc 1 m, (τ ^ (m - l) / (m - l).factorial : ℝ) • iteratedDeriv (m - l + 1) (Φ l) s) s := by
    unfold vCoeff
    simp only [Complex.coe_smul]
    have := ((hdH m).const_smul ((τ ^ m / m.factorial : ℝ))).add (HasDerivAt.sum (u := Finset.Icc 1 m) fun l _ ↦
      (hdΦ l (m - l)).const_smul ((τ ^ (m - l) / (m - l).factorial : ℝ)))
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)
    simp
  rw [hs.deriv]
  unfold vCoeff
  simp only [Complex.coe_smul]
  simp_rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
  simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul]
  have key : ∀ t : ℝ, ∑ l ∈ Finset.Icc 1 m, (t ^ (m + 1 - l) / ((m + 1 - l).factorial : ℝ)) • iteratedDeriv (m + 1 - l) (Φ l) s
      = ∑ l ∈ Finset.Icc 1 m, (t ^ (m - l + 1) / ((m - l + 1).factorial : ℝ)) • iteratedDeriv (m - l + 1) (Φ l) s :=
    fun t ↦ Finset.sum_congr rfl fun l hl ↦ by
      rw [Finset.mem_Icc] at hl
      rw [show m + 1 - l = m - l + 1 by omega]
  simp_rw [key]
  have h1 := (hasDerivAt_pow_div_factorial m τ).smul_const (iteratedDeriv (m + 1) H s)
  have h2 := HasDerivAt.sum (u := Finset.Icc 1 m) fun l hl ↦
    (hasDerivAt_pow_div_factorial (m - l) τ).smul_const (iteratedDeriv (m - l + 1) (Φ l) s)
  have h3 := (h1.add h2).add_const (iteratedDeriv 0 (Φ (m + 1)) s)
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  simp [add_assoc]

theorem contDiff_vCoeff_pair {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} (hH : ContDiff ℝ ∞ H)
    (hΦ : ∀ l, ContDiff ℝ ∞ (Φ l)) (m : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ vCoeff H Φ m p.1 p.2) := contDiff_vCoeff hH hΦ m

theorem vCoeff_zero_eq (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (s τ : ℝ) : vCoeff H Φ 0 s τ = H s := by
  simp [vCoeff]

/-- **Proposition `prop:coef` (Lean).** Under non-aliasing (`S(ad_{H(s)})` invertible for every `s`), for `H`
`C^∞` and Hermitian, the canonical corrections `Φ = PhiOn univ H` satisfy the linear identity at every order
`m ≥ 1`: with `κ_m(s, τ) = Σ_{n+j=m} τ^j/j! Φ_n^{(j)}(s)` (`Φ_0 = H`, `vCoeff`),

    e^{(i/2) ad_H} κ_m(s, ½) − e^{−(i/2) ad_H} κ_m(s, −½) = δ_{m,1} S(ad_H) H'(s).

No width bound. -/
theorem linear_identity_coeff [NeZero d] {H : ℝ → 𝕄} (hH : ContDiff ℝ ∞ H) (hherm : ∀ s, (H s).IsHermitian)
    (hunit : ∀ s, IsUnit (cellAvgL (H s))) {m : ℕ} (hm : 1 ≤ m) (s : ℝ) :
    conjH (H s) (vCoeff H (PhiOn univ H) m s (1 / 2)) (1 / 2)
        - conjH (H s) (vCoeff H (PhiOn univ H) m s (-1 / 2)) (-1 / 2)
      = if m = 1 then cellAvg (H s) (deriv H s) else 0 := by
  set Φ := PhiOn univ H with hΦdef
  have hΦ : ∀ l, ContDiff ℝ ∞ (Φ l) := fun l ↦
    contDiffOn_univ.1 (contDiffOn_PhiOn_of_isUnit uniqueDiffOn_univ H (fun s _ ↦ hunit s) hH.contDiffOn l)
  set κ : ℕ → ℝ → ℝ → 𝕄 := fun a r t ↦ vCoeff H Φ a r t with hκdef
  have hκ0 : ∀ r t, κ 0 r t = H r := fun r t ↦ vCoeff_zero_eq H Φ r t
  have hfull := hasDerivAt_fullCoeff_param hH (contDiff_vCoeff_pair hH hΦ) hκ0
    (fun a r t ↦ hasDerivAt_vCoeff_succ hH hΦ a r t) (m - 1) s (1 / 2)
  -- the cell condition: `X_q(r, ½) = δ_{q,0} e^{−iH(r)}`
  have hcell : ∀ q r, fullCoeff H κ q r (1 / 2) = if q = 0 then evol (H r) 1 else 0 := by
    intro q r
    have hdy : dysonG (fun a t ↦ conjH (H r) (κ a r t) t) q (1 / 2) = cellCoeff H Φ q r := rfl
    unfold fullCoeff
    rw [hdy]
    split_ifs with hq
    · subst hq
      rw [cellCoeff, dyson_zero, Matrix.mul_one, ← evol_add]
      norm_num
    · have h0 := cellCoeffOn_PhiOn_eq_zero_of_isUnit (D := univ) H (fun s _ ↦ hunit s) q (by omega) r (mem_univ r)
      rw [cellCoeffOn_univ] at h0
      rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  have hfun : (fun r ↦ fullCoeff H κ (m - 1) r (1 / 2))
      = fun r ↦ if m - 1 = 0 then evol (H r) 1 else 0 := funext fun r ↦ hcell (m - 1) r
  rw [hfun] at hfull
  -- the right side at `τ = ½` collapses to the `a = m` term
  have hR : fullR H κ (m - 1) s (1 / 2)
      = (-I) • (κ m s (1 / 2) * evol (H s) 1 - evol (H s) 1 * κ m s (-1 / 2)) := by
    rw [fullR, show m - 1 + 2 = m + 1 by omega, Finset.sum_range_succ,
      Finset.sum_eq_zero fun a ha ↦ by
        rw [Finset.mem_range] at ha
        rw [hcell, if_neg (by omega)]; simp,
      zero_add, show m - 1 + 1 - m = 0 by omega, hcell, if_pos rfl]
  rw [hR] at hfull
  set B := H s
  set c := evol B (1 / 2)
  have hcc : c * c = evol B 1 := by rw [← evol_add]; norm_num
  have hcci : c * evol B (-1 / 2) = 1 := by rw [← evol_add]; norm_num [evol_zero]
  have hcic : evol B (-1 / 2) * c = 1 := by rw [← evol_add]; norm_num [evol_zero]
  -- conjugate `κ₊E − Eκ₋` by `e^{iH/2}` on both sides
  have hconj : conjH B (κ m s (1 / 2)) (1 / 2) - conjH B (κ m s (-1 / 2)) (-1 / 2)
      = evol B (-1 / 2) * (κ m s (1 / 2) * evol B 1 - evol B 1 * κ m s (-1 / 2)) * evol B (-1 / 2) := by
    rw [conjH, conjH, ← hcc, show (-(1 / 2 : ℝ)) = -1 / 2 by ring, show (-(-1 / 2 : ℝ)) = 1 / 2 by ring]
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · rw [show evol B (-1 / 2) * (κ m s (1 / 2) * (c * c)) * evol B (-1 / 2)
          = evol B (-1 / 2) * κ m s (1 / 2) * c * (c * evol B (-1 / 2)) by simp only [Matrix.mul_assoc], hcci,
        Matrix.mul_one]
    · rw [show evol B (-1 / 2) * (c * c * κ m s (-1 / 2)) * evol B (-1 / 2)
          = (evol B (-1 / 2) * c) * c * κ m s (-1 / 2) * evol B (-1 / 2) by simp only [Matrix.mul_assoc], hcic,
        Matrix.one_mul]
  show conjH B (κ m s (1 / 2)) (1 / 2) - conjH B (κ m s (-1 / 2)) (-1 / 2) = _
  rw [hconj]
  by_cases hm1 : m = 1
  · subst hm1
    simp only [Nat.sub_self, ↓reduceIte] at hfull
    have hD := hasDerivAt_evol_one_comp ((hH.differentiable (by simp) s).hasDerivAt) (hherm s)
    have heq := hfull.unique hD
    have heq' : κ 1 s (1 / 2) * evol B 1 - evol B 1 * κ 1 s (-1 / 2) = c * cellAvg B (deriv H s) * c :=
      smul_right_injective 𝕄 (neg_ne_zero.2 I_ne_zero) heq
    rw [heq', if_pos rfl]
    rw [show evol B (-1 / 2) * (c * cellAvg B (deriv H s) * c) * evol B (-1 / 2)
        = (evol B (-1 / 2) * c) * cellAvg B (deriv H s) * (c * evol B (-1 / 2)) by simp only [Matrix.mul_assoc],
      hcic, hcci, Matrix.one_mul, Matrix.mul_one]
  · simp only [show m - 1 ≠ 0 by omega, ↓reduceIte] at hfull
    have heq := hfull.unique (hasDerivAt_const s (0 : 𝕄))
    have heq' : κ m s (1 / 2) * evol B 1 - evol B 1 * κ m s (-1 / 2) = 0 :=
      (smul_eq_zero.mp heq).resolve_left (neg_ne_zero.2 I_ne_zero)
    rw [heq', if_neg hm1, Matrix.mul_zero, Matrix.zero_mul]

end RoundedClocksExt
