/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.LZFirstMatrix
public import RoundedClocksExt.LZGauss

/-!
# The algebraic core of the proof of Theorem `lz` (lz.tex, "Proof of the theorem")

After Lemma `first` (for the evolution's interaction matrix `Z` and the fold's `Z̃`) and Lemma `sp` (for the
`(p,q)` entry of `Ẽ(1) = ∫₀¹ Ỹ`), the proof of Theorem `lz` is bookkeeping with three error terms. This file
does that bookkeeping, with the matrices and errors as hypotheses:

* `norm_fresnelValue`: `|f(μ)| = (π/|μ|)^{1/2}`.
* `lz_constant_eq`: `(g/(2π|k|)) (π/|Tv/2|)^{1/2} = g/(|k| (2π|v|T)^{1/2})`, i.e. Lemma `sp` with the amplitude
  `|α_pq(s_*)| = g/(2π|k|)` of eq:alpha gives the constant of Theorem `lz`.
* `abs_norm_entry_sub_lz_le`: from the stationary-phase estimate of an entry, its modulus is the constant up to
  the same error.
* `norm_entry_le_linfty`: an entry is bounded by the `ℓ∞`-operator norm.
* `lz_core`: the two entry displays of Theorem `lz` in the frame: if `‖Z(1) − 1 + E(1)‖ ≤ ε₁`,
  `‖Z̃(1) − 1 + Ẽ(1)‖ ≤ ε₂`, `‖E(1)‖ ≤ ε₃` and `|Ẽ_pq(1) − α e^{iθ}(π/|Tv/2|)^{1/2}| ≤ ε₄` with
  `|α| = g/(2π|k|)`, then for `p ≠ q` and signs `σ_p, σ_q ∈ {±1}`:
  `| |Z̃(1)_pq| − L | ≤ ε₂ + ε₄`, `| |σ_pσ_q Z̃(1)_pq − Z(1)_pq| − L | ≤ ε₁ + ε₂ + ε₃ + ε₄` and
  `|Z(1)_pq| ≤ ε₁ + ε₃`, where `L = g/(|k|(2π|v|T)^{1/2})`.

What is still missing for Theorem `lz` itself: the frame (Kato's transport put into `chirpMat` form, with
`α_pq(s_*)` identified through eq:alpha), the split eq:split through `res_compare` (which also turns the frame
entries into `ψ_p(1)^† V(T) ψ_q(0)` and the operator norm of `V(T) − U(T)`).
-/

@[expose] public section

open Real Complex

noncomputable section

namespace RoundedClocksExt.LZ

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {n : ℕ}

/-- The Fresnel value `f(μ) = e^{iπ sgn μ/4} (π/|μ|)^{1/2}` has modulus `(π/|μ|)^{1/2}`. -/
theorem norm_fresnelValue (μ : ℝ) : ‖fresnelValue μ‖ = √(π / |μ|) := by
  rw [fresnelValue, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- **The constant of Theorem `lz`.** With `|α_pq(s_*)| = g/(2π|k|)` (eq:alpha) and `μ = Tv/2`,
`|α_pq(s_*)| (π/|μ|)^{1/2} = g/(|k| (2π|v|T)^{1/2})`. -/
theorem lz_constant_eq {g k v T : ℝ} (hk : k ≠ 0) (hv : v ≠ 0) (hT : 0 < T) :
    g / (2 * π * |k|) * √(π / |T * v / 2|) = g / (|k| * √(2 * π * |v| * T)) := by
  have hk' : 0 < |k| := abs_pos.2 hk
  have hv' : 0 < |v| := abs_pos.2 hv
  have hμ : |T * v / 2| = T * |v| / 2 := by
    rw [abs_div, abs_mul, abs_of_pos hT, abs_two]
  rw [hμ]
  have h2 : π / (T * |v| / 2) = (2 * π) ^ 2 / (2 * π * |v| * T) := by
    field_simp
  rw [h2, Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]
  have : 0 < √(2 * π * |v| * T) := Real.sqrt_pos.2 (by positivity)
  field_simp

/-- From the stationary-phase estimate `|e − α e^{iθ} f| ≤ ε` of an entry `e`, its modulus is
`|α| |f|` up to `ε`. -/
theorem abs_norm_sub_le_of_stationary {e α : ℂ} {θ μ ε : ℝ}
    (h : ‖e - α * cexp (θ * I) * fresnelValue μ‖ ≤ ε) :
    |‖e‖ - ‖α‖ * √(π / |μ|)| ≤ ε := by
  have hn : ‖α * cexp (θ * I) * fresnelValue μ‖ = ‖α‖ * √(π / |μ|) := by
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_fresnelValue]
  rw [← hn]
  exact (abs_norm_sub_norm_le _ _).trans h

/-- An entry is bounded by the `ℓ∞`-operator norm (maximal row sum). -/
theorem norm_entry_le_linfty (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) : ‖A i j‖ ≤ ‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h1 : ‖A i j‖₊ ≤ ∑ k, ‖A i k‖₊ :=
    Finset.single_le_sum (f := fun k => ‖A i k‖₊) (fun _ _ => zero_le _) (Finset.mem_univ j)
  have h2 : ∑ k, ‖A i k‖₊ ≤ Finset.univ.sup fun i => ∑ k, ‖A i k‖₊ :=
    Finset.le_sup (f := fun i => ∑ k, ‖A i k‖₊) (Finset.mem_univ i)
  have h3 := h1.trans h2
  rw [← coe_nnnorm]
  exact_mod_cast h3

/-- **Core of the proof of Theorem `lz` (lz.tex).** `Z₁ = Z(1)`, `E₁ = E(1)` for the evolution, `Zt₁ = Z̃(1)`,
`Et₁ = Ẽ(1)` for the fold; `σ_p, σ_q ∈ {±1}` the signs `(-1)^{n_p}, (-1)^{n_q}` of eq:split. Lemma `first`
gives the first two hypotheses, Lemma `prim` the third, Lemma `sp` with eq:alpha the fourth and fifth. The
conclusions are the entry forms of the first two displays of Theorem `lz` and the bound on the evolution's
`(p,q)` entry. -/
theorem lz_core {Z₁ E₁ Zt₁ Et₁ : Matrix (Fin n) (Fin n) ℂ} {p q : Fin n} (hpq : p ≠ q)
    {σp σq : ℝ} (hσp : |σp| = 1) (hσq : |σq| = 1)
    {ε₁ ε₂ ε₃ ε₄ g k v T θ : ℝ} {α : ℂ} (hk : k ≠ 0) (hv : v ≠ 0) (hT : 0 < T)
    (h₁ : ‖Z₁ - 1 + E₁‖ ≤ ε₁) (h₂ : ‖Zt₁ - 1 + Et₁‖ ≤ ε₂) (h₃ : ‖E₁‖ ≤ ε₃)
    (h₄ : ‖Et₁ p q - α * cexp (θ * I) * fresnelValue (T * v / 2)‖ ≤ ε₄)
    (hα : ‖α‖ = g / (2 * π * |k|)) :
    |‖Zt₁ p q‖ - g / (|k| * √(2 * π * |v| * T))| ≤ ε₂ + ε₄ ∧
    |‖(σp * σq : ℂ) * Zt₁ p q - Z₁ p q‖ - g / (|k| * √(2 * π * |v| * T))| ≤ ε₁ + ε₂ + ε₃ + ε₄ ∧
    ‖Z₁ p q‖ ≤ ε₁ + ε₃ := by
  have hL : ‖α‖ * √(π / |T * v / 2|) = g / (|k| * √(2 * π * |v| * T)) := by
    rw [hα, lz_constant_eq hk hv hT]
  set L := g / (|k| * √(2 * π * |v| * T))
  have hE := abs_norm_sub_le_of_stationary h₄
  rw [hL] at hE
  -- entries off the diagonal
  have e₁ : ‖Z₁ p q + E₁ p q‖ ≤ ε₁ := by
    have := (norm_entry_le_linfty _ p q).trans h₁
    simpa [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_ne hpq] using this
  have e₂ : ‖Zt₁ p q + Et₁ p q‖ ≤ ε₂ := by
    have := (norm_entry_le_linfty _ p q).trans h₂
    simpa [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_ne hpq] using this
  have e₃ : ‖E₁ p q‖ ≤ ε₃ := (norm_entry_le_linfty _ p q).trans h₃
  have hZ₁ : ‖Z₁ p q‖ ≤ ε₁ + ε₃ := by
    have : Z₁ p q = (Z₁ p q + E₁ p q) - E₁ p q := by ring
    rw [this]; exact (norm_sub_le _ _).trans (add_le_add e₁ e₃)
  have hs : ‖(σp * σq : ℂ)‖ = 1 := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, hσp, hσq, one_mul]
  -- `|Zt₁_pq| = |Et₁_pq|` up to `ε₂`
  have hZt : |‖Zt₁ p q‖ - ‖Et₁ p q‖| ≤ ε₂ := by
    have h := abs_norm_sub_norm_le (Zt₁ p q) (-Et₁ p q)
    rw [norm_neg, sub_neg_eq_add] at h
    exact h.trans e₂
  have hfirst : |‖Zt₁ p q‖ - L| ≤ ε₂ + ε₄ := by
    calc |‖Zt₁ p q‖ - L| = |(‖Zt₁ p q‖ - ‖Et₁ p q‖) + (‖Et₁ p q‖ - L)| := by ring_nf
      _ ≤ |‖Zt₁ p q‖ - ‖Et₁ p q‖| + |‖Et₁ p q‖ - L| := abs_add_le _ _
      _ ≤ ε₂ + ε₄ := add_le_add hZt hE
  refine ⟨hfirst, ?_, hZ₁⟩
  have hdiff : |‖(σp * σq : ℂ) * Zt₁ p q - Z₁ p q‖ - ‖(σp * σq : ℂ) * Zt₁ p q‖| ≤ ε₁ + ε₃ := by
    have h := abs_norm_sub_norm_le ((σp * σq : ℂ) * Zt₁ p q - Z₁ p q) ((σp * σq : ℂ) * Zt₁ p q)
    rw [sub_sub_cancel_left, norm_neg] at h
    exact h.trans hZ₁
  rw [norm_mul, hs, one_mul] at hdiff
  calc |‖(σp * σq : ℂ) * Zt₁ p q - Z₁ p q‖ - L|
      = |(‖(σp * σq : ℂ) * Zt₁ p q - Z₁ p q‖ - ‖Zt₁ p q‖) + (‖Zt₁ p q‖ - L)| := by ring_nf
    _ ≤ |‖(σp * σq : ℂ) * Zt₁ p q - Z₁ p q‖ - ‖Zt₁ p q‖| + |‖Zt₁ p q‖ - L| := abs_add_le _ _
    _ ≤ (ε₁ + ε₃) + (ε₂ + ε₄) := add_le_add hdiff hfirst
    _ = ε₁ + ε₂ + ε₃ + ε₄ := by ring

end RoundedClocksExt.LZ
