/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import Killing.Dephase

/-!
# Metastability in transition distances

Bringewatt–Jarret–Mooney (Proc. R. Soc. A 481:20240193) control leakage out of a Dirichlet sector through the
Cheeger ratio `h` of the global ground state. Every estimate their argument needs is a statement about the
distribution of *transition distances* `λ_p − λ₀` of a state in the eigenbasis of `A`, and follows from positivity
of `K = A − λ₀` alone:

* `speedLimit`: for every unit `v` with energy `E = ⟨v, A v⟩`, `‖(e^{-iTA} − e^{-iTE}) v‖² ≤ 4|T|(E − λ₀)`.
  No cut, no `Δ`, no gap. [BJM, Theorem 3.1] (`4hT`) is the case `v = P_μ v`, `E = μ ≤ λ₀ + h`.
* `norm_sub_mulVec_sq_le`: `‖(A − E) v‖² ≤ α(κ − α)`, `α = E − λ₀`, when the spectrum lies in `[λ₀, λ₀ + κ]`.
* `weight_above_le`, `weight_above_le_sq`: the weight of `v` beyond transition distance `G` is at most `α/G`
  (Markov) and at most `‖(A − E)v‖²/(G − α)²` (Chebyshev).
* `inner_le_mul`: `|⟨u, A w⟩|² ≤ αβ` for orthonormal `u, w` with energies `λ₀ + α`, `λ₀ + β`.

For a sector decomposition `A = H + Δ` with `H u = μ u` and `⟨u, Δ u⟩ = 0` these give, with `α = μ − λ₀` and
`β = μ̄ − λ₀` the transition distances of the two Dirichlet ground states (`sector_leak_le`, `sector_resonant_le`):
`‖Δ u‖² ≤ α(κ − α)` and `|⟨u, Δ w⟩|² ≤ αβ`. These replace [BJM, `cor:deltaonPmubar`], which fails at the
zero-support boundary (`Killing.BJM.Δ_Pν_ne_zero`); the Cheeger ratio is only a certificate for `α, β ≤ h`.
-/

@[expose] public section

open Matrix Complex

noncomputable section

namespace Killing

/-! ### Scalar cores -/

/-- `‖e^{-iTx} − 1‖² ≤ 2|Tx|`. -/
theorem norm_exp_sub_one_sq_le_abs (T x : ℝ) :
    ‖Complex.exp (-(T : ℂ) * I * x) - 1‖ ^ 2 ≤ 2 * |T * x| := by
  obtain ⟨h1, h2⟩ := norm_exp_sub_one_sq_le T x
  have e : T ^ 2 * x ^ 2 = |T * x| ^ 2 := by rw [sq_abs]; ring
  have ha := abs_nonneg (T * x)
  rcases le_total |T * x| 2 with h | h
  · nlinarith
  · linarith

/-- The mean transition distance: `Σ w_p (λ_p − λ₀) = E − λ₀`. -/
theorem sum_dev {ι : Type*} [Fintype ι] (w lam : ι → ℝ) (hw1 : ∑ p, w p = 1) {E l₀ : ℝ}
    (hE : ∑ p, w p * lam p = E) : ∑ p, w p * (lam p - l₀) = E - l₀ := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hE, hw1, one_mul]

/-- **Scalar speed limit.** `Σ w_p ‖e^{-iT(λ_p − E)} − 1‖² ≤ 4|T|(E − λ₀)` when `E` is the mean and `λ₀` a lower
bound. -/
theorem speedLimit_sum {ι : Type*} [Fintype ι] (w lam : ι → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hw1 : ∑ p, w p = 1) {E l₀ : ℝ} (hE : ∑ p, w p * lam p = E) (hlow : ∀ p, l₀ ≤ lam p) (T : ℝ) :
    ∑ p, w p * ‖Complex.exp (-(T : ℂ) * I * ((lam p - E : ℝ) : ℂ)) - 1‖ ^ 2 ≤ 4 * |T| * (E - l₀) := by
  have hdev := sum_dev w lam hw1 (l₀ := l₀) hE
  have hE0 : 0 ≤ E - l₀ := hdev ▸ Finset.sum_nonneg fun p _ ↦ mul_nonneg (hw p) (by linarith [hlow p])
  have hpt : ∀ p, ‖Complex.exp (-(T : ℂ) * I * ((lam p - E : ℝ) : ℂ)) - 1‖ ^ 2 ≤
      2 * |T| * (lam p - l₀ + (E - l₀)) := by
    intro p
    refine (norm_exp_sub_one_sq_le_abs T (lam p - E)).trans ?_
    have : |lam p - E| ≤ lam p - l₀ + (E - l₀) := abs_le.mpr ⟨by linarith [hlow p], by linarith⟩
    calc 2 * |T * (lam p - E)| = 2 * |T| * |lam p - E| := by rw [abs_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  calc _ ≤ ∑ p, w p * (2 * |T| * (lam p - l₀ + (E - l₀))) :=
        Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hpt p) (hw p)
    _ = 2 * |T| * ∑ p, w p * (lam p - l₀) + 2 * |T| * (E - l₀) * ∑ p, w p := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ ↦ by ring
    _ = 4 * |T| * (E - l₀) := by rw [hdev, hw1]; ring

/-- **Scalar variance bound.** With spectrum in `[λ₀, λ₀ + κ]`: `Σ w_p (λ_p − E)² ≤ α(κ − α)`, `α = E − λ₀`. -/
theorem variance_sum_le {ι : Type*} [Fintype ι] (w lam : ι → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hw1 : ∑ p, w p = 1) {E l₀ κ : ℝ} (hE : ∑ p, w p * lam p = E) (hlow : ∀ p, l₀ ≤ lam p)
    (hhigh : ∀ p, lam p ≤ l₀ + κ) :
    ∑ p, w p * (lam p - E) ^ 2 ≤ (E - l₀) * (κ - (E - l₀)) := by
  have hdev := sum_dev w lam hw1 (l₀ := l₀) hE
  have hid : ∑ p, w p * (lam p - E) ^ 2 = ∑ p, w p * (lam p - l₀) ^ 2 - (E - l₀) ^ 2 := by
    have h : ∀ p, w p * (lam p - E) ^ 2 =
        w p * (lam p - l₀) ^ 2 - 2 * (E - l₀) * (w p * (lam p - l₀)) + (E - l₀) ^ 2 * w p :=
      fun p ↦ by ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hdev, hw1]
    ring
  have hS : ∑ p, w p * (lam p - l₀) ^ 2 ≤ κ * (E - l₀) := by
    rw [← hdev, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have h1 := hlow p
    have h2 := hhigh p
    have : (lam p - l₀) ^ 2 ≤ κ * (lam p - l₀) := by nlinarith
    nlinarith [hw p]
  rw [hid]
  nlinarith

/-- **Markov.** The weight beyond transition distance `G` is at most `(E − λ₀)/G`. -/
theorem weight_above_sum_le {ι : Type*} [Fintype ι] (w lam : ι → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hw1 : ∑ p, w p = 1) {E l₀ G : ℝ} (hE : ∑ p, w p * lam p = E) (hlow : ∀ p, l₀ ≤ lam p)
    (hG : 0 < G) :
    ∑ p ∈ Finset.univ.filter (fun p ↦ l₀ + G ≤ lam p), w p ≤ (E - l₀) / G := by
  rw [le_div_iff₀ hG, Finset.sum_mul, ← sum_dev w lam hw1 (l₀ := l₀) hE]
  calc _ ≤ ∑ p ∈ Finset.univ.filter (fun p ↦ l₀ + G ≤ lam p), w p * (lam p - l₀) :=
        Finset.sum_le_sum fun p hp ↦ by
          have := (Finset.mem_filter.mp hp).2
          exact mul_le_mul_of_nonneg_left (by linarith) (hw p)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun p _ _ ↦ mul_nonneg (hw p) (by linarith [hlow p])

/-- **Chebyshev.** If `G > α = E − λ₀`, the weight beyond transition distance `G` is at most
`Σ w_p (λ_p − E)²/(G − α)²`. -/
theorem weight_above_sum_le_sq {ι : Type*} [Fintype ι] (w lam : ι → ℝ) (hw : ∀ p, 0 ≤ w p)
    {E l₀ G : ℝ} (hGE : E - l₀ < G) :
    ∑ p ∈ Finset.univ.filter (fun p ↦ l₀ + G ≤ lam p), w p ≤
      (∑ p, w p * (lam p - E) ^ 2) / (G - (E - l₀)) ^ 2 := by
  have hd : 0 < (G - (E - l₀)) ^ 2 := by have : 0 < G - (E - l₀) := by linarith
                                         positivity
  rw [le_div_iff₀ hd, Finset.sum_mul]
  calc _ ≤ ∑ p ∈ Finset.univ.filter (fun p ↦ l₀ + G ≤ lam p), w p * (lam p - E) ^ 2 :=
        Finset.sum_le_sum fun p hp ↦ by
          have h := (Finset.mem_filter.mp hp).2
          have h0 : 0 ≤ G - (E - l₀) := by linarith
          have : (G - (E - l₀)) ^ 2 ≤ (lam p - E) ^ 2 := pow_le_pow_left₀ h0 (by linarith) 2
          exact mul_le_mul_of_nonneg_left this (hw p)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun p _ _ ↦ mul_nonneg (hw p) (sq_nonneg _)

/-- **Weighted Cauchy–Schwarz.** `|Σ x̄_p k_p y_p|² ≤ (Σ k_p|x_p|²)(Σ k_p|y_p|²)` for `k ≥ 0`. -/
theorem norm_sum_sq_le {ι : Type*} [Fintype ι] (k : ι → ℝ) (hk : ∀ p, 0 ≤ k p) (x y : ι → ℂ) :
    ‖∑ p, star (x p) * (k p : ℂ) * y p‖ ^ 2 ≤ (∑ p, k p * ‖x p‖ ^ 2) * (∑ p, k p * ‖y p‖ ^ 2) := by
  have h1 : ‖∑ p, star (x p) * (k p : ℂ) * y p‖ ≤ ∑ p, √(k p) * ‖x p‖ * (√(k p) * ‖y p‖) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ le_of_eq ?_)
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (hk p)]
    rw [show √(k p) * ‖x p‖ * (√(k p) * ‖y p‖) = (√(k p) * √(k p)) * (‖x p‖ * ‖y p‖) by ring,
      Real.mul_self_sqrt (hk p)]
    ring
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p ↦ √(k p) * ‖x p‖) (fun p ↦ √(k p) * ‖y p‖)
  simp only [mul_pow, Real.sq_sqrt (hk _)] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-! ### Eigen-coordinates -/

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Coordinates of `v` in the eigenbasis of a Hermitian `A`. -/
def eigc {A : Matrix n n ℂ} (hA : A.IsHermitian) (v : n → ℂ) : n → ℂ :=
  star (hA.eigenvectorUnitary : Matrix n n ℂ) *ᵥ v

theorem spec_eq {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℂ) * diagonal (fun p ↦ (hA.eigenvalues p : ℂ)) *
      star (hA.eigenvectorUnitary : Matrix n n ℂ) := by
  conv_lhs => rw [hA.spectral_theorem]
  rfl

theorem sum_eigc {A : Matrix n n ℂ} (hA : A.IsHermitian) (v : n → ℂ) :
    ∑ p, ‖eigc hA v p‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 :=
  sum_norm_sq_mulVec (by rw [star_star]; exact Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2) v

theorem dot_conj_diag {A : Matrix n n ℂ} (hA : A.IsHermitian) (d : n → ℂ) (u w : n → ℂ) :
    star u ⬝ᵥ ((hA.eigenvectorUnitary : Matrix n n ℂ) * diagonal d *
      star (hA.eigenvectorUnitary : Matrix n n ℂ)) *ᵥ w = ∑ p, star (eigc hA u p) * d p * eigc hA w p := by
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)
  have h : star u ⬝ᵥ (U * diagonal d * star U) *ᵥ w = star (eigc hA u) ⬝ᵥ (diagonal d *ᵥ eigc hA w) := by
    rw [eigc, eigc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.star_mulVec, ← Matrix.star_eq_conjTranspose, star_star]
  rw [h, dotProduct]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Matrix.mulVec_diagonal, Pi.star_apply, mul_assoc]

theorem norm_conj_diag {A : Matrix n n ℂ} (hA : A.IsHermitian) (d : n → ℂ) (v : n → ℂ) :
    ∑ i, ‖(((hA.eigenvectorUnitary : Matrix n n ℂ) * diagonal d *
      star (hA.eigenvectorUnitary : Matrix n n ℂ)) *ᵥ v) i‖ ^ 2 = ∑ p, ‖eigc hA v p‖ ^ 2 * ‖d p‖ ^ 2 := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    sum_norm_sq_mulVec (Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Matrix.mulVec_diagonal, norm_mul, mul_pow, mul_comm, eigc]

/-- The energy is the mean eigenvalue. -/
theorem energy_eq {A : Matrix n n ℂ} (hA : A.IsHermitian) (v : n → ℂ) :
    star v ⬝ᵥ A *ᵥ v = ((∑ p, ‖eigc hA v p‖ ^ 2 * hA.eigenvalues p : ℝ) : ℂ) := by
  conv_lhs => rw [spec_eq hA]
  rw [dot_conj_diag]
  push_cast
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [mul_comm (star _), mul_assoc, ← Complex.conj_mul', RCLike.star_def]
  ring

theorem sub_smul_eq {A : Matrix n n ℂ} (hA : A.IsHermitian) (c : ℂ) :
    A - c • 1 = (hA.eigenvectorUnitary : Matrix n n ℂ) * diagonal (fun p ↦ (hA.eigenvalues p : ℂ) - c) *
      star (hA.eigenvectorUnitary : Matrix n n ℂ) := by
  have hU2 : (hA.eigenvectorUnitary : Matrix n n ℂ) * star (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
  conv_lhs => rw [spec_eq hA]
  rw [show (diagonal fun p ↦ (hA.eigenvalues p : ℂ) - c) =
      diagonal (fun p ↦ (hA.eigenvalues p : ℂ)) - c • 1 by
    rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub],
    mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, hU2]

/-- `‖(e^{-iTA} − e^{-iTE}) v‖² = Σ_p |v̂_p|² ‖e^{-iT(λ_p − E)} − 1‖²`. -/
theorem dephase_eq {A : Matrix n n ℂ} (hA : A.IsHermitian) (v : n → ℂ) (E T : ℝ) :
    ∑ i, ‖((NormedSpace.exp ((-(T : ℂ) * I) • A) - Complex.exp (-(T : ℂ) * I * E) • 1) *ᵥ v) i‖ ^ 2 =
      ∑ p, ‖eigc hA v p‖ ^ 2 *
        ‖Complex.exp (-(T : ℂ) * I * ((hA.eigenvalues p - E : ℝ) : ℂ)) - 1‖ ^ 2 := by
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)
  set lam := hA.eigenvalues
  have hU1 : star U * U = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  have hU2 : U * star U = 1 := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
  set c := Complex.exp (-(T : ℂ) * I * E)
  set z : ℂ := -(T : ℂ) * I
  have hexp : NormedSpace.exp (z • A) = U * diagonal (fun p ↦ Complex.exp (z * lam p)) * star U := by
    let u : (Matrix n n ℂ)ˣ := ⟨U, star U, hU2, hU1⟩
    have h : z • A = (u : Matrix n n ℂ) * (z • diagonal (fun p ↦ (lam p : ℂ))) *
        ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
      conv_lhs => rw [spec_eq hA]
      simp only [mul_smul_comm, smul_mul_assoc]; rfl
    have hd : NormedSpace.exp (z • fun p ↦ (lam p : ℂ)) = fun p ↦ Complex.exp (z * lam p) := by
      funext p
      rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Pi.smul_apply, smul_eq_mul]
    rw [h, Matrix.exp_units_conj, ← Matrix.diagonal_smul, Matrix.exp_diagonal, hd]
    rfl
  have hM : NormedSpace.exp (z • A) - c • 1 =
      U * diagonal (fun p ↦ Complex.exp (z * lam p) - c) * star U := by
    rw [hexp, show (diagonal fun p ↦ Complex.exp (z * lam p) - c) =
        diagonal (fun p ↦ Complex.exp (z * lam p)) - c • 1 by
      rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub],
      mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, hU2]
  have hc : ‖c‖ = 1 := by simp [c, Complex.norm_exp]
  rw [hM, norm_conj_diag]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have : Complex.exp (z * lam p) - c = c * (Complex.exp (-(T : ℂ) * I * ((lam p - E : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; simp only [z]; push_cast; ring
  rw [this, norm_mul, hc, one_mul]

/-- Weights `‖v̂_p‖²` of a unit vector: nonnegative, sum one, mean `E`. -/
theorem weights {A : Matrix n n ℂ} (hA : A.IsHermitian) {v : n → ℂ} (hv : ∑ i, ‖v i‖ ^ 2 = 1) {E : ℝ}
    (hE : star v ⬝ᵥ A *ᵥ v = (E : ℂ)) :
    ∑ p, ‖eigc hA v p‖ ^ 2 = 1 ∧ ∑ p, ‖eigc hA v p‖ ^ 2 * hA.eigenvalues p = E :=
  ⟨(sum_eigc hA v).trans hv, by exact_mod_cast ((energy_eq hA v).symm.trans hE)⟩

/-! ### Matrix statements -/

/-- **Speed limit in transition distances.** For Hermitian `A` with spectrum `≥ λ₀` and every unit `v` of energy
`E = ⟨v, A v⟩`: `‖(e^{-iTA} − e^{-iTE}) v‖² ≤ 4|T|(E − λ₀)`. No sector, coupling or gap enters;
[BJM, Theorem 3.1] (`4hT`) is the case of the Dirichlet ground state, `E − λ₀ = μ − λ ≤ h`. -/
theorem speedLimit {A : Matrix n n ℂ} (hA : A.IsHermitian) {v : n → ℂ} (hv : ∑ i, ‖v i‖ ^ 2 = 1)
    {E l₀ : ℝ} (hE : star v ⬝ᵥ A *ᵥ v = (E : ℂ)) (hlow : ∀ p, l₀ ≤ hA.eigenvalues p) (T : ℝ) :
    ∑ i, ‖((NormedSpace.exp ((-(T : ℂ) * I) • A) - Complex.exp (-(T : ℂ) * I * E) • 1) *ᵥ v) i‖ ^ 2
      ≤ 4 * |T| * (E - l₀) := by
  obtain ⟨hw1, hE'⟩ := weights hA hv hE
  rw [dephase_eq]
  exact speedLimit_sum _ _ (fun p ↦ sq_nonneg _) hw1 hE' hlow T

/-- **Variance.** Spectrum in `[λ₀, λ₀ + κ]`, unit `v` of energy `E`: `‖(A − E) v‖² ≤ α(κ − α)`, `α = E − λ₀`. -/
theorem norm_sub_mulVec_sq_le {A : Matrix n n ℂ} (hA : A.IsHermitian) {v : n → ℂ}
    (hv : ∑ i, ‖v i‖ ^ 2 = 1) {E l₀ κ : ℝ} (hE : star v ⬝ᵥ A *ᵥ v = (E : ℂ))
    (hlow : ∀ p, l₀ ≤ hA.eigenvalues p) (hhigh : ∀ p, hA.eigenvalues p ≤ l₀ + κ) :
    ∑ i, ‖((A - (E : ℂ) • 1) *ᵥ v) i‖ ^ 2 ≤ (E - l₀) * (κ - (E - l₀)) := by
  obtain ⟨hw1, hE'⟩ := weights hA hv hE
  rw [sub_smul_eq hA, norm_conj_diag]
  have h : ∀ p, ‖((hA.eigenvalues p : ℂ) - (E : ℂ))‖ ^ 2 = (hA.eigenvalues p - E) ^ 2 := fun p ↦ by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [h]
  exact variance_sum_le _ _ (fun p ↦ sq_nonneg _) hw1 hE' hlow hhigh

/-- **Markov in transition distance.** The weight of a unit `v` of energy `E` on eigenvalues `≥ λ₀ + G` is at most
`(E − λ₀)/G`. -/
theorem weight_above_le {A : Matrix n n ℂ} (hA : A.IsHermitian) {v : n → ℂ} (hv : ∑ i, ‖v i‖ ^ 2 = 1)
    {E l₀ G : ℝ} (hE : star v ⬝ᵥ A *ᵥ v = (E : ℂ)) (hlow : ∀ p, l₀ ≤ hA.eigenvalues p) (hG : 0 < G) :
    ∑ p ∈ Finset.univ.filter (fun p ↦ l₀ + G ≤ hA.eigenvalues p), ‖eigc hA v p‖ ^ 2 ≤ (E - l₀) / G := by
  obtain ⟨hw1, hE'⟩ := weights hA hv hE
  exact weight_above_sum_le _ _ (fun p ↦ sq_nonneg _) hw1 hE' hlow hG

/-- **Chebyshev in transition distance.** If `G > E − λ₀`, the weight on eigenvalues `≥ λ₀ + G` is at most
`‖(A − E) v‖²/(G − (E − λ₀))²`: one transition element over its transition distance, squared. -/
theorem weight_above_le_sq {A : Matrix n n ℂ} (hA : A.IsHermitian) (v : n → ℂ) {E l₀ G : ℝ}
    (hGE : E - l₀ < G) :
    ∑ p ∈ Finset.univ.filter (fun p ↦ l₀ + G ≤ hA.eigenvalues p), ‖eigc hA v p‖ ^ 2 ≤
      (∑ i, ‖((A - (E : ℂ) • 1) *ᵥ v) i‖ ^ 2) / (G - (E - l₀)) ^ 2 := by
  rw [sub_smul_eq hA, norm_conj_diag]
  have h : ∀ p, ‖((hA.eigenvalues p : ℂ) - (E : ℂ))‖ ^ 2 = (hA.eigenvalues p - E) ^ 2 := fun p ↦ by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [h]
  exact weight_above_sum_le_sq _ _ (fun p ↦ sq_nonneg _) hGE

/-- **Positivity bound on a transition element.** Orthonormal `u, w` with energies `λ₀ + α`, `λ₀ + β` above the
bottom `λ₀` of the spectrum: `|⟨u, A w⟩|² ≤ αβ`. -/
theorem inner_le_mul {A : Matrix n n ℂ} (hA : A.IsHermitian) {u w : n → ℂ} (hu : ∑ i, ‖u i‖ ^ 2 = 1)
    (hw : ∑ i, ‖w i‖ ^ 2 = 1) (huw : star u ⬝ᵥ w = 0) {l₀ α β : ℝ} (hlow : ∀ p, l₀ ≤ hA.eigenvalues p)
    (hα : star u ⬝ᵥ A *ᵥ u = ((l₀ + α : ℝ) : ℂ)) (hβ : star w ⬝ᵥ A *ᵥ w = ((l₀ + β : ℝ) : ℂ)) :
    ‖star u ⬝ᵥ A *ᵥ w‖ ^ 2 ≤ α * β := by
  obtain ⟨hu1, hu2⟩ := weights hA hu hα
  obtain ⟨hw1, hw2⟩ := weights hA hw hβ
  have hK : star u ⬝ᵥ A *ᵥ w = star u ⬝ᵥ (A - (l₀ : ℂ) • 1) *ᵥ w := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, huw,
      smul_zero, sub_zero]
  rw [hK, sub_smul_eq hA, dot_conj_diag]
  have hk : ∀ p, (hA.eigenvalues p : ℂ) - (l₀ : ℂ) = ((hA.eigenvalues p - l₀ : ℝ) : ℂ) := fun p ↦ by
    push_cast; ring
  simp only [hk]
  refine (norm_sum_sq_le _ (fun p ↦ by linarith [hlow p]) _ _).trans (le_of_eq ?_)
  rw [mul_comm (∑ p, (hA.eigenvalues p - l₀) * _) _]
  have e1 := sum_dev _ _ hu1 (l₀ := l₀) hu2
  have e2 := sum_dev _ _ hw1 (l₀ := l₀) hw2
  simp only [mul_comm (hA.eigenvalues _ - l₀)] at *
  rw [e1, e2]; ring

/-! ### Sector form: `A = H + Δ` -/

/-- **Leak out of a Dirichlet ground state.** `A = H + Δ` Hermitian with spectrum in `[λ₀, λ₀ + κ]`, `u` a unit
eigenvector of `H` (`H u = μ u`) with `⟨u, Δ u⟩ = 0`. Then `‖Δ u‖² ≤ α(κ − α)` with `α = μ − λ₀`, the transition
distance of `u` above the ground energy. Replaces [BJM, `cor:deltaonPmubar`] (`‖ΔP‖ ≤ √(hκ)`), with no support
hypothesis. -/
theorem sector_leak_le {H Δ : Matrix n n ℂ} (hA : (H + Δ).IsHermitian) {u : n → ℂ}
    (hu : ∑ i, ‖u i‖ ^ 2 = 1) {μ l₀ κ : ℝ} (hHu : H *ᵥ u = (μ : ℂ) • u) (hΔu : star u ⬝ᵥ Δ *ᵥ u = 0)
    (hlow : ∀ p, l₀ ≤ hA.eigenvalues p) (hhigh : ∀ p, hA.eigenvalues p ≤ l₀ + κ) :
    ∑ i, ‖(Δ *ᵥ u) i‖ ^ 2 ≤ (μ - l₀) * (κ - (μ - l₀)) := by
  have hΔ : Δ *ᵥ u = (H + Δ - (μ : ℂ) • 1) *ᵥ u := by
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, hHu, Matrix.smul_mulVec, Matrix.one_mulVec]; abel
  have hE : star u ⬝ᵥ (H + Δ) *ᵥ u = (μ : ℂ) := by
    rw [Matrix.add_mulVec, dotProduct_add, hΔu, add_zero, hHu, dotProduct_smul, star_dotProduct_self, hu]
    simp
  rw [hΔ]
  exact norm_sub_mulVec_sq_le hA hu hE hlow hhigh

/-- **Resonant transition element between the two Dirichlet ground states.** `A = H + Δ` Hermitian with spectrum
`≥ λ₀`, `u, w` orthonormal eigenvectors of `H` (`H u = μ u`, `H w = μ̄ w`) with `⟨u, Δ u⟩ =
⟨w, Δ w⟩ = 0`. Then `|⟨u, Δ w⟩|² ≤ αβ` with `α = μ − λ₀`, `β = μ̄ − λ₀`. -/
theorem sector_resonant_le {H Δ : Matrix n n ℂ} (hA : (H + Δ).IsHermitian)
    {u w : n → ℂ} (hu : ∑ i, ‖u i‖ ^ 2 = 1) (hw : ∑ i, ‖w i‖ ^ 2 = 1) (huw : star u ⬝ᵥ w = 0)
    {μ μ' l₀ : ℝ} (hHu : H *ᵥ u = (μ : ℂ) • u) (hHw : H *ᵥ w = (μ' : ℂ) • w)
    (hΔu : star u ⬝ᵥ Δ *ᵥ u = 0) (hΔw : star w ⬝ᵥ Δ *ᵥ w = 0) (hlow : ∀ p, l₀ ≤ hA.eigenvalues p) :
    ‖star u ⬝ᵥ Δ *ᵥ w‖ ^ 2 ≤ (μ - l₀) * (μ' - l₀) := by
  have hE : ∀ (x : n → ℂ) (c : ℝ), ∑ i, ‖x i‖ ^ 2 = 1 → H *ᵥ x = (c : ℂ) • x → star x ⬝ᵥ Δ *ᵥ x = 0 →
      star x ⬝ᵥ (H + Δ) *ᵥ x = ((l₀ + (c - l₀) : ℝ) : ℂ) := fun x c hx hHx hΔx ↦ by
    rw [Matrix.add_mulVec, dotProduct_add, hΔx, add_zero, hHx, dotProduct_smul, star_dotProduct_self, hx]
    simp
  have h := inner_le_mul hA hu hw huw hlow (hE u μ hu hHu hΔu) (hE w μ' hw hHw hΔw)
  have hHuw : star u ⬝ᵥ H *ᵥ w = 0 := by rw [hHw, dotProduct_smul, huw, smul_zero]
  rwa [Matrix.add_mulVec, dotProduct_add, hHuw, zero_add] at h

end Killing
