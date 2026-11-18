/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDiscreteNFUnitary

/-!
# Target G3: the residual of the truncated discrete normal form, polynomial part

normalform.tex, `eq:omegadnf`. Truncate the discrete normal form `(Y_n, D_n)` (`dnf`) at order `K` and replace the
exact overlap and the shifted gauge by their order-`K` Taylor polynomials:
`Ô = Σ_{n≤K} εⁿ O_n`, `B̂ = Σ_{k≤K} εᵏ Y_k`, `B̂₊ = Σ_{k,j≤K} ε^{k+j} Y_k^{(j)}/j!`, `D̂ = Σ_{l≤K} εˡ D_l`.
Then the step residual `Ô E B̂ − B̂₊ E D̂` has no terms of total order `≤ K` (`dnf_identity` at every order), so for
`0 ≤ ε ≤ 1` its norm is at most `ε^{K+1}` times the sum of the norms of the coefficient products
(`dnf_poly_residual_le`).

* `norm_sum_pow_sub_le`: two finite sums `Σ ε^{deg x} t_x` whose fibres of every total order `m ≤ K` agree differ by at
  most `ε^{K+1}` times the sum of the norms of their terms;
* `dnf_poly_residual_le`: the instance for the truncated discrete normal form at a non-aliased point.

Not here: the Taylor remainders of the exact overlap `A(s+ε)†A(s)` and of `Y_k(s+ε)`, and uniformity in `s`.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The terms of total order `≤ K` of `Σ_{x∈S} ε^{deg x} t_x`, grouped by order. -/
theorem sum_pow_low_eq {ι : Type*} [DecidableEq ι] (S : Finset ι) (deg : ι → ℕ) (t : ι → 𝕄) (K : ℕ) (ε : ℝ) :
    ∑ x ∈ S with deg x ≤ K, ε ^ deg x • t x =
      ∑ m ∈ Finset.range (K + 1), ε ^ m • ∑ x ∈ S with deg x = m, t x := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := S.filter fun x ↦ deg x ≤ K) (t := Finset.range (K + 1)) (g := deg)]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.smul_sum, Finset.filter_filter]
    have hm' : m ≤ K := by simpa [Nat.lt_succ_iff] using hm
    refine Finset.sum_congr ?_ fun x hx ↦ ?_
    · ext x; simp only [Finset.mem_filter]; constructor
      · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨h1, h3 ▸ hm', h3⟩
    · rw [(Finset.mem_filter.mp hx).2]
  · intro x hx
    simp only [Finset.mem_filter] at hx
    simp [Nat.lt_succ_iff, hx.2]

/-- The terms of total order `> K` of `Σ_{x∈S} ε^{deg x} t_x` are `O(ε^{K+1})` for `0 ≤ ε ≤ 1`. -/
theorem norm_sum_pow_high_le {ι : Type*} (S : Finset ι) (deg : ι → ℕ) (t : ι → 𝕄) (K : ℕ) {ε : ℝ} (h0 : 0 ≤ ε)
    (h1 : ε ≤ 1) :
    ‖∑ x ∈ S with ¬ deg x ≤ K, ε ^ deg x • t x‖ ≤ ε ^ (K + 1) * ∑ x ∈ S, ‖t x‖ := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun x hx ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) fun x _ _ ↦ by positivity)
  rw [norm_smul, norm_pow, Real.norm_of_nonneg h0]
  have hx' : K + 1 ≤ deg x := by simp only [Finset.mem_filter] at hx; omega
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h0 h1 hx') (norm_nonneg _)

/-- **Cancellation up to order `K`.** Two finite sums `Σ ε^{deg x} t_x`, `Σ ε^{deg' y} t'_y` whose fibres of every
total order `m ≤ K` have equal sums differ by at most `ε^{K+1}(Σ‖t_x‖ + Σ‖t'_y‖)` for `0 ≤ ε ≤ 1`. -/
theorem norm_sum_pow_sub_le {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (S : Finset ι) (S' : Finset κ)
    (deg : ι → ℕ) (deg' : κ → ℕ) (t : ι → 𝕄) (t' : κ → 𝕄) (K : ℕ) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (hfib : ∀ m ≤ K, ∑ x ∈ S with deg x = m, t x = ∑ y ∈ S' with deg' y = m, t' y) :
    ‖∑ x ∈ S, ε ^ deg x • t x - ∑ y ∈ S', ε ^ deg' y • t' y‖ ≤
      ε ^ (K + 1) * (∑ x ∈ S, ‖t x‖ + ∑ y ∈ S', ‖t' y‖) := by
  rw [← Finset.sum_filter_add_sum_filter_not S (fun x ↦ deg x ≤ K),
    ← Finset.sum_filter_add_sum_filter_not S' (fun y ↦ deg' y ≤ K), sum_pow_low_eq, sum_pow_low_eq]
  have hlow : ∑ m ∈ Finset.range (K + 1), ε ^ m • ∑ x ∈ S with deg x = m, t x =
      ∑ m ∈ Finset.range (K + 1), ε ^ m • ∑ y ∈ S' with deg' y = m, t' y :=
    Finset.sum_congr rfl fun m hm ↦ by rw [hfib m (by simpa [Nat.lt_succ_iff] using hm)]
  rw [hlow, add_sub_add_left_eq_sub, mul_add]
  exact (norm_sub_le _ _).trans (add_le_add (norm_sum_pow_high_le S deg t K h0 h1)
    (norm_sum_pow_high_le S' deg' t' K h0 h1))

/-- Product of two truncated series around a fixed middle factor. -/
theorem sum_pow_mul_mul_sum_pow (a b : ℕ → 𝕄) (E : 𝕄) (K : ℕ) (ε : ℝ) :
    (∑ n ∈ Finset.range (K + 1), ε ^ n • a n) * E * (∑ k ∈ Finset.range (K + 1), ε ^ k • b k) =
      ∑ x ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1), ε ^ (x.1 + x.2) • (a x.1 * E * b x.2) := by
  rw [Finset.sum_product, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, pow_add]

/-- Product of a doubly indexed truncated series, a middle factor and a truncated series. -/
theorem sum_pow2_mul_mul_sum_pow (c : ℕ → ℕ → 𝕄) (b : ℕ → 𝕄) (E : 𝕄) (K : ℕ) (ε : ℝ) :
    (∑ x ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1), ε ^ (x.1 + x.2) • c x.1 x.2) * E *
        (∑ l ∈ Finset.range (K + 1), ε ^ l • b l) =
      ∑ y ∈ (Finset.range (K + 1) ×ˢ Finset.range (K + 1)) ×ˢ Finset.range (K + 1),
        ε ^ (y.1.1 + y.1.2 + y.2) • (c y.1.1 y.1.2 * E * b y.2) := by
  rw [Finset.sum_product (s := Finset.range (K + 1) ×ˢ Finset.range (K + 1)), Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
  simp only [pow_add]

/-- The order-`m` fibre of the left product is the left side of the order-`m` identity. -/
theorem dnf_fiber_lhs (lam : Fin d → ℝ → ℝ) (O Y : ℕ → ℝ → 𝕄) {K m : ℕ} (hm : m ≤ K) (s : ℝ) :
    ∑ x ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1) with x.1 + x.2 = m, O x.1 s * dnfE lam s * Y x.2 s =
      dnfLhs lam O Y m s := by
  have hS : (Finset.range (K + 1) ×ˢ Finset.range (K + 1)).filter (fun x : ℕ × ℕ ↦ x.1 + x.2 = m) =
      Finset.antidiagonal m := by
    ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_antidiagonal]; omega
  rw [hS, ← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ O j s * dnfE lam s * Y i s)]
  rfl

/-- The order-`m` fibre of the right product is the right side of the order-`m` identity. -/
theorem dnf_fiber_rhs (lam : Fin d → ℝ → ℝ) (Y D : ℕ → ℝ → 𝕄) {K m : ℕ} (hm : m ≤ K) (s : ℝ) :
    ∑ y ∈ (Finset.range (K + 1) ×ˢ Finset.range (K + 1)) ×ˢ Finset.range (K + 1) with y.1.1 + y.1.2 + y.2 = m,
        ((((y.1.2).factorial : ℝ) : ℂ)⁻¹ • iteratedDeriv y.1.2 (Y y.1.1) s) * dnfE lam s * D y.2 s =
      dnfRhs lam Y D m s := by
  rw [dnfRhs, ← Finset.sum_product', ← Finset.sum_filter_add_sum_filter_not _ (fun x : ℕ × ℕ ↦ x.1 + x.2 ≤ m)]
  rw [Finset.sum_eq_zero (s := Finset.filter (fun x : ℕ × ℕ ↦ ¬ x.1 + x.2 ≤ m) _) (fun x hx ↦ by
    simp only [Finset.mem_filter] at hx; simp [dnfTerm, hx.2]), add_zero]
  refine Finset.sum_nbij' (fun y ↦ (y.1.1, y.2)) (fun x ↦ ((x.1, m - x.1 - x.2), x.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, c⟩ hy
    simp at hy ⊢
    omega
  · rintro ⟨a, b⟩ hx
    simp at hx ⊢
    omega
  · rintro ⟨⟨a, b⟩, c⟩ hy
    simp at hy ⊢
    omega
  · rintro ⟨a, b⟩ hx
    simp
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hy
    have h1 : y.1.1 + y.2 ≤ m := by omega
    have h2 : m - y.1.1 - y.2 = y.1.2 := by omega
    simp only [dnfTerm, if_pos h1, h2]

/-- **The polynomial residual of the truncated discrete normal form is `O(ε^{K+1})`.** At a non-aliased point `s`,
with `O_0 = 1`, the order-`K` truncations `Ô = Σ εⁿO_n`, `B̂ = Σ εᵏY_k`, `B̂₊ = Σ ε^{k+j}Y_k^{(j)}/j!`, `D̂ = Σ εˡD_l` of
the discrete normal form satisfy, for `0 ≤ ε ≤ 1`, `‖Ô E B̂ − B̂₊ E D̂‖ ≤ ε^{K+1} C(s)`, with `C(s)` the sum of the
norms of all coefficient products. -/
theorem dnf_poly_residual_le (lam : Fin d → ℝ → ℝ) {O : ℕ → ℝ → 𝕄} (hO : O 0 = fun _ ↦ 1) (K : ℕ) (s : ℝ)
    (hNA : ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ‖(∑ n ∈ Finset.range (K + 1), ε ^ n • O n s) * dnfE lam s *
          (∑ k ∈ Finset.range (K + 1), ε ^ k • dnfY lam O k s) -
        (∑ x ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1), ε ^ (x.1 + x.2) •
            ((((x.2).factorial : ℝ) : ℂ)⁻¹ • iteratedDeriv x.2 (dnfY lam O x.1) s)) * dnfE lam s *
          (∑ l ∈ Finset.range (K + 1), ε ^ l • dnfD lam O l s)‖ ≤
      ε ^ (K + 1) * (∑ x ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1),
          ‖O x.1 s * dnfE lam s * dnfY lam O x.2 s‖ +
        ∑ y ∈ (Finset.range (K + 1) ×ˢ Finset.range (K + 1)) ×ˢ Finset.range (K + 1),
          ‖((((y.1.2).factorial : ℝ) : ℂ)⁻¹ • iteratedDeriv y.1.2 (dnfY lam O y.1.1) s) * dnfE lam s *
            dnfD lam O y.2 s‖) := by
  rw [sum_pow_mul_mul_sum_pow (fun n ↦ O n s) (fun k ↦ dnfY lam O k s),
    sum_pow2_mul_mul_sum_pow (fun k j ↦ (((j.factorial : ℝ) : ℂ)⁻¹ • iteratedDeriv j (dnfY lam O k) s))
      (fun l ↦ dnfD lam O l s)]
  have hfib : ∀ m ≤ K,
      ∑ x ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1) with x.1 + x.2 = m, O x.1 s * dnfE lam s * dnfY lam O x.2 s =
        ∑ y ∈ (Finset.range (K + 1) ×ˢ Finset.range (K + 1)) ×ˢ Finset.range (K + 1) with y.1.1 + y.1.2 + y.2 = m,
          ((((y.1.2).factorial : ℝ) : ℂ)⁻¹ • iteratedDeriv y.1.2 (dnfY lam O y.1.1) s) * dnfE lam s *
            dnfD lam O y.2 s := by
    intro m hm
    rw [dnf_fiber_lhs lam O (dnfY lam O) hm s, dnf_fiber_rhs lam (dnfY lam O) (dnfD lam O) hm s]
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · simp [dnfLhs, dnfRhs, dnfTerm, hO, dnfY_zero, dnfD_zero]
    · exact dnf_identity lam hO hm1 s hNA
  exact norm_sum_pow_sub_le (Finset.range (K + 1) ×ˢ Finset.range (K + 1))
    ((Finset.range (K + 1) ×ˢ Finset.range (K + 1)) ×ˢ Finset.range (K + 1))
    (fun x ↦ x.1 + x.2) (fun y ↦ y.1.1 + y.1.2 + y.2)
    (fun x ↦ O x.1 s * dnfE lam s * dnfY lam O x.2 s)
    (fun y ↦ ((((y.1.2).factorial : ℝ) : ℂ)⁻¹ • iteratedDeriv y.1.2 (dnfY lam O y.1.1) s) * dnfE lam s *
      dnfD lam O y.2 s) K h0 h1 hfib

end RoundedClocksExt
