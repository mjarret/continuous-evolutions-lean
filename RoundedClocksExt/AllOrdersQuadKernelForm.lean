/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersQuadKernel

/-!
# Target H3: from the scalar second-order identity to the kernel table

`linear-identity.tex`, sec:H3. Near a constant two-level Hamiltonian with gap `x`, the mixed second variation
`q_l = ∂_{ε₁}∂_{ε₂}(Φ_l)_{pq}` (gap change `ε₁u`, coupling `ε₂v`) satisfies, at every order `m ≥ 1`, the scalar identity

`Σ_{l ≤ m} E_{m−l}(x) q_l^{(m−l)} = Σ_{a+b=m} N[a, b] u^{(a)} v^{(b)}`,

`E_j = cellStep j`, `N = quadNum` (the numerator of prop:twostate). This file proves the purely algebraic half of H3:
any smooth solution `q` with `q_0 = 0` is the bilinear jet form of the kernel table of the explicit recursion,
`q_n = Σ_{a+b=n} k[a, b](x) u^{(a)} v^{(b)}` with `k = quadKernelRec x` (`kernelForm_of_identity`). The proof is
Leibniz's rule (`iteratedDeriv_jetB`), a reindexing of the resulting triple sum (`sum_leibniz_eq_sum_quadLHS`), and the
coefficient identities `IsQuadKernel` with the division by `E_0(x) = 2i sin(x/2)`.
-/

@[expose] public section

open scoped BigOperators Topology ContDiff
open Complex Filter

noncomputable section

namespace RoundedClocksExt

/-- The bilinear jet form `Σ_{a+b=l} k[a, b] u^{(a)}(s) v^{(b)}(s)`. -/
def jetB (k : ℕ → ℕ → ℂ) (u v : ℝ → ℂ) (l : ℕ) (s : ℝ) : ℂ :=
  ∑ a ∈ Finset.range (l + 1), k a (l - a) * (iteratedDeriv a u s * iteratedDeriv (l - a) v s)

theorem iteratedDeriv_iter_add (i a : ℕ) (f : ℝ → ℂ) :
    iteratedDeriv i (iteratedDeriv a f) = iteratedDeriv (i + a) f := by
  simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]

theorem contDiff_iteratedDeriv' {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (a : ℕ) : ContDiff ℝ ∞ (iteratedDeriv a f) := by
  rw [iteratedDeriv_eq_iterate]; exact hf.iterate_deriv a

/-- Leibniz for a product of two jets. -/
theorem iteratedDeriv_jet_mul {u v : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (a b j : ℕ) (s : ℝ) :
    iteratedDeriv j (fun s ↦ iteratedDeriv a u s * iteratedDeriv b v s) s =
      ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℂ) * (iteratedDeriv (a + i) u s * iteratedDeriv (b + (j - i)) v s) := by
  rw [iteratedDeriv_fun_mul ((contDiff_iteratedDeriv' hu a).contDiffAt.of_le (by exact_mod_cast le_top))
    ((contDiff_iteratedDeriv' hv b).contDiffAt.of_le (by exact_mod_cast le_top))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedDeriv_iter_add, iteratedDeriv_iter_add, add_comm i a, add_comm (j - i) b]
  ring

theorem contDiff_jetB (k : ℕ → ℕ → ℂ) {u v : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (l : ℕ) :
    ContDiff ℝ ∞ (jetB k u v l) := by
  unfold jetB
  refine ContDiff.sum fun a _ ↦ contDiff_const.mul ((contDiff_iteratedDeriv' hu a).mul (contDiff_iteratedDeriv' hv _))

/-- Leibniz for the jet form. -/
theorem iteratedDeriv_jetB (k : ℕ → ℕ → ℂ) {u v : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (l j : ℕ) (s : ℝ) :
    iteratedDeriv j (jetB k u v l) s =
      ∑ a ∈ Finset.range (l + 1), ∑ i ∈ Finset.range (j + 1),
        k a (l - a) * ((j.choose i : ℂ) * (iteratedDeriv (a + i) u s * iteratedDeriv (l - a + (j - i)) v s)) := by
  have hsm : ∀ a ∈ Finset.range (l + 1), ContDiffAt ℝ j
      (fun s ↦ k a (l - a) * (iteratedDeriv a u s * iteratedDeriv (l - a) v s)) s := fun a _ ↦
    (contDiff_const.mul ((contDiff_iteratedDeriv' hu a).mul (contDiff_iteratedDeriv' hv _))).contDiffAt.of_le
      (by exact_mod_cast le_top)
  unfold jetB
  rw [iteratedDeriv_fun_sum hsm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_jet_mul hu hv, Finset.mul_sum]

/-- **The reindexing.** `Σ_{l ≤ m} E_{m−l} ∂^{m−l}(jet form at order l) = Σ_{a ≤ m} quadLHS k a (m−a) u^{(a)} v^{(m−a)}`. -/
theorem sum_leibniz_eq_sum_quadLHS (k : ℕ → ℕ → ℂ) (x : ℝ) {u v : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (m : ℕ) (s : ℝ) :
    ∑ l ∈ Finset.range (m + 1), cellStep (m - l) x * iteratedDeriv (m - l) (jetB k u v l) s =
      ∑ a ∈ Finset.range (m + 1), quadLHS k x a (m - a) * (iteratedDeriv a u s * iteratedDeriv (m - a) v s) := by
  simp only [iteratedDeriv_jetB k hu hv, Finset.mul_sum, quadLHS, Finset.sum_mul]
  -- both sides are sums over triples; match them by `(l, a', i) ↔ (a' + i, a', l − a')`
  rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun t _ ↦ ⟨⟨t.1.2 + t.2, t.1.2⟩, t.1.1 - t.1.2⟩)
    (fun t _ ↦ ⟨⟨t.1.2 + t.2, t.1.2⟩, t.1.1 - t.1.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨l, a'⟩, i⟩ ht
    simp only [Finset.mem_sigma, Finset.mem_range] at ht ⊢
    omega
  · rintro ⟨⟨a, a'⟩, b'⟩ ht
    simp only [Finset.mem_sigma, Finset.mem_range] at ht ⊢
    omega
  · rintro ⟨⟨l, a'⟩, i⟩ ht
    simp only [Finset.mem_sigma, Finset.mem_range] at ht
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
    refine ⟨?_, ?_⟩ <;> omega
  · rintro ⟨⟨a, a'⟩, b'⟩ ht
    simp only [Finset.mem_sigma, Finset.mem_range] at ht
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
    refine ⟨?_, ?_⟩ <;> omega
  · rintro ⟨⟨l, a'⟩, i⟩ ht
    simp only [Finset.mem_sigma, Finset.mem_range] at ht
    have e1 : m - (a' + i) - (l - a') = m - l - i := by omega
    have e2 : a' + i - a' + (m - (a' + i) - (l - a')) = m - l := by omega
    have e3 : a' + i - a' = i := by omega
    have e4 : l - a' + (m - l - i) = m - (a' + i) := by omega
    simp only
    rw [e3, e1, show i + (m - l - i) = m - l by omega, e4]
    ring

/-- **The algebraic half of H3.** Let `sin(x/2) ≠ 0` and `S(x) ≠ 0`, `u, v` smooth, and `q` smooth scalar functions with
`q_0 = 0` satisfying, for every `m ≥ 1` and every `s`,
`Σ_{l ≤ m} E_{m−l}(x) q_l^{(m−l)}(s) = Σ_{a ≤ m} N[a, m−a] u^{(a)}(s) v^{(m−a)}(s)`. Then for every `n`,
`q_n = Σ_{a+b=n} k[a, b](x) u^{(a)} v^{(b)}` with `k = quadKernelRec x`, the table of the explicit recursion. -/
theorem kernelForm_of_identity {x : ℝ} (hsin : Real.sin (x / 2) ≠ 0) (hS : cellSinc x ≠ 0) {u v : ℝ → ℂ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) {q : ℕ → ℝ → ℂ} (hq0 : q 0 = 0)
    (hid : ∀ m, 1 ≤ m → ∀ s, ∑ l ∈ Finset.range (m + 1), cellStep (m - l) x * iteratedDeriv (m - l) (q l) s =
      ∑ a ∈ Finset.range (m + 1), quadNum x a (m - a) * (iteratedDeriv a u s * iteratedDeriv (m - a) v s)) :
    ∀ n, q n = jetB (quadKernelRec x) u v n := by
  have hK := isQuadKernel_rec hsin
  -- the order-zero kernel vanishes
  have hk00 : quadKernelRec x 0 0 = 0 := by
    have h := hK 0 0
    rw [quadLHS_eq_rest] at h
    have hr : quadRest (quadKernelRec x) x 0 0 = 0 := by simp [quadRest]
    have hn : quadNum x 0 0 = 0 := by
      simp only [quadNum, if_true, zero_add, Finset.sum_range_one, Nat.sub_zero, deriv_linCoeff_zero hS, mul_zero, zero_sub,
        linCoeff_zero_of_ne hS, linCoeff_zero_of_ne (show cellSinc 0 ≠ 0 by rw [cellSinc_zero]; exact one_ne_zero),
        sub_self, zero_div, neg_zero]
    rw [hr, hn, zero_add, cellStep_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (two_I_sin_ne_zero hsin)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      rw [hq0]; funext s; simp [jetB, hk00]
    | succ m =>
      funext s
      have h1 := hid (m + 1) (by omega) s
      have h2 := sum_leibniz_eq_sum_quadLHS (quadKernelRec x) x hu hv (m + 1) s
      rw [Finset.sum_range_succ, Nat.sub_self, iteratedDeriv_zero] at h1 h2
      have hlow : ∑ l ∈ Finset.range (m + 1), cellStep (m + 1 - l) x * iteratedDeriv (m + 1 - l) (q l) s =
          ∑ l ∈ Finset.range (m + 1), cellStep (m + 1 - l) x *
            iteratedDeriv (m + 1 - l) (jetB (quadKernelRec x) u v l) s :=
        Finset.sum_congr rfl fun l hl ↦ by rw [ih l (Finset.mem_range.mp hl)]
      have hrhs : ∑ a ∈ Finset.range (m + 1 + 1), quadLHS (quadKernelRec x) x a (m + 1 - a) *
            (iteratedDeriv a u s * iteratedDeriv (m + 1 - a) v s) =
          ∑ a ∈ Finset.range (m + 1 + 1), quadNum x a (m + 1 - a) *
            (iteratedDeriv a u s * iteratedDeriv (m + 1 - a) v s) :=
        Finset.sum_congr rfl fun a _ ↦ by rw [hK a (m + 1 - a)]
      rw [hlow] at h1
      rw [hrhs, ← h1] at h2
      have h3 := add_left_cancel h2
      rw [cellStep_zero] at h3
      exact (mul_left_cancel₀ (two_I_sin_ne_zero hsin) h3).symm

end RoundedClocksExt
