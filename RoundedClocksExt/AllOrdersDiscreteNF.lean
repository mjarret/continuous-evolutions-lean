/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersLinearComm

/-!
# Target G3: the discrete normal form of the clock at every order

normalform.tex, `prop:dnf`. In a smooth eigenframe `A` of `H = A Λ A†` one step of the clock is
`e^{−iΛ(s)}`, and consecutive frames are joined by the overlap `O(s) = A(s+ε)† A(s) = Σ_n ε^n O_n(s)`,
`O_0 = 1`. The discrete normal form asks for formal series `B = Σ ε^n Y_n` (`Y_0 = 1`, `Y_n` with zero
diagonal) and `D = Σ ε^n D_n` (`D_0 = 1`, `D_n` diagonal) with
`O(s) E(s) B(s) = B(s+ε) E(s) D(s)`, `E = e^{−iΛ}`, `B(s+ε)` Taylor-expanded. At order `m` this reads
`Σ_{k ≤ m} O_{m−k} E Y_k = Σ_{j+k+l = m} (1/j!) Y_k^{(j)} E D_l`.

The coefficients are given by an explicit recursion whose step is a division by `1 − e^{i(λ_p − λ_q)}`
(the homological equation of the discrete normal form), nonzero exactly under non-aliasing:

* `dnf`: the recursion; `dnf_identity`: it solves the identity of every order at every non-aliased point.
* `dnf_unique`: any solution with the same normalization (zero diagonal of `Y_n`, diagonal `D_n`) equals it.
* `dnf_one_diag`: `D_1 = diag O_1` (zero for a parallel frame, since `O_1 = −A†A'`).

The identification of the drift numbers with the integrals of `log D` (normalform.tex, `eq:omegadnf`) is not
formalized here.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- One step of the clock in the eigenframe, `E(s) = e^{−iΛ(s)}`. -/
def dnfE (lam : Fin d → ℝ → ℝ) (s : ℝ) : 𝕄 := diagonal fun p ↦ Complex.exp (-I * (lam p s : ℂ))

/-- Left side of the order-`m` identity: `Σ_{k ≤ m} O_{m−k} E Y_k`. -/
def dnfLhs (lam : Fin d → ℝ → ℝ) (O Y : ℕ → ℝ → 𝕄) (m : ℕ) (s : ℝ) : 𝕄 :=
  ∑ k ∈ Finset.range (m + 1), O (m - k) s * dnfE lam s * Y k s

/-- The term `(1/j!) Y_k^{(j)} E D_l` with `j = m − k − l` (zero if `k + l > m`). -/
def dnfTerm (lam : Fin d → ℝ → ℝ) (Y D : ℕ → ℝ → 𝕄) (m k l : ℕ) (s : ℝ) : 𝕄 :=
  if k + l ≤ m then
    ((((m - k - l).factorial : ℝ) : ℂ)⁻¹ • iteratedDeriv (m - k - l) (Y k) s) * dnfE lam s * D l s
  else 0

/-- Right side of the order-`m` identity: `Σ_{j+k+l = m} (1/j!) Y_k^{(j)} E D_l`. -/
def dnfRhs (lam : Fin d → ℝ → ℝ) (Y D : ℕ → ℝ → 𝕄) (m : ℕ) (s : ℝ) : 𝕄 :=
  ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m + 1), dnfTerm lam Y D m k l s

/-- The known part `Q_m` of the order-`m` identity: all terms not containing `Y_m` or `D_m`. -/
def dnfQ (lam : Fin d → ℝ → ℝ) (O Y D : ℕ → ℝ → 𝕄) (m : ℕ) (s : ℝ) : 𝕄 :=
  ∑ k ∈ Finset.range m, O (m - k) s * dnfE lam s * Y k s -
    ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m, dnfTerm lam Y D m k l s

/-- The homological step: `(Y_m)_pq = −e^{iλ_p}(Q_m)_pq / (1 − e^{i(λ_p − λ_q)})` off the diagonal. -/
def dnfStepY (lam : Fin d → ℝ → ℝ) (Q : 𝕄) (s : ℝ) : 𝕄 :=
  Matrix.of fun p q ↦ if p = q then 0 else
    -(Complex.exp (I * (lam p s : ℂ)) * Q p q) / (1 - Complex.exp (I * ((lam p s : ℂ) - lam q s)))

/-- The diagonal step: `(D_m)_pp = e^{iλ_p}(Q_m)_pp`. -/
def dnfStepD (lam : Fin d → ℝ → ℝ) (Q : 𝕄) (s : ℝ) : 𝕄 :=
  diagonal fun p ↦ Complex.exp (I * (lam p s : ℂ)) * Q p p

/-- **The discrete normal form recursion** `(Y_n, D_n)`. -/
def dnf (lam : Fin d → ℝ → ℝ) (O : ℕ → ℝ → 𝕄) : ℕ → (ℝ → 𝕄) × (ℝ → 𝕄)
  | 0 => (fun _ ↦ 1, fun _ ↦ 1)
  | n + 1 =>
    let Q : ℝ → 𝕄 := fun s ↦
      ∑ k : Fin (n + 1), O (n + 1 - k) s * dnfE lam s * (dnf lam O k).1 s -
        ∑ k : Fin (n + 1), ∑ l : Fin (n + 1), (if k.1 + l.1 ≤ n + 1 then
          ((((n + 1 - k - l).factorial : ℝ) : ℂ)⁻¹ • iteratedDeriv (n + 1 - k - l) (dnf lam O k).1 s) *
            dnfE lam s * (dnf lam O l).2 s else 0)
    (fun s ↦ dnfStepY lam (Q s) s, fun s ↦ dnfStepD lam (Q s) s)
termination_by n => n
decreasing_by all_goals first | (have := k.isLt; omega) | (have := l.isLt; omega)

/-- The `Y` coefficients. -/
def dnfY (lam : Fin d → ℝ → ℝ) (O : ℕ → ℝ → 𝕄) (n : ℕ) : ℝ → 𝕄 := (dnf lam O n).1

/-- The `D` coefficients. -/
def dnfD (lam : Fin d → ℝ → ℝ) (O : ℕ → ℝ → 𝕄) (n : ℕ) : ℝ → 𝕄 := (dnf lam O n).2

theorem dnfY_zero (lam : Fin d → ℝ → ℝ) (O : ℕ → ℝ → 𝕄) : dnfY lam O 0 = fun _ ↦ 1 := by
  simp [dnfY, dnf]

theorem dnfD_zero (lam : Fin d → ℝ → ℝ) (O : ℕ → ℝ → 𝕄) : dnfD lam O 0 = fun _ ↦ 1 := by
  simp [dnfD, dnf]

theorem dnf_succ (lam : Fin d → ℝ → ℝ) (O : ℕ → ℝ → 𝕄) (n : ℕ) :
    dnfY lam O (n + 1) = (fun s ↦ dnfStepY lam (dnfQ lam O (dnfY lam O) (dnfD lam O) (n + 1) s) s) ∧
    dnfD lam O (n + 1) = (fun s ↦ dnfStepD lam (dnfQ lam O (dnfY lam O) (dnfD lam O) (n + 1) s) s) := by
  have hQ : ∀ s, dnfQ lam O (dnfY lam O) (dnfD lam O) (n + 1) s =
      ∑ k : Fin (n + 1), O (n + 1 - k) s * dnfE lam s * (dnf lam O k).1 s -
        ∑ k : Fin (n + 1), ∑ l : Fin (n + 1), (if k.1 + l.1 ≤ n + 1 then
          ((((n + 1 - k - l).factorial : ℝ) : ℂ)⁻¹ • iteratedDeriv (n + 1 - k - l) (dnf lam O k).1 s) *
            dnfE lam s * (dnf lam O l).2 s else 0) := by
    intro s
    simp only [dnfQ, dnfTerm, dnfY, dnfD]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ O (n + 1 - k) s * dnfE lam s * (dnf lam O k).1 s)]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact (Fin.sum_univ_eq_sum_range (fun l ↦ if k.1 + l ≤ n + 1 then
      ((((n + 1 - k - l).factorial : ℝ) : ℂ)⁻¹ • iteratedDeriv (n + 1 - k - l) (dnf lam O k).1 s) *
        dnfE lam s * (dnf lam O l).2 s else 0) (n + 1)).symm
  refine ⟨funext fun s ↦ ?_, funext fun s ↦ ?_⟩ <;> rw [hQ s] <;> simp [dnfY, dnfD, dnf]

/-- **Splitting off the unknowns.** For `m ≥ 1`, with `O_0 = 1`, `Y_0 = 1`, `D_0 = 1`:
`lhs − rhs = Q_m + E Y_m − Y_m E − E D_m`. -/
theorem dnfLhs_sub_dnfRhs (lam : Fin d → ℝ → ℝ) {O Y D : ℕ → ℝ → 𝕄} (hO : O 0 = fun _ ↦ 1)
    (hY : Y 0 = fun _ ↦ 1) (hD : D 0 = fun _ ↦ 1) {m : ℕ} (hm : 1 ≤ m) (s : ℝ) :
    dnfLhs lam O Y m s - dnfRhs lam Y D m s =
      dnfQ lam O Y D m s + dnfE lam s * Y m s - Y m s * dnfE lam s - dnfE lam s * D m s := by
  have hl : ∑ k ∈ Finset.range m, dnfTerm lam Y D m k m s = dnfE lam s * D m s := by
    rw [Finset.sum_eq_single 0]
    · simp [dnfTerm, hY]
    · intro k _ hk; simp [dnfTerm]; omega
    · intro h; simp at h; omega
  have hk : ∑ l ∈ Finset.range m, dnfTerm lam Y D m m l s = Y m s * dnfE lam s := by
    rw [Finset.sum_eq_single 0]
    · simp [dnfTerm, hD]
    · intro l _ hl; simp [dnfTerm]; omega
    · intro h; simp at h; omega
  have hmm : dnfTerm lam Y D m m m s = 0 := by simp [dnfTerm]; omega
  simp only [dnfLhs, dnfRhs, dnfQ, Finset.sum_range_succ, Nat.sub_self, hO, one_mul]
  rw [Finset.sum_add_distrib, hl, hk, hmm]
  abel

/-- The step solves the homological equation at a non-aliased point:
`Q + E Y − Y E − E D = 0` for `Y = dnfStepY Q`, `D = dnfStepD Q`. -/
theorem dnfStep_solves (lam : Fin d → ℝ → ℝ) (Q : 𝕄) (s : ℝ)
    (hNA : ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1) :
    Q + dnfE lam s * dnfStepY lam Q s - dnfStepY lam Q s * dnfE lam s - dnfE lam s * dnfStepD lam Q s = 0 := by
  ext p q
  have he : ∀ r, Complex.exp (-I * (lam r s : ℂ)) * Complex.exp (I * (lam r s : ℂ)) = 1 := by
    intro r; rw [← Complex.exp_add]; simp
  simp only [dnfE, dnfStepY, dnfStepD, Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.of_apply, Matrix.zero_apply, Matrix.diagonal_apply]
  by_cases hpq : p = q
  · subst hpq
    simp only [if_true, mul_zero, zero_mul, add_zero, sub_zero]
    rw [← mul_assoc, he, one_mul, sub_self]
  · simp only [hpq, if_false, mul_zero, sub_zero]
    have h1 : (1 : ℂ) - Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 0 := sub_ne_zero.mpr (hNA p q hpq).symm
    have h2 : Complex.exp (-I * (lam q s : ℂ)) =
        Complex.exp (-I * (lam p s : ℂ)) * Complex.exp (I * ((lam p s : ℂ) - lam q s)) := by
      rw [← Complex.exp_add]; ring_nf
    rw [h2]
    have hu := mul_inv_cancel₀ h1
    rw [div_eq_mul_inv]
    linear_combination (-Q p q) * hu + Q p q * (1 - Complex.exp (I * ((lam p s : ℂ) - lam q s)))⁻¹ *
      (Complex.exp (I * ((lam p s : ℂ) - lam q s)) - 1) * he p

/-- **The discrete normal form solves the identity of every order** at every non-aliased point. -/
theorem dnf_identity (lam : Fin d → ℝ → ℝ) {O : ℕ → ℝ → 𝕄} (hO : O 0 = fun _ ↦ 1) {m : ℕ} (hm : 1 ≤ m) (s : ℝ)
    (hNA : ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1) :
    dnfLhs lam O (dnfY lam O) m s = dnfRhs lam (dnfY lam O) (dnfD lam O) m s := by
  rw [← sub_eq_zero, dnfLhs_sub_dnfRhs lam hO (dnfY_zero lam O) (dnfD_zero lam O) hm]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨hY, hD⟩ := dnf_succ lam O n
  rw [hY, hD]
  exact dnfStep_solves lam _ s hNA

/-- Normalization: `Y_n` has zero diagonal for `n ≥ 1`. -/
theorem dnfY_diag (lam : Fin d → ℝ → ℝ) (O : ℕ → ℝ → 𝕄) (n : ℕ) (s : ℝ) (p : Fin d) :
    dnfY lam O (n + 1) s p p = 0 := by
  rw [(dnf_succ lam O n).1]; simp [dnfStepY]

/-- Normalization: `D_n` is diagonal. -/
theorem dnfD_offdiag (lam : Fin d → ℝ → ℝ) (O : ℕ → ℝ → 𝕄) (n : ℕ) (s : ℝ) {p q : Fin d} (hpq : p ≠ q) :
    dnfD lam O n s p q = 0 := by
  cases n with
  | zero => simp [dnfD_zero, hpq]
  | succ n => rw [(dnf_succ lam O n).2]; simp [dnfStepD, hpq]

/-- `Q_m` depends only on the coefficients of order `< m`. -/
theorem dnfQ_congr (lam : Fin d → ℝ → ℝ) (O : ℕ → ℝ → 𝕄) {Y D Y' D' : ℕ → ℝ → 𝕄} {m : ℕ}
    (hY : ∀ k < m, Y' k = Y k) (hD : ∀ k < m, D' k = D k) (s : ℝ) :
    dnfQ lam O Y' D' m s = dnfQ lam O Y D m s := by
  unfold dnfQ dnfTerm
  congr 1
  · exact Finset.sum_congr rfl fun k hk ↦ by rw [hY k (Finset.mem_range.mp hk)]
  · refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun l hl ↦ ?_
    rw [hY k (Finset.mem_range.mp hk), hD l (Finset.mem_range.mp hl)]

/-- Uniqueness of the step: a solution `(Y, D)` of `Q + E Y − Y E − E D = 0` with zero diagonal `Y` and
diagonal `D` at a non-aliased point is the step. -/
theorem dnfStep_unique (lam : Fin d → ℝ → ℝ) (Q Y D : 𝕄) (s : ℝ)
    (hNA : ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1)
    (hYd : ∀ p, Y p p = 0) (hDd : ∀ p q, p ≠ q → D p q = 0)
    (h : Q + dnfE lam s * Y - Y * dnfE lam s - dnfE lam s * D = 0) :
    Y = dnfStepY lam Q s ∧ D = dnfStepD lam Q s := by
  have h0 := sub_eq_zero.mpr (h.trans (dnfStep_solves lam Q s hNA).symm)
  have he : ∀ r, Complex.exp (-I * (lam r s : ℂ)) * Complex.exp (I * (lam r s : ℂ)) = 1 := by
    intro r; rw [← Complex.exp_add]; simp
  have hne : ∀ r, Complex.exp (-I * (lam r s : ℂ)) ≠ 0 := fun r ↦ Complex.exp_ne_zero _
  constructor
  · ext p q
    have := congrFun (congrFun h0 p) q
    simp only [dnfE, dnfStepY, dnfStepD, Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.of_apply, Matrix.zero_apply, Matrix.diagonal_apply] at this ⊢
    by_cases hpq : p = q
    · subst hpq; simp [hYd]
    · simp only [hpq, if_false, hDd p q hpq, mul_zero, sub_zero] at this ⊢
      have h2 : Complex.exp (-I * (lam q s : ℂ)) =
          Complex.exp (-I * (lam p s : ℂ)) * Complex.exp (I * ((lam p s : ℂ) - lam q s)) := by
        rw [← Complex.exp_add]; ring_nf
      have h1 : (1 : ℂ) - Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 0 :=
        sub_ne_zero.mpr (hNA p q hpq).symm
      rw [h2] at this
      have hx : Complex.exp (-I * (lam p s : ℂ)) * (1 - Complex.exp (I * ((lam p s : ℂ) - lam q s))) *
          (Y p q - -(Complex.exp (I * (lam p s : ℂ)) * Q p q) /
            (1 - Complex.exp (I * ((lam p s : ℂ) - lam q s)))) = 0 := by
        linear_combination this
      rcases mul_eq_zero.mp hx with hx | hx
      · exact absurd hx (mul_ne_zero (hne p) h1)
      · exact sub_eq_zero.mp hx
  · ext p q
    by_cases hpq : p = q
    · subst hpq
      have := congrFun (congrFun h0 p) p
      simp only [dnfE, dnfStepY, dnfStepD, Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul,
        Matrix.mul_diagonal, Matrix.of_apply, Matrix.zero_apply, Matrix.diagonal_apply, if_true, hYd,
        mul_zero, zero_mul, add_zero, sub_zero] at this ⊢
      have hx : Complex.exp (-I * (lam p s : ℂ)) * (D p p - Complex.exp (I * (lam p s : ℂ)) * Q p p) = 0 := by
        linear_combination -this
      rcases mul_eq_zero.mp hx with hx | hx
      · exact absurd hx (hne p)
      · exact sub_eq_zero.mp hx
    · simp [dnfStepD, hpq, hDd p q hpq]

/-- **Uniqueness of the discrete normal form.** If `(Y', D')` has `Y'_0 = D'_0 = 1`, `Y'_n` with zero diagonal
and `D'_n` diagonal for `n ≥ 1`, and satisfies the identities of orders `1..N` at every point, and every point
is non-aliased, then `Y'_n = Y_n` and `D'_n = D_n` for `n ≤ N`. -/
theorem dnf_unique (lam : Fin d → ℝ → ℝ) {O : ℕ → ℝ → 𝕄} (hO : O 0 = fun _ ↦ 1) {Y' D' : ℕ → ℝ → 𝕄}
    (hNA : ∀ s, ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1)
    (hY0 : Y' 0 = fun _ ↦ 1) (hD0 : D' 0 = fun _ ↦ 1)
    (hYd : ∀ n s p, Y' (n + 1) s p p = 0) (hDd : ∀ n s p q, p ≠ q → D' n s p q = 0) {N : ℕ}
    (hid : ∀ m, 1 ≤ m → m ≤ N → ∀ s, dnfLhs lam O Y' m s = dnfRhs lam Y' D' m s) :
    ∀ n ≤ N, Y' n = dnfY lam O n ∧ D' n = dnfD lam O n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    cases n with
    | zero => exact ⟨hY0.trans (dnfY_zero lam O).symm, hD0.trans (dnfD_zero lam O).symm⟩
    | succ n =>
      have hQ : ∀ s, dnfQ lam O Y' D' (n + 1) s = dnfQ lam O (dnfY lam O) (dnfD lam O) (n + 1) s :=
        dnfQ_congr lam O (fun k hk ↦ (ih k hk (by omega)).1) (fun k hk ↦ (ih k hk (by omega)).2)
      have hs : ∀ s, Y' (n + 1) s = dnfY lam O (n + 1) s ∧ D' (n + 1) s = dnfD lam O (n + 1) s := by
        intro s
        have h := hid (n + 1) (by omega) hn s
        rw [← sub_eq_zero, dnfLhs_sub_dnfRhs lam hO hY0 hD0 (by omega), hQ s] at h
        obtain ⟨h1, h2⟩ := dnfStep_unique lam _ _ _ s (hNA s) (hYd n s) (hDd (n + 1) s) h
        rw [(dnf_succ lam O n).1, (dnf_succ lam O n).2]
        exact ⟨h1, h2⟩
      exact ⟨funext fun s ↦ (hs s).1, funext fun s ↦ (hs s).2⟩

/-- **Order one**: `D_1 = diag O_1` (zero for a parallel eigenframe, where `O_1 = −A†A'` has zero diagonal). -/
theorem dnf_one_diag (lam : Fin d → ℝ → ℝ) (O : ℕ → ℝ → 𝕄) (s : ℝ) (p : Fin d) :
    dnfD lam O 1 s p p = O 1 s p p := by
  rw [(dnf_succ lam O 0).2]
  have he : Complex.exp (I * (lam p s : ℂ)) * Complex.exp (-I * (lam p s : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  simp only [dnfStepD, dnfQ, dnfTerm, dnfE, Finset.range_one, Finset.sum_singleton, dnfY_zero, dnfD_zero,
    Matrix.diagonal_apply_eq, Nat.sub_zero, zero_add, Nat.factorial_one,
    iteratedDeriv_one, deriv_const, smul_zero, zero_mul, mul_one, Matrix.sub_apply, Matrix.mul_diagonal,
    ite_self, Matrix.zero_apply, sub_zero]
  linear_combination (O 1 s p p) * he

end RoundedClocksExt
