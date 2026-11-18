/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersLinearAmp

/-!
# Target G3: the discrete (clock) linear amplitude recursion (normalform.tex sec:linamp, eq:linZ)

The clock is sought as `O(s) E(s) Z(s) = Z(s + ε) E(s)` with `E = e^{−iΛ}`, `O = Σ ε^n O_n` the overlap of
consecutive frames and *unnormalized* amplitudes `Z = Σ ε^n Z_n` (the discrete normal form with `D ≡ 1`, the diagonal
of the gauge left free). Order `m ≥ 1`: `Q_m + E Z_m − Z_m E = 0`, where the known part is

  `Q_m = Σ_{k<m} O_{m−k} E Z_k − Σ_{k<m} (1/(m−k)!) Z_k^{(m−k)} E`   (`lzQ`).

The recursion (`linClockAmp`): `Z_0 = 1`;

* off the diagonal, `(Z_m)_pq = −e^{iλ_p}(Q_m)_pq / (1 − e^{i(λ_p−λ_q)})` (division by the transition of the step,
  nonzero exactly under non-aliasing);
* on the diagonal, `(Z_m)_pp(s) = ∫_0^s e^{iλ_p} (Q_{m+1})_pp`, where `Q_{m+1}` is computed with the off-diagonal part
  of `Z_m` only (it involves the diagonal of `Z_m` only through `Z_m' E` and `(O_1)_pp = 0`).

* `contDiff_linClockAmp`: every `Z_n` is smooth (smooth eigenvalues and overlaps, non-aliasing everywhere).
* `linClockAmp_identity`: `Q_m + E Z_m − Z_m E = 0` for every `m ≥ 1` (hypothesis `(O_1)_pp = 0`).
* `linClockAmp_dnf_identity`: the same in the language of the discrete normal form, `lhs_m = rhs_m` with `D ≡ 1`.
* `linClockAmp_diag_zero`: `(Z_{n+1})_pp(0) = 0`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The known part of the order-`m` clock identity with `D ≡ 1`. -/
def lzQ (lam : Fin d → ℝ → ℝ) (O Z : ℕ → ℝ → 𝕄) (m : ℕ) (s : ℝ) : 𝕄 :=
  ∑ k ∈ Finset.range m, O (m - k) s * dnfE lam s * Z k s -
    ∑ k ∈ Finset.range m, ((((m - k).factorial : ℝ) : ℂ)⁻¹ • iteratedDeriv (m - k) (Z k) s) * dnfE lam s

/-- Off-diagonal part of `Z_n` from the lower orders. -/
def lzOff (lam : Fin d → ℝ → ℝ) (O Z : ℕ → ℝ → 𝕄) (n : ℕ) (s : ℝ) : 𝕄 :=
  dnfStepY lam (lzQ lam O Z n s) s

/-- Diagonal part of `Z_n`: `∫_0^s e^{iλ_p} (Q_{n+1})_pp`, `Q_{n+1}` with the off-diagonal part of `Z_n`. -/
def lzDiag (lam : Fin d → ℝ → ℝ) (O Z : ℕ → ℝ → 𝕄) (n : ℕ) (s : ℝ) : 𝕄 :=
  diagonal fun p ↦ ∫ t in (0 : ℝ)..s,
    Complex.exp (I * (lam p t : ℂ)) * lzQ lam O (Function.update Z n (lzOff lam O Z n)) (n + 1) t p p

/-- One step: `Z_n = off + diag`. -/
def lzNext (lam : Fin d → ℝ → ℝ) (O Z : ℕ → ℝ → 𝕄) (n : ℕ) (s : ℝ) : 𝕄 :=
  lzOff lam O Z n s + lzDiag lam O Z n s

/-- The prefixes of the recursion. -/
def lzSeq (lam : Fin d → ℝ → ℝ) (O : ℕ → ℝ → 𝕄) : ℕ → ℕ → ℝ → 𝕄
  | 0 => fun _ _ ↦ 1
  | n + 1 => Function.update (lzSeq lam O n) (n + 1) (lzNext lam O (lzSeq lam O n) (n + 1))

/-- **The discrete linear amplitude recursion** `Z_n`. -/
def linClockAmp (lam : Fin d → ℝ → ℝ) (O : ℕ → ℝ → 𝕄) (n : ℕ) : ℝ → 𝕄 := lzSeq lam O n n

theorem lzQ_congr (lam : Fin d → ℝ → ℝ) (O : ℕ → ℝ → 𝕄) {Z Z' : ℕ → ℝ → 𝕄} {m : ℕ}
    (h : ∀ k < m, Z k = Z' k) : lzQ lam O Z m = lzQ lam O Z' m := by
  funext s
  simp only [lzQ]
  congr 1
  · exact Finset.sum_congr rfl fun k hk ↦ by rw [h k (Finset.mem_range.mp hk)]
  · exact Finset.sum_congr rfl fun k hk ↦ by rw [h k (Finset.mem_range.mp hk)]

theorem lzNext_congr (lam : Fin d → ℝ → ℝ) (O : ℕ → ℝ → 𝕄) {Z Z' : ℕ → ℝ → 𝕄} {n : ℕ}
    (h : ∀ k < n, Z k = Z' k) : lzNext lam O Z n = lzNext lam O Z' n := by
  have hQ := lzQ_congr lam O h
  have hoff : lzOff lam O Z n = lzOff lam O Z' n := by
    funext s; simp only [lzOff, hQ]
  have hQ' : lzQ lam O (Function.update Z n (lzOff lam O Z n)) (n + 1) =
      lzQ lam O (Function.update Z' n (lzOff lam O Z' n)) (n + 1) := by
    refine lzQ_congr lam O fun k hk ↦ ?_
    by_cases hkn : k = n
    · subst hkn; simp [hoff]
    · simp [Function.update_of_ne hkn, h k (by omega)]
  funext s
  simp only [lzNext, lzDiag]
  rw [hQ', hoff]

theorem lzSeq_eq (lam : Fin d → ℝ → ℝ) (O : ℕ → ℝ → 𝕄) (n : ℕ) :
    ∀ k ≤ n, lzSeq lam O n k = linClockAmp lam O k := by
  induction n with
  | zero => intro k hk; obtain rfl : k = 0 := by omega
            rfl
  | succ n ih =>
    intro k hk
    by_cases hkn : k = n + 1
    · subst hkn; rfl
    · simp only [lzSeq, Function.update_of_ne hkn]
      exact ih k (by omega)

theorem linClockAmp_zero (lam : Fin d → ℝ → ℝ) (O : ℕ → ℝ → 𝕄) : linClockAmp lam O 0 = fun _ ↦ 1 := rfl

/-- Unfolding: `Z_{n+1} = lzNext Z (n+1)`, the step applied to the recursion itself. -/
theorem linClockAmp_succ (lam : Fin d → ℝ → ℝ) (O : ℕ → ℝ → 𝕄) (n : ℕ) :
    linClockAmp lam O (n + 1) = lzNext lam O (linClockAmp lam O) (n + 1) := by
  show Function.update (lzSeq lam O n) (n + 1) (lzNext lam O (lzSeq lam O n) (n + 1)) (n + 1) = _
  rw [Function.update_self]
  exact lzNext_congr lam O fun k hk ↦ lzSeq_eq lam O n k (by omega)

theorem contDiff_lzQ {lam : Fin d → ℝ → ℝ} (hlam : ∀ p, ContDiff ℝ ∞ (lam p)) {O Z : ℕ → ℝ → 𝕄}
    (hO : ∀ n, ContDiff ℝ ∞ (O n)) {m : ℕ} (hZ : ∀ k < m, ContDiff ℝ ∞ (Z k)) :
    ContDiff ℝ ∞ (lzQ lam O Z m) := by
  have hE := contDiff_dnfE' hlam
  have e : lzQ lam O Z m = fun s ↦ ∑ k ∈ Finset.range m, O (m - k) s * dnfE lam s * Z k s -
      ∑ k ∈ Finset.range m, ((((m - k).factorial : ℝ) : ℂ)⁻¹ • iteratedDeriv (m - k) (Z k) s) *
        dnfE lam s := rfl
  rw [e]
  refine ContDiff.sub (ContDiff.sum fun k hk ↦ ?_) (ContDiff.sum fun k hk ↦ ?_)
  · exact dnf_contDiff_mul (dnf_contDiff_mul (hO _) hE) (hZ k (Finset.mem_range.mp hk))
  · exact dnf_contDiff_mul ((dnf_contDiff_iteratedDeriv (hZ k (Finset.mem_range.mp hk)) _).const_smul _) hE

theorem contDiff_dnfStepY_fun {lam : Fin d → ℝ → ℝ} (hlam : ∀ p, ContDiff ℝ ∞ (lam p)) {Q : ℝ → 𝕄}
    (hQ : ContDiff ℝ ∞ Q) (hNA : ∀ s, ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1) :
    ContDiff ℝ ∞ (fun s ↦ dnfStepY lam (Q s) s) := by
  have hl : ∀ p, ContDiff ℝ ∞ (fun s ↦ Complex.exp (I * (lam p s : ℂ))) := fun p ↦
    Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hlam p)))
  have hQe := dnf_contDiff_iff_entry.mp hQ
  rw [dnf_contDiff_iff_entry]
  intro p q
  simp only [dnfStepY, Matrix.of_apply]
  by_cases h : p = q
  · simp only [if_pos h]; exact contDiff_const
  · simp only [if_neg h, div_eq_mul_inv]
    refine ((hl p).mul (hQe p q)).neg.mul ((contDiff_const.sub ?_).inv fun s ↦
      sub_ne_zero.mpr (Ne.symm (hNA s p q h)))
    exact Complex.contDiff_exp.comp (contDiff_const.mul
      ((Complex.ofRealCLM.contDiff.comp (hlam p)).sub (Complex.ofRealCLM.contDiff.comp (hlam q))))

theorem contDiff_lzNext {lam : Fin d → ℝ → ℝ} (hlam : ∀ p, ContDiff ℝ ∞ (lam p)) {O Z : ℕ → ℝ → 𝕄}
    (hO : ∀ n, ContDiff ℝ ∞ (O n))
    (hNA : ∀ s, ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1) {n : ℕ}
    (hZ : ∀ k < n, ContDiff ℝ ∞ (Z k)) :
    ContDiff ℝ ∞ (lzOff lam O Z n) ∧ ContDiff ℝ ∞ (lzNext lam O Z n) := by
  have hoff : ContDiff ℝ ∞ (lzOff lam O Z n) := contDiff_dnfStepY_fun hlam (contDiff_lzQ hlam hO hZ) hNA
  have hQ' : ContDiff ℝ ∞ (lzQ lam O (Function.update Z n (lzOff lam O Z n)) (n + 1)) := by
    refine contDiff_lzQ hlam hO fun k hk ↦ ?_
    by_cases hkn : k = n
    · subst hkn; simpa using hoff
    · rw [Function.update_of_ne hkn]; exact hZ k (by omega)
  have hl : ∀ p, ContDiff ℝ ∞ (fun s ↦ Complex.exp (I * (lam p s : ℂ))) := fun p ↦
    Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hlam p)))
  have hQe := dnf_contDiff_iff_entry.mp hQ'
  refine ⟨hoff, hoff.add ?_⟩
  exact contDiff_diagonal_fun fun p ↦ contDiff_primitive ((hl p).mul (hQe p p)) 0

/-- **Every coefficient of the discrete linear recursion is smooth.** -/
theorem contDiff_linClockAmp {lam : Fin d → ℝ → ℝ} (hlam : ∀ p, ContDiff ℝ ∞ (lam p)) {O : ℕ → ℝ → 𝕄}
    (hO : ∀ n, ContDiff ℝ ∞ (O n))
    (hNA : ∀ s, ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1) (n : ℕ) :
    ContDiff ℝ ∞ (linClockAmp lam O n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [linClockAmp_zero]; exact contDiff_const
    | succ n =>
      rw [linClockAmp_succ]
      exact (contDiff_lzNext hlam hO hNA fun k hk ↦ ih k hk).2

/-- Changing only the top coefficient `Z_m` changes `Q_{m+1}` only through `O_1 E Z_m − Z_m' E`. -/
theorem lzQ_sub_update (lam : Fin d → ℝ → ℝ) (O Z : ℕ → ℝ → 𝕄) (m : ℕ) (F : ℝ → 𝕄) (s : ℝ) :
    lzQ lam O Z (m + 1) s - lzQ lam O (Function.update Z m F) (m + 1) s =
      O 1 s * dnfE lam s * (Z m s - F s) - (deriv (Z m) s - deriv F s) * dnfE lam s := by
  simp only [lzQ]
  rw [Finset.sum_range_succ _ m, Finset.sum_range_succ _ m, Finset.sum_range_succ _ m,
    Finset.sum_range_succ _ m]
  have hlow : ∀ k ∈ Finset.range m, Function.update Z m F k = Z k := fun k hk ↦
    Function.update_of_ne (by have := Finset.mem_range.mp hk; omega) _ _
  have h1 : ∑ k ∈ Finset.range m, O (m + 1 - k) s * dnfE lam s * Function.update Z m F k s =
      ∑ k ∈ Finset.range m, O (m + 1 - k) s * dnfE lam s * Z k s :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hlow k hk]
  have h2 : ∑ k ∈ Finset.range m, ((((m + 1 - k).factorial : ℝ) : ℂ)⁻¹ •
        iteratedDeriv (m + 1 - k) (Function.update Z m F k) s) * dnfE lam s =
      ∑ k ∈ Finset.range m, ((((m + 1 - k).factorial : ℝ) : ℂ)⁻¹ •
        iteratedDeriv (m + 1 - k) (Z k) s) * dnfE lam s :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hlow k hk]
  rw [h1, h2]
  simp only [Function.update_self, Nat.add_sub_cancel_left, iteratedDeriv_one, Nat.factorial_one,
    Nat.cast_one, Complex.ofReal_one, inv_one, one_smul]
  simp only [Matrix.mul_sub, Matrix.sub_mul]
  abel

/-- The diagonal of the known part vanishes at every order `m ≥ 1` (this is what fixes the diagonal of `Z`). -/
theorem lzQ_linClockAmp_diag {lam : Fin d → ℝ → ℝ} (hlam : ∀ p, ContDiff ℝ ∞ (lam p)) {O : ℕ → ℝ → 𝕄}
    (hO : ∀ n, ContDiff ℝ ∞ (O n)) (hO1 : ∀ s p, O 1 s p p = 0)
    (hNA : ∀ s, ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1) (n : ℕ) (s : ℝ) (p : Fin d) :
    lzQ lam O (linClockAmp lam O) (n + 1) s p p = 0 := by
  set Z := linClockAmp lam O with hZdef
  have hZs := contDiff_linClockAmp hlam hO hNA
  cases n with
  | zero =>
    simp [lzQ, hZdef, linClockAmp_zero, dnfE, Matrix.mul_apply, diagonal_apply, hO1]
  | succ n =>
    show lzQ lam O Z (n + 2) s p p = 0
    set off := lzOff lam O Z (n + 1) with hoffdef
    set Z' := Function.update Z (n + 1) off with hZ'
    set Δ := lzDiag lam O Z (n + 1) with hΔdef
    have hsplit : Z (n + 1) = fun s ↦ off s + Δ s := by rw [hZdef, linClockAmp_succ]; rfl
    have hsm := contDiff_lzNext hlam hO hNA (Z := Z) (n := n + 1) fun k _ ↦ hZs k
    have hoffs : ContDiff ℝ ∞ off := hsm.1
    have hΔs : ContDiff ℝ ∞ Δ := by
      have : Δ = fun s ↦ lzNext lam O Z (n + 1) s - off s := by
        funext s; simp [lzNext, hΔdef, hoffdef]
      rw [this]; exact hsm.2.sub hoffs
    -- the difference of the two known parts is the `k = n+1` term with `Z_{n+1} − off = Δ`
    have hdiff : lzQ lam O Z (n + 2) s - lzQ lam O Z' (n + 2) s =
        O 1 s * dnfE lam s * Δ s - deriv Δ s * dnfE lam s := by
      have hD : deriv (Z (n + 1)) s = deriv off s + deriv Δ s := by
        rw [hsplit]
        exact deriv_add (hoffs.differentiable (by simp) s) (hΔs.differentiable (by simp) s)
      rw [hZ', lzQ_sub_update, hD, hsplit]
      simp only [add_sub_cancel_left]
    -- the derivative of the diagonal part
    have hl : ContDiff ℝ ∞ (fun t ↦ Complex.exp (I * (lam p t : ℂ))) :=
      Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hlam p)))
    have hQ's : ContDiff ℝ ∞ (lzQ lam O Z' (n + 2)) := by
      refine contDiff_lzQ hlam hO fun k hk ↦ ?_
      by_cases hkn : k = n + 1
      · subst hkn; rw [hZ', Function.update_self]; exact hoffs
      · rw [hZ', Function.update_of_ne hkn]; exact hZs k
    have hint := ((hl.mul ((dnf_contDiff_iff_entry.mp hQ's) p p)).continuous.integral_hasStrictDerivAt
      0 s).hasDerivAt
    have hΔpp : deriv Δ s p p = Complex.exp (I * (lam p s : ℂ)) * lzQ lam O Z' (n + 2) s p p := by
      refine (hasDerivAt_entry (hΔs.differentiable (by simp) s) p p).unique ?_
      have e : (fun r ↦ Δ r p p) = fun r ↦ ∫ t in (0 : ℝ)..r,
          Complex.exp (I * (lam p t : ℂ)) * lzQ lam O Z' (n + 2) t p p := by
        funext r; simp [hΔdef, lzDiag, hZ', hoffdef]
      rw [e]; exact hint
    -- evaluate the `p p` entries of the two products
    have h1 : (O 1 s * dnfE lam s * Δ s) p p = 0 := by
      simp [hΔdef, lzDiag, dnfE, Matrix.mul_apply, diagonal_apply, hO1]
    have h2 : (deriv Δ s * dnfE lam s) p p = deriv Δ s p p * Complex.exp (-I * (lam p s : ℂ)) := by
      simp [dnfE, Matrix.mul_diagonal]
    have hpp' := congrFun (congrFun hdiff p) p
    rw [Matrix.sub_apply, Matrix.sub_apply, h1, h2, hΔpp] at hpp'
    have he : Complex.exp (I * (lam p s : ℂ)) * Complex.exp (-I * (lam p s : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    linear_combination hpp' - lzQ lam O Z' (n + 2) s p p * he

/-- **The discrete linear recursion solves the clock identity of every order**:
`Q_m + E Z_m − Z_m E = 0` for every `m ≥ 1`. -/
theorem linClockAmp_identity {lam : Fin d → ℝ → ℝ} (hlam : ∀ p, ContDiff ℝ ∞ (lam p)) {O : ℕ → ℝ → 𝕄}
    (hO : ∀ n, ContDiff ℝ ∞ (O n)) (hO1 : ∀ s p, O 1 s p p = 0)
    (hNA : ∀ s, ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1) {m : ℕ} (hm : 1 ≤ m) (s : ℝ) :
    lzQ lam O (linClockAmp lam O) m s + dnfE lam s * linClockAmp lam O m s -
      linClockAmp lam O m s * dnfE lam s = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  set Q := lzQ lam O (linClockAmp lam O) (n + 1) s with hQ
  have hsolve := dnfStep_solves lam Q s (hNA s)
  have hD : dnfStepD lam Q s = 0 := by
    ext p q
    simp only [dnfStepD, diagonal_apply, Matrix.zero_apply]
    split_ifs with h
    · subst h; rw [hQ, lzQ_linClockAmp_diag hlam hO hO1 hNA n s p, mul_zero]
    · rfl
  rw [hD, Matrix.mul_zero, sub_zero] at hsolve
  have hZ : linClockAmp lam O (n + 1) s = dnfStepY lam Q s + lzDiag lam O (linClockAmp lam O) (n + 1) s := by
    rw [linClockAmp_succ]; rfl
  have hc : dnfE lam s * lzDiag lam O (linClockAmp lam O) (n + 1) s =
      lzDiag lam O (linClockAmp lam O) (n + 1) s * dnfE lam s := by
    simp only [dnfE, lzDiag, diagonal_mul_diagonal, mul_comm]
  rw [hZ, Matrix.mul_add, Matrix.add_mul, hc]
  rw [← hsolve]; abel

/-- The diagonal of every correction vanishes at `s = 0`. -/
theorem linClockAmp_diag_zero (lam : Fin d → ℝ → ℝ) (O : ℕ → ℝ → 𝕄) (n : ℕ) (p : Fin d) :
    linClockAmp lam O (n + 1) 0 p p = 0 := by
  rw [linClockAmp_succ]
  simp [lzNext, lzOff, lzDiag, dnfStepY]

/-- `D ≡ 1` as a sequence of coefficients. -/
def dnfDelta : ℕ → ℝ → 𝕄 := fun l _ ↦ if l = 0 then 1 else 0

theorem dnfQ_delta (lam : Fin d → ℝ → ℝ) (O Z : ℕ → ℝ → 𝕄) {m : ℕ} (hm : 1 ≤ m) (s : ℝ) :
    dnfQ lam O Z dnfDelta m s = lzQ lam O Z m s := by
  simp only [dnfQ, lzQ]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.sum_eq_single 0]
  · have hk' := Finset.mem_range.mp hk
    simp [dnfTerm, dnfDelta, show k ≤ m by omega]
  · intro l _ hl; simp [dnfTerm, dnfDelta, hl]
  · intro h; simp at h; omega

/-- **The clock identity of every order in the discrete-normal-form language** (`D ≡ 1`):
`Σ_{k≤m} O_{m−k} E Z_k = Σ_{j+k=m} (1/j!) Z_k^{(j)} E`. -/
theorem linClockAmp_dnf_identity {lam : Fin d → ℝ → ℝ} (hlam : ∀ p, ContDiff ℝ ∞ (lam p)) {O : ℕ → ℝ → 𝕄}
    (hO : ∀ n, ContDiff ℝ ∞ (O n)) (hO0 : O 0 = fun _ ↦ 1) (hO1 : ∀ s p, O 1 s p p = 0)
    (hNA : ∀ s, ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1) {m : ℕ} (hm : 1 ≤ m) (s : ℝ) :
    dnfLhs lam O (linClockAmp lam O) m s = dnfRhs lam (linClockAmp lam O) dnfDelta m s := by
  rw [← sub_eq_zero, dnfLhs_sub_dnfRhs lam hO0 (linClockAmp_zero lam O) (by funext; simp [dnfDelta]) hm,
    dnfQ_delta lam O _ hm, show dnfDelta m s = (0 : 𝕄) by simp [dnfDelta]; omega, Matrix.mul_zero, sub_zero]
  exact linClockAmp_identity hlam hO hO1 hNA hm s

end RoundedClocksExt
