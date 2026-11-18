/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersLinearAmpPhase
public import RoundedClocksExt.AllOrdersLinearClockFlat
public import RoundedClocksExt.AllOrdersDriftGauge

/-!
# Target G3: the drift numbers from the two linear amplitude recursions (normalform.tex thm:linamp)

In a parallel eigenframe `A` flat at both ends, the rounded clock and the true evolution are both diagonal in the end
frames up to `O(T^{-K})`:

* the clock, through the linear clock amplitudes `Z_l` (`linClock_spectral`), the half steps at the ends and the
  eigenvalue trapezoid rule: `V ≈ A(1) diag(z_p e^{−iT∫λ_p}) A(0)†`, `z_p = 1 + Σ_l T^{−l}(Z_l)_pp(1)`;
* the clock, through the continuous normal form (`nf_clock_fixed_flat_two`, `nf_evolution_explicit`):
  `V ≈ A(1) diag(e^{−iT(∫λ_p + Σ_n T^{−n}G_{n,p})} e^{−iΣ_n T^{1−n}ω_p^{(n)}}) A(0)†`.

Taking logarithms (`amp_phase_coeff`, the explicit `logCoef`) gives `G_{n,p} + ω_p^{(n)} = i[ε^{n−1}] log z_p`; the
evolution half (`linAmp_phase_eq`) gives `G_{n,p} = i[ε^{n−1}] log w_p`. Hence

* `linDrift_eq`: `ω_p^{(n)} = i [ε^{n−1}](log z_p − log w_p)` for `2 ≤ n ≤ K + 1`,

with `z_p`, `w_p` the diagonal values at `s = 1` of the two LINEAR recursions (division by `e^{−iλ_p} − e^{−iλ_q}`,
resp. by `λ_p − λ_q`, on the transitions; one integral from `0` on the diagonal).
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

/-- **Phases from an amplitude.** If `1 + Σ_{1≤l≤K+1} N^{−l} w_l` is within `C N^{−(K+1)}` of
`exp(−iΣ_{j≤K} N^{−j} G_{j+1})` for all large `N`, then `G_{j+1} = i [ε^j] log(1 + Σ ε^l w_l)` for `1 ≤ j ≤ K`. -/
theorem amp_phase_coeff (w G : ℕ → ℂ) (K : ℕ) (C : ℝ) (N₁ : ℕ)
    (hent : ∀ N : ℕ, N₁ ≤ N → 1 ≤ N →
      ‖(1 + ∑ l ∈ Finset.Ico 1 (K + 1 + 1), (((1 / (N : ℝ) : ℝ) : ℂ)) ^ l * w l) -
        Complex.exp (-I * ∑ j ∈ Finset.range (K + 1), G (j + 1) * ((((N : ℝ))⁻¹ ^ j : ℝ) : ℂ))‖ ≤
        C / (N : ℝ) ^ (K + 1)) :
    ∀ j, 1 ≤ j → j ≤ K → G (j + 1) = I * logCoef w (K + 1) j := by
  -- the logarithm and the comparison of coefficients
  intro j hj1 hjK
  have hCM : 0 ≤ C := by
    have hm : (0 : ℝ) < ((max N₁ 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le one_pos (le_max_right _ _)
    have h := (norm_nonneg _).trans (hent (max N₁ 1) (le_max_left _ _) (le_max_right _ _))
    by_contra hC
    have := div_neg_of_neg_of_pos (not_le.mp hC) (pow_pos hm (K + 1))
    linarith
  set Lc : ℕ → ℂ := fun m ↦ logCoef w (K + 1) m with hLc
  set S : ℝ := ∑ l ∈ Finset.Ico 1 (K + 1 + 1), ‖w l‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set c6 : ℝ := 2 * S ^ (K + 1 + 1) + ∑ x ∈ logIdx (K + 1), ‖logTerm w x‖ with hc6
  have hc6n : 0 ≤ c6 :=
    add_nonneg (mul_nonneg zero_le_two (pow_nonneg hS0 _)) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  set c7 : ℝ := ‖Lc (K + 1)‖ + c6 with hc7
  have hc7n : 0 ≤ c7 := add_nonneg (norm_nonneg _) hc6n
  set gG : ℝ := ∑ i ∈ Finset.range (K + 1), ‖G (i + 1)‖ with hgG
  set eG : ℝ := Real.exp gG with heG
  have heG0 : 0 ≤ eG := (Real.exp_pos _).le
  set Cf : ℝ := eG * (C) + (1 + eG * (C)) * (2 * c7) with hCf
  set N₀ : ℕ := max (⌈2 * (S + c7)⌉₊ + 1) N₁ with hN₀
  have key : ∀ N : ℕ, N₀ ≤ N → ‖Complex.exp (I * ∑ i ∈ Finset.range (K + 1),
      (-I * Lc i + G (i + 1)) * ((((N : ℝ)⁻¹) ^ i : ℝ) : ℂ)) - 1‖ ≤ Cf * ((N : ℝ)⁻¹) ^ (K + 1) := by
    intro N hN
    have hN1 : 1 ≤ N := by have := le_of_max_le_left hN; omega
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hE := hent N (le_of_max_le_right hN) hN1
    set ε : ℝ := 1 / (N : ℝ) with hε
    have hε0 : 0 ≤ ε := by positivity
    have hε1 : ε ≤ 1 := by rw [hε, div_le_one hNpos]; exact_mod_cast hN1
    have hεc : ε * (S + c7) ≤ 1 / 2 := by
      have hc := Nat.le_ceil (2 * (S + c7))
      have hN' : (⌈2 * (S + c7)⌉₊ : ℝ) + 1 ≤ N := by exact_mod_cast le_of_max_le_left hN
      rw [hε, div_mul_eq_mul_div, one_mul, div_le_iff₀ hNpos]
      linarith
    have hεS : ε * S ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_left (by linarith) hε0) hεc
    have hεc7 : ε * c7 ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_left (by linarith) hε0) hεc
    have hεK : ε ^ (K + 1) ≤ ε := pow_le_of_le_one hε0 hε1 (by omega)
    have hεK1 : ε ^ (K + 1) ≤ 1 := hεK.trans hε1
    set x : ℂ := ∑ l ∈ Finset.Ico 1 (K + 1 + 1), (ε : ℂ) ^ l * w l with hx
    have hxn : ‖x‖ ≤ 1 / 2 := (norm_sum_Ico_pow_le _ _ hε0 hε1).trans hεS
    have hne : 1 + x ≠ 0 := by
      intro h
      have hx1 : x = -1 := by linear_combination h
      rw [hx1, norm_neg, norm_one] at hxn
      norm_num at hxn
    have hlog := norm_log_sub_logCoef_le w (K + 1) hε0 hε1 hεS
    set ν : ℂ := ∑ i ∈ Finset.range (K + 1), G (i + 1) * ((((N : ℝ))⁻¹ ^ i : ℝ) : ℂ) with hν
    set Q0 : ℂ := ∑ m ∈ Finset.range (K + 1), (ε : ℂ) ^ m * Lc m with hQ0
    have hsplit : ∑ m ∈ Finset.range (K + 1 + 1), (ε : ℂ) ^ m * logCoef w (K + 1) m =
        Q0 + (ε : ℂ) ^ (K + 1) * Lc (K + 1) := Finset.sum_range_succ _ _
    set r : ℂ := log (1 + x) - (Q0 + (ε : ℂ) ^ (K + 1) * Lc (K + 1)) with hr
    have hrn : ‖r‖ ≤ ε ^ (K + 1 + 1) * c6 := by
      rw [hr, ← hsplit]; exact hlog
    set δ : ℂ := (ε : ℂ) ^ (K + 1) * Lc (K + 1) + r with hδ
    have hδn : ‖δ‖ ≤ ε ^ (K + 1) * c7 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε0, hc7, mul_add]
      refine add_le_add le_rfl (hrn.trans ?_)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hε0 hε1 (by omega)) hc6n
    have hδ1 : ‖δ‖ ≤ 1 := hδn.trans ((mul_le_mul_of_nonneg_right hεK hc7n).trans (by linarith))
    set Q : ℂ := Q0 + I * ν with hQ
    have hQδ : Complex.exp (Q + δ) = (1 + x) * Complex.exp (I * ν) := by
      have e : Q + δ = log (1 + x) + I * ν := by rw [hQ, hδ, hr]; ring
      rw [e, Complex.exp_add, Complex.exp_log hne]
    have hexpν : ‖Complex.exp (I * ν)‖ ≤ eG := by
      refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_mul, Complex.norm_I, one_mul, hν]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hN1)))
    have hEe : ‖(1 + x) - Complex.exp (-I * ν)‖ ≤ (C) * ε ^ (K + 1) := by
      have e : (C) * ε ^ (K + 1) = (C) / (N : ℝ) ^ (K + 1) := by
        rw [hε, div_pow, one_pow, mul_one_div]
      rw [e]; exact hE
    have h1 : ‖Complex.exp (Q + δ) - 1‖ ≤ eG * ((C) * ε ^ (K + 1)) := by
      have hinv : Complex.exp (I * ν) * Complex.exp (-I * ν) = 1 := by
        rw [← Complex.exp_add]; simp
      have e : Complex.exp (Q + δ) - 1 = Complex.exp (I * ν) * ((1 + x) - Complex.exp (-I * ν)) := by
        rw [hQδ, mul_sub, hinv]; ring
      rw [e, norm_mul]
      exact mul_le_mul hexpν hEe (norm_nonneg _) heG0
    have h2 : ‖Complex.exp (-δ) - 1‖ ≤ 2 * ‖δ‖ := by
      have := Complex.norm_exp_sub_one_le (x := -δ) (by rwa [norm_neg])
      rwa [norm_neg] at this
    have hexpQδ : ‖Complex.exp (Q + δ)‖ ≤ 1 + eG * (C) := by
      have e : Complex.exp (Q + δ) = (Complex.exp (Q + δ) - 1) + 1 := by ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, add_comm]
      refine add_le_add le_rfl (h1.trans ?_)
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hCM hεK1) heG0
    have hfin : ‖Complex.exp Q - 1‖ ≤ Cf * ε ^ (K + 1) := by
      have hm : Complex.exp (Q + δ) * Complex.exp (-δ) = Complex.exp Q := by
        rw [← Complex.exp_add]; ring_nf
      have e : Complex.exp Q - 1 =
          (Complex.exp (Q + δ) - 1) + Complex.exp (Q + δ) * (Complex.exp (-δ) - 1) := by
        linear_combination (-1 : ℂ) * hm
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have h3 : ‖Complex.exp (Q + δ)‖ * ‖Complex.exp (-δ) - 1‖ ≤ (1 + eG * (C)) * (2 * (ε ^ (K + 1) * c7)) :=
        mul_le_mul hexpQδ (h2.trans (by linarith)) (norm_nonneg _) (by positivity)
      calc _ ≤ eG * ((C) * ε ^ (K + 1)) + (1 + eG * (C)) * (2 * (ε ^ (K + 1) * c7)) := add_le_add h1 h3
        _ = Cf * ε ^ (K + 1) := by rw [hCf]; ring
    have hQe : Q = I * ∑ i ∈ Finset.range (K + 1), (-I * Lc i + G (i + 1)) * ((((N : ℝ)⁻¹) ^ i : ℝ) : ℂ) := by
      rw [hQ, hQ0, hν, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hε, one_div]
      push_cast
      linear_combination (Lc i * ((N : ℂ))⁻¹ ^ i) * Complex.I_mul_I
    rw [hQe, hε, one_div] at hfin
    exact hfin
  obtain ⟨-, hz⟩ := phase_coeff_unique_complex (n := K) (fun i ↦ -I * Lc i + G (i + 1)) Cf N₀ key
  have hzj := hz j hj1 (by omega)
  exact (by linear_combination hzj : G (j + 1) = I * Lc j)

/-- **The rounded clock in the end frames, through the linear clock amplitudes.** Hypotheses of
`linClock_spectral` and `A Λ A† = H` on `[0,1]`. Then `‖V_N − A(1) diag(e^{−iλ_p(1)/2} z_p ∏_k e^{−iλ_p(k/N)}
e^{iλ_p(0)/2}) A(0)†‖ ≤ C N^{−K}`, `z_p = 1 + Σ_{1≤l≤K} N^{−l} (Z_l)_pp(1)`. -/
theorem linClock_roundedClock {lam : Fin d → ℝ → ℝ} (hlam : ∀ p, ContDiff ℝ ∞ (lam p)) {A H : ℝ → 𝕄}
    (hAu : ∀ s, (A s)ᴴ * A s = 1) (hA : ContDiff ℝ ∞ A) (hpar : ∀ s p, dnfOverlap A 1 s p p = 0)
    (hNA : ∀ s, ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1)
    (hflat0 : FlatAt univ (deriv A) 0) (hflat1 : FlatAt univ (deriv A) 1)
    (hAH : ∀ s ∈ Icc (0 : ℝ) 1, A s * diagonal (fun p ↦ (lam p s : ℂ)) * (A s)ᴴ = H s) (K : ℕ) :
    ∃ C : ℝ, ∀ N : ℕ, 0 < N →
      ‖roundedClock H N - A 1 * diagonal (fun p ↦
          Complex.exp (-I * (((1 / 2 : ℝ) * lam p 1 : ℝ) : ℂ)) *
          ((1 + ∑ l ∈ Finset.Ico 1 (K + 1),
              (((1 : ℝ) / N : ℝ) : ℂ) ^ l * linClockAmp lam (dnfOverlap A) l 1 p p) *
            ∏ k ∈ Finset.range N, Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ))) *
          Complex.exp (-I * (((-(1 / 2) : ℝ) * lam p 0 : ℝ) : ℂ))) * (A 0)ᴴ‖ ≤ C / (N : ℝ) ^ K := by
  obtain ⟨C, hC⟩ := linClock_spectral hlam hAu hA hpar hNA hflat0 hflat1 K
  refine ⟨C, fun N hN ↦ ?_⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  set Dp : Fin d → ℂ := fun p ↦ (1 + ∑ l ∈ Finset.Ico 1 (K + 1),
      (((1 : ℝ) / N : ℝ) : ℂ) ^ l * linClockAmp lam (dnfOverlap A) l 1 p p) *
    ∏ k ∈ Finset.range N, Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ)) with hDp
  set e1 : Fin d → ℂ := fun p ↦ Complex.exp (-I * (((1 / 2 : ℝ) * lam p 1 : ℝ) : ℂ)) with he1
  set e0 : Fin d → ℂ := fun p ↦ Complex.exp (-I * (((-(1 / 2) : ℝ) * lam p 0 : ℝ) : ℂ)) with he0
  set P : 𝕄 := stepProd (fun k ↦ A ((k : ℝ) / N) * dnfE lam ((k : ℝ) / N) * (A ((k : ℝ) / N))ᴴ) N with hP
  have hPu : (unitProduct H N).1 = P := by
    rw [unitProduct_eq_stepProd, hP]
    have : ∀ n ≤ N, stepProd (fun k ↦ evol (H ((k : ℝ) / N)) 1) n =
        stepProd (fun k ↦ A ((k : ℝ) / N) * dnfE lam ((k : ℝ) / N) * (A ((k : ℝ) / N))ᴴ) n := by
      intro n hn
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [stepProd, stepProd, ih (by omega)]
        congr 1
        have hmem : ((n : ℝ) / N) ∈ Icc (0 : ℝ) 1 := by
          have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
          exact ⟨by positivity, by rw [div_le_one hNpos]; exact_mod_cast (show n ≤ N by omega)⟩
        rw [← hAH _ hmem]
        exact evol_eigenframe _ (hAu _) _
    exact this N le_rfl
  have hE1 : evol (H 1) (1 / 2) = A 1 * diagonal e1 * (A 1)ᴴ := by
    rw [← hAH 1 h1, evol_eigenframe_smul _ (hAu 1)]
  have hE0 : evol (H 0) (-(1 / 2)) = A 0 * diagonal e0 * (A 0)ᴴ := by
    rw [← hAH 0 h0, evol_eigenframe_smul _ (hAu 0)]
  set E1 : 𝕄 := A 1 * diagonal e1 * (A 1)ᴴ
  set E0 : 𝕄 := A 0 * diagonal e0 * (A 0)ᴴ
  have hV : roundedClock H N = E1 * P * E0 := by
    rw [roundedClock, hPu, hE1, hE0]
  have hT : A 1 * diagonal (fun p ↦ e1 p * Dp p * e0 p) * (A 0)ᴴ =
      E1 * (A 1 * diagonal Dp * (A 0)ᴴ) * E0 := by
    simp only [E1, E0, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((A 1)ᴴ) (A 1), hAu 1, Matrix.one_mul,
      ← Matrix.mul_assoc ((A 0)ᴴ) (A 0), hAu 0, Matrix.one_mul,
      ← Matrix.mul_assoc (diagonal Dp), diagonal_mul_diagonal, ← Matrix.mul_assoc (diagonal e1),
      diagonal_mul_diagonal]
    congr 2
    funext p
    ring_nf
  have hdiff : roundedClock H N - A 1 * diagonal (fun p ↦ e1 p * Dp p * e0 p) * (A 0)ᴴ =
      E1 * (P - A 1 * diagonal Dp * (A 0)ᴴ) * E0 := by
    rw [hV, hT, Matrix.mul_sub, Matrix.sub_mul]
  have hunit : ∀ s, ‖A s‖ ≤ 1 := fun s ↦ norm_le_one_of_unitary (mul_eq_one_comm.mp (hAu s))
  have hunit' : ∀ s, ‖(A s)ᴴ‖ ≤ 1 := fun s ↦
    norm_le_one_of_unitary (by rw [conjTranspose_conjTranspose]; exact hAu s)
  have hfr : ∀ s (e : Fin d → ℂ), (∀ p, ‖e p‖ ≤ 1) → ‖A s * diagonal e * (A s)ᴴ‖ ≤ 1 := by
    intro s e he
    calc ‖A s * diagonal e * (A s)ᴴ‖ ≤ ‖A s‖ * ‖(diagonal e : 𝕄)‖ * ‖(A s)ᴴ‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * 1 * 1 := by gcongr; exacts [hunit s, norm_diagonal_le _ zero_le_one he, hunit' s]
      _ = 1 := by ring
  have hnE1 : ‖E1‖ ≤ 1 := hfr 1 e1 fun p ↦ (norm_exp_neg_I_mul_real _).le
  have hnE0 : ‖E0‖ ≤ 1 := hfr 0 e0 fun p ↦ (norm_exp_neg_I_mul_real _).le
  show ‖roundedClock H N - A 1 * diagonal (fun p ↦ e1 p * Dp p * e0 p) * (A 0)ᴴ‖ ≤ C / (N : ℝ) ^ K
  rw [hdiff]
  calc ‖E1 * (P - A 1 * diagonal Dp * (A 0)ᴴ) * E0‖ ≤ ‖E1‖ * ‖P - A 1 * diagonal Dp * (A 0)ᴴ‖ * ‖E0‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖P - A 1 * diagonal Dp * (A 0)ᴴ‖ * 1 := by gcongr
    _ = ‖P - A 1 * diagonal Dp * (A 0)ᴴ‖ := by ring
    _ ≤ C / (N : ℝ) ^ K := hC N hN

/-- **The drift numbers from the two linear amplitude recursions.** Smooth Hermitian `H` on `[0,1]`, non-aliased
(invertible cell average), flat at both ends; frame data: smooth eigenvalues `λ_p` on `ℝ`, distinct and non-aliased
(`e^{i(λ_p−λ_q)} ≠ 1`) at every `s`, a smooth unitary frame `A` on `ℝ` with `H A = A Λ` on `[0,1]`, parallel
(`(A†A')_pp = 0`) and with `A'` flat at `0` and `1`. Then for `2 ≤ n ≤ K + 1` and every `p`,
`ω_p^{(n)} = i ([ε^{n−1}] log z_p − [ε^{n−1}] log w_p)`, where `z_p = 1 + Σ_{l≤K+1} ε^l (Z_l)_pp(1)` (clock
amplitudes `linClockAmp`) and `w_p = 1 + Σ_{l≤K+1} ε^l (W_l)_pp(1)` (evolution amplitudes `linAmp`), the coefficients
of the logarithm being the explicit `logCoef`. -/
theorem linDrift_eq (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s))) (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0)
    {lam : Fin d → ℝ → ℝ} (hlam : ∀ p, ContDiff ℝ ∞ (lam p)) (hsep : ∀ s p q, p ≠ q → lam p s ≠ lam q s)
    (hNA : ∀ s, ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1)
    {A : ℝ → 𝕄} (hA : ContDiff ℝ ∞ A) (hAu : ∀ s, (A s)ᴴ * A s = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    (hpar : ∀ s p, (star (A s) * deriv A s) p p = 0)
    (hA0 : FlatAt univ (deriv A) 0) (hA1 : FlatAt univ (deriv A) 1) (K : ℕ) :
    ∀ n, 2 ≤ n → n ≤ K + 1 → ∀ p,
      nfDrift lam A (PhiOn (Icc 0 1) H) p n =
        I * (logCoef (fun l ↦ linClockAmp lam (dnfOverlap A) l 1 p p) (K + 1) (n - 1) -
          logCoef (fun l ↦ linAmp lam (fun s ↦ star (A s) * deriv A s) l 1 p p) (K + 1) (n - 1)) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hI : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hAus : ∀ s, star (A s) * A s = 1 := fun s ↦ by rw [Matrix.star_eq_conjTranspose]; exact hAu s
  have hAus' : ∀ s, A s * star (A s) = 1 := fun s ↦ mul_eq_one_comm.mp (hAus s)
  have hAH : ∀ s ∈ Icc (0 : ℝ) 1, A s * diagonal (fun p ↦ (lam p s : ℂ)) * (A s)ᴴ = H s := by
    intro s hs
    rw [← Matrix.star_eq_conjTranspose]
    calc A s * diagonal (fun p ↦ (lam p s : ℂ)) * star (A s) = H s * A s * star (A s) := by rw [hHA s hs]
      _ = H s := by rw [Matrix.mul_assoc, hAus' s, Matrix.mul_one]
  have hpar' : ∀ s p, dnfOverlap A 1 s p p = 0 := by
    intro s p
    have e : dnfOverlap A 1 s = (star (A s) * deriv A s)ᴴ := by
      simp only [dnfOverlap, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, Complex.ofReal_one, inv_one,
        one_smul]
      rw [conjTranspose_mul, Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose]
    rw [e, conjTranspose_apply, hpar s p, star_zero]
  have hflatI : ∀ s₀ ∈ Icc (0 : ℝ) 1, FlatAt univ (deriv A) s₀ →
      FlatAt (Icc 0 1) (derivWithin A (Icc 0 1)) s₀ := by
    intro s₀ hs₀ h m
    rw [← iteratedDerivWithin_succ',
      iteratedDerivWithin_eq_iteratedDeriv hI ((hA.of_le (by exact_mod_cast le_top)).contDiffAt) hs₀,
      iteratedDeriv_succ']
    have := h m
    rwa [iteratedDerivWithin_univ] at this
  have hf0 := hflatI 0 h0 hA0
  have hf1 := hflatI 1 h1 hA1
  -- the evolution half
  have hW := linAmp_phase_eq K hlam hsep hsm.continuousOn hH hA (fun s _ ↦ hAus s) (fun s _ ↦ hAus' s) hHA hpar
    hA0 hA1
  -- the continuous clock estimates and the linear clock estimate, at order K + 1
  obtain ⟨C1, hC1⟩ := nf_clock_fixed_flat_two H hH hunit hsm hflat0 hflat1 (K := K + 1) (by omega)
    (fun p ↦ (hlam p).contDiffOn) (fun s _ p q h ↦ hsep s p q h) hA.contDiffOn (fun s _ ↦ hAus s)
    (fun s _ ↦ hAus' s) hHA hf0 hf1
  obtain ⟨M, hM⟩ := nf_evolution_explicit (K := K + 1) (by omega) (fun p ↦ (hlam p).contDiffOn)
    (fun s _ p q h ↦ hsep s p q h) hsm.continuousOn hH hA.contDiffOn (fun s _ ↦ hAus s) (fun s _ ↦ hAus' s)
    hHA hf0 hf1
  obtain ⟨C2, hC2⟩ := linClock_roundedClock hlam hAu hA hpar' hNA hA0 hA1 hAH (K + 1)
  -- the eigenvalue sums at flat ends
  set F : ℝ → 𝕄 := fun s ↦ A s * diagonal (fun p ↦ (lam p s : ℂ)) * (A s)ᴴ with hFdef
  have hFH : EqOn F H (Icc 0 1) := fun s hs ↦ hAH s hs
  have hF : ContDiff ℝ ∞ F := by
    simp only [hFdef]
    refine (hA.mul ?_).mul (contDiff_star_mat hA)
    rw [dnf_contDiff_iff_entry]
    intro j l
    simp only [diagonal_apply]
    by_cases h : j = l
    · subst h; simp only [if_true]; exact Complex.ofRealCLM.contDiff.comp (hlam j)
    · simp only [if_neg h]; exact contDiff_const
  have hFflat : ∀ s₀ ∈ ({0, 1} : Set ℝ), ∀ j, 1 ≤ j → iteratedDeriv j F s₀ = 0 := by
    intro s₀ hs₀ j hj
    have hs : s₀ ∈ Icc (0 : ℝ) 1 := by
      rcases hs₀ with rfl | rfl
      · exact h0
      · exact h1
    rw [← iteratedDerivWithin_eq_iteratedDeriv hI ((hF.of_le (by exact_mod_cast le_top)).contDiffAt) hs,
      iteratedDerivWithin_congr hFH hs]
    rcases hs₀ with rfl | rfl
    · exact hflat0 j hj
    · exact hflat1 j hj
  choose Ctr hCtr using fun p ↦ eigenvalue_trapezoid hlam hA hAu (hFflat 0 (by simp)) (hFflat 1 (by simp)) p (K + 1)
  -- evolutions exist
  have hUex : ∀ T : ℕ, ∃ U : ℝ → 𝕄, IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • H s) U 0 1 := by
    intro T
    obtain ⟨Y, hY⟩ := exists_evolution_corrGen H hH hunit hsm 0 T
    exact ⟨Y, by simpa [corrGen] using hY⟩
  choose Uf hUf using hUex
  -- notation
  set G : ℕ → Fin d → ℂ := fun n p ↦ ∫ s in (0 : ℝ)..1, nfRes lam (frameL A (fun _ _ ↦ 0)) n s p p with hG
  set om : ℕ → Fin d → ℂ := fun n p ↦ nfDrift lam A (PhiOn (Icc 0 1) H) p n with hom
  set z : ℕ → Fin d → ℂ := fun l p ↦ linClockAmp lam (dnfOverlap A) l 1 p p with hz
  set a : ℕ → Fin d → ℂ := fun j p ↦ -G (j + 1) p - (if j = 0 then 0 else om (j + 1) p) with ha
  set Lr : Fin d → ℝ := fun p ↦ ∫ x in (0 : ℝ)..1, lam p x with hLr
  have hLlam : ∀ p, (∫ s in (0 : ℝ)..1, ((lam p s : ℝ) : ℂ)) = ((Lr p : ℝ) : ℂ) := fun p ↦
    intervalIntegral.integral_ofReal
  have hX : (A 1)ᴴ * A 1 = 1 := hAu 1
  have hY : star (A 0) * (star (A 0))ᴴ = 1 := by
    rw [Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose]; exact hAu 0
  have hnA : ∀ s, ‖A s‖ ≤ 1 := fun s ↦ norm_le_one_of_unitary (mul_eq_one_comm.mp (hAu s))
  have hnA' : ∀ s, ‖star (A s)‖ ≤ 1 := fun s ↦
    norm_le_one_of_unitary (by rw [Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose]; exact hAu s)
  -- a bound for exponentials of polynomials in `1/N`
  have hexpb : ∀ (N : ℕ), 1 ≤ N → ∀ (c : ℂ) (S : Finset ℕ) (f : ℕ → ℂ) (e : ℕ → ℕ),
      ‖Complex.exp (c * ∑ n ∈ S, ((((N : ℝ))⁻¹ ^ e n : ℝ) : ℂ) * f n)‖ ≤
        Real.exp (‖c‖ * ∑ n ∈ S, ‖f n‖) := by
    intro N hN c S f e
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)) (norm_nonneg _)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hN)))
  set eOm : ℝ := ∑ q, Real.exp (‖-I‖ * ∑ n ∈ Finset.Ioc 1 (K + 1), ‖om n q‖) with heOm
  have heOm0 : 0 ≤ eOm := Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  -- the matrix estimate: both clock expansions agree in the end frames
  have hmat : ∀ N : ℕ, 2 ≤ N → ∀ p,
      ‖Complex.exp (-I * (((1 / 2 : ℝ) * lam p 1 : ℝ) : ℂ)) *
          ((1 + ∑ l ∈ Finset.Ico 1 (K + 1 + 1), (((1 : ℝ) / N : ℝ) : ℂ) ^ l * z l p) *
            ∏ k ∈ Finset.range N, Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ))) *
          Complex.exp (-I * (((-(1 / 2) : ℝ) * lam p 0 : ℝ) : ℂ)) -
        Complex.exp (-I * (((N : ℝ) : ℝ) : ℂ) * ((∫ s in (0 : ℝ)..1, ((lam p s : ℝ) : ℂ)) +
            ∑ n ∈ Finset.Ioc 0 (K + 1), ((((N : ℝ))⁻¹ ^ n : ℝ) : ℂ) * G n p)) *
          Complex.exp (-I * ∑ n ∈ Finset.Ioc 1 (K + 1), ((((N : ℝ))⁻¹ ^ (n - 1) : ℝ) : ℂ) * om n p)‖ ≤
        (C1 + C2 + M * eOm) / (N : ℝ) ^ (K + 1) := by
    intro N hN p
    have hN1 : 1 ≤ N := by omega
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    set Xv : Fin d → ℂ := fun q ↦ Complex.exp (-I * (((1 / 2 : ℝ) * lam q 1 : ℝ) : ℂ)) *
          ((1 + ∑ l ∈ Finset.Ico 1 (K + 1 + 1), (((1 : ℝ) / N : ℝ) : ℂ) ^ l * z l q) *
            ∏ k ∈ Finset.range N, Complex.exp (-I * (lam q ((k : ℝ) / N) : ℂ))) *
          Complex.exp (-I * (((-(1 / 2) : ℝ) * lam q 0 : ℝ) : ℂ)) with hXv
    set Dev : Fin d → ℂ := fun q ↦ Complex.exp (-I * (((N : ℝ) : ℝ) : ℂ) * ((∫ s in (0 : ℝ)..1, ((lam q s : ℝ) : ℂ)) +
            ∑ n ∈ Finset.Ioc 0 (K + 1), ((((N : ℝ))⁻¹ ^ n : ℝ) : ℂ) * G n q)) with hDev
    set Omv : Fin d → ℂ := fun q ↦
      Complex.exp (-I * ∑ n ∈ Finset.Ioc 1 (K + 1), ((((N : ℝ))⁻¹ ^ (n - 1) : ℝ) : ℂ) * om n q) with hOmv
    set W : 𝕄 := A 0 * diagonal Omv * star (A 0) with hWdef
    have hWn : ‖W‖ ≤ eOm := by
      have hd : ‖(diagonal Omv : 𝕄)‖ ≤ eOm := norm_diagonal_le _ heOm0 fun q ↦ (hexpb N hN1 _ _ _ _).trans
        (Finset.single_le_sum (f := fun q ↦ Real.exp (‖-I‖ * ∑ n ∈ Finset.Ioc 1 (K + 1), ‖om n q‖))
          (fun q _ ↦ (Real.exp_pos _).le) (Finset.mem_univ q))
      calc ‖W‖ ≤ ‖A 0‖ * ‖(diagonal Omv : 𝕄)‖ * ‖star (A 0)‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 1 * eOm * 1 := by gcongr; exacts [hnA 0, hnA' 0]
        _ = eOm := by ring
    obtain ⟨Y, hYe⟩ := exists_evolution_corrGen H hH hunit hsm (K + 1) N
    have e1 := hC1 N hN Y (Uf N) hYe (hUf N)
    have e2 := hC2 N (by omega)
    have e3 := hM (N : ℝ) (by exact_mod_cast hN1) (Uf N) (hUf N)
    rw [← Matrix.star_eq_conjTranspose] at e2
    have hWD : A 1 * diagonal Dev * star (A 0) * W = A 1 * diagonal (fun q ↦ Dev q * Omv q) * star (A 0) := by
      simp only [hWdef, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star (A 0)) (A 0), hAus 0, Matrix.one_mul, ← Matrix.mul_assoc (diagonal Dev),
        diagonal_mul_diagonal]
    have hsplit : A 1 * diagonal (fun q ↦ Xv q - Dev q * Omv q) * star (A 0) =
        (roundedClock H N - Uf N 1 * W) - (roundedClock H N - A 1 * diagonal Xv * star (A 0)) +
          (Uf N 1 - A 1 * diagonal Dev * star (A 0)) * W := by
      have hd : (diagonal (fun q ↦ Xv q - Dev q * Omv q) : 𝕄) = diagonal Xv - diagonal (fun q ↦ Dev q * Omv q) := by
        rw [diagonal_sub]
      rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, hWD]
      abel
    have hb := (norm_le_norm_diagonal (fun q ↦ Xv q - Dev q * Omv q) p).trans (norm_diag_le_of_frames hX hY _)
    rw [hsplit] at hb
    refine hb.trans ?_
    have e3' : ‖(Uf N 1 - A 1 * diagonal Dev * star (A 0)) * W‖ ≤ M / (N : ℝ) ^ (K + 1) * eOm :=
      (norm_mul_le _ _).trans (mul_le_mul e3 hWn (norm_nonneg _) ((norm_nonneg _).trans e3))
    calc _ ≤ ‖roundedClock H N - Uf N 1 * W‖ + ‖roundedClock H N - A 1 * diagonal Xv * star (A 0)‖ +
          ‖(Uf N 1 - A 1 * diagonal Dev * star (A 0)) * W‖ :=
          (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ C1 / (N : ℝ) ^ (K + 1) + C2 / (N : ℝ) ^ (K + 1) + M / (N : ℝ) ^ (K + 1) * eOm :=
          add_le_add (add_le_add e1 e2) e3'
      _ = (C1 + C2 + M * eOm) / (N : ℝ) ^ (K + 1) := by ring
  -- per index: the clock amplitude against the exponential of the phases
  intro n hn2 hnK p
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  set eA : ℝ := Real.exp (‖I‖ * ∑ i ∈ Finset.range (K + 1), ‖a i p‖) with heA
  set G' : ℕ → ℂ := fun m ↦ -a (m - 1) p with hG'
  have hent : ∀ N : ℕ, 2 ≤ N → 1 ≤ N →
      ‖(1 + ∑ l ∈ Finset.Ico 1 (K + 1 + 1), (((1 / (N : ℝ) : ℝ) : ℂ)) ^ l * z l p) -
        Complex.exp (-I * ∑ i ∈ Finset.range (K + 1), G' (i + 1) * ((((N : ℝ))⁻¹ ^ i : ℝ) : ℂ))‖ ≤
        (C1 + C2 + M * eOm + Ctr p * eA) / (N : ℝ) ^ (K + 1) := by
    intro N hN hN1
    have hNpos : 0 < N := by omega
    have hm := hmat N hN p
    set zt : ℂ := 1 + ∑ l ∈ Finset.Ico 1 (K + 1 + 1), (((1 / (N : ℝ) : ℝ) : ℂ)) ^ l * z l p with hzt
    set Xa : ℂ := Complex.exp (I * ∑ i ∈ Finset.range (K + 1), a i p * ((((N : ℝ))⁻¹ ^ i : ℝ) : ℂ)) with hXa
    set Pp : ℝ := ∑ k ∈ Finset.range N, lam p ((k : ℝ) / N) + (lam p 1 - lam p 0) / 2 with hPp
    have hG'e : Complex.exp (-I * ∑ i ∈ Finset.range (K + 1), G' (i + 1) * ((((N : ℝ))⁻¹ ^ i : ℝ) : ℂ)) = Xa := by
      rw [hXa]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [hG', Nat.add_sub_cancel]
      ring
    have hXv : Complex.exp (-I * (((1 / 2 : ℝ) * lam p 1 : ℝ) : ℂ)) *
          (zt * ∏ k ∈ Finset.range N, Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ))) *
          Complex.exp (-I * (((-(1 / 2) : ℝ) * lam p 0 : ℝ) : ℂ)) = Complex.exp (-I * (Pp : ℂ)) * zt := by
      rw [← Complex.exp_sum]
      rw [show ∀ x y w : ℂ, Complex.exp x * (zt * Complex.exp y) * Complex.exp w = Complex.exp (x + y + w) * zt by
        intro x y w; rw [Complex.exp_add, Complex.exp_add]; ring]
      congr 2
      simp only [hPp]
      push_cast
      rw [← Finset.mul_sum]
      ring
    have hDO : Complex.exp (-I * (((N : ℝ) : ℝ) : ℂ) * ((∫ s in (0 : ℝ)..1, ((lam p s : ℝ) : ℂ)) +
            ∑ n ∈ Finset.Ioc 0 (K + 1), ((((N : ℝ))⁻¹ ^ n : ℝ) : ℂ) * G n p)) *
          Complex.exp (-I * ∑ n ∈ Finset.Ioc 1 (K + 1), ((((N : ℝ))⁻¹ ^ (n - 1) : ℝ) : ℂ) * om n p) =
        Complex.exp (-I * ((N : ℝ) : ℂ) * ∫ s in (0 : ℝ)..1, ((lam p s : ℝ) : ℂ)) * Xa := by
      rw [cont_phase_eq hNpos _ (fun n ↦ G n p) (fun n ↦ om n p) K]
    have hEL : Complex.exp (-I * ((N : ℝ) : ℂ) * ∫ s in (0 : ℝ)..1, ((lam p s : ℝ) : ℂ)) =
        Complex.exp (-I * (((N : ℝ) * Lr p : ℝ) : ℂ)) := by
      rw [hLlam p]; congr 1; push_cast; ring
    rw [hXv, hDO, hEL] at hm
    have htr := hCtr p N hNpos
    have hcast : ∑ k ∈ Finset.range N, ((lam p ((k : ℝ) / N) : ℝ) : ℂ) + ((lam p 1 : ℂ) - lam p 0) / 2 -
        (N : ℂ) * ∫ x in (0 : ℝ)..1, ((lam p x : ℝ) : ℂ) = ((Pp - (N : ℝ) * Lr p : ℝ) : ℂ) := by
      rw [hLlam p]; simp only [hPp]; push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs] at htr
    have hdiffe : ‖Complex.exp (-I * (((N : ℝ) * Lr p : ℝ) : ℂ)) - Complex.exp (-I * (Pp : ℂ))‖ ≤
        Ctr p / (N : ℝ) ^ (K + 1) :=
      (norm_exp_neg_I_sub_le _ _).trans (by rw [abs_sub_comm]; exact htr)
    have hXan : ‖Xa‖ ≤ eA := by
      refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)) (norm_nonneg _)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hN1)))
    set u : ℂ := Complex.exp (-I * (Pp : ℂ)) with hu
    set u' : ℂ := Complex.exp (I * (Pp : ℂ)) with hu'
    set e : ℂ := Complex.exp (-I * (((N : ℝ) * Lr p : ℝ) : ℂ)) with he
    have huu : u' * u = 1 := by
      rw [hu, hu', ← Complex.exp_add, show I * (Pp : ℂ) + -I * (Pp : ℂ) = 0 by ring, Complex.exp_zero]
    have hu'1 : ‖u'‖ = 1 := Complex.norm_exp_I_mul_ofReal _
    have hid : zt - Xa = u' * (u * zt - e * Xa) + u' * (e - u) * Xa := by
      linear_combination (Xa - zt) * huu
    rw [hG'e, hid]
    calc ‖u' * (u * zt - e * Xa) + u' * (e - u) * Xa‖ ≤ ‖u' * (u * zt - e * Xa)‖ + ‖u' * (e - u) * Xa‖ :=
          norm_add_le _ _
      _ = ‖u * zt - e * Xa‖ + ‖e - u‖ * ‖Xa‖ := by rw [norm_mul, norm_mul, norm_mul, hu'1, one_mul, one_mul]
      _ ≤ (C1 + C2 + M * eOm) / (N : ℝ) ^ (K + 1) + Ctr p / (N : ℝ) ^ (K + 1) * eA :=
          add_le_add hm (mul_le_mul hdiffe hXan (norm_nonneg _) ((norm_nonneg _).trans hdiffe))
      _ = (C1 + C2 + M * eOm + Ctr p * eA) / (N : ℝ) ^ (K + 1) := by ring
  have hgen := amp_phase_coeff (fun l ↦ z l p) G' K _ 2 hent j (by omega) (by omega)
  have hWj := hW j (by omega) (by omega) p
  simp only [hG', ha, Nat.add_sub_cancel, if_neg (show ¬ j = 0 by omega)] at hgen
  simp only [Nat.add_sub_cancel]
  linear_combination hgen - hWj

/-- **The drift numbers from the linear amplitudes, from `H` alone.** Smooth Hermitian `H` on `[0,1]`, non-aliased
(invertible cell average), flat at both ends, simple spectrum. There are smooth eigenvalue branches `λ_p` on `ℝ`
(equal to the ordered eigenvalues on `[0,1]`) and a smooth unitary parallel eigenframe `A` on `ℝ` with `A'` flat at
`0` and `1`, such that for `2 ≤ n ≤ K + 1` and every `p` the drift numbers of this frame are
`ω_p^{(n)} = i ([ε^{n−1}] log z_p − [ε^{n−1}] log w_p)` (`linDrift_eq`). -/
theorem linDrift_eq_of_H (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s))) (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0)
    (hsimple : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), Function.Injective (hH s hs).eigenvalues) (K : ℕ) :
    ∃ lam : Fin d → ℝ → ℝ, (∀ p, ContDiff ℝ ∞ (lam p)) ∧ (∀ s ∈ Icc (0 : ℝ) 1, ∀ p, lam p s = sortedEig H p s) ∧
    ∃ A : ℝ → 𝕄, ContDiff ℝ ∞ A ∧ (∀ s, (A s)ᴴ * A s = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ))) ∧
      (∀ s p, (star (A s) * deriv A s) p p = 0) ∧ FlatAt univ (deriv A) 0 ∧ FlatAt univ (deriv A) 1 ∧
      ∀ n, 2 ≤ n → n ≤ K + 1 → ∀ p,
        nfDrift lam A (PhiOn (Icc 0 1) H) p n =
          I * (logCoef (fun l ↦ linClockAmp lam (dnfOverlap A) l 1 p p) (K + 1) (n - 1) -
            logCoef (fun l ↦ linAmp lam (fun s ↦ star (A s) * deriv A s) l 1 p p) (K + 1) (n - 1)) := by
  have hI : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  -- non-aliasing in exponential form
  have hNAexp : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ i j, i ≠ j →
      Complex.exp (I * (((hH s hs).eigenvalues i : ℂ) - (hH s hs).eigenvalues j)) ≠ 1 := by
    intro s hs i j hij he
    have hna := (isUnit_cellAvgL_iff_nonAliased (hH s hs)).mp (hunit s hs)
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp he
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, Complex.mul_re] at him
    by_cases hk0 : k = 0
    · subst hk0
      have : (hH s hs).eigenvalues i = (hH s hs).eigenvalues j := by simp at him; linarith
      exact hij (hsimple s hs this)
    · exact hna i j k hk0 (by simp at him; linarith)
  -- the reparametrized Hamiltonian `G = H ∘ clampHalf`
  set G : ℝ → 𝕄 := fun u ↦ H (clampHalf u) with hGdef
  have hG : ∀ u ∈ Icc (0 : ℝ) 1, (G u).IsHermitian := fun u _ ↦ hH _ (clampHalf_mem u)
  obtain ⟨hGsm, hGder⟩ := contDiffOn_comp_clampHalf H hsm hflat0 hflat1
  have hc0 : clampHalf 0 = 0 := clampHalf_of_le (by norm_num)
  have hc1 : clampHalf 1 = 1 := clampHalf_of_ge (by norm_num)
  have hGflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m G (Icc 0 1) 0 = 0 := fun m hm ↦ by
    rw [hGder m 0 (left_mem_Icc.mpr zero_le_one), hc0, hflat0 m hm, smul_zero]
  have hGflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m G (Icc 0 1) 1 = 0 := fun m hm ↦ by
    rw [hGder m 1 (right_mem_Icc.mpr zero_le_one), hc1, hflat1 m hm, smul_zero]
  have hGsimple : ∀ u (hu : u ∈ Icc (0 : ℝ) 1), Function.Injective (hG u hu).eigenvalues :=
    fun u _ ↦ hsimple _ (clampHalf_mem u)
  obtain ⟨hlG, hsepG, hdiagG⟩ := exists_smooth_eigenvalues G hG hGsm hGflat0 hGflat1 hGsimple
  obtain ⟨AG, hAG, hAGu, hAGu', hHAG⟩ := exists_smooth_eigenframe hGsm hlG hsepG hdiagG
  -- the reparametrization `ψ₁ = (ψ + 1/2)/2 : ℝ → [0,1]`
  obtain ⟨ψ, hψ, hψid, hψr⟩ := exists_smooth_clamp (δ := 1 / 2) (by norm_num)
  set ψ₁ : ℝ → ℝ := fun s ↦ (ψ s + 1 / 2) / 2 with hψ₁def
  have hψ₁ : ContDiff ℝ ∞ ψ₁ := (hψ.add contDiff_const).div_const 2
  have hψ₁m : ∀ s, ψ₁ s ∈ Icc (0 : ℝ) 1 := fun s ↦ by
    obtain ⟨a, b⟩ := hψr s
    exact ⟨by simp only [hψ₁def]; linarith, by simp only [hψ₁def]; linarith⟩
  have hcψ : ∀ s ∈ Icc (0 : ℝ) 1, clampHalf (ψ₁ s) = s := fun s hs ↦ by
    rw [clampHalf_of_mem (by simp only [hψ₁def, hψid s hs]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)]
    simp only [hψ₁def, hψid s hs]
    ring
  set lam : Fin d → ℝ → ℝ := fun p s ↦ sortedEig G p (ψ₁ s) with hlamdef
  set A : ℝ → 𝕄 := fun s ↦ AG (ψ₁ s) with hAdef
  have hmaps : MapsTo ψ₁ univ (Icc 0 1) := fun s _ ↦ hψ₁m s
  have hlam : ∀ p, ContDiff ℝ ∞ (lam p) := fun p ↦
    contDiffOn_univ.mp ((hlG p).comp hψ₁.contDiffOn hmaps)
  have hA : ContDiff ℝ ∞ A := contDiffOn_univ.mp (hAG.comp hψ₁.contDiffOn hmaps)
  have hAu : ∀ s, (A s)ᴴ * A s = 1 := fun s ↦ by
    simpa [hAdef, Matrix.star_eq_conjTranspose] using hAGu (ψ₁ s) (hψ₁m s)
  have hlamH : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, lam p s = sortedEig H p s := fun s hs p ↦ by
    show sortedEig H p (clampHalf (ψ₁ s)) = sortedEig H p s
    rw [hcψ s hs]
  -- non-aliasing at every point
  have hNA' : ∀ s, ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1 := fun s p q hpq ↦ by
    have hu := hψ₁m s
    simp only [hlamdef, sortedEig_eq (hG (ψ₁ s) hu)]
    exact hNAexp _ (clampHalf_mem _) _ _ (fun h ↦ hpq ((sortPerm d).injective h))
  -- the Hamiltonian of the data
  set F : ℝ → 𝕄 := fun s ↦ A s * diagonal (fun p ↦ (lam p s : ℂ)) * (A s)ᴴ with hFdef
  have hFG : ∀ s, F s = G (ψ₁ s) := fun s ↦ by
    have h := congrArg (· * star (AG (ψ₁ s))) (hHAG (ψ₁ s) (hψ₁m s))
    simp only [mul_assoc, hAGu' (ψ₁ s) (hψ₁m s), mul_one] at h
    simp only [hFdef, hAdef, hlamdef, ← Matrix.star_eq_conjTranspose, mul_assoc]
    exact h.symm
  have hFH : EqOn F H (Icc 0 1) := fun s hs ↦ by rw [hFG s]; show H (clampHalf (ψ₁ s)) = H s; rw [hcψ s hs]
  have hF : ContDiff ℝ ∞ F := by
    simp only [hFdef]
    refine (hA.mul ?_).mul (contDiff_star_mat hA)
    rw [dnf_contDiff_iff_entry]
    intro j l
    simp only [diagonal_apply]
    by_cases h : j = l
    · subst h; simp only [if_true]; exact Complex.ofRealCLM.contDiff.comp (hlam j)
    · simp only [if_neg h]; exact contDiff_const
  have hFflat : ∀ s₀ ∈ ({0, 1} : Set ℝ), ∀ j, 1 ≤ j → iteratedDeriv j F s₀ = 0 := by
    intro s₀ hs₀ j hj
    have hs : s₀ ∈ Icc (0 : ℝ) 1 := by
      rcases hs₀ with rfl | rfl
      · exact left_mem_Icc.mpr zero_le_one
      · exact right_mem_Icc.mpr zero_le_one
    rw [← iteratedDerivWithin_eq_iteratedDeriv hI ((hF.of_le (by exact_mod_cast le_top)).contDiffAt) hs,
      iteratedDerivWithin_congr hFH hs]
    rcases hs₀ with rfl | rfl
    · exact hflat0 j hj
    · exact hflat1 j hj
  have hsep' : ∀ s p q, p ≠ q → lam p s ≠ lam q s := fun s p q hpq h ↦ by
    have hu := hψ₁m s
    simp only [hlamdef, sortedEig_eq (hG (ψ₁ s) hu)] at h
    exact hpq ((sortPerm d).injective (hGsimple _ hu h))
  obtain ⟨B, hBc, hBu, hBpar, hBA⟩ := exists_parallel_frame hA hAu
  have hBF : ∀ s, B s * diagonal (fun p ↦ (lam p s : ℂ)) * (B s)ᴴ = F s := fun s ↦ hBA s _
  have hBflat : ∀ s₀ ∈ ({0, 1} : Set ℝ), ∀ j, 1 ≤ j → iteratedDeriv j B s₀ = 0 := by
    intro s₀ hs₀
    refine frame_flat_of_parallel hlam hBc hBu hsep' hBpar ?_
    have e : (fun s ↦ B s * diagonal (fun p ↦ (lam p s : ℂ)) * (B s)ᴴ) = F := funext hBF
    rw [e]
    exact hFflat s₀ hs₀
  have hfl : ∀ s₀ ∈ ({0, 1} : Set ℝ), FlatAt univ (deriv B) s₀ := fun s₀ hs₀ m ↦ by
    rw [iteratedDerivWithin_univ, ← iteratedDeriv_succ']
    exact hBflat s₀ hs₀ (m + 1) (by omega)
  have hHB : ∀ s ∈ Icc (0 : ℝ) 1, H s * B s = B s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) := by
    intro s hs
    rw [← hFH hs, ← hBF s, Matrix.mul_assoc, hBu s, Matrix.mul_one]
  have hBpar' : ∀ s p, (star (B s) * deriv B s) p p = 0 := fun s p ↦ by
    rw [Matrix.star_eq_conjTranspose]; exact hBpar s p
  refine ⟨lam, hlam, hlamH, B, hBc, hBu, hHB, hBpar', hfl 0 (by simp), hfl 1 (by simp), ?_⟩
  exact linDrift_eq H hH hunit hsm hflat0 hflat1 hlam hsep' hNA' hBc hBu hHB hBpar' (hfl 0 (by simp))
    (hfl 1 (by simp)) K

/-- **The normal-form residuals depend only on the data on `[0,1]`.** -/
theorem nfRes_eqOn {lam lam' : Fin d → ℝ → ℝ} {L L' : ℕ → ℝ → 𝕄}
    (hlam : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, lam p s = lam' p s) (hL : ∀ k, EqOn (L k) (L' k) (Icc 0 1)) :
    ∀ n, EqOn (nfRes lam L n) (nfRes lam' L' n) (Icc 0 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hX : ∀ k < n, EqOn (nfX lam L k) (nfX lam' L' k) (Icc 0 1) := fun k hk s hs ↦ by
      simp only [nfX]
      rw [ih k hk hs]
      congr 1
      funext p
      exact hlam s hs p
    have hΓ : ∀ k < n, EqOn (nfΓ lam L k) (nfΓ lam' L' k) (Icc 0 1) := fun k hk s hs ↦ by
      simp only [nfΓ, ih k hk hs]
    cases n with
    | zero => intro s _; simp [nfRes]
    | succ n =>
      intro s hs
      rw [nfRes_succ, nfRes_succ, hL (n + 1) hs, derivWithin_congr (hX n (by omega)) (hX n (by omega) hs)]
      congr 2
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
      rw [hL (n + 1 - k) hs, hX k (by omega) hs, hΓ (n + 1 - k) (by omega) hs]

/-- **The drift numbers depend only on the eigenvalues and the frame on `[0,1]`.** -/
theorem nfDrift_eqOn {lam lam' : Fin d → ℝ → ℝ} {A A' : ℝ → 𝕄} (Φ : ℕ → ℝ → 𝕄)
    (hlam : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, lam p s = lam' p s) (hA : EqOn A A' (Icc 0 1)) (p : Fin d) (n : ℕ) :
    nfDrift lam A Φ p n = nfDrift lam' A' Φ p n := by
  have hL : ∀ (Ψ : ℕ → ℝ → 𝕄) k, EqOn (frameL A Ψ k) (frameL A' Ψ k) (Icc 0 1) := fun Ψ k s hs ↦ by
    simp only [frameL, hA hs, derivWithin_congr hA (hA hs)]
  unfold nfDrift
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le zero_le_one] at hs
  rw [nfRes_eqOn hlam (hL Φ) n hs, nfRes_eqOn hlam (hL _) n hs]

/-- **The linear formula for the drift numbers of any smooth eigenframe.** Hypotheses of `linDrift_eq_of_H`, and any
smooth unitary eigenframe `B` of `H` on `[0,1]` for the ordered eigenvalues (for example the frame of
`nf_clock_explicit`). Its drift numbers are given by the linear amplitudes of the parallel frame `A` constructed in
`linDrift_eq_of_H`: `ω_p^{(n)}[B] = i ([ε^{n−1}] log z_p − [ε^{n−1}] log w_p)` for `2 ≤ n ≤ K + 1`. -/
theorem linDrift_eq_frame (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s))) (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0)
    (hsimple : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), Function.Injective (hH s hs).eigenvalues)
    {B : ℝ → 𝕄} (hB : ContDiffOn ℝ ∞ B (Icc 0 1)) (hBu : ∀ s ∈ Icc (0 : ℝ) 1, star (B s) * B s = 1)
    (hHB : ∀ s ∈ Icc (0 : ℝ) 1, H s * B s = B s * diagonal (fun p ↦ ((sortedEig H p s : ℝ) : ℂ))) (K : ℕ) :
    ∃ lam : Fin d → ℝ → ℝ, (∀ p, ContDiff ℝ ∞ (lam p)) ∧ (∀ s ∈ Icc (0 : ℝ) 1, ∀ p, lam p s = sortedEig H p s) ∧
    ∃ A : ℝ → 𝕄, ContDiff ℝ ∞ A ∧ (∀ s, (A s)ᴴ * A s = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ))) ∧
      (∀ s p, (star (A s) * deriv A s) p p = 0) ∧ FlatAt univ (deriv A) 0 ∧ FlatAt univ (deriv A) 1 ∧
      ∀ n, 2 ≤ n → n ≤ K + 1 → ∀ p,
        nfDrift (sortedEig H) B (PhiOn (Icc 0 1) H) p n =
          I * (logCoef (fun l ↦ linClockAmp lam (dnfOverlap A) l 1 p p) (K + 1) (n - 1) -
            logCoef (fun l ↦ linAmp lam (fun s ↦ star (A s) * deriv A s) l 1 p p) (K + 1) (n - 1)) := by
  obtain ⟨lam, hlam, hlamH, A, hA, hAu, hHA, hpar, hA0, hA1, hdrift⟩ :=
    linDrift_eq_of_H H hH hunit hsm hflat0 hflat1 hsimple K
  refine ⟨lam, hlam, hlamH, A, hA, hAu, hHA, hpar, hA0, hA1, fun n hn2 hnK p ↦ ?_⟩
  rw [← hdrift n hn2 hnK p]
  obtain ⟨hlamS, hsepS, -⟩ := exists_smooth_eigenvalues H hH hsm hflat0 hflat1 hsimple
  have hBu' : ∀ s ∈ Icc (0 : ℝ) 1, B s * star (B s) = 1 := fun s hs ↦ mul_eq_one_comm.mp (hBu s hs)
  have hentry : ∀ {f : ℝ → 𝕄}, ContDiffOn ℝ ∞ f (Icc 0 1) → ∀ j l,
      ContDiffOn ℝ ∞ (fun s ↦ f s j l) (Icc 0 1) := by
    intro f hf j l
    let E := (Matrix.ofLinearEquiv ℝ : (Fin d → Fin d → ℂ) ≃ₗ[ℝ] 𝕄).toContinuousLinearEquiv
    have h := (E.symm : 𝕄 →L[ℝ] (Fin d → Fin d → ℂ)).contDiff.comp_contDiffOn hf
    exact contDiffOn_pi.mp (contDiffOn_pi.mp h j) l
  -- the phases relating the two frames
  set e : Fin d → ℝ → ℂ := fun q s ↦ (star (B s) * A s) q q with he
  have hph : ∀ s ∈ Icc (0 : ℝ) 1, ∃ g : Fin d → ℂ, (∀ q, ‖g q‖ = 1) ∧ (fun q ↦ e q s) = g ∧
      A s = B s * diagonal g := by
    intro s hs
    have hAH : A s * diagonal (fun q ↦ ((sortedEig H q s : ℝ) : ℂ)) * (A s)ᴴ = H s := by
      have hdl : (diagonal fun q ↦ ((sortedEig H q s : ℝ) : ℂ) : 𝕄) = diagonal fun q ↦ ((lam q s : ℝ) : ℂ) := by
        congr 1; funext q; rw [hlamH s hs q]
      rw [hdl, ← hHA s hs, Matrix.mul_assoc, mul_eq_one_comm.mp (hAu s), Matrix.mul_one]
    obtain ⟨g, hg, hAg⟩ := eigenframe_diag_phase (lam := fun q ↦ sortedEig H q s)
      (fun q r h ↦ by by_contra hqr; exact hsepS s hs q r hqr h) (hBu s hs) (hBu' s hs) (hAu s) (hHB s hs) hAH
    refine ⟨g, hg, ?_, hAg⟩
    funext q
    simp only [he, hAg, ← Matrix.mul_assoc, hBu s hs, Matrix.one_mul, diagonal_apply_eq]
  have hAe : EqOn (fun s ↦ B s * diagonal (e · s)) A (Icc 0 1) := fun s hs ↦ by
    obtain ⟨g, -, hge, hAg⟩ := hph s hs
    show B s * diagonal (fun q ↦ e q s) = A s
    rw [hge, hAg]
  have heu : ∀ q, ∀ s ∈ Icc (0 : ℝ) 1, star (e q s) * e q s = 1 := fun q s hs ↦ by
    obtain ⟨g, hg, hge, -⟩ := hph s hs
    have : e q s = g q := congrFun hge q
    rw [this, Complex.star_def, Complex.conj_mul', hg q]
    simp
  have heC : ∀ q, ContDiffOn ℝ ∞ (e q) (Icc 0 1) := fun q ↦
    hentry ((contDiffOn_star' hB).mul hA.contDiffOn) q q
  have hed : ∀ q, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (e q) (derivWithin (e q) (Icc 0 1) s) (Icc 0 1) s :=
    fun q s hs ↦ ((heC q).differentiableOn (by simp) s hs).hasDerivWithinAt
  have hΦ := contDiffOn_PhiOn_of_isUnit (uniqueDiffOn_Icc zero_lt_one) H hunit hsm
  have hX : ∀ m, ∀ s ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ (nfX (sortedEig H) (frameL B (PhiOn (Icc 0 1) H)) m) (Icc 0 1) s :=
    fun m s hs ↦ ((contDiffOn_nfRes hlamS (contDiffOn_frameL hB hΦ) hsepS m).2.1.differentiableOn (by simp) s hs)
  have hX0 : ∀ m, ∀ s ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ (nfX (sortedEig H) (frameL B (fun _ _ ↦ 0)) m) (Icc 0 1) s :=
    fun m s hs ↦ ((contDiffOn_nfRes hlamS (contDiffOn_frameL hB fun _ ↦ contDiffOn_const) hsepS m).2.1.differentiableOn
      (by simp) s hs)
  calc nfDrift (sortedEig H) B (PhiOn (Icc 0 1) H) p n =
      nfDrift (sortedEig H) (fun s ↦ B s * diagonal (e · s)) (PhiOn (Icc 0 1) H) p n :=
        (nfDrift_diagGauge (fun s hs ↦ hB.differentiableOn (by simp) s hs) hBu hed heu hX hX0 p n).symm
    _ = nfDrift lam A (PhiOn (Icc 0 1) H) p n :=
        nfDrift_eqOn _ (fun s hs q ↦ (hlamH s hs q).symm) hAe p n

end RoundedClocksExt
