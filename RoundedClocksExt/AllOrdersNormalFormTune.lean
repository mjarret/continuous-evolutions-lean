/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersNormalFormGauge

/-!
# Item (15d): all-order tuning, unconditionally at flat ends

normalform.tex, Corollary `cor:alltune`, from the unconditional expansion `nf_clock_fixed_flat_frame` (item 15c)
instead of the hypotheses `AllOrderExpansion` / `hNF` of `tune_phase_iff_allOrders` / `tune_phase_iff_of_normalForm`.

* `im_eq_zero_of_phase`: if `V(T) = U(T) A₀ exp(−i Σ_{n=2}^K T^{1−n} diag z^{(n)}) A₀⋆ + O(T^{-K})` with `V(T)`,
  `U(T)`, `A₀` unitary, then every `z^{(n)}_p` (`2 ≤ n ≤ K`) is real: `|exp(Im Σ T^{1−n} z^{(n)}_p)|² − 1 = O(T^{-K})`
  (`norm_sq_diag_sub_one_le`) and a polynomial in `1/T` without constant term that is `O(T^{-K})` has no term of
  degree `< K` (`driftPoly_coeff_eq_zero`).
* `tune_phase_iff_of_frame`: the global-phase criterion for such an expansion (frame form of
  `tune_phase_iff_allOrders`; the coefficient extraction is `norm_diag_sub_le`).
* `nf_tune_phase_iff_flat`: for the rounded clock at flat ends under non-aliasing, the drift numbers
  `ω_p^{(n)}` (`2 ≤ n ≤ K`) of the parallel-transport frame are real, and
  `min_θ ‖V(T) − e^{iθ} U(T)‖ = O(T^{-K})` iff each `ω^{(n)}` is constant in `p`. No normal-form hypothesis.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem norm_mul_unitary {U X : 𝕄} (hU : U * star U = 1) : ‖X * U‖ = ‖X‖ := by
  have h : star (star U) * star U = 1 := by rw [star_star]; exact hU
  rw [← norm_star, StarMul.star_mul, norm_unitary_mul h, norm_star]

theorem norm_le_one_of_star_mul_self {U : 𝕄} (hU : star U * U = 1) : ‖U‖ ≤ 1 := by
  have h1 : ‖(1 : 𝕄)‖ * ‖(1 : 𝕄)‖ = ‖(1 : 𝕄)‖ := by
    have := l2_opNorm_conjTranspose_mul_self (1 : 𝕄)
    rwa [conjTranspose_one, Matrix.one_mul, eq_comm] at this
  have h2 : ‖U‖ * ‖U‖ = ‖(1 : 𝕄)‖ := by
    rw [← l2_opNorm_conjTranspose_mul_self, ← star_eq_conjTranspose, hU]
  have h3 : ‖(1 : 𝕄)‖ ≤ 1 := by nlinarith [norm_nonneg (1 : 𝕄)]
  nlinarith [norm_nonneg U]

theorem norm_apply_le_norm_diagonal (f : Fin d → ℂ) (r : Fin d) : ‖f r‖ ≤ ‖(diagonal f : 𝕄)‖ := by
  rw [l2_opNorm_diagonal]; exact norm_le_pi_norm f r

/-- **Coefficient extraction in a frame.** If `‖V − U A₀ diag(f) A₀⋆‖ ≤ ε` with `U`, `A₀` unitary, then
`|f_r − e| ≤ ε + ‖V − e U‖` for every scalar `e`. -/
theorem norm_diag_sub_le {V U A0 : 𝕄} {f : Fin d → ℂ} {ε : ℝ} (hU : star U * U = 1)
    (hA : star A0 * A0 = 1) (hA' : A0 * star A0 = 1)
    (h : ‖V - U * (A0 * diagonal f * star A0)‖ ≤ ε) (e : ℂ) (r : Fin d) :
    ‖f r - e‖ ≤ ε + ‖V - e • U‖ := by
  have hX : star U * ((V - e • U) - (V - U * (A0 * diagonal f * star A0))) = A0 * diagonal f * star A0 - e • 1 := by
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc (star U) U, hU,
      Matrix.one_mul]
    abel
  have key : diagonal (fun p ↦ f p - e) =
      star A0 * (star U * ((V - e • U) - (V - U * (A0 * diagonal f * star A0)))) * A0 := by
    rw [hX, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hA]
    simp only [Matrix.mul_assoc]
    rw [hA, Matrix.mul_one, ← Matrix.mul_assoc, hA, Matrix.one_mul]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hstar : star (star A0) * star A0 = 1 := by rw [star_star]; exact hA'
  have hsU : star (star U) * star U = 1 := by rw [star_star]; exact mul_eq_one_comm.mp hU
  have h1 : ‖f r - e‖ ≤ ‖(diagonal (fun p ↦ f p - e) : 𝕄)‖ := norm_apply_le_norm_diagonal (fun p ↦ f p - e) r
  calc ‖f r - e‖ ≤ ‖(diagonal (fun p ↦ f p - e) : 𝕄)‖ := h1
    _ = ‖(V - e • U) - (V - U * (A0 * diagonal f * star A0))‖ := by
        rw [key, norm_mul_unitary hA', norm_unitary_mul hstar, norm_unitary_mul hsU]
    _ ≤ ‖V - e • U‖ + ε := (norm_sub_le _ _).trans (add_le_add le_rfl h)
    _ = ε + ‖V - e • U‖ := add_comm _ _

/-- **Moduli in a frame.** If moreover `V` is unitary, `||f_r|² − 1| ≤ ε (2 + ε)`. -/
theorem norm_sq_diag_sub_one_le {V U A0 : 𝕄} {f : Fin d → ℂ} {ε : ℝ} (hU : star U * U = 1)
    (hV : star V * V = 1) (hA : star A0 * A0 = 1) (hA' : A0 * star A0 = 1)
    (h : ‖V - U * (A0 * diagonal f * star A0)‖ ≤ ε) (r : Fin d) :
    |‖f r‖ ^ 2 - 1| ≤ ε * (2 + ε) := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans h
  set W : 𝕄 := star A0 * (star U * V) * A0 with hWdef
  set E : 𝕄 := star A0 * (star U * (U * (A0 * diagonal f * star A0) - V)) * A0 with hEdef
  have hstar : star (star A0) * star A0 = 1 := by rw [star_star]; exact hA'
  have hX : diagonal f = W + E := by
    rw [hWdef, hEdef, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.mul_add, add_sub_cancel,
      ← Matrix.mul_assoc (star U) U, hU, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
    rw [hA, Matrix.mul_one, ← Matrix.mul_assoc, hA, Matrix.one_mul]
  have hE : ‖E‖ ≤ ε := by
    have hsU : star (star U) * star U = 1 := by rw [star_star]; exact mul_eq_one_comm.mp hU
    rw [hEdef, norm_mul_unitary hA', norm_unitary_mul hstar, norm_unitary_mul hsU, norm_sub_rev]
    exact h
  have hW : star W * W = 1 := by
    rw [hWdef]
    simp only [StarMul.star_mul, star_star, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A0 (star A0), hA', Matrix.one_mul, ← Matrix.mul_assoc U (star U),
      mul_eq_one_comm.mp hU, Matrix.one_mul, ← Matrix.mul_assoc (star V) V, hV, Matrix.one_mul, hA]
  have hWn := norm_le_one_of_star_mul_self hW
  have hXn : ‖(diagonal f : 𝕄)‖ ≤ 1 + ε := by
    rw [hX]; exact (norm_add_le _ _).trans (add_le_add hWn hE)
  have hdiff : star (diagonal f) * diagonal f - 1 = star (diagonal f) * E + star E * W := by
    conv_lhs => rw [hX]
    conv_rhs => rw [hX]
    rw [star_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, hW]
    abel
  have hent : star (diagonal f) * diagonal f - 1 = (diagonal (fun p ↦ star (f p) * f p - 1) : 𝕄) := by
    rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one, diagonal_sub]
    rfl
  have hfr : star (f r) * f r - 1 = (((‖f r‖ ^ 2 - 1 : ℝ)) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul']; push_cast; ring
  calc |‖f r‖ ^ 2 - 1| = ‖star (f r) * f r - 1‖ := by rw [hfr, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖star (diagonal f) * diagonal f - 1‖ := by
        rw [hent]; exact norm_apply_le_norm_diagonal (fun p ↦ star (f p) * f p - 1) r
    _ ≤ ‖star (diagonal f)‖ * ‖E‖ + ‖star E‖ * ‖W‖ := by
        rw [hdiff]; exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ (1 + ε) * ε + ε * 1 := by
        rw [norm_star, norm_star]
        gcongr
    _ = ε * (2 + ε) := by ring

theorem Icc_two_eq_Ioc_one (K : ℕ) : Finset.Icc 2 K = Finset.Ioc 1 K := by
  ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega

/-- **Reality of the drift numbers from unitarity.** If
`‖V(T) − U(T) A₀ exp(−i Σ_{n=2}^K T^{1−n} diag z^{(n)}) A₀⋆‖ ≤ C T^{-K}` for all integers `T ≥ 2`, with `V(T)`,
`U(T)`, `A₀` unitary, then `Im z^{(n)}_p = 0` for `2 ≤ n ≤ K`. -/
theorem im_eq_zero_of_phase {V U : ℕ → 𝕄} {A0 : 𝕄} {z : ℕ → Fin d → ℂ} {K : ℕ}
    (hU : ∀ T : ℕ, 2 ≤ T → star (U T) * U T = 1) (hV : ∀ T : ℕ, 2 ≤ T → star (V T) * V T = 1)
    (hA : star A0 * A0 = 1) (hA' : A0 * star A0 = 1)
    (hexp : ∃ C : ℝ, ∀ T : ℕ, 2 ≤ T → ‖V T - U T * (A0 * diagonal (fun p ↦ Complex.exp (-I * ∑ n ∈ Finset.Ioc 1 K,
        (((T : ℝ)⁻¹ ^ (n - 1) : ℝ) : ℂ) * z n p)) * star A0)‖ ≤ C / (T : ℝ) ^ K) :
    ∀ n ∈ Finset.Icc 2 K, ∀ p, (z n p).im = 0 := by
  obtain ⟨C, hC⟩ := hexp
  intro n hn p
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hC 2 le_rfl)
    rwa [le_div_iff₀ (by positivity), zero_mul] at this
  have hnorm : ∀ T : ℕ, ‖Complex.exp (-I * ∑ n ∈ Finset.Ioc 1 K, (((T : ℝ)⁻¹ ^ (n - 1) : ℝ) : ℂ) * z n p)‖ =
      Real.exp (driftPoly (fun n ↦ (z n p).im) K T) := by
    intro T
    rw [Complex.norm_exp, driftPoly, Icc_two_eq_Ioc_one]
    congr 1
    have hre : ∀ w : ℂ, (-I * w).re = w.im := by intro w; simp [Complex.mul_re]
    rw [hre, Complex.im_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, mul_comm]
  refine driftPoly_coeff_eq_zero (c := fun n ↦ (z n p).im) (C := C * (2 + C)) ?_ n hn
  have hsmall : ∀ᶠ T : ℕ in atTop, |driftPoly (fun n ↦ (z n p).im) K T| ≤ 1 / 4 := by
    have := (tendsto_driftPoly (fun n ↦ (z n p).im) K).abs
    rw [abs_zero] at this
    exact this.eventually (ge_mem_nhds (by norm_num))
  filter_upwards [hsmall, eventually_ge_atTop 2] with T hs hT2
  set y := driftPoly (fun n ↦ (z n p).im) K T with hy
  have hTK : (1 : ℝ) ≤ (T : ℝ) ^ K := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ T))
  have hTKpos : (0 : ℝ) < (T : ℝ) ^ K := lt_of_lt_of_le one_pos hTK
  have hεC : C / (T : ℝ) ^ K ≤ C := div_le_self hC0 hTK
  have hε0 : 0 ≤ C / (T : ℝ) ^ K := div_nonneg hC0 hTKpos.le
  have hb := norm_sq_diag_sub_one_le (hU T hT2) (hV T hT2) hA hA' (hC T hT2) p
  rw [hnorm, sq, ← Real.exp_add] at hb
  have hb' : |Real.exp (y + y) - 1| ≤ C / (T : ℝ) ^ K * (2 + C) :=
    hb.trans (mul_le_mul_of_nonneg_left (by linarith) hε0)
  have hyy : |y + y| = 2 * |y| := by rw [← two_mul, abs_mul, abs_two]
  have hx1 : |y + y| ≤ 1 / 2 := by rw [hyy]; linarith
  have h2 := Real.abs_exp_sub_one_sub_id_le (x := y + y) (by linarith)
  have htri : |y + y| ≤ |Real.exp (y + y) - 1| + |Real.exp (y + y) - 1 - (y + y)| := by
    have e : y + y = (Real.exp (y + y) - 1) - (Real.exp (y + y) - 1 - (y + y)) := by ring
    calc |y + y| = |(Real.exp (y + y) - 1) - (Real.exp (y + y) - 1 - (y + y))| := by rw [← e]
      _ ≤ _ := abs_sub _ _
  have hsq : (y + y) ^ 2 ≤ |y + y| / 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (y + y)]
  have e2 : C / (T : ℝ) ^ K * (2 + C) = C * (2 + C) / (T : ℝ) ^ K := by ring
  rw [← e2]
  linarith

/-- **Corollary `cor:alltune`, frame form.** Given `V(T) = U(T) A₀ exp(−i Σ_{n=2}^K T^{1−n} diag ω^{(n)}) A₀⋆ +
O(T^{-K})` with `U(T)`, `A₀` unitary and `ω` real, `min_θ ‖V(T) − e^{iθ} U(T)‖ = O(T^{-K})` iff for each
`n = 2, …, K` the vector `ω^{(n)}` is constant in `p`. -/
theorem tune_phase_iff_of_frame {V U : ℕ → 𝕄} {A0 : 𝕄} {om : ℕ → Fin d → ℝ} {K : ℕ}
    (hU : ∀ T : ℕ, 2 ≤ T → star (U T) * U T = 1) (hA : star A0 * A0 = 1) (hA' : A0 * star A0 = 1)
    (hexp : ∃ C : ℝ, ∀ T : ℕ, 2 ≤ T → ‖V T - U T * (A0 * diagonal (fun p ↦
        Complex.exp (((-driftPoly (fun n ↦ om n p) K T : ℝ) : ℂ) * I)) * star A0)‖ ≤ C / (T : ℝ) ^ K) :
    (∃ C : ℝ, ∀ᶠ T : ℕ in atTop,
        (⨅ θ : ℝ, ‖V T - Complex.exp (((θ : ℝ) : ℂ) * I) • U T‖) ≤ C / (T : ℝ) ^ K) ↔
      ∀ n ∈ Finset.Icc 2 K, ∀ p q, om n p = om n q := by
  obtain ⟨C, hC⟩ := hexp
  have hbdd : ∀ T : ℕ, BddBelow (range fun θ : ℝ ↦ ‖V T - Complex.exp (((θ : ℝ) : ℂ) * I) • U T‖) := fun T ↦
    ⟨0, by rintro _ ⟨θ, rfl⟩; exact norm_nonneg _⟩
  constructor
  · rintro ⟨C', hC'⟩ n hn p q
    have h := driftPoly_coeff_eq_zero_of_exp (c := fun n ↦ om n q - om n p) (K := K) (B := 2 * (C + C' + 1)) ?_ n hn
    · simp only at h; linarith
    filter_upwards [hC', eventually_ge_atTop 2] with T hT hT2
    have hTpos : (0 : ℝ) < T := by exact_mod_cast (lt_of_lt_of_le two_pos hT2)
    obtain ⟨θ, hθ⟩ := exists_lt_of_ciInf_lt
      (lt_of_le_of_lt hT (lt_add_of_pos_right _ (by positivity : (0 : ℝ) < 1 / (T : ℝ) ^ K)))
    have hr : ∀ r, ‖Complex.exp (((-driftPoly (fun n ↦ om n r) K T : ℝ) : ℂ) * I) -
        Complex.exp (((θ : ℝ) : ℂ) * I)‖ ≤ C / (T : ℝ) ^ K + (C' / (T : ℝ) ^ K + 1 / (T : ℝ) ^ K) :=
      fun r ↦ (norm_diag_sub_le (hU T hT2) hA hA' (hC T hT2) _ r).trans (add_le_add le_rfl hθ.le)
    rw [driftPoly_sub, ← norm_exp_neg_sub_exp_neg]
    calc _ ≤ ‖Complex.exp (((-driftPoly (fun n ↦ om n p) K T : ℝ) : ℂ) * I) - Complex.exp (((θ : ℝ) : ℂ) * I)‖ +
          ‖Complex.exp (((-driftPoly (fun n ↦ om n q) K T : ℝ) : ℂ) * I) - Complex.exp (((θ : ℝ) : ℂ) * I)‖ := by
          refine (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp (((θ : ℝ) : ℂ) * I)) _).trans ?_
          rw [norm_sub_rev (Complex.exp (((θ : ℝ) : ℂ) * I))]
      _ ≤ 2 * (C / (T : ℝ) ^ K + (C' / (T : ℝ) ^ K + 1 / (T : ℝ) ^ K)) := by
          have := add_le_add (hr p) (hr q); linarith
      _ = 2 * (C + C' + 1) / (T : ℝ) ^ K := by ring
  · intro heq
    obtain ⟨α, hα⟩ : ∃ α : ℕ → ℝ, ∀ T : ℕ, diagonal (fun p ↦
        Complex.exp (((-driftPoly (fun n ↦ om n p) K T : ℝ) : ℂ) * I)) =
        Complex.exp (((-α T : ℝ) : ℂ) * I) • (1 : 𝕄) := by
      by_cases hd : d = 0
      · subst hd; exact ⟨fun _ ↦ 0, fun _ ↦ Subsingleton.elim _ _⟩
      · set p₀ : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
        refine ⟨fun T ↦ driftPoly (fun n ↦ om n p₀) K T, fun T ↦ ?_⟩
        have hp : ∀ p, driftPoly (fun n ↦ om n p) K T = driftPoly (fun n ↦ om n p₀) K T := fun p ↦
          Finset.sum_congr rfl fun n hn ↦ by
            change om n p * _ = om n p₀ * _
            rw [heq n hn p p₀]
        ext i j
        by_cases hij : i = j
        · subst hij; simp [hp]
        · simp [hij]
    refine ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop 2] with T hT2
    refine (ciInf_le (hbdd T) (-α T)).trans ?_
    have e : V T - Complex.exp (((-α T : ℝ) : ℂ) * I) • U T = V T - U T * (A0 * diagonal (fun p ↦
        Complex.exp (((-driftPoly (fun n ↦ om n p) K T : ℝ) : ℂ) * I)) * star A0) := by
      rw [hα, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hA', Matrix.mul_smul, Matrix.mul_one]
    rw [e]
    exact hC T hT2

/-- **Corollary `cor:alltune`, no-phase frame form.** Under the hypothesis of `tune_phase_iff_of_frame`,
`‖V(T) − U(T)‖ = O(T^{-K})` iff `ω^{(n)} = 0` for every `n = 2, …, K`. -/
theorem tune_exact_iff_of_frame {V U : ℕ → 𝕄} {A0 : 𝕄} {om : ℕ → Fin d → ℝ} {K : ℕ}
    (hU : ∀ T : ℕ, 2 ≤ T → star (U T) * U T = 1) (hA : star A0 * A0 = 1) (hA' : A0 * star A0 = 1)
    (hexp : ∃ C : ℝ, ∀ T : ℕ, 2 ≤ T → ‖V T - U T * (A0 * diagonal (fun p ↦
        Complex.exp (((-driftPoly (fun n ↦ om n p) K T : ℝ) : ℂ) * I)) * star A0)‖ ≤ C / (T : ℝ) ^ K) :
    (∃ C : ℝ, ∀ᶠ T : ℕ in atTop, ‖V T - U T‖ ≤ C / (T : ℝ) ^ K) ↔
      ∀ n ∈ Finset.Icc 2 K, ∀ p, om n p = 0 := by
  obtain ⟨C, hC⟩ := hexp
  constructor
  · rintro ⟨C', hC'⟩ n hn p
    have h := driftPoly_coeff_eq_zero_of_exp (c := fun n ↦ -om n p) (K := K) (B := C + C') ?_ n hn
    · simp only at h; linarith
    filter_upwards [hC', eventually_ge_atTop 2] with T hT hT2
    have e : driftPoly (fun n ↦ -om n p) K T = -driftPoly (fun n ↦ om n p) K T := by
      simp only [driftPoly, neg_mul, Finset.sum_neg_distrib]
    rw [e]
    have hr := norm_diag_sub_le (hU T hT2) hA hA' (hC T hT2) 1 p
    rw [one_smul] at hr
    calc _ ≤ C / (T : ℝ) ^ K + ‖V T - U T‖ := hr
      _ ≤ C / (T : ℝ) ^ K + C' / (T : ℝ) ^ K := add_le_add le_rfl hT
      _ = (C + C') / (T : ℝ) ^ K := by ring
  · intro h0
    have hd : ∀ T : ℕ, diagonal (fun p ↦
        Complex.exp (((-driftPoly (fun n ↦ om n p) K T : ℝ) : ℂ) * I)) = (1 : 𝕄) := by
      intro T
      have hp : ∀ p, driftPoly (fun n ↦ om n p) K T = 0 := fun p ↦
        Finset.sum_eq_zero fun n hn ↦ by
          change om n p * _ = 0
          rw [h0 n hn p, zero_mul]
      simp_rw [hp, neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
      exact diagonal_one
    refine ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop 2] with T hT2
    have := hC T hT2
    rwa [hd, Matrix.mul_one, hA', Matrix.mul_one] at this

/-- Evolutions of `T H_K` exist (slow time on `[0, 1]`). -/
theorem exists_evolution_corrGen (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s))) (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) (K : ℕ) (T : ℝ) :
    ∃ Y : ℝ → 𝕄, IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • corrGen H (PhiOn (Icc 0 1) H) K (1 / T) s) Y 0 1 := by
  have hΦh := PhiOn_isHermitian_of_isUnit (D := Icc 0 1) H hH hunit
  have hΦ := contDiffOn_PhiOn_of_isUnit (uniqueDiffOn_Icc zero_lt_one) H hunit hsm
  have hc : ContinuousOn (fun s ↦ ((T : ℝ) : ℂ) • corrGen H (PhiOn (Icc 0 1) H) K (1 / T) s) (Icc 0 1) :=
    (continuousOn_corrGen hsm hΦ K (1 / T)).const_smul _
  have hh : ∀ s ∈ Icc (0 : ℝ) 1, (((T : ℝ) : ℂ) • corrGen H (PhiOn (Icc 0 1) H) K (1 / T) s).IsHermitian := by
    intro s hs
    have h := corrGen_isHermitian_on hH hΦh K (1 / T) hs
    show (((T : ℝ) : ℂ) • _)ᴴ = _
    rw [conjTranspose_smul, h.eq, Complex.star_def, Complex.conj_ofReal]
  obtain ⟨Y, hY, -⟩ := exists_unique_evolution _ 1 one_pos hh
    (UnitaryProducts.Prose.regulated_of_continuousOn hc)
  exact ⟨Y, hY⟩

/-- **Item (15d), unconditional at flat ends.** Hypotheses of `nf_clock_fixed_flat_frame` (H C^∞ Hermitian,
non-aliased, flat at both ends, smooth distinct eigenvalues with a smooth unitary eigenframe `A`, `K ≥ 1`), and any
family `U(T)` of slow-time evolutions of `T H`. For the parallel-transport frame `B` (`B(0) = A(0)`): the drift
numbers `ω_p^{(n)} = nfDrift lam B Φ p n`, `2 ≤ n ≤ K`, are real, and
`min_θ ‖V(T) − e^{iθ} U(T)(1)‖ = O(T^{-K})` iff each `ω^{(n)}` (`2 ≤ n ≤ K`) is constant in `p`. -/
theorem nf_tune_phase_iff_flat (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s))) (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0)
    {lam : Fin d → ℝ → ℝ} {A : ℝ → 𝕄} {K : ℕ} (hK : 1 ≤ K)
    (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (hA : ContDiffOn ℝ ∞ A (Icc 0 1)) (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    (U : ℕ → ℝ → 𝕄) (hU : ∀ T : ℕ, 2 ≤ T → IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • H s) (U T) 0 1) :
    ∃ B : ℝ → 𝕄, ContDiffOn ℝ ∞ B (Icc 0 1) ∧ B 0 = A 0 ∧ (∀ s ∈ Icc (0 : ℝ) 1, star (B s) * B s = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, H s * B s = B s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ))) ∧
      (∀ n ∈ Finset.Icc 2 K, ∀ p, (nfDrift lam B (PhiOn (Icc 0 1) H) p n).im = 0) ∧
      ((∃ C : ℝ, ∀ᶠ T : ℕ in atTop,
          (⨅ θ : ℝ, ‖roundedClock H T - Complex.exp (((θ : ℝ) : ℂ) * I) • U T 1‖) ≤ C / (T : ℝ) ^ K) ↔
        ∀ n ∈ Finset.Icc 2 K, ∀ p q,
          nfDrift lam B (PhiOn (Icc 0 1) H) p n = nfDrift lam B (PhiOn (Icc 0 1) H) q n) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  obtain ⟨B, hB, hB0, hBu, hHB, C, hC⟩ :=
    nf_clock_fixed_flat_frame H hH hunit hsm hflat0 hflat1 hK hlam hsep hA hAu hAu' hHA
  set z : ℕ → Fin d → ℂ := fun n p ↦ nfDrift lam B (PhiOn (Icc 0 1) H) p n with hz
  have hU1 : ∀ T : ℕ, 2 ≤ T → star (U T 1) * U T 1 = 1 := fun T hT ↦ (hU T hT).2.2.1 1 h1
  have hV : ∀ T : ℕ, 2 ≤ T → star (roundedClock H T) * roundedClock H T = 1 := fun T hT ↦
    Unitary.star_mul_self_of_mem (roundedClock_mem_unitary H hH (by omega))
  have hexp : ∃ C : ℝ, ∀ T : ℕ, 2 ≤ T → ‖roundedClock H T - U T 1 * (A 0 * diagonal (fun p ↦
      Complex.exp (-I * ∑ n ∈ Finset.Ioc 1 K, (((T : ℝ)⁻¹ ^ (n - 1) : ℝ) : ℂ) * z n p)) * star (A 0))‖ ≤
        C / (T : ℝ) ^ K := by
    refine ⟨C, fun T hT ↦ ?_⟩
    obtain ⟨Y, hY⟩ := exists_evolution_corrGen H hH hunit hsm K T
    exact hC T hT Y (U T) hY (hU T hT)
  have him : ∀ n ∈ Finset.Icc 2 K, ∀ p, (z n p).im = 0 :=
    im_eq_zero_of_phase (V := fun T ↦ roundedClock H T) (U := fun T ↦ U T 1) hU1 hV (hAu 0 h0) (hAu' 0 h0) hexp
  have hw : ∀ T : ℕ, ∀ p, -I * ∑ n ∈ Finset.Ioc 1 K, (((T : ℝ)⁻¹ ^ (n - 1) : ℝ) : ℂ) * z n p =
      ((-driftPoly (fun n ↦ (z n p).re) K T : ℝ) : ℂ) * I := by
    intro T p
    have hs : ∑ n ∈ Finset.Ioc 1 K, (((T : ℝ)⁻¹ ^ (n - 1) : ℝ) : ℂ) * z n p =
        ((driftPoly (fun n ↦ (z n p).re) K T : ℝ) : ℂ) := by
      rw [driftPoly, Icc_two_eq_Ioc_one, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hzr : z n p = (((z n p).re : ℝ) : ℂ) :=
        Complex.ext (by simp) (by simp [him n ((Icc_two_eq_Ioc_one K).symm ▸ hn) p])
      conv_lhs => rw [hzr]
      push_cast; ring
    rw [hs]; push_cast; ring
  have hexp' : ∃ C : ℝ, ∀ T : ℕ, 2 ≤ T → ‖roundedClock H T - U T 1 * (A 0 * diagonal (fun p ↦
      Complex.exp (((-driftPoly (fun n ↦ (z n p).re) K T : ℝ) : ℂ) * I)) * star (A 0))‖ ≤ C / (T : ℝ) ^ K := by
    obtain ⟨C, hC⟩ := hexp
    refine ⟨C, fun T hT ↦ ?_⟩
    have := hC T hT
    simp_rw [hw T] at this
    exact this
  refine ⟨B, hB, hB0, hBu, hHB, him, ?_⟩
  refine (tune_phase_iff_of_frame (V := fun T ↦ roundedClock H T) (U := fun T ↦ U T 1) hU1 (hAu 0 h0)
    (hAu' 0 h0) hexp').trans ⟨fun h n hn p q ↦ Complex.ext (h n hn p q) ?_, fun h n hn p q ↦ ?_⟩
  · change (z n p).im = (z n q).im
    rw [him n hn p, him n hn q]
  · rw [show z n p = z n q from h n hn p q]

/-- **Item (15d), no-phase variant, unconditional at flat ends.** As `nf_tune_phase_iff_flat`, with
`‖V(T) − U(T)(1)‖ = O(T^{-K})` iff `ω^{(n)} = 0` for every `2 ≤ n ≤ K`.
The drift numbers are real, as there.
-/
theorem nf_tune_exact_iff_flat (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s))) (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0)
    {lam : Fin d → ℝ → ℝ} {A : ℝ → 𝕄} {K : ℕ} (hK : 1 ≤ K)
    (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (hA : ContDiffOn ℝ ∞ A (Icc 0 1)) (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    (U : ℕ → ℝ → 𝕄) (hU : ∀ T : ℕ, 2 ≤ T → IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • H s) (U T) 0 1) :
    ∃ B : ℝ → 𝕄, ContDiffOn ℝ ∞ B (Icc 0 1) ∧ B 0 = A 0 ∧ (∀ s ∈ Icc (0 : ℝ) 1, star (B s) * B s = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, H s * B s = B s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ))) ∧
      (∀ n ∈ Finset.Icc 2 K, ∀ p, (nfDrift lam B (PhiOn (Icc 0 1) H) p n).im = 0) ∧
      ((∃ C : ℝ, ∀ᶠ T : ℕ in atTop, ‖roundedClock H T - U T 1‖ ≤ C / (T : ℝ) ^ K) ↔
        ∀ n ∈ Finset.Icc 2 K, ∀ p, nfDrift lam B (PhiOn (Icc 0 1) H) p n = 0) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  obtain ⟨B, hB, hB0, hBu, hHB, C, hC⟩ :=
    nf_clock_fixed_flat_frame H hH hunit hsm hflat0 hflat1 hK hlam hsep hA hAu hAu' hHA
  set z : ℕ → Fin d → ℂ := fun n p ↦ nfDrift lam B (PhiOn (Icc 0 1) H) p n with hz
  have hU1 : ∀ T : ℕ, 2 ≤ T → star (U T 1) * U T 1 = 1 := fun T hT ↦ (hU T hT).2.2.1 1 h1
  have hV : ∀ T : ℕ, 2 ≤ T → star (roundedClock H T) * roundedClock H T = 1 := fun T hT ↦
    Unitary.star_mul_self_of_mem (roundedClock_mem_unitary H hH (by omega))
  have hexp : ∃ C : ℝ, ∀ T : ℕ, 2 ≤ T → ‖roundedClock H T - U T 1 * (A 0 * diagonal (fun p ↦
      Complex.exp (-I * ∑ n ∈ Finset.Ioc 1 K, (((T : ℝ)⁻¹ ^ (n - 1) : ℝ) : ℂ) * z n p)) * star (A 0))‖ ≤
        C / (T : ℝ) ^ K := by
    refine ⟨C, fun T hT ↦ ?_⟩
    obtain ⟨Y, hY⟩ := exists_evolution_corrGen H hH hunit hsm K T
    exact hC T hT Y (U T) hY (hU T hT)
  have him : ∀ n ∈ Finset.Icc 2 K, ∀ p, (z n p).im = 0 :=
    im_eq_zero_of_phase (V := fun T ↦ roundedClock H T) (U := fun T ↦ U T 1) hU1 hV (hAu 0 h0) (hAu' 0 h0) hexp
  have hw : ∀ T : ℕ, ∀ p, -I * ∑ n ∈ Finset.Ioc 1 K, (((T : ℝ)⁻¹ ^ (n - 1) : ℝ) : ℂ) * z n p =
      ((-driftPoly (fun n ↦ (z n p).re) K T : ℝ) : ℂ) * I := by
    intro T p
    have hs : ∑ n ∈ Finset.Ioc 1 K, (((T : ℝ)⁻¹ ^ (n - 1) : ℝ) : ℂ) * z n p =
        ((driftPoly (fun n ↦ (z n p).re) K T : ℝ) : ℂ) := by
      rw [driftPoly, Icc_two_eq_Ioc_one, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hzr : z n p = (((z n p).re : ℝ) : ℂ) :=
        Complex.ext (by simp) (by simp [him n ((Icc_two_eq_Ioc_one K).symm ▸ hn) p])
      conv_lhs => rw [hzr]
      push_cast; ring
    rw [hs]; push_cast; ring
  have hexp' : ∃ C : ℝ, ∀ T : ℕ, 2 ≤ T → ‖roundedClock H T - U T 1 * (A 0 * diagonal (fun p ↦
      Complex.exp (((-driftPoly (fun n ↦ (z n p).re) K T : ℝ) : ℂ) * I)) * star (A 0))‖ ≤ C / (T : ℝ) ^ K := by
    obtain ⟨C, hC⟩ := hexp
    refine ⟨C, fun T hT ↦ ?_⟩
    have := hC T hT
    simp_rw [hw T] at this
    exact this
  refine ⟨B, hB, hB0, hBu, hHB, him, ?_⟩
  refine (tune_exact_iff_of_frame (V := fun T ↦ roundedClock H T) (U := fun T ↦ U T 1) hU1 (hAu 0 h0)
    (hAu' 0 h0) hexp').trans ⟨fun h n hn p ↦ Complex.ext (h n hn p) ?_, fun h n hn p ↦ ?_⟩
  · change (z n p).im = 0
    rw [him n hn p]
  · rw [show z n p = 0 from h n hn p, Complex.zero_re]

end RoundedClocksExt
