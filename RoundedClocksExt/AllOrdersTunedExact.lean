/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersTunedDurations
public import UnitaryProducts.Evolution.Simulation
public import RoundedClocksExt.AllOrdersDriftSigns
public import Mathlib.Tactic.Module

/-!
# Corollary `cor:tune` (i), exact form, from Theorem `thm:drift` (item (11))

`DriftExpansion H S φ χ` is the conclusion of Theorem `thm:drift` of samples.tex (the draft's `tunedClock_drift`):
`V_{φ,χ}(T) = U(T) (1 − (i/T) Σ_p ω_p P_p(0)) + O(T^{-2})` for every `T ≥ 2` and every evolution `U` of `H(t/T)`.
Theorem `thm:drift` itself is not yet formalized; `tuned_exact_iff_of_expansion` is the proof of the exact form of
Corollary `cor:tune` (i) from it: `‖V_{φ,χ}(T) − U(T)‖ = O(T^{-2})` iff every drift number vanishes. The bound
`|ω_q| ≤ ‖Σ_p ω_p P_p(0)‖` (`abs_le_norm_sum_smul_proj`) uses `‖P‖ = 1` for a nonzero orthogonal projection
(the C⋆ identity), and `‖U X‖ = ‖X‖` for unitary `U`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}

/-- The conclusion of Theorem `thm:drift` (the draft's `tunedClock_drift`). -/
def DriftExpansion (H : ℝ → Matrix (Fin d) (Fin d) ℂ) (S : SimpleSpectrum H) (φ χ : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → Matrix (Fin d) (Fin d) ℂ,
    IsEvolution (fun t ↦ H (t / T)) U 0 T →
    ‖tunedClock H φ χ T -
        U T * (1 - (((1 / (T : ℝ)) : ℝ) : ℂ) • (I • ∑ p, ((drift H S φ χ p : ℝ) : ℂ) • S.P p 0))‖ ≤
      C / (T : ℝ) ^ 2

/-- A nonzero orthogonal projection has operator norm `1`. -/
theorem norm_proj_eq_one {P : Matrix (Fin d) (Fin d) ℂ} (hP : P.IsHermitian) (hPP : P * P = P) (h0 : P ≠ 0) :
    ‖P‖ = 1 := by
  have h : ‖P‖ * ‖P‖ = ‖P‖ := by rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hP.eq, hPP]
  have hne : ‖P‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  have := mul_right_cancel₀ hne (h.trans (one_mul _).symm)
  exact this

theorem SimpleSpectrum.norm_proj_zero {H : ℝ → Matrix (Fin d) (Fin d) ℂ} (S : SimpleSpectrum H) (q : Fin d) :
    ‖S.P q 0‖ = 1 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  refine norm_proj_eq_one (S.proj_herm 0 h0 q) (by rw [S.mul_proj 0 h0, if_pos rfl]) fun h ↦ ?_
  have := S.trace_proj 0 h0 q
  rw [h, Matrix.trace_zero] at this
  exact zero_ne_one this

theorem SimpleSpectrum.norm_proj_sandwich_le {H : ℝ → Matrix (Fin d) (Fin d) ℂ} (S : SimpleSpectrum H) (q : Fin d)
    (X : Matrix (Fin d) (Fin d) ℂ) : ‖S.P q 0 * X * S.P q 0‖ ≤ ‖X‖ := by
  calc ‖S.P q 0 * X * S.P q 0‖ ≤ ‖S.P q 0‖ * ‖X‖ * ‖S.P q 0‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = ‖X‖ := by rw [S.norm_proj_zero, one_mul, mul_one]

theorem SimpleSpectrum.proj_sandwich_sum {H : ℝ → Matrix (Fin d) (Fin d) ℂ} (S : SimpleSpectrum H) (c : Fin d → ℂ)
    (q : Fin d) : S.P q 0 * (∑ p, c p • S.P p 0) * S.P q 0 = c q • S.P q 0 := by
  simp [Finset.mul_sum, S.mul_proj 0 (left_mem_Icc.mpr zero_le_one)]

theorem abs_le_norm_sum_smul_proj {H : ℝ → Matrix (Fin d) (Fin d) ℂ} (S : SimpleSpectrum H) (c : Fin d → ℝ)
    (q : Fin d) : |c q| ≤ ‖∑ p, ((c p : ℝ) : ℂ) • S.P p 0‖ :=
  calc |c q| = ‖((c q : ℝ) : ℂ) • S.P q 0‖ := by
        rw [norm_smul, S.norm_proj_zero, mul_one, Complex.norm_real, Real.norm_eq_abs]
    _ = ‖S.P q 0 * (∑ p, ((c p : ℝ) : ℂ) • S.P p 0) * S.P q 0‖ := by rw [S.proj_sandwich_sum]
    _ ≤ _ := S.norm_proj_sandwich_le q _

/-- `‖U X‖ = ‖X‖` for unitary `U`. -/
theorem norm_unitary_mul {U X : Matrix (Fin d) (Fin d) ℂ} (hU : star U * U = 1) : ‖U * X‖ = ‖X‖ :=
  CStarRing.norm_coe_unitary_mul ⟨U, Unitary.mem_iff.mpr ⟨hU, mul_eq_one_comm.mp hU⟩⟩ X

/-- **Corollary `cor:tune` (i), exact form, from Theorem `thm:drift`.** `O(T^{-2})` with no phase iff all drift
numbers vanish. -/
theorem tuned_exact_iff_of_expansion {H : ℝ → Matrix (Fin d) (Fin d) ℂ} {S : SimpleSpectrum H} {φ χ : ℝ → ℝ}
    (hexp : DriftExpansion H S φ χ) (U : ℕ → ℝ → Matrix (Fin d) (Fin d) ℂ)
    (hU : ∀ T : ℕ, IsEvolution (fun t ↦ H (t / T)) (U T) 0 T) :
    (∃ C : ℝ, ∀ᶠ T : ℕ in atTop, ‖tunedClock H φ χ T - U T T‖ ≤ C / (T : ℝ) ^ 2) ↔
      ∀ p, drift H S φ χ p = 0 := by
  obtain ⟨C, hC0, hC⟩ := hexp
  set M := ∑ p, ((drift H S φ χ p : ℝ) : ℂ) • S.P p 0 with hM
  have hunit : ∀ T : ℕ, star (U T T) * U T T = 1 := fun T ↦
    (hU T).2.2.1 T (right_mem_Icc.mpr (Nat.cast_nonneg T))
  have key : ∀ T : ℕ, 2 ≤ T → ‖tunedClock H φ χ T - U T T +
      (((1 / (T : ℝ)) : ℝ) : ℂ) • (U T T * (I • M))‖ ≤ C / (T : ℝ) ^ 2 := by
    intro T hT
    have h := hC T hT (U T) (hU T)
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul] at h
    rw [show tunedClock H φ χ T - U T T + (((1 / (T : ℝ)) : ℝ) : ℂ) • (U T T * (I • M)) =
      tunedClock H φ χ T - (U T T - (((1 / (T : ℝ)) : ℝ) : ℂ) • (U T T * (I • M))) by abel]
    exact h
  constructor
  · rintro ⟨C', hC'⟩ p
    by_contra hp
    have hpos : 0 < |drift H S φ χ p| := abs_pos.mpr hp
    have hbound : ∀ᶠ T : ℕ in atTop, |drift H S φ χ p| * T ≤ C + C' := by
      filter_upwards [hC', eventually_ge_atTop 2] with T hT hT2
      have hTpos : (0 : ℝ) < T := by exact_mod_cast (lt_of_lt_of_le two_pos hT2)
      have hM' : ‖M‖ = (T : ℝ) * ‖(((1 / (T : ℝ)) : ℝ) : ℂ) • (U T T * (I • M))‖ := by
        rw [norm_smul, norm_unitary_mul (hunit T), norm_smul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by positivity)]
        field_simp
      have htri : ‖(((1 / (T : ℝ)) : ℝ) : ℂ) • (U T T * (I • M))‖ ≤
          C / (T : ℝ) ^ 2 + C' / (T : ℝ) ^ 2 := by
        calc ‖(((1 / (T : ℝ)) : ℝ) : ℂ) • (U T T * (I • M))‖
            = ‖(tunedClock H φ χ T - U T T + (((1 / (T : ℝ)) : ℝ) : ℂ) • (U T T * (I • M))) -
                (tunedClock H φ χ T - U T T)‖ := by congr 1; abel
          _ ≤ _ := norm_sub_le _ _
          _ ≤ _ := add_le_add (key T hT2) hT
      have habs := abs_le_norm_sum_smul_proj S (drift H S φ χ) p
      rw [← hM, hM'] at habs
      have : |drift H S φ χ p| * T ≤ (T : ℝ) * (T : ℝ) * (C / (T : ℝ) ^ 2 + C' / (T : ℝ) ^ 2) := by
        nlinarith
      have e : (T : ℝ) * (T : ℝ) * (C / (T : ℝ) ^ 2 + C' / (T : ℝ) ^ 2) = C + C' := by
        field_simp
      linarith
    obtain ⟨N, hN⟩ := exists_nat_gt ((C + C') / |drift H S φ χ p|)
    obtain ⟨T, hT, hTN⟩ := (hbound.and (eventually_ge_atTop N)).exists
    have hTN' : (C + C') / |drift H S φ χ p| < T := lt_of_lt_of_le hN (by exact_mod_cast hTN)
    rw [div_lt_iff₀ hpos] at hTN'
    linarith
  · intro hzero
    refine ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop 2] with T hT
    have hM0 : M = 0 := by simp [hM, hzero]
    have := key T hT
    rwa [hM0, smul_zero, Matrix.mul_zero, smul_zero, add_zero] at this

/-- **Corollary `cor:tune` (i), from Theorem `thm:drift`.** `O(T^{-2})` modulo a global phase iff all drift numbers
are equal. -/
theorem tuned_phase_iff_of_expansion {H : ℝ → Matrix (Fin d) (Fin d) ℂ} {S : SimpleSpectrum H} {φ χ : ℝ → ℝ}
    (hexp : DriftExpansion H S φ χ) (U : ℕ → ℝ → Matrix (Fin d) (Fin d) ℂ)
    (hU : ∀ T : ℕ, IsEvolution (fun t ↦ H (t / T)) (U T) 0 T) :
    (∃ C : ℝ, ∀ᶠ T : ℕ in atTop, (⨅ θ : ℝ, ‖tunedClock H φ χ T - Complex.exp (((θ : ℝ) : ℂ) * I) • U T T‖) ≤
        C / (T : ℝ) ^ 2) ↔
      ∀ p q, drift H S φ χ p = drift H S φ χ q := by
  obtain ⟨C, hC0, hC⟩ := hexp
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  set M := ∑ p, ((drift H S φ χ p : ℝ) : ℂ) • S.P p 0 with hM
  have hunit : ∀ T : ℕ, star (U T T) * U T T = 1 := fun T ↦
    (hU T).2.2.1 T (right_mem_Icc.mpr (Nat.cast_nonneg T))
  have hbdd : ∀ T : ℕ, BddBelow (range fun θ : ℝ ↦
      ‖tunedClock H φ χ T - Complex.exp (((θ : ℝ) : ℂ) * I) • U T T‖) := fun T ↦
    ⟨0, by rintro _ ⟨θ, rfl⟩; exact norm_nonneg _⟩
  constructor
  · rintro ⟨C', hC'⟩ p q
    by_contra hpq
    have hpos : 0 < |drift H S φ χ p - drift H S φ χ q| := abs_pos.mpr (sub_ne_zero.mpr hpq)
    have hbound : ∀ᶠ T : ℕ in atTop, |drift H S φ χ p - drift H S φ χ q| * T ≤ 2 * (C + C' + 1) := by
      filter_upwards [hC', eventually_ge_atTop 2] with T hT hT2
      have hTpos : (0 : ℝ) < T := by exact_mod_cast (lt_of_lt_of_le two_pos hT2)
      obtain ⟨θ, hθ⟩ := exists_lt_of_ciInf_lt
        (lt_of_le_of_lt hT (lt_add_of_pos_right _ (by positivity : (0 : ℝ) < 1 / (T : ℝ) ^ 2)))
      set e := Complex.exp (((θ : ℝ) : ℂ) * I) with he
      set c : ℂ := (((1 / (T : ℝ)) : ℝ) : ℂ) with hc
      set X : Matrix (Fin d) (Fin d) ℂ := (1 - c • (I • M)) - e • 1 with hX
      have hXb : ‖X‖ ≤ (C + C' + 1) / (T : ℝ) ^ 2 := by
        have h1 := hC T hT2 (U T) (hU T)
        have hUX : U T T * X = U T T * (1 - c • (I • M)) - e • U T T := by
          rw [hX, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
        rw [← norm_unitary_mul (hunit T), hUX]
        calc ‖U T T * (1 - c • (I • M)) - e • U T T‖
            = ‖(tunedClock H φ χ T - e • U T T) - (tunedClock H φ χ T - U T T * (1 - c • (I • M)))‖ := by
              congr 1; abel
          _ ≤ ‖tunedClock H φ χ T - e • U T T‖ + ‖tunedClock H φ χ T - U T T * (1 - c • (I • M))‖ :=
              norm_sub_le _ _
          _ ≤ (C' / (T : ℝ) ^ 2 + 1 / (T : ℝ) ^ 2) + C / (T : ℝ) ^ 2 := add_le_add hθ.le h1
          _ = (C + C' + 1) / (T : ℝ) ^ 2 := by ring
      have hz : ∀ r, ‖1 - c * (I * ((drift H S φ χ r : ℝ) : ℂ)) - e‖ ≤ (C + C' + 1) / (T : ℝ) ^ 2 := by
        intro r
        have hPP : S.P r 0 * S.P r 0 = S.P r 0 := by rw [S.mul_proj 0 h0, if_pos rfl]
        have hs : S.P r 0 * X * S.P r 0 = (1 - c * (I * ((drift H S φ χ r : ℝ) : ℂ)) - e) • S.P r 0 := by
          have hMs := S.proj_sandwich_sum (fun p ↦ ((drift H S φ χ p : ℝ) : ℂ)) r
          rw [← hM] at hMs
          rw [hX, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPP,
            Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hMs, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.mul_one, hPP, smul_smul, smul_smul, sub_smul, sub_smul, one_smul]
          rw [mul_assoc]
        calc ‖1 - c * (I * ((drift H S φ χ r : ℝ) : ℂ)) - e‖
            = ‖(1 - c * (I * ((drift H S φ χ r : ℝ) : ℂ)) - e) • S.P r 0‖ := by
              rw [norm_smul, S.norm_proj_zero, mul_one]
          _ = ‖S.P r 0 * X * S.P r 0‖ := by rw [hs]
          _ ≤ ‖X‖ := S.norm_proj_sandwich_le r X
          _ ≤ _ := hXb
      have hdiff : |drift H S φ χ p - drift H S φ χ q| / T =
          ‖(1 - c * (I * ((drift H S φ χ q : ℝ) : ℂ)) - e) - (1 - c * (I * ((drift H S φ χ p : ℝ) : ℂ)) - e)‖ := by
        rw [show (1 - c * (I * ((drift H S φ χ q : ℝ) : ℂ)) - e) - (1 - c * (I * ((drift H S φ χ p : ℝ) : ℂ)) - e) =
            c * I * ((drift H S φ χ p - drift H S φ χ q : ℝ) : ℂ) by push_cast; ring,
          norm_mul, norm_mul, Complex.norm_I, hc, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (T : ℝ))]
        field_simp
      have h2 : |drift H S φ χ p - drift H S φ χ q| / T ≤ 2 * (C + C' + 1) / (T : ℝ) ^ 2 := by
        rw [hdiff]
        refine (norm_sub_le _ _).trans ?_
        have := add_le_add (hz q) (hz p)
        rw [mul_div_assoc, two_mul]
        linarith
      rw [div_le_div_iff₀ hTpos (by positivity)] at h2
      have h3 : (|drift H S φ χ p - drift H S φ χ q| * T) * T ≤ (2 * (C + C' + 1)) * T := by nlinarith
      exact le_of_mul_le_mul_right h3 hTpos
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * (C + C' + 1) / |drift H S φ χ p - drift H S φ χ q|)
    obtain ⟨T, hT, hTN⟩ := (hbound.and (eventually_ge_atTop N)).exists
    have hTN' : 2 * (C + C' + 1) / |drift H S φ χ p - drift H S φ χ q| < T :=
      lt_of_lt_of_le hN (by exact_mod_cast hTN)
    rw [div_lt_iff₀ hpos] at hTN'
    linarith
  · intro heq
    obtain ⟨c₀, hMc⟩ : ∃ c₀ : ℝ, M = ((c₀ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      by_cases hd : d = 0
      · subst hd; exact ⟨0, Subsingleton.elim _ _⟩
      · refine ⟨drift H S φ χ ⟨0, Nat.pos_of_ne_zero hd⟩, ?_⟩
        rw [hM]
        simp_rw [heq _ ⟨0, Nat.pos_of_ne_zero hd⟩]
        rw [← Finset.smul_sum, S.sum_proj 0 h0]
    refine ⟨C + c₀ ^ 2, ?_⟩
    filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop ⌈|c₀|⌉₊] with T hT2 hTc
    have hTpos : (0 : ℝ) < T := by exact_mod_cast (lt_of_lt_of_le two_pos hT2)
    have hTc' : |c₀| ≤ T := (Nat.le_ceil _).trans (by exact_mod_cast hTc)
    set θ : ℝ := -c₀ / T with hθ
    refine (ciInf_le (hbdd T) θ).trans ?_
    set x : ℂ := ((θ : ℝ) : ℂ) * I with hx
    have hxn : ‖x‖ = |c₀| / T := by
      rw [hx, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, hθ, abs_div, abs_neg,
        abs_of_pos hTpos]
    have hx1 : ‖x‖ ≤ 1 := by rw [hxn, div_le_one hTpos]; exact hTc'
    have hexpb := Complex.norm_exp_sub_one_sub_id_le hx1
    have h1 := hC T hT2 (U T) (hU T)
    have hrest : U T T * (1 - (((1 / (T : ℝ)) : ℝ) : ℂ) • (I • M)) - Complex.exp x • U T T =
        U T T * ((-(Complex.exp x - 1 - x)) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
      rw [hMc, Matrix.mul_smul, Matrix.mul_one]
      rw [show (1 : Matrix (Fin d) (Fin d) ℂ) - (((1 / (T : ℝ)) : ℝ) : ℂ) • (I • ((c₀ : ℝ) : ℂ) • 1) =
          (1 + x) • (1 : Matrix (Fin d) (Fin d) ℂ) by
        rw [smul_smul, smul_smul, add_smul, one_smul, sub_eq_add_neg, ← neg_smul]
        congr 2
        rw [hx, hθ]; push_cast; field_simp]
      rw [Matrix.mul_smul, Matrix.mul_one, ← sub_smul]
      congr 1; ring
    have hone : ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ ≤ 1 := norm_le_one_of_star_mul_self (by simp)
    calc ‖tunedClock H φ χ T - Complex.exp (((θ : ℝ) : ℂ) * I) • U T T‖
        = ‖(tunedClock H φ χ T - U T T * (1 - (((1 / (T : ℝ)) : ℝ) : ℂ) • (I • M))) +
            (U T T * (1 - (((1 / (T : ℝ)) : ℝ) : ℂ) • (I • M)) - Complex.exp x • U T T)‖ := by
          rw [hx]; congr 1; abel
      _ ≤ C / (T : ℝ) ^ 2 + ‖Complex.exp x - 1 - x‖ := by
          refine (norm_add_le _ _).trans (add_le_add h1 ?_)
          rw [hrest, norm_unitary_mul (hunit T), norm_smul, norm_neg]
          exact mul_le_of_le_one_right (norm_nonneg _) hone
      _ ≤ C / (T : ℝ) ^ 2 + (|c₀| / T) ^ 2 := by rw [← hxn]; exact add_le_add le_rfl hexpb
      _ = (C + c₀ ^ 2) / (T : ℝ) ^ 2 := by rw [div_pow, sq_abs]; ring

/-- `‖Σ_p a_p P_p(0)‖ ≤ R` when every `|a_p| ≤ R` (spectral theorem; `‖diag v‖ = ‖v‖_∞`). -/
theorem SimpleSpectrum.norm_sum_smul_proj_le {H : ℝ → Matrix (Fin d) (Fin d) ℂ} (S : SimpleSpectrum H)
    (a : Fin d → ℝ) {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ p, |a p| ≤ R) : ‖∑ p, ((a p : ℝ) : ℂ) • S.P p 0‖ ≤ R := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  set X := ∑ p, ((a p : ℝ) : ℂ) • S.P p 0 with hXdef
  have hX : X.IsHermitian := by
    rw [IsHermitian, hXdef, conjTranspose_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [conjTranspose_smul, (S.proj_herm 0 h0 p).eq]
    simp
  have hev : ∀ i, ∃ p, hX.eigenvalues i = a p := fun i ↦
    exists_eigenvalue_eq_of_decomp hX a (fun p ↦ S.P p 0) hXdef (S.mul_proj 0 h0) (S.sum_proj 0 h0) i
  have hU1 : ‖(hX.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)‖ ≤ 1 :=
    norm_le_one_of_star_mul_self (Unitary.coe_star_mul_self _)
  have hU2 : ‖star (hX.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)‖ ≤ 1 := by rw [norm_star]; exact hU1
  have hdiag : ‖(diagonal fun i ↦ (hX.eigenvalues i : ℂ) : Matrix (Fin d) (Fin d) ℂ)‖ ≤ R := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hR0]
    intro i
    obtain ⟨p, hp⟩ := hev i
    rw [Complex.norm_real, Real.norm_eq_abs, hp]
    exact hR p
  rw [eigen_decomp_of_isHermitian hX]
  calc ‖(hX.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) * diagonal (fun i ↦ (hX.eigenvalues i : ℂ)) *
        star (hX.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)‖
      ≤ ‖(hX.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)‖ *
          ‖(diagonal fun i ↦ (hX.eigenvalues i : ℂ) : Matrix (Fin d) (Fin d) ℂ)‖ *
          ‖star (hX.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * R * 1 := by gcongr
    _ = R := by ring

theorem SimpleSpectrum.proj_sandwich_frame {H : ℝ → Matrix (Fin d) (Fin d) ℂ} (S : SimpleSpectrum H)
    (om : Fin d → ℝ) (c e : ℂ) (r : Fin d) :
    S.P r 0 * ((1 - c • (I • ∑ p, ((om p : ℝ) : ℂ) • S.P p 0)) - e • 1) * S.P r 0 =
      (1 - c * (I * ((om r : ℝ) : ℂ)) - e) • S.P r 0 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hPP : S.P r 0 * S.P r 0 = S.P r 0 := by rw [S.mul_proj 0 h0, if_pos rfl]
  have hMs := S.proj_sandwich_sum (fun p ↦ ((om p : ℝ) : ℂ)) r
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPP,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hMs, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, hPP, smul_smul, smul_smul, sub_smul, sub_smul, one_smul]
  rw [mul_assoc]

theorem SimpleSpectrum.norm_frame_entry_le {H : ℝ → Matrix (Fin d) (Fin d) ℂ} (S : SimpleSpectrum H)
    (om : Fin d → ℝ) (c e : ℂ) (r : Fin d) :
    ‖1 - c * (I * ((om r : ℝ) : ℂ)) - e‖ ≤ ‖(1 - c • (I • ∑ p, ((om p : ℝ) : ℂ) • S.P p 0)) - e • 1‖ := by
  calc ‖1 - c * (I * ((om r : ℝ) : ℂ)) - e‖ = ‖(1 - c * (I * ((om r : ℝ) : ℂ)) - e) • S.P r 0‖ := by
        rw [norm_smul, S.norm_proj_zero, mul_one]
    _ = _ := by rw [S.proj_sandwich_frame]
    _ ≤ _ := S.norm_proj_sandwich_le r _

/-- **Corollary `cor:bulk`, from Theorem `thm:drift`.** For every endpoint-flat `φ`,
`T · min_θ ‖V_φ(T) − e^{iθ} U(T)‖ → ½ (max b − min b) > 0` unless the family commutes. -/
theorem endpointFlat_bulk_obstruction_of_expansion [NeZero d] {H : ℝ → Matrix (Fin d) (Fin d) ℂ}
    {S : SimpleSpectrum H} {φ : ℝ → ℝ} {w : ℝ}
    (h : DriftHyp H S φ (fun _ ↦ 0) w)
    (hnc : ∃ r₁ ∈ Icc (0 : ℝ) 1, ∃ r₂ ∈ Icc (0 : ℝ) 1, H r₁ * H r₂ ≠ H r₂ * H r₁)
    (hexp : DriftExpansion H S φ (fun _ ↦ 0))
    (U : ℕ → ℝ → Matrix (Fin d) (Fin d) ℂ) (hU : ∀ T : ℕ, IsEvolution (fun t ↦ H (t / T)) (U T) 0 T) :
    let b := drift H S φ (fun _ ↦ 0)
    0 < Finset.univ.sup' Finset.univ_nonempty b - Finset.univ.inf' Finset.univ_nonempty b ∧
    Tendsto (fun T : ℕ ↦ (T : ℝ) * ⨅ θ : ℝ,
        ‖tunedClock H φ (fun _ ↦ 0) T - Complex.exp (((θ : ℝ) : ℂ) * I) • U T T‖) atTop
      (𝓝 ((Finset.univ.sup' Finset.univ_nonempty b - Finset.univ.inf' Finset.univ_nonempty b) / 2)) := by
  intro b
  set bmax := Finset.univ.sup' Finset.univ_nonempty b with hbmax
  set bmin := Finset.univ.inf' Finset.univ_nonempty b with hbmin
  have hle : ∀ p, bmin ≤ b p ∧ b p ≤ bmax := fun p ↦
    ⟨Finset.inf'_le _ (Finset.mem_univ p), Finset.le_sup' _ (Finset.mem_univ p)⟩
  obtain ⟨p₁, q₁, hp₁, hq₁⟩ := drift_signs h hnc
  have hpos : 0 < bmax - bmin := by linarith [(hle p₁).2, (hle q₁).1]
  refine ⟨hpos, ?_⟩
  obtain ⟨pM, -, hpM⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty b
  obtain ⟨pm, -, hpm⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty b
  set c₀ : ℝ := (bmax + bmin) / 2 with hc₀
  obtain ⟨C, hC0, hC⟩ := hexp
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  set M := ∑ p, ((b p : ℝ) : ℂ) • S.P p 0 with hM
  have hunit : ∀ T : ℕ, star (U T T) * U T T = 1 := fun T ↦
    (hU T).2.2.1 T (right_mem_Icc.mpr (Nat.cast_nonneg T))
  have hbdd : ∀ T : ℕ, BddBelow (range fun θ : ℝ ↦
      ‖tunedClock H φ (fun _ ↦ 0) T - Complex.exp (((θ : ℝ) : ℂ) * I) • U T T‖) := fun T ↦
    ⟨0, by rintro _ ⟨θ, rfl⟩; exact norm_nonneg _⟩
  -- the frame defect `X_θ` and its relation to the clock
  have hsplit : ∀ T : ℕ, 2 ≤ T → ∀ e : ℂ,
      |‖tunedClock H φ (fun _ ↦ 0) T - e • U T T‖ -
        ‖(1 - (((1 / (T : ℝ)) : ℝ) : ℂ) • (I • M)) - e • 1‖| ≤ C / (T : ℝ) ^ 2 := by
    intro T hT e
    have h1 := hC T hT (U T) (hU T)
    have hUX : U T T * ((1 - (((1 / (T : ℝ)) : ℝ) : ℂ) • (I • M)) - e • 1) =
        U T T * (1 - (((1 / (T : ℝ)) : ℝ) : ℂ) • (I • M)) - e • U T T := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
    have hn := norm_unitary_mul (X := (1 - (((1 / (T : ℝ)) : ℝ) : ℂ) • (I • M)) - e • 1) (hunit T)
    rw [← hn, hUX]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [show tunedClock H φ (fun _ ↦ 0) T - e • U T T -
        (U T T * (1 - (((1 / (T : ℝ)) : ℝ) : ℂ) • (I • M)) - e • U T T) =
        tunedClock H φ (fun _ ↦ 0) T - U T T * (1 - (((1 / (T : ℝ)) : ℝ) : ℂ) • (I • M)) by abel]
    exact h1
  -- lower bound
  have hlow : ∀ T : ℕ, 2 ≤ T → (bmax - bmin) / 2 - C / T ≤ (T : ℝ) * ⨅ θ : ℝ,
      ‖tunedClock H φ (fun _ ↦ 0) T - Complex.exp (((θ : ℝ) : ℂ) * I) • U T T‖ := by
    intro T hT
    have hTpos : (0 : ℝ) < T := by exact_mod_cast (lt_of_lt_of_le two_pos hT)
    have hθ : ∀ θ : ℝ, (bmax - bmin) / (2 * T) - C / (T : ℝ) ^ 2 ≤
        ‖tunedClock H φ (fun _ ↦ 0) T - Complex.exp (((θ : ℝ) : ℂ) * I) • U T T‖ := by
      intro θ
      set e := Complex.exp (((θ : ℝ) : ℂ) * I)
      set c : ℂ := (((1 / (T : ℝ)) : ℝ) : ℂ) with hc
      have hX1 := S.norm_frame_entry_le b c e pM
      have hX2 := S.norm_frame_entry_le b c e pm
      rw [← hM] at hX1 hX2
      have hdiff : (bmax - bmin) / T = ‖(1 - c * (I * ((b pm : ℝ) : ℂ)) - e) - (1 - c * (I * ((b pM : ℝ) : ℂ)) - e)‖ := by
        rw [show (1 - c * (I * ((b pm : ℝ) : ℂ)) - e) - (1 - c * (I * ((b pM : ℝ) : ℂ)) - e) =
            c * I * ((b pM - b pm : ℝ) : ℂ) by push_cast; ring,
          norm_mul, norm_mul, Complex.norm_I, hc, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (T : ℝ)), ← hpM, ← hpm,
          abs_of_pos hpos]
        field_simp
      have htri := norm_sub_le (1 - c * (I * ((b pm : ℝ) : ℂ)) - e) (1 - c * (I * ((b pM : ℝ) : ℂ)) - e)
      have hs := hsplit T hT e
      rw [abs_le] at hs
      have : (bmax - bmin) / (2 * T) = (bmax - bmin) / T / 2 := by field_simp
      linarith
    have hinf := le_ciInf hθ
    calc (bmax - bmin) / 2 - C / T = (T : ℝ) * ((bmax - bmin) / (2 * T) - C / (T : ℝ) ^ 2) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hinf hTpos.le
  -- upper bound
  have hup : ∀ T : ℕ, 2 ≤ T → ⌈|c₀|⌉₊ ≤ T → (T : ℝ) * (⨅ θ : ℝ,
      ‖tunedClock H φ (fun _ ↦ 0) T - Complex.exp (((θ : ℝ) : ℂ) * I) • U T T‖) ≤
        (bmax - bmin) / 2 + (C + c₀ ^ 2) / T := by
    intro T hT hTc
    have hTpos : (0 : ℝ) < T := by exact_mod_cast (lt_of_lt_of_le two_pos hT)
    have hTc' : |c₀| ≤ T := (Nat.le_ceil _).trans (by exact_mod_cast hTc)
    set θ : ℝ := -c₀ / T with hθ
    set x : ℂ := ((θ : ℝ) : ℂ) * I with hx
    have hxn : ‖x‖ = |c₀| / T := by
      rw [hx, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, hθ, abs_div, abs_neg,
        abs_of_pos hTpos]
    have hx1 : ‖x‖ ≤ 1 := by rw [hxn, div_le_one hTpos]; exact hTc'
    have hexpb := Complex.norm_exp_sub_one_sub_id_le hx1
    have hMc : M - ((c₀ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) = ∑ p, ((b p - c₀ : ℝ) : ℂ) • S.P p 0 := by
      rw [hM, ← S.sum_proj 0 h0, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      push_cast; rw [sub_smul]
    have hMn : ‖M - ((c₀ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)‖ ≤ (bmax - bmin) / 2 := by
      rw [hMc]
      refine S.norm_sum_smul_proj_le _ (by linarith) fun p ↦ ?_
      rw [abs_le]; constructor <;> linarith [(hle p).1, (hle p).2]
    have hXe : (1 - (((1 / (T : ℝ)) : ℝ) : ℂ) • (I • M)) - Complex.exp x • 1 =
        -((((1 / (T : ℝ)) : ℝ) : ℂ) • (I • (M - ((c₀ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)))) -
          (Complex.exp x - 1 - x) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      have hx' : x = -((((1 / (T : ℝ)) : ℝ) : ℂ) * (I * ((c₀ : ℝ) : ℂ))) := by
        rw [hx, hθ]; push_cast; ring
      generalize Complex.exp x = E
      rw [hx']
      module
    have hone : ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ ≤ 1 := norm_le_one_of_star_mul_self (by simp)
    have hXn : ‖(1 - (((1 / (T : ℝ)) : ℝ) : ℂ) • (I • M)) - Complex.exp x • 1‖ ≤
        (bmax - bmin) / 2 / T + c₀ ^ 2 / (T : ℝ) ^ 2 := by
      rw [hXe]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_neg, norm_smul, norm_smul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity : (0 : ℝ) < 1 / (T : ℝ))]
        calc 1 / (T : ℝ) * ‖M - ((c₀ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)‖ ≤ 1 / T * ((bmax - bmin) / 2) :=
              mul_le_mul_of_nonneg_left hMn (by positivity)
          _ = (bmax - bmin) / 2 / T := by ring
      · rw [norm_smul]
        calc ‖Complex.exp x - 1 - x‖ * ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ ≤ ‖Complex.exp x - 1 - x‖ :=
              mul_le_of_le_one_right (norm_nonneg _) hone
          _ ≤ ‖x‖ ^ 2 := hexpb
          _ = c₀ ^ 2 / (T : ℝ) ^ 2 := by rw [hxn, div_pow, sq_abs]
    have hs := hsplit T hT (Complex.exp x)
    rw [abs_le] at hs
    have hval : ‖tunedClock H φ (fun _ ↦ 0) T - Complex.exp (((θ : ℝ) : ℂ) * I) • U T T‖ ≤
        (bmax - bmin) / 2 / T + c₀ ^ 2 / (T : ℝ) ^ 2 + C / (T : ℝ) ^ 2 := by
      rw [← hx]; linarith
    calc (T : ℝ) * (⨅ θ : ℝ, ‖tunedClock H φ (fun _ ↦ 0) T - Complex.exp (((θ : ℝ) : ℂ) * I) • U T T‖)
        ≤ (T : ℝ) * ((bmax - bmin) / 2 / T + c₀ ^ 2 / (T : ℝ) ^ 2 + C / (T : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left ((ciInf_le (hbdd T) θ).trans hval) hTpos.le
      _ = (bmax - bmin) / 2 + (C + c₀ ^ 2) / T := by field_simp; ring
  -- squeeze
  have hlim : ∀ K : ℝ, Tendsto (fun T : ℕ ↦ (bmax - bmin) / 2 + K / (T : ℝ)) atTop (𝓝 ((bmax - bmin) / 2)) := by
    intro K
    have := (tendsto_const_div_atTop_nhds_zero_nat K).const_add ((bmax - bmin) / 2)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa [sub_eq_add_neg, neg_div] using hlim (-C))
    (hlim (C + c₀ ^ 2)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with T hT
    have := hlow T hT
    simpa [sub_eq_add_neg, neg_div] using this
  · filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop ⌈|c₀|⌉₊] with T hT hTc
    exact hup T hT hTc

/-- **Corollary `cor:bulk`, second limit, from Theorem `thm:drift`.** `T ‖V_φ(T) − U(T)‖ → max_p |ω_p| > 0` unless the
family commutes. -/
theorem endpointFlat_exact_limit_of_expansion [NeZero d] {H : ℝ → Matrix (Fin d) (Fin d) ℂ}
    {S : SimpleSpectrum H} {φ : ℝ → ℝ} {w : ℝ}
    (h : DriftHyp H S φ (fun _ ↦ 0) w)
    (hnc : ∃ r₁ ∈ Icc (0 : ℝ) 1, ∃ r₂ ∈ Icc (0 : ℝ) 1, H r₁ * H r₂ ≠ H r₂ * H r₁)
    (hexp : DriftExpansion H S φ (fun _ ↦ 0))
    (U : ℕ → ℝ → Matrix (Fin d) (Fin d) ℂ) (hU : ∀ T : ℕ, IsEvolution (fun t ↦ H (t / T)) (U T) 0 T) :
    let b := drift H S φ (fun _ ↦ 0)
    0 < Finset.univ.sup' Finset.univ_nonempty (fun p ↦ |b p|) ∧
    Tendsto (fun T : ℕ ↦ (T : ℝ) * ‖tunedClock H φ (fun _ ↦ 0) T - U T T‖) atTop
      (𝓝 (Finset.univ.sup' Finset.univ_nonempty (fun p ↦ |b p|))) := by
  intro b
  set m := Finset.univ.sup' Finset.univ_nonempty (fun p ↦ |b p|) with hm
  have hle : ∀ p, |b p| ≤ m := fun p ↦ Finset.le_sup' (fun p ↦ |b p|) (Finset.mem_univ p)
  obtain ⟨p₁, q₁, hp₁, hq₁⟩ := drift_signs h hnc
  have hpos : 0 < m := lt_of_lt_of_le (abs_pos.mpr hp₁.ne') (hle p₁)
  refine ⟨hpos, ?_⟩
  obtain ⟨pM, -, hpM⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun p ↦ |b p|)
  obtain ⟨C, hC0, hC⟩ := hexp
  set M := ∑ p, ((b p : ℝ) : ℂ) • S.P p 0 with hM
  have hMn : ‖M‖ = m := le_antisymm (S.norm_sum_smul_proj_le b hpos.le hle)
    (by rw [hm, hpM]; exact abs_le_norm_sum_smul_proj S b pM)
  have hunit : ∀ T : ℕ, star (U T T) * U T T = 1 := fun T ↦
    (hU T).2.2.1 T (right_mem_Icc.mpr (Nat.cast_nonneg T))
  have hclose : ∀ T : ℕ, 2 ≤ T → |(T : ℝ) * ‖tunedClock H φ (fun _ ↦ 0) T - U T T‖ - m| ≤ C / T := by
    intro T hT
    have hTpos : (0 : ℝ) < T := by exact_mod_cast (lt_of_lt_of_le two_pos hT)
    have h1 := hC T hT (U T) (hU T)
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul] at h1
    have hk : ‖(((1 / (T : ℝ)) : ℝ) : ℂ) • (U T T * (I • M))‖ = m / T := by
      rw [norm_smul, norm_unitary_mul (hunit T), norm_smul, Complex.norm_I, one_mul, hMn, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (T : ℝ))]
      ring
    have h2 : |‖tunedClock H φ (fun _ ↦ 0) T - U T T‖ - m / T| ≤ C / (T : ℝ) ^ 2 := by
      rw [← hk, ← norm_neg ((((1 / (T : ℝ)) : ℝ) : ℂ) • (U T T * (I • M)))]
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [show tunedClock H φ (fun _ ↦ 0) T - U T T - -((((1 / (T : ℝ)) : ℝ) : ℂ) • (U T T * (I • M))) =
        tunedClock H φ (fun _ ↦ 0) T - (U T T - (((1 / (T : ℝ)) : ℝ) : ℂ) • (U T T * (I • M))) by abel]
      exact h1
    calc |(T : ℝ) * ‖tunedClock H φ (fun _ ↦ 0) T - U T T‖ - m|
        = (T : ℝ) * |‖tunedClock H φ (fun _ ↦ 0) T - U T T‖ - m / T| := by
          rw [← abs_of_pos hTpos, ← abs_mul, abs_of_pos hTpos]
          congr 1
          field_simp
      _ ≤ (T : ℝ) * (C / (T : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h2 hTpos.le
      _ = C / T := by field_simp
  have hlim : ∀ K : ℝ, Tendsto (fun T : ℕ ↦ m + K / (T : ℝ)) atTop (𝓝 m) := by
    intro K
    simpa using (tendsto_const_div_atTop_nhds_zero_nat K).const_add m
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim (-C)) (hlim C) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with T hT
    have := (abs_le.mp (hclose T hT)).1
    rw [neg_div]; linarith
  · filter_upwards [eventually_ge_atTop 2] with T hT
    have := (abs_le.mp (hclose T hT)).2
    linarith

/-- **Corollary `cor:tune` (i), last sentence.** If `tr H ≡ 0` on `[0, 1]`, equal drift numbers vanish, so the two
conditions of (i) coincide. -/
theorem drift_eq_zero_of_traceless [NeZero d] {H : ℝ → Matrix (Fin d) (Fin d) ℂ} {S : SimpleSpectrum H}
    {φ χ : ℝ → ℝ} {w : ℝ} (h : DriftHyp H S φ χ w) (htr : ∀ s ∈ Icc (0 : ℝ) 1, (H s).trace = 0)
    (heq : ∀ p q, drift H S φ χ p = drift H S φ χ q) (p : Fin d) : drift H S φ χ p = 0 := by
  have hsum := drift_sum h
  have hint : ∫ s in (0 : ℝ)..1, deriv φ s * χ s * (H (φ s)).trace.re = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_]
    · simp
    · rw [uIcc_of_le zero_le_one] at hs
      simp [htr _ (h.flat.mapsTo hs)]
  rw [hint] at hsum
  simp_rw [heq _ p] at hsum
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left (by exact_mod_cast NeZero.ne d)

/-- **Corollary `cor:tune` (iv), first sentence.** A constant duration profile equalizes the drift numbers of any two
levels (for `d = 2`, all of them): `∫ φ' (λ_{p₁} − λ_{p₂}) ∘ φ ≠ 0` because the integrand has one sign. -/
theorem constant_rule_two_levels {H : ℝ → Matrix (Fin d) (Fin d) ℂ} {S : SimpleSpectrum H} {φ : ℝ → ℝ} {w : ℝ}
    (h0 : DriftHyp H S φ (fun _ ↦ 0) w) (p₁ p₂ : Fin d) (h12 : p₁ ≠ p₂) :
    ∃ k : ℝ, drift H S φ (fun _ ↦ k) p₁ = drift H S φ (fun _ ↦ k) p₂ := by
  set g : ℝ → ℝ := fun s ↦ deriv φ s * (S.lam p₁ (φ s) - S.lam p₂ (φ s)) with hg
  have hgc : ContinuousOn g (Icc 0 1) := h0.flat.continuous_deriv.continuousOn.mul
    ((S.continuousOn_lam_comp h0.flat p₁).sub (S.continuousOn_lam_comp h0.flat p₂))
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hφh := h0.flat.mapsTo (Ioo_subset_Icc_self hhalf)
  have hI : ∫ s in (0 : ℝ)..1, g s ≠ 0 := by
    rcases lt_or_gt_of_ne h12 with hlt | hlt
    · have := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (a := 0) (b := 1)
        (f := g) (g := fun _ ↦ 0) zero_lt_one hgc continuousOn_const
        (fun s hs ↦ mul_nonpos_of_nonneg_of_nonpos (h0.flat.deriv_nonneg s (Ioc_subset_Icc_self hs))
          (sub_nonpos.mpr (S.lam_strictMono _ (h0.flat.mapsTo (Ioc_subset_Icc_self hs)) hlt).le))
        ⟨1 / 2, Ioo_subset_Icc_self hhalf, mul_neg_of_pos_of_neg (h0.flat.deriv_pos _ hhalf)
          (sub_neg.mpr (S.lam_strictMono _ hφh hlt))⟩
      simp only [intervalIntegral.integral_zero] at this
      exact this.ne
    · have := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (a := 0) (b := 1)
        (f := fun _ ↦ 0) (g := g) zero_lt_one continuousOn_const hgc
        (fun s hs ↦ mul_nonneg (h0.flat.deriv_nonneg s (Ioc_subset_Icc_self hs))
          (sub_nonneg.mpr (S.lam_strictMono _ (h0.flat.mapsTo (Ioc_subset_Icc_self hs)) hlt).le))
        ⟨1 / 2, Ioo_subset_Icc_self hhalf, mul_pos (h0.flat.deriv_pos _ hhalf)
          (sub_pos.mpr (S.lam_strictMono _ hφh hlt))⟩
      simp only [intervalIntegral.integral_zero] at this
      exact this.ne'
  set k : ℝ := (drift H S φ (fun _ ↦ 0) p₂ - drift H S φ (fun _ ↦ 0) p₁) / ∫ s in (0 : ℝ)..1, g s
  refine ⟨k, ?_⟩
  have hk : DriftHyp H S φ (fun _ ↦ k) w := { h0 with chi_smooth := contDiff_const }
  have hint : ∀ p, IntervalIntegrable (fun s ↦ deriv φ s * S.lam p (φ s)) volume 0 1 := fun p ↦
    (h0.flat.continuous_deriv.continuousOn.mul (S.continuousOn_lam_comp h0.flat p)).intervalIntegrable_of_Icc
      zero_le_one
  have hconst : ∀ p, ∫ s in (0 : ℝ)..1, deriv φ s * k * S.lam p (φ s) =
      k * ∫ s in (0 : ℝ)..1, deriv φ s * S.lam p (φ s) := fun p ↦ by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext s; ring
  have hgI : ∫ s in (0 : ℝ)..1, g s =
      (∫ s in (0 : ℝ)..1, deriv φ s * S.lam p₁ (φ s)) - ∫ s in (0 : ℝ)..1, deriv φ s * S.lam p₂ (φ s) := by
    rw [← intervalIntegral.integral_sub (hint p₁) (hint p₂)]
    congr 1; funext s; simp only [hg]; ring
  rw [drift_eq hk h0 p₁, drift_eq hk h0 p₂, hconst, hconst]
  have hkI : k * ∫ s in (0 : ℝ)..1, g s = drift H S φ (fun _ ↦ 0) p₂ - drift H S φ (fun _ ↦ 0) p₁ :=
    div_mul_cancel₀ _ hI
  rw [hgI] at hkI
  linarith

end RoundedClocksExt
