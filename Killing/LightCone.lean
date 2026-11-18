/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import Killing.WellLeak
public import UnitaryProducts.Prose.ShiftedEvolution

/-!
# A light cone in transition distance

`P₀ = 0 ⊆ P₁ ⊆ P₂ ⊆ ⋯` are the balls of transition distance `< m` around a state `v ∈ ran P₁`. The only bound on
the generator is on the *boundary hops*: `‖(1 − P_m) K P_m x‖ ≤ J(s) ‖(P_m − P_{m−1}) x‖` (one step out of the ball
only from its outer shell). Nothing is assumed about the size of `K` inside the shells: the diagonal (energies) may
be arbitrarily large, which is what replaces a bound on the Hamiltonian family.

`light_cone`: `‖(1 − P_j) U(b) v‖ ≤ (∫ₐᵇ J)^j / j! · ‖v‖`. The weight at transition distance `≥ j` after time `t` is at
most `(Jt)^j / j!`, so it is negligible outside the cone `j ≳ e J t`. Proof: `exit_flux` peels one shell, with the
confined evolution of `P_j K P_j` in place of `U`, and induction over `j` (the confined generator satisfies the same
boundary bounds). The time integral of `J (∫J)^{j−1}/(j−1)!` is `(∫J)^j / j!`.
-/

@[expose] public section

open Matrix Complex

noncomputable section

namespace Killing

open scoped Matrix.Norms.L2Operator
open Set MeasureTheory UnitaryProducts.Paper

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem evolution_restrict {H U : ℝ → 𝕄} {a b c : ℝ} (hU : IsEvolution H U a b) (hcb : c ≤ b) :
    IsEvolution H U a c := by
  obtain ⟨hUc, hUa, hUu, S, hS, hUd⟩ := hU
  have hsub : Icc a c ⊆ Icc a b := Icc_subset_Icc le_rfl hcb
  exact ⟨hUc.mono hsub, hUa, fun t ht ↦ hUu t (hsub ht), S, hS,
    fun t ht htS ↦ (hUd t (hsub ht) htS).mono hsub⟩

theorem regulated_restrict {H : ℝ → 𝕄} {a b c : ℝ} (hH : IsRegulated H a b) (hcb : c ≤ b) :
    IsRegulated H a c :=
  ⟨fun t ht ↦ hH.1 t ⟨ht.1, ht.2.trans_le hcb⟩, fun t ht ↦ hH.2 t ⟨ht.1, ht.2.trans hcb⟩⟩

theorem regulated_compress {K : ℝ → 𝕄} {a b : ℝ} (hK : IsRegulated K a b) (P : 𝕄) :
    IsRegulated (fun t ↦ P * K t * P) a b := by
  have hc : IsRegulated (fun _ ↦ P) a b :=
    UnitaryProducts.Prose.regulated_of_continuousOn continuousOn_const
  exact UnitaryProducts.Prose.regulated_mul (UnitaryProducts.Prose.regulated_mul hc hK) hc

/-- A Hermitian projection does not increase the Euclidean norm. -/
theorem en_proj_le {Q : 𝕄} (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) (x : Fin d → ℂ) : en (Q *ᵥ x) ≤ en x := by
  have h1 : (1 - Q).IsHermitian := (Matrix.isHermitian_one).sub hQ
  have h2 : (1 - Q) * (1 - Q) = 1 - Q := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hQQ]
    abel
  have h := proj_compl_le h1 h2 x
  rw [sub_sub_cancel, ← en_sq, ← en_sq] at h
  exact (pow_le_pow_iff_left₀ (en_nonneg _) (en_nonneg _) two_ne_zero).mp h

/-- The compressed generator `P_J K P_J` obeys the same boundary bounds as `K`. -/
theorem compress_boundary (P : ℕ → 𝕄) (hP : ∀ m, (P m).IsHermitian) (hPP : ∀ m, P m * P m = P m)
    (hnest : ∀ m l, m ≤ l → P l * P m = P m) {K : 𝕄} {Jv : ℝ}
    (hK : ∀ m x, 1 ≤ m → en (((1 - P m) * K * P m) *ᵥ x) ≤ Jv * en ((P m - P (m - 1)) *ᵥ x))
    (hJv : 0 ≤ Jv) (n : ℕ) :
    ∀ m x, 1 ≤ m → en (((1 - P m) * (P n * K * P n) * P m) *ᵥ x) ≤ Jv * en ((P m - P (m - 1)) *ᵥ x) := by
  have hnest' : ∀ m l, m ≤ l → P m * P l = P m := fun m l hml ↦ by
    have := congrArg Matrix.conjTranspose (hnest m l hml)
    rwa [Matrix.conjTranspose_mul, (hP m).eq, (hP l).eq] at this
  intro m x hm
  by_cases hmn : m ≤ n
  · have e : (1 - P m) * (P n * K * P n) * P m = P n * ((1 - P m) * K * P m) := by
      have h1 : (1 - P m) * P n = P n * (1 - P m) := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hnest' m n hmn, hnest m n hmn]
      calc (1 - P m) * (P n * K * P n) * P m = ((1 - P m) * P n) * K * (P n * P m) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [h1, hnest m n hmn]; simp only [Matrix.mul_assoc]
    rw [e, ← Matrix.mulVec_mulVec]
    exact (en_proj_le (hP n) (hPP n) _).trans (hK m x hm)
  · have e : (1 - P m) * (P n * K * P n) * P m = 0 := by
      have h1 : (1 - P m) * P n = 0 := by
        rw [Matrix.sub_mul, Matrix.one_mul, hnest n m (by omega), sub_self]
      calc (1 - P m) * (P n * K * P n) * P m = ((1 - P m) * P n) * K * P n * P m := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h1]; simp
    rw [e, Matrix.zero_mulVec]
    simpa [en] using mul_nonneg hJv (en_nonneg ((P m - P (m - 1)) *ᵥ x))

/-- **Light cone in transition distance.** -/
theorem light_cone (P : ℕ → 𝕄) (hP : ∀ m, (P m).IsHermitian) (hPP : ∀ m, P m * P m = P m)
    (hnest : ∀ m l, m ≤ l → P l * P m = P m) (hP0 : P 0 = 0) {J : ℝ → ℝ} (hJc : Continuous J)
    (hJ0 : ∀ s, 0 ≤ J s) {v : Fin d → ℂ} (hv : ∀ m, 1 ≤ m → P m *ᵥ v = v) :
    ∀ j : ℕ, ∀ {a b : ℝ}, a ≤ b → ∀ {K U : ℝ → 𝕄}, (∀ t ∈ Icc a b, (K t).IsHermitian) →
      IsRegulated K a b → IsEvolution K U a b →
      (∀ m s x, 1 ≤ m → en (((1 - P m) * K s * P m) *ᵥ x) ≤ J s * en ((P m - P (m - 1)) *ᵥ x)) →
      en ((1 - P j) *ᵥ (U b *ᵥ v)) ≤ (∫ s in a..b, J s) ^ j / (j.factorial : ℝ) * en v := by
  have hnest' : ∀ m l, m ≤ l → P m * P l = P m := fun m l hml ↦ by
    have := congrArg Matrix.conjTranspose (hnest m l hml)
    rwa [Matrix.conjTranspose_mul, (hP m).eq, (hP l).eq] at this
  have hJi : ∀ a b : ℝ, IntervalIntegrable J volume a b := fun a b ↦ hJc.intervalIntegrable a b
  intro j
  induction j with
  | zero =>
    intro a b hab K U _ _ hU _
    have hUu : star (U b) * U b = 1 := hU.2.2.1 b ⟨hab, le_rfl⟩
    simp [hP0, en_unitary hUu]
  | succ j ih =>
    intro a b hab K U hKh hKr hU hK
    set Pj := P (j + 1)
    obtain ⟨W, hW, -⟩ := UnitaryProducts.Paper.exists_unique_evolution_interval (fun t ↦ Pj * K t * Pj) a b hab
      (fun t ht ↦ by
        have := hKh t ht
        unfold Matrix.IsHermitian at this
        show (Pj * K t * Pj)ᴴ = Pj * K t * Pj
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (hP _).eq, this]
        exact (Matrix.mul_assoc _ _ _).symm)
      (regulated_compress hKr Pj)
    have hvP : Pj *ᵥ v = v := hv (j + 1) (by omega)
    have hflux := exit_flux hab hKr hU (hP (j + 1)) (hPP (j + 1)) hW hvP
    rw [← en_sq, ← en_sq] at hflux
    have h1 := (pow_le_pow_iff_left₀ (en_nonneg _) (en_nonneg _) two_ne_zero).mp hflux
    have hUc : ContinuousOn (fun t ↦ star (U t)) (uIcc a b) := by rw [uIcc_of_le hab]; exact hU.1.star
    have hWc : ContinuousOn W (uIcc a b) := by rw [uIcc_of_le hab]; exact hW.1
    have hMi : IntervalIntegrable (fun t ↦ star (U t) * (I • ((1 - Pj) * K t * Pj * W t * Pj))) volume a b :=
      ((((((hKr.intervalIntegrable_on hab).continuousOn_mul (continuousOn_const (c := 1 - Pj))).mul_continuousOn
        (continuousOn_const (c := Pj))).mul_continuousOn hWc).mul_continuousOn
        (continuousOn_const (c := Pj))).smul I).continuousOn_mul hUc
    have h2 := en_integral_le hab hMi v
    set F : ℝ → ℝ := fun s ↦ ∫ u in a..s, J u
    have hF : ∀ s, HasDerivAt F (J s) s := fun s ↦
      intervalIntegral.integral_hasDerivAt_right (hJi a s) (hJc.stronglyMeasurableAtFilter _ _)
        hJc.continuousAt
    have hFc : Continuous F := continuous_iff_continuousAt.2 fun s ↦ (hF s).continuousAt
    have hpt : ∀ s ∈ Icc a b, en ((star (U s) * (I • ((1 - Pj) * K s * Pj * W s * Pj))) *ᵥ v) ≤
        J s * (F s ^ j / (j.factorial : ℝ) * en v) := by
      intro s hs
      have hUu : star (star (U s)) * star (U s) = 1 := by
        rw [star_star]; exact mul_eq_one_comm.mp (hU.2.2.1 s hs)
      have e : ((1 - Pj) * K s * Pj * W s * Pj) *ᵥ v = ((1 - Pj) * K s * Pj) *ᵥ (W s *ᵥ v) := by
        conv_rhs => rw [← hvP]
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [← Matrix.mulVec_mulVec, en_unitary hUu, Matrix.smul_mulVec, en_smul_I, e]
      refine (hK (j + 1) s _ (by omega)).trans (mul_le_mul_of_nonneg_left ?_ (hJ0 s))
      rw [Nat.add_sub_cancel]
      have hD : (Pj - P j) = (Pj - P j) * (1 - P j) := by
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hPP j, hnest j (j + 1) (by omega), sub_self,
          sub_zero]
      have hDh : (Pj - P j).IsHermitian := (hP (j + 1)).sub (hP j)
      have hDD : (Pj - P j) * (Pj - P j) = Pj - P j := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPP (j + 1), hnest j (j + 1) (by omega),
          hnest' j (j + 1) (by omega), hPP j]
        abel
      rw [hD, ← Matrix.mulVec_mulVec]
      refine (en_proj_le hDh hDD _).trans ?_
      exact ih hs.1 (fun t ht ↦ by
          have := hKh t ⟨ht.1, ht.2.trans hs.2⟩
          unfold Matrix.IsHermitian at this
          show (Pj * K t * Pj)ᴴ = Pj * K t * Pj
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (hP _).eq, this]
          exact (Matrix.mul_assoc _ _ _).symm)
        (regulated_restrict (regulated_compress hKr Pj) hs.2) (evolution_restrict hW hs.2)
        (fun m t x hm ↦ compress_boundary P hP hPP hnest (fun m x hm ↦ hK m t x hm) (hJ0 t) (j + 1) m x hm)
    have hint1 : IntervalIntegrable
        (fun s ↦ en ((star (U s) * (I • ((1 - Pj) * K s * Pj * W s * Pj))) *ᵥ v)) volume a b :=
      IntervalIntegrable.norm (⟨(evalL v).integrable_comp hMi.1, (evalL v).integrable_comp hMi.2⟩ :
        IntervalIntegrable (fun s ↦ evalL v (star (U s) * (I • ((1 - Pj) * K s * Pj * W s * Pj)))) volume a b)
    have hint2 : IntervalIntegrable (fun s ↦ J s * (F s ^ j / (j.factorial : ℝ) * en v)) volume a b :=
      (hJc.mul (((hFc.pow j).div_const _).mul continuous_const)).intervalIntegrable a b
    have h3 := intervalIntegral.integral_mono_on hab hint1 hint2 hpt
    have hG : ∀ s ∈ uIcc a b, HasDerivAt (fun s ↦ F s ^ (j + 1) / ((j + 1).factorial : ℝ) * en v)
        (J s * (F s ^ j / (j.factorial : ℝ) * en v)) s := fun s _ ↦ by
      convert (((hF s).pow (j + 1)).div_const (((j + 1).factorial : ℝ))).mul_const (en v) using 1
      rw [Nat.factorial_succ]; push_cast
      have : (j.factorial : ℝ) ≠ 0 := by positivity
      field_simp
    have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint2
    have hFa : F a = 0 := intervalIntegral.integral_same
    rw [h4, hFa] at h3
    simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow, zero_div,
      zero_mul, sub_zero] at h3
    exact h1.trans (h2.trans h3)


/-- **Truncation error.** Discarding everything at transition distance `≥ j + 1` (evolving with the compressed
generator `P_{j+1} K P_{j+1}`) costs at most `(∫ J)^{j+1}/(j+1)!`:
`‖U(b) v − P_{j+1} W(b) v‖ ≤ (∫ₐᵇ J)^{j+1}/(j+1)! · ‖v‖`. -/
theorem truncation_error (P : ℕ → 𝕄) (hP : ∀ m, (P m).IsHermitian) (hPP : ∀ m, P m * P m = P m)
    (hnest : ∀ m l, m ≤ l → P l * P m = P m) (hP0 : P 0 = 0) {J : ℝ → ℝ} (hJc : Continuous J)
    (hJ0 : ∀ s, 0 ≤ J s) {v : Fin d → ℂ} (hv : ∀ m, 1 ≤ m → P m *ᵥ v = v) (j : ℕ) {a b : ℝ} (hab : a ≤ b)
    {K U W : ℝ → 𝕄} (hKh : ∀ t ∈ Icc a b, (K t).IsHermitian) (hKr : IsRegulated K a b)
    (hU : IsEvolution K U a b) (hW : IsEvolution (fun t ↦ P (j + 1) * K t * P (j + 1)) W a b)
    (hK : ∀ m s x, 1 ≤ m → en (((1 - P m) * K s * P m) *ᵥ x) ≤ J s * en ((P m - P (m - 1)) *ᵥ x)) :
    en (U b *ᵥ v - P (j + 1) *ᵥ (W b *ᵥ v)) ≤
      (∫ s in a..b, J s) ^ (j + 1) / ((j + 1).factorial : ℝ) * en v := by
  have hnest' : ∀ m l, m ≤ l → P m * P l = P m := fun m l hml ↦ by
    have := congrArg Matrix.conjTranspose (hnest m l hml)
    rwa [Matrix.conjTranspose_mul, (hP m).eq, (hP l).eq] at this
  have hJi : ∀ a b : ℝ, IntervalIntegrable J volume a b := fun a b ↦ hJc.intervalIntegrable a b
  set Pj := P (j + 1)
  have hvP : Pj *ᵥ v = v := hv (j + 1) (by omega)
  obtain ⟨hWc0, hWa, hWu, S, hS, hWd⟩ := hW
  have hYc : ContinuousOn (fun t ↦ Pj * W t * Pj) (Icc a b) :=
    (continuousOn_const.mul hWc0).mul continuousOn_const
  have hYd : ∀ t ∈ Ioo a b, t ∉ S →
      HasDerivAt (fun t ↦ Pj * W t * Pj) (Pj * (-I • (Pj * K t * Pj * W t)) * Pj) t := fun t ht htS ↦ by
    have h := (hWd t (Ioo_subset_Icc_self ht) htS).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    exact (h.const_mul Pj).mul_const Pj
  have hKi := hKr.intervalIntegrable_on hab
  have hWc' : ContinuousOn W (uIcc a b) := by rw [uIcc_of_le hab]; exact hWc0
  have hYdi : IntervalIntegrable (fun t ↦ Pj * (-I • (Pj * K t * Pj * W t)) * Pj) volume a b :=
    ((((((hKi.continuousOn_mul (continuousOn_const (c := Pj))).mul_continuousOn
      (continuousOn_const (c := Pj))).mul_continuousOn hWc').smul (-I)).continuousOn_mul
      (continuousOn_const (c := Pj))).mul_continuousOn (continuousOn_const (c := Pj)))
  have hid := propagator_trial hab hKr hU hYc hS hYd hYdi v
  have hW : IsEvolution (fun t ↦ Pj * K t * Pj) W a b := ⟨hWc0, hWa, hWu, S, hS, hWd⟩
  have hL : (U b * (Pj * W a * Pj) - Pj * W b * Pj) *ᵥ v = U b *ᵥ v - Pj *ᵥ (W b *ᵥ v) := by
    rw [hWa, Matrix.mul_one, hPP (j + 1), Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hvP]
    congr 1
    rw [← Matrix.mulVec_mulVec, hvP, ← Matrix.mulVec_mulVec]
  have hR : (∫ t in a..b, star (U t) * (I • (K t * (Pj * W t * Pj)) + Pj * (-I • (Pj * K t * Pj * W t)) * Pj)) =
      ∫ t in a..b, star (U t) * (I • ((1 - Pj) * K t * Pj * W t * Pj)) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    congr 1
    have hPj : Pj * Pj = Pj := hPP (j + 1)
    have e1 : Pj * (-I • (Pj * K t * Pj * W t)) * Pj = -I • (Pj * K t * Pj * W t * Pj) := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      simp only [← Matrix.mul_assoc, hPj]
    rw [e1, Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, smul_sub, neg_smul]
    simp only [Matrix.mul_assoc]
    abel
  rw [hL, hR] at hid
  have h1 := hid
  have hUc : ContinuousOn (fun t ↦ star (U t)) (uIcc a b) := by rw [uIcc_of_le hab]; exact hU.1.star
  have hWc : ContinuousOn W (uIcc a b) := by rw [uIcc_of_le hab]; exact hW.1
  have hMi : IntervalIntegrable (fun t ↦ star (U t) * (I • ((1 - Pj) * K t * Pj * W t * Pj))) volume a b :=
    ((((((hKr.intervalIntegrable_on hab).continuousOn_mul (continuousOn_const (c := 1 - Pj))).mul_continuousOn
      (continuousOn_const (c := Pj))).mul_continuousOn hWc).mul_continuousOn
      (continuousOn_const (c := Pj))).smul I).continuousOn_mul hUc
  have h2 := en_integral_le hab hMi v
  set F : ℝ → ℝ := fun s ↦ ∫ u in a..s, J u
  have hF : ∀ s, HasDerivAt F (J s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hJi a s) (hJc.stronglyMeasurableAtFilter _ _)
      hJc.continuousAt
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun s ↦ (hF s).continuousAt
  have hpt : ∀ s ∈ Icc a b, en ((star (U s) * (I • ((1 - Pj) * K s * Pj * W s * Pj))) *ᵥ v) ≤
      J s * (F s ^ j / (j.factorial : ℝ) * en v) := by
    intro s hs
    have hUu : star (star (U s)) * star (U s) = 1 := by
      rw [star_star]; exact mul_eq_one_comm.mp (hU.2.2.1 s hs)
    have e : ((1 - Pj) * K s * Pj * W s * Pj) *ᵥ v = ((1 - Pj) * K s * Pj) *ᵥ (W s *ᵥ v) := by
      conv_rhs => rw [← hvP]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [← Matrix.mulVec_mulVec, en_unitary hUu, Matrix.smul_mulVec, en_smul_I, e]
    refine (hK (j + 1) s _ (by omega)).trans (mul_le_mul_of_nonneg_left ?_ (hJ0 s))
    rw [Nat.add_sub_cancel]
    have hD : (Pj - P j) = (Pj - P j) * (1 - P j) := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hPP j, hnest j (j + 1) (by omega), sub_self,
        sub_zero]
    have hDh : (Pj - P j).IsHermitian := (hP (j + 1)).sub (hP j)
    have hDD : (Pj - P j) * (Pj - P j) = Pj - P j := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPP (j + 1), hnest j (j + 1) (by omega),
        hnest' j (j + 1) (by omega), hPP j]
      abel
    rw [hD, ← Matrix.mulVec_mulVec]
    refine (en_proj_le hDh hDD _).trans ?_
    exact light_cone P hP hPP hnest hP0 hJc hJ0 hv j hs.1 (fun t ht ↦ by
        have := hKh t ⟨ht.1, ht.2.trans hs.2⟩
        unfold Matrix.IsHermitian at this
        show (Pj * K t * Pj)ᴴ = Pj * K t * Pj
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (hP _).eq, this]
        exact (Matrix.mul_assoc _ _ _).symm)
      (regulated_restrict (regulated_compress hKr Pj) hs.2) (evolution_restrict hW hs.2)
      (fun m t x hm ↦ compress_boundary P hP hPP hnest (fun m x hm ↦ hK m t x hm) (hJ0 t) (j + 1) m x hm)
  have hint1 : IntervalIntegrable
      (fun s ↦ en ((star (U s) * (I • ((1 - Pj) * K s * Pj * W s * Pj))) *ᵥ v)) volume a b :=
    IntervalIntegrable.norm (⟨(evalL v).integrable_comp hMi.1, (evalL v).integrable_comp hMi.2⟩ :
      IntervalIntegrable (fun s ↦ evalL v (star (U s) * (I • ((1 - Pj) * K s * Pj * W s * Pj)))) volume a b)
  have hint2 : IntervalIntegrable (fun s ↦ J s * (F s ^ j / (j.factorial : ℝ) * en v)) volume a b :=
    (hJc.mul (((hFc.pow j).div_const _).mul continuous_const)).intervalIntegrable a b
  have h3 := intervalIntegral.integral_mono_on hab hint1 hint2 hpt
  have hG : ∀ s ∈ uIcc a b, HasDerivAt (fun s ↦ F s ^ (j + 1) / ((j + 1).factorial : ℝ) * en v)
      (J s * (F s ^ j / (j.factorial : ℝ) * en v)) s := fun s _ ↦ by
    convert (((hF s).pow (j + 1)).div_const (((j + 1).factorial : ℝ))).mul_const (en v) using 1
    rw [Nat.factorial_succ]; push_cast
    have : (j.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint2
  have hFa : F a = 0 := intervalIntegral.integral_same
  rw [h4, hFa] at h3
  simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow, zero_div,
    zero_mul, sub_zero] at h3
  exact h1.le.trans (h2.trans h3)


end Killing
