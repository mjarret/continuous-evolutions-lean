/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersApproxInverseJetSpec

/-!
# Extension of interval data (target H5 (d), interval-only targets)

A function `R` that is `C^∞` on `[0, 1]` with every derivative (within `[0, 1]`) zero at `0` and at `1` extends
by zero to a `C^∞` function on `ℝ`, whose derivatives are the zero extensions of the derivatives of `R`
(`contDiff_zext`, `iteratedDeriv_zext`).
-/

@[expose] public section

open scoped BigOperators Topology ContDiff Nat NNReal
open Set Filter

noncomputable section

namespace RoundedClocksExt

section FlatExt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
/-- The zero extension of `R` off `[0, 1]`. -/
def zext (R : ℝ → E) : ℝ → E := fun s ↦ if s ∈ Icc (0 : ℝ) 1 then R s else 0

/-- `R` is `C^∞` on `[0, 1]` and every derivative within `[0, 1]` vanishes at both ends. -/
def FlatEnds (R : ℝ → E) : Prop :=
  ContDiffOn ℝ ∞ R (Icc 0 1) ∧ ∀ k, iteratedDerivWithin k R (Icc 0 1) 0 = 0 ∧
    iteratedDerivWithin k R (Icc 0 1) 1 = 0

theorem zext_of_mem {R : ℝ → E} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : zext R s = R s := by
  simp [zext, hs]

theorem zext_of_notMem {R : ℝ → E} {s : ℝ} (hs : s ∉ Icc (0 : ℝ) 1) : zext R s = 0 := by
  simp [zext, hs]

theorem FlatEnds.derivW {R : ℝ → E} (h : FlatEnds R) : FlatEnds (derivWithin R (Icc 0 1)) := by
  refine ⟨h.1.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp), fun k ↦ ?_⟩
  rw [← iteratedDerivWithin_succ', ← iteratedDerivWithin_succ']
  exact h.2 (k + 1)

theorem FlatEnds.hasDerivAt {R : ℝ → E} (h : FlatEnds R) (s : ℝ) :
    HasDerivAt (zext R) (zext (derivWithin R (Icc 0 1)) s) s := by
  have hd : DifferentiableOn ℝ R (Icc 0 1) := h.1.differentiableOn (by simp)
  have hR0 : R 0 = 0 := by simpa using (h.2 0).1
  have hR1 : R 1 = 0 := by simpa using (h.2 0).2
  have hD0 : derivWithin R (Icc 0 1) 0 = 0 := by simpa using (h.2 1).1
  have hD1 : derivWithin R (Icc 0 1) 1 = 0 := by simpa using (h.2 1).2
  have hw : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt R (derivWithin R (Icc 0 1) x) (Icc 0 1) x :=
    fun x hx ↦ (hd x hx).hasDerivWithinAt
  have hout : ∀ x : ℝ, (x < 0 ∨ 1 < x) → x ∉ Icc (0 : ℝ) 1 := by
    rintro x (hx | hx) ⟨h0, h1⟩ <;> linarith
  have hzero : ∀ x : ℝ, (x < 0 ∨ 1 < x) → HasDerivAt (zext R) (zext (derivWithin R (Icc 0 1)) x) x := by
    intro x hx
    rw [zext_of_notMem (hout x hx)]
    refine (hasDerivAt_const x (0 : E)).congr_of_eventuallyEq ?_
    rcases hx with hx | hx
    · filter_upwards [Iio_mem_nhds hx] with y hy
      exact zext_of_notMem (hout y (Or.inl hy))
    · filter_upwards [Ioi_mem_nhds hx] with y hy
      exact zext_of_notMem (hout y (Or.inr hy))
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · exact hzero s (Or.inl hs)
  · rw [zext_of_mem ⟨le_rfl, zero_le_one⟩, hD0]
    have hl : HasDerivWithinAt (zext R) 0 (Iic 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : E)).congr (fun x hx ↦ ?_)
        (by rw [zext_of_mem ⟨le_rfl, zero_le_one⟩, hR0])
      rcases (show x ≤ 0 from hx).lt_or_eq with hx | rfl
      · exact zext_of_notMem (hout x (Or.inl hx))
      · rw [zext_of_mem ⟨le_rfl, zero_le_one⟩, hR0]
    have hr : HasDerivWithinAt (zext R) 0 (Ici 0) 0 := by
      have h1 : HasDerivWithinAt R 0 (Icc 0 1) 0 := hD0 ▸ hw 0 ⟨le_rfl, zero_le_one⟩
      have h2 : HasDerivWithinAt R 0 (Ici 0) 0 :=
        h1.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one)
      refine h2.congr_of_eventuallyEq ?_ (zext_of_mem ⟨le_rfl, zero_le_one⟩)
      filter_upwards [Icc_mem_nhdsGE (zero_lt_one : (0 : ℝ) < 1)] with x hx
      exact zext_of_mem hx
    have := hl.union hr
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · rcases lt_trichotomy s 1 with hs1 | rfl | hs1
    · have hn : Icc (0 : ℝ) 1 ∈ 𝓝 s := Icc_mem_nhds hs hs1
      have hda : HasDerivAt R (derivWithin R (Icc 0 1) s) s :=
        (hw s ⟨hs.le, hs1.le⟩).hasDerivAt hn
      rw [zext_of_mem ⟨hs.le, hs1.le⟩]
      refine hda.congr_of_eventuallyEq ?_
      filter_upwards [hn] with x hx
      exact zext_of_mem hx
    · rw [zext_of_mem ⟨zero_le_one, le_rfl⟩, hD1]
      have hr : HasDerivWithinAt (zext R) 0 (Ici 1) 1 := by
        refine (hasDerivWithinAt_const (1 : ℝ) (Ici 1) (0 : E)).congr (fun x hx ↦ ?_)
          (by rw [zext_of_mem ⟨zero_le_one, le_rfl⟩, hR1])
        rcases (show 1 ≤ x from hx).lt_or_eq with hx | rfl
        · exact zext_of_notMem (hout x (Or.inr hx))
        · rw [zext_of_mem ⟨zero_le_one, le_rfl⟩, hR1]
      have hl : HasDerivWithinAt (zext R) 0 (Iic 1) 1 := by
        have h1 : HasDerivWithinAt R 0 (Icc 0 1) 1 := hD1 ▸ hw 1 ⟨zero_le_one, le_rfl⟩
        have h2 : HasDerivWithinAt R 0 (Iic 1) 1 :=
          h1.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE zero_lt_one)
        refine h2.congr_of_eventuallyEq ?_ (zext_of_mem ⟨zero_le_one, le_rfl⟩)
        filter_upwards [Icc_mem_nhdsLE (zero_lt_one : (0 : ℝ) < 1)] with x hx
        exact zext_of_mem hx
      have := hl.union hr
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
    · exact hzero s (Or.inr hs1)

theorem FlatEnds.deriv_zext {R : ℝ → E} (h : FlatEnds R) :
    deriv (zext R) = zext (derivWithin R (Icc 0 1)) :=
  funext fun s ↦ (h.hasDerivAt s).deriv

theorem contDiff_zext_nat : ∀ n : ℕ, ∀ {R : ℝ → E}, FlatEnds R → ContDiff ℝ n (zext R) := by
  intro n
  induction n with
  | zero =>
    intro R h
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun s ↦ (h.hasDerivAt s).continuousAt)
  | succ n ih =>
    intro R h
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast, contDiff_succ_iff_deriv]
    refine ⟨fun s ↦ (h.hasDerivAt s).differentiableAt, by simp, ?_⟩
    rw [h.deriv_zext]
    exact ih h.derivW

theorem contDiff_zext {R : ℝ → E} (h : FlatEnds R) : ContDiff ℝ ∞ (zext R) :=
  contDiff_infty.2 fun n ↦ contDiff_zext_nat n h

theorem iteratedDeriv_zext : ∀ k : ℕ, ∀ {R : ℝ → E}, FlatEnds R →
    iteratedDeriv k (zext R) = zext (iteratedDerivWithin k R (Icc 0 1)) := by
  intro k
  induction k with
  | zero => intro R _; simp
  | succ k ih =>
    intro R h
    rw [iteratedDeriv_succ', h.deriv_zext, ih h.derivW]
    funext s
    simp only [zext]
    split_ifs
    · rw [iteratedDerivWithin_succ']
    · rfl

end FlatExt

section Borel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The bump `ψ`: `1` on `[−1/2, 1/2]`, support `(−1, 1)`. -/
def borBump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- `φ_m(x) = x^m ψ(x)`. -/
def borPhi (m : ℕ) (x : ℝ) : ℝ := x ^ m * borBump x

theorem contDiff_borPhi (m : ℕ) : ContDiff ℝ ∞ (borPhi m) :=
  (contDiff_id.pow m).mul borBump.contDiff

theorem exists_bound_borPhi (m k : ℕ) : ∃ N, ∀ x, ‖iteratedFDeriv ℝ k (borPhi m) x‖ ≤ N := by
  have hcs : HasCompactSupport (borPhi m) :=
    HasCompactSupport.mul_left (f := fun x : ℝ ↦ x ^ m) borBump.hasCompactSupport
  exact ((contDiff_borPhi m).continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
    (hcs.iteratedFDeriv k)

/-- A bound for `‖φ_m^{(k)}‖` on `ℝ`. -/
def borN (m k : ℕ) : ℝ := |(exists_bound_borPhi m k).choose|

theorem borN_nonneg (m k : ℕ) : 0 ≤ borN m k := abs_nonneg _

theorem borN_le (m k : ℕ) (x : ℝ) : ‖iteratedDeriv k (borPhi m) x‖ ≤ borN m k := by
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact ((exists_bound_borPhi m k).choose_spec x).trans (le_abs_self _)

/-- The scale `ε_m ≤ 1/2`, small enough that the `m`-th term is at most `2^{-m}` in `C^k` for `k < m`. -/
def borEps (A : ℕ → ℝ≥0) (m : ℕ) : ℝ :=
  min (1 / 2) ((1 / 2) ^ m / ((1 + A m) * (1 + ∑ k ∈ Finset.range m, borN m k)))

theorem borS_pos (m : ℕ) : 0 < 1 + ∑ k ∈ Finset.range m, borN m k := by
  have := Finset.sum_nonneg (fun k (_ : k ∈ Finset.range m) ↦ borN_nonneg m k); linarith

theorem borEps_pos (A : ℕ → ℝ≥0) (m : ℕ) : 0 < borEps A m := by
  have := borS_pos m
  unfold borEps
  exact lt_min (by norm_num) (by positivity)

theorem borEps_le (A : ℕ → ℝ≥0) (m : ℕ) : borEps A m ≤ 1 / 2 := min_le_left _ _

/-- The `m`-th Borel term `(ε_m^m/m!) φ_m(s/ε_m) c_m`, equal to `s^m/m! · c_m` for `|s| ≤ ε_m/2`. -/
def borTerm (A : ℕ → ℝ≥0) (c : ℕ → E) (m : ℕ) (s : ℝ) : E :=
  (borEps A m ^ m / m ! * borPhi m ((borEps A m)⁻¹ * s)) • c m

/-- **The Borel function** `B(s) = Σ_m (ε_m^m/m!) φ_m(s/ε_m) c_m`. -/
def borel (A : ℕ → ℝ≥0) (c : ℕ → E) (s : ℝ) : E := ∑' m, borTerm A c m s

theorem contDiff_borTerm (A : ℕ → ℝ≥0) (c : ℕ → E) (m : ℕ) : ContDiff ℝ ∞ (borTerm A c m) :=
  (contDiff_const.mul ((contDiff_borPhi m).comp (contDiff_const.mul contDiff_id))).smul contDiff_const

theorem iteratedDeriv_borTerm (A : ℕ → ℝ≥0) (c : ℕ → E) (m k : ℕ) (s : ℝ) :
    iteratedDeriv k (borTerm A c m) s =
      (borEps A m ^ m / m ! * ((borEps A m)⁻¹ ^ k *
        iteratedDeriv k (borPhi m) ((borEps A m)⁻¹ * s))) • c m := by
  have h1 : ContDiff ℝ ∞ (fun s ↦ borPhi m ((borEps A m)⁻¹ * s)) :=
    (contDiff_borPhi m).comp (contDiff_const.mul contDiff_id)
  have h2 : ContDiff ℝ ∞ (fun s ↦ borEps A m ^ m / m ! * borPhi m ((borEps A m)⁻¹ * s)) :=
    contDiff_const.mul h1
  unfold borTerm
  rw [iteratedDeriv_smul_const (h2.contDiffAt.of_le (by exact_mod_cast le_top)),
    iteratedDeriv_const_mul _ (h1.contDiffAt.of_le (by exact_mod_cast le_top)),
    iteratedDeriv_comp_const_mul ((contDiff_borPhi m).of_le (by exact_mod_cast le_top))]

/-- The uniform bound on the `k`-th derivative of the `m`-th term. -/
def borV (A : ℕ → ℝ≥0) (k m : ℕ) : ℝ :=
  A m * (borEps A m ^ m / m ! * ((borEps A m)⁻¹ ^ k * borN m k))

theorem borV_nonneg (A : ℕ → ℝ≥0) (k m : ℕ) : 0 ≤ borV A k m := by
  have := borEps_pos A m
  have := borN_nonneg m k
  unfold borV
  positivity

theorem norm_iteratedFDeriv_borTerm_le {A : ℕ → ℝ≥0} {c : ℕ → E} (hc : ∀ m, ‖c m‖ ≤ A m) (k m : ℕ)
    (s : ℝ) : ‖iteratedFDeriv ℝ k (borTerm A c m) s‖ ≤ borV A k m := by
  have hε := borEps_pos A m
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_borTerm, norm_smul, borV, mul_comm]
  refine mul_le_mul (hc m) ?_ (norm_nonneg _) (NNReal.coe_nonneg _)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  gcongr
  exact borN_le m k _

theorem borV_le_of_lt (A : ℕ → ℝ≥0) {k m : ℕ} (hkm : k < m) : borV A k m ≤ (1 / 2) ^ m := by
  set ε := borEps A m with hεdef
  set S := 1 + ∑ j ∈ Finset.range m, borN m j with hSdef
  have hε : 0 < ε := borEps_pos A m
  have hε1 : ε ≤ 1 := (borEps_le A m).trans (by norm_num)
  have hS : 0 < S := borS_pos m
  have hNS : borN m k ≤ S := by
    have := Finset.single_le_sum (f := fun j ↦ borN m j) (fun j _ ↦ borN_nonneg m j)
      (Finset.mem_range.2 hkm)
    simp only at this
    linarith
  have hεS : ε * ((1 + A m) * S) ≤ (1 / 2) ^ m := by
    have h : ε ≤ (1 / 2) ^ m / ((1 + A m) * S) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at h
  have hpow : ε ^ m * (ε⁻¹) ^ k ≤ ε := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), ← pow_succ']
    exact pow_le_pow_of_le_one hε.le hε1 (by omega)
  have hfac : (1 : ℝ) ≤ m ! := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero m)
  have hA : (0 : ℝ) ≤ A m := NNReal.coe_nonneg _
  have hN : 0 ≤ borN m k := borN_nonneg m k
  calc borV A k m = A m * borN m k * (ε ^ m * (ε⁻¹) ^ k) / m ! := by
        rw [borV, ← hεdef]; field_simp
    _ ≤ A m * borN m k * (ε ^ m * (ε⁻¹) ^ k) := div_le_self (by positivity) hfac
    _ ≤ A m * S * ε := by gcongr
    _ ≤ ε * ((1 + A m) * S) := by nlinarith
    _ ≤ (1 / 2) ^ m := hεS

theorem summable_borV (A : ℕ → ℝ≥0) (k : ℕ) : Summable (borV A k) := by
  refine (summable_nat_add_iff (k + 1)).1 ?_
  refine Summable.of_nonneg_of_le (fun n ↦ borV_nonneg A k _) (fun n ↦ ?_)
    (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  refine (borV_le_of_lt A (by omega)).trans ?_
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

/-- The derivative bounds of the Borel function: they depend on `A` only. -/
def borA (A : ℕ → ℝ≥0) (k : ℕ) : ℝ := ∑' m, borV A k m

theorem contDiff_borel {A : ℕ → ℝ≥0} {c : ℕ → E} (hc : ∀ m, ‖c m‖ ≤ A m) :
    ContDiff ℝ ∞ (borel A c) :=
  contDiff_tsum (N := ⊤) (fun m ↦ contDiff_borTerm A c m) (fun k _ ↦ summable_borV A k)
    (fun k m s _ ↦ norm_iteratedFDeriv_borTerm_le hc k m s)

theorem iteratedFDeriv_borel {A : ℕ → ℝ≥0} {c : ℕ → E} (hc : ∀ m, ‖c m‖ ≤ A m) (k : ℕ) (s : ℝ) :
    iteratedFDeriv ℝ k (borel A c) s = ∑' m, iteratedFDeriv ℝ k (borTerm A c m) s :=
  iteratedFDeriv_tsum_apply (N := ⊤) (fun m ↦ contDiff_borTerm A c m) (fun k _ ↦ summable_borV A k)
    (fun k m s _ ↦ norm_iteratedFDeriv_borTerm_le hc k m s) (by exact_mod_cast le_top) s

theorem norm_iteratedFDeriv_borel_le {A : ℕ → ℝ≥0} {c : ℕ → E} (hc : ∀ m, ‖c m‖ ≤ A m) (k : ℕ)
    (s : ℝ) : ‖iteratedFDeriv ℝ k (borel A c) s‖ ≤ borA A k := by
  rw [iteratedFDeriv_borel hc]
  exact tsum_of_norm_bounded (summable_borV A k).hasSum fun m ↦ norm_iteratedFDeriv_borTerm_le hc k m s

theorem norm_iteratedDeriv_borel_le {A : ℕ → ℝ≥0} {c : ℕ → E} (hc : ∀ m, ‖c m‖ ≤ A m) (k : ℕ)
    (s : ℝ) : ‖iteratedDeriv k (borel A c) s‖ ≤ borA A k := by
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact norm_iteratedFDeriv_borel_le hc k s

/-- Each term vanishes for `|s| ≥ 1/2`. -/
theorem borTerm_eq_zero (A : ℕ → ℝ≥0) (c : ℕ → E) (m : ℕ) {s : ℝ} (hs : 1 / 2 ≤ |s|) :
    borTerm A c m s = 0 := by
  have hε := borEps_pos A m
  have hε2 := borEps_le A m
  have h1 : 1 ≤ |(borEps A m)⁻¹ * s| := by
    rw [abs_mul, abs_inv, abs_of_pos hε, inv_mul_eq_div, le_div_iff₀ hε]; linarith
  have h0 : borBump ((borEps A m)⁻¹ * s) = 0 :=
    borBump.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact h1)
  simp [borTerm, borPhi, h0]

theorem borel_eq_zero (A : ℕ → ℝ≥0) (c : ℕ → E) {s : ℝ} (hs : 1 / 2 ≤ |s|) : borel A c s = 0 := by
  simp [borel, borTerm_eq_zero A c _ hs]

theorem iteratedDeriv_borel_eq_zero (A : ℕ → ℝ≥0) (c : ℕ → E) (k : ℕ) {s : ℝ} (hs : 1 / 2 < |s|) :
    iteratedDeriv k (borel A c) s = 0 := by
  have hz : borel A c =ᶠ[𝓝 s] fun _ ↦ (0 : E) := by
    have : {x : ℝ | 1 / 2 < |x|} ∈ 𝓝 s := isOpen_lt continuous_const continuous_abs |>.mem_nhds hs
    filter_upwards [this] with x hx
    exact borel_eq_zero A c (le_of_lt hx)
  rw [hz.iteratedDeriv_eq, iteratedDeriv_const]
  split_ifs <;> rfl

/-- Near `0` the `m`-th term is the monomial `s^m/m! · c_m`. -/
theorem borTerm_eventually (A : ℕ → ℝ≥0) (c : ℕ → E) (m : ℕ) :
    borTerm A c m =ᶠ[𝓝 0] fun s ↦ (s ^ m / m !) • c m := by
  have hε := borEps_pos A m
  have hb : Metric.ball (0 : ℝ) (borEps A m / 2) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds _ (by positivity)
  filter_upwards [hb] with s hs
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
  have h1 : borBump ((borEps A m)⁻¹ * s) = 1 := by
    refine borBump.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_mul, abs_inv, abs_of_pos hε,
      inv_mul_eq_div, div_le_iff₀ hε]
    show |s| ≤ 1 / 2 * borEps A m
    linarith
  simp only [borTerm, borPhi, h1, mul_one]
  congr 1
  rw [mul_pow, inv_pow]
  field_simp

theorem iteratedDeriv_monomial_zero (m k : ℕ) :
    iteratedDeriv k (fun s : ℝ ↦ s ^ m / m !) 0 = if k = m then 1 else 0 := by
  have h : (fun s : ℝ ↦ s ^ m / m !) = fun s ↦ ((m ! : ℝ)⁻¹) * s ^ m := by
    funext s; ring
  rw [h, iteratedDeriv_const_mul _ ((contDiff_id.pow m).contDiffAt), iteratedDeriv_pow]
  split_ifs with hkm
  · subst hkm
    simp [Nat.descFactorial_self, Nat.factorial_ne_zero]
  · rcases lt_or_gt_of_ne hkm with hlt | hgt
    · rw [zero_pow (by omega)]; ring
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 hgt]; simp

theorem iteratedDeriv_borTerm_zero (A : ℕ → ℝ≥0) (c : ℕ → E) (m k : ℕ) :
    iteratedDeriv k (borTerm A c m) 0 = if m = k then c m else 0 := by
  rw [(borTerm_eventually A c m).iteratedDeriv_eq,
    iteratedDeriv_smul_const ((contDiff_id.pow m).div_const _).contDiffAt, iteratedDeriv_monomial_zero]
  by_cases h : m = k
  · subst h; simp
  · simp [h, Ne.symm h]

/-- **Borel's lemma with bounds.** `D^k B(0) = c_k`. -/
theorem iteratedDeriv_borel_zero {A : ℕ → ℝ≥0} {c : ℕ → E} (hc : ∀ m, ‖c m‖ ≤ A m) (k : ℕ) :
    iteratedDeriv k (borel A c) 0 = c k := by
  have hs : Summable fun m ↦ iteratedFDeriv ℝ k (borTerm A c m) 0 :=
    Summable.of_norm_bounded (summable_borV A k) fun m ↦ norm_iteratedFDeriv_borTerm_le hc k m 0
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_borel hc,
    ← ContinuousMultilinearMap.apply_apply (𝕜 := ℝ), ContinuousLinearMap.map_tsum _ hs]
  simp only [ContinuousMultilinearMap.apply_apply, ← iteratedDeriv_eq_iteratedFDeriv,
    iteratedDeriv_borTerm_zero]
  rw [tsum_ite_eq]

end Borel

section Extend

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The jet of `G` (derivatives within `[0, 1]`) at `a`. -/
def jetAt (G : ℝ → E) (a : ℝ) (k : ℕ) : E := iteratedDerivWithin k G (Icc 0 1) a

/-- The Borel function of the jet at `0`. -/
def bor0 (A : ℕ → ℝ≥0) (G : ℝ → E) : ℝ → E := borel A (jetAt G 0)

/-- The Borel function of the jet at `1`, centred at `1`. -/
def bor1 (A : ℕ → ℝ≥0) (G : ℝ → E) : ℝ → E := fun s ↦ borel A (jetAt G 1) (s - 1)

/-- `G` minus both Borel functions: flat at both ends of `[0, 1]`. -/
def flatPart (A : ℕ → ℝ≥0) (G : ℝ → E) : ℝ → E := G - bor0 A G - bor1 A G

/-- **The extension** `Ĝ = zext(G − B₀ − B₁) + B₀ + B₁`. -/
def intervalExt (A : ℕ → ℝ≥0) (G : ℝ → E) : ℝ → E := zext (flatPart A G) + bor0 A G + bor1 A G

/-- The derivative bounds of the extension: `A k + 4 borA A k`. -/
def extA (A : ℕ → ℝ≥0) (k : ℕ) : ℝ≥0 :=
  ⟨A k + 4 * borA A k, by
    have : 0 ≤ borA A k := tsum_nonneg fun m ↦ borV_nonneg A k m
    have := (A k).2
    positivity⟩

variable {A : ℕ → ℝ≥0} {G : ℝ → E}

theorem jetAt_le (hA : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin k G (Icc 0 1) s‖ ≤ A k)
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (k : ℕ) : ‖jetAt G a k‖ ≤ A k := hA k a ha

theorem contDiff_bor0 (hA : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin k G (Icc 0 1) s‖ ≤ A k) :
    ContDiff ℝ ∞ (bor0 A G) :=
  contDiff_borel (jetAt_le hA ⟨le_rfl, zero_le_one⟩)

theorem contDiff_bor1 (hA : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin k G (Icc 0 1) s‖ ≤ A k) :
    ContDiff ℝ ∞ (bor1 A G) :=
  (contDiff_borel (jetAt_le hA ⟨zero_le_one, le_rfl⟩)).comp (contDiff_id.sub contDiff_const)

theorem iteratedDeriv_bor1 (k : ℕ) (s : ℝ) :
    iteratedDeriv k (bor1 A G) s = iteratedDeriv k (borel A (jetAt G 1)) (s - 1) :=
  congrFun (iteratedDeriv_comp_sub_const k (borel A (jetAt G 1)) 1) s

theorem iteratedDerivWithin_flatPart (hG : ContDiffOn ℝ ∞ G (Icc 0 1))
    (hA : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin k G (Icc 0 1) s‖ ≤ A k) (k : ℕ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin k (flatPart A G) (Icc 0 1) s =
      iteratedDerivWithin k G (Icc 0 1) s - iteratedDeriv k (bor0 A G) s - iteratedDeriv k (bor1 A G) s := by
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have h0 := contDiff_bor0 hA
  have h1 := contDiff_bor1 hA
  have hGs : ContDiffWithinAt ℝ k G (Icc 0 1) s := (hG s hs).of_le (by exact_mod_cast le_top)
  have h0s : ContDiffWithinAt ℝ k (bor0 A G) (Icc 0 1) s :=
    (h0.contDiffAt.of_le (by exact_mod_cast le_top)).contDiffWithinAt
  have h1s : ContDiffWithinAt ℝ k (bor1 A G) (Icc 0 1) s :=
    (h1.contDiffAt.of_le (by exact_mod_cast le_top)).contDiffWithinAt
  have hGb : ContDiffWithinAt ℝ k (G - bor0 A G) (Icc 0 1) s := hGs.sub h0s
  rw [flatPart, iteratedDerivWithin_sub hs hu hGb h1s, iteratedDerivWithin_sub hs hu hGs h0s,
    iteratedDerivWithin_eq_iteratedDeriv hu (h0.contDiffAt.of_le (by exact_mod_cast le_top)) hs,
    iteratedDerivWithin_eq_iteratedDeriv hu (h1.contDiffAt.of_le (by exact_mod_cast le_top)) hs]

theorem flatEnds_flatPart (hG : ContDiffOn ℝ ∞ G (Icc 0 1))
    (hA : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin k G (Icc 0 1) s‖ ≤ A k) :
    FlatEnds (flatPart A G) := by
  refine ⟨(hG.sub (contDiff_bor0 hA).contDiffOn).sub (contDiff_bor1 hA).contDiffOn, fun k ↦ ⟨?_, ?_⟩⟩
  · rw [iteratedDerivWithin_flatPart hG hA k ⟨le_rfl, zero_le_one⟩, iteratedDeriv_bor1,
      iteratedDeriv_borel_eq_zero _ _ _ (by norm_num), bor0,
      iteratedDeriv_borel_zero (jetAt_le hA ⟨le_rfl, zero_le_one⟩)]
    simp [jetAt]
  · rw [iteratedDerivWithin_flatPart hG hA k ⟨zero_le_one, le_rfl⟩, iteratedDeriv_bor1, sub_self,
      iteratedDeriv_borel_zero (jetAt_le hA ⟨zero_le_one, le_rfl⟩), bor0,
      iteratedDeriv_borel_eq_zero _ _ _ (by norm_num)]
    simp [jetAt]

theorem contDiff_intervalExt (hG : ContDiffOn ℝ ∞ G (Icc 0 1))
    (hA : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin k G (Icc 0 1) s‖ ≤ A k) :
    ContDiff ℝ ∞ (intervalExt A G) :=
  ((contDiff_zext (flatEnds_flatPart hG hA)).add (contDiff_bor0 hA)).add (contDiff_bor1 hA)

theorem intervalExt_eq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : intervalExt A G s = G s := by
  simp only [intervalExt, Pi.add_apply, zext_of_mem hs, flatPart, Pi.sub_apply]
  abel

theorem intervalExt_eq_zero {s : ℝ} (hs : 2 < |s|) : intervalExt A G s = 0 := by
  have hs' : s ∉ Icc (0 : ℝ) 1 := by
    rintro ⟨h0, h1⟩; rw [abs_of_nonneg h0] at hs; linarith
  have h0 : bor0 A G s = 0 := borel_eq_zero _ _ (by linarith)
  have h1 : bor1 A G s = 0 := by
    refine borel_eq_zero _ _ ?_
    have := abs_sub_abs_le_abs_sub s 1
    rw [abs_one] at this
    linarith
  simp [intervalExt, zext_of_notMem hs', h0, h1]

theorem norm_iteratedFDeriv_intervalExt_le (hG : ContDiffOn ℝ ∞ G (Icc 0 1))
    (hA : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin k G (Icc 0 1) s‖ ≤ A k) (k : ℕ) (s : ℝ) :
    ‖iteratedFDeriv ℝ k (intervalExt A G) s‖ ≤ extA A k := by
  have hF := flatEnds_flatPart hG hA
  have h0 := contDiff_bor0 hA
  have h1 := contDiff_bor1 hA
  have hz := contDiff_zext hF
  have hb0 : ‖iteratedDeriv k (bor0 A G) s‖ ≤ borA A k :=
    norm_iteratedDeriv_borel_le (jetAt_le hA ⟨le_rfl, zero_le_one⟩) k s
  have hb1 : ‖iteratedDeriv k (bor1 A G) s‖ ≤ borA A k := by
    rw [iteratedDeriv_bor1]; exact norm_iteratedDeriv_borel_le (jetAt_le hA ⟨zero_le_one, le_rfl⟩) k _
  have hzb : ‖iteratedDeriv k (zext (flatPart A G)) s‖ ≤ A k + 2 * borA A k := by
    rw [iteratedDeriv_zext k hF]
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · rw [zext_of_mem hs, iteratedDerivWithin_flatPart hG hA k hs]
      have := hA k s hs
      calc _ ≤ ‖iteratedDerivWithin k G (Icc 0 1) s - iteratedDeriv k (bor0 A G) s‖ +
            ‖iteratedDeriv k (bor1 A G) s‖ := norm_sub_le _ _
        _ ≤ ‖iteratedDerivWithin k G (Icc 0 1) s‖ + ‖iteratedDeriv k (bor0 A G) s‖ +
            ‖iteratedDeriv k (bor1 A G) s‖ := by gcongr; exact norm_sub_le _ _
        _ ≤ A k + 2 * borA A k := by linarith
    · rw [zext_of_notMem hs, norm_zero]
      have : 0 ≤ borA A k := tsum_nonneg fun m ↦ borV_nonneg A k m
      have := (A k).2
      positivity
  have hk : ∀ {f : ℝ → E}, ContDiff ℝ ∞ f → ContDiffAt ℝ k f s := fun hf ↦
    hf.contDiffAt.of_le (by exact_mod_cast le_top)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, intervalExt,
    iteratedDeriv_add (hk (hz.add h0) : ContDiffAt ℝ k (zext (flatPart A G) + bor0 A G) s) (hk h1), iteratedDeriv_add (hk hz) (hk h0)]
  show _ ≤ A k + 4 * borA A k
  calc _ ≤ ‖iteratedDeriv k (zext (flatPart A G)) s + iteratedDeriv k (bor0 A G) s‖ +
        ‖iteratedDeriv k (bor1 A G) s‖ := norm_add_le _ _
    _ ≤ ‖iteratedDeriv k (zext (flatPart A G)) s‖ + ‖iteratedDeriv k (bor0 A G) s‖ +
        ‖iteratedDeriv k (bor1 A G) s‖ := by gcongr; exact norm_add_le _ _
    _ ≤ A k + 4 * borA A k := by linarith

end Extend

section Transfer

open Complex Matrix UnitaryProducts UnitaryProducts.Paper UnitaryProducts.PaperProof
open scoped Matrix.Norms.L2Operator

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem vCoeffOn_congrH {D : Set ℝ} {H H' : ℝ → 𝕄} (hH : EqOn H H' D) (Φ : ℕ → ℝ → 𝕄) (m : ℕ)
    {s : ℝ} (hs : s ∈ D) (τ : ℝ) : vCoeffOn D H Φ m s τ = vCoeffOn D H' Φ m s τ := by
  unfold vCoeffOn
  rw [iteratedDerivWithin_congr hH hs]

theorem dysonOn_congrH {D : Set ℝ} {H H' : ℝ → 𝕄} (hH : EqOn H H' D) (Φ : ℕ → ℝ → 𝕄) {s : ℝ}
    (hs : s ∈ D) : ∀ q τ, dysonOn D H Φ s q τ = dysonOn D H' Φ s q τ := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro τ
    cases q with
    | zero => rw [dysonOn_zero, dysonOn_zero]
    | succ q =>
      rw [dysonOn_succ, dysonOn_succ]
      refine congrArg (fun X : 𝕄 ↦ (-I) • X) (intervalIntegral.integral_congr fun σ _ ↦ ?_)
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm' := Finset.mem_range.mp hm
      rw [uCoeffOn, uCoeffOn, vCoeffOn_congrH hH Φ (m + 1) hs σ, hH hs, ih (q - m) (by omega) σ]

/-- The corrections on `D` depend only on `H` on `D`. -/
theorem PhiOn_congrH {D : Set ℝ} {H H' : ℝ → 𝕄} (hH : EqOn H H' D) :
    ∀ n, EqOn (PhiOn D H n) (PhiOn D H' n) D := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx
    cases n with
    | zero => rw [PhiOn_zero, PhiOn_zero]
    | succ n =>
      have hc := dysonOn_congr (D := D) H' (Φ := truncPhiOn D H (n + 1))
        (Φ' := truncPhiOn D H' (n + 1)) hx (n + 1) (fun l _ _ y hy ↦ by
          unfold truncPhiOn
          split_ifs with h
          · exact ih l h hy
          · rfl) (1 / 2)
      rw [PhiOn_succ, PhiOn_succ, cellCoeffOn, cellCoeffOn, dysonOn_congrH hH _ hx, hc, hH hx]

theorem invFam_congr {G G' : ℝ → 𝕄} {Ψ Ψ' : ℕ → ℝ → 𝕄} (hG : EqOn G G' (Icc 0 1))
    (hΨ : ∀ l, EqOn (Ψ l) (Ψ' l) (Icc 0 1)) (N : ℕ) (c : ℝ) :
    EqOn (invFam G Ψ N c) (invFam G' Ψ' N c) (Icc 0 1) := by
  intro s hs
  simp only [invFam, hG hs]
  congr 1
  exact Finset.sum_congr rfl fun l _ ↦ by rw [hΨ l hs]

theorem invDefect_congr {G G' : ℝ → 𝕄} {Ψ Ψ' : ℕ → ℝ → 𝕄} (hG : EqOn G G' (Icc 0 1))
    (hΨ : ∀ l, EqOn (Ψ l) (Ψ' l) (Icc 0 1)) (N K : ℕ) (c : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    invDefect G Ψ N K c s = invDefect G' Ψ' N K c s := by
  have h := invFam_congr hG hΨ N c
  simp only [invDefect, corrGen, h hs, hG hs]
  congr 2
  exact Finset.sum_congr rfl fun n _ ↦ by rw [PhiOn_congrH h n hs]

theorem psiTabInv_congr {G G' : ℝ → 𝕄} (hG : EqOn G G' (Icc 0 1)) :
    ∀ N l, EqOn (psiTabInv G N l) (psiTabInv G' N l) (Icc 0 1) := by
  intro N
  induction N with
  | zero => intro l s _; rfl
  | succ N ih =>
    intro l s hs
    simp only [psiTabInv]
    split_ifs
    · simp only [psiStepInv]
      congr 2
      funext c
      exact invDefect_congr hG ih _ _ c hs
    · exact ih l hs

theorem psiInv_congr {G G' : ℝ → 𝕄} (hG : EqOn G G' (Icc 0 1)) (n : ℕ) :
    EqOn (psiInv G n) (psiInv G' n) (Icc 0 1) :=
  psiTabInv_congr hG n n

theorem SpecMargin.of_eq {X Y : 𝕄} {hX : X.IsHermitian} (hY : Y.IsHermitian) (hXY : X = Y) {η : ℝ}
    (h : SpecMargin hX η) : SpecMargin hY η := by
  subst hXY; exact h

theorem isEvolution_congr_Icc {G G' : ℝ → 𝕄} (hG : EqOn G G' (Icc 0 1)) {T : ℕ} {U : ℝ → 𝕄}
    (hU : IsEvolution (fun t ↦ G (t / T)) U 0 T) : IsEvolution (fun t ↦ G' (t / T)) U 0 T := by
  obtain ⟨h1, h2, h3, S, hS, h4⟩ := hU
  refine ⟨h1, h2, h3, S, hS, fun t ht htS ↦ ?_⟩
  have hmem : t / T ∈ Icc (0 : ℝ) 1 := by
    rcases Nat.eq_zero_or_pos T with h0 | hpos
    · simp [h0]
    · have hT : (0 : ℝ) < T := by exact_mod_cast hpos
      exact ⟨div_nonneg ht.1 hT.le, (div_le_one hT).2 ht.2⟩
  have := h4 t ht htS
  simpa [hG hmem] using this

theorem endCell_congr {G G' : ℝ → 𝕄} (hG : EqOn G G' (Icc 0 1)) {T N : ℕ} (hT : 1 ≤ T) {a : ℝ}
    (ha : 0 ≤ a) (haT : a + 1 / 2 ≤ T) : endCell G T N a = endCell G' T N a := by
  unfold endCell
  congr 1
  funext j
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hN : (0 : ℝ) < N := by
    have := j.2; have : 0 < N := by omega
    exact_mod_cast this
  have hj : ((j : ℕ) : ℝ) * (1 / (2 * N)) ≤ 1 / 2 := by
    have : ((j : ℕ) : ℝ) ≤ N := by exact_mod_cast j.2.le
    rw [show ((j : ℕ) : ℝ) * (1 / (2 * N)) = ((j : ℕ) : ℝ) / N * (1 / 2) by field_simp]
    have : ((j : ℕ) : ℝ) / N ≤ 1 := (div_le_one hN).2 this
    nlinarith
  have hj0 : 0 ≤ ((j : ℕ) : ℝ) * (1 / (2 * N)) := by positivity
  have hmem : (a + ((j : ℕ) : ℝ) * (1 / (2 * N))) / T ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hT'.le, (div_le_one hT').2 (by linarith)⟩
  simp only [hG hmem]

set_option maxHeartbeats 800000 in
/-- **The approximate inverse for targets given on `[0, 1]`** (prop:H5jet with interval data).
Fix `K`, bounds `A j` and a margin `η > 0`. There are `T₀` and `C ≥ 0` such that for every `G` that is `C^∞`
on `[0, 1]` with `‖D^j G(s)‖ ≤ A j` for all `j` and `s ∈ [0, 1]` (derivatives within `[0, 1]`), Hermitian on
`[0, 1]` with every eigenvalue difference of `G s` at distance `≥ η` from `2π(ℤ ∖ {0})`, every integer `T ≥ T₀`
and every evolution `U` of `t ↦ G(t/T)` on `[0, T]`:
`‖E_1 · e^{−iH^{(T)}((T−1)/T)} ⋯ e^{−iH^{(T)}(1/T)} · E_0 − U(T)‖ ≤ C/T^K`.
Proof: extend `G` by `intervalExt` (bounds `extA A`, support in `[−2, 2]`) and apply
`approx_inverse_jet_spectral`; every quantity in the estimate reads `G` only on `[0, 1]`. -/
theorem approx_inverse_interval (K : ℕ) (A : ℕ → ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ∃ T₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ G : ℝ → 𝕄, ContDiffOn ℝ ∞ G (Icc 0 1) →
      (∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin j G (Icc 0 1) s‖ ≤ A j) →
      ∀ hGh : (∀ s ∈ Icc (0 : ℝ) 1, (G s).IsHermitian),
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1), SpecMargin (hGh s hs) η) →
      ∀ T : ℕ, T₀ ≤ T → ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ G (t / T)) U 0 T →
      ‖endCell G T (T ^ K) ((T : ℝ) - 1 / 2) *
          orderedProd (T - 1)
            (fun j ↦ evol (invFam G (psiInv G) K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) *
          endCell G T (T ^ K) 0 - U T‖ ≤ C / T ^ K := by
  obtain ⟨T₀, C, hC, h⟩ := approx_inverse_jet_spectral (d := d) K 2 (extA A) hη
  refine ⟨max T₀ 1, C, hC, fun G hG hA hGh hGm T hT U hU ↦ ?_⟩
  have hT1 : 1 ≤ T := (le_max_right _ _).trans hT
  have hT0 : T₀ ≤ T := (le_max_left _ _).trans hT
  set Ĝ : ℝ → 𝕄 := intervalExt A G with hĜ
  have hEq : EqOn Ĝ G (Icc 0 1) := fun s hs ↦ intervalExt_eq hs
  have hĜh : ∀ s ∈ Icc (0 : ℝ) 1, (Ĝ s).IsHermitian := fun s hs ↦ (hEq hs).symm ▸ hGh s hs
  have hĜm : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), SpecMargin (hĜh s hs) η := fun s hs ↦
    SpecMargin.of_eq (hĜh s hs) (hEq hs).symm (hGm s hs)
  have hb := h Ĝ (contDiff_intervalExt hG hA) (fun s hs ↦ intervalExt_eq_zero hs)
    (norm_iteratedFDeriv_intervalExt_le hG hA) hĜh hĜm T hT0 U (isEvolution_congr_Icc hEq.symm hU)
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  have e1 : endCell Ĝ T (T ^ K) ((T : ℝ) - 1 / 2) = endCell G T (T ^ K) ((T : ℝ) - 1 / 2) :=
    endCell_congr hEq hT1 (by linarith) (by linarith)
  have e0 : endCell Ĝ T (T ^ K) 0 = endCell G T (T ^ K) 0 :=
    endCell_congr hEq hT1 le_rfl (by linarith)
  have hψ : ∀ l, EqOn (psiInv Ĝ l) (psiInv G l) (Icc 0 1) := psiInv_congr hEq
  have e2 : (fun j : Fin (T - 1) ↦ evol (invFam Ĝ (psiInv Ĝ) K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) =
      fun j : Fin (T - 1) ↦ evol (invFam G (psiInv G) K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1 := by
    funext j
    have hTpos : (0 : ℝ) < T := by linarith
    have hj : (((j : ℕ) + 1 : ℕ) : ℝ) ≤ T := by
      have := j.2; exact_mod_cast (show (j : ℕ) + 1 ≤ T by omega)
    have hmem : (((j : ℕ) + 1 : ℕ) : ℝ) / T ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hTpos).2 hj⟩
    rw [invFam_congr hEq hψ K (1 / T) hmem]
  rw [e1, e0, e2] at hb
  exact hb

end Transfer

end RoundedClocksExt
