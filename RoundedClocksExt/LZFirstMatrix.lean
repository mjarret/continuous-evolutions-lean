/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.LZEntryBound
public import RoundedClocksExt.LZEntry

/-!
# Lemma `first` of lz.tex for the oscillating matrix `Y`

`Y(s)_{lm} = α_{lm}(s) e^{iTΦ_{lm}(s)}` (`chirpMat`), `Z' = −YZ`, `Z(0) = 1`. Every phase satisfies
`|Φ_{lm}'(s)| ≥ c|s − s_{lm}|` on `[0,1]` for one `c > 0` and base points `s_{lm} ∈ [0,1]` (a non-stationary phase
qualifies for any base point, `crit_of_gap`). With sup bounds on `α, α', Φ''` and entries of `Z` of modulus
`≤ 1` on `[0,1]` (true for unitary `Z`), Lemma `first` holds with an explicit constant:
`‖Z(1) − 1 + E(1)‖ ≤ (a² z + (ab + b)(2 + log T))/T`, `E(s) = ∫₀ˢ Y`, in the `ℓ∞`-operator norm, with `a = nA`,
`b = n³(4A M_α + AB)` and `A, B` the Lemma `prim` constants of `α` and of `b = α Z` (`first_order_chirp`).
This is the instantiation of the scalar bounds `β` (lz.tex, sec:lean, first item of "Not in Lean").
-/

@[expose] public section

open Real MeasureTheory intervalIntegral Set Complex

noncomputable section

namespace RoundedClocksExt.LZ

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {n : ℕ}

/-- The constant `2K₀ + 2Mₐ`, `K₀ = 2Mₐ/c + 2(Mₐ'/c + Mₐ M/c²)`, of Lemma `prim` (stationary kind). -/
def primConst (Ma Ma' M c : ℝ) : ℝ := 2 * (2 * Ma / c + 2 * (Ma' / c + Ma * M / c ^ 2)) + 2 * Ma

theorem primConst_nonneg {Ma Ma' M c : ℝ} (hMa : 0 ≤ Ma) (hMa' : 0 ≤ Ma') (hM : 0 ≤ M) (hc : 0 < c) :
    0 ≤ primConst Ma Ma' M c := by unfold primConst; positivity

/-- The oscillating matrix of lz.tex (eq:Z): `Y(s)_{lm} = α_{lm}(s) e^{iTΦ_{lm}(s)}`. -/
def chirpMat (T : ℝ) (α : Fin n → Fin n → ℝ → ℂ) (Φ : Fin n → Fin n → ℝ → ℝ) (s : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun l m => α l m s * cexp (I * T * Φ l m s)

/-- Entrywise bounds give the `ℓ∞`-operator norm bound: `|M_{ij}| ≤ γ` for all `i, j` gives `‖M‖ ≤ nγ`. -/
theorem norm_le_of_entry_le {M : Matrix (Fin n) (Fin n) ℂ} {γ : ℝ} (hγ : 0 ≤ γ)
    (h : ∀ i j, ‖M i j‖ ≤ γ) : ‖M‖ ≤ n * γ := by
  have hpos : 0 ≤ (n : ℝ) * γ := by positivity
  rw [Matrix.linfty_opNorm_def]
  have hsup : (Finset.univ.sup fun i : Fin n => ∑ j : Fin n, ‖M i j‖₊) ≤ Real.toNNReal ((n : ℝ) * γ) := by
    refine Finset.sup_le fun i _ => ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_sum, Real.coe_toNNReal _ hpos]
    simp only [coe_nnnorm]
    calc ∑ j : Fin n, ‖M i j‖ ≤ ∑ _j : Fin n, γ := Finset.sum_le_sum fun j _ => h i j
      _ = (n : ℝ) * γ := by simp [Finset.sum_const]
  exact (NNReal.coe_le_coe.2 hsup).trans (le_of_eq (Real.coe_toNNReal _ hpos))

/-- Entry of a matrix-valued derivative. -/
theorem hasDerivAt_matrix_apply {Z : ℝ → Matrix (Fin n) (Fin n) ℂ} {D : Matrix (Fin n) (Fin n) ℂ} {s : ℝ}
    (h : HasDerivAt Z D s) (l j : Fin n) : HasDerivAt (fun u => Z u l j) (D l j) s := by
  let L : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ l j)
  exact L.hasFDerivAt.comp_hasDerivAt s h

/-- **Lemma `first` of lz.tex for the oscillating matrix, explicit constant.** Let `α_{lm} ∈ C¹`, `Φ_{lm} ∈ C²`
(on `ℝ`), with `|Φ_{lm}'(s)| ≥ c|s − s_{lm}|`, `‖α_{lm}‖ ≤ M_α`, `‖α_{lm}'‖ ≤ M_α'`, `|Φ_{lm}''| ≤ M` on `[0,1]`.
Let `Y = chirpMat T α Φ`, `Z' = −YZ` on `ℝ`, `Z(0) = 1`, `|Z_{lj}| ≤ 1` on `[0,1]` and `‖Z(1)‖ ≤ z`. Then for
`T ≥ 1`, with `A = primConst M_α M_α' M c`, `B = primConst M_α (M_α' + n M_α²) M c`, `a = nA`,
`b = n³(4A M_α + AB)`: `‖Z(1) − 1 + ∫₀¹ Y‖ ≤ (a² z + (ab + b)(2 + log T))/T`. -/
theorem first_order_chirp {T c Mα Mα' M z : ℝ} {α α' : Fin n → Fin n → ℝ → ℂ}
    {Φ φ φ' : Fin n → Fin n → ℝ → ℝ} {s₀ : Fin n → Fin n → ℝ} {Z : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hT : 1 ≤ T) (hc : 0 < c) (hs₀ : ∀ l m, s₀ l m ∈ Icc (0 : ℝ) 1)
    (hα : ∀ l m s, HasDerivAt (α l m) (α' l m s) s) (hΦ : ∀ l m s, HasDerivAt (Φ l m) (φ l m s) s)
    (hφ : ∀ l m s, HasDerivAt (φ l m) (φ' l m s) s)
    (hα' : ∀ l m, Continuous (α' l m)) (hφ' : ∀ l m, Continuous (φ' l m))
    (hcrit : ∀ l m, ∀ s ∈ Icc (0 : ℝ) 1, c * |s - s₀ l m| ≤ |φ l m s|)
    (hMα : ∀ l m, ∀ s ∈ Icc (0 : ℝ) 1, ‖α l m s‖ ≤ Mα)
    (hMα' : ∀ l m, ∀ s ∈ Icc (0 : ℝ) 1, ‖α' l m s‖ ≤ Mα')
    (hM : ∀ l m, ∀ s ∈ Icc (0 : ℝ) 1, |φ' l m s| ≤ M)
    (hZ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt Z (-(chirpMat T α Φ s * Z s)) s) (hZ0 : Z 0 = 1)
    (hZb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ l j, ‖Z s l j‖ ≤ 1) (hZ1 : ‖Z 1‖ ≤ z) :
    ‖Z 1 - 1 + ∫ t in (0 : ℝ)..1, chirpMat T α Φ t‖ ≤
      ((n * primConst Mα Mα' M c) ^ 2 * z +
        ((n * primConst Mα Mα' M c) *
            (n ^ 3 * (4 * primConst Mα Mα' M c * Mα +
              primConst Mα Mα' M c * primConst Mα (Mα' + n * Mα ^ 2) M c)) +
          n ^ 3 * (4 * primConst Mα Mα' M c * Mα +
              primConst Mα Mα' M c * primConst Mα (Mα' + n * Mα ^ 2) M c)) *
          (2 + Real.log T)) / T := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim (Z 1 - 1 + ∫ t in (0 : ℝ)..1, chirpMat T α Φ t) 0, norm_zero]
    simp only [CharP.cast_eq_zero, zero_mul, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add, zero_div, le_refl]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  let i0 : Fin n := ⟨0, hn⟩
  have hT0 : 0 < T := one_pos.trans_le hT
  have hMα0 : 0 ≤ Mα := (norm_nonneg _).trans (hMα i0 i0 0 h0)
  have hMα'0 : 0 ≤ Mα' := (norm_nonneg _).trans (hMα' i0 i0 0 h0)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM i0 i0 0 h0)
  have hlog : 1 ≤ 2 + Real.log T := by have := Real.log_nonneg hT; linarith
  set Y := chirpMat T α Φ with hYdef
  set A := primConst Mα Mα' M c with hAdef
  set B := primConst Mα (Mα' + n * Mα ^ 2) M c with hBdef
  have hA0 : 0 ≤ A := primConst_nonneg hMα0 hMα'0 hM0 hc
  have hB0 : 0 ≤ B := primConst_nonneg hMα0 (by positivity) hM0 hc
  have hαc : ∀ l m, Continuous (α l m) := fun l m =>
    continuous_iff_continuousAt.2 fun s => (hα l m s).continuousAt
  have hΦc : ∀ l m, Continuous (Φ l m) := fun l m =>
    continuous_iff_continuousAt.2 fun s => (hΦ l m s).continuousAt
  have hent : ∀ l m, Continuous fun s => α l m s * cexp (I * T * Φ l m s) := fun l m =>
    (hαc l m).mul (continuous_const.mul (continuous_ofReal.comp (hΦc l m))).cexp
  have hY : Continuous Y := continuous_pi fun l => continuous_pi fun m => hent l m
  have hZc : ContinuousOn Z (Icc 0 1) := fun s hs => (hZ s hs).continuousAt.continuousWithinAt
  have hZe : ∀ l j, ContinuousOn (fun s => Z s l j) (Icc 0 1) := fun l j =>
    (continuous_apply j).comp_continuousOn ((continuous_apply l).comp_continuousOn hZc)
  have hYent : ∀ s l m, Y s l m = α l m s * cexp (I * T * Φ l m s) := fun _ _ _ => rfl
  -- entries of `E(u) = ∫₀ᵘ Y`
  have hE : ∀ u i m, (∫ t in (0 : ℝ)..u, Y t) i m = ∫ t in (0 : ℝ)..u, α i m t * cexp (I * T * Φ i m t) :=
    fun u i m => intervalIntegral_matrix_apply hY 0 u i m
  -- `‖E(1)‖ ≤ nA/√T`
  have hE1 : ‖∫ t in (0 : ℝ)..1, Y t‖ ≤ (n * A) / √T := by
    rw [mul_div_assoc]
    refine norm_le_of_entry_le (by positivity) fun i m => ?_
    rw [hE]
    exact norm_integral_stationary_le hT0 hc (hs₀ i m) le_rfl zero_le_one le_rfl
      (fun s _ => hα i m s) (fun s _ => hΦ i m s) (fun s _ => hφ i m s) (hα' i m).continuousOn
      (hφ' i m).continuousOn (hcrit i m) (hMα i m) (hMα' i m) (hM i m)
  -- derivative bounds for the entries of `Z`
  have hZd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ l j, HasDerivAt (fun u => Z u l j) ((-(Y s * Z s)) l j) s :=
    fun s hs l j => hasDerivAt_matrix_apply (hZ s hs) l j
  have hYZb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ l j, ‖(-(Y s * Z s)) l j‖ ≤ n * Mα := by
    intro s hs l j
    rw [Matrix.neg_apply, norm_neg, Matrix.mul_apply]
    calc ‖∑ k, Y s l k * Z s k j‖ ≤ ∑ _k : Fin n, Mα := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [norm_mul, hYent, norm_mul, norm_cexp_I_mul, mul_one]
          exact (mul_le_mul (hMα l k s hs) (hZb s hs k j) (norm_nonneg _) hMα0).trans (le_of_eq (mul_one _))
      _ = n * Mα := by simp [Finset.sum_const]
  -- the scalar bounds `β`
  set K := 4 * A * Mα + A * B with hKdef
  have hβ : ∀ i k l j,
      ‖∫ u in (0 : ℝ)..1, (∫ t in (0 : ℝ)..u, Y t) i k * (Y u k l * Z u l j)‖ ≤ K * (2 + Real.log T) / T := by
    intro i k l j
    have hfun : (fun u => (∫ t in (0 : ℝ)..u, Y t) i k * (Y u k l * Z u l j)) =
        fun u => (∫ r in (0 : ℝ)..u, α i k r * cexp (I * T * Φ i k r)) *
          ((α k l u * Z u l j) * cexp (I * T * Φ k l u)) := by
      funext u; rw [hE, hYent]; ring
    rw [hfun]
    have hb : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun u => α k l u * Z u l j)
        (α' k l s * Z s l j + α k l s * (-(Y s * Z s)) l j) s :=
      fun s hs => (hα k l s).mul (hZd s hs l j)
    have hb' : ContinuousOn (fun s => α' k l s * Z s l j + α k l s * (-(Y s * Z s)) l j) (Icc 0 1) := by
      refine ((hα' k l).continuousOn.mul (hZe l j)).add ((hαc k l).continuousOn.mul ?_)
      exact (continuous_apply j).comp_continuousOn ((continuous_apply l).comp_continuousOn
        (hY.continuousOn.mul hZc).neg)
    have hMb : ∀ s ∈ Icc (0 : ℝ) 1, ‖α k l s * Z s l j‖ ≤ Mα := fun s hs => by
      rw [norm_mul]
      exact (mul_le_mul (hMα k l s hs) (hZb s hs l j) (norm_nonneg _) hMα0).trans (le_of_eq (mul_one _))
    have hMb' : ∀ s ∈ Icc (0 : ℝ) 1,
        ‖α' k l s * Z s l j + α k l s * (-(Y s * Z s)) l j‖ ≤ Mα' + n * Mα ^ 2 := fun s hs => by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact (mul_le_mul (hMα' k l s hs) (hZb s hs l j) (norm_nonneg _) hMα'0).trans
          (le_of_eq (mul_one _))
      · rw [norm_mul]
        calc ‖α k l s‖ * ‖(-(Y s * Z s)) l j‖ ≤ Mα * (n * Mα) :=
              mul_le_mul (hMα k l s hs) (hYZb s hs l j) (norm_nonneg _) hMα0
          _ = n * Mα ^ 2 := by ring
    have h := norm_integral_bilinear_phase_le hT ⟨zero_le_one, le_rfl⟩ hc (hs₀ i k)
      (fun s _ => hα i k s) (fun s _ => hΦ i k s) (fun s _ => hφ i k s) (hα' i k).continuousOn
      (hφ' i k).continuousOn (hcrit i k) (hMα i k) (hMα' i k) (hM i k) hc (hs₀ k l) hb
      (fun s _ => hΦ k l s) (fun s _ => hφ k l s) hb' (hφ' k l).continuousOn (hcrit k l) hMb hMb' (hM k l)
    refine h.trans ?_
    change (4 * A * Mα * (2 + Real.log T) + A * B) / T ≤ K * (2 + Real.log T) / T
    apply div_le_div_of_nonneg_right _ hT0.le
    rw [hKdef]
    nlinarith [mul_nonneg hA0 hB0]
  have hJ : ‖∫ s in (0 : ℝ)..1, (∫ t in (0 : ℝ)..s, Y t) * (Y s * Z s)‖ ≤
      (n ^ 3 * K) * (2 + Real.log T) / T := by
    have hEc : Continuous fun s => ∫ t in (0 : ℝ)..s, Y t :=
      continuous_iff_continuousAt.2 fun s => (hY.integral_hasStrictDerivAt 0 s).hasDerivAt.continuousAt
    -- `Z` enters only through its values on `[0,1]`: replace it by the continuous `Z ∘ projIcc`
    set Zc : ℝ → Matrix (Fin n) (Fin n) ℂ := fun s => Z (projIcc (0 : ℝ) 1 zero_le_one s)
    have hZcc : Continuous Zc :=
      hZc.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun s => Subtype.mem _
    have hEq : EqOn Z Zc (uIcc 0 1) := fun s hs => by
      rw [uIcc_of_le zero_le_one] at hs
      simp only [Zc, projIcc_of_mem _ hs]
    have hβc : ∀ i k l j,
        ‖∫ u in (0 : ℝ)..1, (∫ t in (0 : ℝ)..u, Y t) i k * (Y u k l * Zc u l j)‖ ≤ K * (2 + Real.log T) / T := by
      intro i k l j
      rw [intervalIntegral.integral_congr (g := fun u => (∫ t in (0 : ℝ)..u, Y t) i k * (Y u k l * Z u l j))
        fun u hu => by dsimp only; rw [hEq hu]]
      exact hβ i k l j
    rw [intervalIntegral.integral_congr (g := fun s => (∫ t in (0 : ℝ)..s, Y t) * (Y s * Zc s))
      fun u hu => by dsimp only; rw [hEq hu]]
    refine (norm_integral_mul_mul_le hEc hY hZcc hβc).trans (le_of_eq ?_)
    ring
  exact norm_first_order_le_rate_of_le hT (by positivity) hY (fun s hs => hZ s (by rwa [uIcc_of_le zero_le_one] at hs)) hZ0 hZ1 hE1 hJ

end RoundedClocksExt.LZ
