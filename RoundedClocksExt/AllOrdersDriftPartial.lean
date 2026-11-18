/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDriftReduce
public import UnitaryProducts.PaperProof.CorProducts

/-!
# the partial-product step (former eq:partial of samples.tex; the current proof of thm:drift absorbs it into its kicked-cell step): the partial products of the untuned clock (item (11))

`partialProducts : DriftHyp H S φ χ w → PartialProducts H φ`. The earlier paper's theorem (the frozen library's
`unitary_products_series_bound`, width `< 2π`) is cited, not re-proved: applied to the rescaled Hamiltonian
`G_r(u) = H_φ(r u)`, `r = (l + 1)/T`, with `l + 1` steps, its rounded clock is the partial product with a half step
`e^{-iH_φ(t_l)/2} Π_{j<l} e^{-iH_φ(t_j)}` (the end factor at `u = 0` is `1` since `H_φ(0) = 0`), and its evolution is
`t ↦ U(Tφ(t/T))` on `[0, l + 1]`. The library's constant is linear in the derivatives of `u ↦ e^{-iG_r(u)}`, which carry
a factor `r`, so its bound `C(G_r)/(l + 1)` is at most `c r/(l + 1) = c/T` uniformly in `l`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem unitSupNorm_le' {F : ℝ → 𝕄} {M : ℝ} (h : ∀ s ∈ Icc (0 : ℝ) 1, ‖F s‖ ≤ M) : unitSupNorm F ≤ M :=
  csSup_le ((nonempty_Icc.mpr zero_le_one).image _) (by rintro _ ⟨s, hs, rfl⟩; exact h s hs)

theorem unitSupNorm_nonneg' (F : ℝ → 𝕄) : 0 ≤ unitSupNorm F :=
  Real.sSup_nonneg (by rintro _ ⟨s, -, rfl⟩; exact norm_nonneg _)

/-- Derivatives within `[0, 1]` of `u ↦ F(r u)` for a smooth `F`. -/
theorem derivWithin_comp_mul {F : ℝ → 𝕄} (hF : ContDiff ℝ ∞ F) (r : ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    derivWithin (fun u ↦ F (r * u)) (Icc 0 1) u = r • deriv F (r * u) ∧
      derivWithin (derivWithin (fun u ↦ F (r * u)) (Icc 0 1)) (Icc 0 1) u = (r * r) • deriv (deriv F) (r * u) := by
  obtain ⟨hF1, hF2⟩ := contDiff_infty_iff_deriv.mp hF
  have hd : ∀ (G : ℝ → 𝕄), Differentiable ℝ G → ∀ v : ℝ,
      HasDerivAt (fun u ↦ G (r * u)) (r • deriv G (r * v)) v := by
    intro G hG v
    have := (hG (r * v)).hasDerivAt.scomp v ((hasDerivAt_id v).const_mul r)
    simpa using this
  have hu' := uniqueDiffOn_Icc zero_lt_one u hu
  refine ⟨(hd F hF1 u).hasDerivWithinAt.derivWithin hu', ?_⟩
  have hEq : EqOn (derivWithin (fun u ↦ F (r * u)) (Icc 0 1)) (fun u ↦ r • deriv F (r * u)) (Icc 0 1) :=
    fun v hv ↦ (hd F hF1 v).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one v hv)
  rw [derivWithin_congr hEq (hEq hu)]
  have h2 : HasDerivWithinAt (fun u ↦ r • deriv F (r * u)) ((r * r) • deriv (deriv F) (r * u)) (Icc 0 1) u := by
    have := ((hd (deriv F) (hF2.differentiable (by simp)) u).const_smul r).hasDerivWithinAt (s := Icc 0 1)
    rw [smul_smul] at this
    exact this
  exact h2.derivWithin hu'

/-- `u ↦ U(Tφ(u/T))` is an evolution of `H_φ(t/T)` on `[0, b]` for every `b ≤ T`. -/
theorem isEvolution_Hphi_restrict {H : ℝ → 𝕄} {S : SimpleSpectrum H} {φ χ : ℝ → ℝ} {w : ℝ} (h : DriftHyp H S φ χ w)
    {T : ℝ} (hT : 0 < T) {U : ℝ → 𝕄} (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T) {b : ℝ} (hbT : b ≤ T) :
    IsEvolution (fun t ↦ Hphi H φ (t / T)) (fun t ↦ U (T * φ (t / T))) 0 b := by
  have hmap1 : MapsTo (fun t : ℝ ↦ t / T) (Icc 0 b) (Icc 0 1) := fun t ht ↦
    ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr (ht.2.trans hbT)⟩
  have hmap : MapsTo (fun t : ℝ ↦ φ (t / T)) (Icc 0 b) (Icc 0 1) := fun t ht ↦ h.flat.mapsTo (hmap1 ht)
  have hmapT : MapsTo (fun s : ℝ ↦ T * s) (Icc 0 1) (Icc 0 T) := fun s hs ↦
    ⟨mul_nonneg hT.le hs.1, by nlinarith [hs.2]⟩
  have hVd := hasDerivWithinAt_evol_rescale (fun s _ ↦ h.herm s) h.smooth.continuous.continuousOn hT hU
  have hg : ∀ t, HasDerivAt (fun t ↦ φ (t / T)) (deriv φ (t / T) * (1 / T)) t := fun t ↦
    (h.flat.smooth.differentiable (by simp) (t / T)).hasDerivAt.comp t ((hasDerivAt_id t).div_const T)
  obtain ⟨hUc, hU0, hUU, -⟩ := hU
  refine ⟨?_, ?_, fun t ht ↦ hUU _ (hmapT (hmap ht)), ∅, countable_empty, fun t ht _ ↦ ?_⟩
  · exact hUc.comp ((continuous_const.mul (h.flat.smooth.continuous.comp
      (continuous_id.div_const T))).continuousOn) (fun t ht ↦ hmapT (hmap ht))
  · simp only [zero_div, h.flat.map_zero, mul_zero, hU0]
  · have h1 := (hVd _ (hmap ht)).scomp t (hg t).hasDerivWithinAt hmap
    refine h1.congr_deriv ?_
    simp only [Hphi]
    rw [← Complex.coe_smul, smul_smul, Matrix.smul_mul, smul_smul]
    congr 1
    push_cast
    field_simp
    rw [mul_div_assoc, div_self (by exact_mod_cast hT.ne' : (T : ℂ) ≠ 0), mul_one]

theorem Hphi_eq_zero_of_deriv {H : ℝ → 𝕄} {φ : ℝ → ℝ} {s : ℝ} (hs : deriv φ s = 0) : Hphi H φ s = 0 := by
  simp [Hphi, hs]

theorem evol_zero_mat (t : ℝ) : evol (0 : 𝕄) t = 1 := by simp [evol]

/-- The library's sampled product of `u ↦ e^{-iH_φ(r u)}`, `r = (l + 1)/T`, with `l + 1` steps is the partial product
`Π_{j<m} e^{-iH_φ(t_j)}`. -/
theorem stepProduct_rescale {H : ℝ → 𝕄} {φ : ℝ → ℝ} (h0 : deriv φ 0 = 0) (T l : ℕ) (hT : 0 < T) :
    ∀ m : ℕ, stepProduct (fun s ↦ evol (Hphi H φ ((((l + 1 : ℕ) : ℝ) / T) * s)) 1) (l + 1) (m + 1) =
      orderedProd m (fun j : Fin m ↦ evol (Hphi H φ (tickTime T j)) 1) := by
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have hl' : ((l + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero l)
  intro m
  induction m with
  | zero =>
    simp only [stepProduct, orderedProd, Nat.cast_zero, zero_div, mul_zero, mul_one]
    rw [Hphi_eq_zero_of_deriv h0, evol_zero_mat]
  | succ m ih =>
    rw [stepProduct, ih]
    simp only [orderedProd, Fin.val_last, Fin.val_castSucc]
    congr 3
    unfold tickTime
    field_simp

/-- Arithmetic of the library's constant: each derivative carries a factor `r ≤ 1`. -/
theorem lib_const_le {a b c x₁ x₂ y z r A B : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hx₁ : 0 ≤ x₁) (hx₁' : x₁ ≤ r * A)
    (hx₂ : 0 ≤ x₂) (hx₂' : x₂ ≤ r * A) (hy : 0 ≤ y) (hy' : y ≤ r * B) (hz : 0 ≤ z) (hz' : z ≤ r * A) :
    a * (x₁ + x₂) + b * y + c * z ^ 2 ≤ r * (|a| * (2 * A) + |b| * B + |c| * A ^ 2) := by
  have hA : 0 ≤ r * A := hx₁.trans hx₁'
  have e1 : a * (x₁ + x₂) ≤ |a| * (r * A + r * A) :=
    (le_abs_self a |> fun h ↦ mul_le_mul_of_nonneg_right h (by linarith)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg a))
  have e2 : b * y ≤ |b| * (r * B) :=
    (mul_le_mul_of_nonneg_right (le_abs_self b) hy).trans (mul_le_mul_of_nonneg_left hy' (abs_nonneg b))
  have hz2 : z ^ 2 ≤ r * A ^ 2 := by
    calc z ^ 2 ≤ (r * A) ^ 2 := pow_le_pow_left₀ hz hz' 2
      _ = (r * r) * A ^ 2 := by ring
      _ ≤ r * A ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg A)
  have e3 : c * z ^ 2 ≤ |c| * (r * A ^ 2) :=
    (mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg z)).trans
      (mul_le_mul_of_nonneg_left hz2 (abs_nonneg c))
  nlinarith

/-- **The partial products with a half step** (the earlier paper's theorem, rescaled): uniformly in `l + 1 ≤ T`,
`‖e^{-iH_φ(t_l)/2} Π_{j<l} e^{-iH_φ(t_j)} − U(Tφ(t_l))‖ ≤ c/T`. -/
theorem halfPartial_bound [NeZero d] {H : ℝ → 𝕄} {S : SimpleSpectrum H} {φ χ : ℝ → ℝ} {w : ℝ}
    (h : DriftHyp H S φ χ w) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ T : ℕ, 0 < T → ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ H (t / T)) U 0 T →
      ∀ l : ℕ, l + 1 ≤ T → ‖halfPartial H φ T l - U (T * φ (tickTime T l))‖ ≤ c / T := by
  obtain ⟨w', hw', hwidth⟩ := Hphi_width h
  have hWsm : ContDiff ℝ ∞ (fun s ↦ evol (Hphi H φ s) 1) := contDiff_iff_contDiffAt.mpr fun s ↦
    ((contDiffAt_evol_one (Hphi H φ s)).restrict_scalars ℝ).comp s (contDiff_Hphi h).contDiffAt
  obtain ⟨-, hW2⟩ := contDiff_infty_iff_deriv.mp hWsm
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hW2.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((contDiff_infty_iff_deriv.mp hW2).2.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  refine ⟨|PaperProof.cellConstant w' * (if w' = 0 then 1 else (w' / 2) / Real.sin (w' / 2))| * (2 * max A 0) +
    |(1 / 24 + frameBound w') * (if w' = 0 then 1 else (w' / 2) / Real.sin (w' / 2))| * max B 0 +
    |(1 / 24 + frameBound w') / Real.cos (w' / 4) ^ 2 +
      (PaperProof.cellConstant w' / 4 + 1 / 64) * (if w' = 0 then 1 else (w' / 2) / Real.sin (w' / 2)) ^ 2 +
      2 * frameLip w' * (if w' = 0 then 1 else (w' / 2) / Real.sin (w' / 2)) +
      (frameBound w' - frameBound 0) * (if w' = 0 then 1 else (w' / 2) / Real.sin (w' / 2)) ^ 2| *
      (max A 0) ^ 2, by positivity, ?_⟩
  intro T hT U hU l hl
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hl0 : (0 : ℝ) < ((l + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos l
  set r : ℝ := ((l + 1 : ℕ) : ℝ) / T with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := (div_le_one hTr).mpr (by exact_mod_cast hl)
  have hmapr : ∀ u ∈ Icc (0 : ℝ) 1, r * u ∈ Icc (0 : ℝ) 1 := fun u hu ↦
    ⟨mul_nonneg hr0 hu.1, by nlinarith [hu.1, hu.2]⟩
  set G : ℝ → 𝕄 := fun u ↦ Hphi H φ (r * u) with hG
  have hGh : ∀ s ∈ Icc (0 : ℝ) 1, (G s).IsHermitian := fun s _ ↦ isHermitian_Hphi h.herm φ _
  have hGc : ContDiffOn ℝ 2 G (Icc 0 1) :=
    (((contDiff_Hphi h).comp (contDiff_const.mul contDiff_id)).of_le
      (by exact_mod_cast natCast_le_infty 2)).contDiffOn
  have hGw : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q,
      |(hGh s hs).eigenvalues p - (hGh s hs).eigenvalues q| ≤ w' := fun s hs p q ↦
    hwidth (r * s) (hmapr s hs) p q
  obtain ⟨hmain, -⟩ := UnitaryProducts.PaperProof.unitary_products_series_bound (l + 1) (Nat.succ_pos l) G hGh hw' hGc hGw
  have hU' : IsEvolution (fun t ↦ G (t / ((l + 1 : ℕ) : ℝ))) (fun t ↦ U (T * φ (t / T))) 0
      ((l + 1 : ℕ) : ℝ) := by
    have e : (fun t ↦ G (t / ((l + 1 : ℕ) : ℝ))) = fun t ↦ Hphi H φ (t / T) := by
      funext t
      simp only [hG, hr]
      congr 1
      field_simp
    rw [e]
    exact isEvolution_Hphi_restrict h hTr hU (by exact_mod_cast hl)
  have hb := hmain _ hU'
  dsimp only at hb
  -- the rounded clock of `G` is the partial product with a half step
  have hsp : stepProduct (fun s ↦ evol (G s) 1) (l + 1) (l + 1) =
      orderedProd l (fun j : Fin l ↦ evol (Hphi H φ (tickTime T j)) 1) :=
    stepProduct_rescale h.flat.deriv_zero T l hT l
  have hG0 : G 0 = 0 := by
    simp only [hG, mul_zero]; exact Hphi_eq_zero_of_deriv h.flat.deriv_zero
  have hG1 : G 1 = Hphi H φ (tickTime T l) := by simp only [hG, mul_one]; rfl
  have hV : evol (G 1) (1 / 2) * (walk (fun s ↦ evol (G s) 1) (l + 1)).2 * evol (G 0) (-(1 / 2)) =
      halfPartial H φ T l := by
    show evol (G 1) (1 / 2) * stepProduct (fun s ↦ evol (G s) 1) (l + 1) (l + 1) * evol (G 0) (-(1 / 2)) = _
    rw [hsp, hG0, evol_zero_mat, mul_one, hG1]
    rfl
  -- the derivatives of `u ↦ e^{-iG(u)}` carry a factor `r`
  have hd1 : ∀ u ∈ Icc (0 : ℝ) 1, ‖derivWithin (fun s ↦ evol (G s) 1) (Icc 0 1) u‖ ≤ r * max A 0 := by
    intro u hu
    have e : derivWithin (fun s ↦ evol (G s) 1) (Icc 0 1) u =
        r • deriv (fun s ↦ evol (Hphi H φ s) 1) (r * u) := (derivWithin_comp_mul hWsm r hu).1
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0]
    exact mul_le_mul_of_nonneg_left ((hA _ (hmapr u hu)).trans (le_max_left _ _)) hr0
  have hd2 : ∀ u ∈ Icc (0 : ℝ) 1,
      ‖derivWithin (derivWithin (fun s ↦ evol (G s) 1) (Icc 0 1)) (Icc 0 1) u‖ ≤ r * max B 0 := by
    intro u hu
    have e : derivWithin (derivWithin (fun s ↦ evol (G s) 1) (Icc 0 1)) (Icc 0 1) u =
        (r * r) • deriv (deriv (fun s ↦ evol (Hphi H φ s) 1)) (r * u) := (derivWithin_comp_mul hWsm r hu).2
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr0 hr0)]
    calc r * r * ‖deriv (deriv (fun s ↦ evol (Hphi H φ s) 1)) (r * u)‖ ≤ r * r * max B 0 :=
          mul_le_mul_of_nonneg_left ((hB _ (hmapr u hu)).trans (le_max_left _ _)) (mul_nonneg hr0 hr0)
      _ ≤ r * max B 0 := mul_le_mul_of_nonneg_right (by nlinarith) (le_max_right B 0)
  have hk := lib_const_le
    (a := PaperProof.cellConstant w' * (if w' = 0 then 1 else (w' / 2) / Real.sin (w' / 2)))
    (b := (1 / 24 + frameBound w') * (if w' = 0 then 1 else (w' / 2) / Real.sin (w' / 2)))
    (c := (1 / 24 + frameBound w') / Real.cos (w' / 4) ^ 2 +
      (PaperProof.cellConstant w' / 4 + 1 / 64) * (if w' = 0 then 1 else (w' / 2) / Real.sin (w' / 2)) ^ 2 +
      2 * frameLip w' * (if w' = 0 then 1 else (w' / 2) / Real.sin (w' / 2)) +
      (frameBound w' - frameBound 0) * (if w' = 0 then 1 else (w' / 2) / Real.sin (w' / 2)) ^ 2)
    hr0 hr1 (norm_nonneg _) (hd1 0 (left_mem_Icc.mpr zero_le_one)) (norm_nonneg _)
    (hd1 1 (right_mem_Icc.mpr zero_le_one)) (unitSupNorm_nonneg' _) (unitSupNorm_le' hd2)
    (unitSupNorm_nonneg' _) (unitSupNorm_le' hd1)
  rw [hV] at hb
  refine hb.trans ((mul_le_mul_of_nonneg_left hk (by positivity)).trans (le_of_eq ?_))
  rw [hr]
  field_simp

/-- **the partial-product step (former eq:partial of samples.tex; the current proof of thm:drift absorbs it into its kicked-cell step).** `V_φ(T) = U(T) + O(1/T)`, and the partial products with a half step are
`U(Tφ(t_l)) + O(1/T)` uniformly in `l`. -/
theorem partialProducts {H : ℝ → 𝕄} {S : SimpleSpectrum H} {φ χ : ℝ → ℝ} {w : ℝ} (h : DriftHyp H S φ χ w) :
    PartialProducts H φ := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have h0 : ∀ M : Matrix (Fin 0) (Fin 0) ℂ, ‖M‖ = 0 := fun M ↦ by rw [Subsingleton.elim M 0, norm_zero]
    exact ⟨0, le_refl _, fun T _ U _ ↦ ⟨by simp [h0], fun l _ ↦ by simp [h0]⟩⟩
  · haveI : NeZero d := ⟨hd.ne'⟩
    obtain ⟨c, hc, hb⟩ := halfPartial_bound h
    refine ⟨c, hc, fun T hT U hU ↦ ⟨?_, fun l hl ↦ hb T (by omega) U hU l (by omega)⟩⟩
    have e1 := hb T (by omega) U hU (T - 1) (by omega)
    have ht : tickTime T (T - 1) = 1 := by
      unfold tickTime
      rw [Nat.sub_add_cancel (by omega)]
      exact div_self (by exact_mod_cast (show T ≠ 0 by omega))
    unfold halfPartial at e1
    rw [ht, h.flat.map_one, mul_one, Hphi_eq_zero_of_deriv h.flat.deriv_one, evol_zero_mat, one_mul] at e1
    rw [tunedClock_zero_eq h.herm]
    exact e1

end RoundedClocksExt
