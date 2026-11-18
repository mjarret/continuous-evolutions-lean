/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersMajorantsComp
public import RoundedClocksExt.AllOrdersHadamard

/-!
# Derivative bounds for `s ↦ g(ad_{H(s)}) Y(s)` with dimension-free constants

Third brick of the dimension-free constants of Theorem `all` (FORKS F17; the quantitative
Lemma `reg`). From the chain-rule bound `norm_iteratedFDerivWithin_wordSeries_comp_le` and
Mathlib's bilinear product rule we get, for a positive series `g(M) = Σₙ cₙ Mⁿ` of radius `2π`,
a Banach algebra `A`, a bilinear `B` of norm `≤ 1`, `‖f(x)‖ ≤ r < 2π` and `‖D^i f(x)‖ ≤ Dⁱ`:

`‖D^n [B (g(f(·))) (y(·))](x)‖ ≤ Σ_{i≤n} C(n,i) · i! (Σ_{j≤i} g^{(j)}(r)) Dⁱ · ‖D^{n-i} y(x)‖`

(`norm_iteratedFDerivWithin_wordSeries_bilinear_le`). On the operator algebra of the matrices with
`f = ad_H` (`‖D^i ad_{H}‖ ≤ 2‖D^i H‖`, so `D ↦ 2D`) this bounds every derivative of
`s ↦ g(ad_{H(s)}) Y(s)` by `g^{(j)}(r)`, `‖H^{(i)}‖` and `‖Y^{(i)}‖` alone
(`norm_iteratedFDerivWithin_commutatorSeries_comp_le`, any parameter space;
`norm_iteratedDerivWithin_commutatorSeries_comp_le`, one real parameter). The two series that occur
in Definition 1 are `κ̂` and, through Hadamard's lemma `e^{iτH} Y e^{-iτH} = e^{iτ ad_H} Y = exp(ad_{iτH}) Y`,
the exponential series with the matrix `iτH` (`conjH_eq_commutatorSeries_exp`), so the same bound
covers the conjugations `uₘ = e^{iτH} vₘ e^{-iτH}` with `r = |τ| w` and `D ↦ 2|τ| D`
(`norm_iteratedFDerivWithin_conjH_comp_le`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

section Generic

variable {A : Type*} [NormedRing A] [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
  [CompleteSpace A]

/-- **The chain-rule bound, bilinear form:** for `g(M) = Σₙ cₙ Mⁿ`, `B` bilinear with `‖B‖ ≤ 1`,
`‖f(x)‖ ≤ r < 2π` and `‖D^i f(x)‖ ≤ Dⁱ` (`1 ≤ i ≤ n`),
`‖D^n [z ↦ B (g(f z)) (y z)](x)‖ ≤ Σ_{i≤n} C(n,i) · i! (Σ_{j≤i} g^{(j)}(r)) Dⁱ · ‖D^{n-i} y(x)‖`. -/
theorem norm_iteratedFDerivWithin_wordSeries_bilinear_le {c : ℕ → ℝ} (hc : NonnegativeSeries c)
    (h1 : ‖(1 : A)‖ ≤ 1)
    (h0 : ContDiffOn ℝ ∞ (fun y : A ↦ wordSeries c y []) (Metric.ball 0 (2 * π)))
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : A →L[ℝ] F →L[ℝ] G) (hB : ‖B‖ ≤ 1) {f : E → A} {y : E → F} {s : Set E} {x : E} {n : ℕ}
    (hf : ContDiffOn ℝ n f s) (hy : ContDiffOn ℝ n y s) (hs : UniqueDiffOn ℝ s)
    (hst : MapsTo f s (Metric.ball 0 (2 * π))) (hx : x ∈ s) {r D : ℝ} (hfx : ‖f x‖ ≤ r)
    (hr : r < 2 * π)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDerivWithin ℝ i f s x‖ ≤ D ^ i) :
    ‖iteratedFDerivWithin ℝ n (fun z ↦ B (wordSeries c (f z) []) (y z)) s x‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        (i.factorial * (∑ j ∈ Finset.range (i + 1), iteratedDeriv j (scalarSeries c) r) * D ^ i) *
        ‖iteratedFDerivWithin ℝ (n - i) y s x‖ := by
  have hgf : ContDiffOn ℝ n (fun z ↦ wordSeries c (f z) []) s :=
    (h0.of_le (by exact_mod_cast le_top)).comp hf hst
  refine (B.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one hgf hy hs hx le_rfl hB).trans ?_
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hin : i ≤ n := by have := Finset.mem_range.mp hi; omega
  have hbound := norm_iteratedFDerivWithin_wordSeries_comp_le hc h1 h0
    (hf.of_le (by exact_mod_cast hin)) hs hst hx hfx hr (fun j hj1 hji ↦ hD j hj1 (hji.trans hin))
  gcongr

end Generic

/-! ## On the matrices -/

/-- `E →L[ℝ] F` with the topology and module structure derived from the normed structures (the
instance path of Mathlib's calculus lemmas; on matrices the bare notation `𝕄 →L[ℝ] _` elaborates the
product-topology path, definitionally but not syntactically equal, and unification fails). -/
abbrev RCLM (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] := E →L[ℝ] F

/-- `A →L[ℝ] F` for a normed ring `A`, with the instance path of the generic series lemmas
(`[NormedRing A] [NormedSpace ℝ A]`). -/
abbrev RCLMA (A F : Type*) [NormedRing A] [NormedSpace ℝ A] [NormedAddCommGroup F]
    [NormedSpace ℝ F] := A →L[ℝ] F

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `ad` as a continuous real-linear map `𝕄 → (𝕄 →L[ℂ] 𝕄)`. -/
theorem exists_adL_clm : ∃ L : RCLM 𝕄 (𝕄 →L[ℂ] 𝕄), ∀ X, L X = adL X :=
  ⟨LinearMap.mkContinuous
    { toFun := adL
      map_add' := fun X Y ↦ ContinuousLinearMap.ext fun Z ↦ by
        simp only [adL_apply, ContinuousLinearMap.add_apply, add_mul, mul_add]
        abel
      map_smul' := fun r X ↦ ContinuousLinearMap.ext fun Z ↦ by
        simp only [adL_apply, RingHom.id_apply, ContinuousLinearMap.smul_apply, smul_sub,
          smul_mul_assoc, mul_smul_comm] }
    2 (fun X ↦ norm_adL_le X), fun X ↦ rfl⟩

/-- The evaluation `(L, Y) ↦ L Y` as a real bilinear map of norm `≤ 1` on the operator algebra. -/
theorem exists_eval_bilinear :
    ∃ B : RCLMA (𝕄 →L[ℂ] 𝕄) (RCLM 𝕄 𝕄), (∀ L Y, B L Y = L Y) ∧ ‖B‖ ≤ 1 :=
  ⟨LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (L : 𝕄 →L[ℂ] 𝕄) Y ↦ L Y)
      (fun L L' Y ↦ ContinuousLinearMap.add_apply L L' Y)
      (fun r L Y ↦ ContinuousLinearMap.smul_apply r L Y)
      (fun L Y Y' ↦ map_add L Y Y')
      (fun r L Y ↦ ContinuousLinearMap.map_smul_of_tower L r Y))
    1 (fun L Y ↦ by rw [one_mul]; exact L.le_opNorm Y), fun L Y ↦ rfl,
    LinearMap.mkContinuous₂_norm_le _ zero_le_one _⟩

set_option maxHeartbeats 1000000 in
/-- **Derivative bounds for `z ↦ g(ad_{H z}) Y z`, any parameter space, dimension-free:** for a
positive series `g` of radius `2π`, `‖ad_{H z}‖ < 2π` on `s`, `‖ad_{H x}‖ ≤ r < 2π` and
`‖D^i H(x)‖ ≤ Dⁱ` (`1 ≤ i ≤ n`),
`‖D^n [z ↦ g(ad_{H z}) Y z](x)‖ ≤ Σ_{i≤n} C(n,i) · i! (Σ_{j≤i} g^{(j)}(r)) (2D)ⁱ · ‖D^{n-i} Y(x)‖`.
No Hermiticity is used. -/
theorem norm_iteratedFDerivWithin_commutatorSeries_comp_le [NeZero d] {c : ℕ → ℝ}
    (hc : NonnegativeSeries c) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H Y : E → 𝕄} {s : Set E} {x : E} {n : ℕ} (hH : ContDiffOn ℝ n H s) (hY : ContDiffOn ℝ n Y s)
    (hs : UniqueDiffOn ℝ s) (hst : ∀ z ∈ s, ‖adL (H z)‖ < 2 * π) (hx : x ∈ s) {r D : ℝ}
    (hHx : ‖adL (H x)‖ ≤ r) (hr : r < 2 * π)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDerivWithin ℝ i H s x‖ ≤ D ^ i) :
    ‖iteratedFDerivWithin ℝ n (fun z ↦ commutatorSeries c (H z) (Y z)) s x‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        (i.factorial * (∑ j ∈ Finset.range (i + 1), iteratedDeriv j (scalarSeries c) r) *
          (2 * D) ^ i) *
        ‖iteratedFDerivWithin ℝ (n - i) Y s x‖ := by
  haveI : IsBoundedSMul ℝ (𝕄 →L[ℂ] 𝕄) := NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := 𝕄 →L[ℂ] 𝕄)
  haveI : IsScalarTower ℝ (𝕄 →L[ℂ] 𝕄) (𝕄 →L[ℂ] 𝕄) :=
    ⟨fun r f g ↦ ContinuousLinearMap.ext fun x ↦ by
      simp only [smul_eq_mul, ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply]⟩
  haveI : SMulCommClass ℝ (𝕄 →L[ℂ] 𝕄) (𝕄 →L[ℂ] 𝕄) :=
    ⟨fun r f g ↦ ContinuousLinearMap.ext fun x ↦ by
      simp only [smul_eq_mul, ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.map_smul_of_tower]⟩
  have h1 : ‖(1 : 𝕄 →L[ℂ] 𝕄)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hnil : ∀ N : 𝕄 →L[ℂ] 𝕄, wordSeries c N [] = algebraSeries c N := by
    intro N
    unfold wordSeries algebraSeries
    exact tsum_congr fun n ↦ by rw [wordCoeff_nil, complex_smul_eq_real_smul]
  have hsm0 : ContDiffOn ℝ ∞ (fun N : 𝕄 →L[ℂ] 𝕄 ↦ wordSeries c N []) (Metric.ball 0 (2 * π)) :=
    (contDiffOn_algebraSeries_real (E := 𝕄) hc).congr fun N _ ↦ hnil N
  obtain ⟨L, hL⟩ := exists_adL_clm (d := d)
  obtain ⟨B, hB, hBn⟩ := exists_eval_bilinear (d := d)
  have hLn : ‖L‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun X ↦ ?_
    rw [hL]; exact norm_adL_le X
  -- the curve `f = ad ∘ H` in the operator algebra
  have hf : ContDiffOn ℝ n (fun z ↦ L (H z)) s := L.contDiff.comp_contDiffOn hH
  have hst' : MapsTo (fun z ↦ L (H z)) s (Metric.ball 0 (2 * π)) := fun z hz ↦ by
    show L (H z) ∈ Metric.ball (0 : 𝕄 →L[ℂ] 𝕄) (2 * π)
    have hlt : ‖L (H z)‖ < 2 * π := by rw [hL]; exact hst z hz
    exact (mem_ball_zero_iff (E := 𝕄 →L[ℂ] 𝕄)).mpr hlt
  have hfx : ‖L (H x)‖ ≤ r := by rw [hL]; exact hHx
  have hD' : ∀ i, 1 ≤ i → i ≤ n →
      ‖iteratedFDerivWithin ℝ i (fun z ↦ L (H z)) s x‖ ≤ (2 * D) ^ i := by
    intro i hi1 hin
    have hD0 : 0 ≤ D := by
      have := hD 1 le_rfl (hi1.trans hin)
      rw [pow_one] at this
      exact (norm_nonneg _).trans this
    have hcomp := L.norm_iteratedFDerivWithin_comp_left (hH x hx) hs hx
      (n := i) (by exact_mod_cast hin)
    refine hcomp.trans ?_
    calc ‖L‖ * ‖iteratedFDerivWithin ℝ i H s x‖ ≤ 2 * D ^ i := by
          gcongr
          exact hD i hi1 hin
      _ ≤ 2 ^ i * D ^ i := by
          gcongr
          exact le_self_pow₀ (by norm_num) (by omega)
      _ = (2 * D) ^ i := (mul_pow 2 D i).symm
  have hmain := norm_iteratedFDerivWithin_wordSeries_bilinear_le hc h1 hsm0 B hBn hf hY hs hst' hx
    hfx hr hD'
  have hfun : (fun z ↦ commutatorSeries c (H z) (Y z)) =
      fun z ↦ B (wordSeries c (L (H z)) []) (Y z) := by
    funext z
    rw [hB, hnil, hL]
    rfl
  rw [hfun]
  exact hmain

/-- **One real parameter:** the derivative bound of `s ↦ g(ad_{H(s)}) Y(s)` within `D` in terms
of `g^{(j)}(r)`, `‖H^{(i)}(s)‖ ≤ Bⁱ` and `‖Y^{(i)}(s)‖`. -/
theorem norm_iteratedDerivWithin_commutatorSeries_comp_le [NeZero d] {c : ℕ → ℝ}
    (hc : NonnegativeSeries c) {H Y : ℝ → 𝕄} {D : Set ℝ} {s : ℝ} {n : ℕ}
    (hH : ContDiffOn ℝ n H D) (hY : ContDiffOn ℝ n Y D) (hD : UniqueDiffOn ℝ D)
    (hst : ∀ z ∈ D, ‖adL (H z)‖ < 2 * π) (hs : s ∈ D) {r B : ℝ} (hHs : ‖adL (H s)‖ ≤ r)
    (hr : r < 2 * π) (hB : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedDerivWithin i H D s‖ ≤ B ^ i) :
    ‖iteratedDerivWithin n (fun z ↦ commutatorSeries c (H z) (Y z)) D s‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        (i.factorial * (∑ j ∈ Finset.range (i + 1), iteratedDeriv j (scalarSeries c) r) *
          (2 * B) ^ i) *
        ‖iteratedDerivWithin (n - i) Y D s‖ := by
  have h := norm_iteratedFDerivWithin_commutatorSeries_comp_le hc hH hY hD hst hs hHs hr
    (D := B) (fun i hi1 hin ↦ by
      rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]; exact hB i hi1 hin)
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin] at h
  refine h.trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]

/-! ## The conjugation `e^{iτH} Y e^{-iτH}` as the exponential series in `ad_{iτH}` -/

/-- The coefficients of the exponential series. -/
def expSeriesCoeff (k : ℕ) : ℝ := 1 / k.factorial

theorem nonnegativeSeries_expSeriesCoeff : NonnegativeSeries expSeriesCoeff where
  nonneg k := by unfold expSeriesCoeff; positivity
  converges r _ _ := by
    have := Real.summable_pow_div_factorial r
    refine this.congr fun n ↦ ?_
    unfold expSeriesCoeff; ring

theorem adL_complex_smul (a : ℂ) (X : 𝕄) : adL (a • X) = a • adL X :=
  ContinuousLinearMap.ext fun Z ↦ by
    simp only [adL_apply, ContinuousLinearMap.smul_apply, smul_sub, smul_mul_assoc, mul_smul_comm]

/-- **Hadamard's lemma in series form:** `e^{iτX} Y e^{-iτX} = exp(ad_{iτX}) Y`, the exponential
series (positive coefficients `1/k!`) evaluated at the matrix `iτX`, for `|τ| ‖ad_X‖ < 2π`. -/
theorem conjH_eq_commutatorSeries_exp [NeZero d] (X Y : 𝕄) (τ : ℝ) (ha : ‖adL ((I * τ) • X)‖ < 2 * π) :
    conjH X Y τ = commutatorSeries expSeriesCoeff ((I * τ) • X) Y := by
  haveI : IsScalarTower ℂ (𝕄 →L[ℂ] 𝕄) (𝕄 →L[ℂ] 𝕄) :=
    ⟨fun r f g ↦ ContinuousLinearMap.ext fun x ↦ by
      simp only [smul_eq_mul, ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply]⟩
  haveI : SMulCommClass ℂ (𝕄 →L[ℂ] 𝕄) (𝕄 →L[ℂ] 𝕄) :=
    ⟨fun r f g ↦ ContinuousLinearMap.ext fun x ↦ by
      simp only [smul_eq_mul, ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply,
        map_smul]⟩
  rw [conjH_eq_tsum, commutatorSeries_eq_tsum nonnegativeSeries_expSeriesCoeff _ _ ha]
  refine tsum_congr fun k ↦ ?_
  rw [adL_complex_smul, smul_pow, ContinuousLinearMap.smul_apply, smul_smul]
  congr 1
  unfold expSeriesCoeff
  push_cast
  ring

theorem norm_adL_I_mul_smul (X : 𝕄) (τ : ℝ) : ‖adL ((I * τ) • X)‖ = |τ| * ‖adL X‖ := by
  haveI : NormSMulClass ℂ (𝕄 →L[ℂ] 𝕄) := NormedSpace.toNormSMulClass (𝕜 := ℂ) (E := 𝕄 →L[ℂ] 𝕄)
  rw [adL_complex_smul, norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]


/-- **Derivative bounds for the conjugation `z ↦ e^{iτH(z)} Y(z) e^{-iτH(z)}`, dimension-free:** for
`|τ| ≤ 1`, `‖ad_{H z}‖ < 2π` on `s`, `‖ad_{H x}‖ ≤ r < 2π` and `‖D^i H(x)‖ ≤ Dⁱ` (`1 ≤ i ≤ n`),
`‖D^n [z ↦ e^{iτH z} Y z e^{-iτH z}](x)‖ ≤ Σ_{i≤n} C(n,i) · i! (Σ_{j≤i} exp^{(j)}(|τ| r)) (2D)ⁱ ·
‖D^{n-i} Y(x)‖`, where `exp^{(j)}` is the `j`-th derivative of the exponential series
`scalarSeries expSeriesCoeff`. (The factor `uₘ(τ) = e^{iτH} vₘ(τ) e^{-iτH}` of Definition 1 has `|τ| ≤ 1/2`.) -/
theorem norm_iteratedFDerivWithin_conjH_comp_le [NeZero d] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H Y : E → 𝕄} {s : Set E} {x : E} {n : ℕ} (hH : ContDiffOn ℝ n H s)
    (hY : ContDiffOn ℝ n Y s) (hs : UniqueDiffOn ℝ s) (hst : ∀ z ∈ s, ‖adL (H z)‖ < 2 * π)
    (hx : x ∈ s) {r D : ℝ} (hHx : ‖adL (H x)‖ ≤ r) (hr : r < 2 * π)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDerivWithin ℝ i H s x‖ ≤ D ^ i) {τ : ℝ} (hτ : |τ| ≤ 1) :
    ‖iteratedFDerivWithin ℝ n (fun z ↦ conjH (H z) (Y z) τ) s x‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        (i.factorial *
          (∑ j ∈ Finset.range (i + 1), iteratedDeriv j (scalarSeries expSeriesCoeff) (|τ| * r)) *
          (2 * D) ^ i) *
        ‖iteratedFDerivWithin ℝ (n - i) Y s x‖ := by
  have hr0 : 0 ≤ r := (ContinuousLinearMap.opNorm_nonneg _).trans hHx
  have hτ0 : 0 ≤ |τ| := abs_nonneg τ
  -- the rescaled Hamiltonian `iτ H`
  set H' : E → 𝕄 := fun z ↦ (I * τ) • H z with hH'def
  have hH'eq : H' = (I * τ : ℂ) • H := rfl
  have hH' : ContDiffOn ℝ n H' s := hH.const_smul (I * τ : ℂ)
  have hst' : ∀ z ∈ s, ‖adL (H' z)‖ < 2 * π := fun z hz ↦ by
    show ‖adL ((I * τ) • H z)‖ < 2 * π
    rw [norm_adL_I_mul_smul]
    calc |τ| * ‖adL (H z)‖ ≤ 1 * ‖adL (H z)‖ := by gcongr
      _ < 2 * π := by rw [one_mul]; exact hst z hz
  have hH'x : ‖adL (H' x)‖ ≤ |τ| * r := by
    show ‖adL ((I * τ) • H x)‖ ≤ |τ| * r
    rw [norm_adL_I_mul_smul]
    gcongr
  have hr' : |τ| * r < 2 * π :=
    calc |τ| * r ≤ 1 * r := by gcongr
      _ < 2 * π := by rw [one_mul]; exact hr
  have hD' : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDerivWithin ℝ i H' s x‖ ≤ D ^ i := by
    intro i hi1 hin
    have hD0 : 0 ≤ D := by
      have := hD 1 le_rfl (hi1.trans hin)
      rw [pow_one] at this
      exact (norm_nonneg _).trans this
    rw [hH'eq, iteratedFDerivWithin_const_smul_apply ((hH x hx).of_le (by exact_mod_cast hin)) hs hx,
      norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |τ| * ‖iteratedFDerivWithin ℝ i H s x‖ ≤ 1 * D ^ i := by gcongr; exact hD i hi1 hin
      _ = D ^ i := one_mul _
  have heq : EqOn (fun z ↦ conjH (H z) (Y z) τ)
      (fun z ↦ commutatorSeries expSeriesCoeff (H' z) (Y z)) s :=
    fun z hz ↦ conjH_eq_commutatorSeries_exp (H z) (Y z) τ (hst' z hz)
  rw [iteratedFDerivWithin_congr heq hx]
  exact norm_iteratedFDerivWithin_commutatorSeries_comp_le nonnegativeSeries_expSeriesCoeff hH' hY
    hs hst' hx hH'x hr' hD'

end RoundedClocksExt
