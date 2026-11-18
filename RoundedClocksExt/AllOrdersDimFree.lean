/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersNormalForm
public import RoundedClocksExt.AllOrdersResonance
public import RoundedClocksExt.AllOrdersLinearAll
public import RoundedClocksExt.AllOrdersOffDiag
public import RoundedClocksExt.AllOrdersFoldRegQuant
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Item (13c): dimension-free multiplier bounds under non-aliasing

sharp.tex, remark "what the width still buys" and the 13c paragraph. If a multiplier is a Fourier integral
`g(x) = ∫ w(t) e^{2πitx} dt` (Mathlib's `𝓕⁻ w`) with `w ∈ L¹(ℝ)`, then `g(ad_H) X = ∫ w(t) e^{2πitH} X e^{-2πitH} dt` for every resolution of a
Hermitian `H`, so `‖g(ad_H) X‖ ≤ ‖w‖_{L¹} ‖X‖`, with no dependence on the dimension or on `H`.

* `fAd_fourier_eq`: `g(ad_H) X = ∫ w(t) • e^{2πitH} X e^{-2πitH} dt`;
* `norm_fAd_fourier_le`: `‖g(ad_H) X‖ ≤ ‖w‖₁ ‖X‖`;
* `norm_cellAvgInv_le_of_fourier`: for `κ̂(ad_H) = cellAvgInv H` it suffices that `1/S` agrees with such a `g` at the
  roots `λ_p − λ_q` of `ad_H` (non-aliasing is then automatic at those roots); `opNorm_cellAvgInv_le_of_fourier` is the
  operator-norm form;
* `exists_fourier_cellSincInv`: for every `M` and `η > 0` there is one `w ∈ L¹` with `1/S = 𝓕⁻ w` on
  `E_{M,η} = {|x| ≤ M, |x − 2πk| ≥ η for k ≠ 0}` (`w = 𝓕(ψ/S)`, `ψ` a smooth Urysohn function, `ψ/S` Schwartz);
* `exists_dimFree_cellAvgInv_bound`: **one constant `C(M, η)` for every dimension `d`**: if all eigenvalue differences
  of the Hermitian `H` lie in `E_{M,η}` then `‖κ̂(ad_H)‖ ≤ C(M, η)`;
* `exists_fourier_of_smooth`: the same symbol construction for any `F` smooth on `{S ≠ 0}`;
* `exists_dimFree_PhiOn_one_bound`: the first correction, `‖Φ₁(s)‖ ≤ C(M, η) ‖H'(s)‖`, again with `C` before `d`;
* `exists_dimFree_PhiOn_one_lipschitz`: `‖Φ₁(s) − Φ₁(s')‖ ≤ C₀‖H'(s) − H'(s')‖ + C₁‖H(s) − H(s')‖‖H'(s')‖`, `C₀, C₁`
  before `d` (the `s`-regularity of `Φ₁` without `d`; `C₁ = 4π ∫ |t| |w(t)| dt`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology FourierTransform Manifold ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The Fourier multiplier `g(x) = ∫ w(t) e^{2πitx} dt` (`= 𝓕⁻ w x`, `fourierMult_eq_fourierInv`). -/
def fourierMult (w : ℝ → ℂ) (x : ℝ) : ℂ := ∫ t, w t * Complex.exp (I * ((2 * π * t : ℝ) : ℂ) * x)

theorem norm_exp_I_mul (t x : ℝ) : ‖Complex.exp (I * t * x)‖ = 1 := by
  rw [show I * (t : ℂ) * x = ((t * x : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem integrable_mul_exp {w : ℝ → ℂ} (hw : Integrable w) (x : ℝ) :
    Integrable fun t : ℝ ↦ w t * Complex.exp (I * ((2 * π * t : ℝ) : ℂ) * x) := by
  refine Integrable.mono' hw.norm (hw.aestronglyMeasurable.mul (by fun_prop : Continuous fun t : ℝ ↦
    Complex.exp (I * ((2 * π * t : ℝ) : ℂ) * x)).aestronglyMeasurable) (Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, norm_exp_I_mul, mul_one]

theorem fourierMult_eq_fourierInv (w : ℝ → ℂ) (x : ℝ) : fourierMult w x = 𝓕⁻ w x := by
  rw [Real.fourierInv_eq', fourierMult]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  rw [mul_comm]
  congr 2
  push_cast
  ring

/-- **`g(ad_H) X = ∫ w(t) e^{2πitH} X e^{-2πitH} dt`** for a resolution of `H`. -/
theorem fAd_fourier_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Killing.Resolution (Fin d) ι) {H : 𝕄}
    (hR : R.H = H) {w : ℝ → ℂ} (hw : Integrable w) (X : 𝕄) :
    R.fAd (fourierMult w) X = ∫ t, w t • conjH H X (2 * π * t) := by
  have e : ∀ t : ℝ, w t • conjH H X (2 * π * t) =
      ∑ p, ∑ q, (w t * Complex.exp (I * ((2 * π * t : ℝ) : ℂ) * (R.μ p - R.μ q : ℝ))) • (R.P p * X * R.P q) := fun t ↦ by
    rw [conjH_eq_fAd R hR, Killing.Resolution.fAd, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [smul_smul]
  simp_rw [e]
  rw [integral_finset_sum _ fun p _ ↦ integrable_finset_sum _ fun q _ ↦
    (integrable_mul_exp hw _).smul_const _]
  rw [Killing.Resolution.fAd]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [integral_finset_sum _ fun q _ ↦ (integrable_mul_exp hw _).smul_const _]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [integral_smul_const]
  rfl

/-- **Dimension-free bound.** `‖g(ad_H) X‖ ≤ ‖w‖₁ ‖X‖` for Hermitian `H`, any resolution, any dimension. -/
theorem norm_fAd_fourier_le {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Killing.Resolution (Fin d) ι) {H : 𝕄}
    (hR : R.H = H) (hH : H.IsHermitian) {w : ℝ → ℂ} (hw : Integrable w) (X : 𝕄) :
    ‖R.fAd (fourierMult w) X‖ ≤ (∫ t, ‖w t‖) * ‖X‖ := by
  rw [fAd_fourier_eq R hR hw, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hw.norm.mul_const _) (Eventually.of_forall fun t ↦ ?_)
  rw [norm_smul, norm_conjH hH]

/-- **`κ̂(ad_H)` dimension-free under non-aliasing.** If `1/S(x) = ∫ w(t) e^{itx} dt` at every root `x = μ_p − μ_q` of
a resolution of the Hermitian `H` at which `S` does not vanish, then `‖κ̂(ad_H) Z‖ ≤ ‖w‖₁ ‖Z‖`. -/
theorem norm_cellAvgInv_le_of_fourier {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Killing.Resolution (Fin d) ι)
    {H : 𝕄} (hR : R.H = H) (hH : H.IsHermitian) (hS : ∀ p q, cellSinc (R.μ p - R.μ q) ≠ 0) {w : ℝ → ℂ}
    (hw : Integrable w) (hrep : ∀ p q, (cellSinc (R.μ p - R.μ q))⁻¹ = fourierMult w (R.μ p - R.μ q)) (Z : 𝕄) :
    ‖cellAvgInv H Z‖ ≤ (∫ t, ‖w t‖) * ‖Z‖ := by
  rw [cellAvgInv_eq_fAd_of_ne R hR hS, R.fAd_congr (g := fourierMult w) fun p q _ ↦ hrep p q]
  exact norm_fAd_fourier_le R hR hH hw Z

/-- Operator-norm form of `norm_cellAvgInv_le_of_fourier`. -/
theorem opNorm_cellAvgInv_le_of_fourier {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Killing.Resolution (Fin d) ι)
    {H : 𝕄} (hR : R.H = H) (hH : H.IsHermitian) (hS : ∀ p q, cellSinc (R.μ p - R.μ q) ≠ 0) {w : ℝ → ℂ}
    (hw : Integrable w) (hrep : ∀ p q, (cellSinc (R.μ p - R.μ q))⁻¹ = fourierMult w (R.μ p - R.μ q)) :
    ‖cellAvgInv H‖ ≤ ∫ t, ‖w t‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ ↦ norm_nonneg _)
    (norm_cellAvgInv_le_of_fourier R hR hH hS hw hrep)

/-- **One `L¹` symbol on `E_{M,η}`.** For `F` smooth wherever `S ≠ 0`, `M` and `η > 0` there is an integrable `w`
with `F(x) = ∫ w(t) e^{2πitx} dt` whenever `|x| ≤ M` and `|x − 2πk| ≥ η` for every integer `k ≠ 0`. -/
theorem exists_fourier_of_smooth {F : ℝ → ℂ} (hF : ∀ x, cellSinc x ≠ 0 → ContDiffAt ℝ ∞ F x) (M η : ℝ)
    (hη : 0 < η) :
    ∃ w : ℝ → ℂ, Integrable w ∧ Integrable (fun t ↦ ‖t‖ * ‖w t‖) ∧
      ∀ x : ℝ, |x| ≤ M → (∀ k : ℤ, k ≠ 0 → η ≤ |x - 2 * π * k|) → F x = fourierMult w x := by
  set U : Set ℝ := {x | cellSinc x ≠ 0}
  have hUo : IsOpen U := isOpen_ne_fun contDiff_cellSinc.continuous continuous_const
  set s : Set ℝ := Uᶜ ∪ {x | M + 1 ≤ |x|}
  set t : Set ℝ := {x | |x| ≤ M} ∩ ⋂ k : ℤ, ⋂ (_ : k ≠ 0), {x | η ≤ |x - 2 * π * k|}
  have hs : IsClosed s := hUo.isClosed_compl.union (isClosed_le continuous_const continuous_abs)
  have ht : IsClosed t := (isClosed_le continuous_abs continuous_const).inter
    (isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦ isClosed_le continuous_const (by fun_prop))
  have htU : ∀ x ∈ t, cellSinc x ≠ 0 := by
    intro x hx hz
    obtain ⟨k, hk0, hk⟩ := (cellSinc_eq_zero_iff x).mp hz
    have := Set.mem_iInter₂.mp hx.2 k hk0
    simp only [Set.mem_setOf_eq, hk, sub_self, abs_zero] at this
    linarith
  have hd : Disjoint s t := by
    rw [Set.disjoint_left]
    rintro x (hxU | hxM) hxt
    · exact hxU (htU x hxt)
    · have := hxt.1; simp only [Set.mem_setOf_eq] at hxM this; linarith
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, ℝ) (n := ⊤) hs ht hd
  have hfs : ContDiff ℝ ∞ (f : ℝ → ℝ) := contMDiff_iff_contDiff.mp f.contMDiff
  set g : ℝ → ℂ := fun x ↦ ((f x : ℝ) : ℂ) * F x
  have hg : ContDiff ℝ ∞ g := by
    refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
    by_cases hx : cellSinc x ≠ 0
    · exact (Complex.ofRealCLM.contDiff.comp hfs).contDiffAt.mul (hF x hx)
    · have hxs : x ∈ s := Or.inl hx
      have hev : ∀ᶠ y in 𝓝 x, f y = 0 := hf0.filter_mono (nhds_le_nhdsSet hxs)
      exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (hev.mono fun y hy ↦ (by simp [g, hy] : g y = 0))
  have hgc : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -(M + 1)) (b := M + 1)) fun x hx ↦ ?_
    have hxs : x ∈ s := by
      right
      simp only [Set.mem_Icc, not_and_or, not_le] at hx
      simp only [Set.mem_setOf_eq]
      rcases hx with hx | hx
      · linarith [neg_le_abs x]
      · linarith [le_abs_self x]
    simp only [g, hf0.self_of_nhdsSet x hxs, Complex.ofReal_zero, zero_mul]
  set G := hgc.toSchwartzMap hg
  have hGc : (G : ℝ → ℂ) = g := rfl
  have hint : Integrable (𝓕 g) := by rw [← hGc, ← SchwartzMap.fourier_coe]; exact (𝓕 G).integrable
  have hint1 : Integrable (fun t ↦ ‖t‖ * ‖𝓕 g t‖) := by
    have := (𝓕 G).integrable_pow_mul volume 1
    simp only [pow_one] at this
    rwa [SchwartzMap.fourier_coe, hGc] at this
  refine ⟨𝓕 g, hint, hint1, fun x hxM hxk ↦ ?_⟩
  have hxt : x ∈ t := ⟨hxM, Set.mem_iInter₂.mpr fun k hk ↦ hxk k hk⟩
  have hinv := hg.continuous.fourierInv_fourier_eq (G.integrable (μ := volume)) hint
  rw [fourierMult_eq_fourierInv, hinv]
  simp only [g]
  rw [hf1.self_of_nhdsSet x hxt, Complex.ofReal_one, one_mul]

/-- **One `L¹` symbol for `1/S` on `E_{M,η}`.** -/
theorem exists_fourier_cellSincInv (M η : ℝ) (hη : 0 < η) :
    ∃ w : ℝ → ℂ, Integrable w ∧ ∀ x : ℝ, |x| ≤ M → (∀ k : ℤ, k ≠ 0 → η ≤ |x - 2 * π * k|) →
      (cellSinc x)⁻¹ = fourierMult w x := by
  obtain ⟨w, hw, -, hrep⟩ := exists_fourier_of_smooth (fun x hx ↦ contDiff_cellSinc.contDiffAt.inv hx) M η hη
  exact ⟨w, hw, hrep⟩

/-- **Dimension-free bound on `κ̂(ad_H)` under non-aliasing with margin.** For `M` and `η > 0` there is one `C` such
that for every dimension `d` and every Hermitian `H` whose eigenvalue differences satisfy `|λ_p − λ_q| ≤ M` and
`|λ_p − λ_q − 2πk| ≥ η` for all integers `k ≠ 0`: `‖κ̂(ad_H)‖ ≤ C`. -/
theorem exists_dimFree_cellAvgInv_bound (M η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, ∀ (d : ℕ) (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian),
      (∀ p q, |hH.eigenvalues p - hH.eigenvalues q| ≤ M) →
      (∀ p q, ∀ k : ℤ, k ≠ 0 → η ≤ |hH.eigenvalues p - hH.eigenvalues q - 2 * π * k|) →
      ‖cellAvgInv H‖ ≤ C := by
  obtain ⟨w, hw, hrep⟩ := exists_fourier_cellSincInv M η hη
  refine ⟨∫ t, ‖w t‖, fun d H hH hM hk ↦ ?_⟩
  set U : Matrix (Fin d) (Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  set R := Killing.Resolution.ofUnitary hUU hUU' hH.eigenvalues
  have hR : R.H = H := Killing.Resolution.ofUnitary_H hUU hUU' _ (eigen_decomp_of_isHermitian hH)
  have hS : ∀ p q, cellSinc (R.μ p - R.μ q) ≠ 0 := fun p q hz ↦ by
    obtain ⟨k, hk0, hke⟩ := (cellSinc_eq_zero_iff _).mp hz
    have := hk p q k hk0
    change η ≤ |R.μ p - R.μ q - 2 * π * k| at this
    rw [hke, sub_self, abs_zero] at this
    linarith
  exact opNorm_cellAvgInv_le_of_fourier R hR hH hS hw fun p q ↦ hrep _ (hM p q) (hk p q)

/-- **The first correction, dimension-free.** For `M` and `η > 0` there is one `C` such that for every dimension, every
family `H`, every `s` with `H(s)` Hermitian and eigenvalue differences in `E_{M,η}`: `‖Φ₁(s)‖ ≤ C ‖H'(s)‖`. -/
theorem exists_dimFree_PhiOn_one_bound (M η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, ∀ (d : ℕ) (D : Set ℝ) (H : ℝ → Matrix (Fin d) (Fin d) ℂ) (s : ℝ) (hH : (H s).IsHermitian),
      (∀ p q, |hH.eigenvalues p - hH.eigenvalues q| ≤ M) →
      (∀ p q, ∀ k : ℤ, k ≠ 0 → η ≤ |hH.eigenvalues p - hH.eigenvalues q - 2 * π * k|) →
      ‖PhiOn D H 1 s‖ ≤ C * ‖derivWithin H D s‖ := by
  obtain ⟨w, hw, -, hrep⟩ := exists_fourier_of_smooth (F := fun x ↦ I * (cellSinc' x * (cellSinc x)⁻¹))
    (fun x hx ↦ contDiffAt_const.mul (contDiff_cellSinc'.contDiffAt.mul (contDiff_cellSinc.contDiffAt.inv hx))) M η hη
  refine ⟨∫ t, ‖w t‖, fun d D H s hH hM hk ↦ ?_⟩
  set U : Matrix (Fin d) (Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  set R := Killing.Resolution.ofUnitary hUU hUU' hH.eigenvalues
  have hR : R.H = H s := Killing.Resolution.ofUnitary_H hUU hUU' _ (eigen_decomp_of_isHermitian hH)
  have hS : ∀ p q, cellSinc (R.μ p - R.μ q) ≠ 0 := fun p q hz ↦ by
    obtain ⟨k, hk0, hke⟩ := (cellSinc_eq_zero_iff _).mp hz
    have := hk p q k hk0
    change η ≤ |R.μ p - R.μ q - 2 * π * k| at this
    rw [hke, sub_self, abs_zero] at this
    linarith
  rw [PhiOn_one_eq_fAd_of_ne D H s R hR hS, R.fAd_congr (g := fourierMult w) fun p q _ ↦ by
    rw [div_eq_mul_inv]; exact hrep _ (hM p q) (hk p q)]
  exact norm_fAd_fourier_le R hR hH hw _

theorem evol_scale (A : 𝕄) (u : ℝ) : evol (u • A) 1 = evol A u := by
  simp only [evol, one_smul]
  congr 1
  rw [smul_comm]

/-- `‖e^{-iuA} − e^{-iuB}‖ ≤ |u| ‖A − B‖` for Hermitian `A, B`. -/
theorem norm_evol_sub_evol_le_mul {A B : 𝕄} (hA : A.IsHermitian) (hB : B.IsHermitian) (u : ℝ) :
    ‖evol A u - evol B u‖ ≤ |u| * ‖A - B‖ := by
  have hs : ∀ {C : 𝕄}, C.IsHermitian → (u • C).IsHermitian := fun {C} hC ↦ by
    unfold Matrix.IsHermitian at hC ⊢; rw [Matrix.conjTranspose_smul, hC, star_trivial]
  rw [← evol_scale A u, ← evol_scale B u]
  refine (norm_evol_sub_evol_le (hs hA) (hs hB)).trans_eq ?_
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]

/-- `‖X_θ^A − Y_θ^B‖ ≤ ‖X − Y‖ + 2|θ| ‖A − B‖ ‖Y‖` for the conjugations by `e^{iθA}`, `e^{iθB}`. -/
theorem norm_conjH_sub_le {A B : 𝕄} (hA : A.IsHermitian) (hB : B.IsHermitian) (X Y : 𝕄) (θ : ℝ) :
    ‖conjH A X θ - conjH B Y θ‖ ≤ ‖X - Y‖ + 2 * |θ| * ‖A - B‖ * ‖Y‖ := by
  have e : conjH A X θ - conjH B Y θ = evol A (-θ) * (X - Y) * evol A θ +
      (evol A (-θ) - evol B (-θ)) * Y * evol A θ + evol B (-θ) * Y * (evol A θ - evol B θ) := by
    simp only [conjH]; noncomm_ring
  rw [e]
  have h1 : ‖evol A (-θ) * (X - Y) * evol A θ‖ ≤ ‖X - Y‖ := by
    calc _ ≤ ‖evol A (-θ)‖ * ‖X - Y‖ * ‖evol A θ‖ := norm_mul₃_le
      _ ≤ 1 * ‖X - Y‖ * 1 := by gcongr; exacts [norm_evol_le hA _, norm_evol_le hA _]
      _ = _ := by ring
  have h2 : ‖(evol A (-θ) - evol B (-θ)) * Y * evol A θ‖ ≤ |θ| * ‖A - B‖ * ‖Y‖ := by
    calc _ ≤ ‖evol A (-θ) - evol B (-θ)‖ * ‖Y‖ * ‖evol A θ‖ := norm_mul₃_le
      _ ≤ (|-θ| * ‖A - B‖) * ‖Y‖ * 1 := by
        gcongr; exacts [norm_evol_sub_evol_le_mul hA hB _, norm_evol_le hA _]
      _ = _ := by rw [abs_neg]; ring
  have h3 : ‖evol B (-θ) * Y * (evol A θ - evol B θ)‖ ≤ |θ| * ‖A - B‖ * ‖Y‖ := by
    calc _ ≤ ‖evol B (-θ)‖ * ‖Y‖ * ‖evol A θ - evol B θ‖ := norm_mul₃_le
      _ ≤ 1 * ‖Y‖ * (|θ| * ‖A - B‖) := by
        gcongr; exacts [norm_evol_le hB _, norm_evol_sub_evol_le_mul hA hB _]
      _ = _ := by ring
  calc _ ≤ ‖evol A (-θ) * (X - Y) * evol A θ‖ + ‖(evol A (-θ) - evol B (-θ)) * Y * evol A θ‖ +
        ‖evol B (-θ) * Y * (evol A θ - evol B θ)‖ := norm_add₃_le
    _ ≤ _ := by linarith

theorem integrable_smul_conjH {w : ℝ → ℂ} (hw : Integrable w) {A : 𝕄} (hA : A.IsHermitian) (X : 𝕄) :
    Integrable fun t : ℝ ↦ w t • conjH A X (2 * π * t) := by
  refine Integrable.mono' (hw.norm.mul_const ‖X‖) (hw.aestronglyMeasurable.smul
    ((continuous_conjH A X).comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ ?_)
  rw [norm_smul, norm_conjH hA]

/-- **`s`-regularity of `Φ₁` without the dimension.** For `M`, `η > 0` there are `C₀, C₁` such that for every
dimension, family `H` and times `s, s'` with `H(s), H(s')` Hermitian and eigenvalue differences in `E_{M,η}`:
`‖Φ₁(s) − Φ₁(s')‖ ≤ C₀ ‖H'(s) − H'(s')‖ + C₁ ‖H(s) − H(s')‖ ‖H'(s')‖`. -/
theorem exists_dimFree_PhiOn_one_lipschitz (M η : ℝ) (hη : 0 < η) :
    ∃ C₀ C₁ : ℝ, ∀ (d : ℕ) (D : Set ℝ) (H : ℝ → Matrix (Fin d) (Fin d) ℂ) (s s' : ℝ)
      (hH : (H s).IsHermitian) (hH' : (H s').IsHermitian),
      (∀ p q, |hH.eigenvalues p - hH.eigenvalues q| ≤ M) →
      (∀ p q, ∀ k : ℤ, k ≠ 0 → η ≤ |hH.eigenvalues p - hH.eigenvalues q - 2 * π * k|) →
      (∀ p q, |hH'.eigenvalues p - hH'.eigenvalues q| ≤ M) →
      (∀ p q, ∀ k : ℤ, k ≠ 0 → η ≤ |hH'.eigenvalues p - hH'.eigenvalues q - 2 * π * k|) →
      ‖PhiOn D H 1 s - PhiOn D H 1 s'‖ ≤
        C₀ * ‖derivWithin H D s - derivWithin H D s'‖ + C₁ * ‖H s - H s'‖ * ‖derivWithin H D s'‖ := by
  obtain ⟨w, hw, hw1, hrep⟩ := exists_fourier_of_smooth (F := fun x ↦ I * (cellSinc' x * (cellSinc x)⁻¹))
    (fun x hx ↦ contDiffAt_const.mul (contDiff_cellSinc'.contDiffAt.mul (contDiff_cellSinc.contDiffAt.inv hx))) M η hη
  refine ⟨∫ t, ‖w t‖, 4 * π * ∫ t, ‖t‖ * ‖w t‖, fun d D H s s' hH hH' hM hk hM' hk' ↦ ?_⟩
  -- `Φ₁` as a Fourier integral at any time whose roots lie in `E_{M,η}`
  have hrepr : ∀ (u : ℝ) (hu : (H u).IsHermitian), (∀ p q, |hu.eigenvalues p - hu.eigenvalues q| ≤ M) →
      (∀ p q, ∀ k : ℤ, k ≠ 0 → η ≤ |hu.eigenvalues p - hu.eigenvalues q - 2 * π * k|) →
      PhiOn D H 1 u = ∫ t, w t • conjH (H u) (derivWithin H D u) (2 * π * t) := by
    intro u hu hMu hku
    set U : Matrix (Fin d) (Fin d) ℂ := (hu.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
    have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
    have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
    set R := Killing.Resolution.ofUnitary hUU hUU' hu.eigenvalues
    have hR : R.H = H u := Killing.Resolution.ofUnitary_H hUU hUU' _ (eigen_decomp_of_isHermitian hu)
    have hS : ∀ p q, cellSinc (R.μ p - R.μ q) ≠ 0 := fun p q hz ↦ by
      obtain ⟨k, hk0, hke⟩ := (cellSinc_eq_zero_iff _).mp hz
      have := hku p q k hk0
      change η ≤ |R.μ p - R.μ q - 2 * π * k| at this
      rw [hke, sub_self, abs_zero] at this
      linarith
    rw [PhiOn_one_eq_fAd_of_ne D H u R hR hS, R.fAd_congr (g := fourierMult w) fun p q _ ↦ by
      rw [div_eq_mul_inv]; exact hrep _ (hMu p q) (hku p q), fAd_fourier_eq R hR hw]
  rw [hrepr s hH hM hk, hrepr s' hH' hM' hk', ← integral_sub (integrable_smul_conjH hw hH _)
    (integrable_smul_conjH hw hH' _)]
  set X := derivWithin H D s
  set Y := derivWithin H D s'
  have hg : Integrable fun t : ℝ ↦ ‖w t‖ * ‖X - Y‖ + 4 * π * ‖H s - H s'‖ * ‖Y‖ * (‖t‖ * ‖w t‖) :=
    (hw.norm.mul_const _).add (hw1.const_mul _)
  refine (norm_integral_le_of_norm_le hg (Eventually.of_forall fun t ↦ ?_)).trans_eq ?_
  · rw [← smul_sub, norm_smul]
    have hc := norm_conjH_sub_le hH hH' X Y (2 * π * t)
    have h2 : |2 * π * t| = 2 * π * ‖t‖ := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), Real.norm_eq_abs]
    rw [h2] at hc
    calc ‖w t‖ * ‖conjH (H s) X (2 * π * t) - conjH (H s') Y (2 * π * t)‖ ≤
        ‖w t‖ * (‖X - Y‖ + 2 * (2 * π * ‖t‖) * ‖H s - H s'‖ * ‖Y‖) := by gcongr
      _ = _ := by ring
  · rw [integral_add (hw.norm.mul_const _) (hw1.const_mul _), integral_mul_const, integral_const_mul]
    ring

end RoundedClocksExt
