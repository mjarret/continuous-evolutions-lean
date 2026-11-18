/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersQuantDysonGen
public import RoundedClocksExt.AllOrdersKhatInverse

/-!
# The κ̂ step: dimension-free derivative bounds for the correction map on the jet space

Eighth brick of the dimension-free constants (FORKS F17). The jet factorization of pass 8 writes
`PhiOn D H (n+1) = G ∘ J` with `G(p) = -i S(ad_{p.1})⁻¹ U_{n+1}(p, 1/2)` on the jet space
`𝕄 × (Fin N → Fin N → 𝕄)`. For `‖ad_X‖ < 2π` the inverse cell average is `κ̂(ad_X)`
(`cellAvgInv_eq_khatOp`, from `cellAvg_khatOp` and `isUnit_cellAvgL_of_norm_adL`), so `G` agrees with
`jetCorrMap N (n+1) : p ↦ -i κ̂(ad_{p.1}) U_{n+1}(p, 1/2)` there (`jetCorrMap_eq`), and the series bound
`norm_iteratedFDerivWithin_commutatorSeries_comp_le` (with `H = fst`, `Y = U_{n+1}(·, 1/2)` bounded by
`norm_iteratedFDeriv_dysonG_genJet_le`) gives

`‖D^k jetCorrMap N n (p)‖ ≤ Σ_{i≤k} C(k,i) i! (Σ_{j≤i} κ̂^{(j)}(w)) 2ⁱ · dysonBound (genBound w ‖p.2‖) n (k-i)`

for `‖ad_{p.1}‖ ≤ w < 2π` (`norm_iteratedFDeriv_jetCorrMap_le`): a constant depending only on `w`, the table
norm `‖p.2‖`, `n` and `k`. The width hypothesis of Theorem `all` gives `‖ad_{H(s)}‖ ≤ w`
(`norm_adL_le_of_eigenvalues`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## The inverse cell average is `κ̂(ad_X)` for `‖ad_X‖ < 2π` -/

/-- `S(ad_X)` is invertible for `‖ad_X‖ < 2π` (surjective by `cellAvg_khatOp`, hence bijective). -/
theorem isUnit_cellAvgL_of_norm_adL [NeZero d] {X : 𝕄} (hX : ‖adL X‖ < 2 * π) :
    IsUnit (cellAvgL X) := by
  have hsurj : Function.Surjective (cellAvgL X) := fun Y ↦
    ⟨khatOp X Y, by rw [cellAvgL_apply]; exact cellAvg_khatOp hX Y⟩
  have hinj : Function.Injective (cellAvgL X) :=
    (LinearMap.injective_iff_surjective (f := (cellAvgL X : 𝕄 →ₗ[ℝ] 𝕄))).mpr hsurj
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hinj, hsurj⟩

/-- `S(ad_X)⁻¹ Y = κ̂(ad_X) Y` for `‖ad_X‖ < 2π`. -/
theorem cellAvgInv_eq_khatOp [NeZero d] {X : 𝕄} (hX : ‖adL X‖ < 2 * π) (Y : 𝕄) :
    cellAvgInv X Y = khatOp X Y := by
  have h := cellAvg_khatOp hX Y
  rw [← cellAvgL_apply] at h
  calc cellAvgInv X Y = cellAvgInv X (cellAvgL X (khatOp X Y)) := by rw [h]
    _ = khatOp X Y := cellAvgInv_cellAvgL (isUnit_cellAvgL_of_norm_adL hX) _

/-- The width hypothesis in operator form: eigenvalue differences `≤ w` give `‖ad_H‖ ≤ w`. -/
theorem norm_adL_le_of_eigenvalues [NeZero d] {H : 𝕄} (hH : H.IsHermitian) {w : ℝ} (hw0 : 0 ≤ w)
    (hwidth : ∀ p q, |hH.eigenvalues p - hH.eigenvalues q| ≤ w) : ‖adL H‖ ≤ w := by
  haveI : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ hH.eigenvalues Finset.univ_nonempty
  have hev : ∀ i, hH.eigenvalues i ∈ Icc (hH.eigenvalues i₀) (hH.eigenvalues i₀ + w) := by
    intro i
    refine ⟨hi₀ i (Finset.mem_univ i), ?_⟩
    have := (le_abs_self _).trans (hwidth i i₀)
    linarith
  have hb := norm_sub_smul_one_le_of_eigenvalues hH hw0 hev
  refine ContinuousLinearMap.opNorm_le_bound _ hw0 fun E ↦ ?_
  refine (norm_adL_apply_le H E (((hH.eigenvalues i₀ + w / 2 : ℝ)) : ℂ)).trans ?_
  have hE := norm_nonneg E
  nlinarith

/-! ## The correction map on the jet space -/

/-- `p ↦ -i κ̂(ad_{p.1}) U_n(p, 1/2)` on the jet space: the map `G` of the jet factorization of the
corrections, with `κ̂(ad)` in place of the inverse cell average. -/
def jetCorrMap (N n : ℕ) (p : 𝕄 × (Fin N → Fin N → 𝕄)) : 𝕄 :=
  (-I) • khatOp p.1 (dysonG (fun m τ ↦ genJet N m (p, τ)) n (1 / 2))

theorem jetCorrMap_eq [NeZero d] (N n : ℕ) {p : 𝕄 × (Fin N → Fin N → 𝕄)} (hp : ‖adL p.1‖ < 2 * π) :
    (-I) • cellAvgInv p.1 (dysonG (fun m τ ↦ genJet N m (p, τ)) n (1 / 2)) = jetCorrMap N n p := by
  unfold jetCorrMap
  rw [cellAvgInv_eq_khatOp hp]

/-- **Derivative bounds for the correction map on the jet space, dimension-free:** for
`‖ad_{p.1}‖ ≤ w < 2π`,
`‖D^k jetCorrMap N n (p)‖ ≤ Σ_{i≤k} C(k,i) i! (Σ_{j≤i} κ̂^{(j)}(w)) 2ⁱ · dysonBound (genBound w ‖zeroHead p.2‖) n (k-i)`. -/
theorem norm_iteratedFDeriv_jetCorrMap_le [NeZero d] (N n : ℕ) {w : ℝ} (hw : w < 2 * π)
    {p : 𝕄 × (Fin N → Fin N → 𝕄)} (hp : ‖adL p.1‖ ≤ w) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (jetCorrMap N n) p‖ ≤
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        (i.factorial * (∑ j ∈ Finset.range (i + 1), iteratedDeriv j (scalarSeries khatCoeff) w) *
          2 ^ i) *
        dysonBound (genBound w ‖zeroHead p.2‖) n (k - i) := by
  obtain ⟨Lf, hLf, hLfn⟩ := exists_fst_clm (d := d) N
  obtain ⟨Lneg, hLneg, hLnegn⟩ := exists_negI_smul_clm (d := d)
  obtain ⟨La, hLa⟩ := exists_adL_clm (d := d)
  set S : Set (𝕄 × (Fin N → Fin N → 𝕄)) := {x | ‖adL (Lf x)‖ < 2 * π} with hSdef
  have hcont : Continuous fun x : 𝕄 × (Fin N → Fin N → 𝕄) ↦ ‖adL (Lf x)‖ := by
    have : (fun x : 𝕄 × (Fin N → Fin N → 𝕄) ↦ ‖adL (Lf x)‖) = fun x ↦ ‖La (Lf x)‖ :=
      funext fun x ↦ by rw [hLa]
    rw [this]
    exact (continuous_norm (E := 𝕄 →L[ℂ] 𝕄)).comp (La.continuous.comp Lf.continuous)
  have hS : IsOpen S := isOpen_lt hcont continuous_const
  have hpS : p ∈ S := by
    show ‖adL (Lf p)‖ < 2 * π
    rw [hLf]; exact hp.trans_lt hw
  -- the Dyson coefficient at `τ = 1/2` as a function of the jet point
  set Y : 𝕄 × (Fin N → Fin N → 𝕄) → 𝕄 :=
    fun x ↦ dysonG (fun m τ ↦ genJet N m (x, τ)) n (1 / 2) with hYdef
  have hYsm : ContDiff ℝ ∞ Y := by
    have h := (contDiff_dysonG_param (E := 𝕄 × (Fin N → Fin N → 𝕄)) (g := fun m r ↦ genJet N m r)
      (fun m ↦ contDiff_genJet N m) n).comp (contDiff_id.prodMk (contDiff_const (c := (1 / 2 : ℝ))))
    exact h
  have hH : ContDiffOn ℝ k (fun x ↦ Lf x) S := Lf.contDiff.contDiffOn
  have hY : ContDiffOn ℝ k Y S := hYsm.contDiffOn.of_le (natCast_le_infty k)
  have hst : ∀ z ∈ S, ‖adL (Lf z)‖ < 2 * π := fun z hz ↦ hz
  have hHx : ‖adL (Lf p)‖ ≤ w := by rw [hLf]; exact hp
  have hD : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDerivWithin ℝ i (fun x ↦ Lf x) S p‖ ≤ (1 : ℝ) ^ i := by
    intro i hi _
    rw [iteratedFDerivWithin_of_isOpen i hS hpS]
    exact (norm_iteratedFDeriv_clm_le Lf p hi).trans (pow_le_pow_left₀ (norm_nonneg _) hLfn i)
  -- `-i` is absorbed into the vector: `-i κ̂(ad_X) U = κ̂(ad_X) (-i U)`
  have hY' : ContDiffOn ℝ k (Lneg ∘ Y) S :=
    (Lneg.contDiff.comp hYsm).contDiffOn.of_le (natCast_le_infty k)
  have hfun : jetCorrMap N n = fun x ↦ commutatorSeries khatCoeff (Lf x) ((Lneg ∘ Y) x) := by
    funext x
    show (-I) • commutatorSeries khatCoeff x.1 (dysonG (fun m τ ↦ genJet N m (x, τ)) n (1 / 2)) =
      commutatorSeries khatCoeff (Lf x) (Lneg (Y x))
    rw [hLf, hLneg]
    exact (map_smul (algebraSeries khatCoeff (adL x.1)) (-I) _).symm
  rw [hfun, ← iteratedFDerivWithin_of_isOpen k hS hpS]
  have h := norm_iteratedFDerivWithin_commutatorSeries_comp_le nonnegativeSeries_khatCoeff hH hY'
    hS.uniqueDiffOn hst hpS hHx hw hD
  refine h.trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [mul_one, iteratedFDerivWithin_of_isOpen (k - i) hS hpS]
  have hw0 : 0 ≤ w := (ContinuousLinearMap.opNorm_nonneg _).trans hp
  have hS0 : 0 ≤ ∑ j ∈ Finset.range (i + 1), iteratedDeriv j (scalarSeries khatCoeff) w :=
    Finset.sum_nonneg fun j _ ↦ iteratedDeriv_scalarSeries_nonneg nonnegativeSeries_khatCoeff j hw0 hw
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Lneg.norm_iteratedFDeriv_comp_left hYsm.contDiffAt (n := k - i) (natCast_le_infty _)).trans ?_
  have hdys := norm_iteratedFDeriv_dysonG_genJet_le N hw hp n (k - i) (1 / 2) (by constructor <;> norm_num)
  calc ‖Lneg‖ * ‖iteratedFDeriv ℝ (k - i) Y p‖ ≤
        1 * dysonBound (genBound w ‖zeroHead p.2‖) n (k - i) := by gcongr
    _ = dysonBound (genBound w ‖zeroHead p.2‖) n (k - i) := one_mul _

end RoundedClocksExt
