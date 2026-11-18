/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersRieszMat
public import RoundedClocksExt.AllOrdersLinearNaturalQ
public import RoundedClocksExt.AllOrdersLinearDiag
public import RoundedClocksExt.AllOrdersLinearRec
public import RoundedClocksExt.AllOrdersLinearWeight

/-!
# Target H2: the diagonal coefficients of `Φ_m` are natural functionals of weight `m`

`linear-identity.tex`, thm:H2rec, step (i). Admissible families are smooth on `ℝ`, Hermitian with simple spectrum
and non-aliased at every point (`QD`). The diagonal coefficient `φ_p = tr(P_p(0) Φ_m(0))` (times the identity, so
that it lives in the space of matrix-valued functionals) is

* natural (`isNatural_diagF`): smooth along smooth admissible families with any normed parameter space, by the
  matrix-space Riesz argument (`contDiff_eigProjF_comp`) and the joint smoothness of the corrections;
* of weight `m` (`natW_diagN`): dilating time fixes `P_p(0)` and multiplies `Φ_m(0)` by `c^m`;
* with time derivative `tr(P_p′ Φ_m) − tr(P_p (σ_m(½) − σ_m(−½)))` (`natD_diagN_apply`), where the second term only
  involves orders below `m` (`PhiOn_commutant_deriv`).

Hence, by the local antiderivative (`NatQ.local_antideriv`), `φ_p = −Σ_{r ≤ m} β_r D^r f^{r+1}(D φ_p)`
(`diagN_local_antideriv`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt.H2

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The admissibility condition of the linear recursion: Hermitian with simple spectrum, and non-aliased. -/
def QD (M : 𝕄) : Prop := SimpleHerm M ∧ IsUnit (cellAvgL M)

/-- The trace as a real continuous linear map. -/
def traceR : 𝕄 →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap ((Matrix.traceLinearMap (Fin d) ℂ ℂ).restrictScalars ℝ)

theorem traceR_apply (X : 𝕄) : traceR X = trace X := rfl

theorem PhiOn_contDiff_of_adm {H : ℝ → 𝕄} (hH : NatQ.Adm QD H) (m : ℕ) : ContDiff ℝ ∞ (PhiOn univ H m) :=
  contDiffOn_univ.1 (contDiffOn_PhiOn_of_isUnit uniqueDiffOn_univ H (fun s _ ↦ (hH.2 s).2) hH.1.contDiffOn m)

open Classical in
/-- The `p`-th diagonal coefficient `tr(P_p(0) Φ_m(0))` of the `m`-th correction, times the identity (zero off
admissible families). -/
def diagF (m : ℕ) (p : Fin d) (H : ℝ → 𝕄) : 𝕄 :=
  if NatQ.Adm QD H then trace (eigProjF (H 0) p * PhiOn univ H m 0) • (1 : 𝕄) else 0

theorem diagF_of_adm (m : ℕ) (p : Fin d) {H : ℝ → 𝕄} (hH : NatQ.Adm QD H) :
    diagF m p H = trace (eigProjF (H 0) p * PhiOn univ H m 0) • (1 : 𝕄) := if_pos hH

/-- **Naturality.** -/
theorem isNatural_diagF (m : ℕ) (p : Fin d) : NatQ.IsNatural QD (diagF (d := d) m p) := by
  refine ⟨fun H hH ↦ if_neg hH, ?_⟩
  intro E _ _ H hsm hu
  have hadm : ∀ e : E, NatQ.Adm QD (fun x ↦ H (e, x)) :=
    fun e ↦ ⟨hsm.comp (contDiff_const.prodMk contDiff_id), fun _ ↦ hu _⟩
  have hP : ContDiff ℝ ∞ (fun e : E ↦ eigProjF (H (e, 0)) p) :=
    contDiff_eigProjF_comp (hsm.comp (contDiff_id.prodMk contDiff_const)) (fun e ↦ (hu (e, 0)).1) p
  have hΦ : ContDiff ℝ ∞ (fun e : E ↦ PhiOn univ (fun s ↦ H (e, s)) m 0) :=
    (contDiff_PhiOn_param H hsm (fun q ↦ (hu q).2) m).comp
      (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ))))
  have htr : ContDiff ℝ ∞ (fun e : E ↦ traceR (eigProjF (H (e, 0)) p * PhiOn univ (fun s ↦ H (e, s)) m 0)) :=
    (traceR (d := d)).contDiff.comp (hP.mul hΦ)
  convert htr.smul (contDiff_const (c := (1 : 𝕄))) using 1
  funext e
  rw [diagF_of_adm m p (hadm e)]
  rfl

/-- The diagonal coefficient as a natural functional. -/
def diagN (m : ℕ) (p : Fin d) : NatQ.natSub (QD (d := d)) := ⟨diagF m p, isNatural_diagF m p⟩

theorem diagN_val (m : ℕ) (p : Fin d) : (diagN (d := d) m p).1 = diagF m p := rfl

theorem diagF_comp_mul (m : ℕ) (p : Fin d) {H : ℝ → 𝕄} (hH : NatQ.Adm QD H) (c : ℝ) :
    diagF m p (fun x ↦ H (c * x)) = (c ^ m) • diagF m p H := by
  rw [diagF_of_adm m p (hH.comp (by fun_prop)), diagF_of_adm m p hH,
    PhiOn_comp_mul H hH.1 (fun s ↦ (hH.2 s).2) c m 0]
  simp only [mul_zero]
  rw [Matrix.mul_smul, trace_smul, smul_assoc]

/-- **Weight `m`.** `W φ_p = m φ_p`. -/
theorem natW_diagN (m : ℕ) (p : Fin d) : NatQ.natW (diagN (d := d) m p) = (m : ℝ) • diagN m p := by
  apply Subtype.ext; funext H
  simp only [Submodule.coe_smul, Pi.smul_apply]
  by_cases hH : NatQ.Adm QD H
  · rw [NatQ.natW_apply _ hH]
    have e : (fun c : ℝ ↦ (diagN (d := d) m p).1 (fun x ↦ H (c * x))) = fun c : ℝ ↦ (c ^ m) • diagF m p H :=
      funext fun c ↦ diagF_comp_mul m p hH c
    rw [e, ((hasDerivAt_pow m (1 : ℝ)).smul_const (diagF m p H)).deriv, diagN_val]
    simp
  · rw [NatQ.natW_not _ hH, diagN_val, diagF, if_neg hH, smul_zero]

/-- Eigenprojections commute with their matrix. -/
theorem eigProjF_commute {M : 𝕄} (hM : M.IsHermitian) (p : Fin d) : eigProjF M p * M = M * eigProjF M p := by
  rw [eigProjF_of_herm hM]
  have h := (Killing.Resolution.ofHermitian hM).H_comm_P p
  rw [Killing.Resolution.ofHermitian_H] at h
  exact h.symm

/-- **The time derivative of the diagonal coefficient.** For an admissible family,
`D φ_p = (tr(P_p′(0) Φ_m(0)) − tr(P_p(0) (σ_m(½) − σ_m(−½)))) · 1`, where `σ_m` (`vLow2`) only involves `H` and the
corrections of order below `m`. -/
theorem natD_diagN_apply [NeZero d] {m : ℕ} (hm : 1 ≤ m) (p : Fin d) {H : ℝ → 𝕄} (hH : NatQ.Adm QD H) :
    (NatQ.natD (diagN (d := d) m p)).1 H =
      (trace (deriv (fun τ ↦ eigProjF (H τ) p) 0 * PhiOn univ H m 0)
        - trace (eigProjF (H 0) p *
            (vLow2 H (PhiOn univ H) m 0 (1 / 2) - vLow2 H (PhiOn univ H) m 0 (-1 / 2)))) • (1 : 𝕄) := by
  rw [NatQ.natD_apply _ hH]
  have e : (fun τ ↦ (diagN (d := d) m p).1 (fun x ↦ H (x + τ))) =
      fun τ ↦ traceR (eigProjF (H τ) p * PhiOn univ H m τ) • (1 : 𝕄) := by
    funext τ
    rw [diagN_val, diagF_of_adm m p (hH.comp (by fun_prop)), PhiOn_comp_add H τ m 0, traceR_apply]
    simp only [zero_add]
  have hPs : ContDiff ℝ ∞ (fun τ ↦ eigProjF (H τ) p) := contDiff_eigProjF_comp hH.1 (fun s ↦ (hH.2 s).1) p
  have hPd : HasDerivAt (fun τ ↦ eigProjF (H τ) p) (deriv (fun τ ↦ eigProjF (H τ) p) 0) 0 :=
    ((hPs.differentiable (by simp)) 0).hasDerivAt
  have hΦd : HasDerivAt (PhiOn univ H m) (deriv (PhiOn univ H m) 0) 0 :=
    (((PhiOn_contDiff_of_adm hH m).differentiable (by simp)) 0).hasDerivAt
  have hprod := ((traceR (d := d)).hasFDerivAt.comp_hasDerivAt 0 (hPd.mul hΦd)).smul_const (1 : 𝕄)
  have hprod' : HasDerivAt (fun τ ↦ traceR (eigProjF (H τ) p * PhiOn univ H m τ) • (1 : 𝕄))
      (traceR (deriv (fun τ ↦ eigProjF (H τ) p) 0 * PhiOn univ H m 0 +
        eigProjF (H 0) p * deriv (PhiOn univ H m) 0) • (1 : 𝕄)) 0 := hprod
  rw [e, hprod'.deriv]
  simp only [map_add, traceR_apply]
  have hherm : ∀ s, (H s).IsHermitian := fun s ↦ (hH.2 s).1.1
  have hc := PhiOn_commutant_deriv hH.1 hherm (fun s ↦ (hH.2 s).2) hm 0 (eigProjF_commute (hherm 0) p)
  rw [hc, ← sub_eq_add_neg]

/-- **The local antiderivative for the diagonal coefficients.** `φ_p = −Σ_{r ≤ m} β_r D^r f^{r+1}(D φ_p)`. -/
theorem diagN_local_antideriv {m : ℕ} (hm : 1 ≤ m) (p : Fin d) :
    diagN (d := d) m p = -∑ r ∈ Finset.range (m + 1),
      ((2 : ℝ) ^ (r + 1) * ((2 * m - r - 1).factorial : ℝ) / (((r + 1).factorial : ℝ) * ((2 * m).factorial : ℝ)))
        • NatQ.natD^[r] (NatQ.natF^[r + 1] (NatQ.natD (diagN m p))) :=
  NatQ.local_antideriv hm (natW_diagN m p)

end RoundedClocksExt.H2
