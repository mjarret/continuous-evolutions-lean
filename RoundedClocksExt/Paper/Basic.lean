/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module

public import RoundedClocksExt.AllOrdersNonAliased
public import RoundedClocksExt.AllOrdersMagnusNA
public import RoundedClocksExt.AllOrdersAliasedSelected
public import RoundedClocksExt.AllOrdersSamples
public import RoundedClocksExt.AllOrdersPsiGammaClock
public import RoundedClocksExt.AllOrdersApproxInverseJetSpec
public import RoundedClocksExt.AllOrdersIntervalExt
public import RoundedClocksExt.AllOrdersLinearH2Rec
public import RoundedClocksExt.AllOrdersExpTools
public import RoundedClocksExt.AllOrdersSamplesAny

/-!
# The paper's vocabulary

This file names the objects of the paper (`paper/main.tex`, §2–§3, §5) so that the statements in
`RoundedClocksExt.Paper.Statements` read as the paper does. Everything here is an `abbrev` (or a
`structure` bundling standing hypotheses) for an object defined elsewhere in the development; the
abbreviations unfold by definition, so a statement in this vocabulary *is* the statement of the
underlying declaration.

## Setting (paper §2)

Throughout, `d` is the dimension, matrices are `𝕄 = Matrix (Fin d) (Fin d) ℂ` with the operator
norm, `H : ℝ → 𝕄` is a family whose values on `[0, 1]` are the paper's `H(s)`, and `T` is the
number of steps (a natural number, `T ≥ 2` in the statements).

| paper | here | underlying declaration |
|---|---|---|
| `H(s)` Hermitian on `[0,1]` | `HermitianFamily H` | `(H s).IsHermitian` |
| `𝐔`, the evolution of `H(t/T)` on `[0,T]` | `IsEvolutionOf H T U` | `IsEvolution` |
| `U(t₁ ← t₀) = U(t₁) U(t₀)⁻¹` | `propagator U t₁ t₀` | `U t₁ * star (U t₀)` |
| `e^{-iuΩ}` | `evol Ω u` | `evol` |
| `𝒲_T = e^{-iH((T-1)/T)} ⋯ e^{-iH(0)}` | `stepProduct H T` | `(unitProduct H T).1` |
| `e^{-iH((T-1)/T)} ⋯ e^{-iH(1/T)}` | `bulkProduct H T` | `orderedProd` |
| `V(T)`, the rounded clock (eq:rounded) | `clock H T` | `roundedClock` |
| width `≤ w` (eq:na) | `Width H w` | eigenvalue differences |
| non-aliased (eq:na) | `NonAliasedFamily H` | `NonAliased` |
| margin `η` from `2π(ℤ∖0)` | `Margin H η` | `SpecMargin` |
| cell average `∫ X_τ dτ = κ([Ω,·])⁻¹ X` | `cellAverage Ω` | `cellAvgL` |
| `κ([Ω,·])` | `kappa Ω` | `cellAvgInv` |
| `Φ_n` (Definition `def:corr`, Magnus form) | `Φ H n` | `PhiMagnus (Icc 0 1) H n` |
| `Φ_n` in Dyson form | `ΦDyson H n` | `PhiOn (Icc 0 1) H n` |
| `ℓ_j([Ω,·])` (§4) | `ell Ω j` | `conjH` |
| `H_K = H + Σ_{n ≤ K} T^{-n} Φ_n` | `correctedH H K T` | `corrGen` |
| `Ψ_n` (optimized sample corrections) | `Ψ H n` | `gammaOn (Icc 0 1) H n` |
| `H + Σ_{n ≤ K} T^{-n} Ψ_n` | `sampleFamily H K T` | `gammaFam` |
| a fold `H̃` of `H` in windows `[a(s), a(s)+w]` | `IsFold H a w F` | `evol (F s) 1 = evol (H s) 1` |
| non-aliased on an interval `D` (App. A) | `NonAliasedOn D H` | `NonAliased` |
| the fold `F` of a walk `W` along a cut `c` (App. B) | `IsWalkFold W c w F` | `evol (F s) 1 = W s` |
| analytic setting of Thm 3.5 | `AnalyticHyp ρ₀ h w H`, `AnalyticCorrection ρ E` | `stripDom` |
| flat ends | `FlatEnds H` | `iteratedDerivWithin` |
| a band, its projection `P(s)` | `HasBand H a b`, `bandProj H a b s` | `spectralWindowProjector` |
| `H + Σ T^{-n} X_n` | `trialH H X K T` | `corrGen` |

The Magnus-form/Dyson-form bridge is `Φ_eq_ΦDyson` below; standing hypotheses of the paper's
theorems are bundled as `JetBound K b H`, `WidthHyp K w b H` (the paper's `W(K, w, b)`) and
`MarginHyp K η b H`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator ContDiff
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt.Paper

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## Families, evolutions, products -/

/-- **Hermitian family on `[0, 1]`** (paper §2): every `H(s)`, `s ∈ [0, 1]`, is Hermitian. Values off
`[0, 1]` are never used. -/
abbrev HermitianFamily (H : ℝ → 𝕄) : Prop := ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian

/-- **The evolution `𝐔` of `H(t/T)`, `t ∈ [0, T]`** (paper §2): `U` is continuous and unitary on
`[0, T]`, `U(0) = 1`, and `iU' = H(t/T) U` off a countable set (the earlier paper's predicate
`IsEvolution`). -/
abbrev IsEvolutionOf (H : ℝ → 𝕄) (T : ℕ) (U : ℝ → 𝕄) : Prop :=
  IsEvolution (fun t ↦ H (t / T)) U 0 T

/-- **Two-time evolution `U(t₁ ← t₀) = U(t₁) U(t₀)⁻¹`** (paper §2, end time first). For a unitary
family `U(t₀)⁻¹ = U(t₀)^†`, which is what is written here. -/
abbrev propagator (U : ℝ → 𝕄) (t₁ t₀ : ℝ) : 𝕄 := U t₁ * star (U t₀)

/-- **The `T`-step product `𝒲_T = e^{-iH((T-1)/T)} ⋯ e^{-iH(1/T)} e^{-iH(0)}`** (paper §2;
[RC] Definition 2.3). -/
abbrev stepProduct (H : ℝ → 𝕄) (T : ℕ) : 𝕄 := (unitProduct H T).1

/-- **The bulk of the product, `e^{-iH((T-1)/T)} ⋯ e^{-iH(1/T)}`**: the `T - 1` interior unit steps
(later factors on the left). -/
abbrev bulkProduct (H : ℝ → 𝕄) (T : ℕ) : 𝕄 :=
  orderedProd (T - 1) (fun j : Fin (T - 1) ↦ evol (H ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1)

/-- **The rounded clock `V(T) = e^{-iH(1)/2} 𝒲_T e^{iH(0)/2}`** (paper eq. `eq:rounded`). -/
abbrev clock (H : ℝ → 𝕄) (T : ℕ) : 𝕄 := roundedClock H T

/-! ## Width, non-aliasing, margin (paper eq. `eq:na`) -/

/-- **Width `≤ w`** (paper eq. `eq:na`, second case): `H` is Hermitian on `[0, 1]` and every
eigenvalue difference `λ_p(s) − λ_q(s)` has modulus `≤ w`. The paper's hypothesis `w < 2π` is
stated separately where it is used. -/
structure Width (H : ℝ → 𝕄) (w : ℝ) : Prop where
  /-- `H(s)` is Hermitian on `[0, 1]`. -/
  herm : HermitianFamily H
  /-- `|λ_p(s) − λ_q(s)| ≤ w` for all `s ∈ [0, 1]` and all `p, q`. -/
  width : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q,
    |(herm s hs).eigenvalues p - (herm s hs).eigenvalues q| ≤ w

/-- **Non-aliased family** (paper eq. `eq:na`, first case): `H` is Hermitian on `[0, 1]` and no
eigenvalue difference `λ_p(s) − λ_q(s)` lies in `2π(ℤ ∖ {0})`. -/
structure NonAliasedFamily (H : ℝ → 𝕄) : Prop where
  /-- `H(s)` is Hermitian on `[0, 1]`. -/
  herm : HermitianFamily H
  /-- No `λ_p(s) − λ_q(s)` is a nonzero integer multiple of `2π`. -/
  nonAliased : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), NonAliased (herm s hs)

/-- **Margin `η`**: every eigenvalue difference of `H(s)`, `s ∈ [0, 1]`, is at distance `≥ η` from
`2π(ℤ ∖ {0})`. For `η > 0` this is a quantitative form of non-aliasing. -/
structure Margin (H : ℝ → 𝕄) (η : ℝ) : Prop where
  /-- `H(s)` is Hermitian on `[0, 1]`. -/
  herm : HermitianFamily H
  /-- `|λ_p(s) − λ_q(s) − 2πk| ≥ η` for `k ≠ 0`. -/
  margin : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), SpecMargin (herm s hs) η

/-- **Flat ends**: every derivative of order `≥ 1` of `H` (within `[0, 1]`) vanishes at `s = 0` and
at `s = 1`. -/
structure FlatEnds (H : ℝ → 𝕄) : Prop where
  /-- `H^{(m)}(0) = 0` for `m ≥ 1`. -/
  flat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0
  /-- `H^{(m)}(1) = 0` for `m ≥ 1`. -/
  flat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0

/-- Width `w < 2π` implies non-aliasing (paper §2, after eq. `eq:kapbound`). -/
theorem Width.nonAliasedFamily {H : ℝ → 𝕄} {w : ℝ} (h : Width H w) (hw : w < 2 * π) :
    NonAliasedFamily H :=
  ⟨h.herm, fun s hs ↦ nonAliased_of_width (h.herm s hs) hw (h.width s hs)⟩

/-- A positive margin implies non-aliasing. -/
theorem Margin.nonAliasedFamily {H : ℝ → 𝕄} {η : ℝ} (h : Margin H η) (hη : 0 < η) :
    NonAliasedFamily H :=
  ⟨h.herm, fun s hs ↦ nonAliased_of_margin (h.herm s hs) hη (h.margin s hs)⟩

/-! ## The cell average and `κ` (paper §2, eq. `eq:dexp`) -/

/-- **The cell average** `X ↦ ∫_{-1/2}^{1/2} X_τ dτ = κ([Ω,·])⁻¹ X`, `X_τ = e^{iτΩ} X e^{-iτΩ}`,
as a real-linear map. -/
abbrev cellAverage (Ω : 𝕄) : 𝕄 →L[ℝ] 𝕄 := cellAvgL Ω

/-- **`κ([Ω,·])`, the inverse of the cell average**, `κ(x) = (x/2)/sin(x/2)` acting root space by
root space (a junk value when the cell average is not invertible). -/
abbrev kappa (Ω : 𝕄) : 𝕄 →L[ℝ] 𝕄 := cellAvgInv Ω

/-- The cell average at `Ω` is invertible iff `Ω` is non-aliased (paper §2: "the derivative of the
exponential at `Ω` is invertible if and only if `Ω` is non-aliased"). -/
theorem isUnit_cellAverage_iff {Ω : 𝕄} (hΩ : Ω.IsHermitian) :
    IsUnit (cellAverage Ω) ↔ NonAliased hΩ :=
  isUnit_cellAvgL_iff_nonAliased hΩ

theorem NonAliasedFamily.isUnit {H : ℝ → 𝕄} (h : NonAliasedFamily H) :
    ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAverage (H s)) :=
  fun s hs ↦ (isUnit_cellAverage_iff (h.herm s hs)).mpr (h.nonAliased s hs)

/-! ## Non-aliasing on a general interval (paper Appendix A) -/

/-- **`H` is non-aliased on `D`** (paper Appendix A, where the corrections are built on any interval
`D`): `H(s)` is Hermitian for `s ∈ D` and no eigenvalue difference lies in `2π(ℤ ∖ {0})`.
`NonAliasedFamily H` is the case `D = [0, 1]` (`NonAliasedFamily.toOn`). -/
structure NonAliasedOn (D : Set ℝ) (H : ℝ → 𝕄) : Prop where
  /-- `H(s)` is Hermitian on `D`. -/
  herm : ∀ s ∈ D, (H s).IsHermitian
  /-- No `λ_p(s) − λ_q(s)` is a nonzero integer multiple of `2π`, `s ∈ D`. -/
  nonAliased : ∀ s (hs : s ∈ D), NonAliased (herm s hs)

theorem NonAliasedOn.isUnit {D : Set ℝ} {H : ℝ → 𝕄} (h : NonAliasedOn D H) :
    ∀ s ∈ D, IsUnit (cellAverage (H s)) :=
  fun s hs ↦ (isUnit_cellAverage_iff (h.herm s hs)).mpr (h.nonAliased s hs)

theorem NonAliasedFamily.toOn {H : ℝ → 𝕄} (h : NonAliasedFamily H) : NonAliasedOn (Icc 0 1) H :=
  ⟨h.herm, h.nonAliased⟩

/-! ## Corrections and the corrected Hamiltonian (paper §3) -/

/-- **The corrections `Φ_n`** (paper Definition `def:corr`), in **Magnus form**: with the corrections
of lower order fixed, `Φ_n(s) = −κ([H(s),·]) i [z^n] log 𝒰_s(z)`, where `𝒰_s(z)` is the interaction-picture
cell of `H + Σ_{l<n} z^l Φ_l` at the sample `s` (derivatives of `H` within `[0, 1]`). `Φ H 0 = 0` is
unused. On a non-aliased family this is the Dyson form `ΦDyson` (`Φ_eq_ΦDyson`). -/
abbrev Φ (H : ℝ → 𝕄) (n : ℕ) : ℝ → 𝕄 := PhiMagnus (Icc 0 1) H n

/-- **The corrections in Dyson form** (paper, remark after Definition `def:corr`):
`Φ_n(s) = −i κ([H(s),·]) [z^n] 𝒰_s(z)` with the lower corrections inside. Most proofs of the
development are written for this form. -/
abbrev ΦDyson (H : ℝ → 𝕄) (n : ℕ) : ℝ → 𝕄 := PhiOn (Icc 0 1) H n

/-- **Magnus form = Dyson form** on `[0, 1]` for a non-aliased family. -/
theorem Φ_eq_ΦDyson {H : ℝ → 𝕄} (h : NonAliasedFamily H) (n : ℕ) :
    EqOn (Φ H n) (ΦDyson H n) (Icc 0 1) :=
  PhiMagnus_eq_PhiOn_of_isUnit H h.isUnit n

/-- **The corrections on an interval `D`** (paper Appendix A, where the corrections are built on any
interval `D` on which the family is non-aliased), Magnus form: `Φ_n` with derivatives within `D`.
`Φ H n = ΦOn (Icc 0 1) H n`. -/
abbrev ΦOn (D : Set ℝ) (H : ℝ → 𝕄) (n : ℕ) : ℝ → 𝕄 := PhiMagnus D H n

/-- **The corrections on an interval `D`, Dyson form** (Appendix A): `Φ_n(s) = −i κ([H(s),·]) [z^n] 𝒰_s(z)`,
derivatives within `D`. The appendix lemmas are stated for this form; `ΦOn_eq_ΦDysonOn` is the bridge. -/
abbrev ΦDysonOn (D : Set ℝ) (H : ℝ → 𝕄) (n : ℕ) : ℝ → 𝕄 := PhiOn D H n

/-- **Magnus form = Dyson form on any `D`** where every cell average is invertible (non-aliasing on `D`). -/
theorem ΦOn_eq_ΦDysonOn {D : Set ℝ} {H : ℝ → 𝕄} (hunit : ∀ s ∈ D, IsUnit (cellAverage (H s))) (n : ℕ) :
    EqOn (ΦOn D H n) (ΦDysonOn D H n) D :=
  PhiMagnus_eq_PhiOn_of_isUnit H hunit n

/-- **The `n`-th cell coefficient** `[z^n]` of the mismatch between a cell of the evolution of
`H + Σ z^l X_l` and the unit step `e^{-iH(s)}` (paper §3, eq. of Definition `def:corr`); the
corrections are the `X` for which all of them vanish. -/
abbrev cellCoeff (H : ℝ → 𝕄) (X : ℕ → ℝ → 𝕄) (n : ℕ) (s : ℝ) : 𝕄 :=
  cellCoeffOn (Icc 0 1) H X n s

/-- **The corrected Hamiltonian `H_K(s) = H(s) + Σ_{n=1}^{K} T^{-n} Φ_n(s)`** (paper §3). Its
evolution `U_K` is the evolution of `t ↦ H_K(t/T)`. -/
abbrev correctedH (H : ℝ → 𝕄) (K T : ℕ) (s : ℝ) : 𝕄 := corrGen H (Φ H) K (1 / (T : ℝ)) s

/-- On a non-aliased family the corrected Hamiltonian built from the Magnus form agrees on `[0, 1]`
with the one built from the Dyson form. -/
theorem correctedH_eqOn_dyson {H : ℝ → 𝕄} (h : NonAliasedFamily H) (K T : ℕ) :
    EqOn (correctedH H K T) (corrGen H (ΦDyson H) K (1 / (T : ℝ))) (Icc 0 1) := fun s hs ↦ by
  simp only [correctedH, corrGen]
  congr 1
  exact Finset.sum_congr rfl fun n _ ↦ by rw [Φ_eq_ΦDyson h n hs]

/-- An evolution of `H_K(t/T)` (Magnus form) is an evolution of the Dyson-form corrected
Hamiltonian, and conversely: only values on `[0, 1]` enter. -/
theorem isEvolutionOf_correctedH_iff {H : ℝ → 𝕄} (h : NonAliasedFamily H) (K T : ℕ) (U : ℝ → 𝕄) :
    IsEvolutionOf (correctedH H K T) T U ↔
      IsEvolution (fun t ↦ corrGen H (ΦDyson H) K (1 / (T : ℝ)) (t / T)) U 0 T :=
  ⟨fun hU ↦ isEvolution_congr_Icc (correctedH_eqOn_dyson h K T) hU,
    fun hU ↦ isEvolution_congr_Icc (correctedH_eqOn_dyson h K T).symm hU⟩

/-! ## Optimized samples (paper §5) -/

/-- **The sample corrections `Ψ_n`** (paper §5, Definition `def:gamma`). `Ψ H 0 = 0` is unused. -/
abbrev Ψ (H : ℝ → 𝕄) (n : ℕ) : ℝ → 𝕄 := gammaOn (Icc 0 1) H n

/-- **The optimized samples `s ↦ H(s) + Σ_{n=1}^{K} T^{-n} Ψ_n(s)`** (paper §5). -/
abbrev sampleFamily (H : ℝ → 𝕄) (K T : ℕ) : ℝ → 𝕄 := gammaFam H K (1 / (T : ℝ))

/-! ## Folds (paper §2, paragraph "Folds") -/

/-- **A fold of `H` in the windows `[a(s), a(s) + w]`** (paper §2, "Folds"): a Hermitian family `F`
on `[0, 1]` with the same unit steps, `e^{-iF(s)} = e^{-iH(s)}`, and every eigenvalue of `F(s)` in
`[a(s), a(s) + w]`. -/
structure IsFold (H : ℝ → 𝕄) (a : ℝ → ℝ) (w : ℝ) (F : ℝ → 𝕄) : Prop where
  /-- `F(s)` is Hermitian on `[0, 1]`. -/
  herm : HermitianFamily F
  /-- The spectrum of `F(s)` lies in `[a(s), a(s) + w]`. -/
  window : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) i, (herm s hs).eigenvalues i ∈ Icc (a s) (a s + w)
  /-- `e^{-iF(s)} = e^{-iH(s)}`. -/
  steps : ∀ s ∈ Icc (0 : ℝ) 1, evol (F s) 1 = evol (H s) 1

/-- A fold in windows of length `w` has width `≤ w`. -/
theorem IsFold.toWidth {H F : ℝ → 𝕄} {a : ℝ → ℝ} {w : ℝ} (hF : IsFold H a w F) : Width F w :=
  ⟨hF.herm, fun s hs p q ↦ by
    have hp := hF.window s hs p
    have hq := hF.window s hs q
    rw [abs_le]; constructor <;> linarith [hp.1, hp.2, hq.1, hq.2]⟩

/-- **The fold `F` of a unitary walk `W` along a continuous cut `c` with free arc `2π − w`** (paper
Appendix B and Theorem 6.1(ii)): `c` is continuous on `[0, 1]`, `F(s)` is Hermitian with
`e^{-iF(s)} = W(s)` and spectrum in `[c(s), c(s) + w]`. -/
structure IsWalkFold (W : ℝ → 𝕄) (c : ℝ → ℝ) (w : ℝ) (F : ℝ → 𝕄) : Prop where
  /-- The cut `c` is continuous on `[0, 1]`. -/
  cut : ContinuousOn c (Icc (0 : ℝ) 1)
  /-- `F(s)` is Hermitian on `[0, 1]`. -/
  herm : HermitianFamily F
  /-- `e^{-iF(s)} = W(s)`. -/
  steps : ∀ s ∈ Icc (0 : ℝ) 1, evol (F s) 1 = W s
  /-- The spectrum of `F(s)` lies in `[c(s), c(s) + w]`. -/
  window : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) i, (herm s hs).eigenvalues i ∈ Icc (c s) (c s + w)

/-- A walk fold in windows of length `w` has width `≤ w`. -/
theorem IsWalkFold.toWidth {W F : ℝ → 𝕄} {c : ℝ → ℝ} {w : ℝ} (hF : IsWalkFold W c w F) : Width F w :=
  ⟨hF.herm, fun s hs p q ↦ by
    have hp := hF.window s hs p
    have hq := hF.window s hs q
    rw [abs_le]; constructor <;> linarith [hp.1, hp.2, hq.1, hq.2]⟩

/-! ## Bands (paper §6; [RC] Definition 2.5) -/

/-- **A band of `H`** with continuous edges `b₋ = a`, `b₊ = b` ([RC] Definition 2.5): the edges stay
off the spectrum of `H(s)` on `[0, 1]` and enclose part of it. -/
abbrev HasBand (H : ℝ → 𝕄) (a b : ℝ → ℝ) : Prop := spectralWindowFamily false H a b

/-- **The band projection** `P(s)` of `H(s)` onto the eigenvalues in `[a(s), b(s)]`; the endpoint
projectors of the paper are `P = bandProj H a b 0` and `Q = bandProj H a b 1`. -/
abbrev bandProj (H : ℝ → 𝕄) (a b : ℝ → ℝ) (s : ℝ) : 𝕄 :=
  spectralWindowProjector false (H s) (a s) (b s)

/-- **A trial corrected Hamiltonian** `H + Σ_{n=1}^{K} T^{-n} X_n` for arbitrary `X` (paper
Proposition `prop:unique`). `correctedH H K T` is the case `X = Φ H`. -/
abbrev trialH (H : ℝ → 𝕄) (X : ℕ → ℝ → 𝕄) (K T : ℕ) (s : ℝ) : 𝕄 := corrGen H X K (1 / (T : ℝ)) s

/-! ## Standing hypotheses of the quantitative theorems -/

/-- **Jet bounds `J(K, b)`**: `H ∈ C^{K+1}[0,1]` and `‖H^{(m)}(s)‖ ≤ b` for `1 ≤ m ≤ K+1`,
`s ∈ [0, 1]` (derivatives within `[0, 1]`). -/
structure JetBound (K : ℕ) (b : ℝ) (H : ℝ → 𝕄) : Prop where
  /-- `H ∈ C^{K+1}[0,1]`. -/
  smooth : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1)
  /-- `‖H^{(m)}‖_∞ ≤ b` for `1 ≤ m ≤ K+1`. -/
  bound : ∀ m, 1 ≤ m → m ≤ K + 1 → ∀ s ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin m H (Icc 0 1) s‖ ≤ b

/-- **The width hypotheses `W(K, w, b)`** of Theorems 3.1(i) and 5.1(i): `H` is Hermitian of width
`≤ w` on `[0, 1]`, `H ∈ C^{K+1}[0,1]` and `‖H^{(m)}‖_∞ ≤ b` for `1 ≤ m ≤ K+1`. (`w < 2π` is stated
where it is used.) -/
structure WidthHyp (K : ℕ) (w b : ℝ) (H : ℝ → 𝕄) : Prop extends Width H w, JetBound K b H

/-- **The margin hypotheses** of Theorem 5.1(ii): `H` is Hermitian with margin `η` from
`2π(ℤ ∖ 0)` on `[0, 1]`, `H ∈ C^{K+1}[0,1]` and `‖H^{(m)}‖_∞ ≤ b` for `0 ≤ m ≤ K+1`. -/
structure MarginHyp (K : ℕ) (η b : ℝ) (H : ℝ → 𝕄) : Prop extends Margin H η where
  /-- `H ∈ C^{K+1}[0,1]`. -/
  smooth : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1)
  /-- `‖H^{(m)}‖_∞ ≤ b` for `0 ≤ m ≤ K+1`. -/
  bound : ∀ m, m ≤ K + 1 → ∀ s ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin m H (Icc 0 1) s‖ ≤ b

/-! ## The analytic setting (paper §3, Theorem 3.5 and Lemma 3.6) -/

/-- **The analytic setting of Theorem 3.5 and Lemma 3.6**: `H` extends analytically to the strip
`[0,1]_{ρ₀}` (`stripDom ρ₀`), is real there (`H(z̄)^† = H(z)`, so Hermitian on `[0,1]`), `‖H′‖ ≤ h` and
`‖[H(z),·]‖ ≤ w` on the strip. -/
structure AnalyticHyp (ρ₀ h w : ℝ) (H : ℂ → 𝕄) : Prop where
  /-- `H` is analytic on `[0,1]_{ρ₀}`. -/
  analytic : DifferentiableOn ℂ H (stripDom ρ₀)
  /-- `H(z̄)^† = H(z)`. -/
  real : ∀ z ∈ stripDom ρ₀, star (H (starRingEnd ℂ z)) = H z
  /-- `‖H′‖ ≤ h`. -/
  deriv_le : ∀ z ∈ stripDom ρ₀, ‖deriv H z‖ ≤ h
  /-- `‖[H(z),·]‖ ≤ w`. -/
  width : ∀ z ∈ stripDom ρ₀, ‖adL (H z)‖ ≤ w

/-- **An analytic correction `𝓒` on `[0,1]_ρ`** (Lemma 3.6): analytic on the strip, Hermitian on the reals. -/
structure AnalyticCorrection (ρ : ℝ) (E : ℂ → 𝕄) : Prop where
  /-- `𝓒` is analytic on `[0,1]_ρ`. -/
  analytic : DifferentiableOn ℂ E (stripDom ρ)
  /-- `𝓒(x)` is Hermitian for real `x` in the strip. -/
  herm : ∀ x : ℝ, (x : ℂ) ∈ stripDom ρ → (E x).IsHermitian

/-! ## The multipliers `ℓ_j` (paper §4) -/

/-- **`ℓ_j([Ω,·])`** (paper §4): `ℓ_j(x) = (1/j!)(2^{-j} e^{ix/2} − (−2)^{-j} e^{-ix/2})`, applied to
`[Ω,·]`; here `e^{iτ[Ω,·]} Z = e^{iτΩ} Z e^{-iτΩ}` is `conjH Ω Z τ`. So `ℓ_0 = 2i sin([Ω,·]/2)` and
`ℓ_1 = cos([Ω,·]/2)`. -/
def ell (Ω : 𝕄) (j : ℕ) (Z : 𝕄) : 𝕄 :=
  (((1 / 2 : ℝ) ^ j / j.factorial : ℝ) : ℂ) • conjH Ω Z (1 / 2)
    - (((-1 / 2 : ℝ) ^ j / j.factorial : ℝ) : ℂ) • conjH Ω Z (-1 / 2)

/-! ## The local recursion of Theorem 4.2 -/

/-- **The transition part `Φ_m^tr`** of the local recursion (paper Theorem 4.2), computed from a table
`Ψ` of lower-order corrections (as functionals of the family, read at time `0`):
`Σ_{q ≠ r} P_q Ξ_m P_r / (2i sin((λ_q − λ_r)/2))`. -/
abbrev transitionPart [NeZero d] (Ψ : ℕ → (ℝ → 𝕄) → 𝕄) (m : ℕ) (H : ℝ → 𝕄) : 𝕄 := H2.trPart Ψ m H

/-- **The diagonal coefficient `φ_p = −Σ_{l ≤ m} β_l 𝓛_1^l 𝓛_{−s²/2}^{l+1} Θ_{m,p}`** of the local
recursion (paper Theorem 4.2), with `β_l = 2^{l+1}(2m−l−1)!/((l+1)!(2m)!)`. -/
abbrev diagonalCoeff [NeZero d] (Ψ : ℕ → (ℝ → 𝕄) → 𝕄) (m : ℕ) (p : Fin d) (H : ℝ → 𝕄) : ℂ :=
  H2.diagRule Ψ m p H 0 0

/-- **The local recursion of Theorem 4.2**: `Φ_m = Φ_m^tr + Σ_p φ_p ψ_pψ_p^†`, order `m` reading the
recursion at orders `< m` only (a functional of the family, value at time `0`). -/
abbrev localRecursion [NeZero d] (m : ℕ) : (ℝ → 𝕄) → 𝕄 := H2.psiRec m

/-! ## Standing settings of Theorem 4.2, Lemma A.4 and Lemma B.4 -/

/-- **The setting of Theorem 4.2** (`thm:explicit`): `H` is `C^∞` on `ℝ`, and every `H(s)` is
Hermitian with simple spectrum and non-aliased (no `λ_p(s) − λ_q(s)` in `2π(ℤ ∖ {0})`). -/
structure SimpleNonAliasedFamily (H : ℝ → 𝕄) : Prop where
  /-- `H` is `C^∞`. -/
  smooth : ContDiff ℝ ∞ H
  /-- `H(s)` is Hermitian. -/
  herm : ∀ s, (H s).IsHermitian
  /-- `H(s)` has simple spectrum. -/
  simple : ∀ s p q, p ≠ q → (herm s).eigenvalues p ≠ (herm s).eigenvalues q
  /-- `H(s)` is non-aliased. -/
  nonAliased : ∀ s, NonAliased (herm s)

theorem SimpleNonAliasedFamily.simpleHerm {H : ℝ → 𝕄} (h : SimpleNonAliasedFamily H) :
    ∀ s, SimpleHerm (H s) :=
  fun s ↦ ⟨h.herm s, h.simple s⟩

theorem SimpleNonAliasedFamily.isUnit {H : ℝ → 𝕄} (h : SimpleNonAliasedFamily H) :
    ∀ s, IsUnit (cellAverage (H s)) :=
  fun s ↦ (isUnit_cellAverage_iff (h.herm s)).mpr (h.nonAliased s)

/-- **The setting of Lemma A.4** (`lem:param`): a family `(c, s) ↦ H_c(s)` over a parameter set `Λ`,
jointly `C^∞` on `Λ × [0, 1]`, with each `H_c` non-aliased on `[0, 1]`. -/
structure NonAliasedParamFamily {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (Λ : Set E)
    (H : E → ℝ → 𝕄) : Prop where
  /-- `(c, s) ↦ H_c(s)` is `C^∞` on `Λ × [0, 1]`. -/
  smooth : ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ H p.1 p.2) (Λ ×ˢ Icc 0 1)
  /-- Each `H_c`, `c ∈ Λ`, is non-aliased on `[0, 1]`. -/
  nonAliased : ∀ c ∈ Λ, NonAliasedOn (Icc 0 1) (H c)

theorem NonAliasedParamFamily.isUnit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Λ : Set E} {H : E → ℝ → 𝕄} (h : NonAliasedParamFamily Λ H) :
    ∀ p ∈ Λ ×ˢ Icc (0 : ℝ) 1, IsUnit (cellAverage (H p.1 p.2)) :=
  fun p hp ↦ (h.nonAliased p.1 hp.1).isUnit p.2 hp.2

/-- **A fold along a continuous cut** (paper Lemma B.4): `F` is a fold of `H` in the windows
`[a(s), a(s) + w]` (`IsFold`) and the cut `a` is continuous on `[0, 1]`. -/
structure IsCutFold (H : ℝ → 𝕄) (a : ℝ → ℝ) (w : ℝ) (F : ℝ → 𝕄) : Prop extends IsFold H a w F where
  /-- The cut `a` is continuous on `[0, 1]`. -/
  cut : ContinuousOn a (Icc (0 : ℝ) 1)


/-! ## Standing settings of Lemma B.2 and Theorem 5.3 (free arc) -/

/-- **Width `≤ w` on an interval `D`** (paper Appendix B): `H(s)` is Hermitian for `s ∈ D` and every
eigenvalue difference `λ_p(s) − λ_q(s)` has modulus `≤ w`. `Width H w` is the case `D = [0, 1]`. -/
structure WidthOn (D : Set ℝ) (H : ℝ → 𝕄) (w : ℝ) : Prop where
  /-- `H(s)` is Hermitian on `D`. -/
  herm : ∀ s ∈ D, (H s).IsHermitian
  /-- `|λ_p(s) − λ_q(s)| ≤ w` for all `s ∈ D` and all `p, q`. -/
  width : ∀ s (hs : s ∈ D) p q, |(herm s hs).eigenvalues p - (herm s hs).eigenvalues q| ≤ w

/-- **The setting of Lemma B.2** (`lem:regbound`): `D` is an interval on which derivatives within `D`
are unique (every compact interval of positive length is one), `H ∈ C^N(D)`, and `H` is Hermitian of
width `≤ w` on `D`. The lemma uses `N = n + k`. -/
structure IntervalWidthFamily (N : ℕ) (w : ℝ) (D : Set ℝ) (H : ℝ → 𝕄) : Prop
    extends WidthOn D H w where
  /-- Derivatives within `D` are unique. -/
  interval : UniqueDiffOn ℝ D
  /-- `H ∈ C^N(D)`. -/
  smooth : ContDiffOn ℝ (N : WithTop ℕ∞) H D

/-- **The free-arc setting of Theorem 5.3** (`thm:anyH`): `H` is Hermitian on `[0, 1]`, and for every
`s ∈ [0, 1]` both propagators `e^{-iH(s)}` and `e^{-iH(s)/2}` leave free an arc of length `2π − w`
(`FreeArc`: the eigenvalues of `H(s)`, resp. `H(s)/2`, lie modulo `2π` in one interval of length `w`). -/
structure FreeArcFamily (H : ℝ → 𝕄) (w : ℝ) : Prop where
  /-- `H(s)` is Hermitian on `[0, 1]`. -/
  herm : HermitianFamily H
  /-- `e^{-iH(s)}` leaves free an arc of length `2π − w`. -/
  arc : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), FreeArc (herm s hs) w
  /-- `e^{-iH(s)/2}` leaves free an arc of length `2π − w`. -/
  halfArc : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), FreeArc (isHermitian_real_smul' ((1 : ℝ) / 2) (herm s hs)) w

end RoundedClocksExt.Paper
