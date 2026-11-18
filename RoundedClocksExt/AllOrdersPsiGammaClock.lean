/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersPsiGamma
public import RoundedClocksExt.AllOrdersApproxInverseClockOne
public import RoundedClocksExt.AllOrdersApproxInverseClockFalse

/-!
# `Ψₙ = −γₙ` on all of `[0, 1]`, and the approximate-inverse clocks in terms of `γₙ` (driver 12, target S4)

* `contDiffOn_gammaOn`: for `H` smooth with `S(ad_{H(s)})` invertible on `D`, every `γₙ = gammaOn D H n` is smooth
  on `D` (the sample coefficient `[z^q]` is a Dyson coefficient of a generator depending smoothly on
  `(H(s), γ₀(s), …, γₙ(s))`, `contDiff_dysonG_param`).
* `neg_psiInv_eq_gammaOn_Icc`: `−Ψₙ = γₙ` on `[0, 1]`: both sides are continuous and agree on `(0, 1)`
  (`neg_psiInv_eq_gammaOn`).
* `approx_inverse_clock_flat_gamma`, `approx_inverse_clock_one_gamma`, `approx_inverse_clock_not_flat_gamma`: the
  statements of `approx_inverse_clock_flat`, `approx_inverse_clock_one`, `approx_inverse_clock_not_flat` for the clock
  built from the optimized samples `G + Σ_{n ≤ K} T^{-n} γₙ` (`sampExp`), so the paper need not mention `Ψₙ`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The sample generator `conjH G (γ_m)` as a function of `(G, (γ_0, …, γ_{N-1}))` and `τ`. -/
def sampGJet (N m : ℕ) (p : (𝕄 × (Fin N → 𝕄)) × ℝ) : 𝕄 :=
  conjH p.1.1 (if h : m < N then p.1.2 ⟨m, h⟩ else 0) p.2

theorem contDiff_sampGJet (N m : ℕ) : ContDiff ℝ ∞ (sampGJet (d := d) N m) := by
  have hsel : ContDiff ℝ ∞ (fun p : (𝕄 × (Fin N → 𝕄)) × ℝ ↦ if h : m < N then p.1.2 ⟨m, h⟩ else 0) := by
    by_cases h : m < N
    · simp only [dif_pos h]
      exact (contDiff_apply ℝ 𝕄 (⟨m, h⟩ : Fin N)).comp (contDiff_snd.comp contDiff_fst)
    · simp only [dif_neg h]
      exact contDiff_const
  unfold sampGJet conjH
  exact ((contDiff_evol_param' (E := 𝕄 × (Fin N → 𝕄)) contDiff_fst contDiff_snd.neg).mul hsel).mul
    (contDiff_evol_param' (E := 𝕄 × (Fin N → 𝕄)) contDiff_fst contDiff_snd)

/-- **The optimized-sample corrections are smooth.** For `H ∈ C^∞(D)` with `S(ad_{H(s)})` invertible on `D`
(`D` with unique differentiability), every `γₙ = gammaOn D H n` is `C^∞` on `D`. -/
theorem contDiffOn_gammaOn {D : Set ℝ} (hD : UniqueDiffOn ℝ D) (H : ℝ → 𝕄)
    (hunit : ∀ s ∈ D, IsUnit (cellAvgL (H s))) (hsm : ContDiffOn ℝ ∞ H D) :
    ∀ n, ContDiffOn ℝ ∞ (gammaOn D H n) D := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      have : gammaOn D H 0 = fun _ ↦ 0 := funext fun s ↦ gammaOn_zero D H s
      rw [this]; exact contDiffOn_const
    | succ n =>
      have hc : ContDiffOn ℝ ∞ (cellCoeffOn D H 0 (n + 1)) D :=
        contDiffOn_cellCoeffOn hD hsm (fun _ ↦ contDiffOn_const) (n + 1)
      have hvec : ContDiffOn ℝ ∞ (fun s ↦ (H s, fun i : Fin (n + 1) ↦ gammaOn D H i s)) D :=
        hsm.prodMk (contDiffOn_pi.2 fun i ↦ ih i i.isLt)
      have hout := (contDiff_dysonG_param (fun m ↦ contDiff_sampGJet (d := d) (n + 1) m) (n + 1)).comp
        (contDiff_id.prodMk contDiff_const :
          ContDiff ℝ ∞ (fun x : 𝕄 × (Fin (n + 1) → 𝕄) ↦
            ((x, (1 / 2 : ℝ)) : (𝕄 × (Fin (n + 1) → 𝕄)) × ℝ)))
      have hsamp : ContDiffOn ℝ ∞ (fun s ↦ sampCoeff (H s) (truncGammaOn D H (n + 1) s) (n + 1)) D := by
        refine (hout.comp_contDiffOn hvec).congr fun s _ ↦ ?_
        show sampCoeff (H s) (truncGammaOn D H (n + 1) s) (n + 1) =
          dysonG (fun m τ ↦ sampGJet (n + 1) m ((H s, fun i : Fin (n + 1) ↦ gammaOn D H i s), τ)) (n + 1)
            (1 / 2)
        rw [sampCoeff]
        congr 1
      have : gammaOn D H (n + 1) = fun s ↦ I • cellAvgInv (H s)
          (cellCoeffOn D H 0 (n + 1) s - sampCoeff (H s) (truncGammaOn D H (n + 1) s) (n + 1)) :=
        funext fun s ↦ gammaOn_succ D H n s
      rw [this]
      intro s hs
      exact ((contDiffWithinAt_cellAvgInv_on hsm hs (hunit s hs)).clm_apply
        ((hc s hs).sub (hsamp s hs))).const_smul I

/-- **Target S4 on the closed interval: `Ψₙ = −γₙ` on `[0, 1]`.** -/
theorem neg_psiInv_eq_gammaOn_Icc {G : ℝ → 𝕄} (hG : ContDiffOn ℝ ∞ G (Icc 0 1))
    (hGh : ∀ s ∈ Icc (0 : ℝ) 1, (G s).IsHermitian) (hna : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), NonAliased (hGh s hs))
    {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : -psiInv G n s = gammaOn (Icc 0 1) G n s := by
  have hGu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (G s)) := fun s hs ↦
    (isUnit_cellAvgL_iff_nonAliased (hGh s hs)).mpr (hna s hs)
  have h1 : ContinuousOn (fun s ↦ -psiInv G n s) (Icc 0 1) :=
    (psiInv_contDiffOn hG hGh hGu n).continuousOn.neg
  have h2 : ContinuousOn (gammaOn (Icc 0 1) G n) (Icc 0 1) :=
    (contDiffOn_gammaOn (uniqueDiffOn_Icc zero_lt_one) G hGu hG n).continuousOn
  have heq : EqOn (fun s ↦ -psiInv G n s) (gammaOn (Icc 0 1) G n) (Ioo 0 1) := fun s hs ↦
    neg_psiInv_eq_gammaOn hG hGh hna hs n hn
  exact heq.of_subset_closure h1 h2 Ioo_subset_Icc_self (by rw [closure_Ioo zero_ne_one]) hs

/-- The inverse family is the optimized-sample family on `[0, 1]`. -/
theorem invFam_eq_gamma_Icc {G : ℝ → 𝕄} (hG : ContDiffOn ℝ ∞ G (Icc 0 1))
    (hGh : ∀ s ∈ Icc (0 : ℝ) 1, (G s).IsHermitian) (hna : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), NonAliased (hGh s hs))
    (K : ℕ) (c : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    invFam G (psiInv G) K c s = G s + ∑ n ∈ Finset.Icc 1 K, (c ^ n) • gammaOn (Icc 0 1) G n s := by
  simp only [invFam, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [← neg_psiInv_eq_gammaOn_Icc hG hGh hna (Finset.mem_Icc.mp hn).1 hs, smul_neg]

/-- The full clock `e^{-iX(1)/2} ∏_{j=1}^{T-1} e^{-iX(j/T)} e^{-iX(0)/2}` depends only on `X` on `[0, 1]`. -/
theorem clock_congr {X Y : ℝ → 𝕄} (h : ∀ s ∈ Icc (0 : ℝ) 1, X s = Y s) (T : ℕ) :
    evol (X 1) (1 / 2) * orderedProd (T - 1) (fun j : Fin (T - 1) ↦ evol (X ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) *
        evol (X 0) (1 / 2) =
      evol (Y 1) (1 / 2) * orderedProd (T - 1) (fun j : Fin (T - 1) ↦ evol (Y ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) *
        evol (Y 0) (1 / 2) := by
  have e : (fun j : Fin (T - 1) ↦ evol (X ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) =
      fun j : Fin (T - 1) ↦ evol (Y ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1 := by
    funext j
    have hT : (1 : ℝ) ≤ T := by
      have : 1 ≤ T := by have := j.isLt; omega
      exact_mod_cast this
    have hj : ((j : ℕ) : ℝ) + 1 ≤ T := by
      have h2 : (j : ℕ) + 1 ≤ T := by have := j.isLt; omega
      exact_mod_cast h2
    rw [h _ ⟨by positivity, by push_cast; exact (div_le_one (by linarith)).mpr hj⟩]
  rw [e, h 1 ⟨zero_le_one, le_rfl⟩, h 0 ⟨le_rfl, zero_le_one⟩]

/-- The family of optimized samples `s ↦ G(s) + Σ_{n ≤ K} c^n γₙ(s)`. -/
def gammaFam (G : ℝ → 𝕄) (K : ℕ) (c : ℝ) : ℝ → 𝕄 :=
  fun s ↦ G s + ∑ n ∈ Finset.Icc 1 K, (c ^ n) • gammaOn (Icc 0 1) G n s

theorem clock_invFam_eq_gammaFam {G : ℝ → 𝕄} (hG : ContDiffOn ℝ ∞ G (Icc 0 1))
    (hGh : ∀ s ∈ Icc (0 : ℝ) 1, (G s).IsHermitian) (hna : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), NonAliased (hGh s hs))
    (K T : ℕ) :
    evol (invFam G (psiInv G) K (1 / T) 1) (1 / 2) *
        orderedProd (T - 1) (fun j ↦ evol (invFam G (psiInv G) K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) *
        evol (invFam G (psiInv G) K (1 / T) 0) (1 / 2) =
      evol (gammaFam G K (1 / T) 1) (1 / 2) *
        orderedProd (T - 1) (fun j ↦ evol (gammaFam G K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) *
        evol (gammaFam G K (1 / T) 0) (1 / 2) :=
  clock_congr (fun s hs ↦ invFam_eq_gamma_Icc hG hGh hna K (1 / T) hs) T

/-- **`approx_inverse_clock_flat` for the optimized samples.** For `G` smooth, Hermitian, non-aliased on `[0, 1]`
and flat at both ends, the clock of `G + Σ_{n ≤ K} T^{-n} γₙ` with half-steps at the ends is within `C/T^K` of
`U(T)` for `T ≥ T₀`. -/
theorem approx_inverse_clock_flat_gamma {G : ℝ → 𝕄} (hG : ContDiffOn ℝ ∞ G (Icc 0 1))
    (hGh : ∀ s ∈ Icc (0 : ℝ) 1, (G s).IsHermitian) (hna : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), NonAliased (hGh s hs))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m G (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m G (Icc 0 1) 1 = 0) (K : ℕ) :
    ∃ T₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, T₀ ≤ T → ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ G (t / T)) U 0 T →
      ‖evol (gammaFam G K (1 / T) 1) (1 / 2) *
          orderedProd (T - 1) (fun j ↦ evol (gammaFam G K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) *
          evol (gammaFam G K (1 / T) 0) (1 / 2) - U T‖ ≤ C / T ^ K := by
  obtain ⟨T₀, C, hC0, hC⟩ := approx_inverse_clock_flat hG hGh hna hflat0 hflat1 K
  exact ⟨T₀, C, hC0, fun T hT U hU ↦ by
    rw [← clock_invFam_eq_gammaFam hG hGh hna K T]; exact hC T hT U hU⟩

/-- **`approx_inverse_clock_one` for the optimized samples** (`K = 1`, no flatness). -/
theorem approx_inverse_clock_one_gamma {G : ℝ → 𝕄} (hG : ContDiffOn ℝ ∞ G (Icc 0 1))
    (hGh : ∀ s ∈ Icc (0 : ℝ) 1, (G s).IsHermitian) (hna : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), NonAliased (hGh s hs)) :
    ∃ T₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, T₀ ≤ T → ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ G (t / T)) U 0 T →
      ‖evol (gammaFam G 1 (1 / T) 1) (1 / 2) *
          orderedProd (T - 1) (fun j ↦ evol (gammaFam G 1 (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) *
          evol (gammaFam G 1 (1 / T) 0) (1 / 2) - U T‖ ≤ C / T ^ 1 := by
  obtain ⟨T₀, C, hC0, hC⟩ := approx_inverse_clock_one hG hGh hna
  exact ⟨T₀, C, hC0, fun T hT U hU ↦ by
    rw [← clock_invFam_eq_gammaFam hG hGh hna 1 T]; exact hC T hT U hU⟩

/-- **`approx_inverse_clock_not_flat` for the optimized samples.** For `G(s) = s²` (`d = 1`, `K = 2`) the clock
of `G + T^{-1} γ₁ + T^{-2} γ₂` with unchanged half-steps at the ends is not within `C/T²` of `U(T)`. -/
theorem approx_inverse_clock_not_flat_gamma :
    ¬ ∃ T₀ : ℕ, ∃ C : ℝ, ∀ T : ℕ, T₀ ≤ T → ∀ U : ℝ → Matrix (Fin 1) (Fin 1) ℂ,
      IsEvolution (fun t ↦ sqTarget (t / T)) U 0 T →
      ‖evol (gammaFam sqTarget 2 (1 / T) 1) (1 / 2) *
          orderedProd (T - 1) (fun j ↦ evol (gammaFam sqTarget 2 (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) *
          evol (gammaFam sqTarget 2 (1 / T) 0) (1 / 2) - U T‖ ≤ C / T ^ 2 := by
  rintro ⟨T₀, C, hC⟩
  refine approx_inverse_clock_not_flat ⟨T₀, C, fun T hT U hU ↦ ?_⟩
  rw [clock_invFam_eq_gammaFam sqTarget_contDiff (fun s _ ↦ sqTarget_herm s)
    (fun s _ ↦ sqTarget_nonAliased s) 2 T]
  exact hC T hT U hU

end RoundedClocksExt
