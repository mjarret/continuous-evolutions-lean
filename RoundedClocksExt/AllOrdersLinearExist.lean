/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersLinearFreedom
public import RoundedClocksExt.AllOrdersDiscreteNFSmooth
public import RoundedClocksExt.AllOrdersRegularity

/-!
# Target G1, existence: every value of the freedom is realized

linear-identity.tex, Proposition `prop:formal`, existence half. With a smooth unitary eigenframe
`H(s) = U(s) diag(λ(s)) U(s)⋆`, smooth eigenvalues and `sin((λ_p − λ_q)/2) ≠ 0` for `p ≠ q`, fix a point `s₀` and
arbitrary numbers `a_{m,p}`. The recursion `genPhi` is the explicit linear recursion of `AllOrdersLinearRec.lean`
with the diagonal entries started at `a_{m,p}` instead of `0`:

  `U⋆ Ψ_m U = [R_m entries / 2i sin((λ_p − λ_q)/2)]_{p ≠ q} + diag_p (a_{m,p} + ∫_{s₀}^s (tr(P_p′ O_m) − tr(P_p (σ_m(½) − σ_m(−½))))) `.

* `genPhi_linCoef`: the family `genPhi` satisfies the coefficient identity of every order `m ≥ 1` at every `s`,
  for every choice of the `a_{m,p}` (no flat point).
* `linCoef_exists`: hence, for every order `m ≥ 1` and every `c ∈ ℂ^d`, there is a smooth family satisfying every
  coefficient identity, equal to the canonical corrections below order `m`, and with
  `Ψ_m − Φ_m = Σ_p c_p P_p`. With `linCoef_freedom` this says exactly: the solutions are parametrized by `d` complex
  constants per order.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff ComplexOrder
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Corrector

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- One step of the recursion with the diagonal entries started at `a m p` at `s₀`. -/
def genStep (U : ℝ → 𝕄) (lam : ℝ → Fin d → ℝ) (H : ℝ → 𝕄) (s₀ : ℝ) (a : ℕ → Fin d → ℂ) (Φ : ℕ → ℝ → 𝕄)
    (m : ℕ) (s : ℝ) : 𝕄 :=
  explicitOff U lam H Φ m s + U s * diagonal (fun p ↦ a m p + explicitDiag U lam H s₀ Φ m p s) * star (U s)

/-- The explicit linear recursion with prescribed diagonal values `a m p` at `s₀`. -/
def genPhi (U : ℝ → 𝕄) (lam : ℝ → Fin d → ℝ) (H : ℝ → 𝕄) (s₀ : ℝ) (a : ℕ → Fin d → ℂ) : ℕ → ℝ → 𝕄
  | m => genStep U lam H s₀ a (fun l ↦ if l < m then genPhi U lam H s₀ a l else 0) m

theorem genStep_congr (U : ℝ → 𝕄) (lam : ℝ → Fin d → ℝ) (H : ℝ → 𝕄) (s₀ : ℝ) (a : ℕ → Fin d → ℂ)
    {Φ Ψ : ℕ → ℝ → 𝕄} {m : ℕ} (h : ∀ l, 1 ≤ l → l < m → Φ l = Ψ l) :
    genStep U lam H s₀ a Φ m = genStep U lam H s₀ a Ψ m := by
  have hR : linRhs H Φ m = linRhs H Ψ m := by
    funext s; unfold linRhs; rw [vLow_congr_low H h, vLow_congr_low H h]
  have hO : explicitOff U lam H Φ m = explicitOff U lam H Ψ m := by
    funext s; unfold explicitOff; rw [hR]
  have hV : ∀ r τ, vLow2 H Φ m r τ = vLow2 H Ψ m r τ := fun r τ ↦ vLow2_congr_low H h r τ
  funext s
  unfold genStep explicitDiag
  simp only [hO, hV]

theorem genPhi_eq (U : ℝ → 𝕄) (lam : ℝ → Fin d → ℝ) (H : ℝ → 𝕄) (s₀ : ℝ) (a : ℕ → Fin d → ℂ) (m : ℕ) :
    genPhi U lam H s₀ a m = genStep U lam H s₀ a (genPhi U lam H s₀ a) m := by
  rw [genPhi]
  exact genStep_congr U lam H s₀ a (fun l _ hl ↦ if_pos hl)

/-- The recursion at order `m` only sees `a` at orders `≤ m`. -/
theorem genPhi_congr_a (U : ℝ → 𝕄) (lam : ℝ → Fin d → ℝ) (H : ℝ → 𝕄) (s₀ : ℝ) {a b : ℕ → Fin d → ℂ} {m : ℕ}
    (hab : ∀ l, l < m → a l = b l) : ∀ l, l < m → genPhi U lam H s₀ a l = genPhi U lam H s₀ b l := by
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
  intro hl
  rw [genPhi_eq, genPhi_eq, genStep_congr U lam H s₀ a (Ψ := genPhi U lam H s₀ b)
    (fun k _ hk ↦ ih k hk (by omega))]
  unfold genStep
  rw [hab l hl]

/-! ## Smoothness -/

theorem contDiff_evol_const {H : ℝ → 𝕄} (hH : ContDiff ℝ ∞ H) (t : ℝ) : ContDiff ℝ ∞ (fun s ↦ evol (H s) t) :=
  (contDiff_evol_param hH (g := fun _ : ℝ × ℝ ↦ t) contDiff_const).comp
    (contDiff_id.prodMk (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ ↦ (0 : ℝ))))

theorem contDiff_conjH_fixed {H f : ℝ → 𝕄} (hH : ContDiff ℝ ∞ H) (hf : ContDiff ℝ ∞ f) (τ : ℝ) :
    ContDiff ℝ ∞ (fun s ↦ conjH (H s) (f s) τ) := by
  unfold conjH
  exact dnf_contDiff_mul (dnf_contDiff_mul (contDiff_evol_const hH _) hf) (contDiff_evol_const hH _)

theorem contDiff_vLow {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} (hH : ContDiff ℝ ∞ H) (hΦ : ∀ l, ContDiff ℝ ∞ (Φ l))
    (m : ℕ) (τ : ℝ) : ContDiff ℝ ∞ (fun s ↦ vLow H Φ m s τ) := by
  unfold vLow
  exact ((contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ ↦ ((τ ^ m / m.factorial : ℝ) : ℂ))).smul
      (contDiff_iteratedDeriv hH m)).add
    (ContDiff.sum fun l _ ↦ (contDiff_const : ContDiff ℝ ∞
      (fun _ : ℝ ↦ ((τ ^ (m - l) / (m - l).factorial : ℝ) : ℂ))).smul (contDiff_iteratedDeriv (hΦ l) _))

theorem contDiff_vLow2 {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} (hH : ContDiff ℝ ∞ H) (hΦ : ∀ l, ContDiff ℝ ∞ (Φ l))
    (m : ℕ) (τ : ℝ) : ContDiff ℝ ∞ (fun s ↦ vLow2 H Φ m s τ) := by
  unfold vLow2
  exact ((contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ ↦ ((τ ^ (m + 1) / (m + 1).factorial : ℝ) : ℂ))).smul
      (contDiff_iteratedDeriv hH (m + 1))).add
    (ContDiff.sum fun l _ ↦ (contDiff_const : ContDiff ℝ ∞
      (fun _ : ℝ ↦ ((τ ^ (m + 1 - l) / (m + 1 - l).factorial : ℝ) : ℂ))).smul (contDiff_iteratedDeriv (hΦ l) _))

theorem contDiff_deriv_of_smooth {f : ℝ → 𝕄} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) := by
  simpa only [iteratedDeriv_one] using contDiff_iteratedDeriv hf 1

theorem contDiff_cellAvg_deriv {H : ℝ → 𝕄} (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (fun s ↦ cellAvg (H s) (deriv H s)) := by
  have hG : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ conjH (H p.1) (deriv H p.1) p.2) := by
    unfold conjH
    exact ((contDiff_evol_param hH contDiff_snd.neg).mul ((contDiff_deriv_of_smooth hH).comp contDiff_fst)).mul
      (contDiff_evol_param hH contDiff_snd)
  exact contDiff_parametric_integral hG (-1 / 2) (1 / 2)

theorem contDiff_linRhs {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} (hH : ContDiff ℝ ∞ H) (hΦ : ∀ l, ContDiff ℝ ∞ (Φ l))
    (m : ℕ) : ContDiff ℝ ∞ (linRhs H Φ m) := by
  have h1 : ContDiff ℝ ∞ (fun s ↦ if m = 1 then cellAvg (H s) (deriv H s) else (0 : 𝕄)) := by
    by_cases hm : m = 1
    · simp only [hm, ↓reduceIte]; exact contDiff_cellAvg_deriv hH
    · simp only [hm, ↓reduceIte]; exact contDiff_const
  exact h1.sub ((contDiff_conjH_fixed hH (contDiff_vLow hH hΦ m _) _).sub
    (contDiff_conjH_fixed hH (contDiff_vLow hH hΦ m _) _))

theorem contDiff_star_fun {U : ℝ → 𝕄} (hU : ContDiff ℝ ∞ U) : ContDiff ℝ ∞ (fun s ↦ star (U s)) :=
  ((starL' ℝ : 𝕄 ≃L[ℝ] 𝕄) : 𝕄 →L[ℝ] 𝕄).contDiff.comp hU

theorem contDiff_explicitOff {U : ℝ → 𝕄} {lam : ℝ → Fin d → ℝ} {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄}
    (hU : ContDiff ℝ ∞ U) (hlam : ∀ p, ContDiff ℝ ∞ (fun s ↦ lam s p))
    (hsin : ∀ s p q, p ≠ q → Real.sin ((lam s p - lam s q) / 2) ≠ 0)
    (hH : ContDiff ℝ ∞ H) (hΦ : ∀ l, ContDiff ℝ ∞ (Φ l)) (m : ℕ) :
    ContDiff ℝ ∞ (explicitOff U lam H Φ m) := by
  have hR : ContDiff ℝ ∞ (fun s ↦ star (U s) * linRhs H Φ m s * U s) :=
    dnf_contDiff_mul (dnf_contDiff_mul (contDiff_star_fun hU) (contDiff_linRhs hH hΦ m)) hU
  have hM : ContDiff ℝ ∞ (fun s ↦ Matrix.of (fun p q ↦ if p = q then (0 : ℂ) else
      (star (U s) * linRhs H Φ m s * U s) p q / (2 * I * (Real.sin ((lam s p - lam s q) / 2) : ℂ)))) := by
    rw [dnf_contDiff_iff_entry] at hR ⊢
    intro p q
    simp only [Matrix.of_apply]
    by_cases hpq : p = q
    · subst hpq; simp only [if_true]; exact contDiff_const
    · simp only [if_neg hpq]
      have e : (fun s ↦ (star (U s) * linRhs H Φ m s * U s) p q / (2 * I * (Real.sin ((lam s p - lam s q) / 2) : ℂ)))
          = fun s ↦ (star (U s) * linRhs H Φ m s * U s) p q
              * ((2 * I)⁻¹ * (((Real.sin ((lam s p - lam s q) / 2))⁻¹ : ℝ) : ℂ)) := by
        funext s; rw [div_eq_mul_inv, mul_inv, Complex.ofReal_inv]
      rw [e]
      exact (hR p q).mul (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        ((Real.contDiff_sin.comp (((hlam p).sub (hlam q)).div_const 2)).inv fun s ↦ hsin s p q hpq)))
  exact dnf_contDiff_mul (dnf_contDiff_mul hU hM) (contDiff_star_fun hU)

theorem contDiff_diagonal_fun {v : Fin d → ℝ → ℂ} (hv : ∀ p, ContDiff ℝ ∞ (v p)) :
    ContDiff ℝ ∞ (fun s ↦ diagonal (fun p ↦ v p s)) := by
  rw [dnf_contDiff_iff_entry]
  intro j l
  simp only [diagonal_apply]
  by_cases h : j = l
  · subst h; simp only [if_true]; exact hv j
  · simp only [if_neg h]; exact contDiff_const

theorem contDiff_primitive {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (s₀ : ℝ) :
    ContDiff ℝ ∞ (fun s ↦ ∫ r in s₀..s, f r) := by
  have hd : ∀ s, HasDerivAt (fun s ↦ ∫ r in s₀..s, f r) (f s) s := fun s ↦
    (hf.continuous.integral_hasStrictDerivAt s₀ s).hasDerivAt
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun s ↦ (hd s).differentiableAt, ?_⟩
  rw [show deriv (fun s ↦ ∫ r in s₀..s, f r) = f from funext fun s ↦ (hd s).deriv]
  exact hf

theorem contDiff_frameProj {U : ℝ → 𝕄} (hU : ContDiff ℝ ∞ U) (p : Fin d) : ContDiff ℝ ∞ (frameProj U p) :=
  dnf_contDiff_mul (dnf_contDiff_mul hU contDiff_const) (contDiff_star_fun hU)

theorem contDiff_trace_fun {X : ℝ → 𝕄} (hX : ContDiff ℝ ∞ X) : ContDiff ℝ ∞ (fun s ↦ trace (X s)) :=
  (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin d) ℝ ℂ)).contDiff.comp hX

/-- The integrand of the diagonal step. -/
def diagIntegrand (U : ℝ → 𝕄) (lam : ℝ → Fin d → ℝ) (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (m : ℕ) (p : Fin d) (r : ℝ) : ℂ :=
  trace (deriv (frameProj U p) r * explicitOff U lam H Φ m r)
    - trace (frameProj U p r * (vLow2 H Φ m r (1 / 2) - vLow2 H Φ m r (-1 / 2)))

theorem contDiff_diagIntegrand {U : ℝ → 𝕄} {lam : ℝ → Fin d → ℝ} {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄}
    (hU : ContDiff ℝ ∞ U) (hlam : ∀ p, ContDiff ℝ ∞ (fun s ↦ lam s p))
    (hsin : ∀ s p q, p ≠ q → Real.sin ((lam s p - lam s q) / 2) ≠ 0)
    (hH : ContDiff ℝ ∞ H) (hΦ : ∀ l, ContDiff ℝ ∞ (Φ l)) (m : ℕ) (p : Fin d) :
    ContDiff ℝ ∞ (diagIntegrand U lam H Φ m p) := by
  unfold diagIntegrand
  exact (contDiff_trace_fun (dnf_contDiff_mul (contDiff_deriv_of_smooth (contDiff_frameProj hU p))
      (contDiff_explicitOff hU hlam hsin hH hΦ m))).sub
    (contDiff_trace_fun (dnf_contDiff_mul (contDiff_frameProj hU p)
      ((contDiff_vLow2 hH hΦ m _).sub (contDiff_vLow2 hH hΦ m _))))

theorem explicitDiag_eq_integral (U : ℝ → 𝕄) (lam : ℝ → Fin d → ℝ) (H : ℝ → 𝕄) (s₀ : ℝ) (Φ : ℕ → ℝ → 𝕄)
    (m : ℕ) (p : Fin d) (s : ℝ) :
    explicitDiag U lam H s₀ Φ m p s = ∫ r in s₀..s, diagIntegrand U lam H Φ m p r := rfl

theorem contDiff_genStep {U : ℝ → 𝕄} {lam : ℝ → Fin d → ℝ} {H : ℝ → 𝕄} {s₀ : ℝ} {a : ℕ → Fin d → ℂ}
    {Φ : ℕ → ℝ → 𝕄} (hU : ContDiff ℝ ∞ U) (hlam : ∀ p, ContDiff ℝ ∞ (fun s ↦ lam s p))
    (hsin : ∀ s p q, p ≠ q → Real.sin ((lam s p - lam s q) / 2) ≠ 0)
    (hH : ContDiff ℝ ∞ H) (hΦ : ∀ l, ContDiff ℝ ∞ (Φ l)) (m : ℕ) :
    ContDiff ℝ ∞ (genStep U lam H s₀ a Φ m) := by
  have hD : ContDiff ℝ ∞ (fun s ↦ diagonal (fun p ↦ a m p + explicitDiag U lam H s₀ Φ m p s)) :=
    contDiff_diagonal_fun fun p ↦ contDiff_const.add
      (contDiff_primitive (contDiff_diagIntegrand hU hlam hsin hH hΦ m p) s₀)
  exact (contDiff_explicitOff hU hlam hsin hH hΦ m).add
    (dnf_contDiff_mul (dnf_contDiff_mul hU hD) (contDiff_star_fun hU))

theorem contDiff_genPhi {U : ℝ → 𝕄} {lam : ℝ → Fin d → ℝ} {H : ℝ → 𝕄} {s₀ : ℝ} {a : ℕ → Fin d → ℂ}
    (hU : ContDiff ℝ ∞ U) (hlam : ∀ p, ContDiff ℝ ∞ (fun s ↦ lam s p))
    (hsin : ∀ s p q, p ≠ q → Real.sin ((lam s p - lam s q) / 2) ≠ 0) (hH : ContDiff ℝ ∞ H) (m : ℕ) :
    ContDiff ℝ ∞ (genPhi U lam H s₀ a m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rw [genPhi]
  refine contDiff_genStep hU hlam hsin hH (fun l ↦ ?_) m
  by_cases hl : l < m
  · simp only [hl, ↓reduceIte]; exact ih l hl
  · simp only [hl, ↓reduceIte]; exact contDiff_const

/-! ## The identities -/

theorem conj_frame_back {U : 𝕄} (hUU' : U * star U = 1) (X : 𝕄) : U * (star U * X * U) * star U = X := by
  simp only [← Matrix.mul_assoc, hUU', Matrix.one_mul]
  rw [Matrix.mul_assoc, hUU', Matrix.mul_one]

theorem conj_frame_in {U : 𝕄} (hUU : star U * U = 1) (X : 𝕄) : star U * (U * X * star U) * U = X := by
  simp only [← Matrix.mul_assoc, hUU, Matrix.one_mul]
  rw [Matrix.mul_assoc, hUU, Matrix.mul_one]

/-- Frame form of the recursion. -/
theorem genPhi_frame (U : ℝ → 𝕄) (lam : ℝ → Fin d → ℝ) (H : ℝ → 𝕄) (s₀ : ℝ) (a : ℕ → Fin d → ℂ)
    (hUU : ∀ s, star (U s) * U s = 1) (m : ℕ) (s : ℝ) :
    star (U s) * genPhi U lam H s₀ a m s * U s
      = Matrix.of (fun p q ↦ if p = q then 0 else
          (star (U s) * linRhs H (genPhi U lam H s₀ a) m s * U s) p q
            / (2 * I * (Real.sin ((lam s p - lam s q) / 2) : ℂ)))
        + diagonal (fun p ↦ a m p + explicitDiag U lam H s₀ (genPhi U lam H s₀ a) m p s) := by
  rw [genPhi_eq]
  unfold genStep explicitOff
  rw [Matrix.mul_add, Matrix.add_mul, conj_frame_in (hUU s), conj_frame_in (hUU s)]

theorem trace_frameProj_genPhi (U : ℝ → 𝕄) (lam : ℝ → Fin d → ℝ) (H : ℝ → 𝕄) (s₀ : ℝ) (a : ℕ → Fin d → ℂ)
    (hUU : ∀ s, star (U s) * U s = 1) (m : ℕ) (p : Fin d) (s : ℝ) :
    trace (frameProj U p s * genPhi U lam H s₀ a m s)
      = a m p + explicitDiag U lam H s₀ (genPhi U lam H s₀ a) m p s := by
  rw [trace_frameProj_mul, genPhi_frame U lam H s₀ a hUU]
  simp

/-- The commutant part of the derivative: `tr(P_p Ψ_k′) = −tr(P_p (σ_k(½) − σ_k(−½)))`. -/
theorem genPhi_commutant_deriv {U : ℝ → 𝕄} {lam : ℝ → Fin d → ℝ} {H : ℝ → 𝕄} {s₀ : ℝ} {a : ℕ → Fin d → ℂ}
    (hU : ContDiff ℝ ∞ U) (hlam : ∀ p, ContDiff ℝ ∞ (fun s ↦ lam s p))
    (hUU : ∀ s, star (U s) * U s = 1)
    (hsin : ∀ s p q, p ≠ q → Real.sin ((lam s p - lam s q) / 2) ≠ 0) (hH : ContDiff ℝ ∞ H)
    (k : ℕ) (p : Fin d) (s : ℝ) :
    trace (frameProj U p s * deriv (genPhi U lam H s₀ a k) s)
      = -trace (frameProj U p s * (vLow2 H (genPhi U lam H s₀ a) k s (1 / 2)
          - vLow2 H (genPhi U lam H s₀ a) k s (-1 / 2))) := by
  set Ψ := genPhi U lam H s₀ a with hΨ
  have hΨs : ∀ l, ContDiff ℝ ∞ (Ψ l) := fun l ↦ contDiff_genPhi hU hlam hsin hH l
  have hdΨ : Differentiable ℝ (Ψ k) := (hΨs k).differentiable (by simp)
  have hP := contDiff_frameProj hU p
  have hdP : Differentiable ℝ (frameProj U p) := hP.differentiable (by simp)
  -- derivative by the product rule
  have h1 : HasDerivAt (fun r ↦ trace (frameProj U p r * Ψ k r))
      (trace (deriv (frameProj U p) s * Ψ k s) + trace (frameProj U p s * deriv (Ψ k) s)) s := by
    have hm := (hdP s).hasDerivAt.mul (hdΨ s).hasDerivAt
    have h2 := (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin d) ℝ ℂ)).hasFDerivAt.comp_hasDerivAt s hm
    refine h2.congr_deriv ?_
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.traceLinearMap_apply, Matrix.trace_add]
  -- derivative by the fundamental theorem of calculus
  have h2 : HasDerivAt (fun r ↦ trace (frameProj U p r * Ψ k r)) (diagIntegrand U lam H Ψ k p s) s := by
    have hc := (contDiff_diagIntegrand hU hlam hsin hH hΨs k p).continuous
    have hI := (hc.integral_hasStrictDerivAt s₀ s).hasDerivAt
    have e : (fun r ↦ trace (frameProj U p r * Ψ k r)) = fun r ↦ a k p + ∫ x in s₀..r, diagIntegrand U lam H Ψ k p x := by
      funext r; rw [trace_frameProj_genPhi U lam H s₀ a hUU, explicitDiag_eq_integral]
    rw [e]
    exact hI.const_add (a k p)
  have hEq := h1.unique h2
  -- the diagonal part of `Ψ_k` drops out of `tr(P_p′ Ψ_k)`
  have hdec : Ψ k s = explicitOff U lam H Ψ k s
      + U s * diagonal (fun q ↦ a k q + explicitDiag U lam H s₀ Ψ k q s) * star (U s) := by
    exact congrFun (genPhi_eq U lam H s₀ a k) s
  have hz : trace (deriv (frameProj U p) s * Ψ k s) = trace (deriv (frameProj U p) s * explicitOff U lam H Ψ k s) := by
    rw [hdec, Matrix.mul_add, Matrix.trace_add,
      trace_deriv_idem_mul hdP (frameProj_idem hUU p) s (frameProj_commute hUU p s _), add_zero]
  rw [hz] at hEq
  unfold diagIntegrand at hEq
  linear_combination hEq

/-- The commutant (frame-diagonal) part of the right side vanishes. -/
theorem trace_frameProj_linRhs_genPhi [NeZero d] {U : ℝ → 𝕄} {lam : ℝ → Fin d → ℝ} {H : ℝ → 𝕄} {s₀ : ℝ}
    {a : ℕ → Fin d → ℂ} (hH : ContDiff ℝ ∞ H) (hherm : ∀ s, (H s).IsHermitian)
    (hunit : ∀ s, IsUnit (cellAvgL (H s))) (hU : ContDiff ℝ ∞ U) (hlam : ∀ p, ContDiff ℝ ∞ (fun s ↦ lam s p))
    (hUU : ∀ s, star (U s) * U s = 1)
    (hHU : ∀ s, H s = U s * diagonal (fun i ↦ (lam s i : ℂ)) * star (U s))
    (hsin : ∀ s p q, p ≠ q → Real.sin ((lam s p - lam s q) / 2) ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) (p : Fin d) (s : ℝ) :
    trace (frameProj U p s * linRhs H (genPhi U lam H s₀ a) m s) = 0 := by
  set Ψ := genPhi U lam H s₀ a
  have hX : frameProj U p s * H s = H s * frameProj U p s := by
    rw [hHU s]; exact frameProj_commute hUU p s _
  unfold linRhs
  rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, trace_mul_conjH_of_commute hX,
    trace_mul_conjH_of_commute hX]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rcases Nat.eq_zero_or_pos k with hk | hk
  · -- order one: compare with the canonical corrections, which have the same right side
    subst hk
    have h := congrArg (fun X ↦ trace (frameProj U p s * X)) (linear_identity_step hH hherm hunit le_rfl s)
    simp only [Matrix.mul_sub, Matrix.trace_sub, trace_mul_conjH_of_commute hX, sub_self] at h
    have hv : ∀ τ, vLow H Ψ (0 + 1) s τ = vLow H (PhiOn univ H) (0 + 1) s τ :=
      fun τ ↦ vLow_congr_low H (fun l h1 h2 ↦ absurd h2 (by omega)) s τ
    rw [hv, hv]
    exact h.symm
  · have hv : ∀ τ : ℝ, vLow H Ψ (k + 1) s τ = vLow2 H Ψ k s τ + (τ : ℂ) • deriv (Ψ k) s := by
      intro τ
      have e1 := vCoeff_succ_eq_vLow2_add H Ψ hk s τ
      rw [vCoeff_eq_vLow_add H Ψ (by omega : 1 ≤ k + 1)] at e1
      exact add_right_cancel e1
    rw [hv, hv, if_neg (show k + 1 ≠ 1 by omega), Matrix.mul_zero, Matrix.trace_zero]
    have hd := genPhi_commutant_deriv (s₀ := s₀) (a := a) hU hlam hUU hsin hH k p s
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul] at hd ⊢
    push_cast
    linear_combination -hd

/-- **Existence (prop:formal).** For every choice of the diagonal values `a m p` at `s₀`, the explicit recursion
`genPhi` satisfies the coefficient identity of every order `m ≥ 1` at every `s`. -/
theorem genPhi_linCoef [NeZero d] {H : ℝ → 𝕄} (hH : ContDiff ℝ ∞ H) (hherm : ∀ s, (H s).IsHermitian)
    (hunit : ∀ s, IsUnit (cellAvgL (H s))) {U : ℝ → 𝕄} {lam : ℝ → Fin d → ℝ} (hU : ContDiff ℝ ∞ U)
    (hlam : ∀ p, ContDiff ℝ ∞ (fun s ↦ lam s p))
    (hUU : ∀ s, star (U s) * U s = 1) (hUU' : ∀ s, U s * star (U s) = 1)
    (hHU : ∀ s, H s = U s * diagonal (fun i ↦ (lam s i : ℂ)) * star (U s))
    (hsin : ∀ s p q, p ≠ q → Real.sin ((lam s p - lam s q) / 2) ≠ 0) (s₀ : ℝ) (a : ℕ → Fin d → ℂ)
    {m : ℕ} (hm : 1 ≤ m) (s : ℝ) : LinCoef H (genPhi U lam H s₀ a) m s := by
  set Ψ := genPhi U lam H s₀ a with hΨ
  have key : conjH (H s) (Ψ m s) (1 / 2) - conjH (H s) (Ψ m s) (-1 / 2) = linRhs H Ψ m s := by
    rw [← conj_frame_back (hUU' s) (conjH (H s) (Ψ m s) (1 / 2) - conjH (H s) (Ψ m s) (-1 / 2)),
      ← conj_frame_back (hUU' s) (linRhs H Ψ m s)]
    congr 2
    ext p q
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, conjH_eigen_entry (hUU s) (hUU' s) (hHU s),
      conjH_eigen_entry (hUU s) (hUU' s) (hHU s), ← sub_mul, exp_half_sub_exp_neg_half, hΨ,
      genPhi_frame U lam H s₀ a hUU]
    by_cases hpq : p = q
    · subst hpq
      rw [← trace_frameProj_mul, trace_frameProj_linRhs_genPhi hH hherm hunit hU hlam hUU hHU hsin hm]
      simp
    · have hne : (2 * I * (Real.sin ((lam s p - lam s q) / 2) : ℂ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (by exact_mod_cast hsin s p q hpq)
      simp only [Matrix.add_apply, Matrix.of_apply, if_neg hpq, diagonal_apply_ne _ hpq, add_zero]
      rw [mul_div_assoc', mul_div_cancel_left₀ _ hne]
  unfold LinCoef
  rw [vCoeff_eq_vLow_add _ _ hm, vCoeff_eq_vLow_add _ _ hm, conjH_add, conjH_add]
  unfold linRhs at key
  rw [eq_sub_iff_add_eq] at key
  rw [← key]
  abel

/-! ## Every value of the freedom occurs -/

theorem trace_frameProj_frame_diag {U : ℝ → 𝕄} (hUU : ∀ s, star (U s) * U s = 1) (c : Fin d → ℂ) (p : Fin d)
    (s : ℝ) : trace (frameProj U p s * (U s * diagonal c * star (U s))) = c p := by
  rw [trace_frameProj_mul, conj_frame_in (hUU s), diagonal_apply_eq]

/-- **Existence of every value of the freedom.** With a smooth unitary eigenframe, smooth eigenvalues and
`sin((λ_p − λ_q)/2) ≠ 0` for `p ≠ q`: for every order `m ≥ 1` and every `c ∈ ℂ^d` there is a family `Ψ` of smooth
corrections satisfying the coefficient identity of every order at every `s`, equal to the canonical corrections
below order `m`, with `Ψ_m(s) − Φ_m(s) = U(s) diag(c) U(s)⋆ = Σ_p c_p P_p(s)` for every `s`. -/
theorem linCoef_exists [NeZero d] {H : ℝ → 𝕄} (hH : ContDiff ℝ ∞ H) (hherm : ∀ s, (H s).IsHermitian)
    (hunit : ∀ s, IsUnit (cellAvgL (H s))) {U : ℝ → 𝕄} {lam : ℝ → Fin d → ℝ} (hU : ContDiff ℝ ∞ U)
    (hlam : ∀ p, ContDiff ℝ ∞ (fun s ↦ lam s p))
    (hUU : ∀ s, star (U s) * U s = 1) (hUU' : ∀ s, U s * star (U s) = 1)
    (hHU : ∀ s, H s = U s * diagonal (fun i ↦ (lam s i : ℂ)) * star (U s))
    (hsin : ∀ s p q, p ≠ q → Real.sin ((lam s p - lam s q) / 2) ≠ 0) {m : ℕ} (hm : 1 ≤ m) (c : Fin d → ℂ) :
    ∃ Ψ : ℕ → ℝ → 𝕄, (∀ l, ContDiff ℝ ∞ (Ψ l)) ∧ (∀ l, 1 ≤ l → ∀ s, LinCoef H Ψ l s) ∧
      (∀ l, 1 ≤ l → l < m → Ψ l = PhiOn univ H l) ∧
      ∀ s, Ψ m s - PhiOn univ H m s = U s * diagonal c * star (U s) := by
  have hU1 : ContDiff ℝ 1 U := hU.of_le (by exact_mod_cast le_top)
  set s₀ : ℝ := 0
  set a₀ : ℕ → Fin d → ℂ := fun l p ↦ trace (frameProj U p s₀ * PhiOn univ H l s₀) with ha₀
  have hPhis : ∀ l, ContDiff ℝ ∞ (PhiOn univ H l) := fun l ↦
    contDiffOn_univ.1 (contDiffOn_PhiOn_of_isUnit uniqueDiffOn_univ H (fun s _ ↦ hunit s) hH.contDiffOn l)
  -- a solution realizing the diagonal values `b` at `s₀` that agrees with `Φ` below `n`, has difference `Σ (b − a₀) P`
  have hstep : ∀ (b : ℕ → Fin d → ℂ) (n : ℕ), 1 ≤ n →
      (∀ l, 1 ≤ l → l < n → genPhi U lam H s₀ b l = PhiOn univ H l) →
      ∀ s, genPhi U lam H s₀ b n s - PhiOn univ H n s = U s * diagonal (fun p ↦ b n p - a₀ n p) * star (U s) := by
    intro b n hn hlow s
    obtain ⟨c', hc'⟩ := linCoef_freedom hH hherm hunit hU1 hUU hUU' hHU hsin hn hlow
      ((contDiff_genPhi hU hlam hsin hH n).differentiable (by simp))
      (fun s ↦ genPhi_linCoef hH hherm hunit hU hlam hUU hUU' hHU hsin s₀ b hn s)
      (fun s ↦ genPhi_linCoef hH hherm hunit hU hlam hUU hUU' hHU hsin s₀ b (by omega) s)
    have hv : c' = fun p ↦ b n p - a₀ n p := by
      funext p
      have h := congrArg (fun X ↦ trace (frameProj U p s₀ * X)) (hc' s₀)
      simp only [Matrix.mul_sub, Matrix.trace_sub, trace_frameProj_frame_diag hUU] at h
      rw [← h, trace_frameProj_genPhi U lam H s₀ b hUU, explicitDiag_eq_integral, intervalIntegral.integral_same,
        add_zero]
    rw [hc' s, hv]
  -- with `b = a₀` the recursion is the canonical corrections
  have hcanon : ∀ n, 1 ≤ n → genPhi U lam H s₀ a₀ n = PhiOn univ H n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro hn
    funext s
    have h := hstep a₀ n hn (fun l hl hln ↦ ih l hln hl) s
    simp only [sub_self, diagonal_zero, Matrix.mul_zero, Matrix.zero_mul] at h
    exact sub_eq_zero.1 h
  set b : ℕ → Fin d → ℂ := fun l p ↦ a₀ l p + if l = m then c p else 0 with hb
  have hlow : ∀ l, 1 ≤ l → l < m → genPhi U lam H s₀ b l = PhiOn univ H l := by
    intro l hl hlm
    rw [genPhi_congr_a U lam H s₀ (a := b) (b := a₀) (m := m) (fun k hk ↦ by
      funext p; simp only [hb, if_neg (Nat.ne_of_lt hk), add_zero]) l hlm]
    exact hcanon l hl
  refine ⟨genPhi U lam H s₀ b, fun l ↦ contDiff_genPhi hU hlam hsin hH l,
    fun l hl s ↦ genPhi_linCoef hH hherm hunit hU hlam hUU hUU' hHU hsin s₀ b hl s, hlow, fun s ↦ ?_⟩
  rw [hstep b m hm hlow s]
  congr 3
  funext p
  simp [hb]

end RoundedClocksExt
