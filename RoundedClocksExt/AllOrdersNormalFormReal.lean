/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersNormalFormUnitary

/-!
# Item (15a): the unitarized gauge has a real diagonal normal form

With `𝒳̃ = 𝒳 · diag(Q_p)`, `Q_p = r_p^{-1/2}` (`nf_unitarized`, formally unitary), the normal form of `𝒳̃` is
`𝒢̃ = diag(Re γ_p)`, real at every order:

  `ℒ 𝒳̃ − 𝒳̃ 𝒢̃ = ε · i 𝒳̃'`   (`nf_real_normal_form`),

where `'` is the coefficientwise derivative in `s` within `[0, 1]` (`dS`). The scalar input is
`Q_p (γ_p − γ̄_p) = 2iε Q_p'` (`gaugeScale_identity`), from the diagonal Gram identity
`r_p (γ_p − γ̄_p) = −iε r_p'` (`gramDiag_identity`) and `Q_p² r_p = 1`. normalform.tex, `prop:unitarize` (4).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix Filter

noncomputable section

namespace RoundedClocksExt

section dS

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- The coefficientwise derivative within `[0, 1]` of a family of power series. -/
def dS (F : ℝ → PowerSeries R) (s : ℝ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ derivWithin (fun t ↦ PowerSeries.coeff n (F t)) (Icc 0 1) s

/-- Coefficientwise differentiability within `[0, 1]`. -/
def CoeffDiff (F : ℝ → PowerSeries R) (s : ℝ) : Prop :=
  ∀ n, DifferentiableWithinAt ℝ (fun t ↦ PowerSeries.coeff n (F t)) (Icc 0 1) s

theorem coeffDiff_mul {F G : ℝ → PowerSeries R} {s : ℝ} (hF : CoeffDiff F s) (hG : CoeffDiff G s) :
    CoeffDiff (fun t ↦ F t * G t) s := by
  intro n
  simp only [PowerSeries.coeff_mul]
  exact DifferentiableWithinAt.fun_sum fun ij _ ↦ (hF ij.1).fun_mul (hG ij.2)

theorem dS_mul {F G : ℝ → PowerSeries R} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hF : CoeffDiff F s)
    (hG : CoeffDiff G s) : dS (fun t ↦ F t * G t) s = dS F s * G s + F s * dS G s := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.sum_add_distrib]
  simp only [dS, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  have h := HasDerivWithinAt.fun_sum (u := Finset.antidiagonal n)
    (A := fun ij t ↦ PowerSeries.coeff ij.1 (F t) * PowerSeries.coeff ij.2 (G t)) (x := s) (s := Icc 0 1)
    (fun ij _ ↦ (hF ij.1).hasDerivWithinAt.mul (hG ij.2).hasDerivWithinAt)
  exact h.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)

theorem dS_congr {F G : ℝ → PowerSeries R} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, F t = G t) : dS F s = dS G s := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [dS, PowerSeries.coeff_mk]
  exact derivWithin_congr (fun t ht ↦ by rw [h t ht]) (by rw [h s hs])

theorem dS_const (c : PowerSeries R) (s : ℝ) : dS (fun _ ↦ c) s = 0 := by
  refine PowerSeries.ext fun n ↦ ?_
  simp [dS]

end dS

/-! ## Scalar series -/

theorem coeffDiff_inv {q : ℝ → PowerSeries ℂ} {s : ℝ} (hq : CoeffDiff q s)
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, PowerSeries.constantCoeff (q t) = 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    CoeffDiff (fun t ↦ (q t)⁻¹) s := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have heq : ∀ t ∈ Icc (0 : ℝ) 1, PowerSeries.coeff n (q t)⁻¹ =
      if n = 0 then 1 else -∑ x ∈ Finset.antidiagonal n,
        if x.2 < n then PowerSeries.coeff x.1 (q t) * PowerSeries.coeff x.2 (q t)⁻¹ else 0 := by
    intro t ht
    rw [PowerSeries.coeff_inv, h1 t ht, inv_one, neg_one_mul]
  refine DifferentiableWithinAt.congr ?_ heq (heq s hs)
  by_cases hn : n = 0
  · simp only [hn, ↓reduceIte]
    exact differentiableWithinAt_const _
  · simp only [hn, ↓reduceIte]
    refine DifferentiableWithinAt.fun_neg (DifferentiableWithinAt.fun_sum fun x hx ↦ ?_)
    by_cases hx2 : x.2 < n
    · simp only [hx2, ↓reduceIte]
      exact (hq x.1).fun_mul (ih x.2 hx2)
    · simp only [hx2, ↓reduceIte]
      exact differentiableWithinAt_const _

theorem coeffDiff_sqrt {r : ℝ → PowerSeries ℂ} {s : ℝ} (hr : CoeffDiff r s) :
    CoeffDiff (fun t ↦ sqrtSeries (r t)) s := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  cases n with
  | zero => simp only [sqrtSeries, PowerSeries.coeff_mk, sqrtCoeff]; exact differentiableWithinAt_const _
  | succ n =>
    have he : (fun t ↦ PowerSeries.coeff (n + 1) (sqrtSeries (r t))) = fun t ↦
        (PowerSeries.coeff (n + 1) (r t) - ∑ k ∈ Finset.Ico 1 (n + 1),
          PowerSeries.coeff k (sqrtSeries (r t)) * PowerSeries.coeff (n + 1 - k) (sqrtSeries (r t))) / 2 := by
      funext t
      simp only [sqrtSeries, PowerSeries.coeff_mk]
      exact sqrtCoeff_succ _ n
    rw [he]
    refine DifferentiableWithinAt.div_const (DifferentiableWithinAt.fun_sub (hr (n + 1))
      (DifferentiableWithinAt.fun_sum fun k hk ↦ ?_)) 2
    rw [Finset.mem_Ico] at hk
    exact (ih k (by omega)).fun_mul (ih (n + 1 - k) (by omega))

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The normal-form diagonal series `γ_p = Σ εⁿ γ_{n,p}` at `s`. -/
def gammaS (lam : Fin d → ℝ → ℝ) (L : ℕ → ℝ → 𝕄) (s : ℝ) (p : Fin d) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ nfγ lam L n s p

theorem nfGs_eq_diagS (lam : Fin d → ℝ → ℝ) (L : ℕ → ℝ → 𝕄) (s : ℝ) :
    nfGs lam L s = diagS (gammaS lam L s) := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [nfGs, diagS, gammaS, PowerSeries.coeff_mk, nfΓh]

theorem coeffDiff_gramDiag {lam : Fin d → ℝ → ℝ} {L : ℕ → ℝ → 𝕄}
    (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1)) (hL : ∀ n, ContDiffOn ℝ ∞ (L n) (Icc 0 1))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (p : Fin d) :
    CoeffDiff (fun t ↦ gramDiag lam L t p) s ∧ ∀ n, PowerSeries.coeff n (dS (fun t ↦ gramDiag lam L t p) s) =
      ∑ ij ∈ Finset.antidiagonal n,
        (star (derivWithin (nfX lam L ij.1) (Icc 0 1) s) * nfXh lam L ij.2 s +
          star (nfXh lam L ij.1 s) * derivWithin (nfX lam L ij.2) (Icc 0 1) s) p p := by
  have hE : ∀ n, HasDerivWithinAt (fun t ↦ nfGram lam L n t p p)
      ((∑ ij ∈ Finset.antidiagonal n,
        (star (derivWithin (nfX lam L ij.1) (Icc 0 1) s) * nfXh lam L ij.2 s +
          star (nfXh lam L ij.1 s) * derivWithin (nfX lam L ij.2) (Icc 0 1) s)) p p) (Icc 0 1) s := by
    intro n
    have h := (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ p p)).hasFDerivAt.comp_hasDerivWithinAt
      s (hasDerivWithinAt_nfGram hlam hL hsep n hs)
    simpa only [Function.comp_def, LinearMap.coe_toContinuousLinearMap', Matrix.entryLinearMap_apply] using h
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · simpa only [gramDiag, PowerSeries.coeff_mk] using (hE n).differentiableWithinAt
  · simp only [dS, gramDiag, PowerSeries.coeff_mk]
    rw [(hE n).derivWithin (uniqueDiffOn_Icc zero_lt_one s hs), Matrix.sum_apply]

/-- **The diagonal Gram identity as series**: `r_p (γ_p − γ̄_p) = −iε r_p'`. -/
theorem gramDiag_identity {lam : Fin d → ℝ → ℝ} {L : ℕ → ℝ → 𝕄}
    (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1)) (hL : ∀ n, ContDiffOn ℝ ∞ (L n) (Icc 0 1))
    (hLh : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (L n s).IsHermitian)
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (p : Fin d) :
    gramDiag lam L s p * (gammaS lam L s p - PowerSeries.map (starRingEnd ℂ) (gammaS lam L s p)) =
      -(PowerSeries.X * (PowerSeries.C I * dS (fun t ↦ gramDiag lam L t p) s)) := by
  have hinj : Function.Injective fun p ↦ lam p s := fun a b hab ↦
    by_contra fun hne ↦ hsep s hs a b hne hab
  refine PowerSeries.ext fun n ↦ ?_
  cases n with
  | zero =>
    simp [PowerSeries.coeff_mul, gramDiag, gammaS, nfγ, nfGram, nfXh]
  | succ n =>
    rw [map_neg, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, (coeffDiff_gramDiag hlam hL hsep hs p).2 n,
      ← nfGram_diag_coeff L hinj (fun k ↦ hLh k s hs) n p, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    simp only [gramDiag, gammaS, map_sub, PowerSeries.coeff_map, PowerSeries.coeff_mk, Complex.star_def]

theorem ne_zero_of_constantCoeff {f : PowerSeries ℂ} (h : PowerSeries.constantCoeff f = 1) : f ≠ 0 := by
  intro hf
  rw [hf, map_zero] at h
  exact zero_ne_one h

/-- **The scalar identity**: `Q_p (γ_p − γ̄_p) = 2iε Q_p'`. -/
theorem gaugeScale_identity {lam : Fin d → ℝ → ℝ} {L : ℕ → ℝ → 𝕄}
    (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1)) (hL : ∀ n, ContDiffOn ℝ ∞ (L n) (Icc 0 1))
    (hLh : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (L n s).IsHermitian)
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (p : Fin d) :
    CoeffDiff (fun t ↦ gaugeScale lam L t p) s ∧
      gaugeScale lam L s p * (gammaS lam L s p - PowerSeries.map (starRingEnd ℂ) (gammaS lam L s p)) =
        PowerSeries.C 2 * (PowerSeries.X * (PowerSeries.C I * dS (fun t ↦ gaugeScale lam L t p) s)) := by
  obtain ⟨hr, -⟩ := coeffDiff_gramDiag hlam hL hsep hs p
  have hq : CoeffDiff (fun t ↦ sqrtSeries (gramDiag lam L t p)) s := coeffDiff_sqrt hr
  have hQ : CoeffDiff (fun t ↦ gaugeScale lam L t p) s :=
    coeffDiff_inv hq (fun t _ ↦ sqrtSeries_constantCoeff _) hs
  refine ⟨hQ, ?_⟩
  -- `Q² r = 1` on `[0, 1]`, differentiated
  have hone : ∀ t, gaugeScale lam L t p * gaugeScale lam L t p * gramDiag lam L t p = 1 := by
    intro t
    have hsq := sqrtSeries_mul_self (gramDiag_constantCoeff lam L t p)
    have h0 : PowerSeries.constantCoeff (sqrtSeries (gramDiag lam L t p)) ≠ 0 := by
      rw [sqrtSeries_constantCoeff]; exact one_ne_zero
    simp only [gaugeScale]
    set q := sqrtSeries (gramDiag lam L t p)
    rw [← hsq]
    calc q⁻¹ * q⁻¹ * (q * q) = (q⁻¹ * q) * (q⁻¹ * q) := by ring
      _ = 1 := by rw [PowerSeries.inv_mul_cancel _ h0, one_mul]
  have hD : dS (fun t ↦ gaugeScale lam L t p * gaugeScale lam L t p * gramDiag lam L t p) s = 0 := by
    rw [dS_congr hs (fun t _ ↦ hone t), dS_const]
  rw [dS_mul hs (coeffDiff_mul hQ hQ) hr, dS_mul hs hQ hQ] at hD
  have hA := gramDiag_identity hlam hL hLh hsep hs p
  set Q := gaugeScale lam L s p
  set r := gramDiag lam L s p
  set g := gammaS lam L s p - PowerSeries.map (starRingEnd ℂ) (gammaS lam L s p)
  set dQ := dS (fun t ↦ gaugeScale lam L t p) s
  set dr := dS (fun t ↦ gramDiag lam L t p) s
  have hQr : Q * r ≠ 0 := by
    have h1 := hone s
    intro h
    rw [mul_assoc, h, mul_zero] at h1
    exact zero_ne_one h1
  have key : (Q * g - PowerSeries.C 2 * (PowerSeries.X * (PowerSeries.C I * dQ))) * (Q * r) = 0 := by
    have hC2 : (PowerSeries.C 2 : PowerSeries ℂ) = 2 := by rw [map_ofNat]
    rw [hC2]
    linear_combination (Q * Q) * hA - (PowerSeries.X * PowerSeries.C I) * hD
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_right hQr)

/-! ## The matrix identity -/

/-- Multiplying every coefficient of a matrix series by `i`. -/
def iS (F : PowerSeries 𝕄) : PowerSeries 𝕄 := PowerSeries.mk fun n ↦ I • PowerSeries.coeff n F

theorem iS_add (F G : PowerSeries 𝕄) : iS (F + G) = iS F + iS G := by
  refine PowerSeries.ext fun n ↦ ?_
  simp [iS, smul_add]

theorem iS_mul_left (F G : PowerSeries 𝕄) : iS (F * G) = iS F * G := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [iS, PowerSeries.coeff_mk, PowerSeries.coeff_mul, Finset.smul_sum, smul_mul_assoc]

theorem iS_mul_right (F G : PowerSeries 𝕄) : iS (F * G) = F * iS G := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [iS, PowerSeries.coeff_mk, PowerSeries.coeff_mul, Finset.smul_sum, mul_smul_comm]

theorem iS_diagS (f : Fin d → PowerSeries ℂ) : iS (diagS f) = diagS (fun p ↦ PowerSeries.C I * f p) := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [iS, diagS, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul]
  rw [← diagonal_smul]
  rfl

theorem diagS_sub (f g : Fin d → PowerSeries ℂ) : diagS (fun p ↦ f p - g p) = diagS f - diagS g := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [diagS, PowerSeries.coeff_mk, map_sub, diagonal_sub]

theorem diagS_X_mul (f : Fin d → PowerSeries ℂ) :
    diagS (fun p ↦ PowerSeries.X * f p) = PowerSeries.X * diagS f := by
  refine PowerSeries.ext fun n ↦ ?_
  cases n with
  | zero => simp [diagS]
  | succ n => simp only [diagS, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul]

theorem diagS_comm (f g : Fin d → PowerSeries ℂ) : diagS f * diagS g = diagS g * diagS f := by
  rw [diagS_mul, diagS_mul]
  congr 1
  funext p
  exact mul_comm _ _

theorem coeffDiff_diagS {Q : ℝ → Fin d → PowerSeries ℂ} {s : ℝ} (hQ : ∀ p, CoeffDiff (fun t ↦ Q t p) s)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    CoeffDiff (fun t ↦ diagS (Q t)) s ∧ dS (fun t ↦ diagS (Q t)) s = diagS (fun p ↦ dS (fun t ↦ Q t p) s) := by
  set Dg := LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap (Fin d) ℝ ℂ)
  have hpi : ∀ n, HasDerivWithinAt (fun t ↦ fun p ↦ PowerSeries.coeff n (Q t p))
      (fun p ↦ derivWithin (fun t ↦ PowerSeries.coeff n (Q t p)) (Icc 0 1) s) (Icc 0 1) s := fun n ↦
    hasDerivWithinAt_pi.mpr fun p ↦ (hQ p n).hasDerivWithinAt
  have hD : ∀ n, HasDerivWithinAt (fun t ↦ PowerSeries.coeff n (diagS (Q t)))
      (diagonal fun p ↦ derivWithin (fun t ↦ PowerSeries.coeff n (Q t p)) (Icc 0 1) s) (Icc 0 1) s := by
    intro n
    have h := Dg.hasFDerivAt.comp_hasDerivWithinAt s (hpi n)
    simpa only [Function.comp_def, Dg, LinearMap.coe_toContinuousLinearMap', Matrix.diagonalLinearMap_apply,
      diagS, PowerSeries.coeff_mk] using h
  refine ⟨fun n ↦ (hD n).differentiableWithinAt, PowerSeries.ext fun n ↦ ?_⟩
  simp only [dS, PowerSeries.coeff_mk]
  rw [show (fun t ↦ PowerSeries.coeff n (diagS (Q t))) = fun t ↦ PowerSeries.coeff n (diagS (Q t)) from rfl,
    (hD n).derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
  simp only [diagS, dS, PowerSeries.coeff_mk]

theorem coeffDiff_nfXs {lam : Fin d → ℝ → ℝ} {L : ℕ → ℝ → 𝕄}
    (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1)) (hL : ∀ n, ContDiffOn ℝ ∞ (L n) (Icc 0 1))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    CoeffDiff (fun t ↦ nfXs lam L t) s ∧ nfdXs lam L s = iS (dS (fun t ↦ nfXs lam L t) s) := by
  have hX : ∀ n, HasDerivWithinAt (fun t ↦ PowerSeries.coeff n (nfXs lam L t))
      (derivWithin (nfX lam L n) (Icc 0 1) s) (Icc 0 1) s := fun n ↦ by
    simpa only [nfXs, PowerSeries.coeff_mk] using hasDerivWithinAt_nfXh hlam hL hsep n hs
  refine ⟨fun n ↦ (hX n).differentiableWithinAt, PowerSeries.ext fun n ↦ ?_⟩
  simp only [nfdXs, iS, dS, PowerSeries.coeff_mk]
  rw [(hX n).derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]

/-- **The real normal form of the unitarized gauge.** For `C^∞` branches with a gap and `C^∞` Hermitian `L_n`,
at every `s ∈ [0, 1]`, with `𝒳̃ = 𝒳 · diag(Q_p)` (formally unitary, `nf_unitarized`) and
`𝒢̃ = diag(½(γ_p + γ̄_p))` (real at every order): `ℒ 𝒳̃ − 𝒳̃ 𝒢̃ = ε · i 𝒳̃'`. -/
theorem nf_real_normal_form {lam : Fin d → ℝ → ℝ} {L : ℕ → ℝ → 𝕄}
    (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1)) (hL : ∀ n, ContDiffOn ℝ ∞ (L n) (Icc 0 1))
    (hLh : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (L n s).IsHermitian)
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    nfLs lam L s * (nfXs lam L s * diagS (gaugeScale lam L s)) -
        nfXs lam L s * diagS (gaugeScale lam L s) *
          diagS (fun p ↦ PowerSeries.C (1 / 2 : ℂ) *
            (gammaS lam L s p + PowerSeries.map (starRingEnd ℂ) (gammaS lam L s p))) =
      PowerSeries.X * iS (dS (fun t ↦ nfXs lam L t * diagS (gaugeScale lam L t)) s) := by
  have hinj : Function.Injective fun p ↦ lam p s := fun a b hab ↦
    by_contra fun hne ↦ hsep s hs a b hne hab
  obtain ⟨hXd, hdX⟩ := coeffDiff_nfXs hlam hL hsep hs
  have hQd : ∀ p, CoeffDiff (fun t ↦ gaugeScale lam L t p) s := fun p ↦
    (gaugeScale_identity hlam hL hLh hsep hs p).1
  obtain ⟨hDd, hdD⟩ := coeffDiff_diagS (Q := fun t ↦ gaugeScale lam L t) hQd hs
  have hC := nf_series_identity L hinj (s := s)
  rw [hdX, nfGs_eq_diagS] at hC
  rw [dS_mul hs hXd hDd, hdD, iS_add, iS_mul_left, iS_mul_right, iS_diagS]
  set Xs := nfXs lam L s
  set Ls := nfLs lam L s
  set DQ := diagS (gaugeScale lam L s)
  set dX := dS (fun t ↦ nfXs lam L t) s
  -- the diagonal part
  have hdiag : diagS (gammaS lam L s) * DQ - DQ * diagS (fun p ↦ PowerSeries.C (1 / 2 : ℂ) *
      (gammaS lam L s p + PowerSeries.map (starRingEnd ℂ) (gammaS lam L s p))) =
      PowerSeries.X * diagS (fun p ↦ PowerSeries.C I * dS (fun t ↦ gaugeScale lam L t p) s) := by
    rw [diagS_mul, diagS_mul, ← diagS_sub, ← diagS_X_mul]
    congr 1
    funext p
    beta_reduce
    have h := (gaugeScale_identity hlam hL hLh hsep hs p).2
    rw [map_ofNat] at h
    have hC2 : (2 : PowerSeries ℂ) * PowerSeries.C (1 / 2 : ℂ) = 1 := by
      rw [← map_ofNat PowerSeries.C 2, ← map_mul]; norm_num
    linear_combination (PowerSeries.C (1 / 2 : ℂ)) * h +
      (PowerSeries.X * (PowerSeries.C I * dS (fun t ↦ gaugeScale lam L t p) s) -
        gammaS lam L s p * gaugeScale lam L s p) * hC2
  have hLX : Ls * Xs = Xs * diagS (gammaS lam L s) + PowerSeries.X * iS dX := by rw [← hC]; abel
  calc Ls * (Xs * DQ) - Xs * DQ * diagS (fun p ↦ PowerSeries.C (1 / 2 : ℂ) *
        (gammaS lam L s p + PowerSeries.map (starRingEnd ℂ) (gammaS lam L s p)))
      = (Ls * Xs) * DQ - Xs * (DQ * diagS (fun p ↦ PowerSeries.C (1 / 2 : ℂ) *
        (gammaS lam L s p + PowerSeries.map (starRingEnd ℂ) (gammaS lam L s p)))) := by
          rw [mul_assoc, mul_assoc]
    _ = PowerSeries.X * iS dX * DQ + Xs * (diagS (gammaS lam L s) * DQ - DQ * diagS (fun p ↦
        PowerSeries.C (1 / 2 : ℂ) *
          (gammaS lam L s p + PowerSeries.map (starRingEnd ℂ) (gammaS lam L s p)))) := by
          rw [hLX, add_mul, mul_sub, mul_assoc Xs]; abel
    _ = PowerSeries.X * (iS dX * DQ + Xs * diagS (fun p ↦ PowerSeries.C I *
        dS (fun t ↦ gaugeScale lam L t p) s)) := by
          rw [hdiag, mul_X_mul, mul_add, mul_assoc]

end RoundedClocksExt
