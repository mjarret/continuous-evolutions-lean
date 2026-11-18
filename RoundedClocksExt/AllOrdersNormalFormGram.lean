/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersNormalForm
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Item (15a): the Gram series of the normal-form gauge is diagonal at every order

Write `X̂₀ = 1`, `X̂_k = X_k` (`nfXh`), `L̂₀ = Γ̂₀ = D = diag λ`, `L̂_k = L_k`, `Γ̂_k = Γ_k`, and form the formal
series `𝒳 = Σ εᵏ X̂_k`, `ℒ = Σ εᵏ L̂_k`, `𝒢 = Σ εᵏ Γ̂_k` over the (noncommutative) matrix ring. The recursion of
`nf_coeff_identity` is the series identity `ℒ 𝒳 − 𝒳 𝒢 = ε · i 𝒳'` (`nf_series_identity`). For Hermitian `L_k`
the Gram series `𝒫 = 𝒳† 𝒳`, with coefficients `P_n = Σ_{i+j=n} X̂_i† X̂_j` (`nfGram`), satisfies
`𝒫 𝒢 − 𝒢† 𝒫 = −iε 𝒫'` (`nfGram_coeff`), and by induction on the order, with the gap, every `P_n` is diagonal
(`nfGram_offdiag`). This is the algebraic step that turns the non-unitary gauge `1 + Y` into a unitary one
with real diagonal normal form (normalform.tex, `prop:unitarize`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix Filter

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `X̂_k`: the gauge coefficients with `X̂₀ = 1`. -/
def nfXh (lam : Fin d → ℝ → ℝ) (L : ℕ → ℝ → 𝕄) (k : ℕ) (s : ℝ) : 𝕄 :=
  if k = 0 then 1 else nfX lam L k s

/-- `L̂_k`: the generator coefficients with `L̂₀ = D`. -/
def nfLh (lam : Fin d → ℝ → ℝ) (L : ℕ → ℝ → 𝕄) (k : ℕ) (s : ℝ) : 𝕄 :=
  if k = 0 then diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) else L k s

/-- `γ_k`: the normal-form diagonal entries with `γ₀ = λ`. -/
def nfγ (lam : Fin d → ℝ → ℝ) (L : ℕ → ℝ → 𝕄) (k : ℕ) (s : ℝ) (p : Fin d) : ℂ :=
  if k = 0 then ((lam p s : ℝ) : ℂ) else nfRes lam L k s p p

theorem nfγ_of_ne {lam : Fin d → ℝ → ℝ} {L : ℕ → ℝ → 𝕄} {k : ℕ} (hk : k ≠ 0) (s : ℝ) :
    nfγ lam L k s = fun p ↦ nfRes lam L k s p p :=
  funext fun _ ↦ if_neg hk

/-- `Γ̂_k = diag γ_k`: the normal-form coefficients with `Γ̂₀ = D`. -/
def nfΓh (lam : Fin d → ℝ → ℝ) (L : ℕ → ℝ → 𝕄) (k : ℕ) (s : ℝ) : 𝕄 :=
  diagonal (nfγ lam L k s)

/-- The Gram coefficients `P_n = Σ_{i+j=n} X̂_i† X̂_j` of `(1 + Y)†(1 + Y)`. -/
def nfGram (lam : Fin d → ℝ → ℝ) (L : ℕ → ℝ → 𝕄) (n : ℕ) (s : ℝ) : 𝕄 :=
  ∑ ij ∈ Finset.antidiagonal n, star (nfXh lam L ij.1 s) * nfXh lam L ij.2 s

/-- Coefficientwise star of a matrix power series. -/
def starS (f : PowerSeries 𝕄) : PowerSeries 𝕄 := PowerSeries.mk fun n ↦ star (PowerSeries.coeff n f)

theorem coeff_starS (f : PowerSeries 𝕄) (n : ℕ) :
    PowerSeries.coeff n (starS f) = star (PowerSeries.coeff n f) :=
  PowerSeries.coeff_mk _ _

theorem starS_mul (f g : PowerSeries 𝕄) : starS (f * g) = starS g * starS f := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_starS, PowerSeries.coeff_mul, PowerSeries.coeff_mul, star_sum]
  rw [← Finset.Nat.sum_antidiagonal_swap (M := 𝕄)]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  simp only [Prod.fst_swap, Prod.snd_swap, coeff_starS, StarMul.star_mul]

theorem starS_sub (f g : PowerSeries 𝕄) : starS (f - g) = starS f - starS g := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [coeff_starS, map_sub, star_sub]

theorem starS_X_mul (f : PowerSeries 𝕄) : starS (PowerSeries.X * f) = PowerSeries.X * starS f := by
  refine PowerSeries.ext fun n ↦ ?_
  cases n with
  | zero => simp only [coeff_starS, PowerSeries.coeff_zero_X_mul, star_zero]
  | succ n => simp only [coeff_starS, PowerSeries.coeff_succ_X_mul]

theorem mul_X_mul (A B : PowerSeries 𝕄) : A * (PowerSeries.X * B) = PowerSeries.X * (A * B) := by
  rw [← mul_assoc, ← PowerSeries.X_mul, mul_assoc]

/-- Splitting an antidiagonal sum into its two end terms and the interior. -/
theorem sum_antidiagonal_succ_split {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) (n : ℕ) :
    ∑ ij ∈ Finset.antidiagonal (n + 1), f ij.1 ij.2 =
      f (n + 1) 0 + ∑ k ∈ Finset.Ico 1 (n + 1), f (n + 1 - k) k + f 0 (n + 1) := by
  rw [← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  have h := Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ f b a) (n + 1)
  simp only [Nat.succ_eq_add_one] at h
  rw [h, Finset.sum_range_succ, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 1)]
  simp

/-- The same splitting with the interior indexed by the first coordinate. -/
theorem sum_antidiagonal_succ_split' {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) (n : ℕ) :
    ∑ ij ∈ Finset.antidiagonal (n + 1), f ij.1 ij.2 =
      f 0 (n + 1) + ∑ k ∈ Finset.Ico 1 (n + 1), f k (n + 1 - k) + f (n + 1) 0 := by
  have h := sum_antidiagonal_succ_split (fun a b ↦ f b a) n
  simp only at h
  rw [← h, ← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]

/-- The series `𝒳 = Σ εᵏ X̂_k`. -/
def nfXs (lam : Fin d → ℝ → ℝ) (L : ℕ → ℝ → 𝕄) (s : ℝ) : PowerSeries 𝕄 :=
  PowerSeries.mk fun k ↦ nfXh lam L k s

/-- The series `ℒ = Σ εᵏ L̂_k`. -/
def nfLs (lam : Fin d → ℝ → ℝ) (L : ℕ → ℝ → 𝕄) (s : ℝ) : PowerSeries 𝕄 :=
  PowerSeries.mk fun k ↦ nfLh lam L k s

/-- The series `𝒢 = Σ εᵏ Γ̂_k`. -/
def nfGs (lam : Fin d → ℝ → ℝ) (L : ℕ → ℝ → 𝕄) (s : ℝ) : PowerSeries 𝕄 :=
  PowerSeries.mk fun k ↦ nfΓh lam L k s

/-- The series `i𝒳' = Σ εᵏ i X_k'`. -/
def nfdXs (lam : Fin d → ℝ → ℝ) (L : ℕ → ℝ → 𝕄) (s : ℝ) : PowerSeries 𝕄 :=
  PowerSeries.mk fun k ↦ I • derivWithin (nfX lam L k) (Icc 0 1) s

/-- **The normal-form recursion as a series identity**: `ℒ 𝒳 − 𝒳 𝒢 = ε · (i 𝒳')`. -/
theorem nf_series_identity {lam : Fin d → ℝ → ℝ} (L : ℕ → ℝ → 𝕄) {s : ℝ}
    (hinj : Function.Injective fun p ↦ lam p s) :
    nfLs lam L s * nfXs lam L s - nfXs lam L s * nfGs lam L s = PowerSeries.X * nfdXs lam L s := by
  refine PowerSeries.ext fun n ↦ ?_
  cases n with
  | zero =>
    simp [PowerSeries.coeff_mul, nfLs, nfXs, nfGs, nfLh, nfXh, nfΓh, nfγ]
  | succ n =>
    have hc := nf_coeff_identity L hinj n
    rw [Finset.sum_sub_distrib] at hc
    have s1 := sum_antidiagonal_succ_split (fun a b ↦ nfLh lam L a s * nfXh lam L b s) n
    have s2 := sum_antidiagonal_succ_split' (fun a b ↦ nfXh lam L a s * nfΓh lam L b s) n
    simp only at s1 s2
    rw [map_sub, PowerSeries.coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_succ_X_mul]
    simp only [nfLs, nfXs, nfGs, nfdXs, PowerSeries.coeff_mk]
    have hX0 : nfXh lam L 0 s = 1 := if_pos rfl
    rw [s1, s2, hX0, mul_one, one_mul]
    have h1 : ∀ k ∈ Finset.Ico 1 (n + 1),
        nfLh lam L (n + 1 - k) s * nfXh lam L k s = L (n + 1 - k) s * nfX lam L k s := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      simp only [nfLh, nfXh, if_neg (show n + 1 - k ≠ 0 by omega), if_neg (show k ≠ 0 by omega)]
    have h2 : ∀ k ∈ Finset.Ico 1 (n + 1),
        nfXh lam L k s * nfΓh lam L (n + 1 - k) s = nfX lam L k s * nfΓ lam L (n + 1 - k) s := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      simp only [nfXh, nfΓh, nfΓ, nfγ_of_ne (show n + 1 - k ≠ 0 by omega), if_neg (show k ≠ 0 by omega)]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
    have hΓ : nfΓh lam L (n + 1) s = nfΓ lam L (n + 1) s := by
      simp only [nfΓh, nfΓ, nfγ_of_ne (Nat.succ_ne_zero n)]
    have hΓ0 : nfΓh lam L 0 s = diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) := by
      exact congrArg diagonal (funext fun p ↦ if_pos rfl)
    have t3 : nfLh lam L 0 s * nfXh lam L (n + 1) s =
        diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) * nfX lam L (n + 1) s := by
      rw [nfLh, nfXh, if_pos rfl, if_neg (Nat.succ_ne_zero n)]
    have t4 : nfXh lam L (n + 1) s * nfΓh lam L 0 s =
        nfX lam L (n + 1) s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) := by
      rw [nfXh, if_neg (Nat.succ_ne_zero n), hΓ0]
    have t1 : nfLh lam L (n + 1) s = L (n + 1) s := if_neg (Nat.succ_ne_zero n)
    rw [t3, t4, t1, hΓ]
    rw [← hc]
    abel

theorem coeff_gram {lam : Fin d → ℝ → ℝ} (L : ℕ → ℝ → 𝕄) (s : ℝ) (n : ℕ) :
    PowerSeries.coeff n (starS (nfXs lam L s) * nfXs lam L s) = nfGram lam L n s := by
  simp only [PowerSeries.coeff_mul, coeff_starS, nfXs, PowerSeries.coeff_mk, nfGram]

/-- `ℒ` is Hermitian coefficientwise. -/
theorem starS_nfLh {lam : Fin d → ℝ → ℝ} {L : ℕ → ℝ → 𝕄} {s : ℝ} (hLh : ∀ k, (L k s).IsHermitian) :
    starS (nfLs lam L s) = nfLs lam L s := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_starS, nfLs, PowerSeries.coeff_mk, star_eq_conjTranspose]
  by_cases hn : n = 0
  · simp only [nfLh, if_pos hn, diagonal_conjTranspose]
    congr 1
    funext p
    simp [Complex.conj_ofReal]
  · simp only [nfLh, if_neg hn]
    exact hLh n

/-- **The Gram series identity** `𝒫 𝒢 − 𝒢† 𝒫 = ε (i𝒳')† 𝒳 − ε 𝒳† (i𝒳')`, as series. -/
theorem nf_gram_series {lam : Fin d → ℝ → ℝ} (L : ℕ → ℝ → 𝕄) {s : ℝ}
    (hinj : Function.Injective fun p ↦ lam p s) (hLh : ∀ k, (L k s).IsHermitian) :
    starS (nfXs lam L s) * nfXs lam L s * nfGs lam L s -
        starS (nfGs lam L s) * (starS (nfXs lam L s) * nfXs lam L s) =
      PowerSeries.X * (starS (nfdXs lam L s) * nfXs lam L s - starS (nfXs lam L s) * nfdXs lam L s) := by
  set Xs := nfXs lam L s
  set Gs := nfGs lam L s
  set Ls := nfLs lam L s
  set dXI := nfdXs lam L s
  have hC : Ls * Xs - Xs * Gs = PowerSeries.X * dXI := nf_series_identity L hinj
  have hXG : Xs * Gs = Ls * Xs - PowerSeries.X * dXI := by rw [← hC]; abel
  have hL : starS Ls = Ls := starS_nfLh hLh
  have e1 : starS Xs * Xs * Gs = starS Xs * (Xs * Gs) := mul_assoc _ _ _
  have e2 : starS Gs * (starS Xs * Xs) = starS (Xs * Gs) * Xs := by rw [starS_mul, mul_assoc]
  rw [e1, e2, hXG, starS_sub, starS_mul Ls Xs, starS_X_mul, hL, mul_sub (starS Xs), mul_X_mul,
    sub_mul (starS Xs * Ls), mul_assoc PowerSeries.X]
  noncomm_ring

/-- **The Gram coefficient identity**: `Σ_{i+j=n+1} (P_i Γ̂_j − Γ̂_j† P_i) = −i P_n'`, with
`P_n' = Σ_{i+j=n} (X_i'† X̂_j + X̂_i† X_j')`. -/
theorem nfGram_coeff {lam : Fin d → ℝ → ℝ} (L : ℕ → ℝ → 𝕄) {s : ℝ}
    (hinj : Function.Injective fun p ↦ lam p s) (hLh : ∀ k, (L k s).IsHermitian) (n : ℕ) :
    ∑ ij ∈ Finset.antidiagonal (n + 1),
        (nfGram lam L ij.1 s * nfΓh lam L ij.2 s - star (nfΓh lam L ij.2 s) * nfGram lam L ij.1 s) =
      -(I • ∑ ij ∈ Finset.antidiagonal n,
        (star (derivWithin (nfX lam L ij.1) (Icc 0 1) s) * nfXh lam L ij.2 s +
          star (nfXh lam L ij.1 s) * derivWithin (nfX lam L ij.2) (Icc 0 1) s)) := by
  have h := congrArg (PowerSeries.coeff (n + 1)) (nf_gram_series L hinj hLh)
  rw [PowerSeries.coeff_succ_X_mul] at h
  simp only [map_sub, PowerSeries.coeff_mul, coeff_starS, nfXs, nfGs,
    nfdXs, PowerSeries.coeff_mk] at h
  have hsw : ∑ x ∈ Finset.antidiagonal (n + 1), star (nfΓh lam L x.2 s) * nfGram lam L x.1 s =
      ∑ x ∈ Finset.antidiagonal (n + 1), star (nfΓh lam L x.1 s) * nfGram lam L x.2 s := by
    rw [← Finset.Nat.sum_antidiagonal_swap]
    simp only [Prod.fst_swap, Prod.snd_swap]
  rw [Finset.sum_sub_distrib, hsw]
  simp only [nfGram]
  rw [h, ← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [star_smul, Complex.star_def, Complex.conj_I, smul_mul_assoc, mul_smul_comm, smul_add, neg_smul]
  abel

/-- The gauge coefficients `X̂_k` have derivative `X_k'` within `[0, 1]`. -/
theorem hasDerivWithinAt_nfXh {lam : Fin d → ℝ → ℝ} {L : ℕ → ℝ → 𝕄}
    (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1)) (hL : ∀ n, ContDiffOn ℝ ∞ (L n) (Icc 0 1))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s) (k : ℕ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (nfXh lam L k) (derivWithin (nfX lam L k) (Icc 0 1) s) (Icc 0 1) s := by
  by_cases hk : k = 0
  · subst hk
    have h0 : nfX lam L 0 = fun _ ↦ 0 := funext (nfX_zero lam L)
    have h1 : nfXh lam L 0 = fun _ ↦ 1 := funext fun t ↦ by simp [nfXh]
    rw [h0, h1, derivWithin_fun_const]
    exact hasDerivWithinAt_const _ _ _
  · have h1 : nfXh lam L k = nfX lam L k := funext fun t ↦ by simp [nfXh, hk]
    rw [h1]
    exact (((contDiffOn_nfRes hlam hL hsep k).2.1.differentiableOn (by simp)) s hs).hasDerivWithinAt

/-- The Gram coefficients have derivative `P_n'` within `[0, 1]`. -/
theorem hasDerivWithinAt_nfGram {lam : Fin d → ℝ → ℝ} {L : ℕ → ℝ → 𝕄}
    (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1)) (hL : ∀ n, ContDiffOn ℝ ∞ (L n) (Icc 0 1))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s) (n : ℕ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (nfGram lam L n)
      (∑ ij ∈ Finset.antidiagonal n,
        (star (derivWithin (nfX lam L ij.1) (Icc 0 1) s) * nfXh lam L ij.2 s +
          star (nfXh lam L ij.1 s) * derivWithin (nfX lam L ij.2) (Icc 0 1) s)) (Icc 0 1) s := by
  have h := HasDerivWithinAt.fun_sum (u := Finset.antidiagonal n)
    (A := fun ij t ↦ star (nfXh lam L ij.1 t) * nfXh lam L ij.2 t) (x := s) (s := Icc 0 1)
    (fun ij _ ↦ ((hasDerivWithinAt_nfXh hlam hL hsep ij.1 hs).star).mul
      (hasDerivWithinAt_nfXh hlam hL hsep ij.2 hs))
  exact h

/-- **The Gram series is diagonal at every order.** For `C^∞` branches `λ_p` with a gap, `C^∞` Hermitian
`L_n`, every Gram coefficient `P_n = Σ_{i+j=n} X̂_i† X̂_j` is diagonal on `[0, 1]`. -/
theorem nfGram_offdiag {lam : Fin d → ℝ → ℝ} {L : ℕ → ℝ → 𝕄}
    (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1)) (hL : ∀ n, ContDiffOn ℝ ∞ (L n) (Icc 0 1))
    (hLh : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (L n s).IsHermitian)
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s) (n : ℕ) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → nfGram lam L n s p q = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hs p q hpq
  cases n with
  | zero => simp [nfGram, nfXh, Ne.symm hpq]
  | succ n =>
    have hinj : Function.Injective fun p ↦ lam p s := fun a b hab ↦
      by_contra fun hne ↦ hsep s hs a b hne hab
    have hc := congrArg (fun M : 𝕄 ↦ M p q) (nfGram_coeff L hinj (fun k ↦ hLh k s hs) n)
    simp only at hc
    -- the derivative of `P_n` vanishes off the diagonal
    have hD := hasDerivWithinAt_nfGram hlam hL hsep n hs
    have hE := (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ p q)).hasFDerivAt.comp_hasDerivWithinAt
      s hD
    simp only [Function.comp_def, LinearMap.coe_toContinuousLinearMap', Matrix.entryLinearMap_apply] at hE
    have hE0 : derivWithin (fun t ↦ nfGram lam L n t p q) (Icc 0 1) s = 0 := by
      rw [derivWithin_congr (f := fun _ ↦ (0 : ℂ)) (fun t ht ↦ ih n (Nat.lt_succ_self n) t ht p q hpq)
        (ih n (Nat.lt_succ_self n) s hs p q hpq), derivWithin_fun_const]
      rfl
    rw [hE.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)] at hE0
    have hsp := sum_antidiagonal_succ_split (fun i j ↦
        (nfGram lam L i s * nfΓh lam L j s - star (nfΓh lam L j s) * nfGram lam L i s) p q) n
    simp only at hsp
    rw [Matrix.neg_apply, Matrix.smul_apply, hE0, smul_zero, neg_zero, Matrix.sum_apply, hsp] at hc
    have hz : ∀ i < n + 1, ∀ j,
        (nfGram lam L i s * nfΓh lam L j s - star (nfΓh lam L j s) * nfGram lam L i s) p q = 0 := by
      intro i hi j
      rw [Matrix.sub_apply, nfΓh, mul_diagonal, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul,
        ih i hi s hs p q hpq]
      simp
    rw [Finset.sum_eq_zero (fun k hk ↦ hz _ (by rw [Finset.mem_Ico] at hk; omega) _),
      hz 0 (Nat.succ_pos n) _, add_zero, add_zero] at hc
    rw [Matrix.sub_apply, nfΓh, mul_diagonal, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul] at hc
    simp only [nfγ, ↓reduceIte, Pi.star_apply, Complex.star_def, Complex.conj_ofReal] at hc
    have hne : ((lam q s : ℝ) : ℂ) - ((lam p s : ℝ) : ℂ) ≠ 0 := by
      rw [sub_ne_zero]
      exact fun h ↦ hsep s hs p q hpq (Complex.ofReal_injective h).symm
    have : nfGram lam L (n + 1) s p q * (((lam q s : ℝ) : ℂ) - ((lam p s : ℝ) : ℂ)) = 0 := by
      rw [mul_sub]; rw [mul_comm (((lam p s : ℝ) : ℂ))] at hc; exact hc
    exact (mul_eq_zero.mp this).resolve_right hne

/-- The Gram coefficients are diagonal matrices. -/
theorem nfGram_eq_diagonal {lam : Fin d → ℝ → ℝ} {L : ℕ → ℝ → 𝕄}
    (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1)) (hL : ∀ n, ContDiffOn ℝ ∞ (L n) (Icc 0 1))
    (hLh : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (L n s).IsHermitian)
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s) (n : ℕ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    nfGram lam L n s = diagonal (fun p ↦ nfGram lam L n s p p) := by
  ext p q
  by_cases hpq : p = q
  · subst hpq; simp
  · rw [diagonal_apply_ne _ hpq, nfGram_offdiag hlam hL hLh hsep n s hs p q hpq]

/-- The Gram coefficients are Hermitian. -/
theorem nfGram_isHermitian (lam : Fin d → ℝ → ℝ) (L : ℕ → ℝ → 𝕄) (n : ℕ) (s : ℝ) :
    star (nfGram lam L n s) = nfGram lam L n s := by
  rw [nfGram, star_sum, ← Finset.Nat.sum_antidiagonal_swap (M := 𝕄)]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  simp only [Prod.fst_swap, Prod.snd_swap, StarMul.star_mul, star_star]

/-- **The diagonal of the Gram identity** (the imaginary parts of the normal form):
`Σ_{i+j=n+1} (P_i)_pp (γ_{j,p} − γ̄_{j,p}) = −i (P_n')_pp`. Since `P₀ = 1`, this determines `Im γ_{n+1,p}`
from lower orders: `Im γ = −(ε/2)(log P_pp)'` as series. -/
theorem nfGram_diag_coeff {lam : Fin d → ℝ → ℝ} (L : ℕ → ℝ → 𝕄) {s : ℝ}
    (hinj : Function.Injective fun p ↦ lam p s) (hLh : ∀ k, (L k s).IsHermitian) (n : ℕ) (p : Fin d) :
    ∑ ij ∈ Finset.antidiagonal (n + 1),
        nfGram lam L ij.1 s p p * (nfγ lam L ij.2 s p - star (nfγ lam L ij.2 s p)) =
      -(I * ∑ ij ∈ Finset.antidiagonal n,
        (star (derivWithin (nfX lam L ij.1) (Icc 0 1) s) * nfXh lam L ij.2 s +
          star (nfXh lam L ij.1 s) * derivWithin (nfX lam L ij.2) (Icc 0 1) s) p p) := by
  have hc := congrArg (fun M : 𝕄 ↦ M p p) (nfGram_coeff L hinj hLh n)
  simp only [Matrix.sum_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] at hc
  rw [← hc]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [Matrix.sub_apply, nfΓh, mul_diagonal, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul,
    Pi.star_apply]
  ring

end RoundedClocksExt
