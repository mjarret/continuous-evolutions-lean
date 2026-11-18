/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDriftFormal
public import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Formal series in `ε` with `τ`-dependent matrix coefficients (F3, step 2)

The formal solution of normalform.tex, "Step (i) without logarithms", item 2, is a product of formal power series in
`ε` whose coefficients are matrix-valued functions of the cell time `τ`. This file provides the calculus:
`SerHasDeriv A A' τ` says every coefficient of `A t` has derivative the corresponding coefficient of `A'` at `τ`;
it obeys the Leibniz rule (`SerHasDeriv.mul`). The two explicit factors:

* `wSer z τ = W(ετ)`, coefficients `diag((τ z_p)^k / k!)`, with `∂_τ W(ετ) = ε Z W(ετ)` (`serHasDeriv_wSer`);
* constant-in-`ε` factors `C (f τ)` (`SerHasDeriv.C`).
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real Matrix PowerSeries
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- Coefficientwise `τ`-derivative of a formal series with matrix coefficients. -/
def SerHasDeriv (A : ℝ → PowerSeries 𝕄) (A' : PowerSeries 𝕄) (τ : ℝ) : Prop :=
  ∀ q, HasDerivAt (fun t ↦ coeff q (A t)) (coeff q A') τ

theorem SerHasDeriv.mul {A B : ℝ → PowerSeries 𝕄} {A' B' : PowerSeries 𝕄} {τ : ℝ}
    (hA : SerHasDeriv A A' τ) (hB : SerHasDeriv B B' τ) :
    SerHasDeriv (fun t ↦ A t * B t) (A' * B τ + A τ * B') τ := by
  intro q
  simp only [coeff_mul, map_add]
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun (x : ℕ × ℕ) _ ↦ (hA x.1).mul (hB x.2)

theorem SerHasDeriv.add {A B : ℝ → PowerSeries 𝕄} {A' B' : PowerSeries 𝕄} {τ : ℝ}
    (hA : SerHasDeriv A A' τ) (hB : SerHasDeriv B B' τ) :
    SerHasDeriv (fun t ↦ A t + B t) (A' + B') τ := fun q ↦ by
  simpa only [map_add] using (hA q).add (hB q)

theorem SerHasDeriv.const (A : PowerSeries 𝕄) (τ : ℝ) : SerHasDeriv (fun _ ↦ A) 0 τ := fun q ↦ by
  simpa only [map_zero] using hasDerivAt_const τ (coeff q A)

theorem SerHasDeriv.C {f : ℝ → 𝕄} {f' : 𝕄} {τ : ℝ} (hf : HasDerivAt f f' τ) :
    SerHasDeriv (fun t ↦ PowerSeries.C (f t)) (PowerSeries.C f') τ := fun q ↦ by
  simp only [coeff_C]
  split_ifs
  · exact hf
  · exact hasDerivAt_const τ 0

theorem SerHasDeriv.congr_deriv {A : ℝ → PowerSeries 𝕄} {A' B' : PowerSeries 𝕄} {τ : ℝ}
    (hA : SerHasDeriv A A' τ) (h : A' = B') : SerHasDeriv A B' τ := h ▸ hA

/-- `W(ετ)` for `W(t) = diag(e^{t z_p})`: coefficients `diag((τ z_p)^k / k!)`. -/
def wSer (z : Fin d → ℂ) (τ : ℝ) : PowerSeries 𝕄 :=
  mk fun k ↦ diagonal fun p ↦ ((τ : ℂ) * z p) ^ k / (k.factorial : ℂ)

/-- `∂_τ W(ετ) = ε Z W(ετ)`, `Z = diag z`. -/
theorem serHasDeriv_wSer (z : Fin d → ℂ) (τ : ℝ) :
    SerHasDeriv (wSer z) (X * PowerSeries.C (diagonal z) * wSer z τ) τ := by
  intro q
  simp only [wSer, coeff_mk]
  have hs : ∀ p, HasDerivAt (fun t : ℝ ↦ ((t : ℂ) * z p) ^ q / (q.factorial : ℂ))
      ((q : ℂ) * ((τ : ℂ) * z p) ^ (q - 1) * z p / (q.factorial : ℂ)) τ := fun p ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * z p) (1 * z p) τ :=
      (hasDerivAt_id τ).ofReal_comp.mul_const (z p)
    have h2 := (h1.pow q).div_const (q.factorial : ℂ)
    refine h2.congr_deriv ?_
    ring
  refine (hasDerivAt_diagonal hs).congr_deriv ?_
  rw [mul_assoc]
  cases q with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul, coeff_C_mul, coeff_mk, diagonal_mul_diagonal]
    congr 1
    funext p
    rw [Nat.factorial_succ, Nat.add_sub_cancel]
    push_cast
    field_simp

/-- Antidiagonal sums with a vanishing zeroth left factor, in the indexing of the Dyson recursion. -/
theorem antidiag_shift (a b : ℕ → 𝕄) (ha : a 0 = 0) (q : ℕ) :
    ∑ x ∈ Finset.antidiagonal q, a x.1 * b x.2 = ∑ m ∈ Finset.range q, a (m + 1) * b (q - 1 - m) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ a i * b j), Finset.sum_range_succ', ha,
    Matrix.zero_mul, add_zero]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  congr 2
  omega

/-- The formal scalar factor `σ(τ) = exp(−i(τ + 1/2) Σ_{n≥1} εⁿ Θ_n)` as the Dyson series of the constant
generators `Θ_n` (`Θ₀` unused). -/
def sSer (Θ : PowerSeries 𝕄) (τ : ℝ) : PowerSeries 𝕄 := mk fun c ↦ dysonG (fun n _ ↦ coeff n Θ) c τ

theorem serHasDeriv_sSer {Θ : PowerSeries 𝕄} (hΘ0 : coeff 0 Θ = 0) (τ : ℝ) :
    SerHasDeriv (sSer Θ) ((-I) • (Θ * sSer Θ τ)) τ := by
  intro q
  simp only [sSer, coeff_mk]
  refine (hasDerivAt_dysonG (fun _ ↦ continuous_const) q τ).congr_deriv ?_
  rw [coeff_smul, coeff_mul]
  simp only [dysonDerivG, coeff_mk]
  congr 1
  exact (antidiag_shift (fun n ↦ coeff n Θ) (fun j ↦ dysonG (fun n _ ↦ coeff n Θ) j τ) hΘ0 q).symm

theorem hasDerivAt_evol_neg' (G : 𝕄) (τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ evol G (-t)) (I • (evol G (-τ) * G)) τ := by
  simpa [← (commute_self_evol G (-τ)).eq, smul_mul_assoc] using
    (hasDerivAt_evol G (-τ)).scomp τ (hasDerivAt_neg τ)

theorem evol_mul_evol_neg (G : 𝕄) (τ : ℝ) : evol G τ * evol G (-τ) = 1 := by
  rw [← evol_add, add_neg_cancel, evol_zero]

/-- **The formal solution of the cell ODE (normalform.tex, step (i), item 2).** Let `B` be formal eigenvectors,
`(G − ε C(iZ)) B = B (D + Θ)` (`Θ₀ = 0`, every `Θ_n` commuting with `D`), and let the generator series satisfy the
rotating identity `(H₀ + v(τ)) W(ετ) = W(ετ) G` (`v₀ = 0`). Then
`F(τ) = e^{iτH₀} W(ετ) B e^{−i(τ+1/2)D} σ(τ)` solves `∂_τ F = −i g(τ) F`, `g(τ) = e^{iτH₀} v(τ) e^{−iτH₀}`. -/
theorem serHasDeriv_cellSolution {H₀ Dm : 𝕄} {z : Fin d → ℂ} {B Θ Gs : PowerSeries 𝕄} {v : ℝ → PowerSeries 𝕄}
    (hΘ0 : coeff 0 Θ = 0) (hΘD : ∀ n, Commute (coeff n Θ) Dm)
    (heig : (Gs - X * PowerSeries.C (I • diagonal z)) * B = B * (PowerSeries.C Dm + Θ))
    (hrot : ∀ τ, (PowerSeries.C H₀ + v τ) * wSer z τ = wSer z τ * Gs) (τ : ℝ) :
    SerHasDeriv (fun t ↦ PowerSeries.C (evol H₀ (-t)) * wSer z t * B * PowerSeries.C (evol Dm (t + 1 / 2)) * sSer Θ t)
      ((-I) • (PowerSeries.C (evol H₀ (-τ)) * v τ * PowerSeries.C (evol H₀ τ) *
        (PowerSeries.C (evol H₀ (-τ)) * wSer z τ * B * PowerSeries.C (evol Dm (τ + 1 / 2)) * sSer Θ τ))) τ := by
  have he := SerHasDeriv.C (hasDerivAt_evol_neg' H₀ τ)
  have hE := SerHasDeriv.C ((hasDerivAt_evol Dm (τ + 1 / 2)).comp_add_const τ (1 / 2))
  have h := ((((he.mul (serHasDeriv_wSer z τ)).mul (SerHasDeriv.const B τ)).mul hE).mul (serHasDeriv_sSer hΘ0 τ))
  refine h.congr_deriv ?_
  -- commutation facts
  have hc : ∀ n t, Commute (coeff n Θ) (evol Dm t) := fun n t ↦ by
    unfold evol
    exact (((hΘD n).smul_right (-I)).smul_right t).exp_right
  have hEΘ : PowerSeries.C (evol Dm (τ + 1 / 2)) * Θ = Θ * PowerSeries.C (evol Dm (τ + 1 / 2)) := by
    refine PowerSeries.ext fun n ↦ ?_
    rw [coeff_C_mul, coeff_mul_C]
    exact (hc n _).eq.symm
  have hCs : ∀ (a : ℂ) (x : 𝕄), PowerSeries.C (a • x) = a • PowerSeries.C x := fun a x ↦ by
    refine PowerSeries.ext fun n ↦ ?_
    rw [coeff_smul, coeff_C, coeff_C]
    split_ifs <;> simp
  have hwZ : ∀ Y, wSer z τ * (PowerSeries.C (diagonal z) * Y) = PowerSeries.C (diagonal z) * (wSer z τ * Y) := by
    intro Y
    rw [← mul_assoc, ← mul_assoc]
    congr 1
    refine PowerSeries.ext fun n ↦ ?_
    rw [coeff_mul_C, coeff_C_mul, wSer, coeff_mk, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext p; ring
  have hwX : ∀ Y, wSer z τ * (X * Y) = X * (wSer z τ * Y) := fun Y ↦ by
    rw [← mul_assoc, ← mul_assoc, (commute_X _).eq]
  have hinv : ∀ Y, PowerSeries.C (evol H₀ τ) * (PowerSeries.C (evol H₀ (-τ)) * Y) = Y := fun Y ↦ by
    rw [← mul_assoc, ← map_mul, evol_mul_evol_neg, map_one, one_mul]
  have heig' : ∀ Y, B * (PowerSeries.C Dm * Y) =
      Gs * (B * Y) - I • (X * (PowerSeries.C (diagonal z) * (B * Y))) - B * (Θ * Y) := fun Y ↦ by
    have := congrArg (· * Y) heig
    simp only [sub_mul, mul_add, add_mul, mul_assoc, hCs, smul_mul_assoc, mul_smul_comm] at this
    rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq, ← this]; abel
  have hrot' : ∀ Y, wSer z τ * (Gs * Y) = PowerSeries.C H₀ * (wSer z τ * Y) + v τ * (wSer z τ * Y) := fun Y ↦ by
    rw [← mul_assoc, ← hrot τ]; simp only [add_mul, mul_assoc]
  have hEΘ' : ∀ Y, PowerSeries.C (evol Dm (τ + 1 / 2)) * (Θ * Y) = Θ * (PowerSeries.C (evol Dm (τ + 1 / 2)) * Y) :=
    fun Y ↦ by rw [← mul_assoc, hEΘ, mul_assoc]
  simp only [map_mul, hCs, mul_zero, add_zero, add_mul, smul_mul_assoc, mul_smul_comm, mul_assoc,
    hEΘ', hinv]
  rw [heig']
  simp only [mul_sub, mul_smul_comm, hrot', hwX, hwZ, smul_sub, smul_add, smul_smul, mul_add]
  rw [show (-I * I : ℂ) = 1 by rw [neg_mul, I_mul_I, neg_neg], one_smul]
  module


/-- The interaction-picture generator coefficients `g_m(τ) = e^{iτH₀} v_m(τ) e^{−iτH₀}` are the coefficients of
`C(e^{iτH₀}) v(τ) C(e^{−iτH₀})`. -/
theorem coeff_conj_series (H₀ : 𝕄) (v : PowerSeries 𝕄) (τ : ℝ) (m : ℕ) :
    coeff m (PowerSeries.C (evol H₀ (-τ)) * v * PowerSeries.C (evol H₀ τ)) = conjH H₀ (coeff m v) τ := by
  rw [coeff_mul_C, coeff_C_mul, conjH]

/-- **The cell condition in series form.** Under the hypotheses of `serHasDeriv_cellSolution`, if the generator
coefficients `g_m(τ) = e^{iτH₀} v_m(τ) e^{−iτH₀}` are continuous and all cell coefficients vanish
(`U_j(1/2) = 0`, `j ≥ 1`, `U = dysonG g`), the formal solution takes the same value at both ends of the cell:
`F(1/2) = F(−1/2)`. -/
theorem cellSolution_half {H₀ Dm : 𝕄} {z : Fin d → ℂ} {B Θ Gs : PowerSeries 𝕄} {v : ℝ → PowerSeries 𝕄}
    (hΘ0 : coeff 0 Θ = 0) (hΘD : ∀ n, Commute (coeff n Θ) Dm)
    (heig : (Gs - X * PowerSeries.C (I • diagonal z)) * B = B * (PowerSeries.C Dm + Θ))
    (hrot : ∀ τ, (PowerSeries.C H₀ + v τ) * wSer z τ = wSer z τ * Gs)
    (hv0 : ∀ τ, coeff 0 (v τ) = 0)
    (hg : ∀ m, Continuous fun τ ↦ conjH H₀ (coeff m (v τ)) τ)
    (hcell : ∀ j, 1 ≤ j → dysonG (fun m τ ↦ conjH H₀ (coeff m (v τ)) τ) j (1 / 2) = 0) :
    PowerSeries.C (evol H₀ (-(1 / 2))) * wSer z (1 / 2) * B * PowerSeries.C (evol Dm (1 / 2 + 1 / 2)) *
        sSer Θ (1 / 2) =
      PowerSeries.C (evol H₀ (-(-1 / 2))) * wSer z (-1 / 2) * B * PowerSeries.C (evol Dm (-1 / 2 + 1 / 2)) *
        sSer Θ (-1 / 2) := by
  set g : ℕ → ℝ → 𝕄 := fun m τ ↦ conjH H₀ (coeff m (v τ)) τ with hgdef
  set F : ℕ → ℝ → 𝕄 := fun q τ ↦ coeff q (PowerSeries.C (evol H₀ (-τ)) * wSer z τ * B *
    PowerSeries.C (evol Dm (τ + 1 / 2)) * sSer Θ τ) with hFdef
  have hF : ∀ q τ, HasDerivAt (F q) ((-I) • ∑ m ∈ Finset.range q, g (m + 1) τ * F (q - 1 - m) τ) τ := by
    intro q τ
    refine (serHasDeriv_cellSolution hΘ0 hΘD heig hrot τ q).congr_deriv ?_
    rw [coeff_smul, coeff_mul]
    congr 1
    refine (antidiag_shift (fun m ↦ g m τ) (fun j ↦ F j τ) ?_ q).symm ▸ ?_
    · simp only [hgdef, hv0, conjH, Matrix.mul_zero, Matrix.zero_mul]
    · simp only [hgdef, hFdef, coeff_conj_series]
  have hD := coeffODE_eq_dyson (g := g) hg hF
  refine PowerSeries.ext fun q ↦ ?_
  have h := hD q (1 / 2)
  rw [Finset.sum_eq_single q (fun k hk hkq ↦ by
      rw [Finset.mem_range] at hk
      rw [hcell (q - k) (by omega), Matrix.zero_mul]) (by simp), Nat.sub_self, dysonG_zero,
    Matrix.one_mul] at h
  exact h

/-! ## The rotating identity -/

/-- The scalar exponential series `e^{cε}`. -/
def eSer (c : ℂ) : PowerSeries ℂ := mk fun n ↦ c ^ n / (n.factorial : ℂ)

theorem eSer_eq_rescale (c : ℂ) : eSer c = PowerSeries.rescale c (PowerSeries.exp ℂ) := by
  refine PowerSeries.ext fun n ↦ ?_
  simp [eSer, coeff_rescale, coeff_exp, div_eq_mul_inv]

theorem eSer_mul_eSer (a b : ℂ) : eSer a * eSer b = eSer (a + b) := by
  rw [eSer_eq_rescale, eSer_eq_rescale, eSer_eq_rescale, exp_mul_exp_eq_exp_add]

/-- The generator series of a rotating family: coefficient `i ≥ 1` is
`Σ_{l≤i} τ^{i−l}/(i−l)! ρ_{i−l}(G_l)`, `ρ_j(G)_{pq} = G_{pq}(z_p − z_q)^j` (Taylor coefficients of
`W(ετ) G_ε W(ετ)⋆ − G_0`). -/
def rotGen (z : Fin d → ℂ) (Gs : ℕ → 𝕄) (τ : ℝ) : PowerSeries 𝕄 :=
  mk fun i ↦ if i = 0 then 0 else ∑ l ∈ Finset.range (i + 1),
    (((τ ^ (i - l) / (i - l).factorial : ℝ) : ℂ)) • Matrix.of fun p q ↦ Gs l p q * (z p - z q) ^ (i - l)

/-- **The rotating identity.** `(G₀ + v(τ)) W(ετ) = W(ετ) G_ε` for the generator series of a rotating family. -/
theorem rotGen_identity (z : Fin d → ℂ) (Gs : ℕ → 𝕄) (τ : ℝ) :
    (PowerSeries.C (Gs 0) + rotGen z Gs τ) * wSer z τ = wSer z τ * mk Gs := by
  refine PowerSeries.ext fun m ↦ ?_
  ext p q
  -- the full generator coefficient, including `i = 0`
  have hfull : ∀ i, coeff i (PowerSeries.C (Gs 0) + rotGen z Gs τ) p q =
      ∑ l ∈ Finset.range (i + 1), Gs l p q * (((τ : ℂ) * (z p - z q)) ^ (i - l) / ((i - l).factorial : ℂ)) := by
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [rotGen, coeff_C]
    · simp only [map_add, coeff_C, if_neg hi.ne', rotGen, coeff_mk, zero_add, Matrix.sum_apply,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      push_cast
      rw [mul_pow]
      ring
  -- scalar series in `ε` for the entry `(p, q)`
  set gS : PowerSeries ℂ := mk fun l ↦ Gs l p q
  have hL : coeff m ((PowerSeries.C (Gs 0) + rotGen z Gs τ) * wSer z τ) p q =
      coeff m (gS * eSer ((τ : ℂ) * (z p - z q)) * eSer ((τ : ℂ) * z q)) := by
    rw [coeff_mul, coeff_mul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [wSer, coeff_mk, mul_diagonal, hfull, coeff_mul x.1 gS,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun (l j : ℕ) ↦ coeff l gS * coeff j (eSer ((τ : ℂ) * (z p - z q))))]
    simp only [gS, eSer, coeff_mk, Finset.sum_mul]
  have hR : coeff m (wSer z τ * mk Gs) p q = coeff m (eSer ((τ : ℂ) * z p) * gS) := by
    rw [coeff_mul, coeff_mul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [wSer, coeff_mk, diagonal_mul, coeff_mk]
    simp only [gS, eSer, coeff_mk]
  rw [hL, hR, mul_assoc, eSer_mul_eSer, mul_comm]
  congr 3
  ring

end RoundedClocksExt
