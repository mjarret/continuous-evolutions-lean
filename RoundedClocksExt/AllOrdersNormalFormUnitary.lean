/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersNormalFormGram
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Item (15a): the polynomial gauge rescaled to a formally unitary gauge

The Gram series `𝒫 = 𝒳†𝒳` of the normal-form gauge is diagonal at every order (`nfGram_offdiag`), with real
diagonal series `r_p = Σ εⁿ (P_n)_pp`, `r_p = 1 + O(ε)`. Let `q_p` be the formal square root of `r_p` with constant
term `1` (`sqrtSeries`, built coefficient by coefficient; real when `r_p` is real) and `Q_p = q_p⁻¹`. Then the
rescaled gauge `𝒳̃ = 𝒳 · diag(Q_p)` is formally unitary: `𝒳̃† 𝒳̃ = 1` (`nf_unitarized`). normalform.tex,
`prop:unitarize` (4).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix Filter

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- Coefficients of the formal square root with constant term `1`:
`q₀ = 1`, `q_{n+1} = (r_{n+1} − Σ_{k=1}^{n} q_k q_{n+1−k}) / 2`. -/
def sqrtCoeff (r : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => (r (n + 1) - ∑ k : Fin (n + 1),
      (if hk : (k : ℕ) = 0 then 0 else sqrtCoeff r k * sqrtCoeff r (n + 1 - k))) / 2
termination_by n => n
decreasing_by all_goals (first | exact k.isLt | omega)

theorem sqrtCoeff_succ (r : ℕ → ℂ) (n : ℕ) :
    sqrtCoeff r (n + 1) =
      (r (n + 1) - ∑ k ∈ Finset.Ico 1 (n + 1), sqrtCoeff r k * sqrtCoeff r (n + 1 - k)) / 2 := by
  rw [sqrtCoeff]
  congr 2
  rw [Finset.sum_fin_eq_sum_range, Finset.range_eq_Ico]
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 1)]
  rw [dif_pos (by omega : 0 < n + 1), dif_pos rfl, zero_add]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  rw [dif_pos (by omega), dif_neg (fun h ↦ by simp only [Fin.val_mk] at h; omega)]

/-- The formal square root with constant term `1`. -/
def sqrtSeries (r : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (sqrtCoeff fun n ↦ PowerSeries.coeff n r)

theorem sqrtSeries_mul_self {r : PowerSeries ℂ} (hr : PowerSeries.constantCoeff r = 1) :
    sqrtSeries r * sqrtSeries r = r := by
  refine PowerSeries.ext fun n ↦ ?_
  cases n with
  | zero =>
    rw [PowerSeries.coeff_mul]
    simp [sqrtSeries, sqrtCoeff, hr]
  | succ n =>
    rw [PowerSeries.coeff_mul]
    have hs := sum_antidiagonal_succ_split
      (fun a b ↦ PowerSeries.coeff a (sqrtSeries r) * PowerSeries.coeff b (sqrtSeries r)) n
    simp only at hs
    rw [hs]
    simp only [sqrtSeries, PowerSeries.coeff_mk]
    have hq0 : sqrtCoeff (fun n ↦ PowerSeries.coeff n r) 0 = 1 := by rw [sqrtCoeff]
    have hsw : ∑ k ∈ Finset.Ico 1 (n + 1),
        sqrtCoeff (fun n ↦ PowerSeries.coeff n r) (n + 1 - k) * sqrtCoeff (fun n ↦ PowerSeries.coeff n r) k =
        ∑ k ∈ Finset.Ico 1 (n + 1),
        sqrtCoeff (fun n ↦ PowerSeries.coeff n r) k * sqrtCoeff (fun n ↦ PowerSeries.coeff n r) (n + 1 - k) :=
      Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hsw, hq0, sqrtCoeff_succ]
    ring

/-- Real series: fixed by coefficientwise conjugation. -/
def IsRealSeries (f : PowerSeries ℂ) : Prop := PowerSeries.map (starRingEnd ℂ) f = f

theorem isRealSeries_iff (f : PowerSeries ℂ) :
    IsRealSeries f ↔ ∀ n, star (PowerSeries.coeff n f) = PowerSeries.coeff n f := by
  constructor
  · intro h n
    have := congrArg (PowerSeries.coeff n) h
    rwa [PowerSeries.coeff_map] at this
  · intro h
    refine PowerSeries.ext fun n ↦ ?_
    rw [PowerSeries.coeff_map]
    exact h n

theorem sqrtSeries_isReal {r : PowerSeries ℂ} (hr : IsRealSeries r) : IsRealSeries (sqrtSeries r) := by
  rw [isRealSeries_iff] at hr ⊢
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  cases n with
  | zero => simp [sqrtSeries, sqrtCoeff]
  | succ n =>
    simp only [sqrtSeries, PowerSeries.coeff_mk] at ih ⊢
    rw [sqrtCoeff_succ, star_div₀, star_sub, star_sum, hr]
    congr 2
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      rw [StarMul.star_mul, ih k (by omega), ih (n + 1 - k) (by omega), mul_comm]
    · simp

theorem isReal_inv {q : PowerSeries ℂ} (hq : IsRealSeries q) (h0 : PowerSeries.constantCoeff q ≠ 0) :
    IsRealSeries q⁻¹ := by
  unfold IsRealSeries at hq ⊢
  have h1 : PowerSeries.map (starRingEnd ℂ) q⁻¹ * q = 1 := by
    have h := congrArg (PowerSeries.map (starRingEnd ℂ)) (PowerSeries.inv_mul_cancel q h0)
    rw [map_mul, map_one, hq] at h
    exact h
  calc PowerSeries.map (starRingEnd ℂ) q⁻¹ = PowerSeries.map (starRingEnd ℂ) q⁻¹ * (q * q⁻¹) := by
        rw [PowerSeries.mul_inv_cancel _ h0, mul_one]
    _ = q⁻¹ := by rw [← mul_assoc, h1, one_mul]

/-- The diagonal matrix series of a family of scalar series. -/
def diagS (f : Fin d → PowerSeries ℂ) : PowerSeries 𝕄 :=
  PowerSeries.mk fun n ↦ diagonal fun p ↦ PowerSeries.coeff n (f p)

theorem diagS_mul (f g : Fin d → PowerSeries ℂ) : diagS f * diagS g = diagS (fun p ↦ f p * g p) := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [diagS, PowerSeries.coeff_mul, PowerSeries.coeff_mk, diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.sum_apply]
  · simp [Matrix.sum_apply, diagonal_apply_ne _ hij]

theorem diagS_one : diagS (fun _ ↦ (1 : PowerSeries ℂ)) = (1 : PowerSeries 𝕄) := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [diagS, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  split_ifs
  · exact diagonal_one
  · exact diagonal_zero

theorem starS_diagS {f : Fin d → PowerSeries ℂ} (hf : ∀ p, IsRealSeries (f p)) : starS (diagS f) = diagS f := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_starS, diagS, PowerSeries.coeff_mk, star_eq_conjTranspose, diagonal_conjTranspose]
  congr 1
  funext p
  exact (isRealSeries_iff _).mp (hf p) n

/-- The diagonal Gram series `r_p = Σ εⁿ (P_n)_pp`. -/
def gramDiag (lam : Fin d → ℝ → ℝ) (L : ℕ → ℝ → 𝕄) (s : ℝ) (p : Fin d) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ nfGram lam L n s p p

/-- The rescaling `Q_p = (√r_p)⁻¹`. -/
def gaugeScale (lam : Fin d → ℝ → ℝ) (L : ℕ → ℝ → 𝕄) (s : ℝ) (p : Fin d) : PowerSeries ℂ :=
  (sqrtSeries (gramDiag lam L s p))⁻¹

theorem gramDiag_isReal (lam : Fin d → ℝ → ℝ) (L : ℕ → ℝ → 𝕄) (s : ℝ) (p : Fin d) :
    IsRealSeries (gramDiag lam L s p) := by
  rw [isRealSeries_iff]
  intro n
  have h := congrFun (congrFun (nfGram_isHermitian lam L n s) p) p
  rw [Matrix.star_apply] at h
  simpa [gramDiag] using h

theorem gramDiag_constantCoeff (lam : Fin d → ℝ → ℝ) (L : ℕ → ℝ → 𝕄) (s : ℝ) (p : Fin d) :
    PowerSeries.constantCoeff (gramDiag lam L s p) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, gramDiag, PowerSeries.coeff_mk]
  simp [nfGram, nfXh]

theorem sqrtSeries_constantCoeff (r : PowerSeries ℂ) : PowerSeries.constantCoeff (sqrtSeries r) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, sqrtSeries, PowerSeries.coeff_mk, sqrtCoeff]

/-- **The rescaled normal-form gauge is formally unitary.** For `C^∞` branches with a gap and `C^∞` Hermitian
`L_n`, at every `s ∈ [0, 1]` the series `𝒳̃ = 𝒳 · diag(Q_p)`, `Q_p = r_p^{-1/2}` real with constant term `1`,
satisfies `𝒳̃† 𝒳̃ = 1`. -/
theorem nf_unitarized {lam : Fin d → ℝ → ℝ} {L : ℕ → ℝ → 𝕄}
    (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1)) (hL : ∀ n, ContDiffOn ℝ ∞ (L n) (Icc 0 1))
    (hLh : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (L n s).IsHermitian)
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∀ p, IsRealSeries (gaugeScale lam L s p) ∧ PowerSeries.constantCoeff (gaugeScale lam L s p) = 1) ∧
      starS (nfXs lam L s * diagS (gaugeScale lam L s)) * (nfXs lam L s * diagS (gaugeScale lam L s)) = 1 := by
  have hq0 : ∀ p, PowerSeries.constantCoeff (sqrtSeries (gramDiag lam L s p)) ≠ 0 := fun p ↦ by
    rw [sqrtSeries_constantCoeff]; exact one_ne_zero
  have hreal : ∀ p, IsRealSeries (gaugeScale lam L s p) := fun p ↦
    isReal_inv (sqrtSeries_isReal (gramDiag_isReal lam L s p)) (hq0 p)
  refine ⟨fun p ↦ ⟨hreal p, ?_⟩, ?_⟩
  · rw [gaugeScale, PowerSeries.constantCoeff_inv, sqrtSeries_constantCoeff, inv_one]
  have hP : starS (nfXs lam L s) * nfXs lam L s = diagS (gramDiag lam L s) := by
    refine PowerSeries.ext fun n ↦ ?_
    rw [coeff_gram, diagS, PowerSeries.coeff_mk, nfGram_eq_diagonal hlam hL hLh hsep n hs]
    simp only [gramDiag, PowerSeries.coeff_mk]
  rw [starS_mul, starS_diagS hreal, mul_assoc, ← mul_assoc (starS (nfXs lam L s)), hP, diagS_mul, diagS_mul]
  rw [← diagS_one]
  congr 1
  funext p
  have hsq := sqrtSeries_mul_self (gramDiag_constantCoeff lam L s p)
  have h := hq0 p
  simp only [gaugeScale]
  set q := sqrtSeries (gramDiag lam L s p)
  rw [← hsq]
  calc q⁻¹ * (q * q * q⁻¹) = (q⁻¹ * q) * (q * q⁻¹) := by ring
    _ = 1 := by rw [PowerSeries.inv_mul_cancel _ h, PowerSeries.mul_inv_cancel _ h, one_mul]

end RoundedClocksExt
