/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDriftEigen

/-!
# Truncated power-series algebra for the order-3 drift (F3, step 2)

`Agree N f g`: the power series `f, g ∈ ℂ⟦ε⟧` agree below order `N`. It is a congruence for `+`, `−`, `*`.
`det2_agree_zero`: if a `2 × 2` matrix of series has a kernel vector mod `ε^N` whose first component has nonzero
constant term, its determinant vanishes mod `ε^N`. The entry series `ent A i j` of a matrix-coefficient series
satisfy `ent (A * B) = Σ_k ent A i k * ent B k j`.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators
open Complex Matrix PowerSeries

noncomputable section

namespace RoundedClocksExt

/-- `f ≡ g mod ε^N`. -/
def Agree (N : ℕ) (f g : PowerSeries ℂ) : Prop := ∀ n, n < N → coeff n f = coeff n g

theorem Agree.refl (N : ℕ) (f : PowerSeries ℂ) : Agree N f f := fun _ _ ↦ rfl

theorem Agree.symm {N : ℕ} {f g : PowerSeries ℂ} (h : Agree N f g) : Agree N g f := fun n hn ↦ (h n hn).symm

theorem Agree.trans {N : ℕ} {f g k : PowerSeries ℂ} (h : Agree N f g) (h' : Agree N g k) : Agree N f k :=
  fun n hn ↦ (h n hn).trans (h' n hn)

theorem Agree.add {N : ℕ} {f g f' g' : PowerSeries ℂ} (h : Agree N f g) (h' : Agree N f' g') :
    Agree N (f + f') (g + g') := fun n hn ↦ by simp [h n hn, h' n hn]

theorem Agree.sub {N : ℕ} {f g f' g' : PowerSeries ℂ} (h : Agree N f g) (h' : Agree N f' g') :
    Agree N (f - f') (g - g') := fun n hn ↦ by simp [h n hn, h' n hn]

theorem Agree.mul {N : ℕ} {f g f' g' : PowerSeries ℂ} (h : Agree N f g) (h' : Agree N f' g') :
    Agree N (f * f') (g * g') := fun n hn ↦ by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx' := Finset.mem_antidiagonal.mp hx
  rw [h x.1 (by omega), h' x.2 (by omega)]

theorem Agree.mul_left {N : ℕ} {f g : PowerSeries ℂ} (k : PowerSeries ℂ) (h : Agree N f g) :
    Agree N (k * f) (k * g) := (Agree.refl N k).mul h

/-- Cancelling a factor with nonzero constant term mod `ε^N`. -/
theorem agree_zero_of_mul {N : ℕ} {f g : PowerSeries ℂ} (hg : coeff 0 g ≠ 0) (h : Agree N (f * g) 0) :
    Agree N f 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have h1 := h n hn
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i f * coeff j g),
      Finset.sum_range_succ, Finset.sum_eq_zero fun i hi ↦ by
        rw [Finset.mem_range] at hi
        rw [ih i hi (by omega), map_zero, zero_mul], zero_add, Nat.sub_self, map_zero] at h1
    rw [map_zero]
    exact (mul_eq_zero.mp h1).resolve_right hg

/-- **A `2 × 2` kernel vector mod `ε^N` forces the determinant to vanish mod `ε^N`.** -/
theorem det2_agree_zero {N : ℕ} {a₀₀ a₀₁ a₁₀ a₁₁ b₀ b₁ : PowerSeries ℂ} (hb : coeff 0 b₀ ≠ 0)
    (h₀ : Agree N (a₀₀ * b₀ + a₀₁ * b₁) 0) (h₁ : Agree N (a₁₀ * b₀ + a₁₁ * b₁) 0) :
    Agree N (a₀₀ * a₁₁ - a₀₁ * a₁₀) 0 := by
  refine agree_zero_of_mul hb ?_
  have e : (a₀₀ * a₁₁ - a₀₁ * a₁₀) * b₀ = a₁₁ * (a₀₀ * b₀ + a₀₁ * b₁) - a₀₁ * (a₁₀ * b₀ + a₁₁ * b₁) := by ring
  rw [e]
  simpa using (h₀.mul_left a₁₁).sub (h₁.mul_left a₀₁)

variable {d : ℕ}

/-- The `(i, j)` entry series of a matrix-coefficient series. -/
def ent (A : PowerSeries (Matrix (Fin d) (Fin d) ℂ)) (i j : Fin d) : PowerSeries ℂ := mk fun n ↦ coeff n A i j

theorem ent_mul (A B : PowerSeries (Matrix (Fin d) (Fin d) ℂ)) (i j : Fin d) :
    ent (A * B) i j = ∑ k, ent A i k * ent B k j := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [ent, coeff_mk, coeff_mul, Matrix.sum_apply, Matrix.mul_apply, map_sum]
  rw [Finset.sum_comm]

theorem ent_C (M : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) : ent (PowerSeries.C M) i j = PowerSeries.C (M i j) := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [ent, coeff_mk, coeff_C]
  split_ifs <;> simp

theorem ent_wSer (z : Fin d → ℂ) (τ : ℝ) (i j : Fin d) :
    ent (wSer z τ) i j = if i = j then eSer ((τ : ℂ) * z i) else 0 := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [ent, wSer, coeff_mk, diagonal_apply, eSer]
  split_ifs <;> simp

theorem ent_congr {A B : PowerSeries (Matrix (Fin d) (Fin d) ℂ)} (h : A = B) (i j : Fin d) : ent A i j = ent B i j := by
  rw [h]

end RoundedClocksExt
