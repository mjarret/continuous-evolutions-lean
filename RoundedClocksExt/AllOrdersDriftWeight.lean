/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersWalk

/-!
# Weight-three walk sums of a reparametrized jet (F3, flat-ended route, step 3)

For a reparametrized family the frame letters up to order three are `h₁ = a C₁`, `h₂ = b C₁ + a² C₂`,
`h₃ = c C₁ + 3ab C₂ + a³ C₃` (`a, b, c = φ', φ'', φ'''`, `jetL`). Every walk sum of weight `≤ 3` is then a weighted
homogeneous polynomial in `(a, b, c)` with weights `(1, 2, 3)` (`walkE_jetL_weight`); in particular a weight-three
walk sum is `K₁ a³ + K₂ ab + K₃ c` with constant `K`s (`walkE_jet_three`).
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators
open Complex Matrix

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- Walk sums read only the letters of the word. -/
theorem walkE_congr_letters (lam : Fin d → ℝ) (h h' : ℕ → 𝕄) (α : List ℕ) (hh : ∀ k ∈ α, h k = h' k) :
    ∀ (f : List ℝ → ℂ) (p q : Fin d), walkE lam h α f p q = walkE lam h' α f p q := by
  induction α with
  | nil => intro f p q; rfl
  | cons k α ih =>
    intro f p q
    simp only [walkE]
    rw [hh k (by simp)]
    simp only [ih (fun j hj ↦ hh j (by simp [hj]))]

/-- The frame letters of a reparametrized jet up to order three (`a, b, c` stand for `φ', φ'', φ'''`). -/
def jetL (C : ℕ → 𝕄) (a b c : ℂ) : ℕ → 𝕄
  | 0 => C 0
  | 1 => a • C 1
  | 2 => b • C 1 + a ^ 2 • C 2
  | 3 => c • C 1 + (3 * a * b) • C 2 + a ^ 3 • C 3
  | _ + 4 => 0

/-- The weighted monomials of weight `n ≤ 3` (weights `1, 2, 3` for `a, b, c`). -/
def wMono : ℕ → (Fin 3 → ℂ) → ℂ → ℂ → ℂ → ℂ
  | 0, K, _, _, _ => K 0
  | 1, K, a, _, _ => K 0 * a
  | 2, K, a, b, _ => K 0 * a ^ 2 + K 1 * b
  | 3, K, a, b, c => K 0 * a ^ 3 + K 1 * (a * b) + K 2 * c
  | _ + 4, _, _, _, _ => 0

/-- `F` is weighted homogeneous of weight `n` (no condition for `n ≥ 4`). -/
def PW (n : ℕ) (F : ℂ → ℂ → ℂ → ℂ) : Prop :=
  4 ≤ n ∨ ∃ K : Fin 3 → ℂ, ∀ a b c, F a b c = wMono n K a b c

/-- Coefficient extraction (the witness used in every closure step). -/
def wExt (F : ℂ → ℂ → ℂ → ℂ) : Fin 3 → ℂ := ![F 1 0 0, F 1 1 0 - F 1 0 0, F 0 0 1]

theorem PW_zero (n : ℕ) : PW n (fun _ _ _ ↦ 0) := by
  rcases n with _ | _ | _ | _ | n
  all_goals first
    | exact Or.inl (by omega)
    | exact Or.inr ⟨0, fun a b c ↦ by simp [wMono]⟩

theorem PW_add {n : ℕ} {F G : ℂ → ℂ → ℂ → ℂ} (hF : PW n F) (hG : PW n G) :
    PW n (fun a b c ↦ F a b c + G a b c) := by
  rcases hF with h | ⟨K, hK⟩
  · exact Or.inl h
  rcases hG with h | ⟨L, hL⟩
  · exact Or.inl h
  refine Or.inr ⟨K + L, fun a b c ↦ ?_⟩
  show F a b c + G a b c = _
  rw [hK, hL]
  rcases n with _ | _ | _ | _ | n <;> simp [wMono] <;> ring

theorem PW_sum {n : ℕ} {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ → ℂ → ℂ) (hF : ∀ i ∈ s, PW n (F i)) :
    PW n (fun a b c ↦ ∑ i ∈ s, F i a b c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PW_zero n
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact PW_add (hF i (by simp)) (ih fun j hj ↦ hF j (by simp [hj]))

theorem PW_mul {i j : ℕ} {F G : ℂ → ℂ → ℂ → ℂ} (hF : PW i F) (hG : PW j G) :
    PW (i + j) (fun a b c ↦ F a b c * G a b c) := by
  rcases hF with h | ⟨K, hK⟩
  · exact Or.inl (by omega)
  rcases hG with h | ⟨L, hL⟩
  · exact Or.inl (by omega)
  rcases i with _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | j
  all_goals first
    | exact Or.inl (by omega)
    | (refine Or.inr ⟨wExt (fun a b c ↦ F a b c * G a b c), fun a b c ↦ ?_⟩
       simp only [wExt, hK, hL, wMono, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
         Matrix.head_cons, Matrix.tail_cons]
       try ring)

theorem PW_letter (C : ℕ → 𝕄) (k : ℕ) (p r : Fin d) : PW k (fun a b c ↦ jetL C a b c k p r) := by
  rcases Nat.lt_or_ge k 4 with hk | hk
  · refine Or.inr ⟨wExt (fun a b c ↦ jetL C a b c k p r), fun a b c ↦ ?_⟩
    interval_cases k <;>
      simp only [wExt, jetL, wMono, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · exact Or.inl hk

/-- **Weight of a walk sum.** A walk sum of the jet letters over a word of weight `n` is weighted homogeneous of
weight `n` in `(φ', φ'', φ''')`. -/
theorem walkE_jetL_weight (lam : Fin d → ℝ) (C : ℕ → 𝕄) (α : List ℕ) :
    ∀ (f : List ℝ → ℂ) (p q : Fin d), PW α.sum (fun a b c ↦ walkE lam (jetL C a b c) α f p q) := by
  induction α with
  | nil =>
    intro f p q
    exact Or.inr ⟨![if p = q then f [lam p] else 0, 0, 0], fun a b c ↦ by simp [walkE, wMono]⟩
  | cons k α ih =>
    intro f p q
    simp only [walkE, List.sum_cons]
    exact PW_sum _ _ fun r _ ↦ PW_mul (PW_letter C k p r) (ih _ r q)

/-- **Weight-three walk sums are `K₁ a³ + K₂ ab + K₃ c`.** -/
theorem walkE_jet_three (lam : Fin d → ℝ) (C : ℕ → 𝕄) (L : List (List ℕ × (List ℝ → ℂ)))
    (hL : ∀ t ∈ L, t.1.sum = 3) (p q : Fin d) :
    ∃ K : Fin 3 → ℂ, ∀ a b c, (L.map fun t ↦ walkE lam (jetL C a b c) t.1 t.2 p q).sum =
      K 0 * a ^ 3 + K 1 * (a * b) + K 2 * c := by
  have h : PW 3 (fun a b c ↦ (L.map fun t ↦ walkE lam (jetL C a b c) t.1 t.2 p q).sum) := by
    induction L with
    | nil => simpa using PW_zero 3
    | cons t L ih =>
      simp only [List.map_cons, List.sum_cons]
      refine PW_add ?_ (ih fun u hu ↦ hL u (by simp [hu]))
      have h3 := walkE_jetL_weight lam C t.1 t.2 p q
      rwa [hL t (by simp)] at h3
  rcases h with h | ⟨K, hK⟩
  · omega
  exact ⟨K, fun a b c ↦ (hK a b c).trans rfl⟩

end RoundedClocksExt
