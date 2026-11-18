/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDriftAdjoint

/-!
# Driver 8, (F1): walk sums (normalform.tex, Section "Drift numbers at every order: explicit form")

Fix eigenvalues `lam : Fin d → ℝ` and frame matrices `h : ℕ → 𝕄` (`h k = A⋆H^{(k)}A`). For a weight word
`α = [α₁, …, αⱼ]` and a kernel `f : List ℝ → ℂ` (read on the list of eigenvalues met along the walk),

  `walkE lam h α f p q = Σ_{w₀ = p, …, wⱼ = q} f [λ_{w₀}, …, λ_{wⱼ}] (h α₁)_{w₀w₁} ⋯ (h αⱼ)_{w_{j−1}wⱼ}`

(defined by recursion on `α`). The algebraic part of Lemma `lem:walkcalc`:

* `walkE_congr`: only walk lists (`IsWalkList`) are read.
* `walkE_mul`: products concatenate walks (`α ++ β`, kernel `f(take) · g(drop)`).
* `homSolve_walkE`: the homological solve divides the kernel by `x_first − x_last` (Lean's `x/0 = 0` handles `p = q`).
* `pinch_walkE`: the diagonal part keeps the closed walks (simple spectrum).
* `walkE_single`: `h k` is the one-step walk sum.
* `WalkSum lam h n M`: `M` is a finite sum of walk terms of weight `n`; closed under `+`, scalars, products (weights
  add), `homSolve` and the pinching (`WalkSum.add`, `.smul`, `.mul`, `.homSolve`, `.pinch`, `.single`).
* `nfDrift_two_eq_walk`: Theorem `thm:explicit` at `n = 2` in walk form, `ω_p^{(2)} = −∫₀¹ walkE [1,1] ϖ₂ p p`,
  `ϖ₂ [x₀, x₁, x₂] = 𝒩(x₀ − x₁)/(x₀ − x₁)`.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The walk sum of one weight word `α` and kernel `f`, entry `(p, q)`. -/
def walkE (lam : Fin d → ℝ) (h : ℕ → 𝕄) : List ℕ → (List ℝ → ℂ) → Fin d → Fin d → ℂ
  | [], f, p, q => if p = q then f [lam p] else 0
  | k :: α, f, p, q => ∑ r, h k p r * walkE lam h α (fun xs ↦ f (lam p :: xs)) r q

/-- `xs` is the list of eigenvalues along a walk of length `n` from `p` to `q`. -/
def IsWalkList (lam : Fin d → ℝ) (p q : Fin d) (n : ℕ) (xs : List ℝ) : Prop :=
  ∃ w : List (Fin d), xs = w.map lam ∧ w.head? = some p ∧ w.getLast? = some q ∧ w.length = n + 1

theorem walkE_congr (lam : Fin d → ℝ) (h : ℕ → 𝕄) (α : List ℕ) :
    ∀ (F G : List ℝ → ℂ) (p q : Fin d), (∀ xs, IsWalkList lam p q α.length xs → F xs = G xs) →
      walkE lam h α F p q = walkE lam h α G p q := by
  induction α with
  | nil =>
    intro F G p q hFG
    simp only [walkE]
    split_ifs with hpq
    · subst hpq; exact hFG _ ⟨[p], rfl, rfl, rfl, rfl⟩
    · rfl
  | cons k α ih =>
    intro F G p q hFG
    simp only [walkE]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    refine ih _ _ r q fun xs ⟨w, hxs, hh, hl, hn⟩ ↦ hFG _ ⟨p :: w, by simp [hxs], rfl, ?_, by simp [hn]⟩
    cases w with
    | nil => simp at hn
    | cons a w => simpa [List.getLast?_cons_cons] using hl

theorem walkE_smul (lam : Fin d → ℝ) (h : ℕ → 𝕄) (α : List ℕ) :
    ∀ (c : ℂ) (f : List ℝ → ℂ) (p q : Fin d), walkE lam h α (fun xs ↦ c * f xs) p q = c * walkE lam h α f p q := by
  induction α with
  | nil => intro c f p q; simp only [walkE]; split_ifs <;> simp
  | cons k α ih =>
    intro c f p q
    simp only [walkE, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [ih]; ring

theorem walkE_add (lam : Fin d → ℝ) (h : ℕ → 𝕄) (α : List ℕ) :
    ∀ (f g : List ℝ → ℂ) (p q : Fin d),
      walkE lam h α (fun xs ↦ f xs + g xs) p q = walkE lam h α f p q + walkE lam h α g p q := by
  induction α with
  | nil => intro f g p q; simp only [walkE]; split_ifs <;> simp
  | cons k α ih =>
    intro f g p q
    simp only [walkE, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [ih]; ring

theorem IsWalkList.head {lam : Fin d → ℝ} {p q : Fin d} {n : ℕ} {xs : List ℝ} (hx : IsWalkList lam p q n xs) :
    xs.headD 0 = lam p := by
  obtain ⟨w, rfl, hh, -, -⟩ := hx
  cases w with
  | nil => simp at hh
  | cons a w => simp at hh; simp [hh]

theorem IsWalkList.last {lam : Fin d → ℝ} {p q : Fin d} {n : ℕ} {xs : List ℝ} (hx : IsWalkList lam p q n xs) :
    xs.getLastD 0 = lam q := by
  obtain ⟨w, rfl, -, hl, -⟩ := hx
  rw [List.getLastD_eq_getLast?, List.getLast?_map, hl]
  rfl

/-- A kernel factor depending only on the endpoints comes out. -/
theorem walkE_endpoints (lam : Fin d → ℝ) (h : ℕ → 𝕄) (α : List ℕ) (φ : ℝ → ℝ → ℂ) (f : List ℝ → ℂ) (p q : Fin d) :
    walkE lam h α (fun xs ↦ φ (xs.headD 0) (xs.getLastD 0) * f xs) p q = φ (lam p) (lam q) * walkE lam h α f p q := by
  rw [← walkE_smul]
  exact walkE_congr lam h α _ _ p q fun xs hx ↦ by rw [hx.head, hx.last]

/-- **Products concatenate walks.** -/
theorem walkE_mul (lam : Fin d → ℝ) (h : ℕ → 𝕄) (α β : List ℕ) :
    ∀ (f g : List ℝ → ℂ) (p q : Fin d), ∑ r, walkE lam h α f p r * walkE lam h β g r q =
      walkE lam h (α ++ β) (fun xs ↦ f (xs.take (α.length + 1)) * g (xs.drop α.length)) p q := by
  induction α with
  | nil =>
    intro f g p q
    simp only [walkE, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, List.nil_append,
      List.length_nil, zero_add, List.drop_zero]
    rw [← walkE_smul]
    refine walkE_congr lam h β _ _ p q fun xs hx ↦ ?_
    obtain ⟨w, rfl, hh, -, -⟩ := hx
    cases w with
    | nil => simp at hh
    | cons a w => simp at hh; simp [hh]
  | cons k α ih =>
    intro f g p q
    simp only [walkE, List.cons_append, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [ih]
    rfl

/-- The matrix of a walk sum. -/
def walkM (lam : Fin d → ℝ) (h : ℕ → 𝕄) (α : List ℕ) (f : List ℝ → ℂ) : 𝕄 := Matrix.of (walkE lam h α f)

theorem walkM_mul (lam : Fin d → ℝ) (h : ℕ → 𝕄) (α β : List ℕ) (f g : List ℝ → ℂ) :
    walkM lam h α f * walkM lam h β g =
      walkM lam h (α ++ β) (fun xs ↦ f (xs.take (α.length + 1)) * g (xs.drop α.length)) := by
  ext p q
  simp only [walkM, Matrix.mul_apply, Matrix.of_apply, walkE_mul]

/-- **The homological solve divides the kernel by `x_first − x_last`.** -/
theorem homSolve_walkM (lam : Fin d → ℝ) (h : ℕ → 𝕄) (α : List ℕ) (f : List ℝ → ℂ) :
    homSolve lam (walkM lam h α f) =
      walkM lam h α (fun xs ↦ -f xs / ((xs.headD 0 - xs.getLastD 0 : ℝ) : ℂ)) := by
  ext p q
  have he := walkE_endpoints lam h α (fun x y ↦ -1 / ((x - y : ℝ) : ℂ)) f p q
  simp only [homSolve, walkM, Matrix.of_apply] at he ⊢
  rw [show (fun xs : List ℝ ↦ -f xs / ((xs.headD 0 - xs.getLastD 0 : ℝ) : ℂ)) =
    fun xs ↦ -1 / ((xs.headD 0 - xs.getLastD 0 : ℝ) : ℂ) * f xs by funext xs; ring, he]
  split_ifs with hpq
  · subst hpq; simp
  · ring

/-- **The pinching keeps the closed walks** (simple spectrum). -/
theorem pinch_walkM {lam : Fin d → ℝ} (hlam : Function.Injective lam) (h : ℕ → 𝕄) (α : List ℕ) (f : List ℝ → ℂ) :
    diagonal (fun p ↦ walkM lam h α f p p) =
      walkM lam h α (fun xs ↦ (if xs.headD 0 = xs.getLastD 0 then 1 else 0) * f xs) := by
  ext p q
  have he := walkE_endpoints lam h α (fun x y ↦ if x = y then 1 else 0) f p q
  simp only [walkM, Matrix.of_apply, diagonal_apply] at he ⊢
  rw [he]
  by_cases hpq : p = q
  · subst hpq; simp
  · simp [hpq, hlam.ne hpq]

/-- `h k` is the one-step walk sum. -/
theorem walkM_single (lam : Fin d → ℝ) (h : ℕ → 𝕄) (k : ℕ) : walkM lam h [k] (fun _ ↦ 1) = h k := by
  ext p q
  simp [walkM, walkE]

/-- `diag(f(λ_p))` is the empty walk sum. -/
theorem walkM_nil (lam : Fin d → ℝ) (h : ℕ → 𝕄) (f : ℝ → ℂ) :
    walkM lam h [] (fun xs ↦ f (xs.headD 0)) = diagonal (fun p ↦ f (lam p)) := by
  ext p q
  simp only [walkM, walkE, Matrix.of_apply, diagonal_apply]
  split_ifs with hpq
  · subst hpq; rfl
  · rfl

/-- **Walk sums of weight `n`**: finite sums of walk terms whose weight words sum to `n`. -/
def WalkSum (lam : Fin d → ℝ) (h : ℕ → 𝕄) (n : ℕ) (M : 𝕄) : Prop :=
  ∃ l : List (List ℕ × (List ℝ → ℂ)), (∀ t ∈ l, t.1.sum = n) ∧ M = (l.map fun t ↦ walkM lam h t.1 t.2).sum

namespace WalkSum

variable {lam : Fin d → ℝ} {h : ℕ → Matrix (Fin d) (Fin d) ℂ}

theorem zero (n : ℕ) : WalkSum lam h n 0 := ⟨[], by simp, by simp⟩

theorem single (k : ℕ) : WalkSum lam h k (h k) :=
  ⟨[([k], fun _ ↦ 1)], by simp, by simp [walkM_single]⟩

theorem diag (f : ℝ → ℂ) : WalkSum lam h 0 (diagonal (fun p ↦ f (lam p))) :=
  ⟨[([], fun xs ↦ f (xs.headD 0))], by simp, by rw [List.map_singleton, List.sum_singleton, walkM_nil]⟩

theorem add {n : ℕ} {M N : 𝕄} (hM : WalkSum lam h n M) (hN : WalkSum lam h n N) : WalkSum lam h n (M + N) := by
  obtain ⟨l, hl, rfl⟩ := hM
  obtain ⟨l', hl', rfl⟩ := hN
  exact ⟨l ++ l', fun t ht ↦ (List.mem_append.mp ht).elim (hl t) (hl' t), by simp⟩

theorem walkM_smul' (c : ℂ) (α : List ℕ) (f : List ℝ → ℂ) :
    c • walkM lam h α f = walkM lam h α (fun xs ↦ c * f xs) := by
  ext p q
  simp [walkM, walkE_smul]

theorem smul {n : ℕ} {M : 𝕄} (c : ℂ) (hM : WalkSum lam h n M) : WalkSum lam h n (c • M) := by
  obtain ⟨l, hl, rfl⟩ := hM
  refine ⟨l.map fun t ↦ (t.1, fun xs ↦ c * t.2 xs), fun t ht ↦ ?_, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht; exact hl u hu
  · rw [List.smul_sum, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun t _ ↦ ?_
    simp [walkM_smul']

theorem neg {n : ℕ} {M : 𝕄} (hM : WalkSum lam h n M) : WalkSum lam h n (-M) := by
  simpa using hM.smul (-1)

theorem sub {n : ℕ} {M N : 𝕄} (hM : WalkSum lam h n M) (hN : WalkSum lam h n N) : WalkSum lam h n (M - N) := by
  simpa [sub_eq_add_neg] using hM.add hN.neg

theorem sum {n : ℕ} {ι : Type*} (s : Finset ι) {M : ι → 𝕄} (hM : ∀ i ∈ s, WalkSum lam h n (M i)) :
    WalkSum lam h n (∑ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hM a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hM i (Finset.mem_insert_of_mem hi))

theorem mul_term {n : ℕ} {M : 𝕄} (hM : WalkSum lam h n M) (β : List ℕ) (g : List ℝ → ℂ) :
    WalkSum lam h (n + β.sum) (M * walkM lam h β g) := by
  obtain ⟨l, hl, rfl⟩ := hM
  refine ⟨l.map fun t ↦ (t.1 ++ β, fun xs ↦ t.2 (xs.take (t.1.length + 1)) * g (xs.drop t.1.length)),
    fun t ht ↦ ?_, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht; simp [hl u hu]
  · clear hl
    induction l with
    | nil => simp
    | cons t l ih =>
      rw [List.map_cons, List.sum_cons, Matrix.add_mul, ih, List.map_cons, List.map_cons, List.sum_cons, walkM_mul]

/-- **Products: weights add.** -/
theorem mul {n m : ℕ} {M N : 𝕄} (hM : WalkSum lam h n M) (hN : WalkSum lam h m N) :
    WalkSum lam h (n + m) (M * N) := by
  obtain ⟨l', hl', rfl⟩ := hN
  induction l' with
  | nil => simpa using zero (n + m)
  | cons t l' ih =>
    rw [List.map_cons, List.sum_cons, Matrix.mul_add]
    refine add ?_ (ih fun u hu ↦ hl' u (List.mem_cons_of_mem _ hu))
    have := hM.mul_term t.1 t.2
    rwa [hl' t List.mem_cons_self] at this

theorem homSolve {n : ℕ} {M : 𝕄} (hM : WalkSum lam h n M) : WalkSum lam h n (RoundedClocksExt.homSolve lam M) := by
  obtain ⟨l, hl, rfl⟩ := hM
  have hlin : ∀ (l : List (List ℕ × (List ℝ → ℂ))),
      RoundedClocksExt.homSolve lam ((l.map fun t ↦ walkM lam h t.1 t.2).sum) =
        ((l.map fun t ↦ (t.1, fun xs ↦ -t.2 xs / ((xs.headD 0 - xs.getLastD 0 : ℝ) : ℂ))).map
          fun t ↦ walkM lam h t.1 t.2).sum := by
    intro l
    induction l with
    | nil => ext p q; simp [RoundedClocksExt.homSolve]
    | cons t l ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.map_cons, List.sum_cons, ← ih, ← homSolve_walkM]
      ext p q
      simp only [RoundedClocksExt.homSolve, Matrix.of_apply, Matrix.add_apply]
      split_ifs <;> ring
  refine ⟨_, fun t ht ↦ ?_, hlin l⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht; exact hl u hu

theorem pinch {n : ℕ} {M : 𝕄} (hlam : Function.Injective lam) (hM : WalkSum lam h n M) :
    WalkSum lam h n (diagonal (fun p ↦ M p p)) := by
  obtain ⟨l, hl, rfl⟩ := hM
  induction l with
  | nil => simpa using zero n
  | cons t l ih =>
    rw [List.map_cons, List.sum_cons]
    have hsplit : diagonal (fun p ↦ (walkM lam h t.1 t.2 + (l.map fun t ↦ walkM lam h t.1 t.2).sum) p p) =
        diagonal (fun p ↦ walkM lam h t.1 t.2 p p) + diagonal (fun p ↦ (l.map fun t ↦ walkM lam h t.1 t.2).sum p p) := by
      ext p q; simp [diagonal_apply]; split_ifs <;> simp
    rw [hsplit, pinch_walkM hlam]
    refine add ⟨[(t.1, fun xs ↦ (if xs.headD 0 = xs.getLastD 0 then 1 else 0) * t.2 xs)],
      by simp [hl t List.mem_cons_self], by rw [List.map_singleton, List.sum_singleton]⟩
      (ih fun u hu ↦ hl u (List.mem_cons_of_mem _ hu))

end WalkSum

/-- The order-2 drift kernel `ϖ₂ [x₀, x₁, x₂] = 𝒩(x₀ − x₁)/(x₀ − x₁)` (`0` on the diagonal). -/
def driftKernel2 (xs : List ℝ) : ℂ :=
  ((driftKernelN (xs.headD 0 - (xs.drop 1).headD 0) / (xs.headD 0 - (xs.drop 1).headD 0) : ℝ) : ℂ)

theorem walkE_two_diag (lam : Fin d → ℝ) (h : ℕ → 𝕄) (p : Fin d) :
    walkE lam h [1, 1] driftKernel2 p p = ∑ q, (if q = p then 0 else
      h 1 p q * h 1 q p * ((driftKernelN (lam p - lam q) / (lam p - lam q) : ℝ) : ℂ)) := by
  simp only [walkE, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  split_ifs with hq
  · subst hq; simp [driftKernel2]
  · simp [driftKernel2]; ring

/-- **(F1) at `n = 2`, walk form.** Under the hypotheses of `nfDrift_two_eq`, with `h₁ = A⋆H'A`:
`ω_p^{(2)} = −∫₀¹ walkE λ h [1,1] ϖ₂ p p`, the closed-walk sum `Σ_q ϖ₂(λ_p, λ_q, λ_p) (h₁)_pq (h₁)_qp`. -/
theorem nfDrift_two_eq_walk {H A : ℝ → 𝕄} {lam : Fin d → ℝ → ℝ}
    (hHs : ContDiffOn ℝ ∞ H (Icc 0 1)) (hAs : ContDiffOn ℝ ∞ A (Icc 0 1))
    (hlam : ∀ p, ContDiffOn ℝ ∞ (lam p) (Icc 0 1))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s)))
    (hflat0 : derivWithin H (Icc 0 1) 0 = 0) (hflat1 : derivWithin H (Icc 0 1) 1 = 0) (p : Fin d) :
    nfDrift lam A (PhiOn (Icc 0 1) H) p 2 = -∫ s in (0 : ℝ)..1,
      walkE (fun q ↦ lam q s) (fun k ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) [1, 1]
        driftKernel2 p p := by
  rw [nfDrift_two_eq hHs hAs hlam hsep hAu hAu' hHA hunit hflat0 hflat1 p]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [walkE_two_diag, iteratedDerivWithin_one]


/-! ### The frame derivatives (Lemma `lem:walkcalc` (iii), first half) -/

/-- **Derivative of a framed family.** `(A⋆XA)' = A⋆X'A + (A⋆XA) a − a (A⋆XA)`, `a = A⋆A'`, for a unitary frame. -/
theorem hasDerivWithinAt_frame_conj {A X : ℝ → 𝕄} {X' : 𝕄} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ A (Icc 0 1) t)
    (hAu : ∀ t ∈ Icc (0 : ℝ) 1, star (A t) * A t = 1) (hAu' : ∀ t ∈ Icc (0 : ℝ) 1, A t * star (A t) = 1)
    (hX : HasDerivWithinAt X X' (Icc 0 1) s) :
    HasDerivWithinAt (fun t ↦ star (A t) * X t * A t)
      (star (A s) * X' * A s + (star (A s) * X s * A s) * (star (A s) * derivWithin A (Icc 0 1) s) -
        (star (A s) * derivWithin A (Icc 0 1) s) * (star (A s) * X s * A s)) (Icc 0 1) s := by
  have hW := (hA s hs).hasDerivWithinAt
  refine ((hW.star.mul hX).mul hW).congr_deriv ?_
  set a := star (A s) * derivWithin A (Icc 0 1) s
  have hK : star a = -a := star_mul_deriv_skew hA hAu hs
  have e1 : star (derivWithin A (Icc 0 1) s) = -(a * star (A s)) := by
    calc star (derivWithin A (Icc 0 1) s) = star (derivWithin A (Icc 0 1) s) * (A s * star (A s)) := by
          rw [hAu' s hs, Matrix.mul_one]
      _ = star a * star (A s) := by simp only [a, StarMul.star_mul, star_star, Matrix.mul_assoc]
      _ = -(a * star (A s)) := by rw [hK, Matrix.neg_mul]
  have e2 : star (A s) * X s * derivWithin A (Icc 0 1) s = star (A s) * X s * A s * a := by
    simp only [a, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (A s) (star (A s)), hAu' s hs, Matrix.one_mul]
  rw [e1, Matrix.add_mul]
  simp only [Pi.mul_apply]
  rw [e2]
  simp only [Matrix.neg_mul, Matrix.mul_assoc]
  abel

/-- **The frame derivative is a one-step walk sum** (parallel gauge, simple spectrum):
`A⋆A' = walkM λ h [1] (1/(x_last − x_first))`, `h 1 = A⋆H'A`. -/
theorem frameDeriv_eq_walkM {H A : ℝ → 𝕄} {lam : Fin d → ℝ → ℝ}
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ H (Icc 0 1) s)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ A (Icc 0 1) s)
    (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, (star (A s) * derivWithin A (Icc 0 1) s) p p = 0)
    (h : ℕ → 𝕄) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hh : h 1 = star (A s) * derivWithin H (Icc 0 1) s * A s) :
    star (A s) * derivWithin A (Icc 0 1) s =
      walkM (fun p ↦ lam p s) h [1] (fun xs ↦ -1 / ((xs.headD 0 - xs.getLastD 0 : ℝ) : ℂ)) := by
  have hE := frame_deriv_eq_homSolve hH hA hAu hAu' hHA hsep h0 hs
  rw [hE, ← Matrix.mul_assoc, hAu s hs, Matrix.one_mul, ← hh, ← walkM_single (fun p ↦ lam p s) h 1,
    homSolve_walkM]

/-- **Weights of the frame derivatives.** In the parallel gauge, `A⋆A' ∈ 𝒲₁`, and for every `k`,
`(A⋆H^{(k)}A)' = A⋆H^{(k+1)}A + [A⋆H^{(k)}A, A⋆A'] ∈ 𝒲_{k+1}` (as a value: the derivative and its walk form). -/
theorem frameH_deriv_walkSum {H A : ℝ → 𝕄} {lam : Fin d → ℝ → ℝ}
    (hHs : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ A (Icc 0 1) s)
    (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, (star (A s) * derivWithin A (Icc 0 1) s) p p = 0)
    (k : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ M : 𝕄, HasDerivWithinAt (fun t ↦ star (A t) * iteratedDerivWithin k H (Icc 0 1) t * A t) M (Icc 0 1) s ∧
      WalkSum (fun p ↦ lam p s) (fun k ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) (k + 1) M := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  set h : ℕ → 𝕄 := fun k ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s
  have hHd : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ H (Icc 0 1) t :=
    fun t ht ↦ hHs.differentiableOn (by simp) t ht
  have hk : HasDerivWithinAt (iteratedDerivWithin k H (Icc 0 1)) (iteratedDerivWithin (k + 1) H (Icc 0 1) s)
      (Icc 0 1) s := by
    have hc : ContDiffOn ℝ ∞ (iteratedDerivWithin k H (Icc 0 1)) (Icc 0 1) := contDiffOn_iteratedDerivWithin hD hHs k
    have hdk := (hc.differentiableOn (by simp) s hs).hasDerivWithinAt
    rwa [← iteratedDerivWithin_succ] at hdk
  refine ⟨_, hasDerivWithinAt_frame_conj hs hA hAu hAu' hk, ?_⟩
  have ha : star (A s) * derivWithin A (Icc 0 1) s =
      walkM (fun p ↦ lam p s) h [1] (fun xs ↦ -1 / ((xs.headD 0 - xs.getLastD 0 : ℝ) : ℂ)) :=
    frameDeriv_eq_walkM hHd hA hAu hAu' hHA hsep h0 h hs (by simp [h, iteratedDerivWithin_one])
  have haW : WalkSum (fun p ↦ lam p s) h 1 (star (A s) * derivWithin A (Icc 0 1) s) :=
    ⟨[([1], _)], by simp, by rw [ha, List.map_singleton, List.sum_singleton]⟩
  have hkW : WalkSum (fun p ↦ lam p s) h k (h k) := WalkSum.single k
  exact ((WalkSum.single (k + 1)).add (hkW.mul haW)).sub (by simpa [add_comm] using haW.mul hkW)

end RoundedClocksExt
