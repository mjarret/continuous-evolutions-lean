/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersWalk

/-!
# Driver 8, (F1): derivatives of walk sums (Lemma `lem:walkcalc` (iii))

Accumulator form `walkA acc α f p q` of the walk sums (`walkE α f = walkA [] α f`, `walkE_eq_walkA`): the kernel is
read once, at the end, on the eigenvalues of the whole vertex list `acc ++ [p, …, q]`.

For a family `t ↦ (λ(t), h(t))` with `λ_v' = (h₁)_vv`, `h_k' = h_{k+1} + h_k a − a h_k` and a kernel `f` with
"partial derivatives" `Df i` along walks (`KerDeriv`):

* `hasDerivWithinAt_walkA`: `walkA acc α f` has the derivative `walkDA … + Σ_{i<|acc|} (h₁)_{acc_i acc_i} walkA acc α (Df i)`;
* `walkDA_eq_sum`: in the parallel gauge (`a = walkM [1] (−1/(x_first − x_last))`) and under simple spectrum,
  `walkDA` is the explicit sum of walk terms `walkTerms` (loop insertions, `h_{k+1}`, and the two commutator
  insertions), each of weight `|α| + 1` (`walkTerms_weight`);
* `hasDerivWithinAt_walkE`: the derivative of a walk term is the walk sum `Σ_{t ∈ walkTerms 0 α f} walkE t`.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- Walk sums with an accumulator of visited vertices; the kernel is read on the whole vertex list. -/
def walkA (lam : Fin d → ℝ) (h : ℕ → 𝕄) : List (Fin d) → List ℕ → (List ℝ → ℂ) → Fin d → Fin d → ℂ
  | acc, [], f, p, q => if p = q then f ((acc ++ [p]).map lam) else 0
  | acc, k :: α, f, p, q => ∑ r, h k p r * walkA lam h (acc ++ [p]) α f r q

theorem walkA_eq_walkE (lam : Fin d → ℝ) (h : ℕ → 𝕄) (α : List ℕ) :
    ∀ (acc : List (Fin d)) (f : List ℝ → ℂ) (p q : Fin d),
      walkA lam h acc α f p q = walkE lam h α (fun xs ↦ f (acc.map lam ++ xs)) p q := by
  induction α with
  | nil => intro acc f p q; simp [walkA, walkE]
  | cons k α ih =>
    intro acc f p q
    simp only [walkA, walkE]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [ih]
    simp [List.map_append, List.append_assoc]

theorem walkE_eq_walkA (lam : Fin d → ℝ) (h : ℕ → 𝕄) (α : List ℕ) (f : List ℝ → ℂ) (p q : Fin d) :
    walkE lam h α f p q = walkA lam h [] α f p q := by
  rw [walkA_eq_walkE]; rfl

/-- **Kernel congruence across accumulators.** -/
theorem walkA_congr (lam : Fin d → ℝ) (h : ℕ → 𝕄) (α : List ℕ) :
    ∀ (acc₁ acc₂ : List (Fin d)) (g₁ g₂ : List ℝ → ℂ) (c : ℂ) (x q : Fin d),
      (∀ rest, g₁ ((acc₁ ++ [x]).map lam ++ rest) = c * g₂ ((acc₂ ++ [x]).map lam ++ rest)) →
      walkA lam h acc₁ α g₁ x q = c * walkA lam h acc₂ α g₂ x q := by
  induction α with
  | nil =>
    intro acc₁ acc₂ g₁ g₂ c x q hg
    simp only [walkA]
    split_ifs
    · simpa using hg []
    · simp
  | cons k α ih =>
    intro acc₁ acc₂ g₁ g₂ c x q hg
    simp only [walkA, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [ih (acc₁ ++ [x]) (acc₂ ++ [x]) g₁ g₂ c r q fun rest ↦ by simpa [List.append_assoc] using hg (lam r :: rest)]
    ring

theorem walkA_smul (lam : Fin d → ℝ) (h : ℕ → 𝕄) (α : List ℕ) (acc : List (Fin d)) (c : ℂ) (f : List ℝ → ℂ)
    (p q : Fin d) : walkA lam h acc α (fun L ↦ c * f L) p q = c * walkA lam h acc α f p q :=
  walkA_congr lam h α acc acc _ f c p q fun _ ↦ rfl

theorem walkA_neg (lam : Fin d → ℝ) (h : ℕ → 𝕄) (α : List ℕ) (acc : List (Fin d)) (f : List ℝ → ℂ)
    (p q : Fin d) : walkA lam h acc α (fun L ↦ -f L) p q = -walkA lam h acc α f p q := by
  have := walkA_smul lam h α acc (-1) f p q
  simpa using this

/-! ### Kernels of the inserted steps (absolute positions `n₀ = |acc|`) -/

/-- Loop at position `n₀`: the duplicate vertex is erased and the two values must agree. -/
def loopK (n₀ : ℕ) (g : List ℝ → ℂ) (L : List ℝ) : ℂ :=
  (if L[n₀]? = L[n₀ + 1]? then 1 else 0) * g (L.eraseIdx (n₀ + 1))

/-- A two-point factor `φ(L_i, L_j)`, `0` off range. -/
def pairK (i j : ℕ) (φ : ℝ → ℝ → ℂ) (L : List ℝ) : ℂ :=
  (L[i]?.bind fun x ↦ L[j]?.map fun y ↦ φ x y).getD 0

/-- Insertion of `a` after a step: `p → u → r` with `u` at `n₀ + 1`, factor `−1/(x_u − x_r)`. -/
def aRightK (n₀ : ℕ) (f : List ℝ → ℂ) (L : List ℝ) : ℂ :=
  pairK (n₀ + 1) (n₀ + 2) (fun x y ↦ -1 / ((x - y : ℝ) : ℂ)) L * f (L.eraseIdx (n₀ + 1))

/-- Insertion of `a` before a step: `p → u → r` with `p` at `n₀`, `u` at `n₀ + 1`, factor `−1/(x_p − x_u)`. -/
def aLeftK (n₀ : ℕ) (f : List ℝ → ℂ) (L : List ℝ) : ℂ :=
  pairK n₀ (n₀ + 1) (fun x y ↦ -1 / ((x - y : ℝ) : ℂ)) L * f (L.eraseIdx (n₀ + 1))

theorem getElem?_acc (lam : Fin d → ℝ) (acc : List (Fin d)) (i : ℕ) (rest : List ℝ) :
    (acc.map lam ++ rest)[acc.length + i]? = rest[i]? := by
  rw [List.getElem?_append_right (by simp)]
  simp

theorem getElem?_acc_zero (lam : Fin d → ℝ) (acc : List (Fin d)) (rest : List ℝ) :
    (acc.map lam ++ rest)[acc.length]? = rest[0]? := by
  simpa using getElem?_acc lam acc 0 rest

theorem getD_acc (lam : Fin d → ℝ) (acc : List (Fin d)) (i : ℕ) (rest : List ℝ) :
    (acc.map lam ++ rest).getD (acc.length + i) 0 = rest.getD i 0 := by
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp

theorem getD_acc_zero (lam : Fin d → ℝ) (acc : List (Fin d)) (rest : List ℝ) :
    (acc.map lam ++ rest).getD acc.length 0 = rest.getD 0 0 := by
  simpa using getD_acc lam acc 0 rest

theorem eraseIdx_acc (lam : Fin d → ℝ) (acc : List (Fin d)) (i : ℕ) (rest : List ℝ) :
    (acc.map lam ++ rest).eraseIdx (acc.length + i) = acc.map lam ++ rest.eraseIdx i := by
  rw [List.eraseIdx_append_of_length_le (by simp)]
  simp

/-- **Loop insertion.** `walkA acc (1 :: β) (loopK |acc| g) p q = (h₁)_pp · walkA acc β g p q` (simple spectrum). -/
theorem walkA_loop {lam : Fin d → ℝ} (hlam : Function.Injective lam) (h : ℕ → 𝕄) (β : List ℕ)
    (acc : List (Fin d)) (g : List ℝ → ℂ) (p q : Fin d) :
    walkA lam h acc (1 :: β) (loopK acc.length g) p q = h 1 p p * walkA lam h acc β g p q := by
  simp only [walkA]
  rw [Finset.sum_eq_single p]
  · congr 1
    rw [walkA_congr lam h β (acc ++ [p]) acc _ g 1 p q fun rest ↦ ?_, one_mul]
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append,
      loopK, one_mul]
    rw [getElem?_acc_zero lam acc, getElem?_acc lam acc 1, eraseIdx_acc lam acc 1]
    simp
  · intro r _ hr
    rw [walkA_congr lam h β _ acc _ g 0 r q fun rest ↦ ?_]
    · ring
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append,
      loopK]
    rw [getElem?_acc_zero lam acc, getElem?_acc lam acc 1]
    simp [hlam.ne (Ne.symm hr)]
  · simp

/-! ### The derivative -/

/-- `Df` are partial derivatives of `f` along walk curves: `d/dt f(λ(t)∘L) = Σ_i Df i (λ∘L) (h₁)_{L_i L_i}`. -/
def KerDeriv (lamF : Fin d → ℝ → ℝ) (hF : ℕ → ℝ → 𝕄) (f : List ℝ → ℂ) (Df : ℕ → List ℝ → ℂ) (s : ℝ) : Prop :=
  ∀ (L : List (Fin d)) (v : Fin d), HasDerivWithinAt (fun t ↦ f (L.map (lamF · t)))
    (∑ i ∈ Finset.range L.length, Df i (L.map (lamF · s)) * hF 1 s (L.getD i v) (L.getD i v)) (Icc 0 1) s

/-- The derivative of `walkA` without the accumulator terms (current-vertex loops, `h_k'` and recursion). -/
def walkDA (lam : Fin d → ℝ) (h : ℕ → 𝕄) (a : 𝕄) (f : List ℝ → ℂ) (Df : ℕ → List ℝ → ℂ) :
    List (Fin d) → List ℕ → Fin d → Fin d → ℂ
  | acc, [], p, q => if p = q then h 1 p p * Df acc.length ((acc ++ [p]).map lam) else 0
  | acc, k :: α, p, q => h 1 p p * walkA lam h acc (k :: α) (Df acc.length) p q +
      ∑ r, ((h (k + 1) + h k * a - a * h k) p r * walkA lam h (acc ++ [p]) α f r q +
        h k p r * walkDA lam h a f Df (acc ++ [p]) α r q)

theorem hasDerivWithinAt_entry {M : ℝ → 𝕄} {M' : 𝕄} {s : ℝ} (hM : HasDerivWithinAt M M' (Icc 0 1) s) (p q : Fin d) :
    HasDerivWithinAt (fun t ↦ M t p q) (M' p q) (Icc 0 1) s := by
  have := ((UnitaryProducts.entryCLM p q).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt s hM
  simpa [UnitaryProducts.entryCLM] using this

theorem sum_mul_range_succ {ι : Type*} [Fintype ι] (c : ι → ℂ) (g : ℕ → ι → ℂ) (n : ℕ) :
    ∑ x, c x * ∑ i ∈ Finset.range (n + 1), g i x = ∑ x, c x * g n x + ∑ i ∈ Finset.range n, ∑ x, c x * g i x := by
  simp only [Finset.sum_range_succ, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

/-- **The derivative of a walk sum.** -/
theorem hasDerivWithinAt_walkA {lamF : Fin d → ℝ → ℝ} {hF : ℕ → ℝ → 𝕄} {a : 𝕄} {s : ℝ}
    (hh : ∀ k, HasDerivWithinAt (hF k) (hF (k + 1) s + hF k s * a - a * hF k s) (Icc 0 1) s)
    {f : List ℝ → ℂ} {Df : ℕ → List ℝ → ℂ} (hf : KerDeriv lamF hF f Df s) (α : List ℕ) :
    ∀ (acc : List (Fin d)) (p q : Fin d),
      HasDerivWithinAt (fun t ↦ walkA (lamF · t) (hF · t) acc α f p q)
        (walkDA (lamF · s) (hF · s) a f Df acc α p q +
          ∑ i ∈ Finset.range acc.length, hF 1 s (acc.getD i p) (acc.getD i p) *
            walkA (lamF · s) (hF · s) acc α (Df i) p q) (Icc 0 1) s := by
  induction α with
  | nil =>
    intro acc p q
    simp only [walkA, walkDA]
    by_cases hpq : p = q
    · subst hpq
      simp only [if_true]
      refine (hf (acc ++ [p]) p).congr_deriv ?_
      rw [List.length_append, List.length_singleton, Finset.sum_range_succ, add_comm]
      congr 1
      · rw [List.getD_append_right _ _ _ _ le_rfl]; simp [mul_comm]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [List.getD_append _ _ _ _ (Finset.mem_range.mp hi)]
        ring
    · simp only [hpq, if_false, mul_zero, Finset.sum_const_zero, add_zero]
      exact hasDerivWithinAt_const _ _ _
  | cons k α ih =>
    intro acc p q
    simp only [walkA, walkDA]
    have hs := HasDerivWithinAt.fun_sum (u := Finset.univ) fun r _ ↦
      (hasDerivWithinAt_entry (hh k) p r).mul (ih (acc ++ [p]) r q)
    refine hs.congr_deriv ?_
    have hW : ∀ i ∈ Finset.range acc.length, ∀ x : Fin d, (acc ++ [p]).getD i x = acc.getD i p := by
      intro i hi x
      have hi' := Finset.mem_range.mp hi
      rw [List.getD_append _ _ _ _ hi', List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hi']
    have hWn : ∀ x : Fin d, (acc ++ [p]).getD acc.length x = p := fun x ↦ by
      rw [List.getD_append_right _ _ _ _ le_rfl]; simp
    simp only [Matrix.add_apply, Matrix.sub_apply, mul_add, Finset.sum_add_distrib, List.length_append,
      List.length_singleton, sum_mul_range_succ, hWn]
    rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun x _ ↦ by rw [hW i hi x]]
    simp only [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun x _ ↦ mul_left_comm (hF k s p x) (hF 1 s p p) _]
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦
      mul_left_comm (hF k s p x) (hF 1 s (acc.getD i p) (acc.getD i p)) _]
    ring

/-! ### The derivative as a walk sum -/

/-- The walk terms of the derivative of `walkA acc α f` (`n₀ = |acc|`). -/
def walkTerms (f : List ℝ → ℂ) (Df : ℕ → List ℝ → ℂ) : ℕ → List ℕ → List (List ℕ × (List ℝ → ℂ))
  | n₀, [] => [([1], loopK n₀ (Df n₀))]
  | n₀, k :: α => (1 :: k :: α, loopK n₀ (Df n₀)) :: ((k + 1) :: α, f) :: (k :: 1 :: α, aRightK n₀ f) ::
      (1 :: k :: α, fun L ↦ -aLeftK n₀ f L) :: (walkTerms f Df (n₀ + 1) α).map fun t ↦ (k :: t.1, t.2)

theorem walkTerms_weight (f : List ℝ → ℂ) (Df : ℕ → List ℝ → ℂ) (α : List ℕ) :
    ∀ n₀, ∀ t ∈ walkTerms f Df n₀ α, t.1.sum = α.sum + 1 := by
  induction α with
  | nil => intro n₀ t ht; simp [walkTerms] at ht; subst ht; simp
  | cons k α ih =>
    intro n₀ t ht
    simp only [walkTerms, List.mem_cons, List.mem_map] at ht
    rcases ht with rfl | rfl | rfl | rfl | ⟨u, hu, rfl⟩
    · simp; ring
    · simp; ring
    · simp; ring
    · simp; ring
    · simp [ih _ u hu]; ring

/-- **The derivative is the explicit walk sum** (parallel gauge: `a_{ur} = (h₁)_{ur}·(−1/(λ_u − λ_r))`; simple
spectrum). -/
theorem walkDA_eq_sum {lam : Fin d → ℝ} (hlam : Function.Injective lam) (h : ℕ → 𝕄) {a : 𝕄}
    (ha : ∀ u r, a u r = h 1 u r * (-1 / ((lam u - lam r : ℝ) : ℂ))) (f : List ℝ → ℂ) (Df : ℕ → List ℝ → ℂ)
    (α : List ℕ) : ∀ (acc : List (Fin d)) (p q : Fin d),
      walkDA lam h a f Df acc α p q = ((walkTerms f Df acc.length α).map fun t ↦ walkA lam h acc t.1 t.2 p q).sum := by
  induction α with
  | nil =>
    intro acc p q
    simp only [walkDA, walkTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [walkA_loop hlam]
    simp only [walkA]
    split_ifs <;> simp
  | cons k α ih =>
    intro acc p q
    simp only [walkDA, walkTerms, List.map_cons, List.sum_cons, List.map_map]
    rw [walkA_loop hlam]
    -- the four inserted terms
    have hk1 : ∑ r, h (k + 1) p r * walkA lam h (acc ++ [p]) α f r q = walkA lam h acc ((k + 1) :: α) f p q := by
      simp [walkA]
    have hR : ∑ r, (h k * a) p r * walkA lam h (acc ++ [p]) α f r q =
        walkA lam h acc (k :: 1 :: α) (aRightK acc.length f) p q := by
      simp only [walkA, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [walkA_congr lam h α (acc ++ [p] ++ [u]) (acc ++ [p]) (aRightK acc.length f) f
        (-1 / ((lam u - lam r : ℝ) : ℂ)) r q fun rest ↦ ?_, ha]
      · ring
      simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append,
        aRightK, pairK]
      rw [getElem?_acc lam acc 1, getElem?_acc lam acc 2, eraseIdx_acc lam acc 1]
      simp
    have hL : ∑ r, (a * h k) p r * walkA lam h (acc ++ [p]) α f r q =
        walkA lam h acc (1 :: k :: α) (aLeftK acc.length f) p q := by
      simp only [walkA, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [walkA_congr lam h α (acc ++ [p] ++ [u]) (acc ++ [p]) (aLeftK acc.length f) f
        (-1 / ((lam p - lam u : ℝ) : ℂ)) r q fun rest ↦ ?_, ha]
      · ring
      simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append,
        aLeftK, pairK]
      rw [getElem?_acc_zero lam acc, getElem?_acc lam acc 1, eraseIdx_acc lam acc 1]
      simp
    have hrec : ∑ r, h k p r * walkDA lam h a f Df (acc ++ [p]) α r q =
        ((walkTerms f Df (acc.length + 1) α).map fun t ↦ walkA lam h acc (k :: t.1) t.2 p q).sum := by
      simp only [ih, List.length_append, List.length_singleton]
      generalize walkTerms f Df (acc.length + 1) α = l
      induction l with
      | nil => simp
      | cons t l ihl =>
        simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ihl]
        simp [walkA]
    simp only [Matrix.add_apply, Matrix.sub_apply, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hk1, hR, hL, hrec, walkA_neg]
    have hc : ((fun t : List ℕ × (List ℝ → ℂ) ↦ walkA lam h acc t.1 t.2 p q) ∘ fun t : List ℕ × (List ℝ → ℂ) ↦ (k :: t.1, t.2)) =
        fun t : List ℕ × (List ℝ → ℂ) ↦ walkA lam h acc (k :: t.1) t.2 p q := rfl
    rw [hc]
    ring


/-- **(F1) Lemma `lem:walkcalc` (iii): the derivative of a walk term is an explicit walk sum.** For a family with
`h_k' = h_{k+1} + h_k a − a h_k`, `a` in the parallel gauge (`a_{ur} = (h₁)_{ur}(−1/(λ_u − λ_r))`), simple spectrum at
`s`, and a kernel `f` with partial derivatives `Df` along walks:
`d/ds walkE α f = Σ_{t ∈ walkTerms f Df 0 α} walkE t.1 t.2`, every word of weight `|α| + 1`. -/
theorem hasDerivWithinAt_walkE {lamF : Fin d → ℝ → ℝ} {hF : ℕ → ℝ → 𝕄} {a : 𝕄} {s : ℝ}
    (hlam : Function.Injective (lamF · s))
    (hh : ∀ k, HasDerivWithinAt (hF k) (hF (k + 1) s + hF k s * a - a * hF k s) (Icc 0 1) s)
    (ha : ∀ u r, a u r = hF 1 s u r * (-1 / ((lamF u s - lamF r s : ℝ) : ℂ)))
    {f : List ℝ → ℂ} {Df : ℕ → List ℝ → ℂ} (hf : KerDeriv lamF hF f Df s) (α : List ℕ) (p q : Fin d) :
    HasDerivWithinAt (fun t ↦ walkE (lamF · t) (hF · t) α f p q)
      (((walkTerms f Df 0 α).map fun t ↦ walkE (lamF · s) (hF · s) t.1 t.2 p q).sum) (Icc 0 1) s := by
  simp only [walkE_eq_walkA]
  have hd := hasDerivWithinAt_walkA hh hf α [] p q
  simp only [List.length_nil, Finset.range_zero, Finset.sum_empty, add_zero] at hd
  rwa [walkDA_eq_sum hlam _ ha] at hd

/-- **Matrix form.** The derivative of `walkM α f` is a walk sum of weight `|α| + 1`. -/
theorem hasDerivWithinAt_walkM {lamF : Fin d → ℝ → ℝ} {hF : ℕ → ℝ → 𝕄} {a : 𝕄} {s : ℝ}
    (hlam : Function.Injective (lamF · s))
    (hh : ∀ k, HasDerivWithinAt (hF k) (hF (k + 1) s + hF k s * a - a * hF k s) (Icc 0 1) s)
    (ha : ∀ u r, a u r = hF 1 s u r * (-1 / ((lamF u s - lamF r s : ℝ) : ℂ)))
    {f : List ℝ → ℂ} {Df : ℕ → List ℝ → ℂ} (hf : KerDeriv lamF hF f Df s) (α : List ℕ) :
    ∃ M : 𝕄, HasDerivWithinAt (fun t ↦ walkM (lamF · t) (hF · t) α f) M (Icc 0 1) s ∧
      WalkSum (lamF · s) (hF · s) (α.sum + 1) M := by
  refine ⟨((walkTerms f Df 0 α).map fun t ↦ walkM (lamF · s) (hF · s) t.1 t.2).sum, ?_,
    ⟨_, walkTerms_weight f Df α 0, rfl⟩⟩
  have hent : ∀ p q, (((walkTerms f Df 0 α).map fun t ↦ walkM (lamF · s) (hF · s) t.1 t.2).sum) p q =
      ((walkTerms f Df 0 α).map fun t ↦ walkE (lamF · s) (hF · s) t.1 t.2 p q).sum := by
    intro p q
    generalize walkTerms f Df 0 α = l
    induction l with
    | nil => simp
    | cons t l ih =>
      rw [List.map_cons, List.sum_cons, Matrix.add_apply, ih, List.map_cons, List.sum_cons]
      rfl
  refine hasDerivWithinAt_pi.2 fun p ↦ hasDerivWithinAt_pi.2 fun q ↦ ?_
  rw [hent]
  exact hasDerivWithinAt_walkE hlam hh ha hf α p q


/-- **Matrix form, explicit derivative.** -/
theorem hasDerivWithinAt_walkM_eq {lamF : Fin d → ℝ → ℝ} {hF : ℕ → ℝ → 𝕄} {a : 𝕄} {s : ℝ}
    (hlam : Function.Injective (lamF · s))
    (hh : ∀ k, HasDerivWithinAt (hF k) (hF (k + 1) s + hF k s * a - a * hF k s) (Icc 0 1) s)
    (ha : ∀ u r, a u r = hF 1 s u r * (-1 / ((lamF u s - lamF r s : ℝ) : ℂ)))
    {f : List ℝ → ℂ} {Df : ℕ → List ℝ → ℂ} (hf : KerDeriv lamF hF f Df s) (α : List ℕ) :
    HasDerivWithinAt (fun t ↦ walkM (lamF · t) (hF · t) α f)
      (((walkTerms f Df 0 α).map fun t ↦ walkM (lamF · s) (hF · s) t.1 t.2).sum) (Icc 0 1) s := by
  have hent : ∀ p q, (((walkTerms f Df 0 α).map fun t ↦ walkM (lamF · s) (hF · s) t.1 t.2).sum) p q =
      ((walkTerms f Df 0 α).map fun t ↦ walkE (lamF · s) (hF · s) t.1 t.2 p q).sum := by
    intro p q
    generalize walkTerms f Df 0 α = l
    induction l with
    | nil => simp
    | cons t l ih =>
      rw [List.map_cons, List.sum_cons, Matrix.add_apply, ih, List.map_cons, List.sum_cons]
      rfl
  refine hasDerivWithinAt_pi.2 fun p ↦ hasDerivWithinAt_pi.2 fun q ↦ ?_
  rw [hent]
  exact hasDerivWithinAt_walkE hlam hh ha hf α p q

end RoundedClocksExt
