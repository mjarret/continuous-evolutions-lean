/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersWalkDiff

/-!
# Driver 8, (F1): the normal-form recursion preserves walk families (Theorem `thm:explicit`, normal-form half)

* `KerClass lamF hF 𝒦 D`: a set `𝒦` of kernels containing `1`, closed under scalars, the product, homological,
  pinching, loop and commutator kernels, with partial derivatives `D f i ∈ 𝒦` along the walks of the family
  (`KerDeriv`).
* `WalkFam lamF hF 𝒦 n M`: on `[0, 1]`, `M(s)` is a finite sum of walk terms with **`s`-independent** kernels in `𝒦`
  and words of weight `n`. Closed under `+`, `−`, scalars, finite sums, products (weights add), `homSolve`, the
  pinching and `derivWithin` (weight `+1`, `WalkFam.derivWithin`).
* `nfRes_walkFam`: if every `L n` (`n ≥ 1`) is a walk family of weight `n`, so are `nfRes λ L n` and `nfX λ L n`, for
  every `n`.
* `nfDrift_eq_closedWalk`: hence for every `n`, `ω_p^{(n)} = ∫₀¹ Σ_{t ∈ l} walkE t.1 t.2 p p` — a closed-walk sum with
  universal (`s`-independent) kernels in `𝒦` and words of weight `n` — as soon as the frame corrections `L_n` of
  `Φ` and of `0` are walk families (`frameL_zero_walkFam` does the latter in the parallel gauge).
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The homological kernel. -/
def homK (f : List ℝ → ℂ) (L : List ℝ) : ℂ := -f L / ((L.headD 0 - L.getLastD 0 : ℝ) : ℂ)

/-- The pinching kernel. -/
def pinchK (f : List ℝ → ℂ) (L : List ℝ) : ℂ := (if L.headD 0 = L.getLastD 0 then 1 else 0) * f L

/-- The product kernel of a left word of length `n`. -/
def prodK (n : ℕ) (f g : List ℝ → ℂ) (L : List ℝ) : ℂ := f (L.take (n + 1)) * g (L.drop n)

/-- A class of kernels closed under the operations of the walk calculus, with partial derivatives along walks. -/
structure KerClass (lamF : Fin d → ℝ → ℝ) (hF : ℕ → ℝ → 𝕄) (𝒦 : Set (List ℝ → ℂ))
    (D : (List ℝ → ℂ) → ℕ → List ℝ → ℂ) : Prop where
  one : (fun _ ↦ (1 : ℂ)) ∈ 𝒦
  smul : ∀ c : ℂ, ∀ f ∈ 𝒦, (fun L ↦ c * f L) ∈ 𝒦
  prod : ∀ f ∈ 𝒦, ∀ g ∈ 𝒦, ∀ n, prodK n f g ∈ 𝒦
  hom : ∀ f ∈ 𝒦, homK f ∈ 𝒦
  pinch : ∀ f ∈ 𝒦, pinchK f ∈ 𝒦
  loop : ∀ g ∈ 𝒦, ∀ n, loopK n g ∈ 𝒦
  aR : ∀ f ∈ 𝒦, ∀ n, aRightK n f ∈ 𝒦
  aL : ∀ f ∈ 𝒦, ∀ n, aLeftK n f ∈ 𝒦
  D_mem : ∀ f ∈ 𝒦, ∀ i, D f i ∈ 𝒦
  kd : ∀ f ∈ 𝒦, ∀ s ∈ Icc (0 : ℝ) 1, KerDeriv lamF hF f (D f) s

/-- Walk families of weight `n` with `s`-independent kernels in `𝒦`. -/
def WalkFam (lamF : Fin d → ℝ → ℝ) (hF : ℕ → ℝ → 𝕄) (𝒦 : Set (List ℝ → ℂ)) (n : ℕ) (M : ℝ → 𝕄) : Prop :=
  ∃ l : List (List ℕ × (List ℝ → ℂ)), (∀ t ∈ l, t.1.sum = n ∧ t.2 ∈ 𝒦) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, M s = (l.map fun t ↦ walkM (lamF · s) (hF · s) t.1 t.2).sum

/-! ### Pointwise list identities -/

theorem smul_sum_walkM (lam : Fin d → ℝ) (h : ℕ → 𝕄) (c : ℂ) (l : List (List ℕ × (List ℝ → ℂ))) :
    c • (l.map fun t ↦ walkM lam h t.1 t.2).sum =
      ((l.map fun t ↦ (t.1, fun L ↦ c * t.2 L)).map fun t ↦ walkM lam h t.1 t.2).sum := by
  induction l with
  | nil => simp
  | cons t l ih => rw [List.map_cons, List.sum_cons, smul_add, ih, WalkSum.walkM_smul']; simp

theorem homSolve_sum_walkM (lam : Fin d → ℝ) (h : ℕ → 𝕄) (l : List (List ℕ × (List ℝ → ℂ))) :
    homSolve lam (l.map fun t ↦ walkM lam h t.1 t.2).sum =
      ((l.map fun t ↦ (t.1, homK t.2)).map fun t ↦ walkM lam h t.1 t.2).sum := by
  induction l with
  | nil => ext p q; simp [homSolve]
  | cons t l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.map_cons, List.sum_cons, ← ih]
    have e : walkM lam h t.1 (homK t.2) = homSolve lam (walkM lam h t.1 t.2) := by
      rw [homSolve_walkM]; rfl
    rw [e]
    ext p q
    simp only [homSolve, Matrix.of_apply, Matrix.add_apply]
    split_ifs <;> ring

theorem pinch_sum_walkM {lam : Fin d → ℝ} (hlam : Function.Injective lam) (h : ℕ → 𝕄)
    (l : List (List ℕ × (List ℝ → ℂ))) :
    diagonal (fun p ↦ (l.map fun t ↦ walkM lam h t.1 t.2).sum p p) =
      ((l.map fun t ↦ (t.1, pinchK t.2)).map fun t ↦ walkM lam h t.1 t.2).sum := by
  induction l with
  | nil => ext p q; simp [diagonal_apply]
  | cons t l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.map_cons, List.sum_cons, ← ih]
    have e : walkM lam h t.1 (pinchK t.2) = diagonal (fun p ↦ walkM lam h t.1 t.2 p p) := by
      rw [pinch_walkM hlam]; rfl
    rw [e]
    ext p q
    simp only [diagonal_apply, Matrix.add_apply]
    split_ifs <;> simp

theorem sum_walkM_mul_walkM (lam : Fin d → ℝ) (h : ℕ → 𝕄) (l : List (List ℕ × (List ℝ → ℂ)))
    (β : List ℕ) (g : List ℝ → ℂ) :
    (l.map fun t ↦ walkM lam h t.1 t.2).sum * walkM lam h β g =
      ((l.map fun t ↦ (t.1 ++ β, prodK t.1.length t.2 g)).map fun t ↦ walkM lam h t.1 t.2).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [List.map_cons, List.sum_cons, Matrix.add_mul, ih, List.map_cons, List.map_cons, List.sum_cons, walkM_mul]
    rfl

theorem sum_walkM_mul_sum (lam : Fin d → ℝ) (h : ℕ → 𝕄) (l l' : List (List ℕ × (List ℝ → ℂ))) :
    (l.map fun t ↦ walkM lam h t.1 t.2).sum * (l'.map fun t ↦ walkM lam h t.1 t.2).sum =
      ((l'.flatMap fun u ↦ l.map fun t ↦ (t.1 ++ u.1, prodK t.1.length t.2 u.2)).map
        fun t ↦ walkM lam h t.1 t.2).sum := by
  induction l' with
  | nil => simp
  | cons u l' ih =>
    rw [List.map_cons, List.sum_cons, Matrix.mul_add, ih, sum_walkM_mul_walkM, List.flatMap_cons, List.map_append,
      List.sum_append, List.map_map]

namespace WalkFam

variable {lamF : Fin d → ℝ → ℝ} {hF : ℕ → ℝ → Matrix (Fin d) (Fin d) ℂ} {𝒦 : Set (List ℝ → ℂ)}

theorem zero (n : ℕ) : WalkFam lamF hF 𝒦 n (fun _ ↦ 0) := ⟨[], by simp, fun _ _ ↦ by simp⟩

theorem congr {n : ℕ} {M N : ℝ → Matrix (Fin d) (Fin d) ℂ} (hM : WalkFam lamF hF 𝒦 n M)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, N s = M s) : WalkFam lamF hF 𝒦 n N := by
  obtain ⟨l, hl, hM⟩ := hM
  exact ⟨l, hl, fun s hs ↦ by rw [h s hs, hM s hs]⟩

theorem add {n : ℕ} {M N : ℝ → Matrix (Fin d) (Fin d) ℂ} (hM : WalkFam lamF hF 𝒦 n M) (hN : WalkFam lamF hF 𝒦 n N) :
    WalkFam lamF hF 𝒦 n (fun s ↦ M s + N s) := by
  obtain ⟨l, hl, hM⟩ := hM
  obtain ⟨l', hl', hN⟩ := hN
  exact ⟨l ++ l', fun t ht ↦ (List.mem_append.mp ht).elim (hl t) (hl' t), fun s hs ↦ by simp [hM s hs, hN s hs]⟩

theorem smul {D : (List ℝ → ℂ) → ℕ → List ℝ → ℂ} (K : KerClass lamF hF 𝒦 D) {n : ℕ}
    {M : ℝ → Matrix (Fin d) (Fin d) ℂ} (c : ℂ) (hM : WalkFam lamF hF 𝒦 n M) :
    WalkFam lamF hF 𝒦 n (fun s ↦ c • M s) := by
  obtain ⟨l, hl, hM⟩ := hM
  refine ⟨l.map fun t ↦ (t.1, fun L ↦ c * t.2 L), fun t ht ↦ ?_, fun s hs ↦ by beta_reduce; rw [hM s hs, smul_sum_walkM]⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact ⟨(hl u hu).1, K.smul c _ (hl u hu).2⟩

theorem sub {D : (List ℝ → ℂ) → ℕ → List ℝ → ℂ} (K : KerClass lamF hF 𝒦 D) {n : ℕ}
    {M N : ℝ → Matrix (Fin d) (Fin d) ℂ} (hM : WalkFam lamF hF 𝒦 n M) (hN : WalkFam lamF hF 𝒦 n N) :
    WalkFam lamF hF 𝒦 n (fun s ↦ M s - N s) :=
  (hM.add (hN.smul K (-1))).congr fun s _ ↦ by simp [sub_eq_add_neg]

theorem sum {n : ℕ} {ι : Type*} (S : Finset ι) {M : ι → ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hM : ∀ i ∈ S, WalkFam lamF hF 𝒦 n (M i)) : WalkFam lamF hF 𝒦 n (fun s ↦ ∑ i ∈ S, M i s) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (zero n).congr fun s _ ↦ by simp
  | insert a S ha ih =>
    exact ((hM a (Finset.mem_insert_self a S)).add (ih fun i hi ↦ hM i (Finset.mem_insert_of_mem hi))).congr
      fun s _ ↦ by rw [Finset.sum_insert ha]

theorem mul {D : (List ℝ → ℂ) → ℕ → List ℝ → ℂ} (K : KerClass lamF hF 𝒦 D) {n m : ℕ}
    {M N : ℝ → Matrix (Fin d) (Fin d) ℂ} (hM : WalkFam lamF hF 𝒦 n M) (hN : WalkFam lamF hF 𝒦 m N) :
    WalkFam lamF hF 𝒦 (n + m) (fun s ↦ M s * N s) := by
  obtain ⟨l, hl, hM⟩ := hM
  obtain ⟨l', hl', hN⟩ := hN
  refine ⟨_, fun t ht ↦ ?_, fun s hs ↦ by beta_reduce; rw [hM s hs, hN s hs, sum_walkM_mul_sum]⟩
  obtain ⟨u, hu, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
  exact ⟨by simp [(hl v hv).1, (hl' u hu).1], K.prod _ (hl v hv).2 _ (hl' u hu).2 _⟩

theorem homSolve {D : (List ℝ → ℂ) → ℕ → List ℝ → ℂ} (K : KerClass lamF hF 𝒦 D) {n : ℕ}
    {M : ℝ → Matrix (Fin d) (Fin d) ℂ} (hM : WalkFam lamF hF 𝒦 n M) :
    WalkFam lamF hF 𝒦 n (fun s ↦ RoundedClocksExt.homSolve (lamF · s) (M s)) := by
  obtain ⟨l, hl, hM⟩ := hM
  refine ⟨l.map fun t ↦ (t.1, homK t.2), fun t ht ↦ ?_, fun s hs ↦ by beta_reduce; rw [hM s hs, homSolve_sum_walkM]⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact ⟨(hl u hu).1, K.hom _ (hl u hu).2⟩

theorem pinch {D : (List ℝ → ℂ) → ℕ → List ℝ → ℂ} (K : KerClass lamF hF 𝒦 D)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective (lamF · s)) {n : ℕ}
    {M : ℝ → Matrix (Fin d) (Fin d) ℂ} (hM : WalkFam lamF hF 𝒦 n M) :
    WalkFam lamF hF 𝒦 n (fun s ↦ diagonal (fun p ↦ M s p p)) := by
  obtain ⟨l, hl, hM⟩ := hM
  refine ⟨l.map fun t ↦ (t.1, pinchK t.2), fun t ht ↦ ?_, fun s hs ↦ by
    beta_reduce; rw [hM s hs, pinch_sum_walkM (hinj s hs)]⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact ⟨(hl u hu).1, K.pinch _ (hl u hu).2⟩

theorem walkTerms_mem {D : (List ℝ → ℂ) → ℕ → List ℝ → ℂ} (K : KerClass lamF hF 𝒦 D) {f : List ℝ → ℂ}
    (hf : f ∈ 𝒦) (α : List ℕ) : ∀ n₀, ∀ t ∈ walkTerms f (D f) n₀ α, t.2 ∈ 𝒦 := by
  induction α with
  | nil =>
    intro n₀ t ht
    simp only [walkTerms, List.mem_singleton] at ht
    subst ht; exact K.loop _ (K.D_mem f hf n₀) n₀
  | cons k α ih =>
    intro n₀ t ht
    simp only [walkTerms, List.mem_cons, List.mem_map] at ht
    rcases ht with rfl | rfl | rfl | rfl | ⟨u, hu, rfl⟩
    · exact K.loop _ (K.D_mem f hf n₀) n₀
    · exact hf
    · exact K.aR _ hf n₀
    · convert K.smul (-1) _ (K.aL _ hf n₀) using 1
      funext L; ring
    · exact ih _ u hu

/-- **Derivatives: weight `+1`.** -/
theorem derivWithin {D : (List ℝ → ℂ) → ℕ → List ℝ → ℂ} (K : KerClass lamF hF 𝒦 D)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective (lamF · s)) {a : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hh : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, HasDerivWithinAt (hF k) (hF (k + 1) s + hF k s * a s - a s * hF k s) (Icc 0 1) s)
    (ha : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u r, a s u r = hF 1 s u r * (-1 / ((lamF u s - lamF r s : ℝ) : ℂ))) {n : ℕ}
    {M : ℝ → Matrix (Fin d) (Fin d) ℂ} (hM : WalkFam lamF hF 𝒦 n M) :
    WalkFam lamF hF 𝒦 (n + 1) (derivWithin M (Icc 0 1)) := by
  obtain ⟨l, hl, hM⟩ := hM
  refine ⟨l.flatMap fun t ↦ walkTerms t.2 (D t.2) 0 t.1, fun t ht ↦ ?_, fun s hs ↦ ?_⟩
  · obtain ⟨u, hu, ht⟩ := List.mem_flatMap.mp ht
    exact ⟨by rw [walkTerms_weight _ _ _ 0 t ht, (hl u hu).1], walkTerms_mem K (hl u hu).2 u.1 0 t ht⟩
  · have hd : HasDerivWithinAt (fun t ↦ (l.map fun u ↦ walkM (lamF · t) (hF · t) u.1 u.2).sum)
        (((l.flatMap fun t ↦ walkTerms t.2 (D t.2) 0 t.1).map fun t ↦ walkM (lamF · s) (hF · s) t.1 t.2).sum)
        (Icc 0 1) s := by
      clear hM
      induction l with
      | nil => simpa using hasDerivWithinAt_const s (Icc (0 : ℝ) 1) (0 : Matrix (Fin d) (Fin d) ℂ)
      | cons u l ih =>
        simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append]
        exact (hasDerivWithinAt_walkM_eq (hinj s hs) (hh s hs) (ha s hs) (K.kd u.2 (hl u List.mem_cons_self).2 s hs)
          u.1).add (ih fun t ht ↦ hl t (List.mem_cons_of_mem _ ht))
    exact (hd.congr_of_mem (fun t ht ↦ hM t ht) hs).derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)

end WalkFam

/-- **(F1), normal-form half: the recursion preserves walk families at every order.** -/
theorem nfRes_walkFam {lamF : Fin d → ℝ → ℝ} {hF : ℕ → ℝ → 𝕄} {𝒦 : Set (List ℝ → ℂ)}
    {D : (List ℝ → ℂ) → ℕ → List ℝ → ℂ} (K : KerClass lamF hF 𝒦 D)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective (lamF · s)) {a : ℝ → 𝕄}
    (hh : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, HasDerivWithinAt (hF k) (hF (k + 1) s + hF k s * a s - a s * hF k s) (Icc 0 1) s)
    (ha : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u r, a s u r = hF 1 s u r * (-1 / ((lamF u s - lamF r s : ℝ) : ℂ)))
    {L : ℕ → ℝ → 𝕄} (hL : ∀ n, 1 ≤ n → WalkFam lamF hF 𝒦 n (L n)) :
    ∀ n, WalkFam lamF hF 𝒦 n (nfRes lamF L n) ∧ WalkFam lamF hF 𝒦 n (nfX lamF L n) := by
  have hX : ∀ n, WalkFam lamF hF 𝒦 n (nfRes lamF L n) → WalkFam lamF hF 𝒦 n (nfX lamF L n) := fun n hR ↦
    (hR.homSolve K).congr fun s _ ↦ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      have hR : WalkFam lamF hF 𝒦 0 (nfRes lamF L 0) := (WalkFam.zero 0).congr fun s _ ↦ by rw [nfRes]
      exact ⟨hR, hX 0 hR⟩
    | succ n =>
      have hR : WalkFam lamF hF 𝒦 (n + 1) (nfRes lamF L (n + 1)) := by
        have hsum : WalkFam lamF hF 𝒦 (n + 1) (fun s ↦ ∑ k ∈ Finset.Ico 1 (n + 1),
            (L (n + 1 - k) s * nfX lamF L k s - nfX lamF L k s * nfΓ lamF L (n + 1 - k) s)) := by
          refine WalkFam.sum _ fun k hk ↦ ?_
          obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
          have hw : n + 1 - k + k = n + 1 := by omega
          have hXk := (ih k (by omega)).2
          have hRk := (ih (n + 1 - k) (by omega)).1
          have h1 := (hL (n + 1 - k) (by omega)).mul K hXk
          have h2 := (hXk.mul K (hRk.pinch K hinj)).congr (N := fun s ↦ nfX lamF L k s * nfΓ lamF L (n + 1 - k) s)
            fun s _ ↦ rfl
          rw [hw] at h1
          rw [add_comm, hw] at h2
          exact h1.sub K h2
        have hd := (WalkFam.derivWithin K hinj hh ha (ih n (by omega)).2).smul K I
        exact (((hL (n + 1) (by omega)).add hsum).sub K hd).congr fun s _ ↦ by rw [nfRes_succ]
      exact ⟨hR, hX _ hR⟩

/-- **(F1) for the drift numbers at every order.** If the frame corrections of `Φ` and of `0` are walk families of
weight `n` (`n ≥ 1`), then for every `n` there are universal kernels in `𝒦` (words of weight `n`) with
`ω_p^{(n)} = ∫₀¹ Σ_t walkE λ(s) h(s) t.1 t.2 p p ds`, a closed-walk sum. -/
theorem nfDrift_eq_closedWalk {lamF : Fin d → ℝ → ℝ} {hF : ℕ → ℝ → 𝕄} {𝒦 : Set (List ℝ → ℂ)}
    {D : (List ℝ → ℂ) → ℕ → List ℝ → ℂ} (K : KerClass lamF hF 𝒦 D)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective (lamF · s)) {a : ℝ → 𝕄}
    (hh : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, HasDerivWithinAt (hF k) (hF (k + 1) s + hF k s * a s - a s * hF k s) (Icc 0 1) s)
    (ha : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u r, a s u r = hF 1 s u r * (-1 / ((lamF u s - lamF r s : ℝ) : ℂ)))
    {A : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄}
    (hΦ : ∀ n, 1 ≤ n → WalkFam lamF hF 𝒦 n (frameL A Φ n))
    (h0 : ∀ n, 1 ≤ n → WalkFam lamF hF 𝒦 n (frameL A (fun _ _ ↦ 0) n)) (p : Fin d) (n : ℕ) :
    ∃ l : List (List ℕ × (List ℝ → ℂ)), (∀ t ∈ l, t.1.sum = n ∧ t.2 ∈ 𝒦) ∧
      nfDrift lamF A Φ p n = ∫ s in (0 : ℝ)..1, (l.map fun t ↦ walkE (lamF · s) (hF · s) t.1 t.2 p p).sum := by
  obtain ⟨l, hl, hM⟩ := ((nfRes_walkFam K hinj hh ha hΦ n).1.sub K (nfRes_walkFam K hinj hh ha h0 n).1)
  refine ⟨l, hl, ?_⟩
  rw [nfDrift]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le zero_le_one] at hs
  have e := congrArg (fun M : 𝕄 ↦ M p p) (hM s hs)
  simp only [Matrix.sub_apply] at e
  rw [e]
  clear e hM hl
  induction l with
  | nil => simp
  | cons t l ih => rw [List.map_cons, List.sum_cons, Matrix.add_apply, ih, List.map_cons, List.sum_cons]; rfl

/-- **The frame corrections of `0`** (`−i a` at order one) are walk families in the parallel gauge. -/
theorem frameL_zero_walkFam {H A : ℝ → 𝕄} {lam : Fin d → ℝ → ℝ} {𝒦 : Set (List ℝ → ℂ)}
    {D : (List ℝ → ℂ) → ℕ → List ℝ → ℂ}
    (K : KerClass lam (fun k s ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) 𝒦 D)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ H (Icc 0 1) s)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ A (Icc 0 1) s)
    (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, (star (A s) * derivWithin A (Icc 0 1) s) p p = 0) (n : ℕ) (hn : 1 ≤ n) :
    WalkFam lam (fun k s ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) 𝒦 n
      (frameL A (fun _ _ ↦ 0) n) := by
  by_cases h1 : n = 1
  · subst h1
    refine ⟨[([1], fun L ↦ -I * homK (fun _ ↦ 1) L)], by simpa using K.smul (-I) _ (K.hom _ K.one), fun s hs ↦ ?_⟩
    have e := frameDeriv_eq_walkM hH hA hAu hAu' hHA hsep h0
      (fun k ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) hs (by beta_reduce; rw [iteratedDerivWithin_one])
    rw [List.map_singleton, List.sum_singleton, ← WalkSum.walkM_smul']
    simp only [frameL, Matrix.mul_zero, Matrix.zero_mul, if_true, zero_sub]
    rw [e, neg_smul]
    rfl
  · exact (WalkFam.zero n).congr fun s _ ↦ by simp [frameL, h1]


/-- **(F1) in a smooth parallel eigenframe.** `H` smooth Hermitian with simple spectrum, `A` a smooth unitary
eigenframe with `diag(A⋆A') = 0`, `h_k = A⋆H^{(k)}A`, `𝒦` a kernel class for this family. If the frame corrections
`A⋆Φ_nA − iδ_{n1}A⋆A'` are walk families of weight `n`, then for every `n` and `p` there are kernels in `𝒦` (words
of weight `n`, independent of `s`) with `ω_p^{(n)} = ∫₀¹ Σ_t walkE λ(s) h(s) t.1 t.2 p p ds`. -/
theorem nfDrift_eq_closedWalk_frame {H A : ℝ → 𝕄} {lam : Fin d → ℝ → ℝ} {𝒦 : Set (List ℝ → ℂ)}
    {D : (List ℝ → ℂ) → ℕ → List ℝ → ℂ}
    (K : KerClass lam (fun k s ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) 𝒦 D)
    (hHs : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ A (Icc 0 1) s)
    (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, (star (A s) * derivWithin A (Icc 0 1) s) p p = 0)
    {Φ : ℕ → ℝ → 𝕄}
    (hΦ : ∀ n, 1 ≤ n → WalkFam lam (fun k s ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) 𝒦 n
      (frameL A Φ n)) (p : Fin d) (n : ℕ) :
    ∃ l : List (List ℕ × (List ℝ → ℂ)), (∀ t ∈ l, t.1.sum = n ∧ t.2 ∈ 𝒦) ∧
      nfDrift lam A Φ p n = ∫ s in (0 : ℝ)..1, (l.map fun t ↦ walkE (lam · s)
        (fun k ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) t.1 t.2 p p).sum := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hHd : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ H (Icc 0 1) t :=
    fun t ht ↦ hHs.differentiableOn (by simp) t ht
  have hinj : ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective (lam · s) := fun s hs p q hpq ↦ by
    by_contra h; exact hsep s hs p q h hpq
  have hh : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, HasDerivWithinAt
      (fun t ↦ star (A t) * iteratedDerivWithin k H (Icc 0 1) t * A t)
      (star (A s) * iteratedDerivWithin (k + 1) H (Icc 0 1) s * A s +
        (star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) * (star (A s) * derivWithin A (Icc 0 1) s) -
        (star (A s) * derivWithin A (Icc 0 1) s) * (star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s))
      (Icc 0 1) s := by
    intro s hs k
    have hk : HasDerivWithinAt (iteratedDerivWithin k H (Icc 0 1)) (iteratedDerivWithin (k + 1) H (Icc 0 1) s)
        (Icc 0 1) s := by
      have hc : ContDiffOn ℝ ∞ (iteratedDerivWithin k H (Icc 0 1)) (Icc 0 1) := contDiffOn_iteratedDerivWithin hD hHs k
      have hdk := (hc.differentiableOn (by simp) s hs).hasDerivWithinAt
      rwa [← iteratedDerivWithin_succ] at hdk
    exact hasDerivWithinAt_frame_conj hs hA hAu hAu' hk
  have ha : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u r, (star (A s) * derivWithin A (Icc 0 1) s) u r =
      (star (A s) * iteratedDerivWithin 1 H (Icc 0 1) s * A s) u r * (-1 / ((lam u s - lam r s : ℝ) : ℂ)) := by
    intro s hs u r
    rw [frameDeriv_eq_walkM hHd hA hAu hAu' hHA hsep h0
      (fun k ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) hs (by beta_reduce; rw [iteratedDerivWithin_one])]
    simp [walkM, walkE]
  exact nfDrift_eq_closedWalk K hinj (a := fun s ↦ star (A s) * derivWithin A (Icc 0 1) s) hh
    (fun s hs u r ↦ by simpa using ha s hs u r) hΦ
    (frameL_zero_walkFam K hHd hA hAu hAu' hHA hsep h0) p n


/-! ### The explicit recursion for the kernels -/

/-- Kernel lists of the operations: homological solve, pinching, scalars, products, derivative. -/
def homT (l : List (List ℕ × (List ℝ → ℂ))) : List (List ℕ × (List ℝ → ℂ)) := l.map fun t ↦ (t.1, homK t.2)

def pinchT (l : List (List ℕ × (List ℝ → ℂ))) : List (List ℕ × (List ℝ → ℂ)) := l.map fun t ↦ (t.1, pinchK t.2)

def smulT (c : ℂ) (l : List (List ℕ × (List ℝ → ℂ))) : List (List ℕ × (List ℝ → ℂ)) :=
  l.map fun t ↦ (t.1, fun L ↦ c * t.2 L)

def mulT (l l' : List (List ℕ × (List ℝ → ℂ))) : List (List ℕ × (List ℝ → ℂ)) :=
  l'.flatMap fun u ↦ l.map fun t ↦ (t.1 ++ u.1, prodK t.1.length t.2 u.2)

def derivT (D : (List ℝ → ℂ) → ℕ → List ℝ → ℂ) (l : List (List ℕ × (List ℝ → ℂ))) :
    List (List ℕ × (List ℝ → ℂ)) :=
  l.flatMap fun t ↦ walkTerms t.2 (D t.2) 0 t.1

/-- **The kernels of the normal-form residuals `R_n`, by explicit recursion** (the recursion of `nfRes` on kernel
lists): `LT n` are the kernels of the frame corrections `L_n`, `D` the partial derivatives. -/
def nfTerms (D : (List ℝ → ℂ) → ℕ → List ℝ → ℂ) (LT : ℕ → List (List ℕ × (List ℝ → ℂ))) :
    ℕ → List (List ℕ × (List ℝ → ℂ))
  | 0 => []
  | n + 1 => LT (n + 1) ++ (List.ofFn fun k : Fin (n + 1) ↦ if hk : (k : ℕ) = 0 then [] else
        mulT (LT (n + 1 - k)) (homT (nfTerms D LT k)) ++
          smulT (-1) (mulT (homT (nfTerms D LT k)) (pinchT (nfTerms D LT (n + 1 - k))))).flatten ++
      smulT (-I) (derivT D (homT (nfTerms D LT n)))
termination_by n => n
decreasing_by all_goals (first | exact k.isLt | omega)

theorem sum_walkM_append (lam : Fin d → ℝ) (h : ℕ → 𝕄) (l l' : List (List ℕ × (List ℝ → ℂ))) :
    ((l ++ l').map fun t ↦ walkM lam h t.1 t.2).sum =
      (l.map fun t ↦ walkM lam h t.1 t.2).sum + (l'.map fun t ↦ walkM lam h t.1 t.2).sum := by
  simp

theorem sum_walkM_flatten (lam : Fin d → ℝ) (h : ℕ → 𝕄) (ls : List (List (List ℕ × (List ℝ → ℂ)))) :
    (ls.flatten.map fun t ↦ walkM lam h t.1 t.2).sum = (ls.map fun l ↦ (l.map fun t ↦ walkM lam h t.1 t.2).sum).sum := by
  induction ls with
  | nil => simp
  | cons l ls ih => rw [List.flatten_cons, sum_walkM_append, ih, List.map_cons, List.sum_cons]

/-- The derivative of a walk family is the walk family of `derivT`. -/
theorem derivWithin_eq_derivT {lamF : Fin d → ℝ → ℝ} {hF : ℕ → ℝ → 𝕄} {𝒦 : Set (List ℝ → ℂ)}
    {D : (List ℝ → ℂ) → ℕ → List ℝ → ℂ} (K : KerClass lamF hF 𝒦 D)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective (lamF · s)) {a : ℝ → 𝕄}
    (hh : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, HasDerivWithinAt (hF k) (hF (k + 1) s + hF k s * a s - a s * hF k s) (Icc 0 1) s)
    (ha : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u r, a s u r = hF 1 s u r * (-1 / ((lamF u s - lamF r s : ℝ) : ℂ)))
    {l : List (List ℕ × (List ℝ → ℂ))} (hl : ∀ t ∈ l, t.2 ∈ 𝒦) {M : ℝ → 𝕄}
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, M s = (l.map fun t ↦ walkM (lamF · s) (hF · s) t.1 t.2).sum) :
    ∀ s ∈ Icc (0 : ℝ) 1, derivWithin M (Icc 0 1) s = ((derivT D l).map fun t ↦ walkM (lamF · s) (hF · s) t.1 t.2).sum := by
  intro s hs
  have hd : HasDerivWithinAt (fun t ↦ (l.map fun u ↦ walkM (lamF · t) (hF · t) u.1 u.2).sum)
      (((derivT D l).map fun t ↦ walkM (lamF · s) (hF · s) t.1 t.2).sum) (Icc 0 1) s := by
    clear hM
    induction l with
    | nil => simpa [derivT] using hasDerivWithinAt_const s (Icc (0 : ℝ) 1) (0 : 𝕄)
    | cons u l ih =>
      simp only [derivT, List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append] at ih ⊢
      exact (hasDerivWithinAt_walkM_eq (hinj s hs) (hh s hs) (ha s hs) (K.kd u.2 (hl u List.mem_cons_self) s hs)
        u.1).add (ih fun t ht ↦ hl t (List.mem_cons_of_mem _ ht))
  exact (hd.congr_of_mem (fun t ht ↦ hM t ht) hs).derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)

/-- **(F1), explicit recursion.** If the frame corrections are `L_n = Σ walkM (LT n)` on `[0,1]` with kernels in `𝒦`
and words of weight `n`, then for every `n` the residual `R_n = nfRes λ L n` equals `Σ walkM (nfTerms D LT n)` on
`[0,1]`, with kernels in `𝒦` and words of weight `n`. -/
theorem nfRes_eq_nfTerms {lamF : Fin d → ℝ → ℝ} {hF : ℕ → ℝ → 𝕄} {𝒦 : Set (List ℝ → ℂ)}
    {D : (List ℝ → ℂ) → ℕ → List ℝ → ℂ} (K : KerClass lamF hF 𝒦 D)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective (lamF · s)) {a : ℝ → 𝕄}
    (hh : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, HasDerivWithinAt (hF k) (hF (k + 1) s + hF k s * a s - a s * hF k s) (Icc 0 1) s)
    (ha : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u r, a s u r = hF 1 s u r * (-1 / ((lamF u s - lamF r s : ℝ) : ℂ)))
    {L : ℕ → ℝ → 𝕄} {LT : ℕ → List (List ℕ × (List ℝ → ℂ))}
    (hLT : ∀ n, 1 ≤ n → ∀ t ∈ LT n, t.1.sum = n ∧ t.2 ∈ 𝒦)
    (hL : ∀ n, 1 ≤ n → ∀ s ∈ Icc (0 : ℝ) 1, L n s = ((LT n).map fun t ↦ walkM (lamF · s) (hF · s) t.1 t.2).sum) :
    ∀ n, (∀ t ∈ nfTerms D LT n, t.1.sum = n ∧ t.2 ∈ 𝒦) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, nfRes lamF L n s = ((nfTerms D LT n).map fun t ↦ walkM (lamF · s) (hF · s) t.1 t.2).sum := by
  -- membership/weight bookkeeping of the operations
  have mem_hom : ∀ {l : List (List ℕ × (List ℝ → ℂ))} {m : ℕ}, (∀ t ∈ l, t.1.sum = m ∧ t.2 ∈ 𝒦) →
      ∀ t ∈ homT l, t.1.sum = m ∧ t.2 ∈ 𝒦 := fun hl t ht ↦ by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht; exact ⟨(hl u hu).1, K.hom _ (hl u hu).2⟩
  have mem_pinch : ∀ {l : List (List ℕ × (List ℝ → ℂ))} {m : ℕ}, (∀ t ∈ l, t.1.sum = m ∧ t.2 ∈ 𝒦) →
      ∀ t ∈ pinchT l, t.1.sum = m ∧ t.2 ∈ 𝒦 := fun hl t ht ↦ by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht; exact ⟨(hl u hu).1, K.pinch _ (hl u hu).2⟩
  have mem_smul : ∀ (c : ℂ) {l : List (List ℕ × (List ℝ → ℂ))} {m : ℕ}, (∀ t ∈ l, t.1.sum = m ∧ t.2 ∈ 𝒦) →
      ∀ t ∈ smulT c l, t.1.sum = m ∧ t.2 ∈ 𝒦 := fun c {_l} {_m} hl t ht ↦ by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht; exact ⟨(hl u hu).1, K.smul c _ (hl u hu).2⟩
  have mem_mul : ∀ {l l' : List (List ℕ × (List ℝ → ℂ))} {m m' : ℕ}, (∀ t ∈ l, t.1.sum = m ∧ t.2 ∈ 𝒦) →
      (∀ t ∈ l', t.1.sum = m' ∧ t.2 ∈ 𝒦) → ∀ t ∈ mulT l l', t.1.sum = m + m' ∧ t.2 ∈ 𝒦 := fun hl hl' t ht ↦ by
    obtain ⟨u, hu, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
    exact ⟨by simp [(hl v hv).1, (hl' u hu).1], K.prod _ (hl v hv).2 _ (hl' u hu).2 _⟩
  have mem_deriv : ∀ {l : List (List ℕ × (List ℝ → ℂ))} {m : ℕ}, (∀ t ∈ l, t.1.sum = m ∧ t.2 ∈ 𝒦) →
      ∀ t ∈ derivT D l, t.1.sum = m + 1 ∧ t.2 ∈ 𝒦 := fun hl t ht ↦ by
    obtain ⟨u, hu, ht⟩ := List.mem_flatMap.mp ht
    exact ⟨by rw [walkTerms_weight _ _ _ 0 t ht, (hl u hu).1], WalkFam.walkTerms_mem K (hl u hu).2 u.1 0 t ht⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => exact ⟨by simp [nfTerms], fun s _ ↦ by rw [nfRes]; simp [nfTerms]⟩
    | succ n =>
      have hpiece : ∀ k : Fin (n + 1), (k : ℕ) ≠ 0 →
          (∀ t ∈ mulT (LT (n + 1 - k)) (homT (nfTerms D LT k)) ++
              smulT (-1) (mulT (homT (nfTerms D LT k)) (pinchT (nfTerms D LT (n + 1 - k)))),
            t.1.sum = n + 1 ∧ t.2 ∈ 𝒦) ∧
          ∀ s ∈ Icc (0 : ℝ) 1, ((mulT (LT (n + 1 - k)) (homT (nfTerms D LT k)) ++
              smulT (-1) (mulT (homT (nfTerms D LT k)) (pinchT (nfTerms D LT (n + 1 - k))))).map
                fun t ↦ walkM (lamF · s) (hF · s) t.1 t.2).sum =
            L (n + 1 - k) s * homSolve (fun p ↦ lamF p s) (nfRes lamF L k s) -
              homSolve (fun p ↦ lamF p s) (nfRes lamF L k s) * diagonal (fun p ↦ nfRes lamF L (n + 1 - k) s p p) := by
        intro k hk
        have hk1 := k.isLt
        have hw : n + 1 - k + k = n + 1 := by omega
        have hw' : k + (n + 1 - k) = n + 1 := by omega
        obtain ⟨hmk, hek⟩ := ih k (by omega)
        obtain ⟨hmk', hek'⟩ := ih (n + 1 - k) (by omega)
        refine ⟨fun t ht ↦ ?_, fun s hs ↦ ?_⟩
        · rcases List.mem_append.mp ht with ht | ht
          · have := mem_mul (hLT (n + 1 - k) (by omega)) (mem_hom hmk) t ht; rwa [hw] at this
          · have := mem_smul (-1) (mem_mul (mem_hom hmk) (mem_pinch hmk')) t ht; rwa [hw'] at this
        · have e1 : ((mulT (LT (n + 1 - k)) (homT (nfTerms D LT k))).map
              fun t ↦ walkM (lamF · s) (hF · s) t.1 t.2).sum =
              L (n + 1 - k) s * homSolve (fun p ↦ lamF p s) (nfRes lamF L k s) := by
            rw [mulT, ← sum_walkM_mul_sum, homT, ← homSolve_sum_walkM, ← hek s hs, ← hL _ (by omega) s hs]
          have e2 : ((smulT (-1) (mulT (homT (nfTerms D LT k)) (pinchT (nfTerms D LT (n + 1 - k))))).map
              fun t ↦ walkM (lamF · s) (hF · s) t.1 t.2).sum =
              -(homSolve (fun p ↦ lamF p s) (nfRes lamF L k s) * diagonal (fun p ↦ nfRes lamF L (n + 1 - k) s p p)) := by
            rw [smulT, ← smul_sum_walkM, mulT, ← sum_walkM_mul_sum, homT, ← homSolve_sum_walkM, pinchT,
              ← pinch_sum_walkM (hinj s hs), ← hek s hs, ← hek' s hs, neg_one_smul]
          rw [sum_walkM_append, e1, e2, sub_eq_add_neg]
      obtain ⟨hmn, hen⟩ := ih n (by omega)
      have hXn : ∀ s ∈ Icc (0 : ℝ) 1, (fun t ↦ homSolve (fun p ↦ lamF p t) (nfRes lamF L n t)) s =
          ((homT (nfTerms D LT n)).map fun t ↦ walkM (lamF · s) (hF · s) t.1 t.2).sum := fun s hs ↦ by
        beta_reduce; rw [hen s hs, homT, homSolve_sum_walkM]
      have hdX := derivWithin_eq_derivT K hinj hh ha (fun t ht ↦ (mem_hom hmn t ht).2) hXn
      refine ⟨fun t ht ↦ ?_, fun s hs ↦ ?_⟩
      · rw [nfTerms] at ht
        rcases List.mem_append.mp ht with ht | ht
        · rcases List.mem_append.mp ht with ht | ht
          · exact hLT (n + 1) (by omega) t ht
          · obtain ⟨l, hl, htl⟩ := List.mem_flatten.mp ht
            obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hl
            by_cases hk : (k : ℕ) = 0
            · simp [hk] at htl
            · rw [dif_neg hk] at htl
              exact (hpiece k hk).1 t htl
        · exact mem_smul (-I) (mem_deriv (mem_hom hmn)) t ht
      · rw [nfRes, nfTerms, sum_walkM_append, sum_walkM_append, sum_walkM_flatten, List.map_ofFn, List.sum_ofFn,
          ← hL (n + 1) (by omega) s hs, smulT, ← smul_sum_walkM, ← hdX s hs]
        beta_reduce
        rw [neg_smul, ← sub_eq_add_neg]
        congr 2
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : (k : ℕ) = 0
        · simp only [Function.comp_apply, dif_pos hk, List.map_nil, List.sum_nil]
        · simp only [Function.comp_apply, dif_neg hk]
          exact ((hpiece k hk).2 s hs).symm


/-- **(F1), drift numbers by explicit recursion.** With `LT n`, `LT₀ n` the kernels of the frame corrections of `Φ`
and of `0`, for every `n`: `ω_p^{(n)} = ∫₀¹ Σ_{t ∈ ϖ_n} walkE λ(s) h(s) t.1 t.2 p p ds` with the explicit kernel list
`ϖ_n = nfTerms D LT n ++ (−1)·nfTerms D LT₀ n` (words of weight `n`, kernels in `𝒦`). -/
theorem nfDrift_eq_nfTerms {lamF : Fin d → ℝ → ℝ} {hF : ℕ → ℝ → 𝕄} {𝒦 : Set (List ℝ → ℂ)}
    {D : (List ℝ → ℂ) → ℕ → List ℝ → ℂ} (K : KerClass lamF hF 𝒦 D)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective (lamF · s)) {a : ℝ → 𝕄}
    (hh : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, HasDerivWithinAt (hF k) (hF (k + 1) s + hF k s * a s - a s * hF k s) (Icc 0 1) s)
    (ha : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u r, a s u r = hF 1 s u r * (-1 / ((lamF u s - lamF r s : ℝ) : ℂ)))
    {A : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} {LT LT₀ : ℕ → List (List ℕ × (List ℝ → ℂ))}
    (hLT : ∀ n, 1 ≤ n → ∀ t ∈ LT n, t.1.sum = n ∧ t.2 ∈ 𝒦)
    (hLT₀ : ∀ n, 1 ≤ n → ∀ t ∈ LT₀ n, t.1.sum = n ∧ t.2 ∈ 𝒦)
    (hL : ∀ n, 1 ≤ n → ∀ s ∈ Icc (0 : ℝ) 1, frameL A Φ n s =
      ((LT n).map fun t ↦ walkM (lamF · s) (hF · s) t.1 t.2).sum)
    (hL₀ : ∀ n, 1 ≤ n → ∀ s ∈ Icc (0 : ℝ) 1, frameL A (fun _ _ ↦ 0) n s =
      ((LT₀ n).map fun t ↦ walkM (lamF · s) (hF · s) t.1 t.2).sum) (p : Fin d) (n : ℕ) :
    (∀ t ∈ nfTerms D LT n ++ smulT (-1) (nfTerms D LT₀ n), t.1.sum = n ∧ t.2 ∈ 𝒦) ∧
      nfDrift lamF A Φ p n = ∫ s in (0 : ℝ)..1,
        ((nfTerms D LT n ++ smulT (-1) (nfTerms D LT₀ n)).map fun t ↦ walkE (lamF · s) (hF · s) t.1 t.2 p p).sum := by
  obtain ⟨hm, he⟩ := nfRes_eq_nfTerms K hinj hh ha hLT hL n
  obtain ⟨hm₀, he₀⟩ := nfRes_eq_nfTerms K hinj hh ha hLT₀ hL₀ n
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · rcases List.mem_append.mp ht with ht | ht
    · exact hm t ht
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      exact ⟨(hm₀ u hu).1, K.smul _ _ (hm₀ u hu).2⟩
  rw [nfDrift]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le zero_le_one] at hs
  have hent : ∀ l : List (List ℕ × (List ℝ → ℂ)),
      (l.map fun t ↦ walkM (lamF · s) (hF · s) t.1 t.2).sum p p = (l.map fun t ↦ walkE (lamF · s) (hF · s) t.1 t.2 p p).sum := by
    intro l
    induction l with
    | nil => simp
    | cons t l ih => rw [List.map_cons, List.sum_cons, Matrix.add_apply, ih, List.map_cons, List.sum_cons]; rfl
  rw [he s hs, he₀ s hs, ← hent, sum_walkM_append, smulT, ← smul_sum_walkM, Matrix.add_apply, Matrix.smul_apply,
    hent, hent]
  simp [sub_eq_add_neg]

end RoundedClocksExt
