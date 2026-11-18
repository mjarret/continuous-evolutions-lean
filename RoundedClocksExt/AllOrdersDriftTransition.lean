/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDriftMOI

/-!
# The drift kernels are functions of the transitions (F4, every order)

`nfDrift_PhiOn_eq_moi` writes `ω_p^{(n)}` through the vertex calculus `moiE`, whose kernels are evaluated on the
eigenvalues `λ_{q_0}, …, λ_{q_j}` met by a walk. Here we show that every universal drift kernel `ϖ_t`
(`t ∈ driftKer n`) is invariant under the simultaneous translation `λ ↦ λ + c` (`TIL_driftKer`). Hence
`ϖ_t(y_0, …, y_j) = ϖ_t^{tr}(y_0 − y_1, …, y_{j−1} − y_j)` with the explicit transition kernel
`ϖ_t^{tr} = transK ϖ_t` (`transK_gaps`), and the drift numbers are integrals of the transition calculus
`adjMOI λ P [X_1, …, X_j] g = Σ g(λ_{q_0} − λ_{q_1}, …, λ_{q_{j−1}} − λ_{q_j}) P_{q_0} X_1 P_{q_1} ⋯ X_j P_{q_j}`,
whose variables are eigenvalues of `\adj{H}` (`nfDrift_PhiOn_eq_adj`). This calculus is unchanged by `H ↦ H + c`
(`adjMOI_shift`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "TL" => List (List ℕ × (ℝ → List ℝ → ℂ))
local notation "SL" => List (List ℕ × (List ℝ → ℂ))

/-- Invariance of a kernel under the simultaneous translation of all its arguments. -/
def TInv (f : List ℝ → ℂ) : Prop := ∀ (c : ℝ) (L : List ℝ), f (L.map fun z ↦ z + c) = f L

def TIL (l : SL) : Prop := ∀ t ∈ l, TInv t.2

def TIτ (l : TL) : Prop := ∀ t ∈ l, ∀ τ, TInv (t.2 τ)

/-! ### List lemmas -/

theorem getLastD_map_add (c : ℝ) : ∀ (l : List ℝ) (a : ℝ),
    (l.map fun z ↦ z + c).getLastD (a + c) = l.getLastD a + c
  | [], a => by simp
  | b :: l, a => by
    simp only [List.map_cons, List.getLastD_cons]
    exact getLastD_map_add c l b

theorem hd_sub_last_map (c : ℝ) (L : List ℝ) :
    (L.map fun z ↦ z + c).headD 0 - (L.map fun z ↦ z + c).getLastD 0 = L.headD 0 - L.getLastD 0 := by
  cases L with
  | nil => simp
  | cons a l =>
    simp only [List.map_cons, List.headD_cons, List.getLastD_cons]
    rw [getLastD_map_add]
    ring

theorem hd_eq_last_map (c : ℝ) (L : List ℝ) :
    (L.map fun z ↦ z + c).headD 0 = (L.map fun z ↦ z + c).getLastD 0 ↔ L.headD 0 = L.getLastD 0 := by
  rw [← sub_eq_zero, hd_sub_last_map, sub_eq_zero]

/-! ### Closure of `TInv` under the kernel operations -/

namespace TInv

theorem const (a : ℂ) : TInv fun _ ↦ a := fun _ _ ↦ rfl

theorem smul (a : ℂ) {f : List ℝ → ℂ} (hf : TInv f) : TInv fun L ↦ a * f L := fun c L ↦ by
  simp only [hf c L]

theorem neg {f : List ℝ → ℂ} (hf : TInv f) : TInv fun L ↦ -f L := fun c L ↦ by
  simp only [hf c L]

theorem hom {f : List ℝ → ℂ} (hf : TInv f) : TInv (homK f) := fun c L ↦ by
  simp only [homK, hd_sub_last_map, hf c L]

theorem pinch {f : List ℝ → ℂ} (hf : TInv f) : TInv (pinchK f) := fun c L ↦ by
  simp only [pinchK, hd_eq_last_map, hf c L]

theorem sincInv {f : List ℝ → ℂ} (hf : TInv f) : TInv (sincInvK f) := fun c L ↦ by
  simp only [sincInvK, hd_sub_last_map, hf c L]

theorem prod (n : ℕ) {f g : List ℝ → ℂ} (hf : TInv f) (hg : TInv g) : TInv (prodK n f g) := fun c L ↦ by
  rw [prodK, prodK, ← List.map_take, ← List.map_drop, hf, hg]

theorem loop (n : ℕ) {g : List ℝ → ℂ} (hg : TInv g) : TInv (loopK n g) := fun c L ↦ by
  simp only [loopK, List.getElem?_map, (Option.map_injective (add_left_injective c)).eq_iff,
    List.eraseIdx_map, hg c]

theorem pairK_map (i j : ℕ) (c : ℝ) (L : List ℝ) :
    pairK i j (fun x y ↦ -1 / ((x - y : ℝ) : ℂ)) (L.map fun z ↦ z + c) =
      pairK i j (fun x y ↦ -1 / ((x - y : ℝ) : ℂ)) L := by
  simp only [pairK, List.getElem?_map]
  cases L[i]? <;> cases L[j]? <;> simp

theorem aR (n : ℕ) {f : List ℝ → ℂ} (hf : TInv f) : TInv (aRightK n f) := fun c L ↦ by
  rw [aRightK, aRightK, pairK_map, List.eraseIdx_map, hf]

theorem aL (n : ℕ) {f : List ℝ → ℂ} (hf : TInv f) : TInv (aLeftK n f) := fun c L ↦ by
  rw [aLeftK, aLeftK, pairK_map, List.eraseIdx_map, hf]

theorem pDeriv {f : List ℝ → ℂ} (hf : TInv f) (i : ℕ) : TInv (RoundedClocksExt.pDeriv f i) := fun c L ↦ by
  simp only [RoundedClocksExt.pDeriv, List.getElem?_map]
  cases L[i]? with
  | none => rfl
  | some x =>
    simp only [Option.map_some, Option.elim_some]
    rw [List.count_map_of_injective L _ (add_left_injective c) x]
    congr 2
    funext ε
    refine Eq.trans ?_ (hf c _)
    congr 1
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun z _ ↦ ?_
    by_cases hz : z = x <;> simp [hz]; ring

end TInv

/-! ### Closure under the kernel-list operations -/

theorem TIL.append {l l' : SL} (h : TIL l) (h' : TIL l') : TIL (l ++ l') := fun t ht ↦
  (List.mem_append.mp ht).elim (h t) (h' t)

theorem TIL.flatten_ofFn {N : ℕ} {f : Fin N → SL} (h : ∀ i, TIL (f i)) : TIL (List.ofFn f).flatten := by
  intro t ht
  obtain ⟨l, hl, htl⟩ := List.mem_flatten.mp ht
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
  exact h i t htl

theorem TIL.nil : TIL [] := fun _ ht ↦ by simp at ht

theorem TIL.smulT (a : ℂ) {l : SL} (h : TIL l) : TIL (RoundedClocksExt.smulT a l) := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact TInv.smul a (h u hu)

theorem TIL.homT {l : SL} (h : TIL l) : TIL (RoundedClocksExt.homT l) := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact TInv.hom (h u hu)

theorem TIL.pinchT {l : SL} (h : TIL l) : TIL (RoundedClocksExt.pinchT l) := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact TInv.pinch (h u hu)

theorem TIL.sincT {l : SL} (h : TIL l) : TIL (RoundedClocksExt.sincT l) := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact TInv.sincInv (h u hu)

theorem TIL.mulT {l l' : SL} (h : TIL l) (h' : TIL l') : TIL (RoundedClocksExt.mulT l l') := by
  intro t ht
  obtain ⟨u, hu, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
  exact TInv.prod _ (h v hv) (h' u hu)

theorem TIL.walkTerms {f : List ℝ → ℂ} {Df : ℕ → List ℝ → ℂ} (hf : TInv f) (hDf : ∀ i, TInv (Df i)) :
    ∀ (α : List ℕ) (n₀ : ℕ), TIL (RoundedClocksExt.walkTerms f Df n₀ α) := by
  intro α
  induction α with
  | nil =>
    intro n₀ t ht
    simp only [RoundedClocksExt.walkTerms, List.mem_singleton] at ht
    subst ht
    exact TInv.loop n₀ (hDf n₀)
  | cons k α ih =>
    intro n₀ t ht
    simp only [RoundedClocksExt.walkTerms, List.mem_cons, List.mem_map] at ht
    rcases ht with rfl | rfl | rfl | rfl | ⟨u, hu, rfl⟩
    · exact TInv.loop n₀ (hDf n₀)
    · exact hf
    · exact TInv.aR n₀ hf
    · exact TInv.neg (TInv.aL n₀ hf)
    · exact ih (n₀ + 1) u hu

theorem TIL.derivT {l : SL} (h : TIL l) : TIL (RoundedClocksExt.derivT pDeriv l) := by
  intro t ht
  obtain ⟨u, hu, ht⟩ := List.mem_flatMap.mp ht
  exact TIL.walkTerms (h u hu) (TInv.pDeriv (h u hu)) u.1 0 t ht

theorem TIL.aT : TIL RoundedClocksExt.aT := by
  intro t ht
  simp only [RoundedClocksExt.aT, List.mem_singleton] at ht
  subst ht
  exact TInv.hom (TInv.const 1)

theorem TIL.frameDerivT {l : SL} (h : TIL l) : TIL (RoundedClocksExt.frameDerivT pDeriv l) :=
  (h.derivT.append ((h.mulT TIL.aT).smulT (-1))).append (TIL.aT.mulT h)

theorem TIL.iterDT {l : SL} (h : TIL l) : ∀ k, TIL (RoundedClocksExt.iterDT pDeriv l k)
  | 0 => h
  | k + 1 => (TIL.iterDT h k).frameDerivT

theorem TIL.nfTerms {LT : ℕ → SL} (hLT : ∀ n, TIL (LT n)) : ∀ n, TIL (RoundedClocksExt.nfTerms pDeriv LT n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [RoundedClocksExt.nfTerms]; exact TIL.nil
    | succ n =>
      rw [RoundedClocksExt.nfTerms]
      refine ((hLT (n + 1)).append (TIL.flatten_ofFn fun k ↦ ?_)).append
        ((ih n (by omega)).homT.derivT.smulT (-I))
      by_cases hk : (k : ℕ) = 0
      · rw [dif_pos hk]; exact TIL.nil
      · rw [dif_neg hk]
        exact ((hLT _).mulT (ih k (by omega)).homT).append
          (((ih k (by omega)).homT.mulT (ih (n + 1 - k) (by omega)).pinchT).smulT (-1))

/-! ### `τ`-dependent kernel lists -/

theorem TIτ.append {l l' : TL} (h : TIτ l) (h' : TIτ l') : TIτ (l ++ l') := fun t ht ↦
  (List.mem_append.mp ht).elim (h t) (h' t)

theorem TIτ.flatten_ofFn {N : ℕ} {f : Fin N → TL} (h : ∀ i, TIτ (f i)) : TIτ (List.ofFn f).flatten := by
  intro t ht
  obtain ⟨l, hl, htl⟩ := List.mem_flatten.mp ht
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
  exact h i t htl

theorem TIτ.smulFτ (e : ℝ → ℂ) {l : TL} (h : TIτ l) : TIτ (RoundedClocksExt.smulFτ e l) := by
  intro t ht τ
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact TInv.smul (e τ) (h u hu τ)

theorem TIτ.liftτ {l : SL} (h : TIL l) : TIτ (RoundedClocksExt.liftτ l) := by
  intro t ht τ
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact h u hu

theorem TIτ.conjτ {l : TL} (h : TIτ l) : TIτ (RoundedClocksExt.conjτ l) := by
  intro t ht τ
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  intro c L
  simp only [phaseK, hd_sub_last_map, h u hu τ c L]

theorem TIτ.primτ {l : TL} (h : TIτ l) : TIτ (RoundedClocksExt.primτ l) := by
  intro t ht τ
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  intro c L
  simp only [fun σ ↦ h u hu σ c L]

theorem TIτ.mulτ {l l' : TL} (h : TIτ l) (h' : TIτ l') : TIτ (RoundedClocksExt.mulτ l l') := by
  intro t ht τ
  obtain ⟨u, hu, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
  intro c L
  simp only
  rw [← List.map_take, ← List.map_drop, h v hv τ, h' u hu τ]

theorem TIτ.evalτ {l : TL} (h : TIτ l) (τ₀ : ℝ) : TIL (RoundedClocksExt.evalτ l τ₀) := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact h u hu τ₀

theorem TIτ.vT {C : ℕ → SL} (hC : ∀ l, TIL (C l)) (m : ℕ) : TIτ (RoundedClocksExt.vT C m) :=
  ((TIτ.liftτ (l := [([m], fun _ ↦ 1)]) (by
      intro t ht
      simp only [List.mem_singleton] at ht
      subst ht
      exact TInv.const 1)).smulFτ _).append
    (TIτ.flatten_ofFn fun _ ↦ (TIτ.liftτ ((hC _).iterDT _)).smulFτ _)

theorem TIτ.dysT {C : ℕ → SL} (hC : ∀ l, TIL (C l)) : ∀ q, TIτ (RoundedClocksExt.dysT C q) := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    cases q with
    | zero =>
      rw [RoundedClocksExt.dysT]
      intro t ht τ
      simp only [List.mem_singleton] at ht
      subst ht
      exact TInv.const 1
    | succ q =>
      rw [RoundedClocksExt.dysT]
      exact (TIτ.flatten_ofFn fun i ↦ ((TIτ.vT hC _).conjτ.mulτ (ih (q - i) (by omega)))).primτ.smulFτ _

theorem TIL.corrT : ∀ n, TIL (RoundedClocksExt.corrT n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [RoundedClocksExt.corrT]; exact TIL.nil
    | succ n =>
      rw [corrT_succ]
      refine ((TIτ.dysT (fun l ↦ ?_) (n + 1)).evalτ (1 / 2)).sincT.smulT (-I)
      by_cases hl : l < n + 1
      · rw [if_pos hl]; exact ih l hl
      · rw [if_neg hl]; exact TIL.nil

/-- **Every universal drift kernel is translation invariant.** -/
theorem TIL_driftKer (n : ℕ) : TIL (driftKer n) := by
  have h₁ : ∀ m, TIL (frameLT m) := fun m ↦ by
    rw [frameLT]
    refine (TIL.corrT m).append ?_
    split_ifs
    · exact TIL.aT.smulT _
    · exact TIL.nil
  have h₀ : ∀ m, TIL (frameLT₀ m) := fun m ↦ by
    rw [frameLT₀]
    split_ifs
    · exact TIL.aT.smulT _
    · exact TIL.nil
  exact (TIL.nfTerms h₁ n).append ((TIL.nfTerms h₀ n).smulT (-1))

/-! ### Transition coordinates -/

/-- The transitions `y_0 − y_1, …, y_{j−1} − y_j` of a vertex list `y_0, …, y_j`. -/
def gapsOf : List ℝ → List ℝ
  | a :: b :: L => (a - b) :: gapsOf (b :: L)
  | _ => []

/-- The vertex list with last vertex `0` and the given transitions. -/
def vertsOf : List ℝ → List ℝ
  | [] => [0]
  | x :: xs => (x + (vertsOf xs).headD 0) :: vertsOf xs

/-- The transition kernel of a vertex kernel. -/
def transK (f : List ℝ → ℂ) (xs : List ℝ) : ℂ := f (vertsOf xs)

theorem vertsOf_gapsOf : ∀ (a : ℝ) (L : List ℝ),
    vertsOf (gapsOf (a :: L)) = (a :: L).map fun z ↦ z - (a :: L).getLastD 0
  | a, [] => by simp [gapsOf, vertsOf]
  | a, b :: L => by
    rw [gapsOf, vertsOf, vertsOf_gapsOf b L]
    simp only [List.getLastD_cons, List.map_cons, List.headD_cons]
    congr 1
    ring

theorem gapsOf_map_add (c : ℝ) : ∀ L : List ℝ, gapsOf (L.map fun z ↦ z + c) = gapsOf L
  | [] => rfl
  | [_] => rfl
  | a :: b :: L => by
    have := gapsOf_map_add c (b :: L)
    simp only [List.map_cons] at this ⊢
    rw [gapsOf, gapsOf, this, add_sub_add_right_eq_sub]

/-- A translation-invariant kernel is its transition kernel evaluated at the transitions (nonempty lists). -/
theorem transK_gaps {f : List ℝ → ℂ} (hf : TInv f) : ∀ L : List ℝ, L ≠ [] → transK f (gapsOf L) = f L
  | [], h => (h rfl).elim
  | a :: L, _ => by
    rw [transK, vertsOf_gapsOf]
    have e : (fun z ↦ z - (a :: L).getLastD 0) = fun z ↦ z + -(a :: L).getLastD 0 :=
      funext fun z ↦ sub_eq_add_neg _ _
    rw [e, hf]

/-- `moiE` sees its kernel only on nonempty lists. -/
theorem moiE_congr (lam : Fin d → ℝ) (P : Fin d → 𝕄) : ∀ (Xs : List 𝕄) (f g : List ℝ → ℂ),
    (∀ L : List ℝ, L ≠ [] → f L = g L) → moiE lam P Xs f = moiE lam P Xs g
  | [], f, g, h => by
    simp only [moiE]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [h _ (List.cons_ne_nil _ _)]
  | X :: Xs, f, g, h => by
    simp only [moiE]
    exact Finset.sum_congr rfl fun q _ ↦ by
      rw [moiE_congr lam P Xs _ _ fun L _ ↦ h _ (List.cons_ne_nil _ _)]

/-- Shifting all eigenvalues by `c` is shifting the kernel's arguments. -/
theorem moiE_add (lam : Fin d → ℝ) (P : Fin d → 𝕄) (c : ℝ) : ∀ (Xs : List 𝕄) (F : List ℝ → ℂ),
    moiE (fun q ↦ lam q + c) P Xs F = moiE lam P Xs fun L ↦ F (L.map fun z ↦ z + c)
  | [], F => by simp only [moiE, List.map_cons, List.map_nil]
  | X :: Xs, F => by
    simp only [moiE]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [moiE_add lam P c Xs]; rfl

/-- **The transition calculus**: `Σ g(λ_{q_0} − λ_{q_1}, …, λ_{q_{j−1}} − λ_{q_j}) P_{q_0} X_1 P_{q_1} ⋯ X_j P_{q_j}`,
a multivariable functional calculus of `\adj{H}` with one variable per transition. -/
def adjMOI (lam : Fin d → ℝ) (P : Fin d → 𝕄) (Xs : List 𝕄) (g : List ℝ → ℂ) : 𝕄 :=
  moiE lam P Xs fun L ↦ g (gapsOf L)

/-- The transition calculus does not see `H ↦ H + c` (eigenvalues shift, projections fixed). -/
theorem adjMOI_shift (lam : Fin d → ℝ) (P : Fin d → 𝕄) (Xs : List 𝕄) (g : List ℝ → ℂ) (c : ℝ) :
    adjMOI (fun q ↦ lam q + c) P Xs g = adjMOI lam P Xs g := by
  unfold adjMOI
  rw [moiE_add lam P c Xs]
  simp only [gapsOf_map_add]

/-- **(F4) at every order, in transition variables.** Under the hypotheses of `nfDrift_PhiOn_eq_driftKer`, with
`P_q(s)` the spectral projections of `H(s)` and `ψ_p(s) = A(s) e_p`, every universal drift kernel is translation
invariant, and
`ω_p^{(n)} = ∫₀¹ Σ_{t ∈ driftKer n} ⟨ψ_p, adjMOI λ(s) P(s) [H^{(α_1)}(s), …, H^{(α_j)}(s)] ϖ_t^{tr} ψ_p⟩ ds`
with `ϖ_t^{tr} = transK ϖ_t` a function of the transitions only. -/
theorem nfDrift_PhiOn_eq_adj {H A : ℝ → 𝕄} {lam : Fin d → ℝ → ℝ}
    (hHs : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ A (Icc 0 1) s)
    (hlam : ∀ v, ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ (lam v) (Icc 0 1) s)
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s)))
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, (star (A s) * derivWithin A (Icc 0 1) s) p p = 0) (p : Fin d) (n : ℕ) :
    (∀ t ∈ driftKer n, TInv t.2) ∧
    nfDrift lam A (PhiOn (Icc 0 1) H) p n = ∫ s in (0 : ℝ)..1, ((driftKer n).map fun t ↦
      (star (A s) * adjMOI (lam · s) (fun q ↦ A s * diagonal (fun x ↦ if x = q then (1 : ℂ) else 0) * star (A s))
        (t.1.map fun k ↦ iteratedDerivWithin k H (Icc 0 1) s) (transK t.2) * A s) p p).sum := by
  refine ⟨TIL_driftKer n, ?_⟩
  rw [nfDrift_PhiOn_eq_moi hHs hA hlam hsep hAu hAu' hHA hunit h0 p n]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  beta_reduce
  congr 1
  refine List.map_congr_left fun t ht ↦ ?_
  rw [adjMOI, moiE_congr _ _ _ t.2 _ fun L hL ↦ (transK_gaps (TIL_driftKer n t ht) L hL).symm]

end RoundedClocksExt
