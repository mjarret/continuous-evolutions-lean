/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersLinearAll

/-!
# All orders: jet locality of the corrections, and linear response on the interval

The corrections `PhiOn D H n` of Definition 1 are built from the derivatives of `H` within `D`; the
value and the derivatives (within `D`) of `PhiOn D H n` at a point `s ∈ D` depend only on the jet of
`H` at `s` within `D`. This is the formal content of Lemma `reg`'s construction and it is what lets
the global statements of the note be read on an interval: a function of class `C^∞([0,1])` is
replaced, at each sample `s`, by its Taylor polynomial at `s`, which is globally smooth and has the
same jet.

* `iteratedFDerivWithin_comp_eq_of_jet`: Faà di Bruno locality — the `i`-th derivative of `G ∘ J`
  within `D` at `s` depends only on the `i`-jet of `J` at `s` within `D` (Mathlib's
  `iteratedFDerivWithin_comp` and the fact that `taylorComp` reads only the low-degree terms of the
  inner series, `taylorComp_congr_inner`).
* `PhiOn_jet_locality`: if `H`, `H'` have the same `N`-jet at `s` within `D`, `D'` (both of class
  `C^∞` with `S(ad_H)` invertible on the sets), then `Φₙ[H]⁽ᵏ⁾(s) = Φₙ[H']⁽ᵏ⁾(s)` for `n + k ≤ N`
  (derivatives within `D`, `D'`).
* `PhiOn_inter_open`: restricting `D` to `D ∩ V` (`V` open) does not change the corrections on `D ∩ V`.
* `iteratedDeriv_taylorWithinEval_center`: the Taylor polynomial `taylorWithinEval h N D s` has the
  jet of `h` at its centre.
* `linear_response_interval`, `linear_response_interval_isBigO`: Proposition `lin` at every order for
  `h ∈ C^∞([0,1])` and the interval corrections `PhiOn (Icc 0 1)`, the open point of FORKS F9.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

/-! ## Jets: general lemmas -/

section Jets

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The degree-`i` term of the composition of formal series depends only on the terms of the inner
series of degree `≤ i`. -/
theorem taylorComp_congr_inner (q : FormalMultilinearSeries ℝ F G)
    {p p' : FormalMultilinearSeries ℝ E F} {i : ℕ} (h : ∀ m ≤ i, p m = p' m) :
    q.taylorComp p i = q.taylorComp p' i := by
  unfold FormalMultilinearSeries.taylorComp
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  unfold FormalMultilinearSeries.compAlongOrderedFinpartition
  congr 1
  funext m
  exact h _ (c.partSize_le m)

/-- **Faà di Bruno locality.** The `i`-th derivative within `D` at `s` of `G ∘ J` depends only on
the `i`-jet of `J` at `s` within `D` (for `G` of class `C^i` at `J s`). -/
theorem iteratedFDerivWithin_comp_eq_of_jet {G : E → F} {J J' : ℝ → E} {D D' : Set ℝ} {s : ℝ}
    {i : ℕ} (hD : UniqueDiffOn ℝ D) (hD' : UniqueDiffOn ℝ D') (hs : s ∈ D) (hs' : s ∈ D')
    (hJ : ContDiffWithinAt ℝ i J D s) (hJ' : ContDiffWithinAt ℝ i J' D' s)
    (hG : ContDiffAt ℝ i G (J s))
    (hjet : ∀ m ≤ i, iteratedFDerivWithin ℝ m J D s = iteratedFDerivWithin ℝ m J' D' s) :
    iteratedFDerivWithin ℝ i (G ∘ J) D s = iteratedFDerivWithin ℝ i (G ∘ J') D' s := by
  have h0 : J s = J' s := by
    have := congrArg (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ ℝ) E ↦ L 0)
      (hjet 0 (Nat.zero_le _))
    simpa [iteratedFDerivWithin_zero_apply] using this
  have hG' : ContDiffAt ℝ i G (J' s) := by rw [← h0]; exact hG
  rw [iteratedFDerivWithin_comp (t := univ) hG.contDiffWithinAt hJ uniqueDiffOn_univ hD hs
      (mapsTo_univ _ _) le_rfl,
    iteratedFDerivWithin_comp (t := univ) hG'.contDiffWithinAt hJ' uniqueDiffOn_univ hD' hs'
      (mapsTo_univ _ _) le_rfl, h0]
  exact taylorComp_congr_inner _ fun m hm ↦ hjet m hm

/-- For curves, equality of iterated Fréchet derivatives within sets is equality of the iterated
derivatives. -/
theorem iteratedFDerivWithin_eq_iff_iteratedDerivWithin {f g : ℝ → E} {D D' : Set ℝ} {s t : ℝ}
    {m : ℕ} :
    iteratedFDerivWithin ℝ m f D s = iteratedFDerivWithin ℝ m g D' t ↔
      iteratedDerivWithin m f D s = iteratedDerivWithin m g D' t := by
  rw [iteratedFDerivWithin_eq_equiv_comp (f := f), iteratedFDerivWithin_eq_equiv_comp (f := g)]
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) E).injective.eq_iff

/-- Iterating iterated derivatives within a set (no hypotheses). -/
theorem iteratedDerivWithin_iteratedDerivWithin' (f : ℝ → E) (D : Set ℝ) (k : ℕ) :
    ∀ m, iteratedDerivWithin m (iteratedDerivWithin k f D) D = iteratedDerivWithin (m + k) f D := by
  intro m
  induction m with
  | zero => rw [iteratedDerivWithin_zero, Nat.zero_add]
  | succ m ih =>
    funext x
    have e : m + 1 + k = m + k + 1 := by omega
    rw [iteratedDerivWithin_succ, ih, e, iteratedDerivWithin_succ]

/-- The jet of a pair is the pair of the jets. -/
theorem iteratedFDerivWithin_prodMk_eq {f : ℝ → E} {g : ℝ → F} {D : Set ℝ}
    (hD : UniqueDiffOn ℝ D) {n : ℕ} (hf : ContDiffOn ℝ n f D) (hg : ContDiffOn ℝ n g D) {s : ℝ}
    (hs : s ∈ D) {m : ℕ} (hm : m ≤ n) :
    iteratedFDerivWithin ℝ m (fun x ↦ (f x, g x)) D s =
      (iteratedFDerivWithin ℝ m f D s).prod (iteratedFDerivWithin ℝ m g D s) :=
  (((hf.ftaylorSeriesWithin hD).prodMk (hg.ftaylorSeriesWithin hD)).eq_iteratedFDerivWithin_of_uniqueDiffOn
    (by exact_mod_cast hm) hD hs).symm

/-- The jet of a family is the family of the jets. -/
theorem iteratedFDerivWithin_pi_eq {ι : Type*} [Fintype ι] {F' : ι → Type*}
    [∀ i, NormedAddCommGroup (F' i)] [∀ i, NormedSpace ℝ (F' i)] {φ : ∀ i, ℝ → F' i} {D : Set ℝ}
    (hD : UniqueDiffOn ℝ D) {n : ℕ} (hφ : ∀ i, ContDiffOn ℝ n (φ i) D) {s : ℝ} (hs : s ∈ D)
    {m : ℕ} (hm : m ≤ n) :
    iteratedFDerivWithin ℝ m (fun x i ↦ φ i x) D s =
      ContinuousMultilinearMap.pi (fun i ↦ iteratedFDerivWithin ℝ m (φ i) D s) :=
  ((hasFTaylorSeriesUpToOn_pi (p' := fun i ↦ ftaylorSeriesWithin ℝ (φ i) D)).2
    (fun i ↦ (hφ i).ftaylorSeriesWithin hD)).eq_iteratedFDerivWithin_of_uniqueDiffOn
    (by exact_mod_cast hm) hD hs |>.symm

end Jets

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## Smoothness of the corrections under the invertibility hypothesis -/

-- `contDiffOn_PhiOn_of_isUnit` (Lemma `reg`, smooth case, under invertibility) now lives in `AllOrdersInterval`.

/-! ## Jet locality of the corrections -/

/-- **Jet locality of the corrections.** If `H` and `H'` have the same `N`-jet at `s` within `D`
and `D'`, then so do the corrections: `Φₙ[H]⁽ᵏ⁾(s) = Φₙ[H']⁽ᵏ⁾(s)` for `n + k ≤ N` (derivatives
within `D`, `D'`). Hypotheses: unique differentiability, `C^∞`, and invertibility of `S(ad_H)` on the
sets. -/
theorem PhiOn_jet_locality {D D' : Set ℝ} (hD : UniqueDiffOn ℝ D) (hD' : UniqueDiffOn ℝ D')
    {H H' : ℝ → 𝕄} (hH : ContDiffOn ℝ ∞ H D) (hH' : ContDiffOn ℝ ∞ H' D')
    (hu : ∀ x ∈ D, IsUnit (cellAvgL (H x))) (hu' : ∀ x ∈ D', IsUnit (cellAvgL (H' x)))
    {s : ℝ} (hs : s ∈ D) (hs' : s ∈ D') {N : ℕ}
    (hjet : ∀ k ≤ N, iteratedDerivWithin k H D s = iteratedDerivWithin k H' D' s) :
    ∀ n k, n + k ≤ N →
      iteratedDerivWithin k (PhiOn D H n) D s = iteratedDerivWithin k (PhiOn D' H' n) D' s := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hk
    cases n with
    | zero =>
      have e : PhiOn D H 0 = fun _ ↦ 0 := funext fun x ↦ PhiOn_zero D H x
      have e' : PhiOn D' H' 0 = fun _ ↦ 0 := funext fun x ↦ PhiOn_zero D' H' x
      rw [e, e', iteratedDerivWithin_const, iteratedDerivWithin_const]
    | succ n =>
      -- the recursion as a composition `G ∘ J`
      set N' := n + 2 with hN'
      set Φ := truncPhiOn D H (n + 1) with hΦ
      set Φ' := truncPhiOn D' H' (n + 1) with hΦ'
      set G : 𝕄 × (Fin N' → Fin N' → 𝕄) → 𝕄 := fun p ↦
        (-I) • cellAvgInv p.1 (dysonG (fun m τ ↦ genJet N' m (p, τ)) (n + 1) (1 / 2)) with hG
      set J : ℝ → 𝕄 × (Fin N' → Fin N' → 𝕄) := fun x ↦ (H x, jetOn D H Φ N' x) with hJ
      set J' : ℝ → 𝕄 × (Fin N' → Fin N' → 𝕄) := fun x ↦ (H' x, jetOn D' H' Φ' N' x) with hJ'
      have eJ : PhiOn D H (n + 1) = G ∘ J := by
        funext x
        rw [PhiOn_succ, Function.comp_apply, cellCoeffOn, dysonOn_eq_jet H Φ (N := N') (by omega) x (1 / 2)]
      have eJ' : PhiOn D' H' (n + 1) = G ∘ J' := by
        funext x
        rw [PhiOn_succ, Function.comp_apply, cellCoeffOn, dysonOn_eq_jet H' Φ' (N := N') (by omega) x (1 / 2)]
      -- smoothness of the corrections used
      have hΦsm : ∀ l, ContDiffOn ℝ ∞ (Φ l) D := fun l ↦ by
        rw [hΦ]; unfold truncPhiOn
        split_ifs with h
        · exact contDiffOn_PhiOn_of_isUnit hD H hu hH l
        · exact contDiffOn_const
      have hΦsm' : ∀ l, ContDiffOn ℝ ∞ (Φ' l) D' := fun l ↦ by
        rw [hΦ']; unfold truncPhiOn
        split_ifs with h
        · exact contDiffOn_PhiOn_of_isUnit hD' H' hu' hH' l
        · exact contDiffOn_const
      have hjetsm : ContDiffOn ℝ ∞ (fun x ↦ jetOn D H Φ N' x) D := contDiffOn_jetOn hD hH hΦsm N'
      have hjetsm' : ContDiffOn ℝ ∞ (fun x ↦ jetOn D' H' Φ' N' x) D' :=
        contDiffOn_jetOn hD' hH' hΦsm' N'
      have hJsm : ContDiffOn ℝ ∞ J D := hH.prodMk hjetsm
      have hJsm' : ContDiffOn ℝ ∞ J' D' := hH'.prodMk hjetsm'
      -- smoothness of the outer map at `J s`
      have hGsm : ContDiffAt ℝ k G (J s) := by
        have hinv : ContDiffAt ℝ k (fun p : 𝕄 × (Fin N' → Fin N' → 𝕄) ↦ cellAvgInv p.1) (J s) := by
          have h1 := contDiffAt_ringInverse (𝕜 := ℝ) (R := 𝕄 →L[ℝ] 𝕄) (n := k) (hu s hs).unit
          have h2 : ContDiffAt ℝ k (fun p : 𝕄 × (Fin N' → Fin N' → 𝕄) ↦ cellAvgL p.1) (J s) :=
            ((contDiff_cellAvgL_mat (d := d)).of_le (natCast_le_infty _)).contDiffAt.comp (J s) contDiffAt_fst
          exact h1.comp (J s) h2
        have hdys : ContDiffAt ℝ k (fun p : 𝕄 × (Fin N' → Fin N' → 𝕄) ↦
            dysonG (fun m τ ↦ genJet N' m (p, τ)) (n + 1) (1 / 2)) (J s) := by
          have h1 : ContDiff ℝ ∞ (fun x : 𝕄 × (Fin N' → Fin N' → 𝕄) ↦
              ((x, (1 / 2 : ℝ)) : (𝕄 × (Fin N' → Fin N' → 𝕄)) × ℝ)) :=
            contDiff_id.prodMk contDiff_const
          exact (((contDiff_dysonG_param (fun m ↦ contDiff_genJet N' m) (n + 1)).comp h1).of_le
            (natCast_le_infty _)).contDiffAt
        exact (hinv.clm_apply hdys).const_smul (-I)
      -- the jets of `J` and `J'` agree to order `k`
      have hjetJ : ∀ m ≤ k, iteratedFDerivWithin ℝ m J D s = iteratedFDerivWithin ℝ m J' D' s := by
        intro m hm
        rw [hJ, hJ', iteratedFDerivWithin_prodMk_eq hD (hH.of_le (natCast_le_infty _)) (hjetsm.of_le (natCast_le_infty _)) hs hm,
          iteratedFDerivWithin_prodMk_eq hD' (hH'.of_le (natCast_le_infty _)) (hjetsm'.of_le (natCast_le_infty _)) hs' hm]
        congr 1
        · exact iteratedFDerivWithin_eq_iff_iteratedDerivWithin.2 (hjet m (by omega))
        · rw [iteratedFDerivWithin_pi_eq (φ := fun l x ↦ jetOn D H Φ N' x l) hD
              (fun l ↦ (contDiffOn_pi.1 (hjetsm.of_le (natCast_le_infty _))) l) hs hm,
            iteratedFDerivWithin_pi_eq (φ := fun l x ↦ jetOn D' H' Φ' N' x l) hD'
              (fun l ↦ (contDiffOn_pi.1 (hjetsm'.of_le (natCast_le_infty _))) l) hs' hm]
          congr 1
          funext l
          rw [iteratedFDerivWithin_pi_eq (φ := fun k' x ↦ jetOn D H Φ N' x l k') hD
              (fun k' ↦ (contDiffOn_pi.1 ((contDiffOn_pi.1 (hjetsm.of_le (natCast_le_infty _))) l)) k') hs hm,
            iteratedFDerivWithin_pi_eq (φ := fun k' x ↦ jetOn D' H' Φ' N' x l k') hD'
              (fun k' ↦ (contDiffOn_pi.1 ((contDiffOn_pi.1 (hjetsm'.of_le (natCast_le_infty _))) l)) k') hs' hm]
          congr 1
          funext k'
          rw [iteratedFDerivWithin_eq_iff_iteratedDerivWithin]
          simp only [jetOn]
          by_cases hlk : (l : ℕ) + (k' : ℕ) < N'
          · simp only [if_pos hlk]
            rw [iteratedDerivWithin_iteratedDerivWithin', iteratedDerivWithin_iteratedDerivWithin']
            by_cases hl : (l : ℕ) = 0
            · simp only [if_pos hl]
              exact hjet (m + k') (by omega)
            · simp only [if_neg hl]
              rw [hΦ, hΦ']
              unfold truncPhiOn
              by_cases hl' : (l : ℕ) < n + 1
              · rw [if_pos hl', if_pos hl']
                exact ih l hl' (m + k') (by omega)
              · rw [if_neg hl', if_neg hl']
                show iteratedDerivWithin _ (fun _ ↦ (0 : 𝕄)) D s =
                  iteratedDerivWithin _ (fun _ ↦ (0 : 𝕄)) D' s
                rw [iteratedDerivWithin_const, iteratedDerivWithin_const]
          · simp only [if_neg hlk]
            rw [iteratedDerivWithin_const, iteratedDerivWithin_const]
      rw [eJ, eJ', ← iteratedFDerivWithin_eq_iff_iteratedDerivWithin]
      exact iteratedFDerivWithin_comp_eq_of_jet hD hD' hs hs' ((hJsm.of_le (natCast_le_infty _)) s hs)
        ((hJsm'.of_le (natCast_le_infty _)) s hs') hGsm hjetJ

/-! ## Restriction to open subsets -/

theorem jetOn_inter_open {D V : Set ℝ} (hV : IsOpen V) (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (N : ℕ)
    {x : ℝ} (hx : x ∈ V) : jetOn (D ∩ V) H Φ N x = jetOn D H Φ N x := by
  funext l k
  unfold jetOn
  by_cases h : (l : ℕ) + (k : ℕ) < N
  · simp only [if_pos h]
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_inter_open hV hx]
  · simp only [if_neg h]

theorem dysonOn_inter_open {D V : Set ℝ} (hV : IsOpen V) (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) {x : ℝ}
    (hx : x ∈ V) : dysonOn (D ∩ V) H Φ x = dysonOn D H Φ x := by
  funext q τ
  rw [dysonOn_eq_jet H Φ (Nat.lt_succ_self q) x τ, dysonOn_eq_jet H Φ (Nat.lt_succ_self q) x τ,
    jetOn_inter_open hV H Φ (q + 1) hx]

/-- The corrections on `D ∩ V` (`V` open) are the corrections on `D`, on `D ∩ V`. -/
theorem PhiOn_inter_open {D V : Set ℝ} (hV : IsOpen V) (H : ℝ → 𝕄) :
    ∀ n, EqOn (PhiOn (D ∩ V) H n) (PhiOn D H n) (D ∩ V) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx
    cases n with
    | zero => rw [PhiOn_zero, PhiOn_zero]
    | succ n =>
      have hc := dysonOn_congr (D := D ∩ V) H (Φ := truncPhiOn (D ∩ V) H (n + 1))
        (Φ' := truncPhiOn D H (n + 1)) hx (n + 1) (fun l _ _ y hy ↦ by
          unfold truncPhiOn
          split_ifs with h
          · exact ih l h hy
          · rfl) (1 / 2)
      rw [PhiOn_succ, PhiOn_succ, cellCoeffOn, cellCoeffOn, hc, dysonOn_inter_open hV H _ hx.2]

/-! ## The Taylor polynomial has the jet of its centre -/

section Taylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiff_taylorWithinEval (h : ℝ → E) (N : ℕ) (D : Set ℝ) (s : ℝ) :
    ContDiff ℝ ∞ (fun x ↦ taylorWithinEval h N D s x) := by
  have : (fun x ↦ taylorWithinEval h N D s x) = fun x ↦ ∑ k ∈ Finset.range (N + 1),
      ((k.factorial : ℝ)⁻¹ * (x - s) ^ k) • iteratedDerivWithin k h D s :=
    funext fun x ↦ taylor_within_apply h N D s x
  rw [this]
  exact ContDiff.sum fun k _ ↦
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow k)).smul contDiff_const

/-- `(d/dx)^j` of the Taylor polynomial of `h` of order `N` at `s`, evaluated at `s`, is
`h⁽ʲ⁾(s)` (derivatives within `D`) for `j ≤ N`. -/
theorem iteratedDeriv_taylorWithinEval_center (h : ℝ → E) (N : ℕ) (D : Set ℝ) (s : ℝ) {j : ℕ}
    (hj : j ≤ N) :
    iteratedDeriv j (fun x ↦ taylorWithinEval h N D s x) s = iteratedDerivWithin j h D s := by
  have e : (fun x ↦ taylorWithinEval h N D s x) = ∑ k ∈ Finset.range (N + 1),
      fun x ↦ ((k.factorial : ℝ)⁻¹ * (x - s) ^ k) • iteratedDerivWithin k h D s := by
    funext x
    rw [taylor_within_apply, Finset.sum_apply]
  rw [e, iteratedDeriv_sum (fun k _ ↦ ((contDiff_const.mul
    ((contDiff_id.sub contDiff_const).pow k)).smul contDiff_const).contDiffAt)]
  have hterm : ∀ k ∈ Finset.range (N + 1),
      iteratedDeriv j (fun x ↦ ((k.factorial : ℝ)⁻¹ * (x - s) ^ k) • iteratedDerivWithin k h D s) s
        = if j = k then iteratedDerivWithin k h D s else 0 := by
    intro k _
    rw [iteratedDeriv_smul_const ((contDiff_const.mul
      ((contDiff_id.sub contDiff_const).pow k)).contDiffAt)]
    have e2 : (fun x : ℝ ↦ (k.factorial : ℝ)⁻¹ * (x - s) ^ k) =
        fun x ↦ (k.factorial : ℝ)⁻¹ * (fun z ↦ (z - s) ^ k) x := rfl
    rw [e2, iteratedDeriv_const_mul_field]
    have e3 : (fun z : ℝ ↦ (z - s) ^ k) = fun z ↦ (fun y : ℝ ↦ y ^ k) (z - s) := rfl
    rw [e3, iteratedDeriv_comp_sub_const j (fun y : ℝ ↦ y ^ k) s]
    simp only [sub_self, iteratedDeriv_fun_pow_zero]
    split_ifs with hjk
    · subst hjk
      rw [inv_mul_cancel₀ (by exact_mod_cast (Nat.factorial_pos j).ne'), one_smul]
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  rw [if_pos (Finset.mem_range.2 (by omega))]

end Taylor

/-! ## Proposition `lin` on the interval -/

/-- `S(ad_{H₀ + δ h(x)})` is invertible for `(δ, x)` in a product neighbourhood of `(0, s)`. -/
theorem exists_nhds_isUnit_cellAvgL_linFam (H₀ : 𝕄) (hunit : IsUnit (cellAvgL H₀)) {h : ℝ → 𝕄}
    (hh : Continuous h) (s : ℝ) :
    ∃ ε > 0, ∃ V : Set ℝ, IsOpen V ∧ s ∈ V ∧
      ∀ δ : ℝ, |δ| < ε → ∀ x ∈ V, IsUnit (cellAvgL (H₀ + δ • h x)) := by
  have hF : Continuous (fun p : ℝ × ℝ ↦ cellAvgL (H₀ + p.1 • h p.2)) :=
    (contDiff_cellAvgL_mat (d := d)).continuous.comp
      (continuous_const.add (continuous_fst.smul (hh.comp continuous_snd)))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (Units.isOpen (R := 𝕄 →L[ℝ] 𝕄)) (cellAvgL H₀) hunit
  have hmem : (fun p : ℝ × ℝ ↦ cellAvgL (H₀ + p.1 • h p.2)) ⁻¹' Metric.ball (cellAvgL H₀) r ∈
      𝓝 ((0 : ℝ), s) := by
    refine hF.continuousAt.preimage_mem_nhds ?_
    simp only [zero_smul, add_zero]
    exact Metric.ball_mem_nhds (α := 𝕄 →L[ℝ] 𝕄) (cellAvgL H₀) hr
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 hmem
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_nhds_iff.1 hu
  obtain ⟨V, hVv, hVo, hsV⟩ := mem_nhds_iff.1 hv
  refine ⟨ε, hε, V, hVo, hsV, fun δ hδ x hx ↦ ?_⟩
  have h1 : (fun p : ℝ × ℝ ↦ cellAvgL (H₀ + p.1 • h p.2)) (δ, x) ∈ Metric.ball (cellAvgL H₀) r :=
    Set.mem_preimage.1
      (huv (Set.mk_mem_prod (hεu (Metric.mem_ball.2 (by rwa [Real.dist_eq, sub_zero]))) (hVv hx)))
  have h2 : IsUnit ((fun p : ℝ × ℝ ↦ cellAvgL (H₀ + p.1 • h p.2)) (δ, x)) := hball h1
  exact h2

/-- **Jet locality applied to Proposition `lin`.** Near `δ = 0`, the interval correction
`Φₙ[H₀ + δh]` at `s ∈ [0,1]` (derivatives within `[0,1]`) is the global correction of
`H₀ + δ P` with `P` the Taylor polynomial of `h` of order `n` at `s` (derivatives within `[0,1]`). -/
theorem PhiOn_linFam_eq_Phi_taylor (H₀ : 𝕄) (hunit : IsUnit (cellAvgL H₀)) {h : ℝ → 𝕄}
    (hh : ContDiffOn ℝ ∞ h (Icc 0 1)) (n : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (fun δ : ℝ ↦ PhiOn (Icc 0 1) (linFam H₀ h δ) n s) =ᶠ[𝓝 0]
      fun δ ↦ Phi (linFam H₀ (fun x ↦ taylorWithinEval h n (Icc 0 1) s x) δ) n s := by
  set P : ℝ → 𝕄 := fun x ↦ taylorWithinEval h n (Icc 0 1) s x with hP
  have hPsm : ContDiff ℝ ∞ P := contDiff_taylorWithinEval h n (Icc 0 1) s
  set ht : ℝ → 𝕄 := fun x ↦ h (projIcc (0 : ℝ) 1 zero_le_one x) with hht
  have htc : Continuous ht :=
    hh.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun x ↦ (projIcc (0 : ℝ) 1 zero_le_one x).2)
  have hteq : ∀ x ∈ Icc (0 : ℝ) 1, ht x = h x := fun x hx ↦ by
    simp only [hht, projIcc_of_mem _ hx]
  obtain ⟨ε₁, hε₁, V₁, hV₁o, hsV₁, hV₁⟩ := exists_nhds_isUnit_cellAvgL_linFam H₀ hunit htc s
  obtain ⟨ε₂, hε₂, V₂, hV₂o, hsV₂, hV₂⟩ :=
    exists_nhds_isUnit_cellAvgL_linFam H₀ hunit hPsm.continuous s
  have hmem : Metric.ball (0 : ℝ) (min ε₁ ε₂) ∈ 𝓝 (0 : ℝ) :=
    Metric.ball_mem_nhds 0 (lt_min hε₁ hε₂)
  filter_upwards [hmem] with δ hδ
  have hδ' : |δ| < min ε₁ ε₂ := by
    have := Metric.mem_ball.1 hδ
    rwa [Real.dist_eq, sub_zero] at this
  have hδ₁ : |δ| < ε₁ := lt_of_lt_of_le hδ' (min_le_left _ _)
  have hδ₂ : |δ| < ε₂ := lt_of_lt_of_le hδ' (min_le_right _ _)
  set V := V₁ ∩ V₂ with hV
  have hVo : IsOpen V := hV₁o.inter hV₂o
  have hsV : s ∈ V := ⟨hsV₁, hsV₂⟩
  have hDu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ∩ V) := (uniqueDiffOn_Icc zero_lt_one).inter hVo
  have hsm : ContDiffOn ℝ ∞ (linFam H₀ h δ) (Icc (0 : ℝ) 1 ∩ V) := by
    show ContDiffOn ℝ ∞ (fun x ↦ H₀ + δ • h x) _
    exact (contDiffOn_const.add (hh.const_smul δ)).mono inter_subset_left
  have hsm' : ContDiffOn ℝ ∞ (linFam H₀ P δ) V := by
    show ContDiffOn ℝ ∞ (fun x ↦ H₀ + δ • P x) _
    exact (contDiff_const.add (hPsm.const_smul δ)).contDiffOn
  have hu : ∀ x ∈ Icc (0 : ℝ) 1 ∩ V, IsUnit (cellAvgL (linFam H₀ h δ x)) := by
    intro x hx
    have := hV₁ δ hδ₁ x hx.2.1
    rw [hteq x hx.1] at this
    exact this
  have hu' : ∀ x ∈ V, IsUnit (cellAvgL (linFam H₀ P δ x)) := fun x hx ↦ hV₂ δ hδ₂ x hx.2
  have hjet : ∀ k ≤ n, iteratedDerivWithin k (linFam H₀ h δ) (Icc (0 : ℝ) 1 ∩ V) s =
      iteratedDerivWithin k (linFam H₀ P δ) V s := by
    intro k hk
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedFDerivWithin_inter_open hVo hsV,
      ← iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_of_isOpen hVo hsV]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [iteratedDerivWithin_zero, iteratedDeriv_zero]
      have h0 := iteratedDeriv_taylorWithinEval_center h n (Icc 0 1) s (Nat.zero_le n)
      rw [iteratedDeriv_zero, iteratedDerivWithin_zero] at h0
      show H₀ + δ • h s = H₀ + δ • taylorWithinEval h n (Icc 0 1) s s
      rw [h0]
    · show iteratedDerivWithin k (fun x ↦ H₀ + δ • h x) (Icc 0 1) s =
        iteratedDeriv k (fun x ↦ H₀ + δ • P x) s
      rw [iteratedDerivWithin_const_add hk0, iteratedDeriv_const_add hk0,
        show (fun x ↦ δ • h x) = δ • h from rfl, show (fun x ↦ δ • P x) = δ • P from rfl,
        iteratedDerivWithin_const_smul hs (uniqueDiffOn_Icc zero_lt_one) δ
          ((hh.of_le (natCast_le_infty _)) s hs),
        iteratedDeriv_const_smul (hPsm.of_le (natCast_le_infty _)).contDiffAt δ,
        iteratedDeriv_taylorWithinEval_center h n (Icc 0 1) s hk]
  have key := PhiOn_jet_locality hDu hVo.uniqueDiffOn hsm hsm' hu hu' ⟨hs, hsV⟩ hsV hjet n 0
    (by omega)
  rw [iteratedDerivWithin_zero, iteratedDerivWithin_zero] at key
  rw [← PhiOn_inter_open hVo (linFam H₀ h δ) n ⟨hs, hsV⟩, key, ← PhiOn_univ,
    ← PhiOn_inter_open hVo (linFam H₀ P δ) n ⟨mem_univ s, hsV⟩, Set.univ_inter]

/-- **Proposition `lin` of `allorders.tex` on the interval, every order.** For `h ∈ C^∞([0,1])`
and the interval corrections `PhiOn (Icc 0 1)` (derivatives within `[0,1]`),
`d/dδ|₀ Φₙ[H₀ + δh](s) = (-i)ⁿ/n! (κ̂⁽ⁿ⁾/κ̂)(ad_{H₀}) h⁽ⁿ⁾(s)` at every `s ∈ [0,1]`, `n ≥ 1`. -/
theorem linear_response_interval (H₀ : 𝕄) {U : 𝕄} {lam : Fin d → ℝ} (hUU : star U * U = 1)
    (hUU' : U * star U = 1) (hHU : H₀ = U * diagonal (fun i ↦ (lam i : ℂ)) * star U)
    (hwidth : ∀ p q, |lam p - lam q| < 2 * π) {h : ℝ → 𝕄} (hh : ContDiffOn ℝ ∞ h (Icc 0 1))
    {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun δ : ℝ ↦ PhiOn (Icc 0 1) (linFam H₀ h δ) n s)
      (adFunC U lam (linCoeff n) (iteratedDerivWithin n h (Icc 0 1) s)) 0 := by
  have hunit := isUnit_cellAvgL hUU hUU' hHU hwidth
  have hEq := PhiOn_linFam_eq_Phi_taylor H₀ hunit hh n hs
  rw [hEq.hasDerivAt_iff, ← iteratedDeriv_taylorWithinEval_center h n (Icc 0 1) s le_rfl]
  exact linear_response H₀ hUU hUU' hHU hwidth (contDiff_taylorWithinEval h n (Icc 0 1) s) hn s

/-- Proposition `lin` on the interval in the note's `O(δ²)` form. -/
theorem linear_response_interval_isBigO (H₀ : 𝕄) {U : 𝕄} {lam : Fin d → ℝ}
    (hUU : star U * U = 1) (hUU' : U * star U = 1)
    (hHU : H₀ = U * diagonal (fun i ↦ (lam i : ℂ)) * star U)
    (hwidth : ∀ p q, |lam p - lam q| < 2 * π) {h : ℝ → 𝕄} (hh : ContDiffOn ℝ ∞ h (Icc 0 1))
    {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (fun δ : ℝ ↦ PhiOn (Icc 0 1) (linFam H₀ h δ) n s -
        δ • adFunC U lam (linCoeff n) (iteratedDerivWithin n h (Icc 0 1) s))
      =O[𝓝 0] fun δ : ℝ ↦ δ ^ 2 := by
  have hunit := isUnit_cellAvgL hUU hUU' hHU hwidth
  have hEq := PhiOn_linFam_eq_Phi_taylor H₀ hunit hh n hs
  rw [← iteratedDeriv_taylorWithinEval_center h n (Icc 0 1) s le_rfl]
  refine (linear_response_isBigO H₀ hUU hUU' hHU hwidth
    (contDiff_taylorWithinEval h n (Icc 0 1) s) hn s).congr' ?_ EventuallyEq.rfl
  filter_upwards [hEq] with δ hδ
  rw [hδ]

end RoundedClocksExt
