/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersApproxInverseFull

/-!
# The unchanged rounded clock of the approximate inverse at flat ends (target H5, literal product)

`approx_inverse_full_flat` uses the end half steps `e^{−iG(0)/2}`, `e^{−iG(1)/2}`. Here it is shown that at a point
where `G` is flat (every derivative of order `≥ 1` vanishes) every inverse correction `Ψₙ` is flat, in particular
`Ψₙ = 0` there. So at flat ends `H^{(T)}(0) = G(0)` and `H^{(T)}(1) = G(1)`, and the **unchanged** rounded clock of
`H^{(T)}` (both half steps `e^{−iH^{(T)}(0)/2}`, `e^{−iH^{(T)}(1)/2}` included) follows `U_G(T)` to `O(T^{-K})`.
For nonflat `G` the unchanged clock fails (FORKS.md, `d = 1`, `G = s²`).

* `iterDC_iterDS_comm`: mixed partial derivatives within a box commute (symmetry of the second derivative).
* `iteratedDerivWithin_slice_flat`: if every `s`-derivative of `f(c, ·)` vanishes at `s₀` for all `c ∈ [0, ε]`,
  every `s`-derivative at `s₀` of `s ↦ ∂_c^n f(0, s)` vanishes.
* `psiInv_flat`: `Ψₙ` is flat wherever `G` is flat.
* `approx_inverse_clock_flat`: the unchanged rounded clock of `H^{(T)}` follows `U_G(T)` to `C/T^K`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff Nat
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

section MixedPartials

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Partial derivative in the first variable, within `S`. -/
def dCW (S : Set (ℝ × ℝ)) (f : ℝ × ℝ → F) : ℝ × ℝ → F := fun p ↦ fderivWithin ℝ f S p ((1 : ℝ), (0 : ℝ))

/-- Partial derivative in the second variable, within `S`. -/
def dSW (S : Set (ℝ × ℝ)) (f : ℝ × ℝ → F) : ℝ × ℝ → F := fun p ↦ fderivWithin ℝ f S p ((0 : ℝ), (1 : ℝ))

variable {a b a' b' : ℝ}


theorem uniqueDiffOn_box (hab : a < b) (hab' : a' < b') : UniqueDiffOn ℝ (Icc a b ×ˢ Icc a' b') :=
  (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hab')

theorem contDiffOn_dCW (hab : a < b) (hab' : a' < b') {f : ℝ × ℝ → F} (hf : ContDiffOn ℝ ∞ f (Icc a b ×ˢ Icc a' b')) :
    ContDiffOn ℝ ∞ (dCW (Icc a b ×ˢ Icc a' b') f) (Icc a b ×ˢ Icc a' b') :=
  (((contDiffOn_infty_iff_fderivWithin (uniqueDiffOn_box hab hab')).1 hf).2).clm_apply contDiffOn_const

theorem contDiffOn_dSW (hab : a < b) (hab' : a' < b') {f : ℝ × ℝ → F} (hf : ContDiffOn ℝ ∞ f (Icc a b ×ˢ Icc a' b')) :
    ContDiffOn ℝ ∞ (dSW (Icc a b ×ˢ Icc a' b') f) (Icc a b ×ˢ Icc a' b') :=
  (((contDiffOn_infty_iff_fderivWithin (uniqueDiffOn_box hab hab')).1 hf).2).clm_apply contDiffOn_const

theorem contDiffOn_iter_dCW (hab : a < b) (hab' : a' < b') :
    ∀ n {f : ℝ × ℝ → F}, ContDiffOn ℝ ∞ f (Icc a b ×ˢ Icc a' b') → ContDiffOn ℝ ∞ ((dCW (Icc a b ×ˢ Icc a' b'))^[n] f) (Icc a b ×ˢ Icc a' b')
  | 0, _, hf => hf
  | n + 1, _, hf => by
    rw [Function.iterate_succ_apply]; exact contDiffOn_iter_dCW hab hab' n (contDiffOn_dCW hab hab' hf)

theorem contDiffOn_iter_dSW (hab : a < b) (hab' : a' < b') :
    ∀ n {f : ℝ × ℝ → F}, ContDiffOn ℝ ∞ f (Icc a b ×ˢ Icc a' b') → ContDiffOn ℝ ∞ ((dSW (Icc a b ×ˢ Icc a' b'))^[n] f) (Icc a b ×ˢ Icc a' b')
  | 0, _, hf => hf
  | n + 1, _, hf => by
    rw [Function.iterate_succ_apply]; exact contDiffOn_iter_dSW hab hab' n (contDiffOn_dSW hab hab' hf)

theorem derivWithin_sliceC (hab : a < b) {f : ℝ × ℝ → F} (hf : DifferentiableOn ℝ f (Icc a b ×ˢ Icc a' b')) {p : ℝ × ℝ}
    (hp : p ∈ Icc a b ×ˢ Icc a' b') :
    derivWithin (fun c ↦ f (c, p.2)) (Icc a b) p.1 = dCW (Icc a b ×ˢ Icc a' b') f p := by
  have h1 : HasFDerivWithinAt f (fderivWithin ℝ f (Icc a b ×ˢ Icc a' b') p) (Icc a b ×ˢ Icc a' b') p := (hf _ hp).hasFDerivWithinAt
  have h2 : HasDerivWithinAt (fun c : ℝ ↦ (c, p.2)) ((1 : ℝ), (0 : ℝ)) (Icc a b) p.1 :=
    (hasDerivWithinAt_id p.1 _).prodMk (hasDerivWithinAt_const p.1 _ p.2)
  exact (h1.comp_hasDerivWithinAt p.1 h2 fun t ht ↦ Set.mk_mem_prod ht hp.2).derivWithin
    ((uniqueDiffOn_Icc hab) p.1 hp.1)

theorem derivWithin_sliceS (hab' : a' < b') {f : ℝ × ℝ → F} (hf : DifferentiableOn ℝ f (Icc a b ×ˢ Icc a' b')) {p : ℝ × ℝ}
    (hp : p ∈ Icc a b ×ˢ Icc a' b') :
    derivWithin (fun s ↦ f (p.1, s)) (Icc a' b') p.2 = dSW (Icc a b ×ˢ Icc a' b') f p := by
  have h1 : HasFDerivWithinAt f (fderivWithin ℝ f (Icc a b ×ˢ Icc a' b') p) (Icc a b ×ˢ Icc a' b') p := (hf _ hp).hasFDerivWithinAt
  have h2 : HasDerivWithinAt (fun s : ℝ ↦ (p.1, s)) ((0 : ℝ), (1 : ℝ)) (Icc a' b') p.2 :=
    (hasDerivWithinAt_const p.2 _ p.1).prodMk (hasDerivWithinAt_id p.2 _)
  exact (h1.comp_hasDerivWithinAt p.2 h2 fun t ht ↦ Set.mk_mem_prod hp.1 ht).derivWithin
    ((uniqueDiffOn_Icc hab') p.2 hp.2)

theorem iteratedDerivWithin_sliceC (hab : a < b) (hab' : a' < b') :
    ∀ n {f : ℝ × ℝ → F}, ContDiffOn ℝ ∞ f (Icc a b ×ˢ Icc a' b') → ∀ p ∈ Icc a b ×ˢ Icc a' b',
      iteratedDerivWithin n (fun c ↦ f (c, p.2)) (Icc a b) p.1 = (dCW (Icc a b ×ˢ Icc a' b'))^[n] f p
  | 0, _, _, _, _ => by simp
  | n + 1, f, hf, p, hp => by
    rw [iteratedDerivWithin_succ', Function.iterate_succ_apply]
    rw [← iteratedDerivWithin_sliceC hab hab' n (contDiffOn_dCW hab hab' hf) p hp]
    exact iteratedDerivWithin_congr
      (fun t ht ↦ derivWithin_sliceC (p := (t, p.2)) hab (hf.differentiableOn (by simp)) ⟨ht, hp.2⟩) hp.1

theorem iteratedDerivWithin_sliceS (hab : a < b) (hab' : a' < b') :
    ∀ n {f : ℝ × ℝ → F}, ContDiffOn ℝ ∞ f (Icc a b ×ˢ Icc a' b') → ∀ p ∈ Icc a b ×ˢ Icc a' b',
      iteratedDerivWithin n (fun s ↦ f (p.1, s)) (Icc a' b') p.2 = (dSW (Icc a b ×ˢ Icc a' b'))^[n] f p
  | 0, _, _, _, _ => by simp
  | n + 1, f, hf, p, hp => by
    rw [iteratedDerivWithin_succ', Function.iterate_succ_apply]
    rw [← iteratedDerivWithin_sliceS hab hab' n (contDiffOn_dSW hab hab' hf) p hp]
    exact iteratedDerivWithin_congr
      (fun t ht ↦ derivWithin_sliceS (p := (p.1, t)) hab' (hf.differentiableOn (by simp)) ⟨hp.1, ht⟩) hp.2

theorem closure_interior_box (hab : a < b) (hab' : a' < b') :
    Icc a b ×ˢ Icc a' b' ⊆ closure (interior (Icc a b ×ˢ Icc a' b')) := by
  rw [interior_prod_eq, interior_Icc, interior_Icc, closure_prod_eq, closure_Ioo hab.ne, closure_Ioo hab'.ne]

/-- Second derivative applied to `(v, w)`, written as a derivative of a partial derivative. -/
theorem fderivWithin_partial (hab : a < b) (hab' : a' < b') {f : ℝ × ℝ → F} (hf : ContDiffOn ℝ ∞ f (Icc a b ×ˢ Icc a' b'))
    {p : ℝ × ℝ} (hp : p ∈ Icc a b ×ˢ Icc a' b') (v w : ℝ × ℝ) :
    fderivWithin ℝ (fun q ↦ fderivWithin ℝ f (Icc a b ×ˢ Icc a' b') q w) (Icc a b ×ˢ Icc a' b') p v = fderivWithin ℝ (fderivWithin ℝ f (Icc a b ×ˢ Icc a' b')) (Icc a b ×ˢ Icc a' b') p v w := by
  have hd : DifferentiableWithinAt ℝ (fderivWithin ℝ f (Icc a b ×ˢ Icc a' b')) (Icc a b ×ˢ Icc a' b') p :=
    ((((contDiffOn_infty_iff_fderivWithin (uniqueDiffOn_box hab hab')).1 hf).2).differentiableOn
      (by simp)) p hp
  rw [fderivWithin_clm_apply ((uniqueDiffOn_box hab hab') p hp) hd (differentiableWithinAt_const w)]
  simp [fderivWithin_const_apply]

theorem dSW_dCW (hab : a < b) (hab' : a' < b') {f : ℝ × ℝ → F} (hf : ContDiffOn ℝ ∞ f (Icc a b ×ˢ Icc a' b')) :
    EqOn (dSW (Icc a b ×ˢ Icc a' b') (dCW (Icc a b ×ˢ Icc a' b') f)) (dCW (Icc a b ×ˢ Icc a' b') (dSW (Icc a b ×ˢ Icc a' b') f)) (Icc a b ×ˢ Icc a' b') := by
  intro p hp
  have hsym := (hf p hp).isSymmSndFDerivWithinAt
    (by simp only [minSmoothness_of_isRCLikeNormedField]; exact natCast_le_infty 2) (uniqueDiffOn_box hab hab')
    (closure_interior_box hab hab' hp) hp
  show fderivWithin ℝ (fun q ↦ fderivWithin ℝ f _ q ((1 : ℝ), (0 : ℝ))) _ p ((0 : ℝ), (1 : ℝ)) =
    fderivWithin ℝ (fun q ↦ fderivWithin ℝ f _ q ((0 : ℝ), (1 : ℝ))) _ p ((1 : ℝ), (0 : ℝ))
  rw [fderivWithin_partial hab hab' hf hp, fderivWithin_partial hab hab' hf hp]
  exact hsym _ _

theorem eqOn_dCW {f g : ℝ × ℝ → F} (h : EqOn f g (Icc a b ×ˢ Icc a' b')) : EqOn (dCW (Icc a b ×ˢ Icc a' b') f) (dCW (Icc a b ×ˢ Icc a' b') g) (Icc a b ×ˢ Icc a' b') :=
  fun p hp ↦ by simp only [dCW]; rw [fderivWithin_congr h (h hp)]

theorem eqOn_dSW {f g : ℝ × ℝ → F} (h : EqOn f g (Icc a b ×ˢ Icc a' b')) : EqOn (dSW (Icc a b ×ˢ Icc a' b') f) (dSW (Icc a b ×ˢ Icc a' b') g) (Icc a b ×ˢ Icc a' b') :=
  fun p hp ↦ by simp only [dSW]; rw [fderivWithin_congr h (h hp)]

theorem eqOn_iter_dCW : ∀ n {f g : ℝ × ℝ → F}, EqOn f g (Icc a b ×ˢ Icc a' b') → EqOn ((dCW (Icc a b ×ˢ Icc a' b'))^[n] f) ((dCW (Icc a b ×ˢ Icc a' b'))^[n] g) (Icc a b ×ˢ Icc a' b')
  | 0, _, _, h => h
  | n + 1, _, _, h => by
    simp only [Function.iterate_succ_apply]; exact eqOn_iter_dCW n (eqOn_dCW h)

theorem eqOn_iter_dSW : ∀ n {f g : ℝ × ℝ → F}, EqOn f g (Icc a b ×ˢ Icc a' b') → EqOn ((dSW (Icc a b ×ˢ Icc a' b'))^[n] f) ((dSW (Icc a b ×ˢ Icc a' b'))^[n] g) (Icc a b ×ˢ Icc a' b')
  | 0, _, _, h => h
  | n + 1, _, _, h => by
    simp only [Function.iterate_succ_apply]; exact eqOn_iter_dSW n (eqOn_dSW h)

theorem dSW_iter_dCW (hab : a < b) (hab' : a' < b') :
    ∀ n {f : ℝ × ℝ → F}, ContDiffOn ℝ ∞ f (Icc a b ×ˢ Icc a' b') →
      EqOn (dSW (Icc a b ×ˢ Icc a' b') ((dCW (Icc a b ×ˢ Icc a' b'))^[n] f)) ((dCW (Icc a b ×ˢ Icc a' b'))^[n] (dSW (Icc a b ×ˢ Icc a' b') f)) (Icc a b ×ˢ Icc a' b')
  | 0, _, _ => fun _ _ ↦ rfl
  | n + 1, f, hf => by
    simp only [Function.iterate_succ_apply]
    exact (dSW_iter_dCW hab hab' n (contDiffOn_dCW hab hab' hf)).trans
      (eqOn_iter_dCW n (dSW_dCW hab hab' hf))

/-- **Mixed partials commute** within a box. -/
theorem iterDC_iterDS_comm (hab : a < b) (hab' : a' < b') :
    ∀ j n {f : ℝ × ℝ → F}, ContDiffOn ℝ ∞ f (Icc a b ×ˢ Icc a' b') →
      EqOn ((dSW (Icc a b ×ˢ Icc a' b'))^[j] ((dCW (Icc a b ×ˢ Icc a' b'))^[n] f)) ((dCW (Icc a b ×ˢ Icc a' b'))^[n] ((dSW (Icc a b ×ˢ Icc a' b'))^[j] f)) (Icc a b ×ˢ Icc a' b')
  | 0, _, _, _ => fun _ _ ↦ rfl
  | j + 1, n, f, hf => by
    simp only [Function.iterate_succ_apply]
    exact (eqOn_iter_dSW j (dSW_iter_dCW hab hab' n hf)).trans
      (iterDC_iterDS_comm hab hab' j n (contDiffOn_dSW hab hab' hf))

/-- If every `s`-derivative of `f(c, ·)` vanishes at `s₀` for every `c ∈ [a, b]`, then every `s`-derivative at `s₀`
of `s ↦ ∂_c^n f(c₀, s)` vanishes. -/
theorem iteratedDerivWithin_slice_flat (hab : a < b) (hab' : a' < b') {f : ℝ × ℝ → F}
    (hf : ContDiffOn ℝ ∞ f (Icc a b ×ˢ Icc a' b')) {c₀ s₀ : ℝ} (hc₀ : c₀ ∈ Icc a b) (hs₀ : s₀ ∈ Icc a' b')
    (hz : ∀ c ∈ Icc a b, ∀ j, iteratedDerivWithin j (fun s ↦ f (c, s)) (Icc a' b') s₀ = 0) (n j : ℕ) :
    iteratedDerivWithin j (fun s ↦ iteratedDerivWithin n (fun c ↦ f (c, s)) (Icc a b) c₀) (Icc a' b') s₀ = 0 := by
  have e1 : iteratedDerivWithin j (fun s ↦ iteratedDerivWithin n (fun c ↦ f (c, s)) (Icc a b) c₀) (Icc a' b') s₀ =
      iteratedDerivWithin j (fun s ↦ (dCW (Icc a b ×ˢ Icc a' b'))^[n] f (c₀, s)) (Icc a' b') s₀ :=
    iteratedDerivWithin_congr (fun s hs ↦
      iteratedDerivWithin_sliceC (p := (c₀, s)) hab hab' n hf ⟨hc₀, hs⟩) hs₀
  rw [e1, iteratedDerivWithin_sliceS (p := (c₀, s₀)) hab hab' j (contDiffOn_iter_dCW hab hab' n hf) ⟨hc₀, hs₀⟩,
    iterDC_iterDS_comm hab hab' j n hf ⟨hc₀, hs₀⟩,
    ← iteratedDerivWithin_sliceC (p := (c₀, s₀)) hab hab' n (contDiffOn_iter_dSW hab hab' j hf) ⟨hc₀, hs₀⟩]
  have e2 : iteratedDerivWithin n (fun c ↦ (dSW (Icc a b ×ˢ Icc a' b'))^[j] f (c, s₀)) (Icc a b) c₀ =
      iteratedDerivWithin n (fun _ ↦ (0 : F)) (Icc a b) c₀ :=
    iteratedDerivWithin_congr (fun c hc ↦ by
      rw [← iteratedDerivWithin_sliceS (p := (c, s₀)) hab hab' j hf ⟨hc, hs₀⟩]; exact hz c hc j) hc₀
  rw [e2]
  simp

end MixedPartials

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

section ClockFlat

/-- The family `G − Σ_{l ≤ N} c^l Ψ_l` is flat at `s₀` if `G` and the `Ψ_l` are, with value `G(s₀)`. -/
theorem invFam_flat {G : ℝ → 𝕄} {Ψ : ℕ → ℝ → 𝕄} (hG : ContDiffOn ℝ ∞ G (Icc 0 1)) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (hflat : ∀ m, 1 ≤ m → iteratedDerivWithin m G (Icc 0 1) s₀ = 0) (c : ℝ) :
    ∀ N, (∀ l, 1 ≤ l → l ≤ N → ContDiffOn ℝ ∞ (Ψ l) (Icc 0 1)) →
      (∀ l, 1 ≤ l → l ≤ N → ∀ j, iteratedDerivWithin j (Ψ l) (Icc 0 1) s₀ = 0) →
      ContDiffOn ℝ ∞ (invFam G Ψ N c) (Icc 0 1) ∧ invFam G Ψ N c s₀ = G s₀ ∧
        ∀ m, 1 ≤ m → iteratedDerivWithin m (invFam G Ψ N c) (Icc 0 1) s₀ = 0
  | 0, _, _ => by rw [invFam_zero]; exact ⟨hG, rfl, hflat⟩
  | N + 1, hΨs, hΨz => by
    obtain ⟨ih1, ih2, ih3⟩ := invFam_flat hG hs₀ hflat c N (fun l h1 h2 ↦ hΨs l h1 (by omega))
      (fun l h1 h2 ↦ hΨz l h1 (by omega))
    have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
    have hP : ContDiffOn ℝ ∞ (c ^ (N + 1) • Ψ (N + 1)) (Icc 0 1) :=
      (hΨs (N + 1) (by omega) le_rfl).const_smul (c ^ (N + 1))
    have heq : invFam G Ψ (N + 1) c = invFam G Ψ N c - c ^ (N + 1) • Ψ (N + 1) := by
      rw [invFam_succ]; rfl
    rw [heq]
    refine ⟨ih1.sub hP, ?_, fun m hm ↦ ?_⟩
    · have h0 := hΨz (N + 1) (by omega) le_rfl 0
      rw [iteratedDerivWithin_zero] at h0
      simp [ih2, h0]
    · rw [iteratedDerivWithin_sub hs₀ hD ((ih1 s₀ hs₀).of_le (by exact_mod_cast le_top)) ((hP s₀ hs₀).of_le (by exact_mod_cast le_top)),
        iteratedDerivWithin_const_smul_field, ih3 m hm, hΨz (N + 1) (by omega) le_rfl m, smul_zero, sub_zero]


/-- **The inverse corrections are flat where `G` is flat.** If every derivative of order `≥ 1` of `G` vanishes at
`s₀ ∈ [0, 1]`, then every derivative of every order (including `0`) of every `Ψₙ`, `n ≥ 1`, vanishes at `s₀`. -/
theorem psiInv_flat {G : ℝ → 𝕄} (hG : ContDiffOn ℝ ∞ G (Icc 0 1))
    (hGh : ∀ s ∈ Icc (0 : ℝ) 1, (G s).IsHermitian) (hGu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (G s)))
    {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (hflat : ∀ m, 1 ≤ m → iteratedDerivWithin m G (Icc 0 1) s₀ = 0) :
    ∀ n, 1 ≤ n → ∀ j, iteratedDerivWithin j (psiInv G n) (Icc 0 1) s₀ = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn j
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hΨs : ∀ l, 1 ≤ l → l ≤ N → ContDiffOn ℝ ∞ (psiInv G l) (Icc 0 1) :=
    fun l _ _ ↦ psiInv_contDiffOn hG hGh hGu l
  have hΨh : ∀ l, 1 ≤ l → l ≤ N → ∀ s ∈ Icc (0 : ℝ) 1, (psiInv G l s).IsHermitian :=
    fun l h1 _ ↦ psiInv_isHermitian hG hGh hGu h1
  have hΨz : ∀ l, 1 ≤ l → l ≤ N → ∀ j, iteratedDerivWithin j (psiInv G l) (Icc 0 1) s₀ = 0 :=
    fun l h1 h2 ↦ ih l (by omega) h1
  obtain ⟨ε, hε, hε1, -, hna, -⟩ := (invGood hG hGh hGu N).2 (N + 1) (by omega)
  set f : ℝ × ℝ → 𝕄 := fun p ↦ invDefect G (psiInv G) N (N + 1) p.1 p.2 with hfdef
  have hf : ContDiffOn ℝ ∞ f (Icc 0 ε ×ˢ Icc 0 1) :=
    contDiffOn_invDefect (uniqueDiffOn_Icc hε) hG hΨs hna
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  -- every `s`-derivative of the defect vanishes at `s₀`
  have hz : ∀ c ∈ Icc (0 : ℝ) ε, ∀ j, iteratedDerivWithin j (fun s ↦ f (c, s)) (Icc 0 1) s₀ = 0 := by
    intro c hc j
    obtain ⟨hsm, hv, hd⟩ := invFam_flat hG hs₀ hflat c N hΨs hΨz
    have hcg := corrGen_flat_of_isUnit (invFam G (psiInv G) N c) (invFam_isHermitian hGh hΨh c)
      (hna c hc) hsm hs₀ hd (N + 1) c
    have hcs : ContDiffOn ℝ ∞ (corrGen (invFam G (psiInv G) N c)
        (PhiOn (Icc 0 1) (invFam G (psiInv G) N c)) (N + 1) c) (Icc 0 1) := by
      have := hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun s hs ↦ (⟨hc, hs⟩ : ((c, s) : ℝ × ℝ) ∈ Icc (0 : ℝ) ε ×ˢ Icc (0 : ℝ) 1))
      have h2 := this.add hG
      refine h2.congr fun s _ ↦ ?_
      simp [hfdef, invDefect]
    have hfe : (fun s ↦ f (c, s)) = corrGen (invFam G (psiInv G) N c)
        (PhiOn (Icc 0 1) (invFam G (psiInv G) N c)) (N + 1) c - G := by
      funext s; simp [hfdef, invDefect]
    rw [hfe]
    rcases Nat.eq_zero_or_pos j with h0 | hj
    · subst h0; simp [hcg.1, hv]
    · rw [iteratedDerivWithin_sub hs₀ hD ((hcs s₀ hs₀).of_le (by exact_mod_cast le_top))
        ((hG s₀ hs₀).of_le (by exact_mod_cast le_top)), hcg.2 j hj, hflat j hj, sub_zero]
  have hpsi : psiInv G (N + 1) = ((N + 1)! : ℝ)⁻¹ •
      fun s ↦ iteratedDerivWithin (N + 1) (fun c ↦ f (c, s)) (Icc 0 ε) 0 := by
    funext s
    rw [psiInv_succ]
    unfold psiStepInv
    rw [Nat.add_sub_cancel, iteratedDerivWithin_Icc_zero_eq _ hε hε1]
    rfl
  rw [hpsi, iteratedDerivWithin_const_smul_field,
    iteratedDerivWithin_slice_flat hε zero_lt_one hf ⟨le_rfl, hε.le⟩ hs₀ hz (N + 1) j, smul_zero]

/-- At a flat point the approximate inverse family equals the target: `H^{(T)}(s₀) = G(s₀)`. -/
theorem invFam_psiInv_flat_eq {G : ℝ → 𝕄} (hG : ContDiffOn ℝ ∞ G (Icc 0 1))
    (hGh : ∀ s ∈ Icc (0 : ℝ) 1, (G s).IsHermitian) (hGu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (G s)))
    {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (hflat : ∀ m, 1 ≤ m → iteratedDerivWithin m G (Icc 0 1) s₀ = 0)
    (K : ℕ) (c : ℝ) : invFam G (psiInv G) K c s₀ = G s₀ := by
  have h := psiInv_flat hG hGh hGu hs₀ hflat
  simp only [invFam]
  rw [Finset.sum_eq_zero fun l hl ↦ ?_, sub_zero]
  have := h l (Finset.mem_Icc.mp hl).1 0
  rw [iteratedDerivWithin_zero] at this
  rw [this, smul_zero]

/-- **The approximate inverse, unchanged rounded clock (target H5 as stated, flat ends).** Let `G` be `C^∞`,
Hermitian and non-aliased on `[0, 1]`, with every derivative of order `≥ 1` vanishing at `0` and at `1`, and
`K ∈ ℕ`. With `H^{(T)} = G − Σ_{n=1}^{K} T^{-n} Ψₙ` there are `T₀` and `C ≥ 0`, chosen before `T`, such that for
every integer `T ≥ T₀` and every evolution `U` of `t ↦ G(t/T)` on `[0, T]`, the rounded clock of `H^{(T)}`
(half steps of `H^{(T)}` at both ends) satisfies
`‖e^{−iH^{(T)}(1)/2} · e^{−iH^{(T)}((T−1)/T)} ⋯ e^{−iH^{(T)}(1/T)} · e^{−iH^{(T)}(0)/2} − U(T)‖ ≤ C/T^K`. -/
theorem approx_inverse_clock_flat {G : ℝ → 𝕄} (hG : ContDiffOn ℝ ∞ G (Icc 0 1))
    (hGh : ∀ s ∈ Icc (0 : ℝ) 1, (G s).IsHermitian) (hna : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), NonAliased (hGh s hs))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m G (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m G (Icc 0 1) 1 = 0) (K : ℕ) :
    ∃ T₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, T₀ ≤ T → ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ G (t / T)) U 0 T →
      ‖evol (invFam G (psiInv G) K (1 / T) 1) (1 / 2) *
          orderedProd (T - 1) (fun j ↦ evol (invFam G (psiInv G) K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) *
          evol (invFam G (psiInv G) K (1 / T) 0) (1 / 2) - U T‖ ≤ C / T ^ K := by
  have hGu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (G s)) :=
    fun s hs ↦ (isUnit_cellAvgL_iff_nonAliased (hGh s hs)).2 (hna s hs)
  obtain ⟨T₀, C, hC, h⟩ := approx_inverse_full_flat hG hGh hna hflat0 hflat1 K
  refine ⟨T₀, C, hC, fun T hT U hU ↦ ?_⟩
  rw [invFam_psiInv_flat_eq hG hGh hGu ⟨le_rfl, zero_le_one⟩ hflat0,
    invFam_psiInv_flat_eq hG hGh hGu ⟨zero_le_one, le_rfl⟩ hflat1]
  exact h T hT U hU

end ClockFlat

end RoundedClocksExt
