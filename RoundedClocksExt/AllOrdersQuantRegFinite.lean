/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersQuantReg

/-!
# The quantitative Lemma `reg` in the finite classes

The dimension-free Lemma `reg` of `AllOrdersQuantReg` (`exists_bound_PhiOn`) assumes `H ∈ C^∞(D)`.
The note states Theorem `all` for `H ∈ C^{K+1}([0, 1])`; this file proves the same bound under the
note's regularity: for `H ∈ C^{n+k}(D)` (the derivatives that actually enter `Φₙ^{(k)}`),
`‖Φₙ^{(k)}(s)‖ ≤ C(n, k, w, b)` (`exists_bound_PhiOn_finite`). The proof is the same induction; the
only change is the order bookkeeping: the jet `(H, Φ_{≤n})` of order `n + 2` is `C^k` when
`H ∈ C^{n+1+k}` (`contDiffOn_jet_truncPhiOn_finite`, from the finite Lemma `reg`
`contDiffOn_PhiOn_finite_of_isUnit`: `H ∈ C^N ⇒ Φₙ ∈ C^{N-n}`), and the Faà di Bruno step and the
jet-norm lemma only need that smoothness (`norm_iteratedDerivWithin_PhiOn_succ_le_finite`,
`norm_iteratedFDerivWithin_jet_le_finite`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **Lemma `reg` (finite classes), with the invertibility of `S(ad_H)` as hypothesis:** for
`H ∈ C^N(D)` with `S(ad_{H(s)})` invertible on `D`, `Φₙ ∈ C^{N-n}(D)` for `n ≤ N`. -/
theorem contDiffOn_PhiOn_finite_of_isUnit {D : Set ℝ} (hD : UniqueDiffOn ℝ D) (H : ℝ → 𝕄)
    (hu : ∀ s ∈ D, IsUnit (cellAvgL (H s))) (N : ℕ) (hsm : ContDiffOn ℝ (N : WithTop ℕ∞) H D) :
    ∀ n, n ≤ N → ContDiffOn ℝ ((N - n : ℕ) : WithTop ℕ∞) (PhiOn D H n) D := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hnN
    cases n with
    | zero =>
      have : PhiOn D H 0 = fun _ ↦ 0 := funext fun s ↦ PhiOn_zero D H s
      rw [this]; exact contDiffOn_const
    | succ n =>
      have hent : ∀ l k : ℕ, l + k ≤ n + 1 → ContDiffOn ℝ ((N - (n + 1) : ℕ) : WithTop ℕ∞)
          (iteratedDerivWithin k (if l = 0 then H else truncPhiOn D H (n + 1) l) D) D := by
        intro l k hlk
        split_ifs with hl
        · exact contDiffOn_iteratedDerivWithin_of_le hD hsm k _ (by omega)
        · unfold truncPhiOn
          split_ifs with hl'
          · exact contDiffOn_iteratedDerivWithin_of_le hD (ih l hl' (by omega)) k _ (by omega)
          · have h0 : (0 : ℝ → 𝕄) = fun _ ↦ (0 : 𝕄) := rfl
            rw [h0]
            exact contDiffOn_iteratedDerivWithin_of_le hD (n := k + (N - (n + 1)))
              contDiffOn_const k _ le_rfl
      have hc := contDiffOn_cellCoeffOn' (n + 1) (natCast_le_infty _) hent
      have : PhiOn D H (n + 1) =
          fun s ↦ (-I) • cellAvgInv (H s) (cellCoeffOn D H (truncPhiOn D H (n + 1)) (n + 1) s) :=
        funext fun s ↦ PhiOn_succ D H n s
      rw [this]
      intro s hs
      have hinv := contDiffWithinAt_cellAvgInv_on' (natCast_le_infty _) hsm hs (hu s hs)
      exact ((hinv.of_le (natCast_le_natCast (by omega))).clm_apply (hc s hs)).const_smul (-I)

/-- The jet map `x ↦ (H x, jetOn D H (truncPhiOn D H (n+1)) (n+2) x)` is `C^k` on `D` when
`H ∈ C^{n+1+k}(D)` and `S(ad_H)` is invertible on `D` (second component separately). -/
theorem contDiffOn_jet_truncPhiOn_finite {D : Set ℝ} (hD : UniqueDiffOn ℝ D) (H : ℝ → 𝕄)
    (hu : ∀ s ∈ D, IsUnit (cellAvgL (H s))) (n k : ℕ)
    (hH : ContDiffOn ℝ ((n + 1 + k : ℕ) : WithTop ℕ∞) H D) :
    ContDiffOn ℝ k (fun x ↦ (H x, jetOn D H (truncPhiOn D H (n + 1)) (n + 2) x)) D ∧
      ContDiffOn ℝ k (fun x ↦ jetOn D H (truncPhiOn D H (n + 1)) (n + 2) x) D := by
  have hjet : ContDiffOn ℝ k (fun x ↦ jetOn D H (truncPhiOn D H (n + 1)) (n + 2) x) D := by
    refine contDiffOn_jetOn' fun l j hlj ↦ ?_
    split_ifs with hl
    · exact contDiffOn_iteratedDerivWithin_of_le hD hH j k (by omega)
    · unfold truncPhiOn
      split_ifs with hl'
      · exact contDiffOn_iteratedDerivWithin_of_le hD
          (contDiffOn_PhiOn_finite_of_isUnit hD H hu (n + 1 + k) hH l (by omega)) j k (by omega)
      · have h0 : (0 : ℝ → 𝕄) = fun _ ↦ (0 : 𝕄) := rfl
        rw [h0]
        exact contDiffOn_iteratedDerivWithin_of_le hD (n := j + k) contDiffOn_const j k le_rfl
  exact ⟨(hH.of_le (natCast_le_natCast (by omega))).prodMk hjet, hjet⟩

/-- **Derivative bounds of the jet map, finite regularity:** as `norm_iteratedFDerivWithin_jet_le`,
with `H` and the jet map only `C^m` on `D`. -/
theorem norm_iteratedFDerivWithin_jet_le_finite {D : Set ℝ} (hD : UniqueDiffOn ℝ D) {H : ℝ → 𝕄}
    {Φ : ℕ → ℝ → 𝕄} {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ D) {m : ℕ} (hm : 1 ≤ m)
    (hH : ContDiffOn ℝ m H D) (hjetsm : ContDiffOn ℝ m (fun x ↦ jetOn D H Φ N x) D)
    {b : ℝ} (hb0 : 0 ≤ b)
    (hbH : ∀ j, 1 ≤ j → j < m + N → ‖iteratedDerivWithin j H D s‖ ≤ b)
    (hbΦ : ∀ l j, 1 ≤ l → l + j < m + N → ‖iteratedDerivWithin j (Φ l) D s‖ ≤ b) :
    ‖iteratedFDerivWithin ℝ m (fun x ↦ (H x, jetOn D H Φ N x)) D s‖ ≤ b := by
  rw [iteratedFDerivWithin_prodMk_eq hD hH hjetsm hs le_rfl]
  refine (norm_cmm_prod_le _ _).trans (max_le ?_ ?_)
  · rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
    exact hbH m hm (by omega)
  · rw [iteratedFDerivWithin_pi_eq (φ := fun l x ↦ jetOn D H Φ N x l) hD
      (fun l ↦ (contDiffOn_pi.1 hjetsm) l) hs le_rfl]
    refine norm_cmm_pi_le _ hb0 fun l ↦ ?_
    rw [iteratedFDerivWithin_pi_eq (φ := fun k x ↦ jetOn D H Φ N x l k) hD
      (fun k ↦ (contDiffOn_pi.1 ((contDiffOn_pi.1 hjetsm) l)) k) hs le_rfl]
    refine norm_cmm_pi_le _ hb0 fun k ↦ ?_
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
    simp only [jetOn]
    by_cases hlk : (l : ℕ) + (k : ℕ) < N
    · simp only [if_pos hlk]
      rw [iteratedDerivWithin_iteratedDerivWithin']
      by_cases hl : (l : ℕ) = 0
      · simp only [if_pos hl]
        exact hbH (m + k) (by omega) (by omega)
      · simp only [if_neg hl]
        exact hbΦ l (m + k) (by omega) (by omega)
    · simp only [if_neg hlk]
      rw [iteratedDerivWithin_const]
      simpa using hb0

/-- **Faà di Bruno for the corrections, finite regularity:** as
`norm_iteratedDerivWithin_PhiOn_succ_le`, with the `C^k` smoothness of the jet map as the only
regularity hypothesis. -/
theorem norm_iteratedDerivWithin_PhiOn_succ_le_finite [NeZero d] {D : Set ℝ} (hD : UniqueDiffOn ℝ D)
    (H : ℝ → 𝕄) {w : ℝ} (hw : w < 2 * π)
    (hwD : ∀ x ∈ D, ‖adL (H x)‖ ≤ w) (n k : ℕ) {s : ℝ} (hs : s ∈ D)
    (hJsm : ContDiffOn ℝ k (fun x ↦ (H x, jetOn D H (truncPhiOn D H (n + 1)) (n + 2) x)) D)
    {Dj : ℝ}
    (hJ : ∀ i, 1 ≤ i → i ≤ k →
      ‖iteratedFDerivWithin ℝ i
        (fun x ↦ (H x, jetOn D H (truncPhiOn D H (n + 1)) (n + 2) x)) D s‖ ≤ Dj ^ i) :
    ‖iteratedDerivWithin k (PhiOn D H (n + 1)) D s‖ ≤
      k.factorial *
        (∑ i ∈ Finset.range (k + 1),
          corrBound w ‖zeroHead (jetOn D H (truncPhiOn D H (n + 1)) (n + 2) s)‖ (n + 1) i) *
        Dj ^ k := by
  have hw0 : 0 ≤ w := (ContinuousLinearMap.opNorm_nonneg _).trans (hwD s hs)
  -- the factorization `Φ_{n+1} = G ∘ J`
  set N' := n + 2 with hN'
  set Φ := truncPhiOn D H (n + 1) with hΦ
  set G : 𝕄 × (Fin N' → Fin N' → 𝕄) → 𝕄 := fun p ↦
    (-I) • cellAvgInv p.1 (dysonG (fun m τ ↦ genJet N' m (p, τ)) (n + 1) (1 / 2)) with hG
  set J : ℝ → 𝕄 × (Fin N' → Fin N' → 𝕄) := fun x ↦ (H x, jetOn D H Φ N' x) with hJdef
  have eJ : PhiOn D H (n + 1) = G ∘ J := by
    funext x
    rw [PhiOn_succ, Function.comp_apply, cellCoeffOn,
      dysonOn_eq_jet H Φ (N := N') (by omega) x (1 / 2)]
  -- the open set where `S(ad)` is invertible and `G = jetCorrMap`
  obtain ⟨La, hLa⟩ := exists_adL_clm (d := d)
  set S : Set (𝕄 × (Fin N' → Fin N' → 𝕄)) := {p | ‖adL p.1‖ < 2 * π} with hSdef
  have hcont : Continuous fun p : 𝕄 × (Fin N' → Fin N' → 𝕄) ↦ ‖adL p.1‖ := by
    have : (fun p : 𝕄 × (Fin N' → Fin N' → 𝕄) ↦ ‖adL p.1‖) = fun p ↦ ‖La p.1‖ :=
      funext fun p ↦ by rw [hLa]
    rw [this]
    exact (continuous_norm (E := 𝕄 →L[ℂ] 𝕄)).comp (La.continuous.comp continuous_fst)
  have hS : IsOpen S := isOpen_lt hcont continuous_const
  have hmaps : MapsTo J D S := fun x hx ↦ by
    change ‖adL (H x)‖ < 2 * π
    exact (hwD x hx).trans_lt hw
  have hSlt : ∀ p ∈ S, ‖adL p.1‖ < 2 * π := fun p hp ↦ hp
  have hJs : J s ∈ S := hmaps hs
  have hJs1 : ‖adL (J s).1‖ ≤ w := hwD s hs
  -- smoothness of `G` on `S`
  have hGsm : ContDiffOn ℝ k G S := by
    intro p hp
    have hunit : IsUnit (cellAvgL p.1) := isUnit_cellAvgL_of_norm_adL (hSlt p hp)
    have hinv : ContDiffAt ℝ k (fun q : 𝕄 × (Fin N' → Fin N' → 𝕄) ↦ cellAvgInv q.1) p := by
      have h1 := contDiffAt_ringInverse (𝕜 := ℝ) (R := 𝕄 →L[ℝ] 𝕄) (n := k) hunit.unit
      have h2 : ContDiffAt ℝ k (fun q : 𝕄 × (Fin N' → Fin N' → 𝕄) ↦ cellAvgL q.1) p :=
        ((contDiff_cellAvgL_mat (d := d)).of_le (natCast_le_infty _)).contDiffAt.comp p
          contDiffAt_fst
      exact h1.comp p h2
    have hdys : ContDiffAt ℝ k (fun q : 𝕄 × (Fin N' → Fin N' → 𝕄) ↦
        dysonG (fun m τ ↦ genJet N' m (q, τ)) (n + 1) (1 / 2)) p := by
      have h1 : ContDiff ℝ ∞ (fun x : 𝕄 × (Fin N' → Fin N' → 𝕄) ↦
          ((x, (1 / 2 : ℝ)) : (𝕄 × (Fin N' → Fin N' → 𝕄)) × ℝ)) :=
        contDiff_id.prodMk contDiff_const
      exact (((contDiff_dysonG_param (fun m ↦ contDiff_genJet N' m) (n + 1)).comp h1).of_le
        (natCast_le_infty _)).contDiffAt
    exact ((hinv.clm_apply hdys).const_smul (-I)).contDiffWithinAt
  -- `G = jetCorrMap` on `S`
  have hGeq : EqOn G (jetCorrMap N' (n + 1)) S := fun p hp ↦ jetCorrMap_eq N' (n + 1) (hSlt p hp)
  -- the derivative bounds of `G` at `J s`
  set C : ℝ := ∑ i ∈ Finset.range (k + 1), corrBound w ‖zeroHead (J s).2‖ (n + 1) i with hCdef
  have hC : ∀ i, i ≤ k → ‖iteratedFDerivWithin ℝ i G S (J s)‖ ≤ C := by
    intro i hi
    rw [iteratedFDerivWithin_congr hGeq hJs i, iteratedFDerivWithin_of_isOpen i hS hJs]
    refine (norm_iteratedFDeriv_jetCorrMap_le' N' (n + 1) hw (p := J s) hJs1 i).trans ?_
    exact Finset.single_le_sum (f := fun i ↦ corrBound w ‖zeroHead (J s).2‖ (n + 1) i)
      (fun j _ ↦ corrBound_nonneg hw0 hw (norm_nonneg _) (n + 1) j)
      (Finset.mem_range.mpr (by omega))
  -- Faà di Bruno
  have h := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := G) (f := J) (t := S) (s := D)
    (N := (k : WithTop ℕ∞)) hGsm hJsm le_rfl hS.uniqueDiffOn hD hmaps hs hC hJ
  rw [eJ, ← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
  exact h

/-- **Lemma `reg`, quantitative, dimension-free, in the finite classes:** for all `n k`, `w < 2π`
and `b ≥ 0` there is `C` such that for every dimension `d`, every `D` with unique
differentiability, every `H ∈ C^{n+k}(D)` with `‖ad_{H(x)}‖ ≤ w` on `D` and every `s ∈ D` with
`‖H^{(j)}(s)‖ ≤ b` for `1 ≤ j ≤ n + k`: `‖Φₙ^{(k)}(s)‖ ≤ C`. This is `exists_bound_PhiOn` under the
note's regularity (`H ∈ C^{K+1}` with `n + k ≤ K + 1`). -/
theorem exists_bound_PhiOn_finite (n : ℕ) : ∀ (k : ℕ) (w b : ℝ), w < 2 * π → 0 ≤ b →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero d] (D : Set ℝ), UniqueDiffOn ℝ D →
      ∀ (H : ℝ → Matrix (Fin d) (Fin d) ℂ), ContDiffOn ℝ ((n + k : ℕ) : WithTop ℕ∞) H D →
      (∀ x ∈ D, ‖adL (H x)‖ ≤ w) →
      ∀ s ∈ D, (∀ j, 1 ≤ j → j ≤ n + k → ‖iteratedDerivWithin j H D s‖ ≤ b) →
        ‖iteratedDerivWithin k (PhiOn D H n) D s‖ ≤ C := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k w b hw hb0
    cases n with
    | zero =>
      refine ⟨0, le_rfl, fun d _ D _ H _ _ s _ _ ↦ ?_⟩
      have e : PhiOn D H 0 = fun _ ↦ 0 := funext fun x ↦ PhiOn_zero D H x
      rw [e, iteratedDerivWithin_const]
      simp
    | succ n =>
      -- the constants of the lower orders, for all derivative orders that enter the jet
      have hC : ∀ l j, ∃ C : ℝ, 0 ≤ C ∧ (l < n + 1 → ∀ (d : ℕ) [NeZero d] (D : Set ℝ),
          UniqueDiffOn ℝ D → ∀ (H : ℝ → Matrix (Fin d) (Fin d) ℂ),
          ContDiffOn ℝ ((l + j : ℕ) : WithTop ℕ∞) H D →
          (∀ x ∈ D, ‖adL (H x)‖ ≤ w) → ∀ s ∈ D,
          (∀ i, 1 ≤ i → i ≤ l + j → ‖iteratedDerivWithin i H D s‖ ≤ b) →
          ‖iteratedDerivWithin j (PhiOn D H l) D s‖ ≤ C) := by
        intro l j
        by_cases hl : l < n + 1
        · obtain ⟨C, hC0, hC⟩ := ih l hl j w b hw hb0
          exact ⟨C, hC0, fun _ ↦ hC⟩
        · exact ⟨0, le_rfl, fun h ↦ absurd h hl⟩
      choose Cl hCl0 hCl using hC
      -- the common bound of the jet
      set B : ℝ := b + ∑ l ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + k + 2), Cl l j with hBdef
      have hbB : b ≤ B := by
        rw [hBdef]
        have : 0 ≤ ∑ l ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + k + 2), Cl l j :=
          Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun j _ ↦ hCl0 l j
        linarith
      have hB0 : 0 ≤ B := hb0.trans hbB
      have hClB : ∀ l j, l < n + 1 → j < n + k + 2 → Cl l j ≤ B := by
        intro l j hl hj
        rw [hBdef]
        have h1 : Cl l j ≤ ∑ j ∈ Finset.range (n + k + 2), Cl l j :=
          Finset.single_le_sum (f := fun j ↦ Cl l j) (fun j _ ↦ hCl0 l j) (Finset.mem_range.mpr hj)
        have h2 : (∑ j ∈ Finset.range (n + k + 2), Cl l j) ≤
            ∑ l ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + k + 2), Cl l j :=
          Finset.single_le_sum (f := fun l ↦ ∑ j ∈ Finset.range (n + k + 2), Cl l j)
            (fun l _ ↦ Finset.sum_nonneg fun j _ ↦ hCl0 l j) (Finset.mem_range.mpr hl)
        linarith
      -- a negative width is vacuous (`‖ad_X‖ ≥ 0`)
      rcases lt_or_ge w 0 with hwneg | hw0
      · refine ⟨0, le_rfl, fun d _ D _ H _ hwD s hs _ ↦ ?_⟩
        exact absurd ((ContinuousLinearMap.opNorm_nonneg _).trans (hwD s hs)) (not_le.mpr hwneg)
      refine ⟨k.factorial * (∑ i ∈ Finset.range (k + 1), corrBound w B (n + 1) i) * (1 + B) ^ k,
        ?_, ?_⟩
      · have : 0 ≤ ∑ i ∈ Finset.range (k + 1), corrBound w B (n + 1) i :=
          Finset.sum_nonneg fun i _ ↦ corrBound_nonneg hw0 hw hB0 (n + 1) i
        positivity
      · intro d _ D hD H hH hwD s hs hbH
        have hu : ∀ x ∈ D, IsUnit (cellAvgL (H x)) := fun x hx ↦
          isUnit_cellAvgL_of_norm_adL ((hwD x hx).trans_lt hw)
        -- the lower corrections are bounded by `B` at `s`
        have hjet : ∀ i, 1 ≤ i → i ≤ k →
            ‖iteratedFDerivWithin ℝ i
              (fun x ↦ (H x, jetOn D H (truncPhiOn D H (n + 1)) (n + 2) x)) D s‖ ≤ (1 + B) ^ i := by
          intro i hi1 hik
          have hHi : ContDiffOn ℝ ((n + 1 + i : ℕ) : WithTop ℕ∞) H D :=
            hH.of_le (natCast_le_natCast (by omega))
          refine (norm_iteratedFDerivWithin_jet_le_finite hD (N := n + 2) (by omega) hs hi1
            (hHi.of_le (natCast_le_natCast (by omega)))
            (contDiffOn_jet_truncPhiOn_finite hD H hu n i hHi).2 hB0
            (fun j hj1 hj ↦ (hbH j hj1 (by omega)).trans hbB) (fun l j hl hlj ↦ ?_)).trans ?_
          · unfold truncPhiOn
            split_ifs with hln
            · refine (hCl l j hln d D hD H (hH.of_le (natCast_le_natCast (by omega))) hwD s hs
                fun i' hi'1 hi' ↦ hbH i' hi'1 (by omega)).trans (hClB l j hln (by omega))
            · change ‖iteratedDerivWithin j (fun _ ↦ (0 : Matrix (Fin d) (Fin d) ℂ)) D s‖ ≤ B
              rw [iteratedDerivWithin_const]
              simpa using hB0
          · calc B ≤ 1 + B := by linarith
              _ ≤ (1 + B) ^ i := le_self_pow₀ (by linarith) (by omega)
        have hR : ‖zeroHead (jetOn D H (truncPhiOn D H (n + 1)) (n + 2) s)‖ ≤ B := by
          refine norm_zeroHead_jetOn_le H _ (n + 2) s hB0
            (fun j hj1 hj ↦ (hbH j hj1 (by omega)).trans hbB) fun l j hl1 hlj ↦ ?_
          unfold truncPhiOn
          split_ifs with hln
          · exact (hCl l j hln d D hD H (hH.of_le (natCast_le_natCast (by omega))) hwD s hs
              fun i' hi'1 hi' ↦ hbH i' hi'1 (by omega)).trans (hClB l j hln (by omega))
          · change ‖iteratedDerivWithin j (fun _ ↦ (0 : Matrix (Fin d) (Fin d) ℂ)) D s‖ ≤ B
            rw [iteratedDerivWithin_const]
            simpa using hB0
        refine (norm_iteratedDerivWithin_PhiOn_succ_le_finite hD H hw hwD n k hs
          (contDiffOn_jet_truncPhiOn_finite hD H hu n k hH).1 hjet).trans ?_
        gcongr with i _
        exact corrBound_mono hw0 hw (norm_nonneg _) hR (n + 1) i

end RoundedClocksExt
