/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersAliasedSelected
public import RoundedClocksExt.AllOrdersExtend

/-!
# The aliased-crossing reduction from interval data (item (9b), VERIFY-30)

`aliased_reduction_isolated` takes the spectral decomposition `H = Σ λ_r P_r` and its derivatives as data on all of
`ℝ`. Here the data are constructed from `H` on `[0, 1]` only, as `thm_res_R_Icc` does for Theorem `res`: `H ∈ C²[0, 1]`
Hermitian with simple spectrum on `[0, 1]` is extended (`exists_contDiff_two_hermitian_extension`), the spectral data
of the extension are built in the eigenbasis `W` of `H(0)` (`spectral_data_R`: `P_r(0) = E_rr`), and the conclusion is
moved back to `H` (only the values of `H` on `[0, 1]` enter the clock and the evolution).

* `fold_conj_eq`: in the frame `W`, the fold `Σ (λ_r − 2πn_r) P_r` (`n = k e_p`) is `W^† (H − 2πk ψ_pψ_p^†) W`, the
  shifted Hamiltonian `H̃` of the owner's statement.
* **`aliased_reduction_Icc`**: the isolated aliased-crossing reduction with every hypothesis on `[0, 1]`.
* **`aliased_reduction_window`**: the same on a window `[j₀/N, (j₀ + T + 1)/N]` of a clock with `N` steps, with
  `H ∈ C²` and simple spectrum on the window only; the rest of the clock enters through unitary outer parts.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The fold at the alias vector `n = k e_p` is the shift by `2πk P_p`. -/
theorem aliasFold_eq {P : Fin d → ℝ → 𝕄} {H : ℝ → 𝕄} {lam : ℝ → Fin d → ℝ}
    (hH : ∀ s, H s = ∑ r, ((lam s r : ℝ) : ℂ) • P r s) (p : Fin d) (k : ℤ) (s : ℝ) :
    H s - ((2 * π * k : ℝ) : ℂ) • P p s = ∑ r, ((lam s r - 2 * π * aliasVec p k r : ℝ) : ℂ) • P r s := by
  rw [aliasShift_sum hH p k s]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 2
  simp only [aliasShift, aliasVec]
  split_ifs <;> simp

set_option maxHeartbeats 1600000 in
/-- **The aliased-crossing reduction from interval data (item (9b)).** Let `H ∈ C²[0, 1]` be Hermitian with simple
spectrum on `[0, 1]`. There are a unitary `W` and spectral data (`W P_r W^† = ψ_rψ_r^†`, `λ_r` the eigenvalues of `H` on
`[0, 1]`, `P_r(0) = E_rr`) such that, for a selected pair `p ≠ q`, `k ≠ 0` and an aliased crossing
`λ_p(s₀) − λ_q(s₀) = 2πk` in `[0, 1]`: the fold `F = Σ (λ_r − 2πk[r = p]) P_r` is `W^† (H − 2πk ψ_pψ_p^†) W` on
`[0, 1]`, and if `F` is a narrow fold (width `≤ w < 2π`, `F'` `L`-Lipschitz on `[0, 1]`), every pair of `λ` keeps a gap
`≥ Γ > 0` and every pair of `λ̃ = λ − 2πn` other than `{p, q}` keeps a gap `≥ Γ` on `[0, 1]`, then Kato's frame `A` is
fixed and for every coupling bound `Aα`, every integer `T + 1`, every partition of Lemma `osc` for the crossing pair
and every evolution `U` of `H(t/(T+1))`:
`‖V_H(T+1) − U(T+1)‖ ≤ C/(T+1) + oscTerm_{pq}(λ̃) + oscTerm_{qp}(λ̃)` with
`C = E_w(F) + Σ_{r≠r'} gapConst(λ) + Σ_{r≠r', {r,r'}≠{p,q}} gapConst(λ̃)`. Every hypothesis on `H` is on `[0, 1]`. -/
theorem aliased_reduction_Icc [NeZero d] {H : ℝ → 𝕄} (hsm : ContDiffOn ℝ 2 H (Icc 0 1))
    (hHs : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hsimple : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ p q, p ≠ q →
      (hHs s hs).eigenvalues p ≠ (hHs s hs).eigenvalues q) :
    ∃ (W : 𝕄) (P P' P'' : Fin d → ℝ → 𝕄) (lam lam' : ℝ → Fin d → ℝ),
      star W * W = 1 ∧ W * star W = 1 ∧
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ r, W * P r s * star W = eigProj (hHs s hs) r ∧
        lam s r = (hHs s hs).eigenvalues r) ∧
      (∀ r, P r 0 = single r r 1) ∧ (∀ r s, (P r s).IsHermitian) ∧
      (∀ r s, HasDerivAt (P r) (P' r s) s) ∧ (∀ r s, HasDerivAt (P' r) (P'' r s) s) ∧
      (∀ r s, HasDerivAt (fun s ↦ lam s r) (lam' s r) s) ∧
      (∀ (p : Fin d) (k : ℤ) s (hs : s ∈ Icc (0 : ℝ) 1),
        W * (∑ r, ((lam s r - 2 * π * aliasVec p k r : ℝ) : ℂ) • P r s) * star W =
          H s - ((2 * π * k : ℝ) : ℂ) • eigProj (hHs s hs) p) ∧
      ∀ (Λ : ℝ → Fin d → ℝ), (∀ r, ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun s ↦ Λ s r) (lam s r) s) →
        (∀ r, Λ 0 r = 0) →
      ∀ {p q : Fin d}, p ≠ q → ∀ {k : ℤ}, k ≠ 0 → ∀ {s0 : ℝ}, s0 ∈ Icc (0 : ℝ) 1 →
        lam s0 p - lam s0 q = 2 * π * k →
      ∀ (hF : ∀ s ∈ Icc (0 : ℝ) 1, (∑ r, ((lam s r - 2 * π * aliasVec p k r : ℝ) : ℂ) • P r s).IsHermitian)
        {w : ℝ}, w < 2 * π →
        (∀ s (hs : s ∈ Icc (0 : ℝ) 1) r r', |(hF s hs).eigenvalues r - (hF s hs).eigenvalues r'| ≤ w) →
      ∀ {Fd : ℝ → 𝕄} {L : ℝ},
        (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
          (fun s ↦ ∑ r, ((lam s r - 2 * π * aliasVec p k r : ℝ) : ℂ) • P r s) (Fd s) (Icc 0 1) s) →
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖Fd t - Fd s‖ ≤ L * |t - s|) →
      ∀ {Γ : ℝ}, 0 < Γ → (∀ s ∈ Icc (0 : ℝ) 1, ∀ r r', r ≠ r' → Γ ≤ |lam s r - lam s r'|) →
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ r r', r ≠ r' → ¬ IsCrossPair p q r r' →
          Γ ≤ |(lam s r - 2 * π * aliasVec p k r) - (lam s r' - 2 * π * aliasVec p k r')|) →
      ∃ A : ℝ → 𝕄, A 0 = 1 ∧ (∀ s ∈ Icc (0:ℝ) 1, HasDerivAt A (katoGen P P' s * A s) s) ∧
        (∀ s ∈ Icc (0:ℝ) 1, star (A s) * A s = 1) ∧
        (∀ s ∈ Icc (0:ℝ) 1, ∀ r, P r s * A s = A s * single r r 1) ∧
        ∀ Aα : Fin d → Fin d → ℝ,
          (∀ r r', ∀ s ∈ Icc (0:ℝ) 1, ‖(star (A s) * katoGen P P' s * A s : 𝕄) r r'‖ ≤ Aα r r') →
          ∀ T : ℕ, ∀ (δ : ℝ) (M : ℕ) (x : ℕ → ℝ) (good : Finset ℕ),
          PairPartition (fun s r ↦ lam s r - 2 * π * aliasVec p k r) p q δ M x good →
          ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ H (t / (T + 1 : ℕ))) U 0 (T + 1 : ℕ) →
            ‖roundedClock H (T + 1) - U ((T + 1 : ℕ) : ℝ)‖ ≤
              (hamiltonianEnergy w L (fun s ↦ ∑ r, ((lam s r - 2 * π * aliasVec p k r : ℝ) : ℂ) • P r s) +
                (∑ r, ∑ r', if r = r' then 0 else gapConst P P' P'' A Aα Γ lam lam' r r') +
                (∑ r, ∑ r', if r = r' ∨ IsCrossPair p q r r' then 0 else
                  gapConst P P' P'' A Aα Γ (fun s r ↦ lam s r - 2 * π * aliasVec p k r) lam' r r')) /
                  (T + 1 : ℕ) +
              (oscTerm P P' P'' A Aα δ M x good (T + 1 : ℕ) (fun s r ↦ lam s r - 2 * π * aliasVec p k r) lam'
                  (fun s r ↦ Λ s r - 2 * π * aliasVec p k r * s) p q +
                oscTerm P P' P'' A Aα δ M x good (T + 1 : ℕ) (fun s r ↦ lam s r - 2 * π * aliasVec p k r) lam'
                  (fun s r ↦ Λ s r - 2 * π * aliasVec p k r * s) q p) := by
  obtain ⟨G, hG, hGh, hGH⟩ := exists_contDiff_two_hermitian_extension hsm hHs
  have hsimpleG : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → (hGh s).eigenvalues p ≠ (hGh s).eigenvalues q := by
    intro s hs p q hpq
    rw [(eigProj_eq_of_eq (hGH s hs) (hGh s) (hHs s hs) p).2, (eigProj_eq_of_eq (hGH s hs) (hGh s) (hHs s hs) q).2]
    exact hsimple s hs p q hpq
  obtain ⟨φ, W, P, P', P'', lam, lam', -, hφid, hWW, hWW', hPh, hPP, hsum, hP', hP'', hP''c, hP0, hdec,
    hlam, hlam'c, hid⟩ := spectral_data_R hG hGh hsimpleG
  -- the family in the frame, and its values on `[0, 1]`
  set Hc : ℝ → 𝕄 := fun s ↦ star W * G (φ s) * W with hHc
  have hHcI : ∀ s ∈ Icc (0 : ℝ) 1, Hc s = star W * H s * W := fun s hs ↦ by
    show star W * G (φ s) * W = _
    rw [hφid s hs, hGH s hs]
  have hidH : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ r, W * P r s * star W = eigProj (hHs s hs) r ∧
      lam s r = (hHs s hs).eigenvalues r := fun s hs r ↦ by
    obtain ⟨h1, h2⟩ := hid s hs r
    obtain ⟨e1, e2⟩ := eigProj_eq_of_eq (hGH s hs) (hGh s) (hHs s hs) r
    exact ⟨h1.trans e1, h2.trans e2⟩
  have hFH : ∀ (p : Fin d) (k : ℤ) s, Hc s - ((2 * π * k : ℝ) : ℂ) • P p s =
      ∑ r, ((lam s r - 2 * π * aliasVec p k r : ℝ) : ℂ) • P r s := fun p k s ↦ aliasFold_eq hdec p k s
  have hWHW : ∀ s ∈ Icc (0 : ℝ) 1, W * Hc s * star W = H s := fun s hs ↦ by
    rw [hHcI s hs]
    calc W * (star W * H s * W) * star W = (W * star W) * H s * (W * star W) := by simp only [Matrix.mul_assoc]
      _ = H s := by rw [hWW', Matrix.one_mul, Matrix.mul_one]
  refine ⟨W, P, P', P'', lam, lam', hWW, hWW', hidH, hP0, hPh, hP', hP'', hlam, fun p k s hs ↦ ?_, ?_⟩
  · rw [← hFH p k s, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hWHW s hs,
      (hidH s hs p).1]
  intro Λ hΛ hΛ0 p q hpq k hk s0 hs0 hcross hF w hw hwidth Fd L hd hlip Γ hΓ hgap hgapt
  have hHt : ∀ s ∈ Icc (0 : ℝ) 1, (Hc s - ((2 * π * k : ℝ) : ℂ) • P p s).IsHermitian := fun s hs ↦ by
    rw [hFH p k s]; exact hF s hs
  have hwidth' : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) r r',
      |(hHt s hs).eigenvalues r - (hHt s hs).eigenvalues r'| ≤ w := fun s hs r r' ↦ by
    rw [(eigProj_eq_of_eq (hFH p k s) (hHt s hs) (hF s hs) r).2,
      (eigProj_eq_of_eq (hFH p k s) (hHt s hs) (hF s hs) r').2]
    exact hwidth s hs r r'
  have hfun : (fun s ↦ Hc s - ((2 * π * k : ℝ) : ℂ) • P p s) =
      fun s ↦ ∑ r, ((lam s r - 2 * π * aliasVec p k r : ℝ) : ℂ) • P r s := funext (hFH p k)
  have hd' : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ Hc s - ((2 * π * k : ℝ) : ℂ) • P p s) (Fd s) (Icc 0 1) s := by
    rw [hfun]; exact hd
  obtain ⟨A, hA0, hAd, hAu, hPA, hmain⟩ := aliased_reduction_isolated (H := Hc) hPh hPP hsum hP' hP'' hP''c
    hP0 hdec hlam (fun r ↦ (hlam'c r).continuousOn) hΛ hΛ0 hpq hcross hHt hw hwidth' hd' hlip hΓ hgap hgapt
  refine ⟨A, hA0, hAd, hAu, hPA, fun Aα hAα T δ M x good hpp U hU ↦ ?_⟩
  have hTpos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := by positivity
  have hU' : IsEvolution (fun t ↦ Hc (t / (T + 1 : ℕ))) (fun t ↦ star W * U t * W) 0 (T + 1 : ℕ) := by
    refine isEvolution_congr (isEvolution_conj hWW hWW' hU) fun t ht ↦ ?_
    exact hHcI _ ⟨div_nonneg ht.1 hTpos.le, (div_le_one hTpos).mpr ht.2⟩
  have h := hmain Aα hAα T δ M x good hpp _ hU'
  rw [hfun] at h
  have e1 : (unitProduct Hc (T + 1)).1 = star W * (unitProduct H (T + 1)).1 * W := by
    rw [unitProduct_congr (H' := fun s ↦ star W * H s * W) hHcI]
    exact unitProduct_conj hWW hWW' H (T + 1)
  have e2 : ∀ u, evol (Hc 1) u = star W * evol (H 1) u * W := fun u ↦ by
    rw [hHcI 1 ⟨zero_le_one, le_rfl⟩, evol_conj hWW hWW']
  have e0 : ∀ u, evol (Hc 0) u = star W * evol (H 0) u * W := fun u ↦ by
    rw [hHcI 0 ⟨le_rfl, zero_le_one⟩, evol_conj hWW hWW']
  rw [e1, e2, e0] at h
  have e3 : star W * evol (H 1) (1 / 2) * W * (star W * (unitProduct H (T + 1)).1 * W) *
        (star W * evol (H 0) (-(1 / 2)) * W) - star W * U ((T + 1 : ℕ) : ℝ) * W =
      star W * (roundedClock H (T + 1) - U ((T + 1 : ℕ) : ℝ)) * W := by
    unfold roundedClock
    rw [Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W (star W), hWW', Matrix.one_mul, ← Matrix.mul_assoc W (star W), hWW',
      Matrix.one_mul]
  rw [e3, norm_star_mul_mul_eq hWW hWW'] at h
  exact h

theorem windowH_mem {N j0 M : ℕ} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ((j0 : ℝ) + (M : ℝ) * u) / N ∈ Icc ((j0 : ℝ) / N) (((j0 + M : ℕ) : ℝ) / N) := by
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  refine ⟨div_le_div_of_nonneg_right ?_ hN, div_le_div_of_nonneg_right ?_ hN⟩
  · nlinarith [hu.1]
  · push_cast; nlinarith [hu.2]

set_option maxHeartbeats 1600000 in
/-- **The aliased-crossing reduction on a window, from data on the window only (item (9b)).** Let `H` be Hermitian on
`[0, 1]`, clocked with `N` unit steps, and let `[j₀/N, (j₀ + T + 1)/N]` be a window of `T + 1` steps around the
selected aliased crossing, on which `H` is `C²` with simple spectrum (nothing else is assumed about `H` off the window
beyond Hermiticity at the clock samples). With `u ↦ H((j₀ + (T+1)u)/N)` the window rescaled to `[0, 1]`
(`windowH`), there are a unitary `W` and spectral data of the window (`W P_r(u) W^† = ψ_rψ_r^†`, `λ_r(u)` the
eigenvalues of `H((j₀ + (T+1)u)/N)`, `P_r(0) = E_rr`) such that, under the selected aliased crossing, narrow-fold
and isolation hypotheses of `aliased_reduction_Icc` on the window, Kato's frame `A` of the window is fixed and for every
coupling bound `Aα`, every partition of the crossing pair and every evolution `U` of the window Hamiltonian
`H((j₀ + t)/N)`, `t ∈ [0, T + 1]`:
`‖V_H(N) − L · U(T+1) · R‖ ≤ C/(T+1) + oscTerm_{pq}(λ̃) + oscTerm_{qp}(λ̃)`, where `L`, `R` are the unitary outer parts
of the clock (`roundedClock_window`). -/
theorem aliased_reduction_window [NeZero d] {H : ℝ → 𝕄} (hHs : ∀ s ∈ Icc (0:ℝ) 1, (H s).IsHermitian)
    {N j0 T : ℕ} (hN : j0 + (T + 1) ≤ N)
    (hsm : ContDiffOn ℝ 2 H (Icc ((j0 : ℝ) / N) (((j0 + (T + 1) : ℕ) : ℝ) / N)))
    (hHw : ∀ s ∈ Icc ((j0 : ℝ) / N) (((j0 + (T + 1) : ℕ) : ℝ) / N), (H s).IsHermitian)
    (hsimple : ∀ s (hs : s ∈ Icc ((j0 : ℝ) / N) (((j0 + (T + 1) : ℕ) : ℝ) / N)), ∀ p q, p ≠ q →
      (hHw s hs).eigenvalues p ≠ (hHw s hs).eigenvalues q) :
    ∃ (W : 𝕄) (P P' P'' : Fin d → ℝ → 𝕄) (lam lam' : ℝ → Fin d → ℝ),
      star W * W = 1 ∧ W * star W = 1 ∧
      (∀ u (hu : u ∈ Icc (0 : ℝ) 1), ∀ r, W * P r u * star W = eigProj (hHw _ (windowH_mem hu)) r ∧
        lam u r = (hHw _ (windowH_mem hu)).eigenvalues r) ∧
      (∀ r, P r 0 = single r r 1) ∧ (∀ r s, (P r s).IsHermitian) ∧
      (∀ r s, HasDerivAt (P r) (P' r s) s) ∧ (∀ r s, HasDerivAt (P' r) (P'' r s) s) ∧
      (∀ r s, HasDerivAt (fun s ↦ lam s r) (lam' s r) s) ∧
      (∀ (p : Fin d) (k : ℤ) u (hu : u ∈ Icc (0 : ℝ) 1),
        W * (∑ r, ((lam u r - 2 * π * aliasVec p k r : ℝ) : ℂ) • P r u) * star W =
          H (((j0 : ℝ) + ((T + 1 : ℕ) : ℝ) * u) / N) -
            ((2 * π * k : ℝ) : ℂ) • eigProj (hHw _ (windowH_mem hu)) p) ∧
      ∀ (Λ : ℝ → Fin d → ℝ), (∀ r, ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun s ↦ Λ s r) (lam s r) s) →
        (∀ r, Λ 0 r = 0) →
      ∀ {p q : Fin d}, p ≠ q → ∀ {k : ℤ}, k ≠ 0 → ∀ {s0 : ℝ}, s0 ∈ Icc (0 : ℝ) 1 →
        lam s0 p - lam s0 q = 2 * π * k →
      ∀ (hF : ∀ s ∈ Icc (0 : ℝ) 1, (∑ r, ((lam s r - 2 * π * aliasVec p k r : ℝ) : ℂ) • P r s).IsHermitian)
        {w : ℝ}, w < 2 * π →
        (∀ s (hs : s ∈ Icc (0 : ℝ) 1) r r', |(hF s hs).eigenvalues r - (hF s hs).eigenvalues r'| ≤ w) →
      ∀ {Fd : ℝ → 𝕄} {L : ℝ},
        (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
          (fun s ↦ ∑ r, ((lam s r - 2 * π * aliasVec p k r : ℝ) : ℂ) • P r s) (Fd s) (Icc 0 1) s) →
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖Fd t - Fd s‖ ≤ L * |t - s|) →
      ∀ {Γ : ℝ}, 0 < Γ → (∀ s ∈ Icc (0 : ℝ) 1, ∀ r r', r ≠ r' → Γ ≤ |lam s r - lam s r'|) →
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ r r', r ≠ r' → ¬ IsCrossPair p q r r' →
          Γ ≤ |(lam s r - 2 * π * aliasVec p k r) - (lam s r' - 2 * π * aliasVec p k r')|) →
      ∃ A : ℝ → 𝕄, A 0 = 1 ∧ (∀ s ∈ Icc (0:ℝ) 1, HasDerivAt A (katoGen P P' s * A s) s) ∧
        (∀ s ∈ Icc (0:ℝ) 1, star (A s) * A s = 1) ∧
        (∀ s ∈ Icc (0:ℝ) 1, ∀ r, P r s * A s = A s * single r r 1) ∧
        ∀ Aα : Fin d → Fin d → ℝ,
          (∀ r r', ∀ s ∈ Icc (0:ℝ) 1, ‖(star (A s) * katoGen P P' s * A s : 𝕄) r r'‖ ≤ Aα r r') →
          ∀ (δ : ℝ) (M : ℕ) (x : ℕ → ℝ) (good : Finset ℕ),
          PairPartition (fun s r ↦ lam s r - 2 * π * aliasVec p k r) p q δ M x good →
          ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ windowH H N j0 (T + 1) (t / (T + 1 : ℕ))) U 0 (T + 1 : ℕ) →
            ‖roundedClock H N -
                (evol (H 1) (1 / 2) *
                    pieceProduct (fun _ ↦ 1) (fun j ↦ H (((j0 + (T + 1) + j : ℕ) : ℝ) / N))
                      (N - (j0 + (T + 1))) *
                    evol (H (((j0 + (T + 1) : ℕ) : ℝ) / N)) (-(1 / 2))) * U ((T + 1 : ℕ) : ℝ) *
                  (evol (H ((j0 : ℝ) / N)) (1 / 2) * pieceProduct (fun _ ↦ 1) (fun j ↦ H ((j : ℝ) / N)) j0 *
                    evol (H 0) (-(1 / 2)))‖ ≤
              (hamiltonianEnergy w L (fun s ↦ ∑ r, ((lam s r - 2 * π * aliasVec p k r : ℝ) : ℂ) • P r s) +
                (∑ r, ∑ r', if r = r' then 0 else gapConst P P' P'' A Aα Γ lam lam' r r') +
                (∑ r, ∑ r', if r = r' ∨ IsCrossPair p q r r' then 0 else
                  gapConst P P' P'' A Aα Γ (fun s r ↦ lam s r - 2 * π * aliasVec p k r) lam' r r')) /
                  (T + 1 : ℕ) +
              (oscTerm P P' P'' A Aα δ M x good (T + 1 : ℕ) (fun s r ↦ lam s r - 2 * π * aliasVec p k r) lam'
                  (fun s r ↦ Λ s r - 2 * π * aliasVec p k r * s) p q +
                oscTerm P P' P'' A Aα δ M x good (T + 1 : ℕ) (fun s r ↦ lam s r - 2 * π * aliasVec p k r) lam'
                  (fun s r ↦ Λ s r - 2 * π * aliasVec p k r * s) q p) := by
  have hsmw : ContDiffOn ℝ 2 (windowH H N j0 (T + 1)) (Icc 0 1) := by
    have hf : ContDiff ℝ 2 (fun u : ℝ ↦ ((j0 : ℝ) + ((T + 1 : ℕ) : ℝ) * u) / N) := by fun_prop
    exact hsm.comp hf.contDiffOn fun u hu ↦ windowH_mem hu
  obtain ⟨W, P, P', P'', lam, lam', hWW, hWW', hid, hP0, hPh, hP', hP'', hlam, hfold, hmain⟩ :=
    aliased_reduction_Icc (H := windowH H N j0 (T + 1)) hsmw (fun u hu ↦ hHw _ (windowH_mem hu))
      (fun u hu p q hpq ↦ hsimple _ (windowH_mem hu) p q hpq)
  refine ⟨W, P, P', P'', lam, lam', hWW, hWW', hid, hP0, hPh, hP', hP'', hlam, hfold, ?_⟩
  intro Λ hΛ hΛ0 p q hpq k hk s0 hs0 hcross hF w hw hwidth Fd L hd hlip Γ hΓ hgap hgapt
  obtain ⟨A, hA0, hAd, hAu, hPA, hfin⟩ :=
    hmain Λ hΛ hΛ0 hpq hk hs0 hcross hF hw hwidth hd hlip hΓ hgap hgapt
  refine ⟨A, hA0, hAd, hAu, hPA, fun Aα hAα δ M x good hpp U hU ↦ ?_⟩
  refine (roundedClock_window_comparison hHs (by omega) hN _).trans ?_
  exact hfin Aα hAα T δ M x good hpp U hU

end RoundedClocksExt
