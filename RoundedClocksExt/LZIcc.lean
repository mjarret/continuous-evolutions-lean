/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.LZEvolSharp
public import RoundedClocksExt.AllOrdersResR
public import RoundedClocksExt.AllOrdersRatesIcc

/-!
# Theorem `lz` from the Hamiltonian alone (lz.tex, hypothesis (LZ) as printed)

The earlier statements take the spectral data (`P_r ∈ C³`, `λ_r ∈ C⁴` on `ℝ`, `P_r(0) = E_rr`) as hypotheses. Here
they are built from `H`:

* `spectral_data_N`: `H ∈ C^N(ℝ)` Hermitian with simple spectrum on `[0, 1]` gives a reparametrization `φ` (the
  identity on `[0, 1]`, valued in the open set where the spectrum is simple), the eigenbasis `W` of `H(0)` and
  `C^N` data `P, λ` on `ℝ` with `W^† H(φ(s)) W = Σ_r λ_r(s) P_r(s)`, `P_r(0) = E_rr`, and on `[0, 1]`
  `W P_r W^† = ψ_rψ_r^†`, `λ_r = λ_r(H)` (the `C^N` form of `spectral_data_R`);
* `LZHolds H P λ W`: the three displays of Theorem `lz` and the printed `C/T` for the evolution, for every cut
  `n, a, w` and every transversal aliased crossing of the eigenvalues `λ`, with `ψ_r(s) = W A(s) e_r` and Kato's
  frame `A`;
* `lz_theorem_R`: `H ∈ C⁴(ℝ)`; `lz_theorem_Icc`: `H ∈ C⁴[0, 1]` (hypothesis (LZ) of lz.tex).
-/

@[expose] public section

open scoped BigOperators Topology ContDiff Matrix.Norms.L2Operator
open Complex Set Real Matrix Filter MeasureTheory Metric
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt.LZ

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **The `C^N` spectral data of a simple-spectrum family** (`spectral_data_R` at every order `N`). -/
theorem spectral_data_N {N : ℕ} {H : ℝ → 𝕄} (hH : ContDiff ℝ N H) (hHh : ∀ s, (H s).IsHermitian)
    (hsimple : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → (hHh s).eigenvalues p ≠ (hHh s).eigenvalues q) :
    ∃ (φ : ℝ → ℝ) (W : 𝕄) (P : Fin d → ℝ → 𝕄) (lam : ℝ → Fin d → ℝ),
      (∀ s ∈ Icc (0 : ℝ) 1, φ s = s) ∧ star W * W = 1 ∧ W * star W = 1 ∧
      (∀ p s, (P p s).IsHermitian) ∧ (∀ p q s, P p s * P q s = if p = q then P p s else 0) ∧
      (∀ s, ∑ p, P p s = 1) ∧ (∀ p, ContDiff ℝ N (P p)) ∧ (∀ p, P p 0 = single p p 1) ∧
      (∀ s, star W * H (φ s) * W = ∑ p, ((lam s p : ℝ) : ℂ) • P p s) ∧
      (∀ p, ContDiff ℝ N (fun s ↦ lam s p)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ p, W * P p s * star W = eigProj (hHh s) p ∧
        lam s p = (hHh s).eigenvalues p) := by
  -- (1) simple spectrum holds on a neighbourhood of `[0, 1]`
  set O : Set ℝ := {s | ∀ p q, p ≠ q → (hHh s).eigenvalues p ≠ (hHh s).eigenvalues q} with hO
  have hlamc : ∀ p, Continuous fun s ↦ (hHh s).eigenvalues p := by
    intro p
    rw [Metric.continuous_iff]
    intro s ε hε
    obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.mp hH.continuous s ε hε
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := h t ht
    rw [dist_eq_norm] at h1
    exact (abs_eigenvalues_sub_le (hHh t) (hHh s) p).trans_lt h1
  have hOopen : IsOpen O := by
    have e : O = ⋂ p, ⋂ q, {s | p ≠ q → (hHh s).eigenvalues p ≠ (hHh s).eigenvalues q} := by
      ext s
      simp [hO]
    rw [e]
    refine isOpen_iInter_of_finite fun p ↦ isOpen_iInter_of_finite fun q ↦ ?_
    by_cases hpq : p = q
    · simp [hpq]
    · simp only [ne_eq, hpq, not_false_eq_true, forall_const]
      exact isOpen_ne_fun (hlamc p) (hlamc q)
  obtain ⟨δ, hδ, hthick⟩ := isCompact_Icc.exists_thickening_subset_open hOopen fun s hs ↦ hsimple s hs
  -- (2) a reparametrization, the identity on `[0, 1]`, into that neighbourhood
  obtain ⟨χ, hχi, hχo⟩ : ∃ χ : ContDiffBump (1 / 2 : ℝ), χ.rIn = 1 / 2 ∧ χ.rOut = 1 / 2 + δ / 2 :=
    ⟨⟨1 / 2, 1 / 2 + δ / 2, by norm_num, by linarith⟩, rfl, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun s ↦ 1 / 2 + χ s * (s - 1 / 2) := ⟨_, rfl⟩
  have hφsm : ContDiff ℝ N φ := by
    rw [hφ]
    exact contDiff_const.add (χ.contDiff.mul (contDiff_id.sub contDiff_const))
  have hφid : ∀ s ∈ Icc (0 : ℝ) 1, φ s = s := by
    intro s hs
    have hmem : s ∈ closedBall (1 / 2 : ℝ) χ.rIn := by
      rw [hχi, mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> linarith [hs.1, hs.2]
    rw [hφ]
    simp only
    rw [χ.one_of_mem_closedBall hmem]
    ring
  have hφO : ∀ s, φ s ∈ O := by
    intro s
    apply hthick
    rw [mem_thickening_iff]
    have hb : |φ s - 1 / 2| < 1 / 2 + δ / 2 := by
      rw [hφ]
      simp only [add_sub_cancel_left]
      by_cases hs : |s - 1 / 2| < 1 / 2 + δ / 2
      · rw [abs_mul, abs_of_nonneg χ.nonneg]
        calc χ s * |s - 1 / 2| ≤ 1 * |s - 1 / 2| := mul_le_mul_of_nonneg_right χ.le_one (abs_nonneg _)
          _ < _ := by linarith
      · rw [χ.zero_of_le_dist (by rw [hχo, Real.dist_eq]; exact not_lt.mp hs), zero_mul, abs_zero]
        positivity
    rw [abs_lt] at hb
    refine ⟨max 0 (min 1 (φ s)), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    rcases le_total (φ s) 1 with h1 | h1
    · rw [min_eq_right h1]
      rcases le_total 0 (φ s) with h0 | h0
      · rw [max_eq_right h0]; constructor <;> linarith
      · rw [max_eq_left h0]; constructor <;> linarith
    · rw [min_eq_left h1, max_eq_right zero_le_one]; constructor <;> linarith
  -- (3) the reparametrized family and its spectral data
  obtain ⟨G, hG⟩ : ∃ G : ℝ → 𝕄, G = fun s ↦ H (φ s) := ⟨_, rfl⟩
  have hGsm : ContDiff ℝ N G := by rw [hG]; exact hH.comp hφsm
  have hGh : ∀ s, (G s).IsHermitian := fun s ↦ by rw [hG]; exact hHh (φ s)
  have hGe : ∀ s, G s = H (φ s) := fun s ↦ by rw [hG]
  have hGsimple : ∀ s, ∀ p q, p ≠ q → (hGh s).eigenvalues p ≠ (hGh s).eigenvalues q := by
    intro s p q hpq
    have h := hφO s p q hpq
    have e : ∀ r, (hGh s).eigenvalues r = (hHh (φ s)).eigenvalues r := fun r ↦ by
      have := hGe s
      revert this
      generalize hGh s = hg
      intro this
      subst hG
      rfl
    rw [e p, e q]
    exact h
  set W : 𝕄 := ((hGh 0).eigenvectorUnitary : 𝕄) with hW
  have hWW : star W * W = 1 := Unitary.coe_star_mul_self _
  have hWW' : W * star W = 1 := Unitary.coe_mul_star_self _
  obtain ⟨P, hP⟩ : ∃ P : Fin d → ℝ → 𝕄, P = fun p s ↦ star W * eigProj (hGh s) p * W := ⟨_, rfl⟩
  have hPsm : ∀ p, ContDiff ℝ N (P p) := fun p ↦ by
    rw [hP]
    exact (contDiff_const.mul (contDiff_iff_contDiffAt.mpr fun s ↦
      contDiffAt_eigProj hGsm hGh (hGsimple s) p)).mul contDiff_const
  have hlamsm : ∀ p, ContDiff ℝ N (fun s ↦ (hGh s).eigenvalues p) := fun p ↦
    contDiff_iff_contDiffAt.mpr fun s ↦ contDiffAt_eigenvalue hGsm hGh (hGsimple s) p
  have eG : ∀ s p, eigProj (hGh s) p = eigProj (hHh (φ s)) p ∧
      (hGh s).eigenvalues p = (hHh (φ s)).eigenvalues p := by
    intro s p
    have := hGe s
    revert this
    generalize hGh s = hg
    intro this
    subst hG
    exact ⟨rfl, rfl⟩
  refine ⟨φ, W, P, fun s p ↦ (hGh s).eigenvalues p, hφid, hWW, hWW', ?_, ?_, ?_, hPsm, ?_, ?_, hlamsm, ?_⟩
  · intro p s
    rw [hP]
    exact isHermitian_conjTranspose_mul_mul W (eigProj_isHermitian _ p)
  · intro p q s
    subst hP
    show star W * eigProj (hGh s) p * W * (star W * eigProj (hGh s) q * W) =
      if p = q then star W * eigProj (hGh s) p * W else 0
    calc star W * eigProj (hGh s) p * W * (star W * eigProj (hGh s) q * W)
        = star W * (eigProj (hGh s) p * (W * star W) * eigProj (hGh s) q) * W := by
          simp only [Matrix.mul_assoc]
      _ = star W * (eigProj (hGh s) p * eigProj (hGh s) q) * W := by rw [hWW', Matrix.mul_one]
      _ = _ := by rw [eigProj_mul]; split_ifs <;> simp
  · intro s
    subst hP
    show ∑ p, star W * eigProj (hGh s) p * W = 1
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_eigProj, Matrix.mul_one, hWW]
  · intro p
    subst hP
    show star W * eigProj (hGh 0) p * W = single p p 1
    have e : eigProj (hGh 0) p = W * single p p 1 * star W := rfl
    rw [e]
    calc star W * (W * single p p 1 * star W) * W = (star W * W) * single p p 1 * (star W * W) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hWW, Matrix.one_mul, Matrix.mul_one]
  · intro s
    rw [← hGe s]
    subst hP
    conv_lhs => rw [eq_sum_eigProj (hGh s)]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
  · intro s hs p
    have hφs := hφid s hs
    refine ⟨?_, ?_⟩
    · subst hP
      show W * (star W * eigProj (hGh s) p * W) * star W = eigProj (hHh s) p
      calc W * (star W * eigProj (hGh s) p * W) * star W
          = (W * star W) * eigProj (hGh s) p * (W * star W) := by simp only [Matrix.mul_assoc]
        _ = eigProj (hHh (φ s)) p := by rw [hWW', Matrix.one_mul, Matrix.mul_one, (eG s p).1]
        _ = eigProj (hHh s) p := congrArg (fun t ↦ eigProj (hHh t) p) hφs
    · show (hGh s).eigenvalues p = (hHh s).eigenvalues p
      rw [(eG s p).2]
      exact congrArg (fun t ↦ (hHh t).eigenvalues p) hφs

/-- **The conclusion of Theorem `lz` for `H`, in the eigenframe `W` with spectral data `P, λ`.** For every cut
(`n ∈ ℤ^d`, `a`, `w < 2π`, `λ_r − 2πn_r ∈ [a, a + w]` on `[0, 1]`) and every selected pair `p ≠ q` with
`n_p − n_q = k ≠ 0` crossing once and transversally at `s_* ∈ (0, 1)` (`λ_p − λ_q = 2πk` only at `s_*`,
`v = (λ_p − λ_q)'(s_*) ≠ 0`), every other folded gap being nonzero on `[0, 1]`: Kato's frame `A` and `C` exist with,
for every integer `T ≥ 1` and every evolution `U` of `H(t/T)` (`ψ_r(s) = W A(s) e_r`, `L_T = g/(|k|√(2π|v|T))`,
`g = |ψ_p^† H' ψ_q|(s_*)`): `| |ψ_p(1)^† V(T) ψ_q(0)| − L_T | ≤ C(2 + log T)/T`; `|ψ_i(1)^† U(T) ψ_j(0)| ≤ C/T`
for `i ≠ j`; `L_T − ‖V(T) − e^{iθ}U(T)‖ ≤ C(2 + log T)/T` for every `θ`; `‖V(T) − U(T)‖ ≤ L_T + C(2 + log T)/T`. -/
def LZHolds (H : ℝ → 𝕄) (P : Fin d → ℝ → 𝕄) (lam : ℝ → Fin d → ℝ) (W : 𝕄) : Prop :=
  ∀ (n : Fin d → ℤ) (a : ℝ → ℝ) (w : ℝ), w < 2 * π →
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ r, lam s r - 2 * π * n r ∈ Icc (a s) (a s + w)) →
    ∀ p q : Fin d, p ≠ q → ∀ k : ℤ, k ≠ 0 → n p - n q = k → ∀ sₛ : ℝ, 0 < sₛ → sₛ < 1 →
    lam sₛ p - lam sₛ q = 2 * π * k →
    (∀ s ∈ Icc (0 : ℝ) 1, s ≠ sₛ → lam s p - lam s q ≠ 2 * π * k) →
    deriv (fun s ↦ lam s p - lam s q) sₛ ≠ 0 →
    (∀ l m, l ≠ m → ¬(l = p ∧ m = q) → ¬(l = q ∧ m = p) → ∀ s ∈ Icc (0 : ℝ) 1,
      lam s l - 2 * π * n l ≠ lam s m - 2 * π * n m) →
    ∃ A : ℝ → 𝕄, A 0 = 1 ∧ (∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ r, P r s * A s = A s * single r r 1) ∧
      ∃ C : ℝ, ∀ T : ℕ, 1 ≤ T →
        |‖(star (W * A 1) * (evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2))) * W) p q‖ -
          ‖(star (W * A sₛ) * deriv H sₛ * (W * A sₛ)) p q‖ /
            (|(k : ℝ)| * √(2 * π * |deriv (fun s ↦ lam s p - lam s q) sₛ| * T))| ≤
          C * (2 + Real.log T) / T ∧
        ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ H (t / T)) U 0 T →
          (∀ i j, i ≠ j → ‖(star (W * A 1) * U T * W) i j‖ ≤ C / T) ∧
          (∀ θ : ℝ, ‖(star (W * A sₛ) * deriv H sₛ * (W * A sₛ)) p q‖ /
              (|(k : ℝ)| * √(2 * π * |deriv (fun s ↦ lam s p - lam s q) sₛ| * T)) -
            ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) - cexp (θ * I) • U T‖ ≤
            C * (2 + Real.log T) / T) ∧
          ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) - U T‖ ≤
            ‖(star (W * A sₛ) * deriv H sₛ * (W * A sₛ)) p q‖ /
              (|(k : ℝ)| * √(2 * π * |deriv (fun s ↦ lam s p - lam s q) sₛ| * T)) +
            C * (2 + Real.log T) / T

theorem conj_sub_smul {W : 𝕄} (X Y : 𝕄) (c : ℂ) :
    star W * X * W - c • (star W * Y * W) = star W * (X - c • Y) * W := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]

set_option maxHeartbeats 3200000 in
/-- **Theorem `lz` for `H ∈ C⁴(ℝ)`** Hermitian with simple spectrum on `[0, 1]`: the spectral data are built
(`spectral_data_N`) and Theorem `lz` holds for them (`LZHolds`). -/
theorem lz_theorem_R [NeZero d] {H : ℝ → 𝕄} (hsm : ContDiff ℝ 4 H) (hHh : ∀ s, (H s).IsHermitian)
    (hsimple : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → (hHh s).eigenvalues p ≠ (hHh s).eigenvalues q) :
    ∃ (W : 𝕄) (P : Fin d → ℝ → 𝕄) (lam : ℝ → Fin d → ℝ), star W * W = 1 ∧ W * star W = 1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ p, W * P p s * star W = eigProj (hHh s) p ∧
        lam s p = (hHh s).eigenvalues p) ∧ LZHolds H P lam W := by
  obtain ⟨φ, W, P, lam, hφid, hWW, hWW', hPh, hPP, hsum, hPc, hP0, hdec, hlamc, hid⟩ :=
    spectral_data_N (N := 4) hsm hHh hsimple
  refine ⟨W, P, lam, hWW, hWW', hid, ?_⟩
  intro n a w hw hcut p q hpq k hk hnk sₛ hs0 hs1 hcross hzero hv hother
  have hsimple' : ∀ l m, l ≠ m → ∀ s ∈ Icc (0 : ℝ) 1, lam s l ≠ lam s m := by
    intro l m h s hs
    rw [(hid s hs l).2, (hid s hs m).2]
    exact hsimple s hs l m h
  obtain ⟨A, hA0, hAu, hPA, C, hC⟩ := lz_theorem_cut_sharp (H := fun s ↦ star W * H (φ s) * W) hPh hPP hsum
    (fun r ↦ (hPc r).of_le (by norm_num)) hP0 (fun s ↦ hdec s) hlamc hsimple' n a hw hcut hpq hk hnk hs0 hs1
    hcross hzero hv hother
  refine ⟨A, hA0, hAu, hPA, C, fun T hT ↦ ?_⟩
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hsI : sₛ ∈ Icc (0 : ℝ) 1 := ⟨hs0.le, hs1.le⟩
  -- the rounded clock, the derivative and the evolutions of `W^† H(φ) W` are those of `H`, conjugated
  have e1 : (unitProduct (fun s ↦ star W * H (φ s) * W) T).1 = star W * (unitProduct H T).1 * W := by
    rw [unitProduct_congr (H' := fun s ↦ star W * H s * W) (fun s hs ↦ by
      show star W * H (φ s) * W = star W * H s * W
      rw [hφid s hs])]
    exact unitProduct_conj hWW hWW' H T
  have e2 : ∀ u, evol (star W * H (φ 1) * W) u = star W * evol (H 1) u * W := fun u ↦ by
    rw [hφid 1 ⟨zero_le_one, le_rfl⟩, evol_conj hWW hWW']
  have e0 : ∀ u, evol (star W * H (φ 0) * W) u = star W * evol (H 0) u * W := fun u ↦ by
    rw [hφid 0 ⟨le_rfl, zero_le_one⟩, evol_conj hWW hWW']
  set V := evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) with hVdef
  have eV : evol (star W * H (φ 1) * W) (1 / 2) * (unitProduct (fun s ↦ star W * H (φ s) * W) T).1 *
      evol (star W * H (φ 0) * W) (-(1 / 2)) = star W * V * W := by
    rw [e1, e2, e0, hVdef]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W (star W), hWW', Matrix.one_mul, ← Matrix.mul_assoc W (star W), hWW',
      Matrix.one_mul]
  have hHd : HasDerivAt H (deriv H sₛ) sₛ := ((hsm.differentiable (by norm_num)) sₛ).hasDerivAt
  have eD : deriv (fun s ↦ star W * H (φ s) * W) sₛ = star W * deriv H sₛ * W := by
    have h := (hHd.const_mul (star W)).mul_const W
    refine (h.congr_of_eventuallyEq ?_).deriv
    filter_upwards [Icc_mem_nhds hs0 hs1] with s hs
    rw [hφid s hs]
  have eA : ∀ s X, star (A s) * (star W * X * W) * A s = star (W * A s) * X * (W * A s) := fun s X ↦ by
    rw [StarMul.star_mul]; simp only [Matrix.mul_assoc]
  have eA1 : ∀ X, star (A 1) * (star W * X * W) = star (W * A 1) * X * W := fun X ↦ by
    rw [StarMul.star_mul]; simp only [Matrix.mul_assoc]
  obtain ⟨h1, hrest⟩ := hC T hT
  beta_reduce at h1
  rw [eV, eD, eA, eA1] at h1
  refine ⟨h1, fun U hU ↦ ?_⟩
  have hU' : IsEvolution (fun t ↦ star W * H (φ (t / T)) * W) (fun t ↦ star W * U t * W) 0 T := by
    refine isEvolution_congr (isEvolution_conj hWW hWW' hU) fun t ht ↦ ?_
    have hmem : t / (T : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hTpos.le, (div_le_one hTpos).mpr ht.2⟩
    show star W * H (φ (t / (T : ℝ))) * W = star W * H (t / (T : ℝ)) * W
    rw [hφid _ hmem]
  obtain ⟨h2, h3, h4⟩ := hrest _ hU'
  beta_reduce at h2 h3 h4
  rw [eV, eD, eA] at h3 h4
  refine ⟨fun i j hij ↦ ?_, fun θ ↦ ?_, ?_⟩
  · have h := h2 i j hij
    rwa [eA1] at h
  · have h := h3 θ
    rwa [conj_sub_smul, norm_star_mul_mul_eq hWW hWW'] at h
  · have e : star W * V * W - star W * U T * W = star W * (V - U T) * W := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    rwa [e, norm_star_mul_mul_eq hWW hWW'] at h4

/-- `LZHolds` depends only on `H` on `[0, 1]`. -/
theorem LZHolds_congr {G H : ℝ → 𝕄} {P : Fin d → ℝ → 𝕄} {lam : ℝ → Fin d → ℝ} {W : 𝕄}
    (hGH : ∀ s ∈ Icc (0 : ℝ) 1, G s = H s) (hG : LZHolds G P lam W) : LZHolds H P lam W := by
  intro n a w hw hcut p q hpq k hk hnk sₛ hs0 hs1 hcross hzero hv hother
  obtain ⟨A, hA0, hAu, hPA, C, hC⟩ := hG n a w hw hcut p q hpq k hk hnk sₛ hs0 hs1 hcross hzero hv hother
  refine ⟨A, hA0, hAu, hPA, C, fun T hT ↦ ?_⟩
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have eD : deriv G sₛ = deriv H sₛ := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Icc_mem_nhds hs0 hs1] with s hs
    exact hGH s hs
  have eP : (unitProduct G T).1 = (unitProduct H T).1 := unitProduct_congr hGH T
  have e1 : G 1 = H 1 := hGH 1 ⟨zero_le_one, le_rfl⟩
  have e0 : G 0 = H 0 := hGH 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨h1, hrest⟩ := hC T hT
  rw [eD, eP, e1, e0] at h1
  refine ⟨h1, fun U hU ↦ ?_⟩
  have hU' : IsEvolution (fun t ↦ G (t / T)) U 0 T := by
    refine isEvolution_congr hU fun t ht ↦ ?_
    exact hGH _ ⟨div_nonneg ht.1 hTpos.le, (div_le_one hTpos).mpr ht.2⟩
  obtain ⟨h2, h3, h4⟩ := hrest U hU'
  rw [eD, eP, e1, e0] at h3 h4
  exact ⟨h2, h3, h4⟩

/-- **Theorem `lz` of lz.tex under hypothesis (LZ) as printed: `H ∈ C⁴[0, 1]` Hermitian with simple spectrum.**
The eigenframe `W` of `H(0)` and spectral data `P, λ` exist with `W P_r(s) W^† = ψ_r(s)ψ_r(s)^†` and
`λ_r(s) = λ_r(H(s))` on `[0, 1]`, and Theorem `lz` holds for them (`LZHolds`): for every cut and every transversal
aliased crossing, the amplitude, both norm displays (with `C(2 + log T)/T`) and the evolution's `C/T`. -/
theorem lz_theorem_Icc [NeZero d] {H : ℝ → 𝕄} (hsm : ContDiffOn ℝ 4 H (Icc 0 1))
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hsimple : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ p q, p ≠ q →
      (hH s hs).eigenvalues p ≠ (hH s hs).eigenvalues q) :
    ∃ (W : 𝕄) (P : Fin d → ℝ → 𝕄) (lam : ℝ → Fin d → ℝ), star W * W = 1 ∧ W * star W = 1 ∧
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ p, W * P p s * star W = eigProj (hH s hs) p ∧
        lam s p = (hH s hs).eigenvalues p) ∧ LZHolds H P lam W := by
  obtain ⟨G, hG, hGh, hGH⟩ := exists_contDiff_hermitian_extension 4 hsm hH
  have heig : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p, eigProj (hGh s) p = eigProj (hH s hs) p ∧
      (hGh s).eigenvalues p = (hH s hs).eigenvalues p :=
    fun s hs p ↦ eigProj_eq_of_eq (hGH s hs) (hGh s) (hH s hs) p
  have hsimpleG : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → (hGh s).eigenvalues p ≠ (hGh s).eigenvalues q := by
    intro s hs p q hpq
    rw [(heig s hs p).2, (heig s hs q).2]
    exact hsimple s hs p q hpq
  obtain ⟨W, P, lam, hWW, hWW', hid, hL⟩ := lz_theorem_R hG hGh hsimpleG
  refine ⟨W, P, lam, hWW, hWW', fun s hs p ↦ ?_, LZHolds_congr hGH hL⟩
  rw [← (heig s hs p).1, ← (heig s hs p).2]
  exact hid s hs p

end RoundedClocksExt.LZ
