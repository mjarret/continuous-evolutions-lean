/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.LZRegular
public import RoundedClocksExt.LZFoldUnif

/-!
# Theorem `lz` (lz.tex), first display, at the level of the Hamiltonian

`lz_amplitude_hamiltonian`: for a Hermitian family `H = Σ_r λ_r P_r` with `C³` spectral projections, `C⁴`
eigenvalues, `P_r(0) = E_rr`, a single transversal aliased crossing `λ_p(s_*) − λ_q(s_*) = 2πk` (`k ≠ 0`,
`s_* ∈ (0, 1)`) of the selected fold `H̃ = H − 2πk P_p` and no other zero of a folded gap on `[0, 1]`, and the
first-order bound `FoldFirstOrder H̃ R` for the rounded clock of `H̃`, the transition amplitude of the rounded
clock satisfies, for every integer `T ≥ 1`,
`| |(A(1)^† V(T))_pq| − g/(|k| √(2π|v|T)) | ≤ C (2 + log T)/T`, with `g = |(A^† H' A)_pq(s_*)|`,
`v = (λ_p − λ_q)'(s_*)` and `A` Kato's frame (its columns are eigenvectors of `H`, `A(0) = 1`).
All regularity, critical-point, sign and sup hypotheses of the frame-level theorem are derived here.
`lz_amplitude_hamiltonian_width` supplies `FoldFirstOrder` from the width of `H̃` (the earlier paper's Thm 4.4).
-/

@[expose] public section

open scoped BigOperators Topology ContDiff
open Complex Set Real Matrix Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt.LZ

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem contDiff_deriv_of_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {m : ℕ}
    (h : ContDiff ℝ (m + 1 : ℕ) f) : ContDiff ℝ m (deriv f) := by
  rw [Nat.cast_add, Nat.cast_one] at h
  exact (contDiff_succ_iff_deriv.mp h).2.2

/-- A positive lower bound for finitely many positive numbers. -/
theorem exists_pos_le_of_fintype {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ c > 0, ∀ i, c ≤ f i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun i ↦ (IsEmpty.false i).elim⟩
  · obtain ⟨i₀, -, hi₀⟩ := Finset.univ.exists_min_image f Finset.univ_nonempty
    exact ⟨f i₀, hf i₀, fun i ↦ hi₀ i (Finset.mem_univ i)⟩

/-- A uniform bound on `[0, 1]` for finitely many continuous functions. -/
theorem exists_bound_Icc_of_fintype {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] (g : ι → ℝ → E)
    (hg : ∀ i, Continuous (g i)) : ∃ M, ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ‖g i s‖ ≤ M := by
  have h : ∀ i, ∃ M, ∀ s ∈ Icc (0 : ℝ) 1, ‖g i s‖ ≤ M := fun i ↦
    isCompact_Icc.exists_bound_of_continuousOn (hg i).continuousOn
  choose M hM using h
  exact ⟨∑ i, |M i|, fun i s hs ↦ (hM i s hs).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun i ↦ |M i|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)))⟩

section linfty

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- In the `ℓ^∞`-operator norm a matrix with entries of modulus `≤ 1` has norm `≤ n`. -/
theorem linfty_norm_le_card {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (h : ∀ i j, ‖M i j‖ ≤ 1) : ‖M‖ ≤ n := by
  rw [Matrix.linfty_opNorm_def]
  have hs : ∀ i, (∑ j, ‖M i j‖₊ : NNReal) ≤ n := fun i ↦ by
    calc (∑ j, ‖M i j‖₊ : NNReal) ≤ ∑ _j : Fin n, (1 : NNReal) :=
          Finset.sum_le_sum fun j _ ↦ by rw [← NNReal.coe_le_coe, coe_nnnorm]; simpa using h i j
      _ = n := by simp
  exact_mod_cast Finset.sup_le fun i _ ↦ hs i

/-- Two rates combined: `x ≤ K₁ℓ/T` and `y ≤ K₂/T` with `ℓ ≥ 1` give `x + y ≤ (|K₁| + |K₂|)ℓ/T`. -/
theorem lz_combine_rates {x y K₁ K₂ ℓ T : ℝ} (hT : 0 < T) (hℓ : 1 ≤ ℓ) (hx : x ≤ K₁ * ℓ / T) (hy : y ≤ K₂ / T) :
    x + y ≤ (|K₁| + |K₂|) * ℓ / T := by
  have h1 : K₁ * ℓ / T ≤ |K₁| * ℓ / T :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)) hT.le
  have h2 : K₂ / T ≤ |K₂| * ℓ / T :=
    div_le_div_of_nonneg_right ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hℓ)) hT.le
  have e : (|K₁| + |K₂|) * ℓ / T = |K₁| * ℓ / T + |K₂| * ℓ / T := by ring
  rw [e]; linarith

/-- The entry split behind the evolution bound: `Z_ab = (Z − 1 + J)_ab − J_ab` for `a ≠ b`. -/
theorem norm_entry_le_of_first_order {n : ℕ} {Z J : Matrix (Fin n) (Fin n) ℂ} {a b : Fin n} (hab : a ≠ b)
    {x y : ℝ} (hx : ‖(Z - 1 + J) a b‖ ≤ x) (hy : ‖J a b‖ ≤ y) : ‖Z a b‖ ≤ x + y := by
  have e : Z a b = (Z - 1 + J) a b - J a b := by simp [Matrix.one_apply_ne hab]
  rw [e]
  exact (norm_sub_le _ _).trans (add_le_add hx hy)

/-- `norm_entry_le_of_first_order` with the two rates combined. -/
theorem norm_entry_le_rate {n : ℕ} {Z J : Matrix (Fin n) (Fin n) ℂ} {a b : Fin n} (hab : a ≠ b)
    {K₁ K₂ ℓ T : ℝ} (hT : 0 < T) (hℓ : 1 ≤ ℓ) (hx : ‖(Z - 1 + J) a b‖ ≤ K₁ * ℓ / T) (hy : ‖J a b‖ ≤ K₂ / T) :
    ‖Z a b‖ ≤ (|K₁| + |K₂|) * ℓ / T :=
  (norm_entry_le_of_first_order hab hx hy).trans (lz_combine_rates hT hℓ le_rfl le_rfl)

end linfty

open scoped Matrix.Norms.L2Operator

/-- The last step of `lz_amplitude_hamiltonian`: the triangle inequality with the two rates. -/
theorem lz_final_step {a b c R C₀ ℓ N : ℝ} (h2 : |a - b| ≤ R / N) (h1 : |b - c| ≤ C₀ * ℓ / N)
    (hR : R / N ≤ |R| * ℓ / N) : |a - c| ≤ (|R| + C₀) * ℓ / N := by
  have e : (|R| + C₀) * ℓ / N = |R| * ℓ / N + C₀ * ℓ / N := by ring
  rw [e]
  exact (abs_sub_le a b c).trans (add_le_add (h2.trans hR) h1)

set_option maxHeartbeats 3200000 in
/-- **Theorem `lz`, first display, from the Hamiltonian** (lz.tex, under hypothesis (LZ) for the selected fold
`H̃ = H − 2πk P_p`, plus its first-order bound `FoldFirstOrder H̃ R`). Spectral data: `H = Σ_r λ_r P_r` on `ℝ`,
`P_r` Hermitian, orthogonal, summing to `1`, `C³`, `P_r(0) = E_rr`; `λ_r ∈ C⁴`. Crossing: `s_* ∈ (0, 1)`,
`λ_p(s_*) − λ_q(s_*) = 2πk`, `k ≠ 0`, no other solution on `[0, 1]`, `v = (λ_p − λ_q)'(s_*) ≠ 0`; every other folded
gap `λ̃_l − λ̃_m` (`λ̃_r = λ_r − 2πk[r = p]`, `{l, m} ≠ {p, q}`) has no zero on `[0, 1]`. Conclusion: Kato's frame
`A` (`A(0) = 1`, `A' = 𝒜A`, unitary, `P_r A = A E_rr` on `[0, 1]`) and a constant `C` with, for every integer `T ≥ 1`,
`| |(A(1)^† V(T))_pq| − g/(|k|√(2π|v|T)) | ≤ C(2 + log T)/T`, `V(T)` the rounded clock with half-step end factors and
`g = |(A(s_*)^† H'(s_*) A(s_*))_pq|`. -/
theorem lz_amplitude_hamiltonian [NeZero d] {P : Fin d → ℝ → 𝕄} {H : ℝ → 𝕄} {lam : ℝ → Fin d → ℝ}
    (hPh : ∀ r s, (P r s).IsHermitian) (hPP : ∀ r r' s, P r s * P r' s = if r = r' then P r s else 0)
    (hsum : ∀ s, ∑ r, P r s = 1) (hP : ∀ r, ContDiff ℝ 3 (P r)) (hP0 : ∀ r, P r 0 = single r r 1)
    (hH : ∀ s, H s = ∑ r, ((lam s r : ℝ) : ℂ) • P r s) (hlam : ∀ r, ContDiff ℝ 4 fun s ↦ lam s r)
    {p q : Fin d} (hpq : p ≠ q) {k : ℤ} (hk : k ≠ 0) {sₛ : ℝ} (hs0 : 0 < sₛ) (hs1 : sₛ < 1)
    (hcross : lam sₛ p - lam sₛ q = 2 * π * k)
    (hzero : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ sₛ → lam s p - lam s q ≠ 2 * π * k)
    (hv : deriv (fun s ↦ lam s p - lam s q) sₛ ≠ 0)
    (hother : ∀ l m, l ≠ m → ¬(l = p ∧ m = q) → ¬(l = q ∧ m = p) → ∀ s ∈ Icc (0 : ℝ) 1,
      lam s l - foldShift p k l ≠ lam s m - foldShift p k m)
    {R : ℝ} (hR : FoldFirstOrder (fun s ↦ H s - ((2 * π * k : ℝ) : ℂ) • P p s) R) :
    ∃ A : ℝ → 𝕄, A 0 = 1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt A (katoGen P (fun r ↦ deriv (P r)) s * A s) s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ r, P r s * A s = A s * single r r 1) ∧
      ∃ C : ℝ, ∀ T : ℕ, 1 ≤ T →
        |‖(star (A 1) * (evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)))) p q‖ -
          ‖(star (A sₛ) * deriv H sₛ * A sₛ) p q‖ /
            (|(k : ℝ)| * √(2 * π * |deriv (fun s ↦ lam s p - lam s q) sₛ| * T))| ≤
          C * (2 + Real.log T) / T := by
  have hIcc : ∀ s ∈ Icc (0 : ℝ) 1, s ∈ Ioo (-1 : ℝ) 2 := fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsI : sₛ ∈ Icc (0 : ℝ) 1 := ⟨hs0.le, hs1.le⟩
  -- spectral data and derivatives
  set P' : Fin d → ℝ → 𝕄 := fun r ↦ deriv (P r) with hP'def
  set P'' : Fin d → ℝ → 𝕄 := fun r ↦ deriv (P' r) with hP''def
  have hP2 : ∀ r, ContDiff ℝ (2 : ℕ) (P' r) := fun r ↦ contDiff_deriv_of_succ (by simpa using hP r)
  have hP1 : ∀ r, ContDiff ℝ (1 : ℕ) (P'' r) := fun r ↦ contDiff_deriv_of_succ (by simpa using hP2 r)
  have hP' : ∀ r s, HasDerivAt (P r) (P' r s) s := fun r s ↦
    ((hP r).differentiable (by norm_num) s).hasDerivAt
  have hP'' : ∀ r s, HasDerivAt (P' r) (P'' r s) s := fun r s ↦
    ((hP2 r).differentiable (by norm_num) s).hasDerivAt
  have hP''c : ∀ r, Continuous (P'' r) := fun r ↦ (hP1 r).continuous
  have hP'c : ∀ r, Continuous (P' r) := fun r ↦ (hP2 r).continuous
  have hPc : ∀ r, Continuous (P r) := fun r ↦ (hP r).continuous
  set lam' : ℝ → Fin d → ℝ := fun s r ↦ deriv (fun s ↦ lam s r) s with hlam'def
  have hlamd : ∀ r s, HasDerivAt (fun s ↦ lam s r) (lam' s r) s := fun r s ↦
    ((hlam r).differentiable (by norm_num) s).hasDerivAt
  have hlamc : ∀ r, Continuous fun s ↦ lam s r := fun r ↦ (hlam r).continuous
  set Λ : ℝ → Fin d → ℝ := lzPrim lam with hΛdef
  have hΛ : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ Λ s r) (lam s r) s := fun r s _ ↦
    hasDerivAt_lzPrim hlamc r s
  have hΛ0 : ∀ r, Λ 0 r = 0 := lzPrim_zero lam
  -- the amplitude comparison and Kato's frame
  obtain ⟨A, hA0, hAd, hAu, hPA, hamp⟩ :=
    lz_product_amplitude_of_firstOrder hPh hPP hsum hP' hP'' hP''c hP0 hH hlamd hΛ hΛ0 hpq hcross hR
  obtain ⟨B, hB0, hBd⟩ := kato_transport_open hPh hPP hsum hP' hP'c
  have hBA : ∀ s ∈ Icc (0 : ℝ) 1, B s = A s :=
    eqOn_of_linear_ode (kato_skew hPh hPP hsum hP') hAd (fun s hs ↦ hBd s (hIcc s hs)) hA0 hB0 hAu
  refine ⟨A, hA0, hAd, hAu, hPA, ?_⟩
  -- the coupling
  set α : Fin d → Fin d → ℝ → ℂ := cutCoupling P P' B with hαdef
  have hα2 : ∀ l m, ContDiff ℝ (2 : ℕ) (α l m) := fun l m ↦
    contDiff_cutCoupling (m := 2) (fun r ↦ by simpa using hP r) hBd l m
  have hαA : ∀ l m, ∀ s ∈ Icc (0 : ℝ) 1, α l m s = (star (A s) * katoGen P P' s * A s) l m := by
    intro l m s hs
    rw [hαdef, cutCoupling_eq l m hs, hBA s hs]
  set α' : Fin d → Fin d → ℝ → ℂ := fun l m ↦ deriv (α l m) with hα'def
  have hαd : ∀ l m s, HasDerivAt (α l m) (α' l m s) s := fun l m s ↦
    ((hα2 l m).differentiable (by norm_num) s).hasDerivAt
  have hα'c : ∀ l m, Continuous (α' l m) := fun l m ↦ (hα2 l m).continuous_deriv (by norm_num)
  have hαc : ∀ l m, Continuous (α l m) := fun l m ↦ (hα2 l m).continuous
  -- the phases
  set Φt : Fin d → Fin d → ℝ → ℝ := lzPhase Λ p k with hΦtdef
  have hΦ5 : ∀ l m, ContDiff ℝ (5 : ℕ) (Φt l m) := fun l m ↦
    contDiff_lzPhase (fun r ↦ contDiff_lzPrim (m := 4) (fun r ↦ by simpa using hlam r) r) p k l m
  set φt : Fin d → Fin d → ℝ → ℝ := fun l m ↦ deriv (Φt l m) with hφtdef
  set φt' : Fin d → Fin d → ℝ → ℝ := fun l m ↦ deriv (φt l m) with hφt'def
  have hφ4 : ∀ l m, ContDiff ℝ (4 : ℕ) (φt l m) := fun l m ↦ contDiff_deriv_of_succ (hΦ5 l m)
  have hΦd : ∀ l m s, HasDerivAt (Φt l m) (φt l m s) s := fun l m s ↦
    ((hΦ5 l m).differentiable (by norm_num) s).hasDerivAt
  have hφd : ∀ l m s, HasDerivAt (φt l m) (φt' l m s) s := fun l m s ↦
    ((hφ4 l m).differentiable (by norm_num) s).hasDerivAt
  have hφ'c : ∀ l m, Continuous (φt' l m) := fun l m ↦ (hφ4 l m).continuous_deriv (by norm_num)
  have hφoff : ∀ l m, l ≠ m → φt l m = fun s ↦ (lam s l - foldShift p k l) - (lam s m - foldShift p k m) :=
    fun l m h ↦ deriv_lzPhase_off hlamc p k h
  have hfp : foldShift p k p = 2 * π * k := by simp [foldShift]
  have hfq : foldShift p k q = 0 := by simp [foldShift, Ne.symm hpq]
  have hφpq : φt p q = fun s ↦ (lam s p - lam s q) - 2 * π * k := by
    rw [hφoff p q hpq, hfp, hfq]; funext s; ring
  have hφqp : ∀ s, φt q p s = -φt p q s := by
    intro s; rw [hφoff q p (Ne.symm hpq), hφpq, hfp, hfq]; ring
  -- the stationary pair
  have hcr : deriv (Φt p q) sₛ = 0 := by
    show φt p q sₛ = 0
    rw [hφpq]; simp only; rw [hcross, sub_self]
  have hvv : deriv (deriv (Φt p q)) sₛ = deriv (fun s ↦ lam s p - lam s q) sₛ := by
    show deriv (φt p q) sₛ = _
    rw [hφpq]
    exact deriv_sub_const _
  have hv' : deriv (deriv (Φt p q)) sₛ ≠ 0 := hvv ▸ hv
  have hz : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ sₛ → deriv (Φt p q) s ≠ 0 := by
    intro s hs hne
    show φt p q s ≠ 0
    rw [hφpq]
    exact sub_ne_zero.2 (hzero s hs hne)
  have hΦpq2 : ContDiff ℝ 2 (Φt p q) := (hΦ5 p q).of_le (by norm_num)
  obtain ⟨hq, hd, c₀, hc₀, hcrit₀⟩ := stationary_phase_hyps_of_simple_zero hΦpq2 hsI hcr hv' hz
  -- critical-point bounds for every pair
  have hpair : ∀ l m : Fin d, ∃ c > 0, ∃ s₀ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      c * |s - s₀| ≤ |φt l m s| := by
    intro l m
    by_cases hlm : l = m
    · subst hlm
      refine ⟨1, one_pos, 0, ⟨le_rfl, zero_le_one⟩, fun s hs ↦ ?_⟩
      have e : φt l l s = s := (hasDerivAt_offDiagPhase_diag _ l s).deriv
      rw [e, sub_zero, one_mul]
    by_cases h1 : l = p ∧ m = q
    · obtain ⟨rfl, rfl⟩ := h1
      exact ⟨c₀, hc₀, sₛ, hsI, hcrit₀⟩
    by_cases h2 : l = q ∧ m = p
    · obtain ⟨rfl, rfl⟩ := h2
      exact ⟨c₀, hc₀, sₛ, hsI, fun s hs ↦ by rw [hφqp, abs_neg]; exact hcrit₀ s hs⟩
    have hcont : ContinuousOn (φt l m) (Icc 0 1) := (hφ4 l m).continuous.continuousOn
    obtain ⟨Γ, hΓ, hΓle⟩ := exists_gap_of_ne_zero hcont (fun s hs ↦ by
      rw [hφoff l m hlm]; exact sub_ne_zero.2 (hother l m hlm h1 h2 s hs))
    exact ⟨Γ, hΓ, 0, ⟨le_rfl, zero_le_one⟩, crit_of_gap hΓ.le ⟨le_rfl, zero_le_one⟩ hΓle⟩
  choose cf hcf s0f hs0f hbf using hpair
  obtain ⟨c, hc, hcle⟩ := exists_pos_le_of_fintype (fun x : Fin d × Fin d ↦ cf x.1 x.2) (fun x ↦ hcf _ _)
  have hcritt : ∀ l m, ∀ s ∈ Icc (0 : ℝ) 1, c * |s - s0f l m| ≤ |φt l m s| := fun l m s hs ↦
    (mul_le_mul_of_nonneg_right (hcle (l, m)) (abs_nonneg _)).trans (hbf l m s hs)
  -- sup bounds
  obtain ⟨Mα, hMα⟩ := exists_bound_Icc_of_fintype (fun x : Fin d × Fin d ↦ α x.1 x.2) (fun x ↦ hαc _ _)
  obtain ⟨Mα', hMα'⟩ := exists_bound_Icc_of_fintype (fun x : Fin d × Fin d ↦ α' x.1 x.2) (fun x ↦ hα'c _ _)
  obtain ⟨M, hM⟩ := exists_bound_Icc_of_fintype (fun x : Fin d × Fin d ↦ φt' x.1 x.2) (fun x ↦ hφ'c _ _)
  have hMt : ∀ l m, ∀ s ∈ Icc (0 : ℝ) 1, |φt' l m s| ≤ M := fun l m s hs ↦ by
    simpa [Real.norm_eq_abs] using hM (l, m) s hs
  -- the coupling at the crossing
  have hH'eq : deriv H sₛ = ∑ r, (((lam' sₛ r : ℝ) : ℂ) • P r sₛ + ((lam sₛ r : ℝ) : ℂ) • P' r sₛ) :=
    (hasDerivAt_spectral_sum hP' hH (fun r ↦ hlamd r sₛ)).deriv
  have hg : ‖α p q sₛ‖ = ‖(star (A sₛ) * deriv H sₛ * A sₛ) p q‖ / (2 * π * |(k : ℝ)|) := by
    rw [hαA p q sₛ hsI]
    exact kato_coupling_at_crossing hPP hsum hP' (hAu sₛ hsI) (hPA sₛ hsI) hH'eq hpq hk hcross
  have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  obtain ⟨C₀, hC₀⟩ := lz_chirp_fold_unif (n := d) (z := (d : ℝ)) hpq hkR hc hs0f hαd hα'c hΦd hφd hφ'c hcritt
    (fun l m s hs ↦ hMα (l, m) s hs) (fun l m s hs ↦ hMα' (l, m) s hs) hMt
    ((hΦ5 p q).of_le (by norm_num)) ((hα2 p q).of_le (by norm_num)) hs0 hs1 hcr hvv hv hq hd hg
  -- continuity and Hermiticity for the evolutions
  have hHc : Continuous H := by
    rw [show H = fun s ↦ ∑ r, ((lam s r : ℝ) : ℂ) • P r s from funext hH]
    exact continuous_finset_sum _ fun r _ ↦ (Complex.continuous_ofReal.comp (hlamc r)).smul (hPc r)
  have hHh : ∀ s, (H s).IsHermitian := by
    intro s
    rw [hH s]
    have he := fun r ↦ (hPh r s).eq
    simp only [Matrix.IsHermitian, conjTranspose_sum, conjTranspose_smul, he, Complex.star_def,
      Complex.conj_ofReal]
  have hHth : ∀ s, (H s - ((2 * π * k : ℝ) : ℂ) • P p s).IsHermitian := fun s ↦
    (aliased_shift hPh hPP hH hpq k hcross s).2.1
  refine ⟨|R| + C₀, fun T hT ↦ ?_⟩
  obtain ⟨N, rfl⟩ : ∃ N, T = N + 1 := ⟨T - 1, by omega⟩
  have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
  obtain ⟨U, hU, -⟩ := exists_unique_evolution (fun t ↦ H (t / (N + 1 : ℕ))) ((N + 1 : ℕ) : ℝ) hNpos
    (fun t _ ↦ hHh _)
    (UnitaryProducts.Prose.regulated_of_continuousOn
      (hHc.comp (continuous_id.div_const _)).continuousOn)
  obtain ⟨Ut, hUt, -⟩ := exists_unique_evolution
    (fun t ↦ H (t / (N + 1 : ℕ)) - ((2 * π * k : ℝ) : ℂ) • P p (t / (N + 1 : ℕ))) ((N + 1 : ℕ) : ℝ) hNpos
    (fun t _ ↦ hHth _)
    (UnitaryProducts.Prose.regulated_of_continuousOn
      ((hHc.comp (continuous_id.div_const _)).sub
        (continuous_const.smul ((hPc p).comp (continuous_id.div_const _)))).continuousOn)
  obtain ⟨Zt, hZt0, hZtd, hZtb, -, hab⟩ := hamp N U Ut hU hUt
  have hchirp := lz_product_chirp_form_offDiag hPh hPP hsum hP' hPA hZtd
  have hZt : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt Zt (-(chirpMat ((N + 1 : ℕ) : ℝ) α Φt s * Zt s)) s := by
    intro s hs
    have e : chirpMat ((N + 1 : ℕ) : ℝ) α Φt s =
        chirpMat ((N + 1 : ℕ) : ℝ) (fun l m s ↦ (star (A s) * katoGen P P' s * A s) l m)
          (offDiagPhase fun l m s ↦ aliasPhase Λ p k s l - aliasPhase Λ p k s m) s := by
      ext l m
      simp only [chirpMat, Matrix.of_apply, hαA l m s hs]
      rfl
    rw [e]
    exact hchirp s hs
  have hZte : ∀ s ∈ Icc (0 : ℝ) 1, ∀ l j, ‖Zt s l j‖ ≤ 1 := fun s hs l j ↦
    (norm_entry_le_l2 (Zt s) l j).trans (hZtb s hs)
  have h1 := hC₀ ((N + 1 : ℕ) : ℝ) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)) Zt hZt hZt0 hZte
    (linfty_norm_le_card (Zt 1) (hZte 1 ⟨zero_le_one, le_rfl⟩))
  have h2 := hab p q
  have hℓ : 1 ≤ 2 + Real.log ((N + 1 : ℕ) : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N))
    linarith
  have hR' : R / ((N + 1 : ℕ) : ℝ) ≤ |R| * (2 + Real.log ((N + 1 : ℕ) : ℝ)) / ((N + 1 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right ((le_abs_self R).trans (le_mul_of_one_le_right (abs_nonneg R) hℓ)) hNpos.le
  exact lz_final_step h2 h1 hR'

end RoundedClocksExt.LZ
