/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.LZEntryRate

/-!
# Theorem `lz` (lz.tex): the evolution's transitions and the lower bounds of the norm displays

* `lz_coupling_data`: for any solution `A` of Kato's transport on `[0, 1]` (`A(0) = 1`, unitary), the frame coupling
  `(A^† 𝒜 A)_lm` agrees on `[0, 1]` with a `C²` function on `ℝ` (projections `C³`).
* `lz_evolution_offdiag`: with simple spectrum on `[0, 1]` (no unfolded gap vanishes), every transition amplitude
  of the evolution is small: `|(A(1)^† U(T))_ab| ≤ C(2 + log T)/T` for `a ≠ b` and all real `T ≥ 1`
  (lz.tex: "Moreover `|ψ_p(1)^† U(T) ψ_q(0)| ≤ C/T`", here with the factor `2 + log T`).
* `lz_hamiltonian`: the first display of Theorem `lz` together with the evolution bound and the lower halves of the
  second and third displays, `‖V(T) − e^{iθ}U(T)‖ ≥ L_T − C(2 + log T)/T` for every `θ` (in particular for `θ = 0`
  and for the infimum over `θ`).
-/

@[expose] public section

open scoped BigOperators Topology ContDiff Matrix.Norms.L2Operator
open Complex Set Real Matrix Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt.LZ

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **The frame coupling has a `C²` representative on `ℝ`.** For `C³` spectral projections and any solution `A` of
Kato's transport on `[0, 1]` with `A(0) = 1`, unitary there, some `α ∈ C²(ℝ)` equals `(A^† 𝒜 A)_lm` on `[0, 1]`. -/
theorem lz_coupling_data {P : Fin d → ℝ → 𝕄} (hPh : ∀ r s, (P r s).IsHermitian)
    (hPP : ∀ r r' s, P r s * P r' s = if r = r' then P r s else 0)
    (hsum : ∀ s, ∑ r, P r s = 1) (hP : ∀ r, ContDiff ℝ 3 (P r)) {A : ℝ → 𝕄}
    (hAd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt A (katoGen P (fun r ↦ deriv (P r)) s * A s) s)
    (hA0 : A 0 = 1) (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1) :
    ∃ α : Fin d → Fin d → ℝ → ℂ, (∀ l m, ContDiff ℝ (2 : ℕ) (α l m)) ∧
      ∀ l m, ∀ s ∈ Icc (0 : ℝ) 1, α l m s = (star (A s) * katoGen P (fun r ↦ deriv (P r)) s * A s) l m := by
  have hP2 : ∀ r, ContDiff ℝ (2 : ℕ) (deriv (P r)) := fun r ↦ contDiff_deriv_of_succ (by simpa using hP r)
  have hP' : ∀ r s, HasDerivAt (P r) (deriv (P r) s) s := fun r s ↦
    ((hP r).differentiable (by norm_num) s).hasDerivAt
  obtain ⟨B, hB0, hBd⟩ := kato_transport_open hPh hPP hsum hP' (fun r ↦ (hP2 r).continuous)
  have hBA : ∀ s ∈ Icc (0 : ℝ) 1, B s = A s :=
    eqOn_of_linear_ode (kato_skew hPh hPP hsum hP') hAd
      (fun s hs ↦ hBd s ⟨by linarith [hs.1], by linarith [hs.2]⟩) hA0 hB0 hAu
  refine ⟨cutCoupling P (fun r ↦ deriv (P r)) B, fun l m ↦
    contDiff_cutCoupling (m := 2) (fun r ↦ by simpa using hP r) hBd l m, fun l m s hs ↦ ?_⟩
  rw [cutCoupling_eq l m hs, hBA s hs]

/-- The unfolded phase matrix `Λ_l − Λ_m` with diagonal `s²/2`. -/
def evolPhase (Λ : ℝ → Fin d → ℝ) : Fin d → Fin d → ℝ → ℝ := offDiagPhase fun l m s ↦ Λ s l - Λ s m

/-- `(x + yℓ)/T ≤ (x + y)ℓ/T` for `x ≥ 0`, `ℓ ≥ 1`, `T > 0` (no sign condition on `y`). -/
theorem rate_absorb' {x y ℓ T : ℝ} (hx : 0 ≤ x) (hℓ : 1 ≤ ℓ) (hT : 0 < T) :
    (x + y * ℓ) / T ≤ (x + y) * ℓ / T := by
  apply div_le_div_of_nonneg_right _ hT.le
  nlinarith [mul_le_mul_of_nonneg_left hℓ hx]

set_option maxHeartbeats 3200000 in
/-- **The evolution's transitions are `O((1 + log T)/T)`** (lz.tex, Theorem `lz`, "Moreover"). Spectral data as in
`lz_amplitude_hamiltonian`, simple spectrum on `[0, 1]`, and a solution `A` of Kato's transport on `[0, 1]`
(`A(0) = 1`, unitary, `P_r A = A E_rr`). Then for all real `T ≥ 1`, every evolution `U` of `H(t/T)` and `a ≠ b`:
`|(A(1)^† U(T))_ab| ≤ C(2 + log T)/T`. -/
theorem lz_evolution_offdiag {P : Fin d → ℝ → 𝕄} {H : ℝ → 𝕄} {lam : ℝ → Fin d → ℝ}
    (hPh : ∀ r s, (P r s).IsHermitian) (hPP : ∀ r r' s, P r s * P r' s = if r = r' then P r s else 0)
    (hsum : ∀ s, ∑ r, P r s = 1) (hP : ∀ r, ContDiff ℝ 3 (P r))
    (hH : ∀ s, H s = ∑ r, ((lam s r : ℝ) : ℂ) • P r s) (hlam : ∀ r, ContDiff ℝ 4 fun s ↦ lam s r)
    (hsimple : ∀ l m, l ≠ m → ∀ s ∈ Icc (0 : ℝ) 1, lam s l ≠ lam s m) {A : ℝ → 𝕄}
    (hAd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt A (katoGen P (fun r ↦ deriv (P r)) s * A s) s)
    (hA0 : A 0 = 1) (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hPA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r, P r s * A s = A s * single r r 1) :
    ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ H (t / T)) U 0 T →
      ∀ a b, a ≠ b → ‖(star (A 1) * U T) a b‖ ≤ C * (2 + Real.log T) / T := by
  set P' : Fin d → ℝ → 𝕄 := fun r ↦ deriv (P r) with hP'def
  have hP' : ∀ r s, HasDerivAt (P r) (P' r s) s := fun r s ↦
    ((hP r).differentiable (by norm_num) s).hasDerivAt
  have hPc : ∀ r, Continuous (P r) := fun r ↦ (hP r).continuous
  have hlamc : ∀ r, Continuous fun s ↦ lam s r := fun r ↦ (hlam r).continuous
  set Λ : ℝ → Fin d → ℝ := lzPrim lam with hΛdef
  have hΛ : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ Λ s r) (lam s r) s := fun r s _ ↦
    hasDerivAt_lzPrim hlamc r s
  have hΛ0 : ∀ r, Λ 0 r = 0 := lzPrim_zero lam
  have hΛ5 : ∀ r, ContDiff ℝ (5 : ℕ) (fun s ↦ Λ s r) := fun r ↦
    contDiff_lzPrim (m := 4) (fun r ↦ by simpa using hlam r) r
  obtain ⟨α, hα2, hαA⟩ := lz_coupling_data hPh hPP hsum hP hAd hA0 hAu
  set α' : Fin d → Fin d → ℝ → ℂ := fun l m ↦ deriv (α l m) with hα'def
  have hαd : ∀ l m s, HasDerivAt (α l m) (α' l m s) s := fun l m s ↦
    ((hα2 l m).differentiable (by norm_num) s).hasDerivAt
  have hα'c : ∀ l m, Continuous (α' l m) := fun l m ↦ (hα2 l m).continuous_deriv (by norm_num)
  have hαc : ∀ l m, Continuous (α l m) := fun l m ↦ (hα2 l m).continuous
  -- the phases
  set Ψ : Fin d → Fin d → ℝ → ℝ := evolPhase Λ with hΨdef
  have hΨoff : ∀ l m, l ≠ m → Ψ l m = fun s ↦ Λ s l - Λ s m := fun l m h ↦ by
    funext s; simp [hΨdef, evolPhase, offDiagPhase, h]
  have hΨdiag : ∀ l, Ψ l l = fun s ↦ s ^ 2 / 2 := fun l ↦ by
    funext s; simp [hΨdef, evolPhase, offDiagPhase]
  have hΨ5 : ∀ l m, ContDiff ℝ (5 : ℕ) (Ψ l m) := by
    intro l m
    by_cases h : l = m
    · subst h; rw [hΨdiag]; exact (contDiff_id.pow 2).div_const 2
    · rw [hΨoff l m h]; exact (hΛ5 l).sub (hΛ5 m)
  set ψ : Fin d → Fin d → ℝ → ℝ := fun l m ↦ deriv (Ψ l m) with hψdef
  set ψ' : Fin d → Fin d → ℝ → ℝ := fun l m ↦ deriv (ψ l m) with hψ'def
  have hψ4 : ∀ l m, ContDiff ℝ (4 : ℕ) (ψ l m) := fun l m ↦ contDiff_deriv_of_succ (hΨ5 l m)
  have hΨd : ∀ l m s, HasDerivAt (Ψ l m) (ψ l m s) s := fun l m s ↦
    ((hΨ5 l m).differentiable (by norm_num) s).hasDerivAt
  have hψd : ∀ l m s, HasDerivAt (ψ l m) (ψ' l m s) s := fun l m s ↦
    ((hψ4 l m).differentiable (by norm_num) s).hasDerivAt
  have hψ'c : ∀ l m, Continuous (ψ' l m) := fun l m ↦ (hψ4 l m).continuous_deriv (by norm_num)
  have hψoff : ∀ l m, l ≠ m → ψ l m = fun s ↦ lam s l - lam s m := by
    intro l m h
    funext s
    show deriv (Ψ l m) s = _
    rw [hΨoff l m h]
    exact ((hasDerivAt_lzPrim hlamc l s).sub (hasDerivAt_lzPrim hlamc m s)).deriv
  have hψdiag : ∀ l s, ψ l l s = s := fun l s ↦ by
    show deriv (Ψ l l) s = s
    rw [hΨdiag]
    exact ((hasDerivAt_pow 2 s).div_const 2).deriv.trans (by ring)
  -- a uniform gap and the critical-point bounds
  have hgap1 : ∀ x : Fin d × Fin d, ∃ Γ > 0, x.1 ≠ x.2 → ∀ s ∈ Icc (0 : ℝ) 1, Γ ≤ |ψ x.1 x.2 s| := by
    intro x
    by_cases h : x.1 = x.2
    · exact ⟨1, one_pos, fun h' ↦ (h' h).elim⟩
    · obtain ⟨Γ, hΓ, hΓle⟩ := exists_gap_of_ne_zero (hψ4 x.1 x.2).continuous.continuousOn (fun s hs ↦ by
        rw [hψoff _ _ h]; exact sub_ne_zero.2 (hsimple _ _ h s hs))
      exact ⟨Γ, hΓ, fun _ ↦ hΓle⟩
  choose Γf hΓf hΓfle using hgap1
  obtain ⟨Γ, hΓ, hΓle⟩ := exists_pos_le_of_fintype Γf hΓf
  have hgap : ∀ l m, l ≠ m → ∀ s ∈ Icc (0 : ℝ) 1, Γ ≤ |ψ l m s| := fun l m h s hs ↦
    (hΓle (l, m)).trans (hΓfle (l, m) h s hs)
  set c := min Γ 1 with hcdef
  have hc : 0 < c := lt_min hΓ one_pos
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hcrit : ∀ l m, ∀ s ∈ Icc (0 : ℝ) 1, c * |s - (fun _ _ ↦ (0 : ℝ)) l m| ≤ |ψ l m s| := by
    intro l m s hs
    by_cases h : l = m
    · subst h
      rw [hψdiag, sub_zero]
      exact mul_le_of_le_one_left (abs_nonneg s) (min_le_right _ _)
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)).trans
        (crit_of_gap hΓ.le h0I (hgap l m h) s hs)
  -- sup bounds
  obtain ⟨Mα, hMα⟩ := exists_bound_Icc_of_fintype (fun x : Fin d × Fin d ↦ α x.1 x.2) (fun x ↦ hαc _ _)
  obtain ⟨Mα', hMα'⟩ := exists_bound_Icc_of_fintype (fun x : Fin d × Fin d ↦ α' x.1 x.2) (fun x ↦ hα'c _ _)
  obtain ⟨M, hM⟩ := exists_bound_Icc_of_fintype (fun x : Fin d × Fin d ↦ ψ' x.1 x.2) (fun x ↦ hψ'c _ _)
  have hMt : ∀ l m, ∀ s ∈ Icc (0 : ℝ) 1, |ψ' l m s| ≤ M := fun l m s hs ↦ by
    simpa [Real.norm_eq_abs] using hM (l, m) s hs
  have hΨc : ∀ l m, Continuous (Ψ l m) := fun l m ↦ (hΨ5 l m).continuous
  have hHc : Continuous H := by
    rw [show H = fun s ↦ ∑ r, ((lam s r : ℝ) : ℂ) • P r s from funext hH]
    exact continuous_finset_sum _ fun r _ ↦ (Complex.continuous_ofReal.comp (hlamc r)).smul (hPc r)
  have hHh : ∀ s, (H s).IsHermitian := by
    intro s
    rw [hH s]
    have he := fun r ↦ (hPh r s).eq
    simp only [Matrix.IsHermitian, conjTranspose_sum, conjTranspose_smul, he, Complex.star_def,
      Complex.conj_ofReal]
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set E : ℝ := ((d : ℝ) * primConst Mα Mα' M c) ^ 2 * (d : ℝ) + (((d : ℝ) * primConst Mα Mα' M c) * ((d : ℝ) ^ 3 * (4 * primConst Mα Mα' M c * Mα + primConst Mα Mα' M c * primConst Mα (Mα' + (d : ℝ) * Mα ^ 2) M c)) + (d : ℝ) ^ 3 * (4 * primConst Mα Mα' M c * Mα + primConst Mα Mα' M c * primConst Mα (Mα' + (d : ℝ) * Mα ^ 2) M c)) with hEdef
  set K₂ : ℝ := 2 * Mα / Γ + (Mα' / Γ + Mα * M / Γ ^ 2) with hK₂def
  refine ⟨|E| + |K₂|, fun T hT U hU a b hab ↦ ?_⟩
  have hT0 : 0 < T := one_pos.trans_le hT
  obtain ⟨X, hX0, hXd, hXu, hXU⟩ := slow_evolution (G := H) hHh hHc hT0
  have hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun r ↦ ((lam s r : ℝ) : ℂ)) := fun s hs ↦ by
    rw [hH s]; exact kato_diag (lam s) (hPA s hs)
  obtain ⟨Z, hXZ, hZ0, hZd, hZb⟩ :=
    res_Z_ode hAd hAu hA0 (fun s _ ↦ kato_skew hPh hPP hsum hP' s) hHA hXd hXu hX0 hΛ hΛ0
  have hUT : U T = X 1 := by
    have := hXU U hU 1 h1I
    rwa [mul_one] at this
  have hentry : ‖(star (A 1) * U T) a b‖ = ‖Z 1 a b‖ := by
    rw [hUT, hXZ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAu 1 h1I, Matrix.one_mul]
    simp only [phaseDiag, diagonal_mul, norm_mul, Complex.norm_exp]
    simp
  have hZc : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt Z (-(chirpMat T α Ψ s * Z s)) s := by
    intro s hs
    have e1 : phaseDiag T (Λ s) * (star (A s) * katoGen P P' s * A s) * phaseDiag T (fun r ↦ -Λ s r) =
        chirpMat T (fun l m s ↦ (star (A s) * katoGen P P' s * A s) l m) (fun l m s ↦ Λ s l - Λ s m) s :=
      phaseDiag_conj_eq_chirpMat T (fun s ↦ star (A s) * katoGen P P' s * A s) Λ s
    have e2 : chirpMat T (fun l m s ↦ (star (A s) * katoGen P P' s * A s) l m) (fun l m s ↦ Λ s l - Λ s m) s =
        chirpMat T α Ψ s := by
      ext l m
      simp only [chirpMat, Matrix.of_apply, hαA l m s hs]
      by_cases h : l = m
      · subst h
        rw [kato_frame_diag_zero hPh hPP hsum hP' (hPA s hs) l]
        simp
      · rw [hΨoff l m h]
    have h := hZd s hs
    rw [e1, e2] at h
    exact h
  have hZe : ∀ s ∈ Icc (0 : ℝ) 1, ∀ l j, ‖Z s l j‖ ≤ 1 := fun s hs l j ↦
    (norm_entry_le_l2 (Z s) l j).trans (hZb s hs)
  have hfo := first_order_chirp (n := d) (z := (d : ℝ)) (s₀ := fun _ _ ↦ (0 : ℝ)) hT hc (fun _ _ ↦ h0I)
    hαd hΨd hψd hα'c hψ'c hcrit (fun l m s hs ↦ hMα (l, m) s hs) (fun l m s hs ↦ hMα' (l, m) s hs) hMt hZc
    hZ0 hZe (linfty_norm_le_card (Z 1) (hZe 1 h1I))
  have hns := norm_integral_nonstationary_le hT0 hΓ le_rfl zero_le_one le_rfl (fun s _ ↦ hαd a b s)
    (fun s _ ↦ hΨd a b s) (fun s _ ↦ hψd a b s) (hα'c a b).continuousOn (hψ'c a b).continuousOn
    (hgap a b hab) (fun s hs ↦ hMα (a, b) s hs) (fun s hs ↦ hMα' (a, b) s hs) (hMt a b)
  have hℓ : 1 ≤ 2 + Real.log T := by have := Real.log_nonneg hT; linarith
  rw [hentry]
  exact norm_entry_le_rate_chirp (Z := Z 1) (K₁ := E) (K₂ := K₂) hab hT0 hℓ hαc hΨc (by convert hfo.trans (rate_absorb' (by positivity) hℓ hT0) using 2 <;> (try simp only [hEdef]) <;> ring) hns

set_option maxHeartbeats 1600000 in
/-- **Theorem `lz` (lz.tex) at the Hamiltonian level: the transition amplitude, the evolution's transitions, and the
lower bounds of the norm displays.** Hypotheses of `lz_amplitude_hamiltonian` (selected fold `H̃ = H − 2πk P_p`
with its first-order bound `FoldFirstOrder H̃ R`) and simple spectrum on `[0, 1]`. With
`L_T = g/(|k|√(2π|v|T))`, `g = |(A^† H' A)_pq(s_*)|`, `v = (λ_p − λ_q)'(s_*)`, there is `C` such that for every
integer `T ≥ 1` and every evolution `U` of `H(t/T)`:
(i) `| |(A(1)^† V(T))_pq| − L_T | ≤ C(2 + log T)/T`;
(ii) `|(A(1)^† U(T))_ab| ≤ C(2 + log T)/T` for all `a ≠ b`;
(iii) `L_T − ‖V(T) − e^{iθ} U(T)‖ ≤ C(2 + log T)/T` for every real `θ` (so the lower halves of the second and third
displays of Theorem `lz` hold, for `θ = 0` and for the infimum over `θ`). -/
theorem lz_hamiltonian [NeZero d] {P : Fin d → ℝ → 𝕄} {H : ℝ → 𝕄} {lam : ℝ → Fin d → ℝ}
    (hPh : ∀ r s, (P r s).IsHermitian) (hPP : ∀ r r' s, P r s * P r' s = if r = r' then P r s else 0)
    (hsum : ∀ s, ∑ r, P r s = 1) (hP : ∀ r, ContDiff ℝ 3 (P r)) (hP0 : ∀ r, P r 0 = single r r 1)
    (hH : ∀ s, H s = ∑ r, ((lam s r : ℝ) : ℂ) • P r s) (hlam : ∀ r, ContDiff ℝ 4 fun s ↦ lam s r)
    (hsimple : ∀ l m, l ≠ m → ∀ s ∈ Icc (0 : ℝ) 1, lam s l ≠ lam s m)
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
          C * (2 + Real.log T) / T ∧
        ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ H (t / T)) U 0 T →
          (∀ a b, a ≠ b → ‖(star (A 1) * U T) a b‖ ≤ C * (2 + Real.log T) / T) ∧
          ∀ θ : ℝ, ‖(star (A sₛ) * deriv H sₛ * A sₛ) p q‖ /
              (|(k : ℝ)| * √(2 * π * |deriv (fun s ↦ lam s p - lam s q) sₛ| * T)) -
            ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) - cexp (θ * I) • U T‖ ≤
            C * (2 + Real.log T) / T := by
  obtain ⟨A, hA0, hAd, hAu, hPA, C₁, h1⟩ := lz_amplitude_hamiltonian hPh hPP hsum hP hP0 hH hlam hpq hk hs0 hs1
    hcross hzero hv hother hR
  obtain ⟨C₂, h2⟩ := lz_evolution_offdiag hPh hPP hsum hP hH hlam hsimple hAd hA0 hAu hPA
  refine ⟨A, hA0, hAd, hAu, hPA, |C₁| + |C₂|, fun T hT ↦ ?_⟩
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hℓ : 0 ≤ 2 + Real.log (T : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ T by exact_mod_cast hT); linarith
  have hC1 : C₁ * (2 + Real.log T) / T ≤ (|C₁| + |C₂|) * (2 + Real.log T) / T :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))) hℓ) hT0.le
  have hC2 : C₂ * (2 + Real.log T) / T ≤ (|C₁| + |C₂|) * (2 + Real.log T) / T :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))) hℓ) hT0.le
  have hsplit : C₁ * (2 + Real.log T) / T + C₂ * (2 + Real.log T) / T =
      (C₁ + C₂) * (2 + Real.log T) / T := by ring
  have hC12 : (C₁ + C₂) * (2 + Real.log T) / T ≤ (|C₁| + |C₂|) * (2 + Real.log T) / T :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add (le_abs_self _) (le_abs_self _)) hℓ)
      hT0.le
  have hamp := h1 T hT
  refine ⟨hamp.trans hC1, fun U hU ↦ ⟨fun a b hab ↦ (h2 T (by exact_mod_cast hT) U hU a b hab).trans hC2,
    fun θ ↦ ?_⟩⟩
  have hev := h2 T (by exact_mod_cast hT) U hU p q hpq
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hA1 : star (A 1) * A 1 = 1 := hAu 1 h1I
  have hAu1 : A 1 ∈ unitary 𝕄 := Unitary.mem_iff.mpr ⟨hA1, mul_eq_one_comm.mp hA1⟩
  set V := evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) with hVdef
  have hn : ‖(star (A 1) * (V - cexp (θ * I) • U T)) p q‖ ≤ ‖V - cexp (θ * I) • U T‖ := by
    refine (norm_entry_le_l2 _ p q).trans ?_
    rw [CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hAu1)]
  have he : (star (A 1) * (V - cexp (θ * I) • U T)) p q =
      (star (A 1) * V) p q - cexp (θ * I) * (star (A 1) * U T) p q := by
    simp [Matrix.mul_sub]
  have hc : ‖cexp (θ * I) * (star (A 1) * U T) p q‖ = ‖(star (A 1) * U T) p q‖ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hlow : ‖(star (A 1) * V) p q‖ - ‖(star (A 1) * U T) p q‖ ≤ ‖V - cexp (θ * I) • U T‖ := by
    rw [← hc]
    exact (norm_sub_norm_le _ _).trans (he ▸ hn)
  have hamp' := (abs_le.mp hamp).1
  linarith

end RoundedClocksExt.LZ
