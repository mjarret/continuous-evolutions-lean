/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.LZWindingNorm

/-!
# The evolution's transitions are `O(1/T)` (lz.tex, Theorem `lz`, "Moreover")

`lz_evolution_offdiag` gave `C(2 + log T)/T`, because it went through the chirp lemma that allows a stationary
point. For the evolution of `H` with simple spectrum no phase is stationary (every gap is at least `Γ > 0` on
`[0, 1]`), and the plain first-order identity suffices: with `Y` the interaction-picture generator and
`E(u) = ∫₀ᵘ Y`, every entry of `E(u)` is `O(1/T)` uniformly in `u` (one integration by parts; the diagonal of `Y`
vanishes in Kato's frame), so `‖Z(1) − 1 + E(1)‖ ≤ ‖E(1)‖(‖E(1)‖ + ‖J‖) + ‖J‖` with
`‖J‖ ≤ ∫₀¹ ‖E‖‖Y‖‖Z‖ = O(1/T)`. Hence `|(A(1)^† U(T))_ab| ≤ C/T` for `a ≠ b`: the printed bound.

* `lz_evolution_offdiag_sharp`: the `C/T` bound;
* `lz_theorem_cut_sharp`: `lz_theorem_cut` with the evolution's transitions at `C/T`.
-/

@[expose] public section

open scoped BigOperators Topology ContDiff Matrix.Norms.L2Operator
open Complex Set Real Matrix Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt.LZ

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `intervalIntegral_matrix_apply` for the `L²` operator norm on matrices (the instance in scope here). -/
theorem intervalIntegral_matrix_apply_l2 {F : ℝ → 𝕄} (hF : Continuous F) (a b : ℝ) (i j : Fin d) :
    (∫ u in a..b, F u) i j = ∫ u in a..b, F u i j := by
  let L : 𝕄 →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
  exact (L.intervalIntegral_comp_comm (hF.intervalIntegrable a b)).symm

set_option maxHeartbeats 3200000 in
/-- **The evolution's transitions are `O(1/T)`** (lz.tex, Theorem `lz`, "Moreover", as printed). Spectral data as
in `lz_amplitude_hamiltonian`, simple spectrum on `[0, 1]`, and a solution `A` of Kato's transport on `[0, 1]`
(`A(0) = 1`, unitary, `P_r A = A E_rr`). Then there is `C` such that for all real `T ≥ 1`, every evolution `U` of
`H(t/T)` and `a ≠ b`: `|(A(1)^† U(T))_ab| ≤ C/T`. -/
theorem lz_evolution_offdiag_sharp {P : Fin d → ℝ → 𝕄} {H : ℝ → 𝕄} {lam : ℝ → Fin d → ℝ}
    (hPh : ∀ r s, (P r s).IsHermitian) (hPP : ∀ r r' s, P r s * P r' s = if r = r' then P r s else 0)
    (hsum : ∀ s, ∑ r, P r s = 1) (hP : ∀ r, ContDiff ℝ 3 (P r))
    (hH : ∀ s, H s = ∑ r, ((lam s r : ℝ) : ℂ) • P r s) (hlam : ∀ r, ContDiff ℝ 4 fun s ↦ lam s r)
    (hsimple : ∀ l m, l ≠ m → ∀ s ∈ Icc (0 : ℝ) 1, lam s l ≠ lam s m) {A : ℝ → 𝕄}
    (hAd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt A (katoGen P (fun r ↦ deriv (P r)) s * A s) s)
    (hA0 : A 0 = 1) (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hPA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r, P r s * A s = A s * single r r 1) :
    ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ H (t / T)) U 0 T →
      ∀ a b, a ≠ b → ‖(star (A 1) * U T) a b‖ ≤ C / T := by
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
  set κ : ℝ := (d : ℝ) * ((d : ℝ) * |K₂|) with hκdef
  set ρ : ℝ := κ * ((d : ℝ) * ((d : ℝ) * |Mα|)) with hρdef
  refine ⟨κ * (κ + ρ) + ρ + κ, fun T hT U hU a b hab ↦ ?_⟩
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
  -- the oscillating generator and its primitive are `O(1)` and `O(1/T)`
  set Y : ℝ → 𝕄 := chirpMat T α Ψ with hYdef
  have hYc : Continuous Y := continuous_chirpMat hαc hΨc
  have hαdiag : ∀ l, ∀ s ∈ Icc (0 : ℝ) 1, α l l s = 0 := fun l s hs ↦ by
    rw [hαA l l s hs]; exact kato_frame_diag_zero hPh hPP hsum hP' (hPA s hs) l
  have hκ0 : 0 ≤ κ := by positivity
  have hρ0 : 0 ≤ ρ := by positivity
  have hE : ∀ u ∈ Icc (0 : ℝ) 1, ‖∫ t in (0 : ℝ)..u, Y t‖ ≤ κ / T := by
    intro u hu
    have h := norm_le_card_mul_of_entries (M := ∫ t in (0 : ℝ)..u, Y t) (b := |K₂| / T) fun i m ↦ by
      rw [intervalIntegral_matrix_apply_l2 hYc 0 u i m]
      show ‖∫ t in (0 : ℝ)..u, α i m t * cexp (I * T * Ψ i m t)‖ ≤ _
      by_cases h : i = m
      · subst h
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℂ)) (fun s hs ↦ by
          rw [uIcc_of_le hu.1] at hs
          simp [hαdiag i s ⟨hs.1, hs.2.trans hu.2⟩]), intervalIntegral.integral_zero, norm_zero]
        positivity
      · exact (norm_integral_nonstationary_le hT0 hΓ le_rfl hu.1 hu.2 (fun s _ ↦ hαd i m s)
          (fun s _ ↦ hΨd i m s) (fun s _ ↦ hψd i m s) (hα'c i m).continuousOn (hψ'c i m).continuousOn
          (hgap i m h) (fun s hs ↦ hMα (i, m) s hs) (fun s hs ↦ hMα' (i, m) s hs) (hMt i m)).trans
          (div_le_div_of_nonneg_right (le_abs_self _) hT0.le)
    calc _ ≤ _ := h
      _ = κ / T := by rw [hκdef]; ring
  have hEab : ‖(∫ t in (0 : ℝ)..1, Y t : 𝕄) a b‖ ≤ κ / T :=
    (norm_entry_le_l2 _ a b).trans (hE 1 ⟨zero_le_one, le_rfl⟩)
  have hY : ∀ s ∈ Icc (0 : ℝ) 1, ‖Y s‖ ≤ (d : ℝ) * ((d : ℝ) * |Mα|) := fun s hs ↦
    norm_le_card_mul_of_entries fun i m ↦ by
      show ‖α i m s * cexp (I * T * Ψ i m s)‖ ≤ _
      rw [norm_mul, norm_cexp_I_mul, mul_one]
      exact (hMα (i, m) s hs).trans (le_abs_self _)
  have hZ' : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt Z (-(Y s * Z s)) s := fun s hs ↦ by
    rw [uIcc_of_le zero_le_one] at hs; exact hZc s hs
  have hfo := norm_first_order_le hYc hZ' hZ0
  have hJ : ‖∫ s in (0 : ℝ)..1, (∫ t in (0 : ℝ)..s, Y t) * (Y s * Z s)‖ ≤ ρ / T := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (κ / T) * ((d : ℝ) * ((d : ℝ) * |Mα|) * 1)) fun s hs ↦ ?_).trans (le_of_eq ?_)
    · have hs' : s ∈ Icc (0 : ℝ) 1 := by
        rw [uIoc_of_le zero_le_one] at hs; exact ⟨hs.1.le, hs.2⟩
      calc ‖(∫ t in (0 : ℝ)..s, Y t) * (Y s * Z s)‖
          ≤ ‖∫ t in (0 : ℝ)..s, Y t‖ * (‖Y s‖ * ‖Z s‖) :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ (κ / T) * ((d : ℝ) * ((d : ℝ) * |Mα|) * 1) := by
            gcongr
            · exact hE s hs'
            · exact hY s hs'
            · exact hZb s hs'
    · rw [hρdef, sub_zero, abs_one, mul_one, mul_one]; ring
  have he := hE 1 h1I
  set e := ‖∫ t in (0 : ℝ)..1, Y t‖
  set j := ‖∫ s in (0 : ℝ)..1, (∫ t in (0 : ℝ)..s, Y t) * (Y s * Z s)‖
  have he0 : 0 ≤ e := norm_nonneg _
  have hj0 : 0 ≤ j := norm_nonneg _
  have hZ1 : ‖Z 1‖ ≤ 1 := hZb 1 h1I
  have hκT : κ / T ≤ κ := div_le_self hκ0 hT
  have hρT : ρ / T ≤ ρ := div_le_self hρ0 hT
  have hrem : ‖Z 1 - 1 + ∫ t in (0 : ℝ)..1, Y t‖ ≤ (κ * (κ + ρ) + ρ) / T := by
    refine hfo.trans ?_
    calc e * (e * ‖Z 1‖ + j) + j ≤ (κ / T) * (κ + ρ) + ρ / T := by
          have h1 : e * ‖Z 1‖ + j ≤ κ + ρ := by
            have := mul_le_of_le_one_right he0 hZ1
            linarith
          have h2 : e * (e * ‖Z 1‖ + j) ≤ (κ / T) * (κ + ρ) :=
            mul_le_mul he h1 (by positivity) (by positivity)
          linarith
      _ = (κ * (κ + ρ) + ρ) / T := by field_simp
  have hab' : (1 : 𝕄) a b = 0 := Matrix.one_apply_ne hab
  have hZab : Z 1 a b = (Z 1 - 1 + ∫ t in (0 : ℝ)..1, Y t : 𝕄) a b - (∫ t in (0 : ℝ)..1, Y t : 𝕄) a b := by
    simp [hab']
  rw [hentry, hZab]
  calc _ ≤ ‖(Z 1 - 1 + ∫ t in (0 : ℝ)..1, Y t : 𝕄) a b‖ + ‖(∫ t in (0 : ℝ)..1, Y t : 𝕄) a b‖ := norm_sub_le _ _
    _ ≤ (κ * (κ + ρ) + ρ) / T + κ / T := add_le_add ((norm_entry_le_l2 _ a b).trans hrem) hEab
    _ = (κ * (κ + ρ) + ρ + κ) / T := by ring

set_option maxHeartbeats 1600000 in
/-- **Theorem `lz` (lz.tex) as printed, from the spectral data and the cut.** `lz_theorem_cut` with the evolution's
transitions at the printed rate `C/T` (`lz_evolution_offdiag_sharp`): for every integer `T ≥ 1` and every
evolution `U`, (i) `| |(A(1)^† V(T))_pq| − L_T | ≤ C(2 + log T)/T`; (ii) `|(A(1)^† U(T))_ab| ≤ C/T` for `a ≠ b`;
(iii) `L_T − ‖V(T) − e^{iθ}U(T)‖ ≤ C(2 + log T)/T` for every `θ`, and `‖V(T) − U(T)‖ ≤ L_T + C(2 + log T)/T`. -/
theorem lz_theorem_cut_sharp [NeZero d] {P : Fin d → ℝ → 𝕄} {H : ℝ → 𝕄} {lam : ℝ → Fin d → ℝ}
    (hPh : ∀ r s, (P r s).IsHermitian) (hPP : ∀ r r' s, P r s * P r' s = if r = r' then P r s else 0)
    (hsum : ∀ s, ∑ r, P r s = 1) (hP : ∀ r, ContDiff ℝ 3 (P r)) (hP0 : ∀ r, P r 0 = single r r 1)
    (hH : ∀ s, H s = ∑ r, ((lam s r : ℝ) : ℂ) • P r s) (hlam : ∀ r, ContDiff ℝ 4 fun s ↦ lam s r)
    (hsimple : ∀ l m, l ≠ m → ∀ s ∈ Icc (0 : ℝ) 1, lam s l ≠ lam s m)
    (n : Fin d → ℤ) (a : ℝ → ℝ) {w : ℝ} (hw : w < 2 * π)
    (hcut : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r, lam s r - 2 * π * n r ∈ Icc (a s) (a s + w))
    {p q : Fin d} (hpq : p ≠ q) {k : ℤ} (hk : k ≠ 0) (hnk : n p - n q = k) {sₛ : ℝ} (hs0 : 0 < sₛ) (hs1 : sₛ < 1)
    (hcross : lam sₛ p - lam sₛ q = 2 * π * k)
    (hzero : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ sₛ → lam s p - lam s q ≠ 2 * π * k)
    (hv : deriv (fun s ↦ lam s p - lam s q) sₛ ≠ 0)
    (hother : ∀ l m, l ≠ m → ¬(l = p ∧ m = q) → ¬(l = q ∧ m = p) → ∀ s ∈ Icc (0 : ℝ) 1,
      lam s l - 2 * π * n l ≠ lam s m - 2 * π * n m) :
    ∃ A : ℝ → 𝕄, A 0 = 1 ∧ (∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ r, P r s * A s = A s * single r r 1) ∧
      ∃ C : ℝ, ∀ T : ℕ, 1 ≤ T →
        |‖(star (A 1) * (evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)))) p q‖ -
          ‖(star (A sₛ) * deriv H sₛ * A sₛ) p q‖ /
            (|(k : ℝ)| * √(2 * π * |deriv (fun s ↦ lam s p - lam s q) sₛ| * T))| ≤
          C * (2 + Real.log T) / T ∧
        ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ H (t / T)) U 0 T →
          (∀ a b, a ≠ b → ‖(star (A 1) * U T) a b‖ ≤ C / T) ∧
          (∀ θ : ℝ, ‖(star (A sₛ) * deriv H sₛ * A sₛ) p q‖ /
              (|(k : ℝ)| * √(2 * π * |deriv (fun s ↦ lam s p - lam s q) sₛ| * T)) -
            ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) - cexp (θ * I) • U T‖ ≤
            C * (2 + Real.log T) / T) ∧
          ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) - U T‖ ≤
            ‖(star (A sₛ) * deriv H sₛ * A sₛ) p q‖ /
              (|(k : ℝ)| * √(2 * π * |deriv (fun s ↦ lam s p - lam s q) sₛ| * T)) +
            C * (2 + Real.log T) / T := by
  obtain ⟨R, hR⟩ := foldFirstOrder_winding_of_cut hPh hPP hsum hP hH hlam n a hw hcut
  obtain ⟨A, hA0, hAd, hAu, hPA, C₁, h1⟩ := lz_hamiltonian_winding hPh hPP hsum hP hP0 hH hlam hsimple hpq n hk
    hnk hs0 hs1 hcross hzero hv hother hR
  obtain ⟨B, hB0, hBd, -, -, C₂, h2⟩ := lz_norm_upper_winding hPh hPP hsum hP hP0 hH hlam hsimple hpq n hk hnk
    hs0 hs1 hcross hzero hv hother hR
  obtain ⟨C₃, h3⟩ := lz_evolution_offdiag_sharp hPh hPP hsum hP hH hlam hsimple hAd hA0 hAu hPA
  have hP' : ∀ r s, HasDerivAt (P r) (deriv (P r) s) s := fun r s ↦
    ((hP r).differentiable (by norm_num) s).hasDerivAt
  have hBA : B sₛ = A sₛ :=
    eqOn_of_linear_ode (kato_skew hPh hPP hsum hP') hAd hBd hA0 hB0 hAu sₛ ⟨hs0.le, hs1.le⟩
  refine ⟨A, hA0, hAu, hPA, |C₁| + |C₂| + |C₃|, fun T hT ↦ ?_⟩
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hℓ1 : 1 ≤ 2 + Real.log (T : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ T by exact_mod_cast hT); linarith
  have hℓ : 0 ≤ 2 + Real.log (T : ℝ) := by linarith
  have hC1 : C₁ * (2 + Real.log T) / T ≤ (|C₁| + |C₂| + |C₃|) * (2 + Real.log T) / T :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by
      linarith [le_abs_self C₁, abs_nonneg C₂, abs_nonneg C₃]) hℓ) hT0.le
  have hC2 : C₂ * (2 + Real.log T) / T ≤ (|C₁| + |C₂| + |C₃|) * (2 + Real.log T) / T :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by
      linarith [le_abs_self C₂, abs_nonneg C₁, abs_nonneg C₃]) hℓ) hT0.le
  have hC3 : C₃ / T ≤ (|C₁| + |C₂| + |C₃|) / T :=
    div_le_div_of_nonneg_right (by linarith [le_abs_self C₃, abs_nonneg C₁, abs_nonneg C₂]) hT0.le
  obtain ⟨ha, hrest⟩ := h1 T hT
  refine ⟨ha.trans hC1, fun U hU ↦ ?_⟩
  obtain ⟨-, hc⟩ := hrest U hU
  have hup := h2 T hT U hU
  rw [hBA] at hup
  exact ⟨fun a b hab ↦ (h3 T (by exact_mod_cast hT) U hU a b hab).trans hC3, fun θ ↦ (hc θ).trans hC1,
    hup.trans (by linarith)⟩

end RoundedClocksExt.LZ
