/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersTunedDurations

/-!
# Signs of the untuned drift (item (11), samples.tex, Corollary `cor:bulk`)

`drift_signs`: unless the family commutes on `[0, 1]`, some level drifts up and some level drifts down
(`χ = 0`). The proof:
* `tr (P_p H' P_q H') = ‖P_q H' P_p‖²_F ≥ 0` (`trace_proj_mul_proj_eq`), symmetric in `(p, q)`;
* if every off-diagonal block `P_p H' P_q` (`p ≠ q`) vanishes on `[0, 1]`, the eigenprojectors are constant there
  (`SimpleSpectrum.proj_const_of_offdiag`: differentiate `P² = P`, `H P = λ P`, `P H = λ P`), so `H` commutes with
  itself at all times;
* otherwise the highest coupled level `p*` has every second-order term `≥ 0` and one `> 0` at an interior point, so
  `ω_{p*} < 0`; and `Σ_p ω_p = 0` (`drift_sum`, `χ = 0`), so some `ω_q > 0`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff ComplexOrder
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}

theorem isHermitian_deriv_of_herm {H : ℝ → Matrix (Fin d) (Fin d) ℂ} (herm : ∀ s, (H s).IsHermitian)
    (hd : Differentiable ℝ H) (s : ℝ) : (deriv H s).IsHermitian := by
  have h1 := (hd s).hasDerivAt.star
  have h2 : (fun s ↦ star (H s)) = H := funext fun s ↦ by
    rw [Matrix.star_eq_conjTranspose]; exact (herm s).eq
  rw [h2] at h1
  have := h1.unique (hd s).hasDerivAt
  rw [Matrix.star_eq_conjTranspose] at this
  exact this

theorem trace_proj_mul_proj_eq {P Q A : Matrix (Fin d) (Fin d) ℂ} (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (hA : A.IsHermitian) (hPP : P * P = P) (hQQ : Q * Q = Q) :
    (P * A * Q * A).trace = ((Q * A * P)ᴴ * (Q * A * P)).trace := by
  calc (P * A * Q * A).trace = (P * (P * A * Q * A)).trace := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP]
    _ = ((P * A * Q * A) * P).trace := Matrix.trace_mul_comm _ _
    _ = (P * (A * (Q * Q * (A * P)))).trace := by rw [hQQ]; simp only [Matrix.mul_assoc]
    _ = ((Q * A * P)ᴴ * (Q * A * P)).trace := by
        simp only [conjTranspose_mul, hP.eq, hQ.eq, hA.eq, Matrix.mul_assoc]

section Signs

variable {H : ℝ → Matrix (Fin d) (Fin d) ℂ}

theorem SimpleSpectrum.lam_ne (S : SimpleSpectrum H) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {p q : Fin d} (h : p ≠ q) :
    S.lam p u ≠ S.lam q u :=
  (S.lam_strictMono u hu).injective.ne h

theorem SimpleSpectrum.mul_proj_eq (S : SimpleSpectrum H) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (q : Fin d) :
    H u * S.P q u = S.lam q u • S.P q u := by
  have h := (S.res hu).H_mul_P q
  rwa [S.res_H, S.res_P, S.res_μ, Complex.coe_smul] at h

theorem SimpleSpectrum.proj_mul_eq (S : SimpleSpectrum H) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (q : Fin d) :
    S.P q u * H u = S.lam q u • S.P q u := by
  have h := (S.res hu).P_mul_H q
  rwa [S.res_H, S.res_P, S.res_μ, Complex.coe_smul] at h

theorem SimpleSpectrum.hasDerivWithinAt_P (S : SimpleSpectrum H) (p : Fin d) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (S.P p) (derivWithin (S.P p) (Icc 0 1) s) (Icc 0 1) s :=
  ((S.P_contDiff p).differentiableOn (by simp) s hs).hasDerivWithinAt

/-- Differentiating `P_p² = P_p` within `[0, 1]`. -/
theorem SimpleSpectrum.derivP_idem (S : SimpleSpectrum H) (p : Fin d) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    derivWithin (S.P p) (Icc 0 1) s * S.P p s + S.P p s * derivWithin (S.P p) (Icc 0 1) s =
      derivWithin (S.P p) (Icc 0 1) s := by
  have hP := S.hasDerivWithinAt_P p hs
  exact (uniqueDiffOn_Icc zero_lt_one s hs).eq_deriv _ (hP.mul hP)
    (hP.congr_of_mem (fun u hu ↦ by rw [Pi.mul_apply, S.mul_proj u hu, if_pos rfl]) hs)

/-- Differentiating `H P_p = λ_p P_p` and `P_p H = λ_p P_p` within `[0, 1]`. -/
theorem SimpleSpectrum.derivP_eig (S : SimpleSpectrum H) (hH : Differentiable ℝ H) (p : Fin d) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    deriv H s * S.P p s + H s * derivWithin (S.P p) (Icc 0 1) s =
        S.lam p s • derivWithin (S.P p) (Icc 0 1) s + derivWithin (S.lam p) (Icc 0 1) s • S.P p s ∧
      derivWithin (S.P p) (Icc 0 1) s * H s + S.P p s * deriv H s =
        S.lam p s • derivWithin (S.P p) (Icc 0 1) s + derivWithin (S.lam p) (Icc 0 1) s • S.P p s := by
  have hP := S.hasDerivWithinAt_P p hs
  have hl : HasDerivWithinAt (S.lam p) (derivWithin (S.lam p) (Icc 0 1) s) (Icc 0 1) s :=
    ((S.lam_contDiff p).differentiableOn (by simp) s hs).hasDerivWithinAt
  have hHd : HasDerivWithinAt H (deriv H s) (Icc 0 1) s := (hH s).hasDerivAt.hasDerivWithinAt
  have hu := uniqueDiffOn_Icc zero_lt_one s hs
  exact ⟨hu.eq_deriv _ (hHd.mul hP) ((hl.smul hP).congr_of_mem (fun u hu ↦ S.mul_proj_eq hu p) hs),
    hu.eq_deriv _ (hP.mul hHd) ((hl.smul hP).congr_of_mem (fun u hu ↦ S.proj_mul_eq hu p) hs)⟩

/-- `P_p'` is off-diagonal: its blocks `P_q P_p' P_r` with `q, r` both `p` or both not `p` vanish. -/
theorem SimpleSpectrum.block_derivP_idem (S : SimpleSpectrum H) {p q r : Fin d} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hqr : q = p ↔ r = p) : S.P q s * derivWithin (S.P p) (Icc 0 1) s * S.P r s = 0 := by
  have h : S.P q s * derivWithin (S.P p) (Icc 0 1) s * S.P r s =
      S.P q s * derivWithin (S.P p) (Icc 0 1) s * (S.P p s * S.P r s) +
        S.P q s * S.P p s * derivWithin (S.P p) (Icc 0 1) s * S.P r s := by
    conv_lhs => rw [← S.derivP_idem p hs]
    noncomm_ring
  by_cases hq : q = p
  · obtain rfl := hq; obtain rfl := hqr.mp rfl; simpa [S.mul_proj s hs] using h
  · simpa [S.mul_proj s hs, hq, Ne.symm (mt hqr.mpr hq)] using h

/-- **First-order perturbation theory, all blocks:** `ad_H P_p' = [P_p, H']`, i.e.
`(λ_q − λ_r) P_q P_p' P_r = (δ_{qp} − δ_{pr}) P_q H' P_r`. -/
theorem SimpleSpectrum.block_derivP (S : SimpleSpectrum H) (hH : Differentiable ℝ H) (p q r : Fin d) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ((S.lam q s - S.lam r s : ℝ) : ℂ) • (S.P q s * derivWithin (S.P p) (Icc 0 1) s * S.P r s) =
      (if q = p then S.P q s * deriv H s * S.P r s else 0) - (if p = r then S.P q s * deriv H s * S.P r s else 0) := by
  obtain ⟨e1, e2⟩ := S.derivP_eig hH p hs
  have hc : H s * derivWithin (S.P p) (Icc 0 1) s - derivWithin (S.P p) (Icc 0 1) s * H s =
      S.P p s * deriv H s - deriv H s * S.P p s := by
    rw [← sub_eq_zero, ← sub_eq_zero.mpr (e1.trans e2.symm)]; abel
  have h := (S.res hs).block_fAd (fun x ↦ (x : ℂ)) (derivWithin (S.P p) (Icc 0 1) s) q r
  have hb := (S.res hs).block_comm_P (deriv H s) p q r
  rw [Killing.Resolution.fAd_id, S.res_H] at h
  simp only [S.res_P, S.res_μ] at h hb
  rw [← h, hc, hb]

/-- If every off-diagonal block `P_p H' P_q` vanishes on `[0, 1]`, the eigenprojectors are constant there. -/
theorem SimpleSpectrum.proj_const_of_offdiag (S : SimpleSpectrum H) (hH : Differentiable ℝ H)
    (hoff : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → S.P p u * deriv H u * S.P q u = 0) (p : Fin d) :
    ∀ u ∈ Icc (0 : ℝ) 1, S.P p u = S.P p 0 := by
  refine constant_of_derivWithin_zero ((S.P_contDiff p).differentiableOn (by simp)) fun s hs ↦ ?_
  have hs' : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
  rw [← (S.res hs').sum_block (derivWithin (S.P p) (Icc 0 1) s)]
  refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
  simp only [S.res_P]
  by_cases hqr : q = r
  · subst hqr; exact S.block_derivP_idem hs' Iff.rfl
  · have h := S.block_derivP hH p q r hs'
    rw [hoff s hs' q r hqr, ite_self, ite_self, sub_zero, smul_eq_zero] at h
    exact h.resolve_left (by exact_mod_cast sub_ne_zero.mpr (S.lam_ne hs' hqr))

/-- **Signs of the untuned drift.** Some level drifts up and some level drifts down unless the family commutes. -/
theorem drift_signs {S : SimpleSpectrum H} {φ : ℝ → ℝ} {w : ℝ}
    (h : DriftHyp H S φ (fun _ ↦ 0) w)
    (hnc : ∃ r₁ ∈ Icc (0 : ℝ) 1, ∃ r₂ ∈ Icc (0 : ℝ) 1, H r₁ * H r₂ ≠ H r₂ * H r₁) :
    ∃ p q, 0 < drift H S φ (fun _ ↦ 0) p ∧ drift H S φ (fun _ ↦ 0) q < 0 := by
  classical
  have hHd : Differentiable ℝ H := h.smooth.differentiable (by simp)
  have hH' : ∀ u, (deriv H u).IsHermitian := isHermitian_deriv_of_herm h.herm hHd
  set t : Fin d → Fin d → ℝ → ℝ := fun p q u ↦ (S.P p u * deriv H u * S.P q u * deriv H u).trace.re with ht
  have htr : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p q, (S.P p u * deriv H u * S.P q u * deriv H u).trace =
      ((S.P q u * deriv H u * S.P p u)ᴴ * (S.P q u * deriv H u * S.P p u)).trace := fun u hu p q ↦
    trace_proj_mul_proj_eq (S.proj_herm u hu p) (S.proj_herm u hu q) (hH' u)
      (by rw [S.mul_proj u hu, if_pos rfl]) (by rw [S.mul_proj u hu, if_pos rfl])
  have ht_nonneg : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p q, 0 ≤ t p q u := fun u hu p q ↦ by
    simp only [ht, htr u hu p q]
    exact (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self _).trace_nonneg).1
  have ht_zero : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p q, t p q u = 0 → S.P q u * deriv H u * S.P p u = 0 := by
    intro u hu p q h0
    simp only [ht, htr u hu p q] at h0
    have him := (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self
      (S.P q u * deriv H u * S.P p u)).trace_nonneg).2
    exact trace_conjTranspose_mul_self_eq_zero_iff.mp (Complex.ext h0 him.symm)
  have ht_symm : ∀ u p q, t p q u = t q p u := fun u p q ↦ by
    simp only [ht]
    rw [show S.P q u * deriv H u * S.P p u * deriv H u = (S.P q u * deriv H u) * (S.P p u * deriv H u) by
        simp only [Matrix.mul_assoc],
      show S.P p u * deriv H u * S.P q u * deriv H u = (S.P p u * deriv H u) * (S.P q u * deriv H u) by
        simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
  -- some off-diagonal block is nonzero
  have hex : ∃ p q, p ≠ q ∧ ∃ u ∈ Icc (0 : ℝ) 1, 0 < t p q u := by
    by_contra hne
    push_neg at hne
    have hoff : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → S.P p u * deriv H u * S.P q u = 0 := by
      intro u hu p q hpq
      exact ht_zero u hu q p (le_antisymm (hne q p (Ne.symm hpq) u hu) (ht_nonneg u hu q p))
    have hconst := S.proj_const_of_offdiag hHd hoff
    obtain ⟨r₁, hr₁, r₂, hr₂, hne'⟩ := hnc
    apply hne'
    have hc : ∀ q, H r₁ * S.P q 0 = S.P q 0 * H r₁ := fun q ↦ by
      rw [← hconst q r₁ hr₁, S.mul_proj_eq hr₁, S.proj_mul_eq hr₁]
    rw [S.decomp r₂ hr₂, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, hconst q r₂ hr₂, hc q]
  -- the highest coupled level
  set Cpl : Finset (Fin d) :=
    Finset.univ.filter (fun p ↦ ∃ q, p ≠ q ∧ ∃ u ∈ Icc (0 : ℝ) 1, 0 < t p q u) with hCpl
  have hCne : Cpl.Nonempty := by
    obtain ⟨p, hp⟩ := hex
    exact ⟨p, by simp only [hCpl, Finset.mem_filter, Finset.mem_univ, true_and]; exact hp⟩
  set ps := Cpl.max' hCne with hps
  have hps_mem : ps ∈ Cpl := Cpl.max'_mem hCne
  simp only [hCpl, Finset.mem_filter, Finset.mem_univ, true_and] at hps_mem
  obtain ⟨q₀, hq₀ne, u₀, hu₀, hu₀pos⟩ := hps_mem
  have habove : ∀ q, ps < q → ∀ u ∈ Icc (0 : ℝ) 1, t ps q u = 0 := by
    intro q hq u hu
    by_contra hne
    have hpos : 0 < t q ps u := by
      rw [ht_symm]; exact lt_of_le_of_ne (ht_nonneg u hu ps q) (Ne.symm hne)
    have hmem : q ∈ Cpl := by
      simp only [hCpl, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ps, ne_of_gt hq, u, hu, hpos⟩
    exact absurd (Cpl.le_max' q hmem) (not_le.mpr hq)
  have hq₀lt : q₀ < ps := by
    rcases lt_or_gt_of_ne hq₀ne with hlt | hlt
    · exact absurd (habove q₀ hlt u₀ hu₀) hu₀pos.ne'
    · exact hlt
  -- an interior point where the coupling to q₀ is positive
  have htc : ContinuousOn (t ps q₀) (Icc 0 1) := by
    have hP := fun p ↦ (S.P_contDiff p).continuousOn
    have hD : Continuous (deriv H) := h.smooth.continuous_deriv (by simp)
    refine Complex.continuous_re.comp_continuousOn ?_
    exact continuous_id.matrix_trace.comp_continuousOn
      ((((hP ps).mul hD.continuousOn).mul (hP q₀)).mul hD.continuousOn)
  obtain ⟨u₁, hu₁pos, hu₁mem⟩ : ∃ u₁, 0 < t ps q₀ u₁ ∧ u₁ ∈ Ioo (0 : ℝ) 1 := by
    have hcw : ContinuousWithinAt (t ps q₀) (Ioo 0 1) u₀ := (htc u₀ hu₀).mono Ioo_subset_Icc_self
    haveI : (𝓝[Ioo (0 : ℝ) 1] u₀).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo zero_ne_one]; exact hu₀)
    exact ((hcw.tendsto.eventually (lt_mem_nhds hu₀pos)).and self_mem_nhdsWithin).exists
  obtain ⟨s₀, hs₀, hφs₀⟩ : ∃ s₀ ∈ Ioo (0 : ℝ) 1, φ s₀ = u₁ := by
    have hsub := intermediate_value_Ioo zero_le_one h.flat.smooth.continuous.continuousOn
    rw [h.flat.map_zero, h.flat.map_one] at hsub
    exact hsub hu₁mem
  -- the drift of the highest coupled level is negative
  have hterm_nonneg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ Finset.univ.erase ps,
      0 ≤ frameMult (deriv φ s * (S.lam ps (φ s) - S.lam q (φ s))) * t ps q (φ s) /
        (S.lam ps (φ s) - S.lam q (φ s)) := by
    intro s hs q hq
    have hφs := h.flat.mapsTo hs
    have hqne : q ≠ ps := Finset.ne_of_mem_erase hq
    rcases lt_or_gt_of_ne hqne with hlt | hlt
    · have hgap : 0 < S.lam ps (φ s) - S.lam q (φ s) := sub_pos.mpr (S.lam_strictMono _ hφs hlt)
      have hN : 0 < frameMult (deriv φ s * (S.lam ps (φ s) - S.lam q (φ s))) := by
        have hx := abs_deriv_mul_gap_lt h hs ps q
        rw [← frameBound_abs_eq_frameMult hx]
        exact lt_of_lt_of_le (by norm_num) (one_div_twelve_le_frameBound (abs_nonneg _) hx)
      exact div_nonneg (mul_nonneg hN.le (ht_nonneg _ hφs ps q)) hgap.le
    · rw [habove q hlt _ hφs, mul_zero, zero_div]
  have hsum_nonneg : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ ∑ q ∈ Finset.univ.erase ps,
      frameMult (deriv φ s * (S.lam ps (φ s) - S.lam q (φ s))) * t ps q (φ s) /
        (S.lam ps (φ s) - S.lam q (φ s)) := fun s hs ↦ Finset.sum_nonneg (hterm_nonneg s hs)
  have hint_eq : ∀ s, driftIntegrand H S φ (fun _ ↦ 0) ps s = -(deriv φ s ^ 3 * ∑ q ∈ Finset.univ.erase ps,
      frameMult (deriv φ s * (S.lam ps (φ s) - S.lam q (φ s))) * t ps q (φ s) /
        (S.lam ps (φ s) - S.lam q (φ s))) := fun s ↦ by
    simp only [driftIntegrand, ht]; ring
  have hneg : drift H S φ (fun _ ↦ 0) ps < 0 := by
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (a := 0) (b := 1)
      (f := driftIntegrand H S φ (fun _ ↦ 0) ps) (g := fun _ ↦ 0) zero_lt_one
      (drift_integrand_continuousOn h ps) continuousOn_const
      (fun s hs ↦ by
        have hs' := Ioc_subset_Icc_self hs
        rw [hint_eq, neg_nonpos]
        exact mul_nonneg (pow_nonneg (h.flat.deriv_nonneg s hs') 3) (hsum_nonneg s hs'))
      ⟨s₀, Ioo_subset_Icc_self hs₀, by
        rw [hint_eq, neg_neg_iff_pos]
        refine mul_pos (pow_pos (h.flat.deriv_pos s₀ hs₀) 3) ?_
        refine Finset.sum_pos' (hterm_nonneg s₀ (Ioo_subset_Icc_self hs₀))
          ⟨q₀, Finset.mem_erase.mpr ⟨hq₀ne.symm, Finset.mem_univ _⟩, ?_⟩
        have hφs := h.flat.mapsTo (Ioo_subset_Icc_self hs₀)
        have hgap : 0 < S.lam ps (φ s₀) - S.lam q₀ (φ s₀) := sub_pos.mpr (S.lam_strictMono _ hφs hq₀lt)
        have hN : 0 < frameMult (deriv φ s₀ * (S.lam ps (φ s₀) - S.lam q₀ (φ s₀))) := by
          have hx := abs_deriv_mul_gap_lt h (Ioo_subset_Icc_self hs₀) ps q₀
          rw [← frameBound_abs_eq_frameMult hx]
          exact lt_of_lt_of_le (by norm_num) (one_div_twelve_le_frameBound (abs_nonneg _) hx)
        rw [hφs₀] at hgap hN ⊢
        exact div_pos (mul_pos hN hu₁pos) hgap⟩
    simpa [drift] using hlt
  -- the drifts sum to zero, so some level drifts up
  have hsum : ∑ p, drift H S φ (fun _ ↦ 0) p = 0 := by
    rw [drift_sum h]; simp
  obtain ⟨p, hp⟩ : ∃ p, 0 < drift H S φ (fun _ ↦ 0) p := by
    by_contra hall
    push_neg at hall
    have e := Finset.add_sum_erase Finset.univ (fun p ↦ drift H S φ (fun _ ↦ 0) p) (Finset.mem_univ ps)
    have hn := Finset.sum_nonpos fun q (_ : q ∈ Finset.univ.erase ps) ↦ hall q
    linarith
  exact ⟨p, ps, hp, hneg⟩

/-- **Hellmann–Feynman** (first step of Lemma `lem:diag`): `P_p H' P_p = λ_p' P_p` on `[0, 1]` (one-sided derivatives
at the ends). -/
theorem SimpleSpectrum.proj_deriv_proj (S : SimpleSpectrum H) (hH : Differentiable ℝ H) (p : Fin d) {s : ℝ}
    (hs' : s ∈ Icc (0 : ℝ) 1) :
    S.P p s * deriv H s * S.P p s = derivWithin (S.lam p) (Icc 0 1) s • S.P p s := by
  have h := congrArg (S.P p s * ·) (S.derivP_eig hH p hs').1
  simp only [Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc] at h
  rw [S.proj_mul_eq hs' p, S.mul_proj s hs', if_pos rfl, Matrix.smul_mul,
    add_comm (S.lam p s • (S.P p s * derivWithin (S.P p) (Icc 0 1) s))] at h
  exact add_right_cancel h

/-- `tr (P_p H') = λ_p'` on `[0, 1]`. -/
theorem SimpleSpectrum.trace_proj_deriv (S : SimpleSpectrum H) (hH : Differentiable ℝ H) (p : Fin d) {s : ℝ}
    (hs' : s ∈ Icc (0 : ℝ) 1) :
    (S.P p s * deriv H s).trace = ((derivWithin (S.lam p) (Icc 0 1) s : ℝ) : ℂ) := by
  have hPP : S.P p s * S.P p s = S.P p s := by rw [S.mul_proj s hs', if_pos rfl]
  calc (S.P p s * deriv H s).trace = (S.P p s * (S.P p s * deriv H s)).trace := by
        rw [← Matrix.mul_assoc, hPP]
    _ = (S.P p s * deriv H s * S.P p s).trace := Matrix.trace_mul_comm _ _
    _ = _ := by
        rw [S.proj_deriv_proj hH p hs', Matrix.trace_smul, S.trace_proj s hs', RCLike.real_smul_eq_coe_smul (K := ℂ),
          smul_eq_mul, mul_one]
        rfl

/-- First-order perturbation theory: the off-diagonal blocks of `P_p'` are
`(λ_p − λ_q) P_q P_p' P_p = P_q H' P_p` and `(λ_p − λ_q) P_p P_p' P_q = P_p H' P_q` (`q ≠ p`). -/
theorem SimpleSpectrum.offdiag_derivP (S : SimpleSpectrum H) (hH : Differentiable ℝ H) {p q : Fin d} (hqp : q ≠ p)
    {s : ℝ} (hs' : s ∈ Icc (0 : ℝ) 1) :
    (S.lam p s - S.lam q s) • (S.P q s * derivWithin (S.P p) (Icc 0 1) s * S.P p s) =
        S.P q s * deriv H s * S.P p s ∧
      (S.lam p s - S.lam q s) • (S.P p s * derivWithin (S.P p) (Icc 0 1) s * S.P q s) =
        S.P p s * deriv H s * S.P q s := by
  have h1 := S.block_derivP hH p q p hs'
  rw [if_neg hqp, if_pos rfl, zero_sub] at h1
  refine ⟨?_, ?_⟩
  · rw [← neg_sub, neg_smul, ← Complex.coe_smul, h1, neg_neg]
  · rw [← Complex.coe_smul, S.block_derivP hH p p q hs', if_pos rfl, if_neg hqp.symm, sub_zero]

/-- `P_p' = Σ_{q ≠ p} (P_q P_p' P_p + P_p P_p' P_q)`: the derivative of a projection is off-diagonal. -/
theorem SimpleSpectrum.derivP_eq_sum (S : SimpleSpectrum H) (p : Fin d) {s : ℝ} (hs' : s ∈ Icc (0 : ℝ) 1) :
    derivWithin (S.P p) (Icc 0 1) s = ∑ q ∈ Finset.univ.erase p,
      (S.P q s * derivWithin (S.P p) (Icc 0 1) s * S.P p s +
        S.P p s * derivWithin (S.P p) (Icc 0 1) s * S.P q s) := by
  set D := derivWithin (S.P p) (Icc 0 1) s
  set P := S.P p s
  have hsum : ∑ q ∈ Finset.univ.erase p, S.P q s = 1 - P := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ p), S.sum_proj s hs']
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, hsum]
  calc D = (D * P + P * D) - P * D * P - P * D * P := by
        rw [S.derivP_idem p hs', S.block_derivP_idem hs' Iff.rfl, sub_zero, sub_zero]
    _ = (1 - P) * D * P + P * D * (1 - P) := by noncomm_ring

/-- `tr (P_p' X) = Σ_{q ≠ p} (λ_p − λ_q)⁻¹ tr ((P_q H' P_p + P_p H' P_q) X)` on `[0, 1]` (the frame-derivative term of
`lem:diag` is this with `X = A`). -/
theorem SimpleSpectrum.trace_derivP_mul (S : SimpleSpectrum H) (hH : Differentiable ℝ H) (p : Fin d) {s : ℝ}
    (hs' : s ∈ Icc (0 : ℝ) 1) (X : Matrix (Fin d) (Fin d) ℂ) :
    (derivWithin (S.P p) (Icc 0 1) s * X).trace = ∑ q ∈ Finset.univ.erase p,
      (S.lam p s - S.lam q s)⁻¹ • ((S.P q s * deriv H s * S.P p s + S.P p s * deriv H s * S.P q s) * X).trace := by
  rw [S.derivP_eq_sum p hs', Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hqp : q ≠ p := Finset.ne_of_mem_erase hq
  obtain ⟨h1, h2⟩ := S.offdiag_derivP hH hqp hs'
  rw [← h1, ← h2, ← smul_add, Matrix.smul_mul, Matrix.trace_smul, smul_smul,
    inv_mul_cancel₀ (sub_ne_zero.mpr (S.lam_ne hs' hqp.symm)), one_smul]

/-- `M ↦ Re tr M` as a continuous `ℝ`-linear map. -/
def trRe (d : ℕ) : Matrix (Fin d) (Fin d) ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (Complex.reLm.comp (Matrix.traceLinearMap (Fin d) ℝ ℂ))

theorem trRe_apply (M : Matrix (Fin d) (Fin d) ℂ) : trRe d M = M.trace.re := rfl

/-- **The second derivative of an eigenvalue:** `λ_p'' = Re tr (P_p H'') + 2 Σ_{q ≠ p} tr (P_p H' P_q H')/(λ_p − λ_q)`
on `[0, 1]` (one-sided at the ends); `tr (P_p H' P_q H') = |H'_{pq}|²`. -/
theorem SimpleSpectrum.lam_deriv2 (S : SimpleSpectrum H) (hH : ContDiff ℝ ∞ H) (p : Fin d) {s : ℝ}
    (hs' : s ∈ Icc (0 : ℝ) 1) :
    derivWithin (derivWithin (S.lam p) (Icc 0 1)) (Icc 0 1) s =
      (S.P p s * deriv (deriv H) s).trace.re + 2 * ∑ q ∈ Finset.univ.erase p,
        (S.P p s * deriv H s * S.P q s * deriv H s).trace.re / (S.lam p s - S.lam q s) := by
  have hd := contDiff_infty_iff_deriv.mp hH
  have hH1 : Differentiable ℝ H := hd.1
  have hH2 : Differentiable ℝ (deriv H) := (contDiff_infty_iff_deriv.mp hd.2).1
  have huniq : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) s := uniqueDiffOn_Icc zero_lt_one s hs'
  have hP := S.hasDerivWithinAt_P p hs'
  set D := derivWithin (S.P p) (Icc 0 1) s
  have hM : HasDerivWithinAt (fun u ↦ S.P p u * deriv H u)
      (D * deriv H s + S.P p s * deriv (deriv H) s) (Icc 0 1) s :=
    hP.mul (hH2 s).hasDerivAt.hasDerivWithinAt
  have hT : HasDerivWithinAt (fun u ↦ trRe d (S.P p u * deriv H u))
      (trRe d (D * deriv H s + S.P p s * deriv (deriv H) s)) (Icc 0 1) s :=
    (trRe d).hasFDerivAt.comp_hasDerivWithinAt s hM
  have hL : HasDerivWithinAt (derivWithin (S.lam p) (Icc 0 1))
      (trRe d (D * deriv H s + S.P p s * deriv (deriv H) s)) (Icc 0 1) s :=
    hT.congr_of_mem (fun u hu ↦ by rw [trRe_apply, S.trace_proj_deriv hH1 p hu, Complex.ofReal_re]) hs'
  rw [hL.derivWithin huniq, map_add, trRe_apply, trRe_apply, add_comm]
  congr 1
  rw [S.trace_derivP_mul hH1 p hs', Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hcyc : (S.P q s * deriv H s * S.P p s * deriv H s).trace =
      (S.P p s * deriv H s * S.P q s * deriv H s).trace := by
    rw [show S.P q s * deriv H s * S.P p s * deriv H s = (S.P q s * deriv H s) * (S.P p s * deriv H s) by
        simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  simp only [Matrix.add_mul, Matrix.trace_add, hcyc, Complex.smul_re, Complex.add_re, smul_eq_mul]
  ring

/-- **The integration by parts of `lem:diag`'s first term:** for `f` smooth on `[0, 1]` (an eigenvalue) and `φ`
endpoint-flat, `∫ (φ''' f∘φ + 3 φ' φ'' f'∘φ) = −∫ φ'³ f''∘φ`, since the integrand plus `φ'³ f''∘φ` is the derivative of
`φ'' f∘φ + φ'² f'∘φ`, which vanishes at both ends. -/
theorem EndpointFlat.integral_third_order {φ : ℝ → ℝ} {w : ℝ} (h : EndpointFlat φ w) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Icc 0 1)) :
    ∫ s in (0 : ℝ)..1, (deriv (deriv (deriv φ)) s * f (φ s) +
        3 * deriv φ s * deriv (deriv φ) s * derivWithin f (Icc 0 1) (φ s)) =
      -∫ s in (0 : ℝ)..1, deriv φ s ^ 3 * derivWithin (derivWithin f (Icc 0 1)) (Icc 0 1) (φ s) := by
  set I := Icc (0 : ℝ) 1 with hI
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc zero_lt_one
  obtain ⟨hf0, hf1'⟩ := (contDiffOn_infty_iff_derivWithin hu).1 hf
  obtain ⟨hf1, hf2'⟩ := (contDiffOn_infty_iff_derivWithin hu).1 hf1'
  have hd1 := contDiff_infty_iff_deriv.mp h.smooth
  have hd2 := contDiff_infty_iff_deriv.mp hd1.2
  have hd3 := contDiff_infty_iff_deriv.mp hd2.2
  have hd4 := contDiff_infty_iff_deriv.mp hd3.2
  have hmap := h.mapsTo
  set g : ℝ → ℝ := fun t ↦ deriv (deriv (deriv φ)) t * f (φ t) +
    deriv (deriv φ) t * (derivWithin f I (φ t) * deriv φ t) +
    (2 * deriv φ t * deriv (deriv φ) t * derivWithin f I (φ t) +
      deriv φ t ^ 2 * (derivWithin (derivWithin f I) I (φ t) * deriv φ t)) with hg
  set G : ℝ → ℝ := fun s ↦ deriv (deriv φ) s * f (φ s) + deriv φ s ^ 2 * derivWithin f I (φ s) with hG
  have hGd : ∀ t ∈ I, HasDerivWithinAt G (g t) I t := by
    intro t ht
    have hφ : HasDerivWithinAt φ (deriv φ t) I t := (hd1.1 t).hasDerivAt.hasDerivWithinAt
    have hfφ : HasDerivWithinAt (fun s ↦ f (φ s)) (derivWithin f I (φ t) * deriv φ t) I t :=
      (hf0 _ (hmap ht)).hasDerivWithinAt.comp t hφ hmap
    have hf'φ : HasDerivWithinAt (fun s ↦ derivWithin f I (φ s))
        (derivWithin (derivWithin f I) I (φ t) * deriv φ t) I t :=
      (hf1 _ (hmap ht)).hasDerivWithinAt.comp t hφ hmap
    have h1 : HasDerivWithinAt (deriv φ) (deriv (deriv φ) t) I t := (hd2.1 t).hasDerivAt.hasDerivWithinAt
    have h2 : HasDerivWithinAt (deriv (deriv φ)) (deriv (deriv (deriv φ)) t) I t :=
      (hd3.1 t).hasDerivAt.hasDerivWithinAt
    have hsq : HasDerivWithinAt (fun s ↦ deriv φ s ^ 2) (2 * deriv φ t * deriv (deriv φ) t) I t := by
      convert h1.pow 2 using 1; norm_num
    exact (h2.mul hfφ).add (hsq.mul hf'φ)
  have c0 : ContinuousOn (fun s ↦ f (φ s)) I := hf0.continuousOn.comp hd1.1.continuous.continuousOn hmap
  have c1 : ContinuousOn (fun s ↦ derivWithin f I (φ s)) I :=
    hf1.continuousOn.comp hd1.1.continuous.continuousOn hmap
  have c2 : ContinuousOn (fun s ↦ derivWithin (derivWithin f I) I (φ s)) I :=
    hf2'.continuousOn.comp hd1.1.continuous.continuousOn hmap
  have e1 := hd2.1.continuous.continuousOn (s := I)
  have e2 := hd3.1.continuous.continuousOn (s := I)
  have e3 := hd4.1.continuous.continuousOn (s := I)
  have hk : ContinuousOn (fun s ↦ deriv φ s ^ 3 * derivWithin (derivWithin f I) I (φ s)) I := (e1.pow 3).mul c2
  have hgc : ContinuousOn g I :=
    ((e3.mul c0).add (e2.mul (c1.mul e1))).add ((((continuousOn_const.mul e1).mul e2).mul c1).add
      ((e1.pow 2).mul (c2.mul e1)))
  have hui : Set.uIcc (0 : ℝ) 1 = I := Set.uIcc_of_le zero_le_one
  have hFTC : ∫ s in (0 : ℝ)..1, g s = G 1 - G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (fun t ht ↦ (hGd t ht).continuousWithinAt)
      (fun t ht ↦ (hGd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (ContinuousOn.intervalIntegrable (hui ▸ hgc))
  have hG0 : G 1 - G 0 = 0 := by simp [hG, h.deriv_one, h.deriv2_one, h.deriv_zero, h.deriv2_zero]
  have hsplit : ∫ s in (0 : ℝ)..1, (deriv (deriv (deriv φ)) s * f (φ s) +
        3 * deriv φ s * deriv (deriv φ) s * derivWithin f I (φ s)) =
      ∫ s in (0 : ℝ)..1, (g s - deriv φ s ^ 3 * derivWithin (derivWithin f I) I (φ s)) :=
    intervalIntegral.integral_congr fun t _ ↦ by simp only [hg]; ring
  rw [hsplit, intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (hui ▸ hgc))
    (ContinuousOn.intervalIntegrable (hui ▸ hk)), hFTC, hG0, zero_sub]

/-- **`lem:diag`, the first term of `Y₂`:** `−(1/24) ∫ (H_φ'')_{pp} = (1/12) ∫ φ'³ Σ_{q ≠ p} |H'_{pq}|²/(λ_p − λ_q)` (all at
`φ(s)`); the function of `x_{pq}` contributed by this term is `1/12`. -/
theorem SimpleSpectrum.diag_first_term (S : SimpleSpectrum H) (hH : ContDiff ℝ ∞ H) {φ : ℝ → ℝ} {w : ℝ}
    (h : EndpointFlat φ w) (p : Fin d) :
    -(1 / 24) * ∫ s in (0 : ℝ)..1, (S.P p (φ s) * deriv (deriv (Hphi H φ)) s).trace.re =
      1 / 12 * ∫ s in (0 : ℝ)..1, deriv φ s ^ 3 * ∑ q ∈ Finset.univ.erase p,
        (S.P p (φ s) * deriv H (φ s) * S.P q (φ s) * deriv H (φ s)).trace.re / (S.lam p (φ s) - S.lam q (φ s)) := by
  set I := Icc (0 : ℝ) 1 with hI
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc zero_lt_one
  have hmap := h.mapsTo
  have hd1 := contDiff_infty_iff_deriv.mp h.smooth
  have hd2 := contDiff_infty_iff_deriv.mp hd1.2
  have hd3 := contDiff_infty_iff_deriv.mp hd2.2
  have hd4 := contDiff_infty_iff_deriv.mp hd3.2
  have hHd := contDiff_infty_iff_deriv.mp hH
  have hHd2 := contDiff_infty_iff_deriv.mp hHd.2
  have hφc : ContinuousOn φ I := hd1.1.continuous.continuousOn
  set f := S.lam p with hf
  obtain ⟨hf0, hf1'⟩ := (contDiffOn_infty_iff_derivWithin hu).1 (S.lam_contDiff p)
  obtain ⟨hf1, hf2'⟩ := (contDiffOn_infty_iff_derivWithin hu).1 hf1'
  -- `H_φ''` pointwise
  have hHphi : Hphi H φ = fun s ↦ deriv φ s • H (φ s) :=
    funext fun s ↦ (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm
  have hK0 : ∀ s, HasDerivAt (fun u ↦ H (φ u)) (deriv φ s • deriv H (φ s)) s :=
    fun s ↦ (hHd.1 (φ s)).hasDerivAt.scomp s (hd1.1 s).hasDerivAt
  have hK1 : ∀ s, HasDerivAt (fun u ↦ deriv H (φ u)) (deriv φ s • deriv (deriv H) (φ s)) s :=
    fun s ↦ (hHd2.1 (φ s)).hasDerivAt.scomp s (hd1.1 s).hasDerivAt
  have h1 : ∀ s, HasDerivAt (deriv φ) (deriv (deriv φ) s) s := fun s ↦ (hd2.1 s).hasDerivAt
  have h2 : ∀ s, HasDerivAt (deriv (deriv φ)) (deriv (deriv (deriv φ)) s) s := fun s ↦ (hd3.1 s).hasDerivAt
  have hD1 : deriv (Hphi H φ) = fun s ↦ deriv φ s • (deriv φ s • deriv H (φ s)) + deriv (deriv φ) s • H (φ s) := by
    rw [hHphi]; funext s; exact ((h1 s).smul (hK0 s)).deriv
  have hD2 : ∀ s, deriv (deriv (Hphi H φ)) s =
      deriv φ s • (deriv φ s • (deriv φ s • deriv (deriv H) (φ s)) + deriv (deriv φ) s • deriv H (φ s)) +
        deriv (deriv φ) s • (deriv φ s • deriv H (φ s)) +
        (deriv (deriv φ) s • (deriv φ s • deriv H (φ s)) + deriv (deriv (deriv φ)) s • H (φ s)) := by
    intro s; rw [hD1]; exact (((h1 s).smul ((h1 s).smul (hK1 s))).add ((h2 s).smul (hK0 s))).deriv
  -- the pieces
  set A : ℝ → ℝ := fun s ↦ deriv (deriv (deriv φ)) s * f (φ s) +
    3 * deriv φ s * deriv (deriv φ) s * derivWithin f I (φ s) with hA
  set B : ℝ → ℝ := fun s ↦ deriv φ s ^ 3 * derivWithin (derivWithin f I) I (φ s) with hB
  set L : ℝ → ℝ := fun s ↦ (S.P p (φ s) * deriv (deriv (Hphi H φ)) s).trace.re with hL
  set C : ℝ → ℝ := fun s ↦ deriv φ s ^ 3 * ∑ q ∈ Finset.univ.erase p,
    (S.P p (φ s) * deriv H (φ s) * S.P q (φ s) * deriv H (φ s)).trace.re / (S.lam p (φ s) - S.lam q (φ s)) with hC
  have hpt : ∀ s ∈ I, C s = (A s + B s - L s) / 2 := by
    intro s hs
    have hu' := hmap hs
    have tr0 : (S.P p (φ s) * H (φ s)).trace.re = f (φ s) := by
      rw [S.proj_mul_eq hu', Matrix.trace_smul, S.trace_proj _ hu']; simp [hf]
    have tr1 : (S.P p (φ s) * deriv H (φ s)).trace.re = derivWithin f I (φ s) := by
      rw [S.trace_proj_deriv hHd.1 p hu', Complex.ofReal_re]
    have tr2 := S.lam_deriv2 hH p hu'
    simp only [hA, hB, hL, hC]
    rw [hD2, ← hf, tr2]
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, Complex.add_re,
      Complex.smul_re, smul_eq_mul, tr0, tr1]
    ring
  -- continuity
  have c0 : ContinuousOn (fun s ↦ f (φ s)) I := hf0.continuousOn.comp hφc hmap
  have c1 : ContinuousOn (fun s ↦ derivWithin f I (φ s)) I := hf1.continuousOn.comp hφc hmap
  have c2 : ContinuousOn (fun s ↦ derivWithin (derivWithin f I) I (φ s)) I := hf2'.continuousOn.comp hφc hmap
  have e1 := hd2.1.continuous.continuousOn (s := I)
  have e2 := hd3.1.continuous.continuousOn (s := I)
  have e3 := hd4.1.continuous.continuousOn (s := I)
  have hAc : ContinuousOn A I := (e3.mul c0).add (((continuousOn_const.mul e1).mul e2).mul c1)
  have hBc : ContinuousOn B I := (e1.pow 3).mul c2
  have hHφ : ContDiff ℝ ∞ (Hphi H φ) := by rw [hHphi]; exact hd1.2.smul (hH.comp h.smooth)
  have hHφ2 : Continuous (deriv (deriv (Hphi H φ))) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hHφ).2).2.continuous
  have hLc : ContinuousOn L I :=
    (trRe d).continuous.comp_continuousOn (((S.P_contDiff p).continuousOn.comp hφc hmap).mul hHφ2.continuousOn)
  have hui : Set.uIcc (0 : ℝ) 1 = I := Set.uIcc_of_le zero_le_one
  have iA : IntervalIntegrable A MeasureTheory.volume 0 1 :=
    ContinuousOn.intervalIntegrable (by rw [hui]; exact hAc)
  have iB : IntervalIntegrable B MeasureTheory.volume 0 1 :=
    ContinuousOn.intervalIntegrable (by rw [hui]; exact hBc)
  have iL : IntervalIntegrable L MeasureTheory.volume 0 1 :=
    ContinuousOn.intervalIntegrable (by rw [hui]; exact hLc)
  have hAB : ∫ s in (0 : ℝ)..1, A s = -∫ s in (0 : ℝ)..1, B s := h.integral_third_order (S.lam_contDiff p)
  have hCint : ∫ s in (0 : ℝ)..1, C s = ((∫ s in (0 : ℝ)..1, A s) + (∫ s in (0 : ℝ)..1, B s) -
      ∫ s in (0 : ℝ)..1, L s) / 2 := by
    rw [intervalIntegral.integral_congr (g := fun s ↦ (A s + B s - L s) / 2) (fun s hs ↦ hpt s (hui ▸ hs)),
      intervalIntegral.integral_div, intervalIntegral.integral_sub (iA.add iB) iL, intervalIntegral.integral_add iA iB]
  change -(1 / 24) * ∫ s in (0 : ℝ)..1, L s = 1 / 12 * ∫ s in (0 : ℝ)..1, C s
  rw [hCint, hAB]
  ring

/-- Off-diagonal blocks of `H_φ'`: for `p ≠ q`, `P_p H_φ' P_q = φ'² P_p H'(φ) P_q` (all projectors at `φ(s)`). -/
theorem SimpleSpectrum.proj_derivHphi_proj (S : SimpleSpectrum H) (hH : Differentiable ℝ H) {φ : ℝ → ℝ}
    (hφ1 : Differentiable ℝ φ) (hφ2 : Differentiable ℝ (deriv φ)) {s : ℝ} (hu : φ s ∈ Icc (0 : ℝ) 1) {p q : Fin d}
    (hpq : p ≠ q) :
    S.P p (φ s) * deriv (Hphi H φ) s * S.P q (φ s) =
      ((deriv φ s ^ 2 : ℝ) : ℂ) • (S.P p (φ s) * deriv H (φ s) * S.P q (φ s)) := by
  have hHphi : Hphi H φ = fun s ↦ deriv φ s • H (φ s) :=
    funext fun s ↦ (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm
  have hd : deriv (Hphi H φ) s = deriv φ s • (deriv φ s • deriv H (φ s)) + deriv (deriv φ) s • H (φ s) := by
    rw [hHphi]; exact ((hφ2 s).hasDerivAt.smul ((hH (φ s)).hasDerivAt.scomp s (hφ1 s).hasDerivAt)).deriv
  have h0 : S.P p (φ s) * H (φ s) * S.P q (φ s) = 0 := by
    rw [S.proj_mul_eq hu, Matrix.smul_mul, S.mul_proj _ hu, if_neg hpq, smul_zero]
  rw [hd]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [h0, smul_zero, add_zero, smul_smul, ← sq, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

end Signs

end RoundedClocksExt
