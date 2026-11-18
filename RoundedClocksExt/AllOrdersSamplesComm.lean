/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersTrapezoid
public import RoundedClocksExt.AllOrdersCommutingEvolution

/-!
# Commuting case: locations and durations suffice at every order (samples.tex, Corollary `comm`)

* `iteratedDerivWithin_smul_eq_zero_of_flat` — if `c^{(i)}(x₀) = 0` for `i ≤ m`, then
  `(c F)^{(m)}(x₀) = 0` (derivatives within a set with unique differentiability).
* `orderedProd_exp_of_commute` — an ordered product of exponentials of commuting matrices is the
  exponential of the sum.
* `norm_evol_one_sub_one_le` — `‖e^{-iZ} - 1‖ ≤ e^{‖Z‖} - 1` for any `Z`.
* `samples_cor_comm` — Corollary `comm`: for a commuting Hermitian family `H ∈ C^{K+1}([0, 1])` and an
  increasing bijection `φ ∈ C^{K+2}` of `[0, 1]` flat to order `K` at both ends, the clock with nodes
  `φ(j/T)` and durations `φ'(j/T)` is within `C/T^K` of `U(T)`; `samples_cor_comm_smooth` — for smooth
  data and `φ` flat to infinite order, `O(T^{-K})` for every `K`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff Interval
open Complex Set Real MeasureTheory Matrix Filter NormedSpace
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

section Flat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Leibniz at a flat point:** if `c^{(i)}(x₀) = 0` for `i ≤ m` (within `D`), then
`(c • F)^{(m)}(x₀) = 0`. -/
theorem iteratedDerivWithin_smul_eq_zero_of_flat {D : Set ℝ} (hD : UniqueDiffOn ℝ D) {x₀ : ℝ}
    (hx₀ : x₀ ∈ D) : ∀ (m : ℕ) (c : ℝ → ℝ) (F : ℝ → E),
      ContDiffOn ℝ (m : WithTop ℕ∞) c D → ContDiffOn ℝ (m : WithTop ℕ∞) F D →
      (∀ i ≤ m, iteratedDerivWithin i c D x₀ = 0) →
      iteratedDerivWithin m (fun x ↦ c x • F x) D x₀ = 0 := by
  intro m
  induction m with
  | zero =>
    intro c F _ _ hflat
    have h := hflat 0 le_rfl
    simp only [iteratedDerivWithin_zero] at h ⊢
    rw [h, zero_smul]
  | succ m ih =>
    intro c F hc hF hflat
    have hc1 : DifferentiableOn ℝ c D := hc.differentiableOn (by simp)
    have hF1 : DifferentiableOn ℝ F D := hF.differentiableOn (by simp)
    have hcm : ContDiffOn ℝ (m : WithTop ℕ∞) c D := hc.of_le (by exact_mod_cast Nat.le_succ m)
    have hFm : ContDiffOn ℝ (m : WithTop ℕ∞) F D := hF.of_le (by exact_mod_cast Nat.le_succ m)
    have hc' : ContDiffOn ℝ (m : WithTop ℕ∞) (derivWithin c D) D :=
      hc.derivWithin hD (by push_cast; exact le_rfl)
    have hF' : ContDiffOn ℝ (m : WithTop ℕ∞) (derivWithin F D) D :=
      hF.derivWithin hD (by push_cast; exact le_rfl)
    have heq : EqOn (derivWithin (fun x ↦ c x • F x) D)
        (fun x ↦ c x • derivWithin F D x + derivWithin c D x • F x) D := fun x hx ↦
      derivWithin_fun_smul (hc1 x hx) (hF1 x hx)
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr heq hx₀,
      iteratedDerivWithin_fun_add (f := fun x ↦ c x • derivWithin F D x)
        (g := fun x ↦ derivWithin c D x • F x) hx₀ hD ((hcm.smul hF').contDiffWithinAt hx₀)
        ((hc'.smul hFm).contDiffWithinAt hx₀)]
    have h1 := ih c (derivWithin F D) hcm hF' fun i hi ↦ hflat i (by omega)
    have h2 := ih (derivWithin c D) F hc' hFm fun i hi ↦ by
      rw [← iteratedDerivWithin_succ']
      exact hflat (i + 1) (by omega)
    rw [h1, h2, add_zero]

end Flat

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- An ordered product of exponentials of commuting matrices is the exponential of the sum. -/
theorem orderedProd_exp_of_commute : ∀ (n : ℕ) (X : Fin n → 𝕄), (∀ i j, Commute (X i) (X j)) →
    orderedProd n (fun j ↦ exp (X j)) = exp (∑ j, X j) := by
  letI : NormedAlgebra ℚ 𝕄 := NormedAlgebra.restrictScalars ℚ ℂ 𝕄
  intro n
  induction n with
  | zero => intro X _; simp [orderedProd]
  | succ n ih =>
    intro X hc
    simp only [orderedProd]
    rw [ih (fun j ↦ X j.castSucc) (fun i j ↦ hc _ _), ← exp_add_of_commute
      (Commute.sum_right _ _ _ fun j _ ↦ hc _ _), Fin.sum_univ_castSucc, add_comm]

/-- `‖e^{-iZ} - 1‖ ≤ e^{‖Z‖} - 1` for any matrix `Z`. -/
theorem norm_evol_one_sub_one_le (Z : 𝕄) : ‖evol Z 1 - 1‖ ≤ Real.exp ‖Z‖ - 1 := by
  have h := norm_sub_one_le_of_hasDerivAt (K := fun _ ↦ Z) (X := evol Z) (a := 0) (b := 1)
    (V := ‖Z‖) zero_le_one (norm_nonneg _) continuousOn_const (fun _ _ ↦ le_rfl)
    (continuous_evol' Z).continuousOn (evol_zero Z)
    (fun τ _ ↦ by have := hasDerivAt_evol Z τ; rwa [smul_mul_assoc] at this) 1
    ⟨zero_le_one, le_rfl⟩
  simpa using h

/-- The reparametrized family `H_φ(s) = φ'(s) H(φ(s))` (`φ'` within `[0, 1]`). -/
def reparamH (H : ℝ → 𝕄) (φ : ℝ → ℝ) (s : ℝ) : 𝕄 := derivWithin φ (Icc 0 1) s • H (φ s)

set_option maxHeartbeats 1600000 in
/-- **Corollary `comm`.** Let all `H(s)`, `s ∈ [0, 1]`, be Hermitian and commute, `H ∈ C^{K+1}([0, 1])`,
`K ≥ 1`, and let `φ ∈ C^{K+2}` be an increasing bijection of `[0, 1]` flat to order `K` at both ends
(`φ^{(m)}(0) = φ^{(m)}(1) = 0`, `1 ≤ m ≤ K`). Then the clock with nodes `φ(j/T)`, durations
`φ'(j/T)` and end factors `e^{-iφ'(0)H(0)/2}`, `e^{-iφ'(1)H(1)/2}` (the rounded clock of `H_φ`,
`reparam_clock`) is within `C/T^K` of `U(T)` for every evolution `U` of `H(t/T)`. -/
theorem samples_cor_comm {H : ℝ → 𝕄} (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hcomm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, Commute (H s) (H t)) {K : ℕ} (hK : 1 ≤ K)
    (hsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) H (Icc 0 1)) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ ((K + 2 : ℕ) : WithTop ℕ∞) φ (Icc 0 1)) (hmono : StrictMonoOn φ (Icc 0 1))
    (h0 : φ 0 = 0) (h1 : φ 1 = 1)
    (hflat : ∀ m, 1 ≤ m → m ≤ K → iteratedDerivWithin m φ (Icc 0 1) 0 = 0 ∧
      iteratedDerivWithin m φ (Icc 0 1) 1 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ H (t / T)) U 0 T →
      ‖evol (H 1) (derivWithin φ (Icc 0 1) 1 / 2) *
          orderedProd (T - 1) (fun j : Fin (T - 1) ↦ evol (H (φ ((((j : ℕ) + 1 : ℕ) : ℝ) / T)))
            (derivWithin φ (Icc 0 1) ((((j : ℕ) + 1 : ℕ) : ℝ) / T))) *
          evol (H 0) (derivWithin φ (Icc 0 1) 0 / 2) - U T‖ ≤ C / T ^ K := by
  letI : NormedAlgebra ℚ 𝕄 := NormedAlgebra.restrictScalars ℚ ℂ 𝕄
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hmaps : MapsTo φ (Icc (0 : ℝ) 1) (Icc 0 1) := fun x hx ↦ by
    have a := hmono.monotoneOn ⟨le_refl (0 : ℝ), zero_le_one⟩ hx hx.1
    have b := hmono.monotoneOn hx ⟨zero_le_one, le_refl (1 : ℝ)⟩ hx.2
    rw [h0] at a; rw [h1] at b
    exact ⟨a, b⟩
  have hHφsm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) (reparamH H φ) (Icc 0 1) :=
    contDiffOn_reparam hsm hφ hmaps
  have hφ'sm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) (derivWithin φ (Icc 0 1)) (Icc 0 1) :=
    hφ.derivWithin hD (by push_cast; exact le_of_eq (by ring))
  have hHφ'sm : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) (fun s ↦ H (φ s)) (Icc 0 1) :=
    hsm.comp (hφ.of_le (by exact_mod_cast (show K + 1 ≤ K + 2 by omega))) hmaps
  -- flatness of `H_φ` at both ends
  have hHφflat : ∀ i < K, iteratedDerivWithin i (reparamH H φ) (Icc 0 1) 0 = 0 ∧
      iteratedDerivWithin i (reparamH H φ) (Icc 0 1) 1 = 0 := by
    intro i hi
    have hφ'i : ContDiffOn ℝ (i : WithTop ℕ∞) (derivWithin φ (Icc 0 1)) (Icc 0 1) :=
      hφ'sm.of_le (by exact_mod_cast (show i ≤ K + 1 by omega))
    have hHi : ContDiffOn ℝ (i : WithTop ℕ∞) (fun s ↦ H (φ s)) (Icc 0 1) :=
      hHφ'sm.of_le (by exact_mod_cast (show i ≤ K + 1 by omega))
    have hfl : ∀ x, (x = 0 ∨ x = 1) → ∀ j ≤ i,
        iteratedDerivWithin j (derivWithin φ (Icc 0 1)) (Icc 0 1) x = 0 := by
      intro x hx j hj
      rw [← iteratedDerivWithin_succ']
      rcases hx with rfl | rfl
      · exact (hflat (j + 1) (by omega) (by omega)).1
      · exact (hflat (j + 1) (by omega) (by omega)).2
    exact ⟨iteratedDerivWithin_smul_eq_zero_of_flat hD (by norm_num) i _ _ hφ'i hHi
        (hfl 0 (Or.inl rfl)),
      iteratedDerivWithin_smul_eq_zero_of_flat hD (by norm_num) i _ _ hφ'i hHi
        (hfl 1 (Or.inr rfl))⟩
  obtain ⟨C₁, hC₁0, hC₁⟩ := norm_sum_sub_integral_le_of_flat hK hHφsm hHφflat
  refine ⟨C₁ * Real.exp C₁, by positivity, ?_⟩
  intro T hT U hU
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hφ'0 : derivWithin φ (Icc 0 1) 0 = 0 := by
    have := (hflat 1 le_rfl hK).1; rwa [iteratedDerivWithin_one] at this
  have hφ'1 : derivWithin φ (Icc 0 1) 1 = 0 := by
    have := (hflat 1 le_rfl hK).2; rwa [iteratedDerivWithin_one] at this
  have hcHφ : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      Commute (reparamH H φ a) (reparamH H φ b) := fun a ha b hb ↦
    ((hcomm _ (hmaps ha) _ (hmaps hb)).smul_left _).smul_right _
  have hmemj : ∀ j : ℕ, j < T → (j : ℝ) / T ∈ Icc (0 : ℝ) 1 := fun j hj ↦
    ⟨by positivity, (div_le_one hTpos).mpr (by exact_mod_cast hj.le)⟩
  -- the clock is `exp(-i S)`, `S = Σ_{j<T} H_φ(j/T)`
  set S : 𝕄 := ∑ j ∈ Finset.range T, reparamH H φ ((j : ℝ) / T) with hS
  have hfac : ∀ x, evol (H (φ x)) (derivWithin φ (Icc 0 1) x) = exp (-I • reparamH H φ x) := by
    intro x
    simp only [evol, reparamH]
    rw [smul_comm]
  have hV : evol (H 1) (derivWithin φ (Icc 0 1) 1 / 2) *
      orderedProd (T - 1) (fun j : Fin (T - 1) ↦ evol (H (φ ((((j : ℕ) + 1 : ℕ) : ℝ) / T)))
        (derivWithin φ (Icc 0 1) ((((j : ℕ) + 1 : ℕ) : ℝ) / T))) *
      evol (H 0) (derivWithin φ (Icc 0 1) 0 / 2) = exp (-I • S) := by
    rw [hφ'0, hφ'1, zero_div, evol_zero, evol_zero, one_mul, mul_one]
    simp_rw [hfac]
    have hcX : ∀ i j : Fin (T - 1), Commute (-I • reparamH H φ ((((i : ℕ) + 1 : ℕ) : ℝ) / T))
        (-I • reparamH H φ ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) := by
      intro i j
      have hi : (((i : ℕ) + 1 : ℕ) : ℝ) / T ∈ Icc (0 : ℝ) 1 := hmemj _ (by have := i.2; omega)
      have hj : (((j : ℕ) + 1 : ℕ) : ℝ) / T ∈ Icc (0 : ℝ) 1 := hmemj _ (by have := j.2; omega)
      exact ((hcHφ _ hi _ hj).smul_left _).smul_right _
    rw [orderedProd_exp_of_commute _ _ hcX]
    congr 1
    rw [← Finset.smul_sum, hS]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ reparamH H φ (((j + 1 : ℕ) : ℝ) / T)) (T - 1)]
    have hsplit := Finset.sum_range_succ' (fun j : ℕ ↦ reparamH H φ ((j : ℝ) / T)) (T - 1)
    rw [show T - 1 + 1 = T by omega] at hsplit
    rw [hsplit]
    simp [reparamH, h0, hφ'0]
  -- `U(T) = exp(-i S')`, `S' = T ∫_0^1 H_φ`
  have hUφ := isEvolution_reparam (H := H) (φ := φ) (φ' := derivWithin φ (Icc 0 1))
    (fun s hs ↦ ((hφ.differentiableOn (by simp)) s hs).hasDerivWithinAt) hmono h0 h1 hTpos hU
  have hmemT : ∀ t ∈ Icc (0 : ℝ) T, t / T ∈ Icc (0 : ℝ) 1 := fun t ht ↦
    ⟨div_nonneg ht.1 hTpos.le, (div_le_one hTpos).mpr ht.2⟩
  have hform := isEvolution_eq_exp_integral_of_commute hTpos
    (G := fun t ↦ derivWithin φ (Icc 0 1) (t / T) • H (φ (t / T)))
    (fun t ht ↦ isHermitian_real_smul' _ (hH _ (hmaps (hmemT t ht))))
    (hHφsm.continuousOn.comp (continuous_id.div_const _).continuousOn hmemT)
    (fun s hs t ht ↦ hcHφ _ (hmemT s hs) _ (hmemT t ht)) hUφ T ⟨hTpos.le, le_rfl⟩
  simp only [] at hform
  rw [reparam_end h1 hTpos U] at hform
  have hint := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := T) (reparamH H φ) hTpos.ne'
  simp only [zero_div, div_self hTpos.ne'] at hint
  have hUT : U T = exp (-I • ((T : ℝ) • ∫ s in (0 : ℝ)..1, reparamH H φ s)) := by
    rw [hform, ← hint]
    rfl
  set S' : 𝕄 := (T : ℝ) • ∫ s in (0 : ℝ)..1, reparamH H φ s with hS'
  -- the bound
  have hcSS : Commute S' S := by
    have : Commute (∫ s in (0 : ℝ)..1, reparamH H φ s) S :=
      Commute.sum_right _ _ _ fun j hj ↦ commute_intervalIntegral_of_commuteOn (T := 1)
        hHφsm.continuousOn (fun s hs ↦ hcHφ s hs _ (hmemj j (Finset.mem_range.mp hj)))
        ⟨zero_le_one, le_rfl⟩
    exact this.smul_left _
  have hsplit : exp (-I • S) = exp (-I • S') * evol (S - S') 1 := by
    rw [evol, one_smul, ← NormedSpace.exp_add_of_commute
      (((hcSS.sub_right (Commute.refl S')).smul_left (-I)).smul_right (-I))]
    congr 1
    rw [smul_sub]
    abel
  have hUT1 : ‖exp (-I • S')‖ ≤ 1 := by
    rw [← hUT]; exact norm_le_one_of_star_mul_self (hU.2.2.1 T ⟨hTpos.le, le_rfl⟩)
  have hdiff : ‖S - S'‖ ≤ C₁ / T ^ K := hC₁ T (by omega)
  have hTK : (1 : ℝ) ≤ (T : ℝ) ^ K := one_le_pow₀ (by exact_mod_cast (show 1 ≤ T by omega))
  have hdiff' : ‖S - S'‖ ≤ C₁ := hdiff.trans (div_le_self hC₁0 hTK)
  have hexp : Real.exp ‖S - S'‖ - 1 ≤ ‖S - S'‖ * Real.exp C₁ := by
    have h1 := Real.add_one_le_exp (-‖S - S'‖)
    have h2 : Real.exp ‖S - S'‖ * Real.exp (-‖S - S'‖) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h3 : Real.exp ‖S - S'‖ ≤ Real.exp C₁ := Real.exp_le_exp.mpr hdiff'
    nlinarith [Real.exp_pos ‖S - S'‖, norm_nonneg (S - S')]
  have hfactor : exp (-I • S') * evol (S - S') 1 - exp (-I • S') =
      exp (-I • S') * (evol (S - S') 1 - 1) := by rw [mul_sub, mul_one]
  rw [hV, hUT, hsplit, hfactor]
  calc ‖exp (-I • S') * (evol (S - S') 1 - 1)‖ ≤ ‖exp (-I • S')‖ * ‖evol (S - S') 1 - 1‖ :=
        norm_mul_le _ _
    _ ≤ 1 * (‖S - S'‖ * Real.exp C₁) :=
        mul_le_mul hUT1 ((norm_evol_one_sub_one_le _).trans hexp) (norm_nonneg _) zero_le_one
    _ ≤ 1 * (C₁ / T ^ K * Real.exp C₁) := by gcongr
    _ = C₁ * Real.exp C₁ / T ^ K := by ring

/-- **Corollary `comm`, smooth form:** for smooth commuting `H` and smooth `φ` flat to infinite order
at both ends, the reparametrized clock is within `C_K/T^K` of `U(T)` for every `K`. -/
theorem samples_cor_comm_smooth {H : ℝ → 𝕄} (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hcomm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, Commute (H s) (H t))
    (hsm : ContDiffOn ℝ ∞ H (Icc 0 1)) {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ ∞ φ (Icc 0 1))
    (hmono : StrictMonoOn φ (Icc 0 1)) (h0 : φ 0 = 0) (h1 : φ 1 = 1)
    (hflat : ∀ m, 1 ≤ m → iteratedDerivWithin m φ (Icc 0 1) 0 = 0 ∧
      iteratedDerivWithin m φ (Icc 0 1) 1 = 0) (K : ℕ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ H (t / T)) U 0 T →
      ‖evol (H 1) (derivWithin φ (Icc 0 1) 1 / 2) *
          orderedProd (T - 1) (fun j : Fin (T - 1) ↦ evol (H (φ ((((j : ℕ) + 1 : ℕ) : ℝ) / T)))
            (derivWithin φ (Icc 0 1) ((((j : ℕ) + 1 : ℕ) : ℝ) / T))) *
          evol (H 0) (derivWithin φ (Icc 0 1) 0 / 2) - U T‖ ≤ C / T ^ K :=
  samples_cor_comm hH hcomm hK (hsm.of_le (natCast_le_infty _)) (hφ.of_le (natCast_le_infty _))
    hmono h0 h1 fun m hm _ ↦ hflat m hm


end RoundedClocksExt
