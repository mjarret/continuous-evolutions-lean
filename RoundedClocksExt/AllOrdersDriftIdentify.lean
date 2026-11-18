/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDiscreteRounded
public import RoundedClocksExt.AllOrdersClockExplicit
public import RoundedClocksExt.AllOrdersPhaseCompareComplex
public import RoundedClocksExt.AllOrdersEigenFlat
public import RoundedClocksExt.AllOrdersNonAliased

/-!
# Target G3: the drift numbers through the discrete normal form

normalform.tex, eq:omegadnf. The rounded clock has two expansions in the eigenframes at the ends:

* the continuous one (`nf_clock_explicit`): phases `−T(∫λ_p + Σ_n T^{-n}∫(Γ⁰_n)_pp) − Σ_n T^{1−n} ω_p^{(n)}`,
  where `Γ⁰_n` is the order-`n` diagonal of the continuous normal form of the uncorrected family and `ω^{(n)}`
  the drift numbers;
* the discrete one (`dnf_roundedClock_spectral`): phases `−(Σ_k λ_p(k/N) + (λ_p(1) − λ_p(0))/2) +
  Im Σ_m N^{1−m} ∫ℓ_{m,p}`, where `ℓ_{m,p}` is the order-`m` coefficient of the logarithm of the discrete
  normal form's diagonal factor.

The eigenvalue sum is `N∫λ_p` up to `O(N^{-K})` at flat ends (`eigenvalue_trapezoid`), the two frames differ by
constant diagonal phases at the ends (`eigenframe_diag_phase`), and asymptotic phase coefficients are unique
(`phase_frame_compare_complex`). Comparing the coefficients of `N^{1−n}`:

* `nfDrift_eq_discrete`: `ω_p^{(n)} = −Im ∫₀¹ ℓ_{n,p} − ∫₀¹ (Γ⁰_n)_pp` for `2 ≤ n ≤ K`.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem sum_Ioc_zero_shift (f : ℕ → ℂ) : ∀ K : ℕ,
    ∑ n ∈ Finset.Ioc 0 K, f n = ∑ j ∈ Finset.range K, f (j + 1)
  | 0 => by simp
  | K + 1 => by rw [Finset.sum_Ioc_succ_top (Nat.zero_le K), sum_Ioc_zero_shift f K, Finset.sum_range_succ]

theorem sum_Ioc_one_shift (g : ℕ → ℂ) : ∀ K : ℕ,
    ∑ n ∈ Finset.Ioc 1 K, g n = ∑ j ∈ Finset.range K, (if j = 0 then 0 else g (j + 1))
  | 0 => by simp
  | K + 1 => by
    rw [Finset.sum_range_succ]
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp
    · rw [Finset.sum_Ioc_succ_top (by omega : 1 ≤ K), sum_Ioc_one_shift g K, if_neg (by omega)]

/-- The degree-0 coefficient of the logarithm vanishes. -/
theorem logCoef_zero (a : ℕ → ℂ) (K : ℕ) : logCoef a K 0 = 0 := by
  unfold logCoef
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
  rcases x with ⟨j, l⟩
  simp only [logIdx, Finset.mem_sigma, Fintype.mem_piFinset, Finset.mem_Ico] at hx1
  rcases j with _ | j
  · simp [logTerm]
  · exfalso
    have : 1 ≤ logDeg ⟨j + 1, l⟩ := by
      unfold logDeg
      exact le_trans (hx1.2 0).1 (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (l i)) (Finset.mem_univ 0))
    omega

/-- The continuous phases, rewritten as a power series in `1/N`. -/
theorem cont_phase_eq {N : ℕ} (hN : 0 < N) (L : ℂ) (G z : ℕ → ℂ) (K' : ℕ) :
    Complex.exp (-I * ((N : ℝ) : ℂ) * (L + ∑ n ∈ Finset.Ioc 0 (K' + 1), ((((N : ℝ))⁻¹ ^ n : ℝ) : ℂ) * G n)) *
      Complex.exp (-I * ∑ n ∈ Finset.Ioc 1 (K' + 1), ((((N : ℝ))⁻¹ ^ (n - 1) : ℝ) : ℂ) * z n) =
    Complex.exp (-I * ((N : ℝ) : ℂ) * L) * Complex.exp (I * ∑ j ∈ Finset.range (K' + 1),
      (-G (j + 1) - (if j = 0 then 0 else z (j + 1))) * ((((N : ℝ))⁻¹ ^ j : ℝ) : ℂ)) := by
  have hN0 : ((N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [sum_Ioc_zero_shift, sum_Ioc_one_shift]
  have e1 : ∀ j : ℕ, ((N : ℝ) : ℂ) * ((((N : ℝ))⁻¹ ^ (j + 1) : ℝ) : ℂ) = ((((N : ℝ))⁻¹ ^ j : ℝ) : ℂ) := by
    intro j
    rw [pow_succ]
    push_cast
    rw [mul_comm, mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hN.ne'), mul_one]
  have hs1 : ((N : ℝ) : ℂ) * ∑ j ∈ Finset.range (K' + 1), ((((N : ℝ))⁻¹ ^ (j + 1) : ℝ) : ℂ) * G (j + 1) =
      ∑ j ∈ Finset.range (K' + 1), G (j + 1) * ((((N : ℝ))⁻¹ ^ j : ℝ) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, e1, mul_comm]
  have hs2 : ∑ j ∈ Finset.range (K' + 1), (if j = 0 then 0 else ((((N : ℝ))⁻¹ ^ (j + 1 - 1) : ℝ) : ℂ) * z (j + 1)) =
      ∑ j ∈ Finset.range (K' + 1), (if j = 0 then 0 else z (j + 1)) * ((((N : ℝ))⁻¹ ^ j : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · simp
    · rw [Nat.add_sub_cancel, mul_comm]
  have hs3 : ∑ j ∈ Finset.range (K' + 1), (-G (j + 1) - (if j = 0 then 0 else z (j + 1))) *
      ((((N : ℝ))⁻¹ ^ j : ℝ) : ℂ) = -(∑ j ∈ Finset.range (K' + 1), G (j + 1) * ((((N : ℝ))⁻¹ ^ j : ℝ) : ℂ)) -
      ∑ j ∈ Finset.range (K' + 1), (if j = 0 then 0 else z (j + 1)) * ((((N : ℝ))⁻¹ ^ j : ℝ) : ℂ) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hs3, ← hs1, ← hs2]
  ring

/-- `|e^{−iP} − e^{−iQ}| ≤ |P − Q|` for real `P`, `Q`. -/
theorem norm_exp_neg_I_sub_le (P Q : ℝ) :
    ‖Complex.exp (-I * (P : ℂ)) - Complex.exp (-I * (Q : ℂ))‖ ≤ |P - Q| := by
  have e : Complex.exp (-I * (P : ℂ)) - Complex.exp (-I * (Q : ℂ)) =
      Complex.exp (-I * (P : ℂ)) * (1 - Complex.exp (I * ((P - Q : ℝ) : ℂ))) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [e, norm_mul, norm_exp_neg_I_mul_real, one_mul, norm_sub_rev]
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := P - Q)
  rwa [Real.norm_eq_abs] at this

/-- **The drift numbers through the discrete normal form.** Smooth Hermitian `H` on `[0,1]`, non-aliased (the
cell average is invertible), flat at both ends, simple spectrum, `K ≥ 2`. Let `B` be the eigenframe of
`nf_clock_explicit` and `λ`, `B'` the eigen-data of `dnf_roundedClock_spectral`. Then for `2 ≤ n ≤ K` and every `p`,
`ω_p^{(n)} = −Im ∫₀¹ ℓ_{n,p} − ∫₀¹ (Γ⁰_n)_pp`. -/
theorem nfDrift_eq_discrete (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s))) (hsm : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hflat0 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 0 = 0)
    (hflat1 : ∀ m, 1 ≤ m → iteratedDerivWithin m H (Icc 0 1) 1 = 0)
    (hsimple : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), Function.Injective (hH s hs).eigenvalues) {K : ℕ} (hK : 2 ≤ K) :
    ∃ B : ℝ → 𝕄, ContDiffOn ℝ ∞ B (Icc 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1, star (B s) * B s = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, H s * B s = B s * diagonal (fun p ↦ ((sortedEig H p s : ℝ) : ℂ))) ∧
    ∃ lam : Fin d → ℝ → ℝ, (∀ p, ContDiff ℝ ∞ (lam p)) ∧ (∀ s ∈ Icc (0 : ℝ) 1, ∀ p, lam p s = sortedEig H p s) ∧
    ∃ B' : ℝ → 𝕄, ContDiff ℝ ∞ B' ∧ (∀ s, (B' s)ᴴ * B' s = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, B' s * diagonal (fun p ↦ (lam p s : ℂ)) * (B' s)ᴴ = H s) ∧
      ∀ n ∈ Finset.Icc 2 K, ∀ p, nfDrift (sortedEig H) B (PhiOn (Icc 0 1) H) p n =
        -(((∫ x in (0 : ℝ)..1, logCoef (fun l ↦ dnfD lam (dnfOverlap B') l x p p) K n).im : ℝ) : ℂ) -
          ∫ s in (0 : ℝ)..1, nfRes (sortedEig H) (frameL B (fun _ _ ↦ 0)) n s p p := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hI : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  -- non-aliasing in exponential form
  have hNAexp : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ i j, i ≠ j →
      Complex.exp (I * (((hH s hs).eigenvalues i : ℂ) - (hH s hs).eigenvalues j)) ≠ 1 := by
    intro s hs i j hij he
    have hna := (isUnit_cellAvgL_iff_nonAliased (hH s hs)).mp (hunit s hs)
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp he
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, Complex.mul_re] at him
    by_cases hk0 : k = 0
    · subst hk0
      have : (hH s hs).eigenvalues i = (hH s hs).eigenvalues j := by simp at him; linarith
      exact hij (hsimple s hs this)
    · exact hna i j k hk0 (by simp at him; linarith)
  obtain ⟨-, hsep, -⟩ := exists_smooth_eigenvalues H hH hsm hflat0 hflat1 hsimple
  obtain ⟨B, hB, hBu, hHB, -, C1, hC1⟩ := nf_clock_explicit H hH hunit hsm hflat0 hflat1 hsimple (by omega : 1 ≤ K)
  obtain ⟨lam, hlam, hlamH, B', hB'c, hB'u, hB'H, C2, N₂, hC2⟩ :=
    dnf_roundedClock_spectral H hH hsm hflat0 hflat1 hsimple hNAexp K
  refine ⟨B, hB, hBu, hHB, lam, hlam, hlamH, B', hB'c, hB'u, hB'H, ?_⟩
  -- the two frames at the ends differ by diagonal phases
  have hframe : ∀ s ∈ Icc (0 : ℝ) 1, ∃ g : Fin d → ℂ, (∀ p, ‖g p‖ = 1) ∧ B' s = B s * diagonal g := by
    intro s hs
    refine eigenframe_diag_phase (lam := fun p ↦ sortedEig H p s) (fun p q h ↦ ?_) (hBu s hs)
      (mul_eq_one_comm.mp (hBu s hs)) (hB'u s) (hHB s hs) ?_
    · by_contra hpq; exact hsep s hs p q hpq h
    · rw [← hB'H s hs]
      congr 3
      funext p
      rw [hlamH s hs p]
  obtain ⟨g0, hg0, hB'0⟩ := hframe 0 h0
  obtain ⟨g1, hg1, hB'1⟩ := hframe 1 h1
  -- the eigenvalue sums at flat ends
  set F : ℝ → 𝕄 := fun s ↦ B' s * diagonal (fun p ↦ (lam p s : ℂ)) * (B' s)ᴴ with hFdef
  have hFH : EqOn F H (Icc 0 1) := fun s hs ↦ hB'H s hs
  have hF : ContDiff ℝ ∞ F := by
    simp only [hFdef]
    refine (hB'c.mul ?_).mul (contDiff_star_mat hB'c)
    rw [dnf_contDiff_iff_entry]
    intro j l
    simp only [diagonal_apply]
    by_cases h : j = l
    · subst h; simp only [if_true]; exact Complex.ofRealCLM.contDiff.comp (hlam j)
    · simp only [if_neg h]; exact contDiff_const
  have hFflat : ∀ s₀ ∈ ({0, 1} : Set ℝ), ∀ j, 1 ≤ j → iteratedDeriv j F s₀ = 0 := by
    intro s₀ hs₀ j hj
    have hs : s₀ ∈ Icc (0 : ℝ) 1 := by
      rcases hs₀ with rfl | rfl
      · exact h0
      · exact h1
    rw [← iteratedDerivWithin_eq_iteratedDeriv hI ((hF.of_le (by exact_mod_cast le_top)).contDiffAt) hs,
      iteratedDerivWithin_congr hFH hs]
    rcases hs₀ with rfl | rfl
    · exact hflat0 j hj
    · exact hflat1 j hj
  choose Ctr hCtr using fun p ↦ eigenvalue_trapezoid hlam hB'c hB'u (hFflat 0 (by simp)) (hFflat 1 (by simp)) p K
  set C3 : ℝ := ∑ p, |Ctr p| with hC3
  -- integrals of the eigenvalues
  set Lr : Fin d → ℝ := fun p ↦ ∫ x in (0 : ℝ)..1, lam p x with hLr
  have hLsorted : ∀ p, (∫ s in (0 : ℝ)..1, ((sortedEig H p s : ℝ) : ℂ)) = ((Lr p : ℝ) : ℂ) := by
    intro p
    rw [intervalIntegral.integral_ofReal]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le zero_le_one] at hs
    exact (hlamH s hs p).symm
  have hLlam : ∀ p, (∫ s in (0 : ℝ)..1, ((lam p s : ℝ) : ℂ)) = ((Lr p : ℝ) : ℂ) := fun p ↦
    intervalIntegral.integral_ofReal
  -- evolutions exist
  have hUex : ∀ T : ℕ, ∃ U : ℝ → 𝕄, IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • H s) U 0 1 := by
    intro T
    obtain ⟨Y, hY⟩ := exists_evolution_corrGen H hH hunit hsm 0 T
    exact ⟨Y, by simpa [corrGen] using hY⟩
  choose Uf hUf using hUex
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  -- the coefficients
  set G : ℕ → Fin d → ℂ := fun n p ↦ ∫ s in (0 : ℝ)..1, nfRes (sortedEig H) (frameL B (fun _ _ ↦ 0)) n s p p
  set z : ℕ → Fin d → ℂ := fun n p ↦ nfDrift (sortedEig H) B (PhiOn (Icc 0 1) H) p n
  set ℓ : ℕ → Fin d → ℝ := fun m p ↦
    (∫ x in (0 : ℝ)..1, logCoef (fun l ↦ dnfD lam (dnfOverlap B') l x p p) (K' + 1) m).im
  set ζ : Fin d → ℂ := fun p ↦ g1 p * star (g0 p)
  have hζ : ∀ p, ‖ζ p‖ = 1 := fun p ↦ by
    simp only [ζ, norm_mul, norm_star, hg0, hg1, mul_one]
  set γ : Fin d → ℝ := fun p ↦ arg (ζ p)
  have hγ : ∀ p, Complex.exp (I * (γ p : ℂ)) = ζ p := fun p ↦ by
    have := norm_mul_exp_arg_mul_I (ζ p)
    rw [hζ p, Complex.ofReal_one, one_mul] at this
    rw [mul_comm]; exact this
  set a : ℕ → Fin d → ℂ := fun j p ↦ -G (j + 1) p - (if j = 0 then 0 else z (j + 1) p)
  set b : ℕ → Fin d → ℝ := fun j p ↦ ℓ (j + 1) p + (if j = 0 then γ p else 0)
  set w : ℕ → Fin d → ℂ := fun N p ↦ Complex.exp (-I * ((N : ℝ) : ℂ) * ((Lr p : ℝ) : ℂ))
  have hw : ∀ N p, ‖w N p‖ = 1 := fun N p ↦ by
    simp only [w]
    rw [show -I * ((N : ℝ) : ℂ) * ((Lr p : ℝ) : ℂ) = -I * (((N : ℝ) * Lr p : ℝ) : ℂ) by push_cast; ring]
    exact norm_exp_neg_I_mul_real _
  have hunitB : ∀ s ∈ Icc (0 : ℝ) 1, ‖B s‖ ≤ 1 := fun s hs ↦
    norm_le_one_of_unitary (by rw [← Matrix.star_eq_conjTranspose]; exact mul_eq_one_comm.mp (hBu s hs))
  have hunitB' : ∀ s ∈ Icc (0 : ℝ) 1, ‖star (B s)‖ ≤ 1 := fun s hs ↦
    norm_le_one_of_unitary (by rw [Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose,
      ← Matrix.star_eq_conjTranspose]; exact hBu s hs)
  -- continuous expansion
  have ha : ∀ N : ℕ, 2 ≤ N → ‖roundedClock H N - B 1 * diagonal (fun p ↦ w N p *
      Complex.exp (I * ∑ j ∈ Finset.range (K' + 1), a j p * ((((N : ℝ)⁻¹) ^ j : ℝ) : ℂ))) * star (B 0)‖ ≤
      C1 * ((N : ℝ)⁻¹) ^ (K' + 1) := by
    intro N hN
    have h := hC1 N hN (Uf N) (hUf N)
    have hd : (fun p ↦ w N p * Complex.exp (I * ∑ j ∈ Finset.range (K' + 1), a j p *
        ((((N : ℝ)⁻¹) ^ j : ℝ) : ℂ))) = fun p ↦
        Complex.exp (-I * ((N : ℝ) : ℂ) * ((∫ s in (0 : ℝ)..1, ((sortedEig H p s : ℝ) : ℂ)) +
          ∑ n ∈ Finset.Ioc 0 (K' + 1), ((((N : ℝ))⁻¹ ^ n : ℝ) : ℂ) * G n p)) *
        Complex.exp (-I * ∑ n ∈ Finset.Ioc 1 (K' + 1), ((((N : ℝ))⁻¹ ^ (n - 1) : ℝ) : ℂ) * z n p) := by
      funext p
      rw [cont_phase_eq (by omega) _ (fun n ↦ G n p) (fun n ↦ z n p) K', hLsorted p]
    rw [hd, inv_pow, ← div_eq_mul_inv]
    exact h
  -- discrete expansion
  have hb : ∀ N : ℕ, max N₂ 1 ≤ N → ‖roundedClock H N - B 1 * diagonal (fun p ↦ w N p *
      Complex.exp (I * ((∑ j ∈ Finset.range (K' + 1), b j p * ((N : ℝ)⁻¹) ^ j : ℝ) : ℂ))) * star (B 0)‖ ≤
      (C2 + C3) * ((N : ℝ)⁻¹) ^ (K' + 1) := by
    intro N hN
    have hNpos : 0 < N := by omega
    have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
    have h := hC2 N (le_of_max_le_left hN)
    set v : Fin d → ℂ := fun p ↦ Complex.exp (-I * (((1 / 2 : ℝ) * lam p 1 : ℝ) : ℂ)) *
      ((∏ k ∈ Finset.range N, Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ))) *
        exp (I * ((∑ m ∈ Finset.range (K' + 1 + 1), ((1 / N : ℝ) : ℂ) ^ m * ((N : ℂ) *
          ∫ x in (0 : ℝ)..1, logCoef (fun l ↦ dnfD lam (dnfOverlap B') l x p p) (K' + 1) m)).im : ℂ))) *
      Complex.exp (-I * (((-(1 / 2) : ℝ) * lam p 0 : ℝ) : ℂ)) with hv
    -- the discrete expansion in the frame `B`
    have hfr : B' 1 * diagonal v * (B' 0)ᴴ = B 1 * diagonal (fun p ↦ ζ p * v p) * star (B 0) := by
      have hd : (diagonal g1 * (diagonal v * diagonal (star g0)) : 𝕄) = diagonal (fun p ↦ ζ p * v p) := by
        rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
        congr 1
        funext p
        simp only [ζ, Pi.star_apply]
        ring
      rw [hB'1, hB'0, conjTranspose_mul, diagonal_conjTranspose, ← Matrix.star_eq_conjTranspose (B 0), ← hd]
      simp only [Matrix.mul_assoc]
    rw [hfr] at h
    -- the entries
    set t : Fin d → ℂ := fun p ↦ w N p *
      Complex.exp (I * ((∑ j ∈ Finset.range (K' + 1), b j p * ((N : ℝ)⁻¹) ^ j : ℝ) : ℂ))
    set P : Fin d → ℝ := fun p ↦ ∑ k ∈ Finset.range N, lam p ((k : ℝ) / N) + (lam p 1 - lam p 0) / 2
    set S : Fin d → ℝ := fun p ↦ ∑ j ∈ Finset.range (K' + 1), ℓ (j + 1) p * ((N : ℝ)⁻¹) ^ j
    have hS : ∀ p, ((∑ m ∈ Finset.range (K' + 1 + 1), ((1 / N : ℝ) : ℂ) ^ m * ((N : ℂ) *
        ∫ x in (0 : ℝ)..1, logCoef (fun l ↦ dnfD lam (dnfOverlap B') l x p p) (K' + 1) m)).im) = S p := by
      intro p
      rw [Finset.sum_range_succ']
      simp only [logCoef_zero, intervalIntegral.integral_zero, mul_zero, add_zero]
      rw [Complex.im_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have e : ((1 / N : ℝ) : ℂ) ^ (j + 1) * (N : ℂ) = ((((N : ℝ)⁻¹) ^ j : ℝ) : ℂ) := by
        push_cast
        rw [pow_succ, mul_assoc, one_div, inv_mul_cancel₀ (by exact_mod_cast hNpos.ne'), mul_one]
      rw [← mul_assoc, e, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, mul_comm]
    have hvP : ∀ p, v p = Complex.exp (-I * (P p : ℂ)) * Complex.exp (I * (S p : ℂ)) := by
      intro p
      simp only [hv, P]
      rw [hS p, ← Complex.exp_sum]
      rw [show Complex.exp (-I * (((1 / 2 : ℝ) * lam p 1 : ℝ) : ℂ)) * (Complex.exp (∑ k ∈ Finset.range N,
          -I * (lam p ((k : ℝ) / N) : ℂ)) * Complex.exp (I * (S p : ℂ))) *
          Complex.exp (-I * (((-(1 / 2) : ℝ) * lam p 0 : ℝ) : ℂ)) =
          Complex.exp (-I * (((1 / 2 : ℝ) * lam p 1 : ℝ) : ℂ) + (∑ k ∈ Finset.range N,
          -I * (lam p ((k : ℝ) / N) : ℂ)) + -I * (((-(1 / 2) : ℝ) * lam p 0 : ℝ) : ℂ)) *
          Complex.exp (I * (S p : ℂ)) by rw [Complex.exp_add, Complex.exp_add]; ring]
      congr 2
      push_cast
      rw [← Finset.mul_sum]
      ring
    have htP : ∀ p, t p = Complex.exp (-I * (((N : ℝ) * Lr p : ℝ) : ℂ)) * (ζ p * Complex.exp (I * (S p : ℂ))) := by
      intro p
      simp only [t, w]
      have hbs : (∑ j ∈ Finset.range (K' + 1), b j p * ((N : ℝ)⁻¹) ^ j) = γ p + S p := by
        simp only [b, S, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_range, Nat.zero_lt_succ, if_true, pow_zero, mul_one]
        ring
      rw [hbs, ← hγ p, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hent : ∀ p, ‖ζ p * v p - t p‖ ≤ C3 / (N : ℝ) ^ (K' + 1) := by
      intro p
      have e : ζ p * v p - t p = ζ p * Complex.exp (I * (S p : ℂ)) *
          (Complex.exp (-I * (P p : ℂ)) - Complex.exp (-I * (((N : ℝ) * Lr p : ℝ) : ℂ))) := by
        rw [hvP p, htP p]; ring
      have hS1 : ‖Complex.exp (I * (S p : ℂ))‖ = 1 := Complex.norm_exp_I_mul_ofReal _
      rw [e, norm_mul, norm_mul, hζ p, hS1, one_mul, one_mul]
      refine (norm_exp_neg_I_sub_le _ _).trans ?_
      have htr := hCtr p N hNpos
      have hcast : ∑ k ∈ Finset.range N, ((lam p ((k : ℝ) / N) : ℝ) : ℂ) + ((lam p 1 : ℂ) - lam p 0) / 2 -
          (N : ℂ) * ∫ x in (0 : ℝ)..1, ((lam p x : ℝ) : ℂ) = ((P p - (N : ℝ) * Lr p : ℝ) : ℂ) := by
        rw [hLlam p]; simp only [P]; push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs] at htr
      refine htr.trans ?_
      gcongr
      exact (le_abs_self _).trans (Finset.single_le_sum (f := fun q ↦ |Ctr q|) (fun q _ ↦ abs_nonneg _)
        (Finset.mem_univ p))
    have hdiag : ‖B 1 * diagonal (fun p ↦ ζ p * v p - t p) * star (B 0)‖ ≤ C3 / (N : ℝ) ^ (K' + 1) := by
      have hC3n : 0 ≤ C3 / (N : ℝ) ^ (K' + 1) := div_nonneg (Finset.sum_nonneg fun q _ ↦ abs_nonneg _)
        (by positivity)
      calc ‖B 1 * diagonal (fun p ↦ ζ p * v p - t p) * star (B 0)‖
          ≤ ‖B 1‖ * ‖(diagonal (fun p ↦ ζ p * v p - t p) : 𝕄)‖ * ‖star (B 0)‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 1 * (C3 / (N : ℝ) ^ (K' + 1)) * 1 := by
            gcongr
            · exact hunitB 1 h1
            · exact norm_diagonal_le _ hC3n hent
            · exact hunitB' 0 h0
        _ = C3 / (N : ℝ) ^ (K' + 1) := by ring
    have hsplit : roundedClock H N - B 1 * diagonal t * star (B 0) =
        (roundedClock H N - B 1 * diagonal (fun p ↦ ζ p * v p) * star (B 0)) +
          B 1 * diagonal (fun p ↦ ζ p * v p - t p) * star (B 0) := by
      rw [← diagonal_sub, Matrix.mul_sub, Matrix.sub_mul]
      abel
    show ‖roundedClock H N - B 1 * diagonal t * star (B 0)‖ ≤ _
    rw [hsplit, inv_pow, add_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]
    exact (norm_add_le _ _).trans (add_le_add h hdiag)
  -- compare
  have hX : (B 1)ᴴ * B 1 = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact hBu 1 h1
  have hY : star (B 0) * (star (B 0))ᴴ = 1 := by
    rw [Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose, ← Matrix.star_eq_conjTranspose]
    exact hBu 0 h0
  intro n hn p
  rw [Finset.mem_Icc] at hn
  obtain ⟨-, hj⟩ := phase_frame_compare_complex (n := K') hX hY hw ha hb p
  have := hj (n - 1) (by omega) (by omega)
  simp only [a, b, ℓ, if_neg (show n - 1 ≠ 0 by omega), add_zero, Nat.sub_add_cancel (by omega : 1 ≤ n)] at this
  simp only [z, G] at this ⊢
  linear_combination -this

end RoundedClocksExt
