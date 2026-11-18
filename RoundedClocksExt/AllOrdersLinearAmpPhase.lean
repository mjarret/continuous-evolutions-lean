/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersLinearAmpFlat
public import RoundedClocksExt.AllOrdersDriftIdentify
public import RoundedClocksExt.AllOrdersEvolutionExplicit

/-!
# Target G3: the evolution's diagonal phases from the linear amplitudes (normalform.tex sec:linamp)

The evolution `U` of `T·H`, written in a parallel eigenframe `A` that is flat at both ends, has two expansions:

* through the continuous normal form (`nf_evolution_explicit`): `U(1) ≈ A(1) diag(e^{−iT(∫λ_p + Σ_n T^{−n} G_{n,p})})
  A(0)†`, where `G_{n,p} = ∫₀¹ (Γ⁰_n)_pp` comes from the nonlinear normal-form recursion;
* through the linear amplitudes (`linAmp_duhamel`): `U(1) A(0) ≈ A(1) Ŵ(1) diag(e^{−iT∫λ_p})`, with
  `Ŵ(0) = 1` and `Ŵ(1) = diag(w_p)` diagonal at flat ends (`ampSum_zero_of_flat`, `ampSum_offDiag_of_flat`).

Taking the logarithm of `w_p = 1 + Σ_l ε^l (W_l)_pp(1)` with explicit coefficients (`logCoef`) and comparing
asymptotic phase coefficients (`phase_coeff_unique_complex`):

* `linAmp_phase_eq`: `G_{j+1,p} = i [ε^j] log w_p` for `1 ≤ j ≤ K`.

So the evolution half of the drift numbers is given by the LINEAR recursion `W_n` and one universal logarithm.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `N Σ_{0<n≤K+1} N^{−n} G_n = Σ_{j≤K} N^{−j} G_{j+1}`. -/
theorem mul_sum_Ioc_inv_pow {N : ℕ} (hN : 0 < N) (G : ℕ → ℂ) (K : ℕ) :
    ((N : ℝ) : ℂ) * ∑ n ∈ Finset.Ioc 0 (K + 1), ((((N : ℝ))⁻¹ ^ n : ℝ) : ℂ) * G n =
      ∑ j ∈ Finset.range (K + 1), G (j + 1) * ((((N : ℝ))⁻¹ ^ j : ℝ) : ℂ) := by
  rw [sum_Ioc_zero_shift, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_assoc, mul_comm _ (G (j + 1))]
  congr 1
  rw [pow_succ]
  push_cast
  rw [mul_comm, mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hN.ne'), mul_one]

/-- `‖Σ_{1≤l≤K} ε^l a_l‖ ≤ ε Σ ‖a_l‖` for `0 ≤ ε ≤ 1`. -/
theorem norm_sum_Ico_pow_le (a : ℕ → ℂ) (K : ℕ) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ‖∑ l ∈ Finset.Ico 1 (K + 1), (ε : ℂ) ^ l * a l‖ ≤ ε * ∑ l ∈ Finset.Ico 1 (K + 1), ‖a l‖ := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h0]
  have : 1 ≤ l := (Finset.mem_Ico.mp hl).1
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_of_le_one h0 h1 this).trans (by rw [pow_one]))
    (norm_nonneg _)

/-- **The continuous normal-form phases from the linear amplitudes.** Smooth distinct eigenvalues `λ_p`, a smooth
frame `A` on `ℝ`, unitary on `[0,1]` with `H A = A Λ` there, parallel (`(A†A')_pp = 0`) and flat at both ends
(`A'` flat at `0` and `1`). Then for `1 ≤ j ≤ K` and every `p`,
`∫₀¹ (Γ⁰_{j+1})_pp = i [ε^j] log(1 + Σ_{1≤l≤K+1} ε^l (W_l)_pp(1))`, with `W_l = linAmp λ (A†A') l`. -/
theorem linAmp_phase_eq {lam : Fin d → ℝ → ℝ} {H A : ℝ → 𝕄} (K : ℕ)
    (hlam : ∀ p, ContDiff ℝ ∞ (lam p)) (hsep : ∀ s p q, p ≠ q → lam p s ≠ lam q s)
    (hHc : ContinuousOn H (Icc 0 1)) (hHh : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hA : ContDiff ℝ ∞ A) (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    (hpar : ∀ s p, (star (A s) * deriv A s) p p = 0)
    (hflat0 : FlatAt univ (deriv A) 0) (hflat1 : FlatAt univ (deriv A) 1) :
    ∀ j, 1 ≤ j → j ≤ K → ∀ p,
      ∫ s in (0 : ℝ)..1, nfRes lam (frameL A (fun _ _ ↦ 0)) (j + 1) s p p =
        I * logCoef (fun l ↦ linAmp lam (fun s ↦ star (A s) * deriv A s) l 1 p p) (K + 1) j := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hI : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  set a : ℝ → 𝕄 := fun s ↦ star (A s) * deriv A s with hadef
  have hA' : ContDiff ℝ ∞ (deriv A) := (contDiff_infty_iff_deriv.1 hA).2
  have ha : ContDiff ℝ ∞ a := dnf_contDiff_mul (contDiff_star_mat hA) hA'
  have haf : ∀ s₀, FlatAt univ (deriv A) s₀ → FlatAt univ a s₀ := fun s₀ h ↦
    flatAt_mul_left uniqueDiffOn_univ (mem_univ s₀) (contDiff_star_mat hA).contDiffOn hA'.contDiffOn h
  have hflatI : ∀ s₀ ∈ Icc (0 : ℝ) 1, FlatAt univ (deriv A) s₀ →
      FlatAt (Icc 0 1) (derivWithin A (Icc 0 1)) s₀ := by
    intro s₀ hs₀ h m
    rw [← iteratedDerivWithin_succ',
      iteratedDerivWithin_eq_iteratedDeriv hI ((hA.of_le (by exact_mod_cast le_top)).contDiffAt) hs₀,
      iteratedDeriv_succ']
    have := h m
    rwa [iteratedDerivWithin_univ] at this
  -- the two estimates
  obtain ⟨M, hM⟩ := nf_evolution_explicit (K := K + 1) (by omega) (fun p ↦ (hlam p).contDiffOn)
    (fun s _ p q h ↦ hsep s p q h) hHc hHh hA.contDiffOn hAu hAu' hHA (hflatI 0 h0 hflat0)
    (hflatI 1 h1 hflat1)
  have hAd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt A (A s * a s) (Icc 0 1) s := by
    intro s hs
    have e : A s * a s = deriv A s := by
      simp only [hadef]
      rw [← Matrix.mul_assoc, hAu' s hs, Matrix.one_mul]
    rw [e]; exact (hA.differentiable (by simp) s).hasDerivAt.hasDerivWithinAt
  have hAn : ∀ s ∈ Icc (0 : ℝ) 1, ‖A s‖ ≤ 1 := fun s hs ↦
    norm_le_one_of_unitary (by rw [← Matrix.star_eq_conjTranspose]; exact hAu' s hs)
  have hA0n : ‖star (A 0)‖ ≤ 1 :=
    norm_le_one_of_unitary (by rw [Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose,
      ← Matrix.star_eq_conjTranspose]; exact hAu 0 h0)
  obtain ⟨C, hC⟩ := linAmp_duhamel (K := K + 1) hlam hsep ha hpar hHh hAd hAn hHA
  -- evolutions exist
  have hUex : ∀ T : ℝ, ∃ U : ℝ → 𝕄, IsEvolution (fun s ↦ ((T : ℝ) : ℂ) • H s) U 0 1 := by
    intro T
    have hh : ∀ s ∈ Icc (0 : ℝ) 1, (((T : ℝ) : ℂ) • H s).IsHermitian := by
      intro s hs
      show (((T : ℝ) : ℂ) • H s)ᴴ = _
      rw [conjTranspose_smul, (hHh s hs).eq, Complex.star_def, Complex.conj_ofReal]
    obtain ⟨Y, hY, -⟩ := exists_unique_evolution _ 1 one_pos hh
      (UnitaryProducts.Prose.regulated_of_continuousOn (hHc.const_smul _))
    exact ⟨Y, hY⟩
  choose Uf hUf using hUex
  -- the diagonal dynamical phase
  set φ : Fin d → ℝ → ℝ := fun p s ↦ ∫ t in (0 : ℝ)..s, lam p t with hφ
  have hφd : ∀ p s, HasDerivAt (φ p) (lam p s) s := fun p s ↦
    ((hlam p).continuous.integral_hasStrictDerivAt 0 s).hasDerivAt
  set Ψ : ℝ → ℝ → 𝕄 := fun T s ↦ diagonal fun p ↦ Complex.exp (-I * (((T * φ p s : ℝ)) : ℂ)) with hΨ
  have hΨd : ∀ T s, HasDerivAt (Ψ T)
      (-I • (((T : ℝ) : ℂ) • (diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)) * Ψ T s))) s := by
    intro T s
    have h := hasDerivAt_diagonal (d := d) (g := fun p s ↦ Complex.exp (-I * (((T * φ p s : ℝ)) : ℂ)))
      (g' := fun p ↦ Complex.exp (-I * (((T * φ p s : ℝ)) : ℂ)) * (-I * (((T * lam p s : ℝ)) : ℂ)))
      fun p ↦ (((hφd p s).const_mul T).ofReal_comp.const_mul (-I)).cexp
    convert h using 1
    ext p q
    by_cases hpq : p = q
    · subst hpq
      simp only [hΨ, Matrix.smul_apply, diagonal_mul_diagonal, diagonal_apply_eq, smul_eq_mul]
      push_cast; ring
    · simp [hΨ, diagonal_apply_ne _ hpq]
  have hΨ0 : ∀ T, Ψ T 0 = 1 := fun T ↦ by simp [hΨ, hφ]
  have hΨn : ∀ T s, ‖Ψ T s‖ ≤ 1 := fun T s ↦
    norm_diagonal_le _ zero_le_one fun p ↦ (norm_exp_neg_I_mul_real _).le
  -- notation
  set w : ℕ → Fin d → ℂ := fun l p ↦ linAmp lam a l 1 p p with hw
  set G : ℕ → Fin d → ℂ := fun n p ↦ ∫ s in (0 : ℝ)..1, nfRes lam (frameL A (fun _ _ ↦ 0)) n s p p with hG
  set Lc : Fin d → ℕ → ℂ := fun p m ↦ logCoef (fun l ↦ w l p) (K + 1) m with hLc
  have hX : (A 1)ᴴ * A 1 = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact hAu 1 h1
  have hY : star (A 0) * (star (A 0))ᴴ = 1 := by
    rw [Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose, ← Matrix.star_eq_conjTranspose]
    exact hAu 0 h0
  -- entrywise estimate: `|w_p − e^{−iNρ_p}| ≤ (C + M) / N^{K+1}`
  have hent : ∀ N : ℕ, 1 ≤ N → ∀ p,
      ‖(1 + ∑ l ∈ Finset.Ico 1 (K + 1 + 1), (((1 / (N : ℝ) : ℝ) : ℂ)) ^ l * w l p) -
        Complex.exp (-I * ∑ j ∈ Finset.range (K + 1), G (j + 1) p * ((((N : ℝ))⁻¹ ^ j : ℝ) : ℂ))‖ ≤
        (C + M) / (N : ℝ) ^ (K + 1) := by
    intro N hN p
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    set T : ℝ := (N : ℝ) with hT
    set ε : ℂ := ((1 / T : ℝ) : ℂ) with hε
    have hD := hC T hNpos (Uf T) (Ψ T) (hUf T) (fun s _ ↦ (hΨd T s).hasDerivWithinAt) (hΨ0 T)
      (fun s _ ↦ hΨn T s)
    have hE := hM T (by rw [hT]; exact_mod_cast hN) (Uf T) (hUf T)
    rw [ampSum_zero_of_flat hlam hsep ha (haf 0 hflat0), ampSum_offDiag_of_flat hlam hsep ha (haf 1 hflat1)] at hD
    set wv : Fin d → ℂ := fun q ↦ 1 + ∑ l ∈ Finset.Ico 1 (K + 1 + 1), ε ^ l * linAmp lam a l 1 q q with hwv
    set ψ : Fin d → ℂ := fun q ↦ Complex.exp (-I * (((T * φ q 1 : ℝ)) : ℂ)) with hψ
    set ρ : Fin d → ℂ := fun q ↦ ∑ n ∈ Finset.Ioc 0 (K + 1), ((T⁻¹ ^ n : ℝ) : ℂ) * G n q with hρ
    set De : Fin d → ℂ := fun q ↦ Complex.exp (-I * (T : ℂ) * ((∫ s in (0 : ℝ)..1, ((lam q s : ℝ) : ℂ)) + ρ q))
      with hDe
    have hDψ : ∀ q, De q = ψ q * Complex.exp (-I * ((T : ℂ) * ρ q)) := by
      intro q
      simp only [hDe, hψ, hφ]
      rw [intervalIntegral.integral_ofReal, ← Complex.exp_add]
      congr 1
      push_cast; ring
    have hdiag : ‖wv p * ψ p - De p‖ ≤ (C + M) / T ^ (K + 1) := by
      have hsplit : A 1 * diagonal (fun q ↦ wv q * ψ q - De q) * star (A 0) =
          (A 1 * diagonal wv * Ψ T 1 - Uf T 1 * (A 0 * 1)) * star (A 0) +
            (Uf T 1 - A 1 * diagonal De * star (A 0)) := by
        have hd : (diagonal (fun q ↦ wv q * ψ q - De q) : 𝕄) = diagonal wv * Ψ T 1 - diagonal De := by
          simp only [hΨ, diagonal_mul_diagonal, ← diagonal_sub]
          rfl
        rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc (Uf T 1),
          hAu' 0 h0, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
        abel
      have hb := (norm_le_norm_diagonal (fun q ↦ wv q * ψ q - De q) p).trans (norm_diag_le_of_frames hX hY _)
      rw [hsplit] at hb
      refine hb.trans ((norm_add_le _ _).trans ?_)
      have h1' : ‖(A 1 * diagonal wv * Ψ T 1 - Uf T 1 * (A 0 * 1)) * star (A 0)‖ ≤ C / T ^ (K + 1) :=
        (norm_mul_le _ _).trans ((mul_le_mul hD hA0n (norm_nonneg _) (by
          exact (norm_nonneg _).trans hD)).trans (by rw [mul_one]))
      have h2' : ‖Uf T 1 - A 1 * diagonal De * star (A 0)‖ ≤ M / T ^ (K + 1) := by
        simpa [hDe, hρ] using hE
      rw [add_div]
      exact add_le_add h1' h2'
    have hψ1 : ‖ψ p‖ = 1 := norm_exp_neg_I_mul_real _
    have hρN : (T : ℂ) * ρ p = ∑ j ∈ Finset.range (K + 1), G (j + 1) p * ((((N : ℝ))⁻¹ ^ j : ℝ) : ℂ) :=
      mul_sum_Ioc_inv_pow hN (fun n ↦ G n p) K
    rw [hDψ p, hρN] at hdiag
    have e : wv p * ψ p - ψ p * Complex.exp (-I * ∑ j ∈ Finset.range (K + 1), G (j + 1) p *
        ((((N : ℝ))⁻¹ ^ j : ℝ) : ℂ)) = ψ p * (wv p - Complex.exp (-I * ∑ j ∈ Finset.range (K + 1),
        G (j + 1) p * ((((N : ℝ))⁻¹ ^ j : ℝ) : ℂ))) := by ring
    rw [e, norm_mul, hψ1, one_mul] at hdiag
    exact hdiag
  -- the logarithm and the comparison of coefficients
  intro j hj1 hjK p
  have hCM : 0 ≤ C + M := by
    have := (norm_nonneg _).trans (hent 1 le_rfl p)
    simpa using this
  set S : ℝ := ∑ l ∈ Finset.Ico 1 (K + 1 + 1), ‖w l p‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set c6 : ℝ := 2 * S ^ (K + 1 + 1) + ∑ x ∈ logIdx (K + 1), ‖logTerm (fun l ↦ w l p) x‖ with hc6
  have hc6n : 0 ≤ c6 :=
    add_nonneg (mul_nonneg zero_le_two (pow_nonneg hS0 _)) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  set c7 : ℝ := ‖Lc p (K + 1)‖ + c6 with hc7
  have hc7n : 0 ≤ c7 := add_nonneg (norm_nonneg _) hc6n
  set gG : ℝ := ∑ i ∈ Finset.range (K + 1), ‖G (i + 1) p‖ with hgG
  set eG : ℝ := Real.exp gG with heG
  have heG0 : 0 ≤ eG := (Real.exp_pos _).le
  set Cf : ℝ := eG * (C + M) + (1 + eG * (C + M)) * (2 * c7) with hCf
  set N₀ : ℕ := ⌈2 * (S + c7)⌉₊ + 1 with hN₀
  have key : ∀ N : ℕ, N₀ ≤ N → ‖Complex.exp (I * ∑ i ∈ Finset.range (K + 1),
      (-I * Lc p i + G (i + 1) p) * ((((N : ℝ)⁻¹) ^ i : ℝ) : ℂ)) - 1‖ ≤ Cf * ((N : ℝ)⁻¹) ^ (K + 1) := by
    intro N hN
    have hN1 : 1 ≤ N := by omega
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hE := hent N hN1 p
    set ε : ℝ := 1 / (N : ℝ) with hε
    have hε0 : 0 ≤ ε := by positivity
    have hε1 : ε ≤ 1 := by rw [hε, div_le_one hNpos]; exact_mod_cast hN1
    have hεc : ε * (S + c7) ≤ 1 / 2 := by
      have hc := Nat.le_ceil (2 * (S + c7))
      have hN' : (⌈2 * (S + c7)⌉₊ : ℝ) + 1 ≤ N := by exact_mod_cast hN
      rw [hε, div_mul_eq_mul_div, one_mul, div_le_iff₀ hNpos]
      linarith
    have hεS : ε * S ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_left (by linarith) hε0) hεc
    have hεc7 : ε * c7 ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_left (by linarith) hε0) hεc
    have hεK : ε ^ (K + 1) ≤ ε := pow_le_of_le_one hε0 hε1 (by omega)
    have hεK1 : ε ^ (K + 1) ≤ 1 := hεK.trans hε1
    set x : ℂ := ∑ l ∈ Finset.Ico 1 (K + 1 + 1), (ε : ℂ) ^ l * w l p with hx
    have hxn : ‖x‖ ≤ 1 / 2 := (norm_sum_Ico_pow_le _ _ hε0 hε1).trans hεS
    have hne : 1 + x ≠ 0 := by
      intro h
      have hx1 : x = -1 := by linear_combination h
      rw [hx1, norm_neg, norm_one] at hxn
      norm_num at hxn
    have hlog := norm_log_sub_logCoef_le (fun l ↦ w l p) (K + 1) hε0 hε1 hεS
    set ν : ℂ := ∑ i ∈ Finset.range (K + 1), G (i + 1) p * ((((N : ℝ))⁻¹ ^ i : ℝ) : ℂ) with hν
    set Q0 : ℂ := ∑ m ∈ Finset.range (K + 1), (ε : ℂ) ^ m * Lc p m with hQ0
    have hsplit : ∑ m ∈ Finset.range (K + 1 + 1), (ε : ℂ) ^ m * logCoef (fun l ↦ w l p) (K + 1) m =
        Q0 + (ε : ℂ) ^ (K + 1) * Lc p (K + 1) := Finset.sum_range_succ _ _
    set r : ℂ := log (1 + x) - (Q0 + (ε : ℂ) ^ (K + 1) * Lc p (K + 1)) with hr
    have hrn : ‖r‖ ≤ ε ^ (K + 1 + 1) * c6 := by
      rw [hr, ← hsplit]; exact hlog
    set δ : ℂ := (ε : ℂ) ^ (K + 1) * Lc p (K + 1) + r with hδ
    have hδn : ‖δ‖ ≤ ε ^ (K + 1) * c7 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε0, hc7, mul_add]
      refine add_le_add le_rfl (hrn.trans ?_)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hε0 hε1 (by omega)) hc6n
    have hδ1 : ‖δ‖ ≤ 1 := hδn.trans ((mul_le_mul_of_nonneg_right hεK hc7n).trans (by linarith))
    set Q : ℂ := Q0 + I * ν with hQ
    have hQδ : Complex.exp (Q + δ) = (1 + x) * Complex.exp (I * ν) := by
      have e : Q + δ = log (1 + x) + I * ν := by rw [hQ, hδ, hr]; ring
      rw [e, Complex.exp_add, Complex.exp_log hne]
    have hexpν : ‖Complex.exp (I * ν)‖ ≤ eG := by
      refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_mul, Complex.norm_I, one_mul, hν]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hN1)))
    have hEe : ‖(1 + x) - Complex.exp (-I * ν)‖ ≤ (C + M) * ε ^ (K + 1) := by
      have e : (C + M) * ε ^ (K + 1) = (C + M) / (N : ℝ) ^ (K + 1) := by
        rw [hε, div_pow, one_pow, mul_one_div]
      rw [e]; exact hE
    have h1 : ‖Complex.exp (Q + δ) - 1‖ ≤ eG * ((C + M) * ε ^ (K + 1)) := by
      have hinv : Complex.exp (I * ν) * Complex.exp (-I * ν) = 1 := by
        rw [← Complex.exp_add]; simp
      have e : Complex.exp (Q + δ) - 1 = Complex.exp (I * ν) * ((1 + x) - Complex.exp (-I * ν)) := by
        rw [hQδ, mul_sub, hinv]; ring
      rw [e, norm_mul]
      exact mul_le_mul hexpν hEe (norm_nonneg _) heG0
    have h2 : ‖Complex.exp (-δ) - 1‖ ≤ 2 * ‖δ‖ := by
      have := Complex.norm_exp_sub_one_le (x := -δ) (by rwa [norm_neg])
      rwa [norm_neg] at this
    have hexpQδ : ‖Complex.exp (Q + δ)‖ ≤ 1 + eG * (C + M) := by
      have e : Complex.exp (Q + δ) = (Complex.exp (Q + δ) - 1) + 1 := by ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, add_comm]
      refine add_le_add le_rfl (h1.trans ?_)
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hCM hεK1) heG0
    have hfin : ‖Complex.exp Q - 1‖ ≤ Cf * ε ^ (K + 1) := by
      have hm : Complex.exp (Q + δ) * Complex.exp (-δ) = Complex.exp Q := by
        rw [← Complex.exp_add]; ring_nf
      have e : Complex.exp Q - 1 =
          (Complex.exp (Q + δ) - 1) + Complex.exp (Q + δ) * (Complex.exp (-δ) - 1) := by
        linear_combination (-1 : ℂ) * hm
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have h3 : ‖Complex.exp (Q + δ)‖ * ‖Complex.exp (-δ) - 1‖ ≤ (1 + eG * (C + M)) * (2 * (ε ^ (K + 1) * c7)) :=
        mul_le_mul hexpQδ (h2.trans (by linarith)) (norm_nonneg _) (by positivity)
      calc _ ≤ eG * ((C + M) * ε ^ (K + 1)) + (1 + eG * (C + M)) * (2 * (ε ^ (K + 1) * c7)) := add_le_add h1 h3
        _ = Cf * ε ^ (K + 1) := by rw [hCf]; ring
    have hQe : Q = I * ∑ i ∈ Finset.range (K + 1), (-I * Lc p i + G (i + 1) p) * ((((N : ℝ)⁻¹) ^ i : ℝ) : ℂ) := by
      rw [hQ, hQ0, hν, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hε, one_div]
      push_cast
      linear_combination (Lc p i * ((N : ℂ))⁻¹ ^ i) * Complex.I_mul_I
    rw [hQe, hε, one_div] at hfin
    exact hfin
  obtain ⟨-, hz⟩ := phase_coeff_unique_complex (n := K) (fun i ↦ -I * Lc p i + G (i + 1) p) Cf N₀ key
  have hzj := hz j hj1 (by omega)
  exact (by linear_combination hzj : G (j + 1) p = I * Lc p j)

end RoundedClocksExt
