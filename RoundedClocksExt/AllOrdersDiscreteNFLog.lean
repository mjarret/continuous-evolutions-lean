/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersEulerMaclaurin
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Target G3: the logarithm of the truncated phases, with explicit coefficients

The truncated phase of the discrete normal form at one step is `δ = 1 + z`, `z = Σ_{l=1}^K ε^l a_l` with
`a_l = (D_l)_pp`. Its logarithm has the explicit expansion

  `log δ = Σ_{m ≤ K} ε^m ℓ_m + O(ε^{K+1})`,
  `ℓ_m = Σ_{j ≥ 1} ((-1)^{j+1}/j) Σ_{l_1+⋯+l_j = m, 1 ≤ l_i ≤ K} a_{l_1} ⋯ a_{l_j}`

(compositions of `m`; for `m ≤ K` the bound `l_i ≤ K` is vacuous). The unit-modulus normalization of `δ` is
`e^{i Im log δ}`, and positive real rescalings do not change it, so the column rescaling in `dnf_clock_uniform`
drops out of the phases.

* `logIdx`, `logDeg`, `logTerm`, `logCoef`: the index set (pairs `(j, (l_1,…,l_j))`), the order `Σ l_i`, the term,
  and the coefficient `ℓ_m`;
* `logTaylor_expand`: the Taylor polynomial of `log(1+z)` of degree `K` is `Σ_x ε^{deg x} t_x`;
* `norm_log_sub_logCoef_le`: `‖log(1+z) − Σ_{m≤K} ε^m ℓ_m‖ ≤ ε^{K+1}(2(Σ‖a_l‖)^{K+1} + Σ_x ‖t_x‖)`;
* `unitPhase_eq_exp_im_log`, `unitPhase_mul_ofReal`: `δ/|δ| = e^{i Im log δ}`, invariance under `δ ↦ rδ`, `r > 0`;
* `norm_prod_sub_prod_le_of_norm_le_one`: telescoping for products of numbers of modulus `≤ 1`.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators
open Complex Set

noncomputable section

namespace RoundedClocksExt

/-- Index set for the expansion of `log(1+z)` to order `K`: a number `j ≤ K` of factors and parts `l_i ∈ [1,K]`. -/
def logIdx (K : ℕ) : Finset (Σ j : ℕ, Fin j → ℕ) :=
  (Finset.range (K + 1)).sigma fun j ↦ Fintype.piFinset fun _ : Fin j ↦ Finset.Ico 1 (K + 1)

/-- The order `l_1 + ⋯ + l_j` of an index. -/
def logDeg (x : Σ j : ℕ, Fin j → ℕ) : ℕ := ∑ i, x.2 i

/-- The term `((-1)^{j+1}/j) a_{l_1} ⋯ a_{l_j}`. -/
def logTerm (a : ℕ → ℂ) (x : Σ j : ℕ, Fin j → ℕ) : ℂ := (-1) ^ (x.1 + 1) / x.1 * ∏ i, a (x.2 i)

/-- **The explicit coefficient** `ℓ_m = Σ_j ((-1)^{j+1}/j) Σ_{l_1+⋯+l_j = m} a_{l_1}⋯a_{l_j}`. -/
def logCoef (a : ℕ → ℂ) (K m : ℕ) : ℂ := ∑ x ∈ logIdx K with logDeg x = m, logTerm a x

theorem logTaylor_expand (a : ℕ → ℂ) (K : ℕ) (ε : ℝ) :
    logTaylor (K + 1) (∑ l ∈ Finset.Ico 1 (K + 1), (ε : ℂ) ^ l * a l) =
      ∑ x ∈ logIdx K, (ε : ℂ) ^ logDeg x * logTerm a x := by
  unfold logTaylor logIdx
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_pow', mul_div_right_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  simp only [logDeg, logTerm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

theorem sum_pow_logDeg_low (a : ℕ → ℂ) (K : ℕ) (ε : ℝ) :
    ∑ x ∈ logIdx K with logDeg x ≤ K, (ε : ℂ) ^ logDeg x * logTerm a x =
      ∑ m ∈ Finset.range (K + 1), (ε : ℂ) ^ m * logCoef a K m := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := (logIdx K).filter fun x ↦ logDeg x ≤ K)
    (t := Finset.range (K + 1)) (g := logDeg)]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [logCoef, Finset.mul_sum, Finset.filter_filter]
    have hm' : m ≤ K := by simpa [Nat.lt_succ_iff] using hm
    refine Finset.sum_congr ?_ fun x hx ↦ ?_
    · ext x; simp only [Finset.mem_filter]; constructor
      · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨h1, h3 ▸ hm', h3⟩
    · rw [(Finset.mem_filter.mp hx).2]
  · intro x hx
    simp only [Finset.mem_filter] at hx
    simp [hx.2]

theorem norm_sum_pow_logDeg_high_le (a : ℕ → ℂ) (K : ℕ) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ‖∑ x ∈ logIdx K with ¬ logDeg x ≤ K, (ε : ℂ) ^ logDeg x * logTerm a x‖ ≤
      ε ^ (K + 1) * ∑ x ∈ logIdx K, ‖logTerm a x‖ := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun x hx ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ ↦ by positivity)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h0]
  have hx' : K + 1 ≤ logDeg x := by simp only [Finset.mem_filter] at hx; omega
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h0 h1 hx') (norm_nonneg _)

/-- **The logarithm of a truncated phase, to order `K`, with explicit coefficients.** -/
theorem norm_log_sub_logCoef_le (a : ℕ → ℂ) (K : ℕ) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (hz : ε * ∑ l ∈ Finset.Ico 1 (K + 1), ‖a l‖ ≤ 1 / 2) :
    ‖log (1 + ∑ l ∈ Finset.Ico 1 (K + 1), (ε : ℂ) ^ l * a l) -
        ∑ m ∈ Finset.range (K + 1), (ε : ℂ) ^ m * logCoef a K m‖ ≤
      ε ^ (K + 1) * (2 * (∑ l ∈ Finset.Ico 1 (K + 1), ‖a l‖) ^ (K + 1) + ∑ x ∈ logIdx K, ‖logTerm a x‖) := by
  set z := ∑ l ∈ Finset.Ico 1 (K + 1), (ε : ℂ) ^ l * a l
  set S := ∑ l ∈ Finset.Ico 1 (K + 1), ‖a l‖
  have hzS : ‖z‖ ≤ ε * S := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h0]
    have : 1 ≤ l := (Finset.mem_Ico.mp hl).1
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_of_le_one h0 h1 this).trans (by rw [pow_one]))
      (norm_nonneg _)
  have hz2 : ‖z‖ ≤ 1 / 2 := hzS.trans hz
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hT := norm_log_sub_logTaylor_le K (z := z) (by linarith)
  have hT' : ‖log (1 + z) - logTaylor (K + 1) z‖ ≤ ε ^ (K + 1) * (2 * S ^ (K + 1)) := by
    refine hT.trans ?_
    have hinv : (1 - ‖z‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hK : (1 : ℝ) ≤ K + 1 := by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
    calc ‖z‖ ^ (K + 1) * (1 - ‖z‖)⁻¹ / (K + 1) ≤ ‖z‖ ^ (K + 1) * (1 - ‖z‖)⁻¹ :=
          div_le_self (mul_nonneg (pow_nonneg (norm_nonneg z) _) (inv_nonneg.mpr (by linarith))) hK
      _ ≤ (ε * S) ^ (K + 1) * 2 :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hzS _) hinv (by have := norm_nonneg z; linarith [inv_nonneg.mpr (show (0:ℝ) ≤ 1 - ‖z‖ by linarith)]) (by positivity)
      _ = ε ^ (K + 1) * (2 * S ^ (K + 1)) := by ring
  have hsplit : logTaylor (K + 1) z = ∑ m ∈ Finset.range (K + 1), (ε : ℂ) ^ m * logCoef a K m +
      ∑ x ∈ logIdx K with ¬ logDeg x ≤ K, (ε : ℂ) ^ logDeg x * logTerm a x := by
    rw [logTaylor_expand, ← Finset.sum_filter_add_sum_filter_not (logIdx K) (fun x ↦ logDeg x ≤ K),
      sum_pow_logDeg_low]
  have hH := norm_sum_pow_logDeg_high_le a K h0 h1
  calc _ = ‖(log (1 + z) - logTaylor (K + 1) z) +
        ∑ x ∈ logIdx K with ¬ logDeg x ≤ K, (ε : ℂ) ^ logDeg x * logTerm a x‖ := by
          rw [hsplit]; congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (by rw [mul_add]; exact add_le_add hT' hH)

/-- The unit-modulus normalization of a nonzero number is `e^{i Im log δ}`. -/
theorem unitPhase_eq_exp_im_log {δ : ℂ} (hδ : δ ≠ 0) : unitPhase δ = exp (I * ((log δ).im : ℂ)) := by
  have hn : (‖δ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hδ
  rw [unitPhase, if_neg hδ, log_im, div_eq_iff hn, mul_comm I, mul_comm]
  exact (norm_mul_exp_arg_mul_I δ).symm

/-- Positive real rescalings do not change the unit-modulus normalization. -/
theorem unitPhase_mul_ofReal (δ : ℂ) {r : ℝ} (hr : 0 < r) : unitPhase (δ * r) = unitPhase δ := by
  by_cases hδ : δ = 0
  · simp [hδ]
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hδr : δ * r ≠ 0 := mul_ne_zero hδ hr'
  rw [unitPhase, if_neg hδr, unitPhase, if_neg hδ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  push_cast
  field_simp

/-- `|e^{ix} − e^{iy}| ≤ |x − y|`. -/
theorem norm_exp_I_sub_exp_I_le (x y : ℝ) : ‖exp (I * x) - exp (I * y)‖ ≤ |x - y| := by
  have : exp (I * x) - exp (I * y) = exp (I * y) * (exp (I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add]; push_cast; ring_nf
  rw [this, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (le_of_eq (Real.norm_eq_abs _))

/-- Telescoping for products of numbers of modulus at most one. -/
theorem norm_prod_sub_prod_le_of_norm_le_one (u v : ℕ → ℂ) (hu : ∀ k, ‖u k‖ ≤ 1) (hv : ∀ k, ‖v k‖ ≤ 1) (N : ℕ) :
    ‖∏ k ∈ Finset.range N, u k - ∏ k ∈ Finset.range N, v k‖ ≤ ∑ k ∈ Finset.range N, ‖u k - v k‖ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ]
    have hP : ‖∏ k ∈ Finset.range N, u k‖ ≤ 1 := by
      rw [norm_prod]; exact Finset.prod_le_one (fun _ _ ↦ norm_nonneg _) fun k _ ↦ hu k
    have e : (∏ k ∈ Finset.range N, u k) * u N - (∏ k ∈ Finset.range N, v k) * v N =
        (∏ k ∈ Finset.range N, u k) * (u N - v N) +
          (∏ k ∈ Finset.range N, u k - ∏ k ∈ Finset.range N, v k) * v N := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 := mul_le_mul_of_nonneg_right hP (norm_nonneg (u N - v N))
    have h2 := mul_le_mul ih (hv N) (norm_nonneg _) (by positivity)
    linarith


section Clock

open scoped Matrix.Norms.L2Operator
open Matrix

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem dnfPhase_entry_eq (lam : Fin d → ℝ → ℝ) (A : ℝ → 𝕄) (K : ℕ) (ε s : ℝ) (p : Fin d) :
    dnfPhase lam A K ε s p p =
      1 + ∑ l ∈ Finset.Ico 1 (K + 1), (ε : ℂ) ^ l * dnfD lam (dnfOverlap A) l s p p := by
  rw [dnfPhase, Matrix.sum_apply, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos K)]
  congr 1
  · simp [dnfD_zero]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.smul_apply, Complex.real_smul, Complex.ofReal_pow]

/-- **Uniform log expansion of the truncated phases.** Under the hypotheses of `dnf_clock_uniform` (without
non-aliasing or unitarity of the frame), for all large `N` and every grid point `k/N ∈ [0,1]` and every `p`, the unit-modulus normalization
of the order-`K` phase is `e^{i Im Σ_{m ≤ K} N^{-m} ℓ_{m,p}(k/N)}` up to `C N^{−(K+1)}`, where `ℓ_{m,p}(s)` is the
explicit coefficient `logCoef` of the numbers `a_l = (D_l(s))_pp`. -/
theorem dnf_unitPhase_log_uniform (lam : Fin d → ℝ → ℝ) (hlam : ∀ p, Continuous (lam p)) {A : ℝ → 𝕄} {K : ℕ}
    (hA : ContDiff ℝ (K + 1) A)
    (hY : ∀ k ∈ Finset.range (K + 1), ContDiff ℝ (K + 1) (dnfY lam (dnfOverlap A) k)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : Fin d,
      ‖unitPhase (dnfPhase lam A K (1 / N) s p p) -
          exp (I * ((∑ m ∈ Finset.range (K + 1),
            ((1 / N : ℝ) : ℂ) ^ m * logCoef (fun l ↦ dnfD lam (dnfOverlap A) l s p p) K m).im : ℂ))‖ ≤
        C * (1 / N : ℝ) ^ (K + 1) := by
  have hD := continuous_dnfD hlam hA hY
  set a : Fin d → ℝ → ℕ → ℂ := fun p s l ↦ dnfD lam (dnfOverlap A) l s p p
  have ha : ∀ p, ∀ l ∈ Finset.Ico 1 (K + 1), Continuous fun s ↦ a p s l := fun p l hl ↦
    ((hD l (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hl).2)).matrix_elem p p)
  have haK : ∀ p, ∀ l ≤ K, Continuous fun s ↦ a p s l := fun p l hl ↦ (hD l hl).matrix_elem p p
  have hcS : Continuous fun s ↦ ∑ p, ∑ l ∈ Finset.Ico 1 (K + 1), ‖a p s l‖ :=
    continuous_finset_sum _ fun p _ ↦ continuous_finset_sum _ fun l hl ↦ (ha p l hl).norm
  have hcT : Continuous fun s ↦ ∑ p, ∑ x ∈ logIdx K, ‖logTerm (a p s) x‖ := by
    refine continuous_finset_sum _ fun p _ ↦ continuous_finset_sum _ fun x hx ↦ ?_
    refine (continuous_const.mul (continuous_finset_prod _ fun i _ ↦ ?_)).norm
    have hx' := (Finset.mem_sigma.mp hx).2
    have hi : x.2 i ∈ Finset.Ico 1 (K + 1) := Fintype.mem_piFinset.mp hx' i
    exact haK p _ (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcS.continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcT.continuousOn (s := Icc (0 : ℝ) 1))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨2 * M ^ (K + 1) + L, by positivity, ⌈2 * M⌉₊ + 1, Nat.succ_pos _, fun N hN s hs p ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN2M : 2 * M ≤ N := by
    have := Nat.le_ceil (2 * M)
    have : ((⌈2 * M⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
    push_cast at this; linarith
  set ε : ℝ := 1 / N with hε
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 := by rw [hε, div_le_one hNpos]; exact_mod_cast (show 1 ≤ N by omega)
  have hSs : ∑ l ∈ Finset.Ico 1 (K + 1), ‖a p s l‖ ≤ M := by
    have h := hM s hs
    rw [Real.norm_of_nonneg (by positivity)] at h
    refine le_trans ?_ h
    exact Finset.single_le_sum (f := fun p ↦ ∑ l ∈ Finset.Ico 1 (K + 1), ‖a p s l‖)
      (fun _ _ ↦ by positivity) (Finset.mem_univ p)
  have hTs : ∑ x ∈ logIdx K, ‖logTerm (a p s) x‖ ≤ L := by
    have h := hL s hs
    rw [Real.norm_of_nonneg (by positivity)] at h
    refine le_trans ?_ h
    exact Finset.single_le_sum (f := fun p ↦ ∑ x ∈ logIdx K, ‖logTerm (a p s) x‖)
      (fun _ _ ↦ by positivity) (Finset.mem_univ p)
  have hz : ε * ∑ l ∈ Finset.Ico 1 (K + 1), ‖a p s l‖ ≤ 1 / 2 := by
    calc ε * _ ≤ ε * M := mul_le_mul_of_nonneg_left hSs hε0
      _ ≤ 1 / 2 := by rw [hε, div_mul_eq_mul_div, one_mul, div_le_iff₀ hNpos]; linarith
  have hlog := norm_log_sub_logCoef_le (a p s) K hε0 hε1 hz
  set z := ∑ l ∈ Finset.Ico 1 (K + 1), (ε : ℂ) ^ l * a p s l with hzdef
  have hzn : ‖z‖ ≤ 1 / 2 := by
    refine (norm_sum_le _ _).trans ((le_trans ?_ hz))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε0]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_of_le_one hε0 hε1 (Finset.mem_Ico.mp hl).1).trans
      (by rw [pow_one])) (norm_nonneg _)
  have hδ : (1 : ℂ) + z ≠ 0 := by
    intro h
    have : z = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at hzn; norm_num at hzn
  have hP : dnfPhase lam A K ε s p p = 1 + z := dnfPhase_entry_eq lam A K ε s p
  rw [hP, unitPhase_eq_exp_im_log hδ]
  refine (norm_exp_I_sub_exp_I_le _ _).trans ?_
  rw [← Complex.sub_im]
  refine (Complex.abs_im_le_norm _).trans (hlog.trans ?_)
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (add_le_add ?_ hTs) (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hSs _) (by norm_num)

/-- **The clock follows the truncated discrete normal form with explicit logarithmic phases.** Hypotheses of
`dnf_clock_uniform`. For all large `N`,
`‖V_N A(0) B̃_0 − A(1) B̃_N diag(∏_{k<N} e^{−iλ_p(k/N)} e^{i Im Σ_{m≤K} N^{−m} ℓ_{m,p}(k/N)})‖ ≤ C N^{−K}`,
with `ℓ_{m,p}(s) = logCoef ((D_l(s))_pp)_l K m` the explicit composition sums. The column rescaling of
`dnf_clock_uniform` has dropped out of the phases. -/
theorem dnf_clock_log (lam : Fin d → ℝ → ℝ) (hlam : ∀ p, Continuous (lam p)) {A : ℝ → 𝕄} {K : ℕ}
    (hAu : ∀ s, (A s)ᴴ * A s = 1) (hA : ContDiff ℝ (K + 1) A)
    (hY : ∀ k ∈ Finset.range (K + 1), ContDiff ℝ (K + 1) (dnfY lam (dnfOverlap A) k))
    (hNA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ‖stepProd (fun k ↦ A ((k : ℝ) / N) * diagonal (fun p ↦ Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ))) *
            (A ((k : ℝ) / N))ᴴ) N *
          (A 0 * colNormalize (dnfGauge lam A K (1 / N) 0)) -
        A 1 * colNormalize (dnfGauge lam A K (1 / N) 1) *
          diagonal (fun p ↦ ∏ k ∈ Finset.range N,
            (Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ)) *
              exp (I * ((∑ m ∈ Finset.range (K + 1), ((1 / N : ℝ) : ℂ) ^ m *
                logCoef (fun l ↦ dnfD lam (dnfOverlap A) l ((k : ℝ) / N) p p) K m).im : ℂ))))‖ ≤
        C / (N : ℝ) ^ K := by
  obtain ⟨C1, N1, h1⟩ := dnf_clock_uniform lam hlam hAu hA hY hNA
  obtain ⟨C2, hC2, N2, -, h2⟩ := dnf_unitPhase_log_uniform lam hlam hA hY
  obtain ⟨M, hM⟩ := dnfGauge_sub_one_le hY
  refine ⟨8 * C1 + 3 * C2, max (max N1 N2) (⌈2 * M⌉₊ + 1), fun N hN ↦ ?_⟩
  have hN1 : N1 ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
  have hN2 : N2 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN)
  have hN3 : ⌈2 * M⌉₊ + 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN2M : 2 * M ≤ N := by
    have := Nat.le_ceil (2 * M)
    have : ((⌈2 * M⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN3
    push_cast at this; linarith
  set ε : ℝ := 1 / N with hε
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 := by rw [hε, div_le_one hNpos]; exact_mod_cast (show 1 ≤ N by omega)
  have hpt : ∀ k ≤ N, ((k : ℝ) / N) ∈ Icc (0 : ℝ) 1 := fun k hk ↦
    ⟨by positivity, by rw [div_le_one hNpos]; exact_mod_cast hk⟩
  have hB : ∀ s ∈ Icc (0 : ℝ) 1, ‖dnfGauge lam A K ε s - 1‖ ≤ 1 / 2 := by
    intro s hs
    refine (hM s hs ε hε0 hε1).trans ?_
    rw [hε, div_mul_eq_mul_div, one_mul, div_le_iff₀ hNpos]; linarith
  set e : ℕ → Fin d → ℂ := fun k p ↦ Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ))
  set u : Fin d → ℂ := fun p ↦ ∏ k ∈ Finset.range N, (e k p *
      unitPhase (dnfPhase lam A K ε ((k : ℝ) / N) p p *
        colNorm (dnfGauge lam A K ε (((k + 1 : ℕ) : ℝ) / N)) p /
        colNorm (dnfGauge lam A K ε ((k : ℝ) / N)) p))
  set v : Fin d → ℂ := fun p ↦ ∏ k ∈ Finset.range N, (e k p *
      exp (I * ((∑ m ∈ Finset.range (K + 1), ((ε : ℝ) : ℂ) ^ m *
        logCoef (fun l ↦ dnfD lam (dnfOverlap A) l ((k : ℝ) / N) p p) K m).im : ℂ)))
  have he : ∀ k p, ‖e k p‖ = 1 := by
    intro k p; simp only [e]; rw [Complex.norm_exp]; simp
  have hcn : ∀ k ≤ N, ∀ p, 0 < (vnorm (dnfGauge lam A K ε ((k : ℝ) / N) *ᵥ Pi.single p 1)) := by
    intro k hk p
    have hne := colNorm_ne_zero (hB _ (hpt k hk)) p
    have h0 : 0 ≤ vnorm (dnfGauge lam A K ε ((k : ℝ) / N) *ᵥ Pi.single p 1) := norm_nonneg _
    rcases h0.lt_or_eq with h | h
    · exact h
    · exact absurd (by rw [colNorm, ← h]; simp) hne
  have huv : ∀ p, ‖u p - v p‖ ≤ C2 / (N : ℝ) ^ K := by
    intro p
    refine (norm_prod_sub_prod_le_of_norm_le_one _ _ (fun k ↦ ?_) (fun k ↦ ?_) N).trans ?_
    · rw [norm_mul, he, norm_unitPhase, one_mul]
    · rw [norm_mul, he, one_mul, Complex.norm_exp_I_mul_ofReal]
    calc ∑ k ∈ Finset.range N, ‖e k p * unitPhase (dnfPhase lam A K ε ((k : ℝ) / N) p p *
            colNorm (dnfGauge lam A K ε (((k + 1 : ℕ) : ℝ) / N)) p /
            colNorm (dnfGauge lam A K ε ((k : ℝ) / N)) p) -
          e k p * exp (I * ((∑ m ∈ Finset.range (K + 1), ((ε : ℝ) : ℂ) ^ m *
            logCoef (fun l ↦ dnfD lam (dnfOverlap A) l ((k : ℝ) / N) p p) K m).im : ℂ))‖
        ≤ ∑ k ∈ Finset.range N, C2 * ε ^ (K + 1) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk' : k < N := Finset.mem_range.mp hk
          have hr : colNorm (dnfGauge lam A K ε (((k + 1 : ℕ) : ℝ) / N)) p /
              colNorm (dnfGauge lam A K ε ((k : ℝ) / N)) p =
              ((vnorm (dnfGauge lam A K ε (((k + 1 : ℕ) : ℝ) / N) *ᵥ Pi.single p 1) /
                vnorm (dnfGauge lam A K ε ((k : ℝ) / N) *ᵥ Pi.single p 1) : ℝ) : ℂ) := by
            simp [colNorm]
          rw [← mul_sub, norm_mul, he, one_mul, mul_div_assoc, hr,
            unitPhase_mul_ofReal _ (div_pos (hcn (k + 1) hk' p) (hcn k hk'.le p))]
          exact h2 N hN2 _ (hpt k hk'.le) p
      _ = C2 / (N : ℝ) ^ K := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hε, _root_.one_div_pow, pow_succ]
          field_simp
  have h1' := h1 N hN1
  have hA1 : ‖A 1‖ ≤ 1 := norm_le_one_of_unitary (mul_eq_one_comm.mp (hAu 1))
  have hB1 : ‖colNormalize (dnfGauge lam A K ε 1)‖ ≤ 3 := norm_colNormalize_le (hB 1 ⟨zero_le_one, le_rfl⟩)
  have hdiag : ‖diagonal u - diagonal v‖ ≤ C2 / (N : ℝ) ^ K := by
    rw [Matrix.diagonal_sub]
    exact norm_diagonal_le _ (by positivity) fun p ↦ huv p
  set X := stepProd (fun k ↦ A ((k : ℝ) / N) * diagonal (fun p ↦ Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ))) *
    (A ((k : ℝ) / N))ᴴ) N * (A 0 * colNormalize (dnfGauge lam A K ε 0))
  set Y := A 1 * colNormalize (dnfGauge lam A K ε 1)
  have hsplit : X - Y * diagonal v = (X - Y * diagonal u) + Y * (diagonal u - diagonal v) := by
    rw [Matrix.mul_sub]; abel
  change ‖X - Y * diagonal v‖ ≤ _
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have hY' : ‖Y * (diagonal u - diagonal v)‖ ≤ 3 * (C2 / (N : ℝ) ^ K) := by
    refine (norm_mul_le _ _).trans ?_
    refine mul_le_mul ((norm_mul_le _ _).trans ?_) hdiag (norm_nonneg _) (by norm_num)
    nlinarith [norm_nonneg (A 1), norm_nonneg (colNormalize (dnfGauge lam A K ε 1))]
  have h1'' : ‖X - Y * diagonal u‖ ≤ 8 * C1 / (N : ℝ) ^ K := h1'
  calc _ ≤ 8 * C1 / (N : ℝ) ^ K + 3 * (C2 / (N : ℝ) ^ K) := add_le_add h1'' hY'
    _ = (8 * C1 + 3 * C2) / (N : ℝ) ^ K := by ring

end Clock

end RoundedClocksExt
