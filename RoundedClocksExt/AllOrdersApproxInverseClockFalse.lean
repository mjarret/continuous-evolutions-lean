/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersApproxInverseClock
public import RoundedClocksExt.AllOrdersApproxInverseEnds

/-!
# The unchanged rounded clock of the approximate inverse fails without flat ends (target H5, refutation)

`approx_inverse_clock_flat` proves that the unchanged rounded clock of `H^{(T)} = G − Σ_{n ≤ K} T^{-n} Ψₙ`
follows `U_G(T)` to `O(T^{-K})` when `G` is flat at both ends. Here the flatness cannot be dropped: for `d = 1` and
`G(s) = s²` the unchanged clock misses `U_G(T)` by a quantity of exact order `1/T`, so no bound `C/T²` holds.

The proof does not compute the bulk corrections. It compares the unchanged clock with the corrected product of
`approx_inverse_full` (same interior factors, sampled end cells), which does follow `U_G(T)` to `O(T^{-2})`. In
dimension one everything commutes, the interior factors cancel, and what is left is the end-cell phase. The
half-cell evolutions have phases `∫_0^{1/2} (t/T)² dt` and `∫_{T−1/2}^T (t/T)² dt`, summing to
`1/2 − 1/(4T) + 1/(12T²)`, whereas the unchanged half steps give `1/2 + O(T^{-2})` because `Ψ₁ = 0` for a scalar
target (`psiInv_one_eq`, `PhiOn_one_eq_zero_of_commute`).

* `psiInv_one_eq`: `Ψ₁ = Φ₁[G]` for every `G`.
* `sqTarget`, `sqEvol_isEvolution`: the target `s²` and its explicit evolution `exp(−i t³/(3T²))`.
* `approx_inverse_clock_not_flat`: the refutation.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff Nat
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.PaperProof

namespace RoundedClocksExt

section PsiOne

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **`Ψ₁ = Φ₁[G]`.** The first inverse correction is the first forward correction of the target. -/
theorem psiInv_one_eq (G : ℝ → 𝕄) (s : ℝ) : psiInv G 1 s = PhiOn (Icc 0 1) G 1 s := by
  have h1 := psiInv_succ G 0
  simp only [zero_add] at h1
  have hfam : ∀ c, invFam G (psiInv G) 0 c = G := fun c ↦ by funext t; simp [invFam]
  have hdef : (fun c ↦ invDefect G (psiInv G) 0 1 c s) = fun c ↦ c • PhiOn (Icc 0 1) G 1 s := by
    funext c; simp [invDefect, hfam, corrGen]
  have hD : derivWithin (fun c : ℝ ↦ c • PhiOn (Icc 0 1) G 1 s) (Icc 0 1) 0 = PhiOn (Icc 0 1) G 1 s := by
    have := ((hasDerivWithinAt_id (0 : ℝ) (Icc 0 1)).smul_const (PhiOn (Icc 0 1) G 1 s)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩)
    simpa using this
  rw [h1, psiStepInv, Nat.sub_self, hdef, iteratedDerivWithin_one, hD]
  simp

end PsiOne

section OneByOne

local notation "𝕄₁" => Matrix (Fin 1) (Fin 1) ℂ

theorem eq_diag₁ (M : 𝕄₁) : M = diagonal (fun _ ↦ M 0 0) := by
  ext i j; fin_cases i; fin_cases j; rfl

theorem norm₁ (M : 𝕄₁) : ‖M‖ = ‖M 0 0‖ := by
  conv_lhs => rw [eq_diag₁ M]
  rw [l2_opNorm_diagonal, pi_norm_const]

theorem mul₁ (A B : 𝕄₁) : (A * B) 0 0 = A 0 0 * B 0 0 := by
  simp [Matrix.mul_apply]

theorem commute₁ (A B : 𝕄₁) : Commute A B := by
  show A * B = B * A
  ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_comm]

theorem evol₁ (X : 𝕄₁) (u : ℝ) : evol X u 0 0 = Complex.exp (-I * (u * X 0 0)) := by
  have hd : u • (-I • X) = diagonal (fun _ ↦ -I * (u * X 0 0)) := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp only [smul_apply, diagonal_apply_eq, smul_eq_mul, Complex.real_smul]
    ring
  rw [evol, hd, Matrix.exp_diagonal, Pi.exp_def, diagonal_apply_eq, ← Complex.exp_eq_exp_ℂ]

theorem re₁ {M : 𝕄₁} (hM : M.IsHermitian) : M 0 0 = ((M 0 0).re : ℂ) := by
  have h := hM.apply 0 0
  exact (Complex.conj_eq_iff_re.mp h).symm

/-- The target `G(s) = s²` in dimension one. -/
noncomputable def sqTarget (s : ℝ) : 𝕄₁ := ((s ^ 2 : ℝ) : ℂ) • (1 : 𝕄₁)

theorem sqTarget_herm (s : ℝ) : (sqTarget s).IsHermitian := by
  rw [IsHermitian]
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [sqTarget]

theorem sqTarget_contDiff : ContDiffOn ℝ ∞ sqTarget (Icc 0 1) :=
  ((Complex.ofRealCLM.contDiff.comp (contDiff_id.pow 2)).smul contDiff_const).contDiffOn

theorem sqTarget_nonAliased (s : ℝ) : NonAliased (sqTarget_herm s) := by
  intro p q k hk he
  rw [Subsingleton.elim p q, sub_self] at he
  rcases mul_eq_zero.mp he.symm with h | h
  · linarith [pi_pos]
  · exact hk (by exact_mod_cast h)

theorem psiInv_sqTarget_one (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : psiInv sqTarget 1 s = 0 := by
  rw [psiInv_one_eq]
  refine PhiOn_one_eq_zero_of_commute (uniqueDiffOn_Icc zero_lt_one) sqTarget (fun s _ ↦ sqTarget_herm s)
    (w := 0) (by positivity) (fun s hs p q ↦ ?_) sqTarget_contDiff (fun _ _ _ _ ↦ commute₁ _ _) hs
  simp [Subsingleton.elim p q]

/-- The explicit evolution `exp(−i t³/(3T²))` of `t ↦ (t/T)²`. -/
noncomputable def sqEvol (T t : ℝ) : 𝕄₁ := Complex.exp (-I * ((t ^ 3 / (3 * T ^ 2) : ℝ) : ℂ)) • (1 : 𝕄₁)

theorem sqEvol_entry (T t t' : ℝ) : (sqEvol T t * star (sqEvol T t')) 0 0 =
    Complex.exp (-I * (((t ^ 3 - t' ^ 3) / (3 * T ^ 2) : ℝ) : ℂ)) := by
  simp only [sqEvol, Matrix.mul_apply, Fin.sum_univ_one, smul_apply, one_apply_eq, smul_eq_mul,
    star_smul, star_one, mul_one]
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

theorem sqEvol_isEvolution {T : ℝ} (hT : 0 < T) : IsEvolution (fun t ↦ sqTarget (t / T)) (sqEvol T) 0 T := by
  refine ⟨?_, ?_, ?_, ∅, countable_empty, fun t _ _ ↦ ?_⟩
  · unfold sqEvol; fun_prop
  · simp [sqEvol]
  · intro t _
    rw [(commute₁ _ _).eq]
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, sqEvol_entry]
    simp
  · have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / (3 * T ^ 2)) (((3 : ℕ) * t ^ (3 - 1)) / (3 * T ^ 2)) t :=
      (hasDerivAt_pow 3 t).div_const _
    have hf := ((h1.ofReal_comp).const_mul (-I)).cexp
    have := (hf.smul_const (1 : 𝕄₁)).hasDerivWithinAt (s := Icc 0 T)
    convert this using 1
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [sqTarget, sqEvol]
    try field_simp
    try ring

theorem norm_exp_negI (r : ℝ) : ‖Complex.exp (-I * (r : ℂ))‖ = 1 := by
  rw [show -I * (r : ℂ) = ((-r : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- Two unit-modulus quantities `α b` and `e b` both near `u`: then `α` is near `e`, hence near `β`. -/
theorem scalar_gap {α β b u e : ℂ} {ε ε' δ : ℝ} (hα : ‖α‖ = 1) (hu : ‖u‖ = 1)
    (h1 : ‖α * b - u‖ ≤ ε) (h2 : ‖e * b - u‖ ≤ ε') (h3 : ‖e - β‖ ≤ δ) (hε : ε ≤ 1 / 2) :
    ‖α - β‖ ≤ 2 * (ε + ε' + δ * (3 / 2)) := by
  have hab : ‖α * b‖ = ‖b‖ := by rw [norm_mul, hα, one_mul]
  have hb1 : 1 / 2 ≤ ‖b‖ := by
    have := norm_sub_norm_le u (α * b)
    rw [norm_sub_rev] at this
    linarith
  have hb2 : ‖b‖ ≤ 3 / 2 := by
    have := norm_sub_norm_le (α * b) u
    linarith
  have hδ : 0 ≤ δ := (norm_nonneg _).trans h3
  have hm : ‖α - β‖ * ‖b‖ ≤ ε + ε' + δ * (3 / 2) := by
    rw [← norm_mul]
    have e1 : (α - β) * b = (α * b - u) + (u - e * b) + (e - β) * b := by ring
    rw [e1]
    calc _ ≤ ‖α * b - u‖ + ‖u - e * b‖ + ‖(e - β) * b‖ := norm_add₃_le
      _ ≤ ε + ε' + δ * (3 / 2) := by
        rw [norm_sub_rev u, norm_mul]
        gcongr
  nlinarith [norm_nonneg (α - β)]

/-- The phase gap: `x/(3π) − |κ| x² ≤ |e^{iκx²} − e^{i(x/4 − x²/12)}|` for `0 ≤ x ≤ 1`. -/
theorem phase_gap (κ x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / (3 * π) - |κ| * x ^ 2 ≤
      ‖Complex.exp (I * ((κ * x ^ 2 : ℝ) : ℂ)) - Complex.exp (I * ((x / 4 - x ^ 2 / 12 : ℝ) : ℂ))‖ := by
  set θ : ℝ := x / 4 - x ^ 2 / 12 with hθ
  have hθ0 : x / 6 ≤ θ := by rw [hθ]; nlinarith
  have hθ1 : θ ≤ π / 2 := by rw [hθ]; nlinarith [pi_gt_three]
  have hsin : 2 / π * θ ≤ Real.sin θ := Real.mul_le_sin (by linarith) hθ1
  have him : Real.sin θ ≤ ‖Complex.exp (I * (θ : ℂ)) - 1‖ := by
    rw [show I * (θ : ℂ) = (θ : ℂ) * I from mul_comm _ _]
    have h := Complex.abs_im_le_norm (Complex.exp ((θ : ℂ) * I) - 1)
    rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero] at h
    exact (le_abs_self _).trans h
  have hup : ‖Complex.exp (I * ((κ * x ^ 2 : ℝ) : ℂ)) - 1‖ ≤ |κ| * x ^ 2 := by
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg x)]
  have htri := norm_sub_norm_le (Complex.exp (I * (θ : ℂ)) - 1) (Complex.exp (I * ((κ * x ^ 2 : ℝ) : ℂ)) - 1)
  rw [show Complex.exp (I * (θ : ℂ)) - 1 - (Complex.exp (I * ((κ * x ^ 2 : ℝ) : ℂ)) - 1) =
    -(Complex.exp (I * ((κ * x ^ 2 : ℝ) : ℂ)) - Complex.exp (I * (θ : ℂ))) by ring, norm_neg] at htri
  have hpi : x / (3 * π) ≤ 2 / π * θ := by
    rw [div_le_iff₀ (by positivity)]
    have : 2 / π * θ * (3 * π) = 6 * θ := by field_simp; ring
    rw [this]; linarith
  linarith

set_option maxHeartbeats 1000000 in
/-- **The unchanged rounded clock of the approximate inverse is not `O(T^{-2})` without flat ends.** For
`d = 1` and `G(s) = s²` (`C^∞`, Hermitian, non-aliased) there are no `T₀`, `C` such that for every integer
`T ≥ T₀` and every evolution `U` of `t ↦ G(t/T)` on `[0, T]`,
`‖e^{−iH^{(T)}(1)/2} · e^{−iH^{(T)}((T−1)/T)} ⋯ e^{−iH^{(T)}(1/T)} · e^{−iH^{(T)}(0)/2} − U(T)‖ ≤ C/T²`,
with `H^{(T)} = G − T^{-1} Ψ₁ − T^{-2} Ψ₂` (`K = 2`). -/
theorem approx_inverse_clock_not_flat :
    ¬ ∃ T₀ : ℕ, ∃ C : ℝ, ∀ T : ℕ, T₀ ≤ T → ∀ U : ℝ → 𝕄₁, IsEvolution (fun t ↦ sqTarget (t / T)) U 0 T →
      ‖evol (invFam sqTarget (psiInv sqTarget) 2 (1 / T) 1) (1 / 2) *
          orderedProd (T - 1)
            (fun j ↦ evol (invFam sqTarget (psiInv sqTarget) 2 (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) *
          evol (invFam sqTarget (psiInv sqTarget) 2 (1 / T) 0) (1 / 2) - U T‖ ≤ C / T ^ 2 := by
  rintro ⟨T₀, C, hC⟩
  have hGh : ∀ s ∈ Icc (0 : ℝ) 1, (sqTarget s).IsHermitian := fun s _ ↦ sqTarget_herm s
  obtain ⟨T₁, C₁, hC₁0, hC₁⟩ :=
    approx_inverse_full sqTarget_contDiff hGh (fun s _ ↦ sqTarget_nonAliased s) 2
  obtain ⟨C₂, hC₂0, hC₂⟩ := endCell_le sqTarget_contDiff hGh
  have hu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (sqTarget s)) :=
    fun s _ ↦ (isUnit_cellAvgL_iff_nonAliased _).mpr (sqTarget_nonAliased s)
  have hψh := psiInv_isHermitian sqTarget_contDiff hGh hu (n := 2) (by norm_num)
  set ψ0 : ℝ := (psiInv sqTarget 2 0 0 0).re with hψ0
  set ψ1 : ℝ := (psiInv sqTarget 2 1 0 0).re with hψ1
  set κ : ℝ := (ψ0 + ψ1) / 2 with hκ
  set A : ℝ := |κ| + 2 * |C| + 2 * C₁ + 6 * C₂ with hA
  obtain ⟨T, hT⟩ := exists_nat_ge (3 * π * A + 2 * |C| + 2 + T₀ + T₁)
  have hApos : 0 ≤ A := by positivity
  have hTR : (2 : ℝ) ≤ T := by nlinarith [pi_pos, abs_nonneg C]
  have hTpos : (0 : ℝ) < T := by linarith
  have hT₀ : T₀ ≤ T := by exact_mod_cast (show (T₀ : ℝ) ≤ T by nlinarith [pi_pos, abs_nonneg C])
  have hT₁ : T₁ ≤ T := by exact_mod_cast (show (T₁ : ℝ) ≤ T by nlinarith [pi_pos, abs_nonneg C])
  have hT2 : 2 ≤ T := by exact_mod_cast hTR
  set U := sqEvol (T : ℝ) with hUdef
  have hU := sqEvol_isEvolution hTpos
  have h1 := hC T hT₀ U hU
  have h2 := hC₁ T hT₁ U hU
  have hN : 1 ≤ T ^ 2 := Nat.one_le_pow _ _ (by omega)
  obtain ⟨h30, hE0⟩ := hC₂ T hT2 (T ^ 2) hN 0 le_rfl (by linarith) U hU
  obtain ⟨h31, hE1⟩ := hC₂ T hT2 (T ^ 2) hN ((T : ℝ) - 1 / 2) (by linarith) (by linarith) U hU
  rw [show (T : ℝ) - 1 / 2 + 1 / 2 = T by ring] at h31
  rw [zero_add] at h30
  -- pass to entries
  set B := orderedProd (T - 1)
    (fun j ↦ evol (invFam sqTarget (psiInv sqTarget) 2 (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) with hB
  set E0 := endCell sqTarget T (T ^ 2) 0
  set E1 := endCell sqTarget T (T ^ 2) ((T : ℝ) - 1 / 2)
  rw [norm₁, sub_apply, mul₁, mul₁] at h1 h2
  rw [norm₁, sub_apply] at h30 h31
  rw [norm₁] at hE0 hE1
  -- the end values of the family
  have hend : ∀ s ∈ Icc (0 : ℝ) 1, invFam sqTarget (psiInv sqTarget) 2 (1 / T) s 0 0 =
      ((s ^ 2 - (1 / (T : ℝ)) ^ 2 * (psiInv sqTarget 2 s 0 0).re : ℝ) : ℂ) := by
    intro s hs
    rw [invFam, show Finset.Icc 1 2 = {1, 2} by rfl, Finset.sum_pair (by norm_num), psiInv_sqTarget_one s hs]
    have hr := re₁ (hψh s hs)
    simp [sqTarget, ← hr]
  set x : ℝ := 1 / (T : ℝ) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one hTpos]; linarith
  set α := evol (invFam sqTarget (psiInv sqTarget) 2 (1 / T) 1) (1 / 2) 0 0 *
    evol (invFam sqTarget (psiInv sqTarget) 2 (1 / T) 0) (1 / 2) 0 0 with hαdef
  have hα : α = Complex.exp (-I * (1 / 2 : ℝ)) * Complex.exp (I * ((κ * x ^ 2 : ℝ) : ℂ)) := by
    rw [hαdef, evol₁, evol₁, hend 1 ⟨zero_le_one, le_rfl⟩, hend 0 ⟨le_rfl, zero_le_one⟩,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [hκ, hψ0, hψ1, hx]
    push_cast
    ring
  set w0 := (U (0 + 1 / 2) * star (U 0)) 0 0
  set w1 := (U T * star (U ((T : ℝ) - 1 / 2))) 0 0
  have hβ : w1 * w0 = Complex.exp (-I * (1 / 2 : ℝ)) * Complex.exp (I * ((x / 4 - x ^ 2 / 12 : ℝ) : ℂ)) := by
    simp only [w0, w1, hUdef, sqEvol_entry]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [hx]
    have hT0 : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp
    ring
  have hw0 : ‖w0‖ = 1 := by
    simp only [w0, hUdef, sqEvol_entry]
    exact norm_exp_negI _
  have hunit : ‖Complex.exp (-I * (1 / 2 : ℝ))‖ = 1 := by rw [Complex.norm_exp]; simp
  have hαn : ‖α‖ = 1 := by
    rw [hα, norm_mul, hunit, one_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I]
  have huT : ‖U T 0 0‖ = 1 := by
    simp only [hUdef, sqEvol, smul_apply, one_apply_eq, smul_eq_mul, mul_one]
    exact norm_exp_negI _
  -- the end cells are close to the half-cell evolutions
  have hδ : ‖E1 0 0 * E0 0 0 - w1 * w0‖ ≤ 2 * C₂ / ((T : ℝ) * ((T ^ 2 : ℕ) : ℝ)) := by
    have e1 : E1 0 0 * E0 0 0 - w1 * w0 = E1 0 0 * (E0 0 0 - w0) + (E1 0 0 - w1) * w0 := by ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hw0, mul_one, norm_sub_rev (E0 0 0), norm_sub_rev (E1 0 0)]
    have := mul_le_mul hE1 h30 (norm_nonneg _) zero_le_one
    rw [one_mul] at this
    rw [show w0 = (U (0 + 1 / 2) * star (U 0)) 0 0 from rfl, zero_add] at *
    rw [show 2 * C₂ / ((T : ℝ) * ((T ^ 2 : ℕ) : ℝ)) =
      C₂ / ((T : ℝ) * ((T ^ 2 : ℕ) : ℝ)) + C₂ / ((T : ℝ) * ((T ^ 2 : ℕ) : ℝ)) by ring]
    linarith
  have hCx : C / (T : ℝ) ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hCT : 2 * |C| + 2 ≤ (T : ℝ) := by nlinarith [pi_pos, abs_nonneg C]
    have hTT := mul_le_mul_of_nonneg_right hTR hTpos.le
    nlinarith [le_abs_self C, abs_nonneg C]
  have h1' : ‖α * B 0 0 - U T 0 0‖ ≤ C / (T : ℝ) ^ 2 := by
    convert h1 using 2; rw [hαdef]; ring
  have h2' : ‖(E1 0 0 * E0 0 0) * B 0 0 - U T 0 0‖ ≤ C₁ / (T : ℝ) ^ 2 := by
    convert h2 using 2; ring
  have hgap := scalar_gap hαn huT h1' h2' hδ hCx
  -- compare the two phases
  have hlow := phase_gap κ x hx0 hx1
  have hαβ : ‖α - w1 * w0‖ = ‖Complex.exp (I * ((κ * x ^ 2 : ℝ) : ℂ)) -
      Complex.exp (I * ((x / 4 - x ^ 2 / 12 : ℝ) : ℂ))‖ := by
    rw [hα, hβ, ← mul_sub, norm_mul, hunit, one_mul]
  rw [hαβ] at hgap
  have hT3 : 2 * C₂ / ((T : ℝ) * ((T ^ 2 : ℕ) : ℝ)) ≤ 2 * C₂ * x ^ 2 := by
    rw [hx]; push_cast
    rw [div_le_iff₀ (by positivity)]
    field_simp
    nlinarith
  have hCabs : C / (T : ℝ) ^ 2 ≤ |C| * x ^ 2 := by
    rw [hx, div_pow, one_pow, ← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_right (le_abs_self C) (by positivity)
  have hC₁x : C₁ / (T : ℝ) ^ 2 = C₁ * x ^ 2 := by rw [hx]; field_simp
  have hAx : A * x ^ 2 = |κ| * x ^ 2 + 2 * (|C| * x ^ 2) + 2 * (C₁ * x ^ 2) + 6 * (C₂ * x ^ 2) := by
    rw [hA]; ring
  have hfin : x / (3 * π) ≤ A * x ^ 2 := by
    rw [hAx]
    linarith
  have hxT : x * T = 1 := by rw [hx]; field_simp
  have : (1 : ℝ) ≤ 3 * π * A * x := by
    have h := mul_le_mul_of_nonneg_left hfin (show 0 ≤ 3 * π * (T : ℝ) by positivity)
    have e1 : 3 * π * (T : ℝ) * (x / (3 * π)) = 1 := by rw [← hxT]; field_simp
    have e2 : 3 * π * (T : ℝ) * (A * x ^ 2) = 3 * π * A * x := by
      rw [show 3 * π * (T : ℝ) * (A * x ^ 2) = 3 * π * A * x * (x * T) by ring, hxT, mul_one]
    linarith
  have : 3 * π * A * x < 1 := by
    have h3 : 3 * π * A < T := by nlinarith [pi_pos, abs_nonneg C]
    calc 3 * π * A * x < T * x := by
          rcases eq_or_lt_of_le (show 0 ≤ 3 * π * A by positivity) with h0 | h0
          · rw [← h0]; simp; positivity
          · exact mul_lt_mul_of_pos_right h3 (by positivity)
      _ = 1 := by rw [mul_comm]; exact hxT
  linarith

end OneByOne

end RoundedClocksExt
