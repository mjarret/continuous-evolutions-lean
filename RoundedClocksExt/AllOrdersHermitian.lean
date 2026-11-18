/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersCell

/-!
# All orders: Hermiticity of the corrections

`analysis/higher-order/allorders.tex`, Lemma `solv`, second half: the corrections `Φₙ` are Hermitian.

The argument is formal unitarity. For a Hermitian generator the interaction-picture propagator is
unitary, so its Dyson coefficients satisfy `Σ_{a+b=q} U_a† U_b = 0` for `q ≥ 1` (`dysonW_eq_zero`;
proved by differentiating in the local time). Once the cell coefficients of lower order vanish, this
reads `c_q + c_q† = 0` (`cellCoeff_add_star`), so `cₙ|_{Φₙ=0}` is anti-Hermitian, and
`Φₙ = -i κ̂(ad_H) cₙ|_{Φₙ=0}` is Hermitian because `S(ad_H)`, hence `κ̂(ad_H)`, commutes with the
adjoint (`cellAvgInv_star`). Hermiticity of the generators `uₘ` uses that the derivatives of a
Hermitian-valued function are Hermitian (`isHermitian_iteratedDeriv`, no regularity needed).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## The adjoint of the frozen evolution and of the cell average -/

theorem star_evol {H : 𝕄} (hH : H.IsHermitian) (u : ℝ) : star (evol H u) = evol H (-u) := by
  have h1 := star_evol_mul_self hH u
  have h2 : evol H u * evol H (-u) = 1 := by rw [← evol_add, add_neg_cancel, evol_zero]
  calc star (evol H u) = star (evol H u) * (evol H u * evol H (-u)) := by rw [h2, mul_one]
    _ = evol H (-u) := by rw [← mul_assoc, h1, one_mul]

theorem conjH_star {H : 𝕄} (hH : H.IsHermitian) (Y : 𝕄) (τ : ℝ) :
    conjH H (star Y) τ = star (conjH H Y τ) := by
  rw [conjH, conjH, StarMul.star_mul, StarMul.star_mul, star_evol hH, star_evol hH, neg_neg,
    mul_assoc]

theorem conjH_isHermitian {H X : 𝕄} (hH : H.IsHermitian) (hX : X.IsHermitian) (τ : ℝ) :
    (conjH H X τ).IsHermitian := by
  have : conjH H X τ = evol H (-τ) * X * (evol H (-τ))ᴴ := by
    rw [conjH, ← Matrix.star_eq_conjTranspose, star_evol hH, neg_neg]
  rw [this]
  exact Matrix.isHermitian_mul_mul_conjTranspose _ hX

theorem cellAvg_star {H : 𝕄} (hH : H.IsHermitian) (Y : 𝕄) :
    cellAvg H (star Y) = star (cellAvg H Y) := by
  have hint : IntervalIntegrable (conjH H Y) volume (-1 / 2 : ℝ) (1 / 2 : ℝ) :=
    (continuous_conjH H Y).intervalIntegrable _ _
  have h := ((starL' ℝ : 𝕄 ≃L[ℝ] 𝕄) : 𝕄 →L[ℝ] 𝕄).intervalIntegral_comp_comm hint
  have hs : ∀ X : 𝕄, ((starL' ℝ : 𝕄 ≃L[ℝ] 𝕄) : 𝕄 →L[ℝ] 𝕄) X = star X := fun X ↦ rfl
  simp only [hs] at h
  rw [cellAvg, cellAvg, ← h]
  exact intervalIntegral.integral_congr fun τ _ ↦ conjH_star hH Y τ

theorem cellAvgInv_star {H : 𝕄} (hunit : IsUnit (cellAvgL H)) (hH : H.IsHermitian) (Y : 𝕄) :
    cellAvgInv H (star Y) = star (cellAvgInv H Y) := by
  have h : cellAvgL H (star (cellAvgInv H Y)) = star Y := by
    rw [cellAvgL_apply, cellAvg_star hH, ← cellAvgL_apply, cellAvgL_cellAvgInv hunit]
  rw [← h, cellAvgInv_cellAvgL hunit]

/-! ## Derivatives of Hermitian-valued functions -/

theorem iteratedDeriv_star (f : ℝ → 𝕄) (n : ℕ) :
    iteratedDeriv n (fun x ↦ star (f x)) = fun x ↦ star (iteratedDeriv n f x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iteratedDeriv_succ, ih, deriv.star', iteratedDeriv_succ]

theorem isHermitian_iteratedDeriv {f : ℝ → 𝕄} (hf : ∀ x, (f x).IsHermitian) (n : ℕ) (x : ℝ) :
    (iteratedDeriv n f x).IsHermitian := by
  have hsf : (fun x ↦ star (f x)) = f := funext fun x ↦ (hf x).eq
  have h := congrFun (iteratedDeriv_star f n) x
  rw [hsf] at h
  exact h.symm

theorem isHermitian_real_smul (x : ℝ) {A : 𝕄} (hA : A.IsHermitian) : ((x : ℂ) • A).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, hA.eq, Complex.star_def, Complex.conj_ofReal]

theorem vCoeff_isHermitian {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} (hH : ∀ x, (H x).IsHermitian)
    (hΦ : ∀ l x, (Φ l x).IsHermitian) (m : ℕ) (s τ : ℝ) : (vCoeff H Φ m s τ).IsHermitian := by
  unfold vCoeff
  refine (isHermitian_real_smul _ (isHermitian_iteratedDeriv hH m s)).add ?_
  refine Finset.sum_induction _ (fun A : 𝕄 ↦ A.IsHermitian) (fun A B hA hB ↦ hA.add hB)
    Matrix.isHermitian_zero fun l _ ↦ ?_
  exact isHermitian_real_smul _ (isHermitian_iteratedDeriv (hΦ l) (m - l) s)

theorem uCoeff_isHermitian {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} (hH : ∀ x, (H x).IsHermitian)
    (hΦ : ∀ l x, (Φ l x).IsHermitian) (m : ℕ) (s τ : ℝ) : (uCoeff H Φ m s τ).IsHermitian :=
  conjH_isHermitian (hH s) (vCoeff_isHermitian hH hΦ m s τ) τ

/-! ## Derivatives of the Dyson coefficients in the local time -/

/-- `U_q'(τ) = -i Σ_{m=0}^{q-1} u_{m+1}(τ) U_{q-1-m}(τ)` (zero for `q = 0`). -/
def dysonDeriv (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (s : ℝ) (q : ℕ) (τ : ℝ) : 𝕄 :=
  (-I) • ∑ m ∈ Finset.range q, uCoeff H Φ (m + 1) s τ * dyson H Φ s (q - 1 - m) τ

theorem hasDerivAt_dyson_succ (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (s : ℝ) (q : ℕ) (τ : ℝ) :
    HasDerivAt (dyson H Φ s (q + 1))
      ((-I) • ∑ m ∈ Finset.range (q + 1), uCoeff H Φ (m + 1) s τ * dyson H Φ s (q - m) τ) τ := by
  have : dyson H Φ s (q + 1) = fun τ ↦ (-I) • ∫ σ in (-1 / 2 : ℝ)..τ,
      ∑ m ∈ Finset.range (q + 1), uCoeff H Φ (m + 1) s σ * dyson H Φ s (q - m) σ :=
    funext fun τ ↦ dyson_succ H Φ s q τ
  rw [this]
  exact ((continuous_dysonIntegrand H Φ s q).integral_hasStrictDerivAt (-1 / 2) τ).hasDerivAt
    |>.const_smul (-I)

theorem hasDerivAt_dyson (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (s : ℝ) (q : ℕ) (τ : ℝ) :
    HasDerivAt (dyson H Φ s q) (dysonDeriv H Φ s q τ) τ := by
  cases q with
  | zero =>
    have : dyson H Φ s 0 = fun _ ↦ 1 := funext fun τ ↦ dyson_zero H Φ s τ
    rw [this, dysonDeriv, Finset.sum_range_zero, smul_zero]
    exact hasDerivAt_const _ _
  | succ q =>
    have h := hasDerivAt_dyson_succ H Φ s q τ
    simp only [dysonDeriv, Nat.add_sub_cancel]
    exact h

/-! ## Formal unitarity -/

/-- `W_q(τ) = Σ_{a=0}^{q} U_a(τ)† U_{q-a}(τ)`, the `ε^q` coefficient of `U† U`. -/
def dysonW (H : ℝ → 𝕄) (Φ : ℕ → ℝ → 𝕄) (s : ℝ) (q : ℕ) (τ : ℝ) : 𝕄 :=
  ∑ a ∈ Finset.range (q + 1), star (dyson H Φ s a τ) * dyson H Φ s (q - a) τ

/-- Reindexing `(a, m) ↦ (m, j = a - 1 - m)` in a triangular double sum. -/
theorem sum_reindex_left {M : Type*} [AddCommMonoid M] (G : ℕ → ℕ → ℕ → M) (q : ℕ) :
    ∑ a ∈ Finset.range (q + 1), ∑ m ∈ Finset.range a, G (a - 1 - m) (m + 1) (q - a) =
      ∑ m ∈ Finset.range q, ∑ j ∈ Finset.range (q - m), G j (m + 1) (q - 1 - m - j) := by
  rw [Finset.sum_comm' (s' := fun m ↦ Finset.Ico (m + 1) (q + 1)) (t' := Finset.range q)]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_add_right]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have e1 : m + 1 + k - 1 - m = k := by omega
    have e2 : q - (m + 1 + k) = q - 1 - m - k := by omega
    rw [e1, e2]
  · intro a m
    simp only [Finset.mem_range, Finset.mem_Ico]
    omega

/-- Reindexing `(a, m) ↦ (m, a)` in the other triangular double sum. -/
theorem sum_reindex_right {M : Type*} [AddCommMonoid M] (G : ℕ → ℕ → ℕ → M) (q : ℕ) :
    ∑ a ∈ Finset.range (q + 1), ∑ m ∈ Finset.range (q - a), G a (m + 1) (q - a - 1 - m) =
      ∑ m ∈ Finset.range q, ∑ j ∈ Finset.range (q - m), G j (m + 1) (q - 1 - m - j) := by
  rw [Finset.sum_comm' (s' := fun m ↦ Finset.range (q - m)) (t' := Finset.range q)]
  · refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have e : q - j - 1 - m = q - 1 - m - j := by omega
    rw [e]
  · intro a m
    simp only [Finset.mem_range]
    omega

/-- The derivative of `W_q` vanishes when the generators are Hermitian. -/
theorem dysonW_deriv_eq_zero {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} {s : ℝ}
    (hu : ∀ m τ, (uCoeff H Φ m s τ).IsHermitian) (q : ℕ) (τ : ℝ) :
    ∑ a ∈ Finset.range (q + 1), (star (dysonDeriv H Φ s a τ) * dyson H Φ s (q - a) τ +
      star (dyson H Φ s a τ) * dysonDeriv H Φ s (q - a) τ) = 0 := by
  have hu' : ∀ m, (uCoeff H Φ m s τ)ᴴ = uCoeff H Φ m s τ := fun m ↦ (hu m τ).eq
  have hstar : ∀ a, star (dysonDeriv H Φ s a τ) =
      I • ∑ m ∈ Finset.range a, star (dyson H Φ s (a - 1 - m) τ) * uCoeff H Φ (m + 1) s τ := by
    intro a
    simp only [dysonDeriv, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, hu', star_neg, Complex.star_def,
      Complex.conj_I, neg_neg]
  have hA : ∀ a, star (dysonDeriv H Φ s a τ) * dyson H Φ s (q - a) τ =
      I • ∑ m ∈ Finset.range a,
        star (dyson H Φ s (a - 1 - m) τ) * uCoeff H Φ (m + 1) s τ * dyson H Φ s (q - a) τ := by
    intro a
    rw [hstar, smul_mul_assoc, Finset.sum_mul]
  have hB : ∀ a, star (dyson H Φ s a τ) * dysonDeriv H Φ s (q - a) τ =
      (-I) • ∑ m ∈ Finset.range (q - a),
        star (dyson H Φ s a τ) * uCoeff H Φ (m + 1) s τ * dyson H Φ s (q - a - 1 - m) τ := by
    intro a
    rw [dysonDeriv, mul_smul_comm, Finset.mul_sum]
    simp only [mul_assoc]
  simp_rw [hA, hB]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum,
    sum_reindex_left (fun j m k ↦ star (dyson H Φ s j τ) * uCoeff H Φ m s τ * dyson H Φ s k τ) q,
    sum_reindex_right (fun j m k ↦ star (dyson H Φ s j τ) * uCoeff H Φ m s τ * dyson H Φ s k τ) q,
    neg_smul, add_neg_cancel]

/-- **Formal unitarity.** For Hermitian generators, `Σ_{a+b=q} U_a(τ)† U_b(τ) = 0` for `q ≥ 1`. -/
theorem dysonW_eq_zero {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} {s : ℝ}
    (hu : ∀ m τ, (uCoeff H Φ m s τ).IsHermitian) (q : ℕ) (hq : 1 ≤ q) (τ : ℝ) :
    dysonW H Φ s q τ = 0 := by
  have hd : ∀ x, HasDerivAt (dysonW H Φ s q) 0 x := by
    intro x
    have hfun : dysonW H Φ s q = ∑ a ∈ Finset.range (q + 1),
        (fun τ ↦ star (dyson H Φ s a τ) * dyson H Φ s (q - a) τ) := by
      funext τ; simp only [dysonW, Finset.sum_apply]
    rw [hfun, ← dysonW_deriv_eq_zero hu q x]
    exact HasDerivAt.sum fun a _ ↦
      ((hasDerivAt_dyson H Φ s a x).star).mul (hasDerivAt_dyson H Φ s (q - a) x)
  have h0 : dysonW H Φ s q (-1 / 2) = 0 := by
    unfold dysonW
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · obtain ⟨n, hn⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
      rw [Nat.sub_zero, hn, dyson_succ, intervalIntegral.integral_same, smul_zero, mul_zero]
    · obtain ⟨n, hn⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
      rw [hn, dyson_succ, intervalIntegral.integral_same, smul_zero, star_zero, zero_mul]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := dysonW H Φ s q)
    (f' := fun _ ↦ 0) (a := -1 / 2) (b := τ) (fun x _ ↦ hd x)
    (continuous_const.intervalIntegrable _ _)
  simp only [intervalIntegral.integral_zero, h0, sub_zero] at h
  exact h.symm

/-- Once the lower cell coefficients vanish, the next one is anti-Hermitian. -/
theorem cellCoeff_add_star {H : ℝ → 𝕄} {Φ : ℕ → ℝ → 𝕄} {s : ℝ}
    (hu : ∀ m τ, (uCoeff H Φ m s τ).IsHermitian) (n : ℕ)
    (hlow : ∀ l, 1 ≤ l → l ≤ n → cellCoeff H Φ l s = 0) :
    cellCoeff H Φ (n + 1) s + star (cellCoeff H Φ (n + 1) s) = 0 := by
  have hW := dysonW_eq_zero hu (n + 1) (by omega) (1 / 2)
  unfold dysonW at hW
  rw [Finset.sum_range_succ, Finset.sum_range_succ', Nat.sub_self, Nat.sub_zero, dyson_zero,
    star_one, one_mul, mul_one] at hW
  have hmid : ∑ a ∈ Finset.range n,
      star (dyson H Φ s (a + 1) (1 / 2)) * dyson H Φ s (n + 1 - (a + 1)) (1 / 2) = 0 := by
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have h := hlow (a + 1) (by omega) (by have := Finset.mem_range.mp ha; omega)
    rw [cellCoeff] at h
    rw [h, star_zero, zero_mul]
  rw [hmid, zero_add] at hW
  exact hW

/-! ## Hermiticity of the corrections -/

theorem Phi_zero (H : ℝ → 𝕄) (s : ℝ) : Phi H 0 s = 0 := by rw [Phi]

theorem truncPhi_eq_Phi (H : ℝ → 𝕄) {n l : ℕ} (hl : l < n) : truncPhi H n l = Phi H l := by
  rw [truncPhi, if_pos hl]

/-- **Lemma `solv`, Hermiticity.** For Hermitian `H` of width `w < 2π`, every correction `Φₙ(s)` is
Hermitian. -/
theorem Phi_isHermitian (H : ℝ → 𝕄) (hH : ∀ s, (H s).IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ s p q, |(hH s).eigenvalues p - (hH s).eigenvalues q| ≤ w) :
    ∀ n s, (Phi H n s).IsHermitian := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s
    cases n with
    | zero => rw [Phi_zero]; exact Matrix.isHermitian_zero
    | succ n =>
      have hunit := isUnit_cellAvgL_of_hermitian (hH s) hw (hwidth s)
      have hΦ : ∀ l x, (truncPhi H (n + 1) l x).IsHermitian := fun l x ↦ by
        unfold truncPhi
        split_ifs with h
        · exact ih l h x
        · exact Matrix.isHermitian_zero
      have hu : ∀ m τ, (uCoeff H (truncPhi H (n + 1)) m s τ).IsHermitian :=
        fun m τ ↦ uCoeff_isHermitian hH hΦ m s τ
      have hlow : ∀ l, 1 ≤ l → l ≤ n → cellCoeff H (truncPhi H (n + 1)) l s = 0 := by
        intro l hl1 hl2
        rw [cellCoeff, dyson_congr H s l (fun k _ hk ↦ truncPhi_eq_Phi H (by omega))]
        exact cellCoeff_Phi_eq_zero H hH hw hwidth l hl1 s
      have hc := cellCoeff_add_star hu n hlow
      rw [Phi_succ]
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_smul, ← Matrix.star_eq_conjTranspose,
        ← cellAvgInv_star hunit (hH s), eq_neg_of_add_eq_zero_right hc, map_neg, smul_neg,
        star_neg, Complex.star_def, Complex.conj_I, neg_neg, neg_smul]

end RoundedClocksExt
