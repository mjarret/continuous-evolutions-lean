/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import Killing.Transfer

/-!
# The transfer bounds in model terms

`transfer_static` and `transfer_detuned` take the layer inequalities and the separation `δ` as hypotheses. Here both
are derived from quantities one reads off the model or its spectrum.

* `layers_of_model`: the layer conditions follow from the model. The region is a sum of orthogonal layers
  `G = Q₀ + ⋯ + Q_{k−1}`; the generator couples only neighbouring layers, with hopping `‖Q_j A Q_i‖ ≤ J`; only the
  last layer couples out of the region, with hopping `≤ J`; on each barrier layer `‖(Q_j A Q_j − ν) ψ‖ ≥ D ‖Q_j ψ‖`
  (the barrier stands `D` above the well's level).
* `detuning_of_gap`: if `A` has an eigenvalue `μ` with eigenvector `v`, isolated by a gap `Γ` from the rest of its
  spectrum, and `|μ − ν| ≤ Γ/2`, then the separation of the rank-one cluster `|φ⟩⟨φ|` is at least `Γ − 3γ`, where
  `γ ≥ ‖(A − ν) φ‖`. Here `Γ` is the gap of the true Hamiltonian around the level: the detuning from the second well
  or the well's own excitation gap, whichever is smaller.
* `transfer_static_model`: for every `T > 0`, `‖G^⊥ e^{-iTA} φ‖ ≤ T J r^{k−1}`, and if `5 J r^{k−1} < Γ`, also
  `‖G^⊥ e^{-iTA} φ‖ ≤ 4 J r^{k−1} / (Γ − 3 J r^{k−1})`.
-/

@[expose] public section

open Matrix Complex

noncomputable section

namespace Killing

open scoped Matrix.Norms.L2Operator
open Set MeasureTheory UnitaryProducts.Paper

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem sq_mono {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : a ^ 2 ≤ b ^ 2 := by nlinarith

theorem le_of_sq_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by nlinarith

theorem en_sub_ge (a b : Fin d → ℂ) : en a - en b ≤ en (a - b) := by
  have h := en_add_le (a - b) b
  rw [sub_add_cancel] at h
  linarith

/-- A region that is a sum of orthogonal layers. -/
theorem layer_G_mul {Q : ℕ → 𝕄} {k : ℕ} {G : 𝕄} (hQQ : ∀ i j, i ≠ j → Q i * Q j = 0)
    (hQi : ∀ i, Q i * Q i = Q i) (hG : ∑ i ∈ Finset.range k, Q i = G) (j : ℕ) :
    (j < k → G * Q j = Q j ∧ Q j * G = Q j) ∧ (k ≤ j → G * Q j = 0 ∧ Q j * G = 0) := by
  constructor
  · intro hj
    constructor
    · rw [← hG, Finset.sum_mul, Finset.sum_eq_single j (fun i _ hij ↦ hQQ i j hij)
        (fun h ↦ absurd (Finset.mem_range.mpr hj) h), hQi]
    · rw [← hG, Finset.mul_sum, Finset.sum_eq_single j (fun i _ hij ↦ hQQ j i (Ne.symm hij))
        (fun h ↦ absurd (Finset.mem_range.mpr hj) h), hQi]
  · intro hj
    constructor
    · rw [← hG, Finset.sum_mul]
      exact Finset.sum_eq_zero fun i hi ↦ hQQ i j (by simp only [Finset.mem_range] at hi; omega)
    · rw [← hG, Finset.mul_sum]
      exact Finset.sum_eq_zero fun i hi ↦ hQQ j i (by simp only [Finset.mem_range] at hi; omega)

/-- A region that is a sum of orthogonal layers is an orthogonal projection. -/
theorem region_proj {Q : ℕ → 𝕄} {k : ℕ} {G : 𝕄} (hQh : ∀ i, (Q i).IsHermitian)
    (hQQ : ∀ i j, i ≠ j → Q i * Q j = 0) (hQi : ∀ i, Q i * Q i = Q i) (hG : ∑ i ∈ Finset.range k, Q i = G) :
    G.IsHermitian ∧ G * G = G := by
  refine ⟨herm_of_star (by
    rw [← hG, star_sum]; exact Finset.sum_congr rfl fun i _ ↦ star_of_herm (hQh i)), ?_⟩
  have hL := layer_G_mul hQQ hQi hG
  calc G * G = G * ∑ i ∈ Finset.range k, Q i := by rw [hG]
    _ = ∑ i ∈ Finset.range k, G * Q i := by rw [Finset.mul_sum]
    _ = ∑ i ∈ Finset.range k, Q i :=
        Finset.sum_congr rfl fun i hi ↦ ((hL i).1 (Finset.mem_range.mp hi)).1
    _ = G := hG

/-- **The layer conditions from the model.** `G = Q₀ + ⋯ + Q_{k−1}` (orthogonal projections), nearest-neighbour
coupling inside the region, hopping `≤ J` between neighbouring layers and out of the last layer, nothing out of the
other layers, and the barrier offset `D` on the barrier layers. For the Dirichlet state `φ` (`G A G φ = ν φ`) this
gives the hypotheses of `tunnel_static` / `exit_layers_le`. -/
theorem layers_of_model {A G : 𝕄} (Q : ℕ → 𝕄) {k : ℕ} (hk1 : 1 ≤ k)
    (hQh : ∀ i, (Q i).IsHermitian) (hQQ : ∀ i j, i ≠ j → Q i * Q j = 0) (hQi : ∀ i, Q i * Q i = Q i)
    (hG : ∑ i ∈ Finset.range k, Q i = G)
    (htri : ∀ i j, i < k → j < k → (i + 2 ≤ j ∨ j + 2 ≤ i) → Q j * A * Q i = 0)
    (hout : ∀ i, i + 1 < k → (1 - G) * A * Q i = 0)
    {D J : ℝ} (hJ : 0 ≤ J)
    (hhop : ∀ i j, i < k → j < k → (i = j + 1 ∨ j = i + 1) → ‖Q j * A * Q i‖ ≤ J)
    (hJout : ‖(1 - G) * A * Q (k - 1)‖ ≤ J)
    {φ : Fin d → ℂ} (hφ : star φ ⬝ᵥ φ = 1) (hGφ : G *ᵥ φ = φ) {ν : ℂ}
    (hν : (G * A * G) *ᵥ φ = ν • φ)
    (hbar : ∀ j, 1 ≤ j → j < k → ∀ ψ, D * en (Q j *ᵥ ψ) ≤ en ((Q j * A * Q j - ν • Q j) *ᵥ ψ)) :
    Q k *ᵥ φ = 0 ∧ en (Q 0 *ᵥ φ) ≤ 1 ∧ en (((1 - G) * A) *ᵥ φ) ≤ J * en (Q (k - 1) *ᵥ φ) ∧
      ∀ j, 1 ≤ j → j < k → D * en (Q j *ᵥ φ) ≤ J * (en (Q (j - 1) *ᵥ φ) + en (Q (j + 1) *ᵥ φ)) := by
  have hL := layer_G_mul hQQ hQi hG
  have hQk : Q k *ᵥ φ = 0 := by
    rw [← hGφ, Matrix.mulVec_mulVec, ((hL k).2 le_rfl).2, Matrix.zero_mulVec]
  have hen0 : en (0 : Fin d → ℂ) = 0 := by simp [en]
  -- the generator compressed to the region, seen from inside a layer
  have hsand : ∀ i j, j < k → i < k → Q j * (G * A * G) * Q i = Q j * A * Q i := fun i j hj hi ↦ by
    rw [show Q j * (G * A * G) * Q i = Q j * G * A * (G * Q i) by simp only [Matrix.mul_assoc],
      ((hL j).1 hj).2, ((hL i).1 hi).1]
  have hhopv : ∀ i j, i < k → j < k → (i = j + 1 ∨ j = i + 1) →
      en ((Q j * A * Q i) *ᵥ φ) ≤ J * en (Q i *ᵥ φ) := fun i j hi hj hij ↦ by
    rw [show (Q j * A * Q i) *ᵥ φ = (Q j * A * Q i) *ᵥ (Q i *ᵥ φ) by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (Q j * A), hQi]]
    exact (en_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right (hhop i j hi hj hij) (en_nonneg _))
  refine ⟨hQk, (en_proj_le (hQh 0) (hQi 0) φ).trans (en_unit hφ).le, ?_, fun j hj1 hjk ↦ ?_⟩
  · -- only the last layer couples out
    have e : (1 - G) * A * G = (1 - G) * A * Q (k - 1) := by
      calc (1 - G) * A * G = (1 - G) * A * ∑ i ∈ Finset.range k, Q i := by rw [hG]
        _ = ∑ i ∈ Finset.range k, (1 - G) * A * Q i := by rw [Finset.mul_sum]
        _ = _ := Finset.sum_eq_single (k - 1)
            (fun i hi hne ↦ hout i (by simp only [Finset.mem_range] at hi; omega))
            (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)
    have ev : ((1 - G) * A) *ᵥ φ = ((1 - G) * A * Q (k - 1)) *ᵥ (Q (k - 1) *ᵥ φ) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc ((1 - G) * A), hQi, ← e,
        ← Matrix.mulVec_mulVec φ ((1 - G) * A) G, hGφ]
    rw [ev]
    exact (en_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right hJout (en_nonneg _))
  · have hsum : ∑ i ∈ Finset.range (k + 1), Q i *ᵥ φ = φ := by
      rw [Finset.sum_range_succ, ← Matrix.sum_mulVec, hG, hGφ, hQk, add_zero]
    have htri' : ∀ i, (i + 2 ≤ j ∨ j + 2 ≤ i) → Q j * (G * A * G) * Q i = 0 := by
      intro i hi
      by_cases hik : i < k
      · rw [hsand i j hjk hik]; exact htri i j hik hjk hi
      · rw [show Q j * (G * A * G) * Q i = Q j * G * A * (G * Q i) by simp only [Matrix.mul_assoc],
          ((hL i).2 (by omega)).1, Matrix.mul_zero]
    have hbar' : ∀ ψ, D * en (Q j *ᵥ ψ) ≤ en ((Q j * (G * A * G) * Q j - ν • Q j) *ᵥ ψ) := fun ψ ↦ by
      rw [hsand j j hjk hjk]; exact hbar j hj1 hjk ψ
    have hJm : en ((Q j * (G * A * G) * Q (j - 1)) *ᵥ φ) ≤ J * en (Q (j - 1) *ᵥ φ) := by
      rw [hsand (j - 1) j hjk (by omega)]
      exact hhopv (j - 1) j (by omega) hjk (Or.inr (by omega))
    have hJp : en ((Q j * (G * A * G) * Q (j + 1)) *ᵥ φ) ≤ J * en (Q (j + 1) *ᵥ φ) := by
      by_cases hj1k : j + 1 < k
      · rw [hsand (j + 1) j hjk hj1k]
        exact hhopv (j + 1) j hj1k hjk (Or.inl rfl)
      · rw [show Q j * (G * A * G) * Q (j + 1) = Q j * G * A * (G * Q (j + 1)) by simp only [Matrix.mul_assoc],
          ((hL (j + 1)).2 (by omega)).1, Matrix.mul_zero, Matrix.zero_mulVec, hen0]
        exact mul_nonneg hJ (en_nonneg _)
    exact layer_ineq hν Q hj1 hjk hsum htri' (fun i hi ↦ hQQ j i (Ne.symm hi)) (hQi j) hbar' hJm hJp

/-- **The separation from the gap of the true Hamiltonian.** `A` Hermitian with an eigenvector `v`
(`A v = μ v`, `E = |v⟩⟨v|`) isolated by `Γ` from the rest of its spectrum (`Γ ‖w‖ ≤ ‖(A − μ) w‖` for `E w = 0`).
`φ` a unit vector with residual `‖(A − ν) φ‖ ≤ γ`, `|μ − ν| ≤ Γ/2`, `P = |φ⟩⟨φ|`. Then on `ran P^⊥`,
`(Γ − 3γ) ‖u‖ ≤ ‖P^⊥ (A − ν) P^⊥ u‖`. -/
theorem detuning_of_gap {A P E : 𝕄} (hAh : A.IsHermitian) (hPh : P.IsHermitian) (hPP : P * P = P)
    (hEh : E.IsHermitian) (hEE : E * E = E) {φ v : Fin d → ℂ} (hφ : star φ ⬝ᵥ φ = 1)
    (hv : star v ⬝ᵥ v = 1) (hPx : ∀ x, P *ᵥ x = (star φ ⬝ᵥ x) • φ)
    (hEx : ∀ x, E *ᵥ x = (star v ⬝ᵥ x) • v) {μ ν Γ γ : ℝ} (hAv : A *ᵥ v = (μ : ℂ) • v)
    (hgap : ∀ w, E *ᵥ w = 0 → Γ * en w ≤ en ((A - (μ : ℂ) • 1) *ᵥ w))
    (hγ : en ((A - (ν : ℂ) • 1) *ᵥ φ) ≤ γ) (hνΓ : 2 * |μ - ν| ≤ Γ) :
    ∀ u, (1 - P) *ᵥ u = u → (Γ - 3 * γ) * en u ≤ en (((1 - P) * (A - (ν : ℂ) • 1) * (1 - P)) *ᵥ u) := by
  set B : 𝕄 := A - (ν : ℂ) • 1 with hB
  set x : ℝ := |μ - ν| with hx
  have hx0 : 0 ≤ x := abs_nonneg _
  have hγ0 : 0 ≤ γ := (en_nonneg _).trans hγ
  have hAs : star A = A := star_of_herm hAh
  have hBh : star B = B := by
    rw [hB, star_sub, star_smul, star_one, hAs, Complex.star_def, Complex.conj_ofReal]
  have hEs : star E = E := star_of_herm hEh
  have hQEs : star (1 - E) = 1 - E := by rw [star_sub, star_one, hEs]
  have hQEh : (1 - E).IsHermitian := herm_of_star hQEs
  have hQEE : (1 - E) * (1 - E) = 1 - E := one_sub_idem hEE
  have hE1m : E * (1 - E) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hEE, sub_self]
  have h1Em : (1 - E) * E = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hEE, sub_self]
  have hEsum : E + (1 - E) = 1 := by abel
  have hPs : star P = P := star_of_herm hPh
  have hQPs : star (1 - P) = 1 - P := by rw [star_sub, star_one, hPs]
  have hQPh : (1 - P).IsHermitian := herm_of_star hQPs
  have hP1m : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPP, sub_self]
  have h1Pm : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPP, sub_self]
  have hPsum : P + (1 - P) = 1 := by abel
  have hnμν : ‖(μ : ℂ) - ν‖ = x := by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  -- `B` acts on `v` by `μ − ν` and commutes with `E`
  have hBv : B *ᵥ v = ((μ : ℂ) - ν) • v := by
    rw [hB, Matrix.sub_mulVec, hAv, Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul]
  have hvA : ∀ y, star v ⬝ᵥ (A *ᵥ y) = (μ : ℂ) * (star v ⬝ᵥ y) := fun y ↦ by
    have h := star_mulVec_dotProduct A v y
    rw [hAs, hAv, star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct, smul_eq_mul] at h
    exact h.symm
  have hvB : ∀ y, star v ⬝ᵥ (B *ᵥ y) = ((μ : ℂ) - ν) * (star v ⬝ᵥ y) := fun y ↦ by
    rw [hB, Matrix.sub_mulVec, dotProduct_sub, hvA, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul]
    ring
  have hEB : ∀ y, E *ᵥ (B *ᵥ y) = B *ᵥ (E *ᵥ y) := fun y ↦ by
    rw [hEx, hEx, hvB, Matrix.mulVec_smul, hBv, smul_smul]
    congr 1
    ring
  have hE1 : ∀ y, E *ᵥ ((1 - E) *ᵥ y) = 0 := fun y ↦ by
    rw [Matrix.mulVec_mulVec, hE1m, Matrix.zero_mulVec]
  have hQB : ∀ y, (1 - E) *ᵥ (B *ᵥ y) = B *ᵥ ((1 - E) *ᵥ y) := fun y ↦ by
    rw [Matrix.sub_mulVec (1 : 𝕄) E (B *ᵥ y), Matrix.sub_mulVec (1 : 𝕄) E y, Matrix.one_mulVec,
      Matrix.one_mulVec, hEB, Matrix.mulVec_sub]
  -- the gap seen from `ν`
  have hgapB : ∀ w, E *ᵥ w = 0 → (Γ - x) * en w ≤ en (B *ᵥ w) := fun w hw ↦ by
    have h1 := hgap w hw
    have e : (A - (μ : ℂ) • 1) *ᵥ w = B *ᵥ w + ((ν : ℂ) - μ) • w := by
      rw [hB, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        sub_smul]
      abel
    have h2 := en_add_le (B *ᵥ w) (((ν : ℂ) - μ) • w)
    rw [← e, en_cmul, norm_sub_rev, hnμν] at h2
    linarith
  -- step 1: the true level is within `γ` of `ν`
  have hφs := en_sq_split hEs hQEs hE1m h1Em hEsum φ
  have hBs := en_sq_split hEs hQEs hE1m h1Em hEsum (B *ᵥ φ)
  have hφ1 := en_unit hφ
  have hv1 := en_unit hv
  have hEBφ : en (E *ᵥ (B *ᵥ φ)) = x * en (E *ᵥ φ) := by
    have e : E *ᵥ (B *ᵥ φ) = ((μ : ℂ) - ν) • (E *ᵥ φ) := by
      rw [hEB, hEx, Matrix.mulVec_smul, hBv, smul_comm]
    rw [e, en_cmul, hnμν]
  have hQBφ : (Γ - x) * en ((1 - E) *ᵥ φ) ≤ en ((1 - E) *ᵥ (B *ᵥ φ)) := by
    rw [hQB]; exact hgapB _ (hE1 φ)
  have hxΓ : x ≤ Γ - x := by linarith
  have hc : x * en ((1 - E) *ᵥ φ) ≤ en ((1 - E) *ᵥ (B *ᵥ φ)) :=
    le_trans (mul_le_mul_of_nonneg_right hxΓ (en_nonneg _)) hQBφ
  have hxγ : x ≤ γ := by
    have hg2 : en (B *ᵥ φ) ^ 2 ≤ γ ^ 2 := sq_mono (en_nonneg _) hγ
    have hc2 : (x * en ((1 - E) *ᵥ φ)) ^ 2 ≤ en ((1 - E) *ᵥ (B *ᵥ φ)) ^ 2 :=
      sq_mono (mul_nonneg hx0 (en_nonneg _)) hc
    have hx2 : x ^ 2 ≤ γ ^ 2 := by
      calc x ^ 2 = x ^ 2 * en φ ^ 2 := by rw [hφ1]; ring
        _ = (x * en (E *ᵥ φ)) ^ 2 + (x * en ((1 - E) *ᵥ φ)) ^ 2 := by rw [hφs]; ring
        _ ≤ en (E *ᵥ (B *ᵥ φ)) ^ 2 + en ((1 - E) *ᵥ (B *ᵥ φ)) ^ 2 := by rw [hEBφ]; linarith
        _ = en (B *ᵥ φ) ^ 2 := hBs.symm
        _ ≤ γ ^ 2 := hg2
    exact le_of_sq_le hγ0 hx2
  -- step 2: the angle between `φ` and `v`
  set s := en ((1 - E) *ᵥ φ) with hs
  have hs0 : 0 ≤ s := en_nonneg _
  have hsγ : (Γ - x) * s ≤ γ :=
    hQBφ.trans ((en_proj_le hQEh hQEE _).trans hγ)
  have hPv : en ((1 - P) *ᵥ v) ≤ s := by
    have hvs := en_sq_split hPs hQPs hP1m h1Pm hPsum v
    have hEφ : en (E *ᵥ φ) = ‖star v ⬝ᵥ φ‖ := by rw [hEx, en_cmul, hv1, mul_one]
    have hPv' : en (P *ᵥ v) = ‖star v ⬝ᵥ φ‖ := by
      have h := Matrix.star_dotProduct_star φ (star v)
      rw [star_star] at h
      rw [hPx, en_cmul, hφ1, mul_one, h, norm_star]
    have : en ((1 - P) *ᵥ v) ^ 2 = s ^ 2 := by
      rw [hφ1] at hφs; rw [hv1] at hvs
      rw [hEφ] at hφs; rw [hPv'] at hvs
      linarith
    exact le_of_sq_le hs0 this.le
  -- step 3: the compressed operator on `ran P^⊥`
  intro u hu
  have hcomp : ((1 - P) * B * (1 - P)) *ᵥ u = (1 - P) *ᵥ (B *ᵥ u) := by
    rw [← Matrix.mulVec_mulVec u ((1 - P) * B) (1 - P), hu, ← Matrix.mulVec_mulVec u (1 - P) B]
  rw [hcomp]
  -- removing the `φ`-component costs at most `γ ‖u‖`
  have hPB : en (P *ᵥ (B *ᵥ u)) ≤ γ * en u := by
    have h := star_mulVec_dotProduct B φ u
    rw [hBh] at h
    rw [hPx, en_cmul, hφ1, mul_one, ← h]
    exact (norm_star_dot_le _ _).trans (mul_le_mul_of_nonneg_right hγ (en_nonneg _))
  have h1 : en (B *ᵥ u) - γ * en u ≤ en ((1 - P) *ᵥ (B *ᵥ u)) := by
    have := en_sub_ge (B *ᵥ u) (P *ᵥ (B *ᵥ u))
    have hsubP : ∀ y : Fin d → ℂ, (1 - P) *ᵥ y = y - P *ᵥ y := fun y ↦ by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [← hsubP] at this
    linarith
  -- the gap acts on the part of `u` orthogonal to `v`
  have h2 : (Γ - x) * en ((1 - E) *ᵥ u) ≤ en (B *ᵥ u) := by
    have := hgapB _ (hE1 u)
    rw [← hQB] at this
    exact this.trans (en_proj_le hQEh hQEE _)
  -- `u ⊥ φ`, so its `v`-component is at most `s ‖u‖`
  have h3 : en u - s * en u ≤ en ((1 - E) *ᵥ u) := by
    have hEu : en (E *ᵥ u) ≤ s * en u := by
      rw [hEx, en_cmul, hv1, mul_one]
      have h := star_mulVec_dotProduct (1 - P) v u
      rw [hQPs, hu] at h
      rw [← h]
      exact (norm_star_dot_le _ _).trans (mul_le_mul_of_nonneg_right hPv (en_nonneg _))
    have := en_sub_ge u (E *ᵥ u)
    have hsubE : ∀ y : Fin d → ℂ, (1 - E) *ᵥ y = y - E *ᵥ y := fun y ↦ by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [← hsubE] at this
    linarith
  have hu0 := en_nonneg u
  have hΓx : 0 ≤ Γ - x := by linarith
  have h4 : (Γ - x) * (en u - s * en u) ≤ (Γ - x) * en ((1 - E) *ᵥ u) :=
    mul_le_mul_of_nonneg_left h3 hΓx
  have h5 : (Γ - x) * s * en u ≤ γ * en u := mul_le_mul_of_nonneg_right hsγ hu0
  have h6 : x * en u ≤ γ * en u := mul_le_mul_of_nonneg_right hxγ hu0
  linarith

/-- **Transfer out of a well, in model terms (static).** The region `G = Q₀ + ⋯ + Q_{k−1}` and the generator as in
`layers_of_model` (hopping `≤ J`, barrier offset `D`, `x = J/D < 1/2`, `x (1 + r²) ≤ r`); `φ` the well's Dirichlet
state at energy `ν`. For every `T > 0`:
`‖G^⊥ e^{-iTA} φ‖ ≤ T J r^{k−1}`.
If moreover `A` has an eigenvector `v` at `μ`, isolated by the gap `Γ`, with `|μ − ν| ≤ Γ/2` and `5 J r^{k−1} < Γ`,
then for every `T`: `‖G^⊥ e^{-iTA} φ‖ ≤ 4 J r^{k−1} / (Γ − 3 J r^{k−1})`. -/
theorem transfer_static_model {A G P : 𝕄} (hAh : A.IsHermitian) (Q : ℕ → 𝕄) {k : ℕ} (hk1 : 1 ≤ k)
    (hQh : ∀ i, (Q i).IsHermitian) (hQQ : ∀ i j, i ≠ j → Q i * Q j = 0) (hQi : ∀ i, Q i * Q i = Q i)
    (hG : ∑ i ∈ Finset.range k, Q i = G)
    (htri : ∀ i j, i < k → j < k → (i + 2 ≤ j ∨ j + 2 ≤ i) → Q j * A * Q i = 0)
    (hout : ∀ i, i + 1 < k → (1 - G) * A * Q i = 0)
    {D J r : ℝ} (hD : 0 < D) (hJ : 0 ≤ J) (hx2 : 2 * (J / D) < 1) (hr : 0 ≤ r)
    (hxr : J / D * (1 + r ^ 2) ≤ r)
    (hhop : ∀ i j, i < k → j < k → (i = j + 1 ∨ j = i + 1) → ‖Q j * A * Q i‖ ≤ J)
    (hJout : ‖(1 - G) * A * Q (k - 1)‖ ≤ J)
    {φ : Fin d → ℂ} (hφ : star φ ⬝ᵥ φ = 1) (hGφ : G *ᵥ φ = φ) {ν : ℝ}
    (hν : (G * A * G) *ᵥ φ = (ν : ℂ) • φ)
    (hbar : ∀ j, 1 ≤ j → j < k → ∀ ψ, D * en (Q j *ᵥ ψ) ≤ en ((Q j * A * Q j - (ν : ℂ) • Q j) *ᵥ ψ))
    (hPh : P.IsHermitian) (hPP : P * P = P) (hPx : ∀ x, P *ᵥ x = (star φ ⬝ᵥ x) • φ)
    {T : ℝ} (hT : 0 < T) :
    en ((1 - G) *ᵥ (NormedSpace.exp ((-(T : ℂ) * I) • A) *ᵥ φ)) ≤ T * (J * r ^ (k - 1)) ∧
      ∀ (E : 𝕄) (v : Fin d → ℂ) (μ Γ : ℝ), E.IsHermitian → E * E = E → star v ⬝ᵥ v = 1 →
        (∀ x, E *ᵥ x = (star v ⬝ᵥ x) • v) → A *ᵥ v = (μ : ℂ) • v →
        (∀ w, E *ᵥ w = 0 → Γ * en w ≤ en ((A - (μ : ℂ) • 1) *ᵥ w)) → 2 * |μ - ν| ≤ Γ →
        5 * (J * r ^ (k - 1)) < Γ →
        en ((1 - G) *ᵥ (NormedSpace.exp ((-(T : ℂ) * I) • A) *ᵥ φ)) ≤
          4 * (J * r ^ (k - 1)) / (Γ - 3 * (J * r ^ (k - 1))) := by
  obtain ⟨hQk, hQ0, hexit, hlayer⟩ :=
    layers_of_model Q hk1 hQh hQQ hQi hG htri hout hJ hhop hJout hφ hGφ hν hbar
  obtain ⟨hGh, hGG⟩ := region_proj hQh hQQ hQi hG
  obtain ⟨hlin, hsat⟩ := transfer_static hAh hPh hPP hGh hGG hφ hPx hGφ hν Q hk1 hD hJ hx2 hr hxr hQk hQ0
    hexit hlayer le_rfl hT
  refine ⟨hlin, fun E v μ Γ hEh hEE hv hEx hAv hgap hνΓ h5 ↦ ?_⟩
  -- the residual of the Dirichlet state is its exit
  have hres : en ((A - (ν : ℂ) • 1) *ᵥ φ) ≤ J * r ^ (k - 1) := by
    have e : (A - (ν : ℂ) • 1) *ᵥ φ = ((1 - G) * A) *ᵥ φ := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dirichlet_split hGφ hν]
      abel
    rw [e]
    have := exit_layers_le hk1 Q hD hJ hx2 hr hxr hQk hexit hlayer
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ0 (pow_nonneg hr (k - 1))) hJ
    rw [mul_one] at h2
    linarith
  have hC := detuning_of_gap hAh hPh hPP hEh hEE hφ hv hPx hEx hAv hgap hres hνΓ
  exact hsat (Γ - 3 * (J * r ^ (k - 1))) (by linarith) hC

/-- **Transfer out of a well, in model terms (time-dependent, detuned).** At every time: the region
`G = Q₀ + ⋯ + Q_{k−1}` and the generator as in `layers_of_model` (hopping `≤ J`, barrier offset `D`,
`x = J/D < 1/2`, `x (1 + r²) ≤ r`), `φ` the well's Dirichlet state at `ν`, `P = |φ⟩⟨φ|` (`C²`), and an eigenvector
`v` of `A` at `μ` isolated by the gap `Γ`, `|μ − ν| ≤ Γ/2`. With `γ ≥ J r^{k−1}`, `δ ≤ Γ − 3γ`, `2γ < δ`:
`‖G^⊥(b) U(b) φ(a)‖ ≤ 4γ/δ + (κ² (‖Ȧ(a)‖ + ‖Ȧ(b)‖)/g² + ∫ (κ² ‖Ä‖/g² + 7 κ³ ‖Ȧ‖²/g³)) / T`. -/
theorem transfer_detuned_model {A P G : ℝ → 𝕄} (hA : ContDiff ℝ 2 A) (hP : ContDiff ℝ 2 P)
    (hAh : ∀ t, (A t).IsHermitian) (hPh : ∀ t, (P t).IsHermitian) (hPP : ∀ t, P t * P t = P t)
    {φ : ℝ → Fin d → ℂ} (hφ : ∀ t, star (φ t) ⬝ᵥ φ t = 1)
    (hPx : ∀ t x, P t *ᵥ x = (star (φ t) ⬝ᵥ x) • φ t) (hGφ : ∀ t, G t *ᵥ φ t = φ t) {ν : ℝ → ℝ}
    (hν : ∀ t, (G t * A t * G t) *ᵥ φ t = (ν t : ℂ) • φ t)
    -- the layers
    (Q : ℝ → ℕ → 𝕄) {k : ℕ} (hk1 : 1 ≤ k) (hQh : ∀ t i, (Q t i).IsHermitian)
    (hQQ : ∀ t i j, i ≠ j → Q t i * Q t j = 0) (hQi : ∀ t i, Q t i * Q t i = Q t i)
    (hG : ∀ t, ∑ i ∈ Finset.range k, Q t i = G t)
    (htri : ∀ t i j, i < k → j < k → (i + 2 ≤ j ∨ j + 2 ≤ i) → Q t j * A t * Q t i = 0)
    (hout : ∀ t i, i + 1 < k → (1 - G t) * A t * Q t i = 0)
    {D J r : ℝ} (hD : 0 < D) (hJ : 0 ≤ J) (hx2 : 2 * (J / D) < 1) (hr : 0 ≤ r)
    (hxr : J / D * (1 + r ^ 2) ≤ r)
    (hhop : ∀ t i j, i < k → j < k → (i = j + 1 ∨ j = i + 1) → ‖Q t j * A t * Q t i‖ ≤ J)
    (hJout : ∀ t, ‖(1 - G t) * A t * Q t (k - 1)‖ ≤ J)
    (hbar : ∀ t j, 1 ≤ j → j < k → ∀ ψ,
      D * en (Q t j *ᵥ ψ) ≤ en ((Q t j * A t * Q t j - (ν t : ℂ) • Q t j) *ᵥ ψ))
    -- the gap of the true Hamiltonian around the level
    {E : ℝ → 𝕄} {v : ℝ → Fin d → ℂ} {μ : ℝ → ℝ} {Γ : ℝ} (hEh : ∀ t, (E t).IsHermitian)
    (hEE : ∀ t, E t * E t = E t) (hv : ∀ t, star (v t) ⬝ᵥ v t = 1)
    (hEx : ∀ t x, E t *ᵥ x = (star (v t) ⬝ᵥ x) • v t) (hAv : ∀ t, A t *ᵥ v t = (μ t : ℂ) • v t)
    (hgap : ∀ t w, E t *ᵥ w = 0 → Γ * en w ≤ en ((A t - (μ t : ℂ) • 1) *ᵥ w))
    (hνΓ : ∀ t, 2 * |μ t - ν t| ≤ Γ)
    -- constants
    {γ δ : ℝ} (hγ : J * r ^ (k - 1) ≤ γ) (hδ : δ ≤ Γ - 3 * γ) (hγδ : 2 * γ < δ)
    {κ g : ℝ} (hκ : 1 + (2 * γ / δ) ^ 2 ≤ κ) (hg : 0 < g)
    (hgδ : g ≤ δ - 4 * γ ^ 2 / δ) {a b T : ℝ} (hab : a ≤ b) (hT : 0 < T) {U : ℝ → 𝕄}
    (hU : IsEvolution (fun t ↦ (T : ℂ) • A t) U a b) :
    en ((1 - G b) *ᵥ (U b *ᵥ φ a)) ≤ 4 * γ / δ +
      (κ ^ 2 * (‖deriv A a‖ + ‖deriv A b‖) / g ^ 2 +
        ∫ t in a..b, (κ ^ 2 * ‖deriv (deriv A) t‖ / g ^ 2 + 7 * κ ^ 3 * ‖deriv A t‖ ^ 2 / g ^ 3)) / T := by
  have hlay := fun t ↦ layers_of_model (Q t) hk1 (hQh t) (hQQ t) (hQi t) (hG t) (htri t) (hout t) hJ (hhop t)
    (hJout t) (hφ t) (hGφ t) (hν t) (hbar t)
  have hreg := fun t ↦ region_proj (hQh t) (hQQ t) (hQi t) (hG t)
  have hres : ∀ t, en ((A t - (ν t : ℂ) • 1) *ᵥ φ t) ≤ γ := fun t ↦ by
    obtain ⟨hQk, hQ0, hexit, hlayer⟩ := hlay t
    have e : (A t - (ν t : ℂ) • 1) *ᵥ φ t = ((1 - G t) * A t) *ᵥ φ t := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dirichlet_split (hGφ t) (hν t)]
      abel
    rw [e]
    have := exit_layers_le hk1 (Q t) hD hJ hx2 hr hxr hQk hexit hlayer
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ0 (pow_nonneg hr (k - 1))) hJ
    rw [mul_one] at h2
    linarith
  have hC : ∀ t u, (1 - P t) *ᵥ u = u →
      δ * en u ≤ en (((1 - P t) * (A t - (ν t : ℂ) • 1) * (1 - P t)) *ᵥ u) := fun t u hu ↦ by
    have h := detuning_of_gap (hAh t) (hPh t) (hPP t) (hEh t) (hEE t) (hφ t) (hv t) (hPx t) (hEx t) (hAv t)
      (hgap t) (hres t) (hνΓ t) u hu
    exact le_trans (mul_le_mul_of_nonneg_right hδ (en_nonneg u)) h
  exact transfer_detuned hA hP hAh hPh hPP (fun t ↦ (hreg t).1) (fun t ↦ (hreg t).2) hφ hPx hGφ hν hC Q hk1
    hD hJ hx2 hr hxr (fun t ↦ (hlay t).1) (fun t ↦ (hlay t).2.1) (fun t ↦ (hlay t).2.2.1)
    (fun t ↦ (hlay t).2.2.2) hγ hγδ hκ hg hgδ hab hT hU

end Killing
