/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersGevreyNagumo
public import RoundedClocksExt.AllOrdersGevreyMajorant
public import RoundedClocksExt.AllOrdersExpStepBound
public import RoundedClocksExt.AllOrdersKhatOperator

/-!
# Gevrey bounds for the corrections: the holomorphic corrections and their Nagumo bound

For `H` analytic on `D(ρ) = {z : dist(z,[0,1]) < ρ}` (hypotheses of Theorem `exp` of
`analysis/higher-order/allorders.tex`: `H(z̄)^† = H(z)`, `‖H'‖ ≤ h`, `‖ad_{H(z)}‖ ≤ w' < 2π` on `D(ρ)`), Definition 1
makes sense verbatim at complex samples `z`: `PhiC H n z` is Definition 1 with complex derivatives and
`S(ad_{H(z)})⁻¹ = κ̂(ad_{H(z)})` (`khatOp`). On `[0,1]` it is the `PhiOn` of the real data (see
`AllOrdersGevrey.lean`).

**Main result** (`PhiC_gevrey`): every `PhiC H n` is analytic on `D(ρ)` and obeys the Nagumo bound
`‖Φₙ(z)‖ δ(z)ⁿ ≤ n! νₙ`, where `δ(z) = ρ - dist(z,[0,1])` and `ν` is the scalar recursion `gevNu`
(`ν_{n+1} = κ̂(w') D_{n+1}(g)` with the Dyson majorant `D` of the generator bounds
`g_m = γ (ρh (e/2)^m + Σ_{l=1}^{m} (e/2)^{m-l}/(m-l)! ν_l)`, `γ = e^{ρh}`, truncated at `l ≤ n`).

Proof: by induction. Nagumo's lemma turns the bounds on `Φ_l` (`l ≤ n`) and on `H'` into weighted bounds on
the derivatives in `v_m`: `‖Φ_l^{(m-l)}‖ δ^m ≤ e^{m-l} m! ν_l`, `‖H^{(m)}‖ δ^m ≤ ρh e^m m!`; hence
`‖u_m(z,τ)‖ δ^m ≤ m! g_m` (`norm_uCoeffC_mul_pow_le`), `‖c_{n+1}(z)‖ δ^{n+1} ≤ D_{n+1}(m! g_m) ≤ (n+1)! D_{n+1}(g)`
(`norm_dysonG_mul_pow_le`, `dysonMaj_le_factorial`), and `‖κ̂(ad_H)‖ ≤ κ̂(w')`. Analyticity is local: on
`D(ρ - η)` the weight is `≥ η`, so the generators are uniformly bounded there and the Dyson coefficients are
holomorphic (`differentiableOn_dysonG_param'`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real Matrix Filter Metric
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

/-! ## The scalar recursion -/

/-- The generator bounds `g_m = γ (c (e/2)^m + Σ_{l=1}^{m} (e/2)^{m-l}/(m-l)! ν_l)`. -/
def gevG (γ c : ℝ) (ν : ℕ → ℝ) (m : ℕ) : ℝ :=
  γ * (c * (Real.exp 1 / 2) ^ m +
    ∑ l ∈ Finset.Icc 1 m, (Real.exp 1 / 2) ^ (m - l) / (m - l).factorial * ν l)

/-- The Gevrey majorant sequence: `ν₀ = 0`, `ν_{n+1} = κ D_{n+1}(g)` with `g = gevG γ c ν|_{l ≤ n}`. -/
def gevNu (γ c κ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => κ * dysonMaj (gevG γ c (fun l ↦ if h : l < n + 1 then gevNu γ c κ l else 0)) (n + 1)
decreasing_by all_goals first | omega | (simp_wf; omega)

theorem gevNu_zero (γ c κ : ℝ) : gevNu γ c κ 0 = 0 := by rw [gevNu]

theorem gevNu_succ (γ c κ : ℝ) (n : ℕ) :
    gevNu γ c κ (n + 1) =
      κ * dysonMaj (gevG γ c (fun l ↦ if l < n + 1 then gevNu γ c κ l else 0)) (n + 1) := by
  rw [gevNu]
  simp only [dite_eq_ite]

theorem gevG_nonneg {γ c : ℝ} (hγ : 0 ≤ γ) (hc : 0 ≤ c) {ν : ℕ → ℝ} (hν : ∀ l, 0 ≤ ν l) (m : ℕ) :
    0 ≤ gevG γ c ν m := by
  unfold gevG
  have he : 0 ≤ Real.exp 1 / 2 := by positivity
  refine mul_nonneg hγ (add_nonneg (mul_nonneg hc (pow_nonneg he m)) ?_)
  exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (div_nonneg (pow_nonneg he _) (by positivity)) (hν l)

theorem gevNu_nonneg {γ c κ : ℝ} (hγ : 0 ≤ γ) (hc : 0 ≤ c) (hκ : 0 ≤ κ) : ∀ n, 0 ≤ gevNu γ c κ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [gevNu_zero]
    | succ n =>
      rw [gevNu_succ]
      refine mul_nonneg hκ (dysonMaj_nonneg (fun m _ ↦ gevG_nonneg hγ hc (fun l ↦ ?_) m) _)
      split_ifs with hl
      · exact ih l hl
      · exact le_rfl

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## Definition 1 at complex samples -/

/-- `v_m(z, τ) = τᵐ/m! H⁽ᵐ⁾(z) + Σ_{l=1}^{m} τ^{m-l}/(m-l)! Φₗ^{(m-l)}(z)`, complex derivatives. -/
def vCoeffC (H : ℂ → 𝕄) (Φ : ℕ → ℂ → 𝕄) (m : ℕ) (z : ℂ) (τ : ℝ) : 𝕄 :=
  ((τ ^ m / m.factorial : ℝ) : ℂ) • iteratedDeriv m H z +
    ∑ l ∈ Finset.Icc 1 m,
      ((τ ^ (m - l) / (m - l).factorial : ℝ) : ℂ) • iteratedDeriv (m - l) (Φ l) z

/-- `u_m(z, τ) = e^{iτH(z)} v_m(z, τ) e^{-iτH(z)}`. -/
def uCoeffC (H : ℂ → 𝕄) (Φ : ℕ → ℂ → 𝕄) (m : ℕ) (z : ℂ) (τ : ℝ) : 𝕄 :=
  conjH (H z) (vCoeffC H Φ m z τ) τ

/-- **The corrections at complex samples:** `Φ_{n+1}(z) = -i κ̂(ad_{H(z)}) c_{n+1}(z)|_{Φ_{n+1} = 0}`. -/
def PhiC (H : ℂ → 𝕄) : ℕ → ℂ → 𝕄
  | 0 => fun _ ↦ 0
  | n + 1 => fun z ↦ (-I) • khatOp (H z)
      (dysonG (fun m τ ↦ uCoeffC H (fun l ↦ if h : l < n + 1 then PhiC H l else 0) m z τ)
        (n + 1) (1 / 2))
decreasing_by all_goals first | omega | (simp_wf; omega)

/-- The first `n` complex corrections. -/
def truncPhiC (H : ℂ → 𝕄) (n : ℕ) : ℕ → ℂ → 𝕄 := fun l ↦ if l < n then PhiC H l else 0

theorem PhiC_zero (H : ℂ → 𝕄) (z : ℂ) : PhiC H 0 z = 0 := by rw [PhiC]

theorem PhiC_succ (H : ℂ → 𝕄) (n : ℕ) (z : ℂ) :
    PhiC H (n + 1) z = (-I) • khatOp (H z)
      (dysonG (fun m τ ↦ uCoeffC H (truncPhiC H (n + 1)) m z τ) (n + 1) (1 / 2)) := by
  rw [PhiC]
  rfl

theorem continuous_vCoeffC (H : ℂ → 𝕄) (Φ : ℕ → ℂ → 𝕄) (m : ℕ) (z : ℂ) :
    Continuous (fun τ ↦ vCoeffC H Φ m z τ) := by
  unfold vCoeffC
  refine Continuous.add (Continuous.smul ?_ continuous_const)
    (continuous_finset_sum _ fun l _ ↦ Continuous.smul ?_ continuous_const)
  · exact Complex.continuous_ofReal.comp ((continuous_pow m).div_const _)
  · exact Complex.continuous_ofReal.comp ((continuous_pow (m - l)).div_const _)

theorem continuous_uCoeffC (H : ℂ → 𝕄) (Φ : ℕ → ℂ → 𝕄) (m : ℕ) (z : ℂ) :
    Continuous (fun τ ↦ uCoeffC H Φ m z τ) := by
  unfold uCoeffC conjH
  exact (((continuous_evol' _).comp continuous_neg).mul (continuous_vCoeffC H Φ m z)).mul
    (continuous_evol' _)

/-- `z ↦ v_m(z, τ)` is holomorphic where `H` and the `Φₗ` are. -/
theorem differentiableOn_vCoeffC {ρ : ℝ} {H : ℂ → 𝕄} {Φ : ℕ → ℂ → 𝕄}
    (hH : DifferentiableOn ℂ H (stripDom ρ)) (hΦ : ∀ l, DifferentiableOn ℂ (Φ l) (stripDom ρ))
    (m : ℕ) (τ : ℝ) : DifferentiableOn ℂ (fun z ↦ vCoeffC H Φ m z τ) (stripDom ρ) := by
  unfold vCoeffC
  exact ((differentiableOn_iteratedDeriv_stripDom hH m).const_smul
      (((τ ^ m / m.factorial : ℝ)) : ℂ)).add
    (DifferentiableOn.fun_sum fun l _ ↦
      (differentiableOn_iteratedDeriv_stripDom (hΦ l) (m - l)).const_smul
        (((τ ^ (m - l) / (m - l).factorial : ℝ)) : ℂ))

theorem differentiableOn_uCoeffC {ρ : ℝ} {H : ℂ → 𝕄} {Φ : ℕ → ℂ → 𝕄}
    (hH : DifferentiableOn ℂ H (stripDom ρ)) (hΦ : ∀ l, DifferentiableOn ℂ (Φ l) (stripDom ρ))
    (m : ℕ) (τ : ℝ) : DifferentiableOn ℂ (fun z ↦ uCoeffC H Φ m z τ) (stripDom ρ) := by
  unfold uCoeffC conjH
  exact ((differentiableOn_evol_comp hH (-τ)).mul (differentiableOn_vCoeffC hH hΦ m τ)).mul
    (differentiableOn_evol_comp hH τ)

/-- **Holomorphy of the Dyson coefficients** with bounds `‖g_m‖ ≤ M_m` only (no summability). -/
theorem differentiableOn_dysonG_param' {g : ℂ → ℕ → ℝ → 𝕄} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hgc : ∀ z ∈ Ω, ∀ m, Continuous (g z m))
    (hga : ∀ m, ∀ σ ∈ Icc (-1 / 2 : ℝ) (1 / 2), DifferentiableOn ℂ (fun z ↦ g z m σ) Ω)
    {M : ℕ → ℝ} (hM : ∀ z ∈ Ω, ∀ m, 1 ≤ m → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖g z m τ‖ ≤ M m) :
    ∀ q, ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), DifferentiableOn ℂ (fun z ↦ dysonG (g z) q τ) Ω := by
  have hM1 : ∀ z ∈ Ω, ∀ m, 1 ≤ m → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖g z m τ‖ * 1 ^ m ≤ M m :=
    fun z hz m hm τ hτ ↦ by rw [one_pow, mul_one]; exact hM z hz m hm τ hτ
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    cases q with
    | zero =>
      intro τ _
      simp only [dysonG_zero]
      exact differentiableOn_const _
    | succ q =>
      intro τ hτ
      have hτ' : -1 / 2 ≤ τ := hτ.1
      simp only [dysonG_succ]
      refine DifferentiableOn.fun_const_smul ?_ (-I)
      refine differentiableOn_intervalIntegral_param hΩ hτ' (fun z hz ↦ ?_) (fun σ hσ ↦ ?_)
        (M := ∑ m ∈ Finset.range (q + 1), |M (m + 1)| * |dysonMaj M (q - m)|)
        (fun z hz σ hσ ↦ ?_)
      · exact (continuous_finset_sum _ fun m _ ↦ (hgc z hz (m + 1)).mul
          (continuous_dysonG (hgc z hz) (q - m))).continuousOn
      · have hσ' : σ ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨hσ.1, hσ.2.trans hτ.2⟩
        exact DifferentiableOn.fun_sum fun m hm ↦ (hga (m + 1) σ hσ').mul
          (ih (q - m) (by have := Finset.mem_range.mp hm; omega) σ hσ')
      · have hσ' : σ ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨hσ.1, hσ.2.trans hτ.2⟩
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
        have h1 := hM z hz (m + 1) (by omega) σ hσ'
        have h2 := norm_dysonG_mul_pow_le (hgc z hz) zero_le_one (hM1 z hz) (q - m) σ hσ'
        rw [one_pow, mul_one] at h2
        exact (norm_mul_le _ _).trans (mul_le_mul (h1.trans (le_abs_self _))
          (h2.trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _))

/-! ## The weighted bounds -/

/-- The weighted bound on `v_m`. -/
theorem norm_vCoeffC_mul_pow_le {H : ℂ → 𝕄} {Φ : ℕ → ℂ → 𝕄} {m : ℕ} {z : ℂ} {τ : ℝ} {t A : ℝ}
    {ν : ℕ → ℝ} (hτ : |τ| ≤ 1 / 2) (ht : 0 ≤ t) (hA : 0 ≤ A)
    (hHm : ‖iteratedDeriv m H z‖ * t ^ m ≤ A * Real.exp 1 ^ m * m.factorial)
    (hΦ : ∀ l ∈ Finset.Icc 1 m,
      ‖iteratedDeriv (m - l) (Φ l) z‖ * t ^ m ≤ Real.exp 1 ^ (m - l) * m.factorial * ν l) :
    ‖vCoeffC H Φ m z τ‖ * t ^ m ≤ m.factorial * (A * (Real.exp 1 / 2) ^ m +
      ∑ l ∈ Finset.Icc 1 m, (Real.exp 1 / 2) ^ (m - l) / (m - l).factorial * ν l) := by
  have htm : 0 ≤ t ^ m := pow_nonneg ht m
  have hcoef : ∀ k : ℕ, ‖(((τ ^ k / k.factorial : ℝ)) : ℂ)‖ ≤ (1 / 2) ^ k / k.factorial := by
    intro k
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    gcongr
  have hfac : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m)
  unfold vCoeffC
  -- the `H` term
  have hT0 : ‖(((τ ^ m / m.factorial : ℝ)) : ℂ) • iteratedDeriv m H z‖ * t ^ m ≤
      m.factorial * (A * (Real.exp 1 / 2) ^ m) := by
    rw [norm_smul, mul_assoc]
    calc ‖(((τ ^ m / m.factorial : ℝ)) : ℂ)‖ * (‖iteratedDeriv m H z‖ * t ^ m)
        ≤ ((1 / 2) ^ m / m.factorial) * (A * Real.exp 1 ^ m * m.factorial) :=
          mul_le_mul (hcoef m) hHm (by positivity) (by positivity)
      _ = (1 / 2) ^ m * (A * Real.exp 1 ^ m) * ((m.factorial : ℝ) / m.factorial) := by ring
      _ = A * (Real.exp 1 / 2) ^ m := by
          rw [div_self (by positivity), mul_one, div_pow, div_pow, one_pow]; ring
      _ ≤ m.factorial * (A * (Real.exp 1 / 2) ^ m) := by
          have : 0 ≤ A * (Real.exp 1 / 2) ^ m := by positivity
          nlinarith
  -- the `Φ` terms
  have hTl : ∀ l ∈ Finset.Icc 1 m,
      ‖(((τ ^ (m - l) / (m - l).factorial : ℝ)) : ℂ) • iteratedDeriv (m - l) (Φ l) z‖ * t ^ m ≤
        m.factorial * ((Real.exp 1 / 2) ^ (m - l) / (m - l).factorial * ν l) := by
    intro l hl
    have h := hΦ l hl
    have h0 : 0 ≤ Real.exp 1 ^ (m - l) * m.factorial * ν l :=
      (mul_nonneg (norm_nonneg _) htm).trans h
    rw [norm_smul, mul_assoc]
    calc ‖(((τ ^ (m - l) / (m - l).factorial : ℝ)) : ℂ)‖ *
          (‖iteratedDeriv (m - l) (Φ l) z‖ * t ^ m)
        ≤ ((1 / 2) ^ (m - l) / (m - l).factorial) * (Real.exp 1 ^ (m - l) * m.factorial * ν l) :=
          mul_le_mul (hcoef (m - l)) h (by positivity) (by positivity)
      _ = m.factorial * ((Real.exp 1 / 2) ^ (m - l) / (m - l).factorial * ν l) := by
          rw [div_pow, div_pow, one_pow]; ring
  calc ‖(((τ ^ m / m.factorial : ℝ)) : ℂ) • iteratedDeriv m H z +
        ∑ l ∈ Finset.Icc 1 m,
          (((τ ^ (m - l) / (m - l).factorial : ℝ)) : ℂ) • iteratedDeriv (m - l) (Φ l) z‖ * t ^ m
      ≤ (‖(((τ ^ m / m.factorial : ℝ)) : ℂ) • iteratedDeriv m H z‖ +
        ∑ l ∈ Finset.Icc 1 m,
          ‖(((τ ^ (m - l) / (m - l).factorial : ℝ)) : ℂ) • iteratedDeriv (m - l) (Φ l) z‖) * t ^ m := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
    _ = ‖(((τ ^ m / m.factorial : ℝ)) : ℂ) • iteratedDeriv m H z‖ * t ^ m +
        ∑ l ∈ Finset.Icc 1 m,
          ‖(((τ ^ (m - l) / (m - l).factorial : ℝ)) : ℂ) • iteratedDeriv (m - l) (Φ l) z‖ * t ^ m := by
        rw [add_mul, Finset.sum_mul]
    _ ≤ m.factorial * (A * (Real.exp 1 / 2) ^ m) +
        ∑ l ∈ Finset.Icc 1 m, m.factorial * ((Real.exp 1 / 2) ^ (m - l) / (m - l).factorial * ν l) :=
        add_le_add hT0 (Finset.sum_le_sum hTl)
    _ = m.factorial * (A * (Real.exp 1 / 2) ^ m +
        ∑ l ∈ Finset.Icc 1 m, (Real.exp 1 / 2) ^ (m - l) / (m - l).factorial * ν l) := by
        rw [← Finset.mul_sum, mul_add]

section Main

variable {ρ h w' : ℝ} {H : ℂ → Matrix (Fin d) (Fin d) ℂ}

/-- Nagumo's lemma for `H`: `‖H^{(m)}(z)‖ δ(z)^m ≤ ρh e^m m!` for `m ≥ 1`. -/
theorem norm_iteratedDeriv_H_mul_pow_le (hh : 0 ≤ h) (hHan : DifferentiableOn ℂ H (stripDom ρ))
    (hH' : ∀ z ∈ stripDom ρ, ‖deriv H z‖ ≤ h) {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : z ∈ stripDom ρ) :
    ‖iteratedDeriv m H z‖ * nagDist ρ z ^ m ≤ ρ * h * Real.exp 1 ^ m * m.factorial := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have hδ := nagDist_pos hz
  have hδρ := nagDist_le ρ z
  have hρ : 0 < ρ := hδ.trans_le hδρ
  have hN := norm_iteratedDeriv_mul_nagDist_le (p := 0) (hHan.deriv (isOpen_stripDom ρ)) hh
    (fun w hw ↦ by rw [pow_zero, mul_one]; exact hH' w hw) j hz
  rw [zero_add, Nat.factorial_zero, Nat.cast_one, div_one] at hN
  rw [iteratedDeriv_succ', pow_succ]
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hfac : (j.factorial : ℝ) ≤ (j + 1).factorial := by exact_mod_cast Nat.factorial_le (by omega)
  have hN0 : 0 ≤ ‖iteratedDeriv j (deriv H) z‖ * nagDist ρ z ^ j :=
    mul_nonneg (norm_nonneg _) (pow_nonneg hδ.le j)
  calc ‖iteratedDeriv j (deriv H) z‖ * (nagDist ρ z ^ j * nagDist ρ z)
      = (‖iteratedDeriv j (deriv H) z‖ * nagDist ρ z ^ j) * nagDist ρ z := by ring
    _ ≤ (Real.exp 1 ^ j * j.factorial * h) * ρ := mul_le_mul hN hδρ hδ.le (by positivity)
    _ ≤ ρ * h * Real.exp 1 ^ (j + 1) * (j + 1).factorial := by
        rw [pow_succ]
        have h1 : 0 ≤ ρ * h * Real.exp 1 ^ j := by positivity
        have h2 : (j.factorial : ℝ) * 1 ≤ (j + 1).factorial * Real.exp 1 :=
          mul_le_mul hfac he zero_le_one (by positivity)
        nlinarith

/-- **The Gevrey bound for the complex corrections** (Nagumo form). Under the hypotheses of Theorem `exp`,
every `Φₙ = PhiC H n` is analytic on `D(ρ)` and `‖Φₙ(z)‖ δ(z)ⁿ ≤ n! νₙ` there, with `δ = nagDist ρ`,
`ν = gevNu γ (ρh) κ̂(w')`, `γ = e^{ρh}`. -/
theorem PhiC_gevrey [NeZero d] (hρ : 0 < ρ) (hh : 0 ≤ h) (hw'0 : 0 ≤ w') (hw' : w' < 2 * π)
    (hHan : DifferentiableOn ℂ H (stripDom ρ))
    (hHsym : ∀ z ∈ stripDom ρ, star (H (starRingEnd ℂ z)) = H z)
    (hH' : ∀ z ∈ stripDom ρ, ‖deriv H z‖ ≤ h) (hwidth : ∀ z ∈ stripDom ρ, ‖adL (H z)‖ ≤ w') :
    ∀ n, DifferentiableOn ℂ (PhiC H n) (stripDom ρ) ∧
      ∀ z ∈ stripDom ρ, ‖PhiC H n z‖ * nagDist ρ z ^ n ≤
        n.factorial * gevNu (Real.exp (ρ * h)) (ρ * h) (khatScalar w') n := by
  set γ := Real.exp (ρ * h) with hγdef
  set κ := khatScalar w' with hκdef
  have hγ0 : 0 ≤ γ := (Real.exp_pos _).le
  have hκ0 : 0 ≤ κ := by
    rw [hκdef]; unfold khatScalar scalarSeries
    exact tsum_nonneg fun n ↦ mul_nonneg (khatCoeff_nonneg n) (pow_nonneg hw'0 n)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      refine ⟨?_, fun z _ ↦ ?_⟩
      · have : PhiC H 0 = fun _ ↦ 0 := funext fun z ↦ PhiC_zero H z
        rw [this]; exact differentiableOn_const _
      · rw [PhiC_zero, norm_zero, zero_mul, gevNu_zero, mul_zero]
    | succ n =>
      set Φ' := truncPhiC H (n + 1) with hΦ'def
      set ν' : ℕ → ℝ := fun l ↦ if l < n + 1 then gevNu γ (ρ * h) κ l else 0 with hν'def
      have hc0 : 0 ≤ ρ * h := mul_nonneg hρ.le hh
      have hν'0 : ∀ l, 0 ≤ ν' l := by
        intro l
        show 0 ≤ (if l < n + 1 then gevNu γ (ρ * h) κ l else 0)
        split_ifs
        · exact gevNu_nonneg hγ0 hc0 hκ0 l
        · exact le_rfl
      have hΦ'an : ∀ l, DifferentiableOn ℂ (Φ' l) (stripDom ρ) := by
        intro l
        by_cases hl : l < n + 1
        · have : Φ' l = PhiC H l := by simp only [hΦ'def, truncPhiC, hl, if_true]
          rw [this]; exact (ih l hl).1
        · have : Φ' l = fun _ ↦ 0 := by simp only [hΦ'def, truncPhiC, hl, if_false]; rfl
          rw [this]; exact differentiableOn_const _
      have hΦ'b : ∀ l, ∀ z ∈ stripDom ρ, ‖Φ' l z‖ * nagDist ρ z ^ l ≤ l.factorial * ν' l := by
        intro l z hz
        by_cases hl : l < n + 1
        · have h1 : Φ' l = PhiC H l := by simp only [hΦ'def, truncPhiC, hl, if_true]
          have h2 : ν' l = gevNu γ (ρ * h) κ l := by simp only [hν'def, hl, if_true]
          rw [h1, h2]; exact (ih l hl).2 z hz
        · have h1 : Φ' l z = 0 := by simp only [hΦ'def, truncPhiC, hl, if_false]; rfl
          rw [h1, norm_zero, zero_mul]
          exact mul_nonneg (by positivity) (hν'0 l)
      -- Nagumo: `‖Φₗ^{(m-l)}‖ δ^m ≤ e^{m-l} m! νₗ`
      have hΦder : ∀ z ∈ stripDom ρ, ∀ m, ∀ l ∈ Finset.Icc 1 m,
          ‖iteratedDeriv (m - l) (Φ' l) z‖ * nagDist ρ z ^ m ≤
            Real.exp 1 ^ (m - l) * m.factorial * ν' l := by
        intro z hz m l hl
        have hlm := (Finset.mem_Icc.mp hl).2
        have hN := norm_iteratedDeriv_mul_nagDist_le (hΦ'an l)
          (mul_nonneg (by positivity) (hν'0 l)) (hΦ'b l) (m - l) hz
        rw [show l + (m - l) = m by omega] at hN
        refine hN.trans (le_of_eq ?_)
        have hl0 : (l.factorial : ℝ) ≠ 0 := by positivity
        field_simp
      -- the generator bounds `‖u_m‖ δ^m ≤ m! g_m`
      have hu : ∀ z ∈ stripDom ρ, ∀ m, 1 ≤ m → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
          ‖uCoeffC H Φ' m z τ‖ * nagDist ρ z ^ m ≤ m.factorial * gevG γ (ρ * h) ν' m := by
        intro z hz m hm τ hτ
        have hτ' : |τ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hτ.1], hτ.2⟩
        have hδ := nagDist_pos hz
        have hv := norm_vCoeffC_mul_pow_le (Φ := Φ') (ν := ν') hτ' hδ.le hc0
          (norm_iteratedDeriv_H_mul_pow_le hh hHan hH' hm hz) (hΦder z hz m)
        have hconj := norm_conjH_le_gamma hh hHan hHsym hH' hz (vCoeffC H Φ' m z τ) hτ'
        unfold uCoeffC
        calc ‖conjH (H z) (vCoeffC H Φ' m z τ) τ‖ * nagDist ρ z ^ m
            ≤ (γ * ‖vCoeffC H Φ' m z τ‖) * nagDist ρ z ^ m :=
              mul_le_mul_of_nonneg_right hconj (pow_nonneg hδ.le m)
          _ = γ * (‖vCoeffC H Φ' m z τ‖ * nagDist ρ z ^ m) := by ring
          _ ≤ γ * (m.factorial * (ρ * h * (Real.exp 1 / 2) ^ m +
                ∑ l ∈ Finset.Icc 1 m, (Real.exp 1 / 2) ^ (m - l) / (m - l).factorial * ν' l)) :=
              mul_le_mul_of_nonneg_left hv hγ0
          _ = m.factorial * gevG γ (ρ * h) ν' m := by unfold gevG; ring
      have hG0 : ∀ m, 1 ≤ m → 0 ≤ (m.factorial : ℝ) * gevG γ (ρ * h) ν' m := fun m _ ↦
        mul_nonneg (by positivity) (gevG_nonneg hγ0 hc0 hν'0 m)
      have hhalf : (1 / 2 : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by norm_num
      -- the Dyson coefficient `c_{n+1}`
      have hc : ∀ z ∈ stripDom ρ,
          ‖dysonG (fun m τ ↦ uCoeffC H Φ' m z τ) (n + 1) (1 / 2)‖ * nagDist ρ z ^ (n + 1) ≤
            (n + 1).factorial * dysonMaj (gevG γ (ρ * h) ν') (n + 1) := by
        intro z hz
        exact (norm_dysonG_mul_pow_le (fun m ↦ continuous_uCoeffC H Φ' m z) (nagDist_pos hz).le
          (G := fun m ↦ m.factorial * gevG γ (ρ * h) ν' m) (hu z hz) (n + 1) (1 / 2) hhalf).trans
          (dysonMaj_le_factorial hG0 (fun m _ ↦ le_rfl) (n + 1))
      have hfun : PhiC H (n + 1) = fun z ↦ (-I) • khatOp (H z)
          (dysonG (fun m τ ↦ uCoeffC H Φ' m z τ) (n + 1) (1 / 2)) :=
        funext fun z ↦ PhiC_succ H n z
      refine ⟨?_, fun z hz ↦ ?_⟩
      · -- analyticity, locally on `D(ρ - η)`, `η = δ(z₀)/2`
        intro z₀ hz₀
        have hδ₀ := nagDist_pos hz₀
        set η := nagDist ρ z₀ / 2 with hηdef
        have hη : 0 < η := by positivity
        have hz₀Ω : z₀ ∈ stripDom (ρ - η) := by
          rw [mem_stripDom]
          have : nagDist ρ z₀ = ρ - infDist z₀ unitSegment := rfl
          linarith
        have hΩD : stripDom (ρ - η) ⊆ stripDom ρ := stripDom_mono (by linarith)
        have hηΩ : ∀ z ∈ stripDom (ρ - η), η ≤ nagDist ρ z := by
          intro z hz
          have h1 := mem_stripDom.mp hz
          have : nagDist ρ z = ρ - infDist z unitSegment := rfl
          linarith
        set M : ℕ → ℝ := fun m ↦ m.factorial * gevG γ (ρ * h) ν' m / η ^ m with hMdef
        have hMΩ : ∀ z ∈ stripDom (ρ - η), ∀ m, 1 ≤ m → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
            ‖uCoeffC H Φ' m z τ‖ ≤ M m := by
          intro z hz m hm τ hτ
          rw [hMdef, le_div_iff₀ (pow_pos hη m)]
          refine le_trans ?_ (hu z (hΩD hz) m hm τ hτ)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη.le (hηΩ z hz) m) (norm_nonneg _)
        have hdy := differentiableOn_dysonG_param' (isOpen_stripDom (ρ - η))
          (g := fun z m τ ↦ uCoeffC H Φ' m z τ) (fun z _ m ↦ continuous_uCoeffC H Φ' m z)
          (fun m σ _ ↦ (differentiableOn_uCoeffC hHan hΦ'an m σ).mono hΩD) hMΩ (n + 1) (1 / 2) hhalf
        have hcb : ∀ z ∈ stripDom (ρ - η),
            ‖dysonG (fun m τ ↦ uCoeffC H Φ' m z τ) (n + 1) (1 / 2)‖ ≤ dysonMaj M (n + 1) := by
          intro z hz
          have := norm_dysonG_mul_pow_le (fun m ↦ continuous_uCoeffC H Φ' m z) zero_le_one
            (G := M) (fun m hm τ hτ ↦ by rw [one_pow, mul_one]; exact hMΩ z hz m hm τ hτ)
            (n + 1) (1 / 2) hhalf
          rwa [one_pow, mul_one] at this
        have hk := differentiableOn_khatOp_param (isOpen_stripDom (ρ - η)) (hHan.mono hΩD) hdy
          hw'0 hw' (fun z hz ↦ hwidth z (hΩD hz)) hcb
        have hdiff : DifferentiableOn ℂ (PhiC H (n + 1)) (stripDom (ρ - η)) := by
          rw [hfun]; exact hk.const_smul (-I)
        exact (hdiff.differentiableAt ((isOpen_stripDom _).mem_nhds hz₀Ω)).differentiableWithinAt
      · -- the bound
        rw [PhiC_succ, norm_smul, norm_neg, Complex.norm_I, one_mul, gevNu_succ]
        have hk := norm_khatOp_le (hwidth z hz) hw'
          (dysonG (fun m τ ↦ uCoeffC H Φ' m z τ) (n + 1) (1 / 2))
        have hδ := nagDist_pos hz
        calc ‖khatOp (H z) (dysonG (fun m τ ↦ uCoeffC H (truncPhiC H (n + 1)) m z τ) (n + 1) (1 / 2))‖ *
              nagDist ρ z ^ (n + 1)
            ≤ (κ * ‖dysonG (fun m τ ↦ uCoeffC H Φ' m z τ) (n + 1) (1 / 2)‖) *
                nagDist ρ z ^ (n + 1) := mul_le_mul_of_nonneg_right hk (pow_nonneg hδ.le _)
          _ = κ * (‖dysonG (fun m τ ↦ uCoeffC H Φ' m z τ) (n + 1) (1 / 2)‖ *
                nagDist ρ z ^ (n + 1)) := by ring
          _ ≤ κ * ((n + 1).factorial * dysonMaj (gevG γ (ρ * h) ν') (n + 1)) :=
              mul_le_mul_of_nonneg_left (hc z hz) hκ0
          _ = (n + 1).factorial * (κ * dysonMaj (gevG γ (ρ * h) ν') (n + 1)) := by ring

end Main

end RoundedClocksExt
