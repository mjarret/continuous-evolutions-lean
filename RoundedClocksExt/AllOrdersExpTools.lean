/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersCell
public import Mathlib.Analysis.Complex.Liouville

/-!
# Theorem `exp` (exponentially small remainders): tools

Section 3 of `analysis/higher-order/allorders.tex` works on the complex domains
`D(ρ) = {z : dist(z, [0,1]) < ρ}` and proves Theorem `exp` by a quasi-Newton iteration on a nested family
of such domains. This file provides the domain-independent ingredients of that proof:

* the domains `stripDom ρ` (open, nested, containing `[0,1]`, with `ball z δ ⊆ D(ρ)` for `z ∈ D(ρ - δ)`);
* **Cauchy's estimate with margin `δ`** (`norm_deriv_le_of_stripDom`): an analytic `E : ℂ → F` on `D(ρ)` with
  `sup_{D(ρ)} ‖E‖ ≤ S` has `‖E'‖ ≤ S/δ` on `D(ρ - δ)` — the step "Cauchy's estimate with margin `δ` gives
  `sup ‖δE'‖ ≤ sup ‖δE‖/δ`" of the proof;
* the **iteration** (`iteration_bootstrap`): a sequence of defects whose step ratio is at most `θ` as long as the
  previous defects are geometrically small satisfies `d_j ≤ d₀ θ^j`; and the **parameter bookkeeping**
  (`exp_params`) for `n = ⌊ρ₀/(2eγκ̂'ε)⌋` steps with margin `δ = ρ₀/(2n)`: `γκ̂'ε/(2δ) ≤ 1/(2e)`, the domains
  stay `⊃ D(ρ₀/4)` (`n(ε/2 + δ) ≤ ¾ρ₀`), and `e^{-n} ≤ e · e^{-cT}` with `c = ρ₀/(2eγκ̂')`, `T = 1/ε`.

The remaining ingredients (the cell propagator of the complex-analytic generator, the Duhamel step and the
Hermitian part) are not formalized here; see `analysis/autopilot/AO-STATE.md`.
-/

@[expose] public section

open scoped Topology
open Set Metric Filter

noncomputable section

namespace RoundedClocksExt

/-! ## The domains `D(ρ)` -/

/-- The segment `[0,1]` as a subset of `ℂ`. -/
def unitSegment : Set ℂ := (fun x : ℝ ↦ (x : ℂ)) '' Icc 0 1

/-- The domain `D(ρ) = {z ∈ ℂ : dist(z, [0,1]) < ρ}` of Section 3. -/
def stripDom (ρ : ℝ) : Set ℂ := {z | infDist z unitSegment < ρ}

theorem mem_stripDom {ρ : ℝ} {z : ℂ} : z ∈ stripDom ρ ↔ infDist z unitSegment < ρ := Iff.rfl

theorem isOpen_stripDom (ρ : ℝ) : IsOpen (stripDom ρ) :=
  isOpen_lt (continuous_infDist_pt _) continuous_const

theorem stripDom_mono {ρ ρ' : ℝ} (h : ρ ≤ ρ') : stripDom ρ ⊆ stripDom ρ' :=
  fun _ hz ↦ lt_of_lt_of_le hz h

theorem ofReal_mem_stripDom {ρ : ℝ} (hρ : 0 < ρ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (x : ℂ) ∈ stripDom ρ := by
  rw [mem_stripDom, infDist_zero_of_mem (show (x : ℂ) ∈ unitSegment from mem_image_of_mem _ hx)]
  exact hρ

/-- Shrinking the domain by `δ` leaves room for a ball of radius `δ`. -/
theorem ball_subset_stripDom {ρ δ : ℝ} {z : ℂ} (hz : z ∈ stripDom (ρ - δ)) :
    ball z δ ⊆ stripDom ρ := by
  intro w hw
  rw [mem_stripDom]
  have h1 : infDist w unitSegment ≤ infDist z unitSegment + dist w z := infDist_le_infDist_add_dist
  have h2 : dist w z < δ := mem_ball.mp hw
  have h3 : infDist z unitSegment < ρ - δ := hz
  linarith

theorem closedBall_subset_stripDom {ρ δ r : ℝ} {z : ℂ} (hz : z ∈ stripDom (ρ - δ)) (hr : r < δ) :
    closedBall z r ⊆ stripDom ρ := fun _ hw ↦
  ball_subset_stripDom hz (mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hw) hr))

/-! ## Cauchy's estimate with margin -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **Cauchy's estimate with margin `δ`:** if `E` is analytic on `D(ρ)` with `‖E‖ ≤ S` there, then
`‖E'‖ ≤ S/δ` on `D(ρ - δ)`. -/
theorem norm_deriv_le_of_stripDom {ρ δ S : ℝ} (hδ : 0 < δ) {E : ℂ → F}
    (hE : DifferentiableOn ℂ E (stripDom ρ)) (hb : ∀ z ∈ stripDom ρ, ‖E z‖ ≤ S) {z : ℂ}
    (hz : z ∈ stripDom (ρ - δ)) : ‖deriv E z‖ ≤ S / δ := by
  -- the estimate on every smaller radius
  have hr : ∀ r : ℝ, 0 < r → r < δ → ‖deriv E z‖ ≤ S / r := by
    intro r hr0 hrδ
    have hsub : closedBall z r ⊆ stripDom ρ := closedBall_subset_stripDom hz hrδ
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr0 (hE.diffContOnCl_ball hsub)
      fun w hw ↦ hb w (hsub (sphere_subset_closedBall hw))
  -- and the limit `r → δ⁻`
  have hlim : Tendsto (fun r : ℝ ↦ S / r) (𝓝[<] δ) (𝓝 (S / δ)) :=
    (tendsto_const_nhds.div tendsto_id hδ.ne').mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (half_lt_self hδ)] with r hr'
  exact hr r (by linarith [hr'.1]) hr'.2

/-! ## The iteration -/

/-- **The bootstrap iteration:** if `d_{j+1} ≤ θ d_j` holds whenever the previous defects satisfy
`d_i ≤ d₀ θ^i` (`i ≤ j`), then `d_j ≤ d₀ θ^j` for all `j ≤ n`. -/
theorem iteration_bootstrap {d : ℕ → ℝ} {θ : ℝ} {n : ℕ} (hθ : 0 ≤ θ)
    (hstep : ∀ j < n, (∀ i ≤ j, d i ≤ d 0 * θ ^ i) → d (j + 1) ≤ θ * d j) :
    ∀ j ≤ n, d j ≤ d 0 * θ ^ j := by
  -- strong form: all `i ≤ j` at once
  have key : ∀ j ≤ n, ∀ i ≤ j, d i ≤ d 0 * θ ^ i := by
    intro j
    induction j with
    | zero =>
      intro _ i hi
      obtain rfl : i = 0 := Nat.le_zero.mp hi
      simp
    | succ j ih =>
      intro hjn i hi
      have hprev := ih (by omega)
      rcases Nat.lt_or_ge i (j + 1) with hlt | hge
      · exact hprev i (by omega)
      · obtain rfl : i = j + 1 := le_antisymm hi hge
        calc d (j + 1) ≤ θ * d j := hstep j (by omega) hprev
          _ ≤ θ * (d 0 * θ ^ j) := mul_le_mul_of_nonneg_left (hprev j le_rfl) hθ
          _ = d 0 * θ ^ (j + 1) := by ring
  exact fun j hj ↦ key j hj j le_rfl

/-- **The parameters of Theorem `exp`:** with `n = ⌊ρ₀/(2eγκε)⌋ ≥ 1` steps and margin `δ = ρ₀/(2n)`
(`γ, κ ≥ 1`), one has `γκε/(2δ) ≤ 1/(2e)`, the domains stay `⊃ D(ρ₀/4)` (`n(ε/2 + δ) ≤ ¾ρ₀`), and
`e^{-n} ≤ e · exp(-(ρ₀/(2eγκ)) · (1/ε))`. -/
theorem exp_params {ρ₀ γ κ ε : ℝ} (hρ₀ : 0 < ρ₀) (hγ : 1 ≤ γ) (hκ : 1 ≤ κ) (hε : 0 < ε)
    (hn1 : 1 ≤ ρ₀ / (2 * Real.exp 1 * γ * κ * ε)) :
    let n : ℕ := ⌊ρ₀ / (2 * Real.exp 1 * γ * κ * ε)⌋₊
    let δ : ℝ := ρ₀ / (2 * n)
    1 ≤ n ∧ γ * κ * ε / (2 * δ) ≤ 1 / (2 * Real.exp 1) ∧ n * (ε / 2 + δ) ≤ 3 / 4 * ρ₀ ∧
      (Real.exp 1)⁻¹ ^ n ≤ Real.exp 1 * Real.exp (-(ρ₀ / (2 * Real.exp 1 * γ * κ)) * (1 / ε)) := by
  intro n δ
  have he : 1 < Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  set x : ℝ := ρ₀ / (2 * Real.exp 1 * γ * κ * ε) with hxdef
  have hx0 : 0 ≤ x := by rw [hxdef]; positivity
  have hnx : (n : ℝ) ≤ x := Nat.floor_le hx0
  have hxn : x < n + 1 := Nat.lt_floor_add_one x
  have hn1' : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have : (n : ℝ) = 0 := by exact_mod_cast h0
    linarith)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1'
  have hδdef : δ = ρ₀ / (2 * n) := rfl
  have hδpos : 0 < δ := by rw [hδdef]; positivity
  refine ⟨hn1', ?_, ?_, ?_⟩
  · -- `γκε/(2δ) = γκε n/ρ₀ ≤ 1/(2e)` since `n ≤ x = ρ₀/(2eγκε)`
    have h1 : γ * κ * ε / (2 * δ) = γ * κ * ε * n / ρ₀ := by
      rw [hδdef]; field_simp
    rw [h1, div_le_div_iff₀ hρ₀ (by positivity)]
    have h2 : γ * κ * ε * x = ρ₀ / (2 * Real.exp 1) := by
      rw [hxdef]; field_simp
    calc γ * κ * ε * n * (2 * Real.exp 1) ≤ γ * κ * ε * x * (2 * Real.exp 1) := by
          gcongr
      _ = 1 * ρ₀ := by rw [h2]; field_simp
  · -- `n ε/2 ≤ ρ₀/(4eγκ) ≤ ρ₀/4` and `n δ = ρ₀/2`
    have h1 : (n : ℝ) * δ = ρ₀ / 2 := by rw [hδdef]; field_simp
    have h2 : (n : ℝ) * (ε / 2) ≤ ρ₀ / 4 := by
      have hx' : x * (ε / 2) = ρ₀ / (4 * Real.exp 1 * γ * κ) := by
        rw [hxdef]; field_simp; ring
      calc (n : ℝ) * (ε / 2) ≤ x * (ε / 2) := by gcongr
        _ = ρ₀ / (4 * Real.exp 1 * γ * κ) := hx'
        _ ≤ ρ₀ / 4 := by
            apply div_le_div_of_nonneg_left hρ₀.le (by norm_num)
            nlinarith [mul_nonneg (sub_nonneg.mpr hγ) (sub_nonneg.mpr hκ), he, hγ, hκ,
              mul_nonneg (sub_nonneg.mpr he.le) (sub_nonneg.mpr hγ),
              mul_nonneg (mul_nonneg (sub_nonneg.mpr he.le) (sub_nonneg.mpr hγ)) (sub_nonneg.mpr hκ)]
    calc (n : ℝ) * (ε / 2 + δ) = n * (ε / 2) + n * δ := by ring
      _ ≤ ρ₀ / 4 + ρ₀ / 2 := by rw [h1]; gcongr
      _ = 3 / 4 * ρ₀ := by ring
  · -- `e^{-n} ≤ e^{1 - x} = e · e^{-cT}`
    have hc : -(ρ₀ / (2 * Real.exp 1 * γ * κ)) * (1 / ε) = -x := by
      rw [hxdef]; field_simp
    rw [hc, inv_pow, ← Real.exp_nat_mul, ← Real.exp_add]
    rw [inv_le_iff_one_le_mul₀' (Real.exp_pos _), ← Real.exp_add]
    apply Real.one_le_exp
    simp only [mul_one]
    linarith

/-! ## The Hermitian part `G^h(z) = ½(G(z) + G(z̄)†)` -/

section HermitianPart

open scoped Matrix.Norms.L2Operator
open Matrix

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `z ↦ G(z̄)†` is holomorphic where `G` is (a conjugate-linear map composed with a conjugate-linear one). -/
theorem hasDerivAt_star_comp_conj {G : ℂ → 𝕄} {z : ℂ} {G' : 𝕄}
    (hG : HasDerivAt G G' (starRingEnd ℂ z)) :
    HasDerivAt (fun w ↦ star (G (starRingEnd ℂ w))) (star G') z := by
  rw [hasDerivAt_iff_isLittleO] at hG ⊢
  have h := hG.comp_tendsto (Complex.continuous_conj.tendsto z)
  rw [← Asymptotics.isLittleO_norm_norm] at h ⊢
  refine h.congr (fun w ↦ ?_) (fun w ↦ ?_)
  · simp only [Function.comp]
    rw [← norm_star (star (G (starRingEnd ℂ w)) - star (G (starRingEnd ℂ z)) - (w - z) • star G')]
    congr 1
    simp only [star_sub, star_smul, star_star, Complex.star_def]
  · simp only [Function.comp]
    rw [← map_sub, Complex.norm_conj]

/-- The symmetric domains: `z ∈ D(ρ) ⇒ z̄ ∈ D(ρ)`. -/
theorem conj_mem_stripDom {ρ : ℝ} {z : ℂ} (hz : z ∈ stripDom ρ) : starRingEnd ℂ z ∈ stripDom ρ := by
  rw [mem_stripDom] at hz ⊢
  have himg : (starRingEnd ℂ) '' unitSegment = unitSegment := by
    ext w
    simp only [unitSegment, mem_image]
    constructor
    · rintro ⟨v, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, (Complex.conj_ofReal x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, ⟨x, hx, rfl⟩, Complex.conj_ofReal x⟩
  rw [← himg, infDist_image Complex.isometry_conj]
  exact hz

/-- The Hermitian part `G^h(z) = ½(G(z) + G(z̄)†)` of Theorem `exp`'s proof. -/
def hermPart (G : ℂ → 𝕄) (z : ℂ) : 𝕄 := (2⁻¹ : ℝ) • (G z + star (G (starRingEnd ℂ z)))

/-- `G^h` is analytic on `D(ρ)` when `G` is. -/
theorem differentiableOn_hermPart {ρ : ℝ} {G : ℂ → 𝕄} (hG : DifferentiableOn ℂ G (stripDom ρ)) :
    DifferentiableOn ℂ (hermPart G) (stripDom ρ) := by
  intro z hz
  have h1 : DifferentiableAt ℂ G z := hG.differentiableAt ((isOpen_stripDom ρ).mem_nhds hz)
  have h2 : DifferentiableAt ℂ G (starRingEnd ℂ z) :=
    hG.differentiableAt ((isOpen_stripDom ρ).mem_nhds (conj_mem_stripDom hz))
  have h3 : DifferentiableAt ℂ (fun w ↦ star (G (starRingEnd ℂ w))) z :=
    (hasDerivAt_star_comp_conj h2.hasDerivAt).differentiableAt
  exact ((h1.add h3).const_smul (2⁻¹ : ℝ)).differentiableWithinAt

/-- `G^h` is Hermitian on the reals. -/
theorem hermPart_isHermitian (G : ℂ → 𝕄) (x : ℝ) : (hermPart G x).IsHermitian := by
  unfold hermPart
  rw [Complex.conj_ofReal]
  show ((2⁻¹ : ℝ) • (G x + star (G x)))ᴴ = (2⁻¹ : ℝ) • (G x + star (G x))
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose, add_comm, star_trivial]

end HermitianPart

end RoundedClocksExt
