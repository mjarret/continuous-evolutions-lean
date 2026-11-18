/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import Killing.Resolvent

/-!
# The superadiabatic hierarchy: leading term, existence, frame

`Killing.superadiabatic` takes the hierarchy `i[Λ, B_0] = −X`, `i[Λ, B_{m+1}] = −(X B_m + Ḃ_m)` as a hypothesis.
This file discharges it and reads off what it says.

* `hierarchy_support`, `hierarchy_leading` (algebra, any solution). Let `ρ` be a transition-distance potential
  from the starting level `i` (`ρ i = 0`, and one step of `X` raises `ρ` by at most one). Then `B_m` does not reach
  past distance `m + 1`, and on the sphere `ρ = m + 1` its entry is the resolvent transition element
  `((i R_i X)^{m+1})_{l i}`, `R_i = (Λ − λ_i)^{-1}` off `i`. Only the gaps `λ_l − λ_i` from the starting level
  enter, and the gauge freedom (diagonals of the `B_m`) drops out.
* `hierarchy_exists` (calculus). For a smooth simple spectrum and a smooth connection with zero diagonal (parallel
  transport), the explicit recursion `hierB` solves the hierarchy at every order with smooth `B_m`. The diagonal of
  each `B_m` is the primitive that makes the next equation solvable.
* `frame_evolution`. If `U` evolves under `T H` and `H = V Λ V⋆` with `V` unitary and differentiable, then
  `V⋆ U V(a)` evolves under `T Λ − i X`, `X = V⋆ V̇`.
-/

@[expose] public section

open Matrix Complex

noncomputable section

namespace Killing

section Algebra

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Entrywise inverse of `i·ad_Λ` off the diagonal: `(offSol e Y)_{jl} = i Y_{jl} / (e_j − e_l)`, `0` on it. -/
def offSol (e : n → ℂ) (Y : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.of fun j l ↦ if j = l then 0 else I * Y j l / (e j - e l)

/-- The starting-level resolvent `R_i = (Λ − λ_i)^{-1}`, set to `0` at `i`. -/
def resolv (e : n → ℂ) (i : n) : Matrix n n ℂ :=
  diagonal fun l ↦ if l = i then 0 else (e l - e i)⁻¹

theorem comm_diagonal_apply (e : n → ℂ) (B : Matrix n n ℂ) (j l : n) :
    (diagonal e * B - B * diagonal e) j l = (e j - e l) * B j l := by
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal]; ring

/-- `offSol` plus any diagonal solves `i[Λ, B] = −Y` when the spectrum is simple and `Y` has zero diagonal. -/
theorem offSol_solves {e : n → ℂ} (he : Function.Injective e) {Y : Matrix n n ℂ} (hY : ∀ j, Y j j = 0)
    (D : n → ℂ) :
    I • (diagonal e * (offSol e Y + diagonal D) - (offSol e Y + diagonal D) * diagonal e) = -Y := by
  ext j l
  rw [Matrix.smul_apply, comm_diagonal_apply, Matrix.neg_apply, Matrix.add_apply, offSol, Matrix.of_apply,
    smul_eq_mul]
  by_cases h : j = l
  · subst h; simp [hY]
  · have hne : e j - e l ≠ 0 := sub_ne_zero.mpr fun h' ↦ h (he h')
    rw [if_neg h, diagonal_apply_ne _ h, add_zero,
      show (e j - e l) * (I * Y j l / (e j - e l)) = I * Y j l by field_simp, ← mul_assoc, I_mul_I]
    ring

/-- An off-diagonal entry of any solution of `i[Λ, B] = −Y` is forced: `B_{jl} = i Y_{jl} / (e_j − e_l)`. -/
theorem entry_of_comm {e : n → ℂ} {B Y : Matrix n n ℂ} (h : I • (diagonal e * B - B * diagonal e) = -Y)
    {j l : n} (hjl : e j ≠ e l) : B j l = I * Y j l / (e j - e l) := by
  have h1 := congrFun (congrFun h j) l
  rw [Matrix.smul_apply, comm_diagonal_apply, Matrix.neg_apply, smul_eq_mul] at h1
  rw [eq_div_iff (sub_ne_zero.mpr hjl)]
  linear_combination (-I) * h1 + ((e j - e l) * B j l) * I_mul_I

/-- Walks of `i R_i X` from `i` do not reach past distance `k` in `k` steps. -/
theorem walk_support {e : n → ℂ} {X : Matrix n n ℂ} {i : n} {ρ : n → ℕ}
    (hρ : ∀ j l, X j l ≠ 0 → ρ j ≤ ρ l + 1) (hρi : ρ i = 0) :
    ∀ k l, k < ρ l → ((I • (resolv e i * X)) ^ k) l i = 0 := by
  intro k
  induction k with
  | zero =>
    intro l hl
    have hli : l ≠ i := by rintro rfl; omega
    simp [Matrix.one_apply_ne hli]
  | succ k ih =>
    intro l hl
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases hx : X l p = 0
    · simp [resolv, Matrix.smul_apply, diagonal_mul, hx]
    · rw [ih p (by have := hρ l p hx; omega), mul_zero]

/-- **Support of the hierarchy.** For any solution of the hierarchy whose derivatives vanish where the entries vanish
identically, `B_m` does not reach past transition distance `m + 1` from `i`. -/
theorem hierarchy_support {e : ℝ → n → ℂ} {X : ℝ → Matrix n n ℂ} {B Bd : ℕ → ℝ → Matrix n n ℂ} {i : n}
    {ρ : n → ℕ} (hgap : ∀ t l, l ≠ i → e t l ≠ e t i)
    (hρ : ∀ t j l, X t j l ≠ 0 → ρ j ≤ ρ l + 1) (hρi : ρ i = 0)
    (h0 : ∀ t, I • (diagonal (e t) * B 0 t - B 0 t * diagonal (e t)) = -X t)
    (hm : ∀ m t, I • (diagonal (e t) * B (m + 1) t - B (m + 1) t * diagonal (e t)) = -(X t * B m t + Bd m t))
    (hBd : ∀ m l, (∀ t, B m t l i = 0) → ∀ t, Bd m t l i = 0) :
    ∀ m t l, m + 1 < ρ l → B m t l i = 0 := by
  intro m
  induction m with
  | zero =>
    intro t l hl
    have hli : l ≠ i := by rintro rfl; omega
    have hx : X t l i = 0 := by
      by_contra hx; have := hρ t l i hx; omega
    rw [entry_of_comm (h0 t) (hgap t l hli), hx]; simp
  | succ m ih =>
    intro t l hl
    have hli : l ≠ i := by rintro rfl; omega
    have h1 : Bd m t l i = 0 := hBd m l (fun s ↦ ih s l (by omega)) t
    have h2 : (X t * B m t) l i = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      by_cases hx : X t l p = 0
      · simp [hx]
      · rw [ih t p (by have := hρ t l p hx; omega), mul_zero]
    rw [entry_of_comm (hm m t) (hgap t l hli), Matrix.add_apply, h1, h2]; simp

/-- **Leading term = resolvent transition element.** On the sphere `ρ l = m + 1` the entry of `B_m` is
`((i R_i X)^{m+1})_{l i}`: the sum over shortest transition paths `i → l` of `∏ i X_{pq} / (λ_p − λ_i)`. -/
theorem hierarchy_leading {e : ℝ → n → ℂ} {X : ℝ → Matrix n n ℂ} {B Bd : ℕ → ℝ → Matrix n n ℂ} {i : n}
    {ρ : n → ℕ} (hgap : ∀ t l, l ≠ i → e t l ≠ e t i)
    (hρ : ∀ t j l, X t j l ≠ 0 → ρ j ≤ ρ l + 1) (hρi : ρ i = 0)
    (h0 : ∀ t, I • (diagonal (e t) * B 0 t - B 0 t * diagonal (e t)) = -X t)
    (hm : ∀ m t, I • (diagonal (e t) * B (m + 1) t - B (m + 1) t * diagonal (e t)) = -(X t * B m t + Bd m t))
    (hBd : ∀ m l, (∀ t, B m t l i = 0) → ∀ t, Bd m t l i = 0) :
    ∀ m t l, ρ l = m + 1 → B m t l i = ((I • (resolv (e t) i * X t)) ^ (m + 1)) l i := by
  have hsupp := hierarchy_support hgap hρ hρi h0 hm hBd
  have hwalk := fun t ↦ walk_support (e := e t) (X := X t) (i := i) (hρ t) hρi
  have hR : ∀ t l p, l ≠ i → (I • (resolv (e t) i * X t)) l p = I * ((e t l - e t i)⁻¹ * X t l p) := by
    intro t l p hli; simp [resolv, Matrix.smul_apply, diagonal_mul, hli]
  intro m
  induction m with
  | zero =>
    intro t l hl
    have hli : l ≠ i := by rintro rfl; omega
    rw [entry_of_comm (h0 t) (hgap t l hli), zero_add, pow_one, hR t l i hli]
    ring
  | succ m ih =>
    intro t l hl
    have hli : l ≠ i := by rintro rfl; omega
    have h1 : Bd m t l i = 0 := hBd m l (fun s ↦ hsupp m s l (by omega)) t
    rw [entry_of_comm (hm m t) (hgap t l hli), Matrix.add_apply, h1, add_zero, pow_succ' _ (m + 1),
      Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hR t l p hli]
    by_cases hx : X t l p = 0
    · simp [hx]
    · have hp := hρ t l p hx
      rcases Nat.lt_or_ge (m + 1) (ρ p) with hlt | hge
      · rw [hsupp m t p hlt, hwalk t (m + 1) p hlt]; ring
      · rw [ih t p (by omega)]; ring

end Algebra

section Calculus

open scoped Matrix.Norms.L2Operator ContDiff
open Set MeasureTheory UnitaryProducts.Paper

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem contDiff_iff_entry {f : ℝ → 𝕄} {k : WithTop ℕ∞} :
    ContDiff ℝ k f ↔ ∀ j l, ContDiff ℝ k (fun s ↦ f s j l) := by
  let E := (Matrix.ofLinearEquiv ℝ : (Fin d → Fin d → ℂ) ≃ₗ[ℝ] 𝕄).toContinuousLinearEquiv
  rw [← E.symm.comp_contDiff_iff, contDiff_pi]
  exact forall_congr' fun j ↦ contDiff_pi

theorem hasDerivAt_entry {f : ℝ → 𝕄} {f' : 𝕄} {t : ℝ} (h : HasDerivAt f f' t) (j l : Fin d) :
    HasDerivAt (fun s ↦ f s j l) (f' j l) t := by
  let E := (Matrix.ofLinearEquiv ℝ : (Fin d → Fin d → ℂ) ≃ₗ[ℝ] 𝕄).toContinuousLinearEquiv
  have h1 := E.symm.hasFDerivAt.comp_hasDerivAt t h
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp h1 j) l

theorem deriv_entry {f : ℝ → 𝕄} {t : ℝ} (h : DifferentiableAt ℝ f t) (j l : Fin d) :
    deriv f t j l = deriv (fun s ↦ f s j l) t :=
  (hasDerivAt_entry h.hasDerivAt j l).deriv.symm

theorem contDiff_mul_mat {f g : ℝ → 𝕄} {k : WithTop ℕ∞} (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (fun s ↦ f s * g s) := by
  rw [contDiff_iff_entry] at hf hg ⊢
  intro j l
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun p _ ↦ (hf j p).mul (hg p l)

theorem contDiff_primitive {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun t ↦ ∫ s in (0 : ℝ)..t, g s) := by
  have hd : ∀ t, HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, g s) (g t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable _ _)
      (hg.continuous.stronglyMeasurableAtFilter _ _) hg.continuous.continuousAt
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t ↦ (hd t).differentiableAt, ?_⟩
  rw [show deriv (fun t ↦ ∫ s in (0 : ℝ)..t, g s) = g from funext fun t ↦ (hd t).deriv]
  exact hg

/-- One rung of the explicit hierarchy: `offSol` of the source, plus the diagonal primitive that makes the next
source diagonal-free. -/
def dressStep (e : ℝ → Fin d → ℂ) (X Y : ℝ → 𝕄) : ℝ → 𝕄 := fun t ↦
  offSol (e t) (Y t) + diagonal fun j ↦ -∫ s in (0 : ℝ)..t, (X s * offSol (e s) (Y s)) j j

/-- Sources of the hierarchy: `Y_0 = X`, `Y_{m+1} = X B_m + Ḃ_m`. -/
def hierY (e : ℝ → Fin d → ℂ) (X : ℝ → 𝕄) : ℕ → ℝ → 𝕄
  | 0 => X
  | m + 1 => fun t ↦ X t * dressStep e X (hierY e X m) t + deriv (dressStep e X (hierY e X m)) t

/-- The explicit hierarchy `B_m`. -/
def hierB (e : ℝ → Fin d → ℂ) (X : ℝ → 𝕄) (m : ℕ) : ℝ → 𝕄 := dressStep e X (hierY e X m)

theorem contDiff_offSol {e : ℝ → Fin d → ℂ} (he : ContDiff ℝ ∞ e) (hgap : ∀ t, Function.Injective (e t))
    {Y : ℝ → 𝕄} (hY : ContDiff ℝ ∞ Y) : ContDiff ℝ ∞ (fun t ↦ offSol (e t) (Y t)) := by
  rw [contDiff_iff_entry] at hY ⊢
  intro j l
  simp only [offSol, Matrix.of_apply]
  by_cases h : j = l
  · simp only [if_pos h]; exact contDiff_const
  · simp only [if_neg h, div_eq_mul_inv]
    exact (contDiff_const.mul (hY j l)).mul (((contDiff_pi.mp he j).sub (contDiff_pi.mp he l)).inv
      fun t ↦ sub_ne_zero.mpr fun h' ↦ h (hgap t h'))

theorem contDiff_dressStep {e : ℝ → Fin d → ℂ} (he : ContDiff ℝ ∞ e) (hgap : ∀ t, Function.Injective (e t))
    {X Y : ℝ → 𝕄} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) : ContDiff ℝ ∞ (dressStep e X Y) := by
  have ho := contDiff_offSol he hgap hY
  have hg := contDiff_iff_entry.mp (contDiff_mul_mat hX ho)
  have hdg : ContDiff ℝ ∞ (fun t ↦ diagonal fun j ↦ -∫ s in (0 : ℝ)..t, (X s * offSol (e s) (Y s)) j j) := by
    rw [contDiff_iff_entry]
    intro j l
    by_cases h : j = l
    · subst h; simp only [diagonal_apply_eq]; exact (contDiff_primitive (hg j j)).neg
    · simp only [diagonal_apply_ne _ h]; exact contDiff_const
  exact ho.add hdg

theorem contDiff_hierY {e : ℝ → Fin d → ℂ} (he : ContDiff ℝ ∞ e) (hgap : ∀ t, Function.Injective (e t))
    {X : ℝ → 𝕄} (hX : ContDiff ℝ ∞ X) : ∀ m, ContDiff ℝ ∞ (hierY e X m) := by
  intro m
  induction m with
  | zero => exact hX
  | succ m ih =>
    have hB := contDiff_dressStep he hgap hX ih
    exact (contDiff_mul_mat hX hB).add (contDiff_infty_iff_deriv.mp hB).2

/-- The diagonal of every source vanishes (parallel transport, `X_{jj} = 0`). -/
theorem hierY_diag {e : ℝ → Fin d → ℂ} (he : ContDiff ℝ ∞ e) (hgap : ∀ t, Function.Injective (e t))
    {X : ℝ → 𝕄} (hX : ContDiff ℝ ∞ X) (hdiag : ∀ t j, X t j j = 0) : ∀ m t j, hierY e X m t j j = 0 := by
  intro m
  cases m with
  | zero => exact hdiag
  | succ m =>
    intro t j
    have hY := contDiff_hierY he hgap hX m
    have hB := contDiff_dressStep he hgap hX hY
    set Y := hierY e X m
    have hg := contDiff_iff_entry.mp (contDiff_mul_mat hX (contDiff_offSol he hgap hY)) j j
    have hBjj : (fun s ↦ dressStep e X Y s j j) =
        fun s ↦ -∫ u in (0 : ℝ)..s, (X u * offSol (e u) (Y u)) j j := by
      funext s; simp [dressStep, offSol]
    have hder : deriv (fun s ↦ dressStep e X Y s j j) t = -(X t * offSol (e t) (Y t)) j j := by
      rw [hBjj]
      exact ((intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable _ _)
        (hg.continuous.stronglyMeasurableAtFilter _ _) hg.continuous.continuousAt).neg).deriv
    have hXB : (X t * dressStep e X Y t) j j = (X t * offSol (e t) (Y t)) j j := by
      simp only [dressStep, Matrix.mul_add, Matrix.add_apply, mul_diagonal, hdiag, zero_mul, add_zero]
    show (X t * dressStep e X Y t + deriv (dressStep e X Y) t) j j = 0
    rw [Matrix.add_apply, hXB, deriv_entry ((contDiff_infty_iff_deriv.mp hB).1 t) j j, hder]
    ring

/-- **The hierarchy exists.** Smooth simple spectrum `e`, smooth connection `X` with zero diagonal: the explicit
`hierB` is smooth and solves `i[Λ, B_0] = −X`, `i[Λ, B_{m+1}] = −(X B_m + Ḃ_m)` at every order. -/
theorem hierarchy_exists {e : ℝ → Fin d → ℂ} (he : ContDiff ℝ ∞ e) (hgap : ∀ t, Function.Injective (e t))
    {X : ℝ → 𝕄} (hX : ContDiff ℝ ∞ X) (hdiag : ∀ t j, X t j j = 0) :
    (∀ m, ContDiff ℝ ∞ (hierB e X m)) ∧
    (∀ t, I • (diagonal (e t) * hierB e X 0 t - hierB e X 0 t * diagonal (e t)) = -X t) ∧
    ∀ m t, I • (diagonal (e t) * hierB e X (m + 1) t - hierB e X (m + 1) t * diagonal (e t)) =
      -(X t * hierB e X m t + deriv (hierB e X m) t) := by
  refine ⟨fun m ↦ contDiff_dressStep he hgap hX (contDiff_hierY he hgap hX m), fun t ↦ ?_, fun m t ↦ ?_⟩
  · exact offSol_solves (hgap t) (hdiag t) _
  · exact offSol_solves (hgap t) (hierY_diag he hgap hX hdiag (m + 1) t) _

/-- For the explicit hierarchy the derivative condition of `hierarchy_support`/`hierarchy_leading` holds. -/
theorem hierB_deriv_zero {e : ℝ → Fin d → ℂ} (he : ContDiff ℝ ∞ e) (hgap : ∀ t, Function.Injective (e t))
    {X : ℝ → 𝕄} (hX : ContDiff ℝ ∞ X) (m : ℕ) (j l : Fin d) (hz : ∀ t, hierB e X m t j l = 0) (t : ℝ) :
    deriv (hierB e X m) t j l = 0 := by
  have hB : ContDiff ℝ ∞ (hierB e X m) := contDiff_dressStep he hgap hX (contDiff_hierY he hgap hX m)
  rw [deriv_entry ((contDiff_infty_iff_deriv.mp hB).1 t) j l]
  have : (fun s ↦ hierB e X m s j l) = fun _ ↦ 0 := funext hz
  rw [this, deriv_const]

/-- `V⋆ V = 1` along a differentiable path makes `V⋆ V̇` skew: `V̇⋆ V = −V⋆ V̇`. -/
theorem star_deriv_mul {V Vd : ℝ → 𝕄} (hV : ∀ t, star (V t) * V t = 1) (hVd : ∀ t, HasDerivAt V (Vd t) t)
    (t : ℝ) : star (Vd t) * V t = -(star (V t) * Vd t) := by
  have h := (hVd t).star.mul (hVd t)
  have hc : ((fun s ↦ star (V s)) * V) = fun _ ↦ (1 : 𝕄) := funext hV
  rw [hc] at h
  exact eq_neg_of_add_eq_zero_left (h.unique (hasDerivAt_const t (1 : 𝕄)))

/-- **Adiabatic frame.** If `U` evolves under `T H` and `H = V Λ V⋆` with `V` unitary and differentiable, then
`Ω = V⋆ U V(a)` evolves under `T Λ − i X` with the connection `X = V⋆ V̇`. -/
theorem frame_evolution {a b : ℝ} {T : ℂ} {H Λ V Vd U : ℝ → 𝕄} (hV : ∀ t, star (V t) * V t = 1)
    (hVd : ∀ t, HasDerivAt V (Vd t) t) (hH : ∀ t, H t = V t * Λ t * star (V t))
    (hU : IsEvolution (fun t ↦ T • H t) U a b) :
    IsEvolution (fun t ↦ T • Λ t - I • (star (V t) * Vd t)) (fun t ↦ star (V t) * U t * V a) a b := by
  obtain ⟨hUc, hUa, hUu, S, hS, hUd⟩ := hU
  have hVV : ∀ t, V t * star (V t) = 1 := fun t ↦ mul_eq_one_comm.mp (hV t)
  have hVc : Continuous V := continuous_iff_continuousAt.2 fun t ↦ (hVd t).continuousAt
  refine ⟨(hVc.star.continuousOn.mul hUc).mul continuousOn_const, ?_, fun t ht ↦ ?_, S, hS, fun t ht htS ↦ ?_⟩
  · simp [hUa, hV a]
  · have hU' := hUu t ht
    have h1 : ∀ M : 𝕄, V t * (star (V t) * M) = M := fun M ↦ by rw [← Matrix.mul_assoc, hVV, Matrix.one_mul]
    have h2 : ∀ M : 𝕄, star (U t) * (U t * M) = M := fun M ↦ by rw [← Matrix.mul_assoc, hU', Matrix.one_mul]
    simp only [Matrix.star_mul, star_star, Matrix.mul_assoc, h1, h2, hV a]
  · have hd := (((hVd t).star.hasDerivWithinAt (s := Icc a b)).mul (hUd t ht htS)).mul_const (V a)
    convert hd using 1
    have hsk := star_deriv_mul hV hVd t
    have e1 : star (Vd t) * U t * V a = -((star (V t) * Vd t) * (star (V t) * U t * V a)) := by
      rw [← Matrix.neg_mul, ← hsk]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (V t), hVV, Matrix.one_mul]
    have e2 : star (V t) * (T • H t * U t) * V a = T • (Λ t * (star (V t) * U t * V a)) := by
      rw [hH t]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star (V t)) (V t), hV t, Matrix.one_mul]
    rw [Matrix.add_mul, e1, Matrix.mul_smul, Matrix.smul_mul, e2, Matrix.sub_mul, smul_sub, Matrix.smul_mul,
      Matrix.smul_mul, smul_smul, smul_smul, show -I * I = (1 : ℂ) by rw [neg_mul, I_mul_I, neg_neg], one_smul]
    beta_reduce
    abel

/-- **The connection is the off-diagonal transition element over the gap.** With `H = V Λ V⋆`, `Λ = diag e`
differentiable: `(V⋆ V̇)_{ml} (e_l − e_m) = (V⋆ Ḣ V)_{ml}` for `m ≠ l`. -/
theorem connection_offdiag {V Vd H Hd : ℝ → 𝕄} {e ed : ℝ → Fin d → ℂ} (hV : ∀ t, star (V t) * V t = 1)
    (hVd : ∀ t, HasDerivAt V (Vd t) t)
    (hed : ∀ t, HasDerivAt (fun s ↦ diagonal (e s)) (diagonal (ed t)) t)
    (hH : ∀ t, H t = V t * diagonal (e t) * star (V t)) (hHd : ∀ t, HasDerivAt H (Hd t) t)
    (t : ℝ) {m l : Fin d} (hml : m ≠ l) :
    (star (V t) * Vd t) m l * (e t l - e t m) = (star (V t) * Hd t * V t) m l := by
  have hp := ((hVd t).mul (hed t)).mul (hVd t).star
  rw [show ((V * fun s ↦ diagonal (e s)) * fun s ↦ star (V s)) = H from funext fun s ↦ (hH s).symm] at hp
  rw [hHd t |>.unique hp]
  simp only [Pi.mul_apply]
  have hsk := star_deriv_mul hV hVd t
  set X := star (V t) * Vd t
  have hexp : star (V t) * ((Vd t * diagonal (e t) + V t * diagonal (ed t)) * star (V t) +
      V t * diagonal (e t) * star (Vd t)) * V t = X * diagonal (e t) + diagonal (ed t) - diagonal (e t) * X := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hV t, Matrix.mul_one]
    rw [hsk, ← Matrix.mul_assoc (star (V t)) (V t), hV t, Matrix.one_mul, ← Matrix.mul_assoc (star (V t)) (V t),
      hV t, Matrix.one_mul, ← Matrix.mul_assoc (star (V t)) (Vd t)]
    simp only [Matrix.mul_neg]
    abel
  rw [hexp, Matrix.sub_apply, Matrix.add_apply, mul_diagonal, diagonal_mul, diagonal_apply_ne _ hml]
  ring

theorem hasDerivAt_of_entry {f : ℝ → 𝕄} {f' : 𝕄} {t : ℝ}
    (h : ∀ j l, HasDerivAt (fun s ↦ f s j l) (f' j l) t) : HasDerivAt f f' t := by
  let E := (Matrix.ofLinearEquiv ℝ : (Fin d → Fin d → ℂ) ≃ₗ[ℝ] 𝕄).toContinuousLinearEquiv
  have h1 : HasDerivAt (fun s ↦ E.symm (f s)) (E.symm f') t :=
    hasDerivAt_pi.mpr fun j ↦ hasDerivAt_pi.mpr fun l ↦ h j l
  simpa using E.hasFDerivAt.comp_hasDerivAt t h1

theorem contDiff_diagonal {e : ℝ → Fin d → ℂ} (he : ContDiff ℝ ∞ e) : ContDiff ℝ ∞ (fun t ↦ diagonal (e t)) := by
  rw [contDiff_iff_entry]
  intro j l
  by_cases h : j = l
  · subst h; simp only [diagonal_apply_eq]; exact contDiff_pi.mp he j
  · simp only [diagonal_apply_ne _ h]; exact contDiff_const

/-- The dynamical phases `E(t) = diag exp(−iT ∫₀ᵗ e)`. -/
def phase (e : ℝ → Fin d → ℂ) (T : ℂ) : ℝ → 𝕄 :=
  fun t ↦ diagonal fun j ↦ exp (-(I * T) * ∫ s in (0 : ℝ)..t, e s j)

theorem hasDerivAt_phase {e : ℝ → Fin d → ℂ} (he : Continuous e) (T : ℂ) (t : ℝ) :
    HasDerivAt (phase e T) ((-(I * T)) • (diagonal (e t) * phase e T t)) t := by
  refine hasDerivAt_of_entry fun j l ↦ ?_
  have hej : Continuous fun s ↦ e s j := continuous_apply j |>.comp he
  by_cases h : j = l
  · subst h
    have hi := intervalIntegral.integral_hasDerivAt_right (hej.intervalIntegrable 0 t)
      (hej.stronglyMeasurableAtFilter _ _) hej.continuousAt
    convert ((hi.const_mul (-(I * T))).cexp) using 1
    · funext s; simp [phase]
    · rw [Matrix.smul_apply, phase, diagonal_mul_diagonal, diagonal_apply_eq, smul_eq_mul]; ring
  · simp only [phase, Matrix.smul_apply, diagonal_mul_diagonal, diagonal_apply_ne _ h, smul_zero]
    exact hasDerivAt_const t 0

/-- **Superadiabatic comparison with the explicit hierarchy.** Smooth simple spectrum `e`, smooth connection `X`
with zero diagonal, `Ω` the evolution of `T Λ − i X` (`Λ = diag e`, cf. `frame_evolution`). With the dressed trial
propagator `Y = (1 + Σ_{m ≤ k} T^{-(m+1)} B_m) E` built from `hierB` and the phases `E`, no hypothesis on the `B_m`
remains: `‖(Ω(b) Y(a) − Y(b)) w‖ = ‖(∫ Ω⋆ T^{-(k+1)} (X B_k + Ḃ_k) E) w‖`. -/
theorem superadiabatic_explicit {a b : ℝ} (hab : a ≤ b) {e : ℝ → Fin d → ℂ} {X Ω : ℝ → 𝕄}
    (he : ContDiff ℝ ∞ e) (hgap : ∀ t, Function.Injective (e t)) (hX : ContDiff ℝ ∞ X)
    (hdiag : ∀ t j, X t j j = 0) {T c : ℂ} (hTc : T * c = 1) (k : ℕ)
    (hΩ : IsEvolution (fun t ↦ T • diagonal (e t) - I • X t) Ω a b) (w : Fin d → ℂ) :
    en ((Ω b * ((1 + ∑ m ∈ Finset.range (k + 1), c ^ (m + 1) • hierB e X m a) * phase e T a) -
        (1 + ∑ m ∈ Finset.range (k + 1), c ^ (m + 1) • hierB e X m b) * phase e T b) *ᵥ w) =
      en ((∫ t in a..b, star (Ω t) *
        (c ^ (k + 1) • ((X t * hierB e X k t + deriv (hierB e X k) t) * phase e T t))) *ᵥ w) := by
  obtain ⟨hBs, h0, hm⟩ := hierarchy_exists he hgap hX hdiag
  have hBd : ∀ m t, HasDerivAt (hierB e X m) (deriv (hierB e X m) t) t :=
    fun m t ↦ ((contDiff_infty_iff_deriv.mp (hBs m)).1 t).hasDerivAt
  have hBdc : ∀ m, Continuous (deriv (hierB e X m)) := fun m ↦ (contDiff_infty_iff_deriv.mp (hBs m)).2.continuous
  have hΛ := (contDiff_diagonal he).continuous
  have hE : ∀ t, HasDerivAt (phase e T) ((-(I * T)) • (diagonal (e t) * phase e T t)) t :=
    hasDerivAt_phase he.continuous T
  have hEc : Continuous (phase e T) := continuous_iff_continuousAt.2 fun t ↦ (hE t).continuousAt
  have hSc : Continuous fun t ↦ (1 : 𝕄) + ∑ m ∈ Finset.range (k + 1), c ^ (m + 1) • hierB e X m t :=
    continuous_const.add (continuous_finset_sum _ fun m _ ↦ (hBs m).continuous.const_smul _)
  have hSd : ∀ t, HasDerivAt (fun t ↦ (1 : 𝕄) + ∑ m ∈ Finset.range (k + 1), c ^ (m + 1) • hierB e X m t)
      (∑ m ∈ Finset.range (k + 1), c ^ (m + 1) • deriv (hierB e X m) t) t := fun t ↦ by
    exact (HasDerivAt.fun_sum fun m _ ↦ (hBd m t).const_smul (c ^ (m + 1))).const_add 1
  refine superadiabatic hab hTc k
    (UnitaryProducts.Prose.regulated_of_continuousOn
      ((hΛ.const_smul T).sub (hX.continuous.const_smul I)).continuousOn) hΩ h0 hm
    (hSc.mul hEc).continuousOn Set.countable_empty (fun t _ _ ↦ ?_) ?_ w
  · convert (hSd t).mul (hE t) using 1
    rw [Matrix.mul_smul, sub_eq_add_neg, ← neg_smul, Matrix.mul_assoc]
  · refine Continuous.intervalIntegrable ?_ _ _
    exact ((continuous_finset_sum _ fun m _ ↦ (hBdc m).const_smul _).mul hEc).sub
      (((hSc.mul hΛ).mul hEc).const_smul _)

/-- **Leading term of the explicit hierarchy.** For any transition-distance potential `ρ` from `i`, `B_m` vanishes
past distance `m + 1`, and on the sphere `ρ = m + 1` it is the resolvent transition element. -/
theorem hierB_leading {e : ℝ → Fin d → ℂ} {X : ℝ → 𝕄} (he : ContDiff ℝ ∞ e)
    (hgap : ∀ t, Function.Injective (e t)) (hX : ContDiff ℝ ∞ X) (hdiag : ∀ t j, X t j j = 0)
    {i : Fin d} {ρ : Fin d → ℕ} (hρ : ∀ t j l, X t j l ≠ 0 → ρ j ≤ ρ l + 1) (hρi : ρ i = 0) :
    (∀ m t l, m + 1 < ρ l → hierB e X m t l i = 0) ∧
    ∀ m t l, ρ l = m + 1 → hierB e X m t l i = ((I • (resolv (e t) i * X t)) ^ (m + 1)) l i := by
  obtain ⟨-, h0, hm⟩ := hierarchy_exists he hgap hX hdiag
  have hg : ∀ t l, l ≠ i → e t l ≠ e t i := fun t l hl h ↦ hl (hgap t h)
  have hBd := fun m l hz ↦ hierB_deriv_zero he hgap hX m l i hz
  exact ⟨hierarchy_support hg hρ hρi h0 hm hBd, hierarchy_leading hg hρ hρi h0 hm hBd⟩

end Calculus

end Killing
