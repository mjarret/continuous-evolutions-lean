/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Matching
public import ContinuousEvolutions.Adiabatic.Recursion

/-!
# Counting derivatives in the two recursions

Changing the time scale by z multiplies every coefficient of order n by zⁿ.
Taking z = 1 in the matching equation also shows that the corrections commute
with any fixed projection commuting with the Hamiltonian.
-/

@[expose] public noncomputable section
namespace ContinuousEvolutions.Superadiabatic
open Set
open Complex (I)
open scoped ContDiff
local notation "I₀" => Icc (0 : ℝ) 1
variable {A : Type*} [CStarAlgebra A] {s z : ℝ} {f : ℝ → ℝ}

/-- A smooth change of time from [0,1] into itself with constant derivative z. -/
structure IsRescaling (f : ℝ → ℝ) (z : ℝ) : Prop where
  /-- The new time stays in [0,1]. -/
  maps : MapsTo f I₀ I₀
  /-- The change of time is smooth. -/
  smooth : ContDiffOn ℝ ∞ f I₀
  /-- Its derivative is z at every time. -/
  deriv : ∀ t ∈ I₀, HasDerivWithinAt f z I₀ t

/-- The jth derivative acquires a factor zʲ under rescaling. -/
theorem IsRescaling.derivOrder_comp (h : IsRescaling f z) {H : ℝ → A}
    (sm : ContDiffOn ℝ ∞ H I₀) (j : ℕ) :
    EqOn (derivOrder j (H ∘ f)) (fun t ↦ z ^ j • derivOrder j H (f t)) I₀ := by
  induction j with
  | zero => intro t _; simp
  | succ j ih =>
    intro t ht
    have d := (sm.differentiableOn_iteratedDerivWithin (m := j)
      (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top j)) (uniqueDiffOn_Icc zero_lt_one)
      _ (h.maps ht)).hasDerivWithinAt
    simp only [derivOrder, iteratedDerivWithin_succ, pow_succ, ← smul_smul]
    exact (((d.scomp t (h.deriv t ht) h.maps).const_smul (z ^ j)).congr_of_mem ih ht
      ).derivWithin (uniqueDiffOn_Icc zero_lt_one _ ht)

/-- A fixed linear map acts on each derivative separately. -/
theorem derivOrder_map (L : A →L[ℝ] A) {H : ℝ → A} (sm : ContDiffOn ℝ ∞ H I₀)
    (hs : s ∈ I₀) (j : ℕ) : derivOrder j (L ∘ H) s = L (derivOrder j H s) := by
  rw [derivOrder, iteratedDerivWithin, L.iteratedFDerivWithin_comp_left (sm s hs)
    (uniqueDiffOn_Icc zero_lt_one) hs (WithTop.coe_le_coe.mpr le_top)]
  rfl

/-- Moving X from the left of F to the right of G costs the factor z. -/
abbrev Intertwines (X : A) (z : ℝ) (F G : A) : Prop := X * F = z • (G * X)

/-- If X F(t) = z G(t) X for every t, the integrals of F and G over any interval satisfy the
same relation. -/
private lemma integral_mul {X : A} {F G : ℝ → A} (cf : Continuous F) (cg : Continuous G)
    (eq : ∀ t, Intertwines X z (F t) (G t)) (a b : ℝ) :
    X * (∫ t in a..b, F t) = z • ((∫ t in a..b, G t) * X) := by
  change ContinuousLinearMap.mul ℝ A X _ =
    z • ((ContinuousLinearMap.mul ℝ A).flip X (∫ t in a..b, G t))
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ (cf.intervalIntegrable ..),
    ← ContinuousLinearMap.intervalIntegral_comp_comm _ (cg.intervalIntegrable ..),
    ← intervalIntegral.integral_smul]
  exact intervalIntegral.integral_congr fun t _ ↦ eq t

/-- If X commutes with H and X F = z G X, then F and G satisfy the same relation in the frame
rotating with H. -/
private lemma rotate {X H F G : A} (c : Commute X H) (eq : Intertwines X z F G) (t : ℝ) :
    X * conjH H F t = z • (conjH H G t * X) := by
  have rot (t : ℝ) : Commute X (evol H t) := ((c.smul_right (-I)).smul_right t).exp_right
  rw [conjH, conjH, ← mul_assoc, ← mul_assoc, (rot _).eq, mul_assoc _ X, eq,
    mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc G X, (rot _).eq]
  simp only [mul_assoc]

/-- For m = 1, …, q moving X from the left of Fₘ to the right of Gₘ costs the factor zᵐ. -/
abbrev IntertwinesThrough (X : A) (z : ℝ) (F G : ℕ → ℝ → A) (q : ℕ) : Prop :=
  ∀ m, 1 ≤ m → m ≤ q → ∀ t, Intertwines X (z ^ m) (F m t) (G m t)

/-- If X Fₘ = zᵐ Gₘ X for the generator coefficients of each order m from 1 through q, then the
Dyson coefficients of order q satisfy the same relation with the factor z^q. -/
private lemma dyson_scale {X : A} {F G : ℕ → ℝ → A} (cf : ∀ m, Continuous (F m))
    (cg : ∀ m, Continuous (G m)) (q : ℕ)
    (eq : IntertwinesThrough X z F G q) (t : ℝ) :
    X * dysonCoeff F q t = z ^ q • (dysonCoeff G q t * X) := by
  induction q using Nat.caseStrongRecOn generalizing t with
  | zero => simp [dysonCoeff]
  | ind q ih =>
    rw [dysonCoeff, dysonCoeff, mul_smul_comm, smul_mul_assoc, smul_comm (z ^ _)]
    apply congrArg ((-I) • ·)
    apply integral_mul
    · exact continuous_finset_sum _ fun i _ ↦ (cf _).mul (dyson_continuous cf _)
    · exact continuous_finset_sum _ fun i _ ↦ (cg _).mul (dyson_continuous cg _)
    intro u
    unfold Intertwines
    rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have := Finset.mem_range.mp hi
    rw [← mul_assoc, eq _ (Nat.succ_pos _) this, smul_mul_assoc, mul_assoc,
      ih (q - i) (Nat.sub_le ..) (fun m hm h ↦ eq m hm (by omega)),
      mul_smul_comm, smul_smul, ← pow_add, show i + 1 + (q - i) = q + 1 by omega, mul_assoc]

/-- Let f have slope z, let X commute with Y₀(s) = Z₀(f(s)), and let X Yₙ = zⁿ (Zₙ ∘ f) X for
every n. Then the generator coefficients of order m of Y at s and of Z at f(s) satisfy the
same relation with the factor zᵐ. -/
private lemma generator_scale {X : A} {Y Z : ℕ → ℝ → A} (h : IsRescaling f z)
    (hs : s ∈ I₀) (sy : ∀ n, ContDiffOn ℝ ∞ (Y n) I₀) (sz : ∀ n, ContDiffOn ℝ ∞ (Z n) I₀)
    (base : Y 0 s = Z 0 (f s)) (c : Commute X (Y 0 s))
    (eq : ∀ n, ∀ t ∈ I₀, Intertwines X (z ^ n) (Y n t) (Z n (f t))) (m : ℕ) (t : ℝ) :
    X * generatorCoeff Y m s t = z ^ m • (generatorCoeff Z m (f s) t * X) := by
  rw [generatorCoeff, generatorCoeff, exp_adjointMap_eq_conjH, exp_adjointMap_eq_conjH, ← base]
  apply rotate c
  unfold Intertwines
  rw [taylorCoeff_eq_sum, taylorCoeff_eq_sum, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  let L := ContinuousLinearMap.mul ℝ A X
  let R := (ContinuousLinearMap.mul ℝ A).flip X
  have d : EqOn (L ∘ Y n) (z ^ n • (R ∘ (Z n ∘ f))) I₀ := fun t ht ↦ eq n t ht
  have smooth := R.contDiff.comp_contDiffOn ((sz n).comp h.smooth h.maps)
  have jet := derivOrder_map L (sy n) hs (m - n)
  unfold derivOrder at jet
  rw [iteratedDerivWithin_congr d hs, iteratedDerivWithin_const_smul hs
    (uniqueDiffOn_Icc zero_lt_one) _ ((contDiffOn_infty.mp smooth _) s hs)] at jet
  change z ^ n • derivOrder (m - n) (R ∘ (Z n ∘ f)) s = _ at jet
  rw [derivOrder_map R ((sz n).comp h.smooth h.maps) hs,
    h.derivOrder_comp (sz n) _ hs, map_smul, smul_smul, ← pow_add,
    Nat.add_sub_of_le (Finset.mem_range_succ_iff.mp hn)] at jet
  rw [mul_smul_comm, smul_mul_assoc, smul_comm (z ^ m)]
  exact congrArg (_ • ·) jet.symm

/-- An element that commutes with Y commutes with sinc(Y/2). -/
private lemma commute_sinc_half {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] {X Y : B}
    (h : Commute X Y) : Commute X (sinc ((2 : ℂ)⁻¹ • Y)) :=
  Commute.tsum_right X fun _ ↦ ((h.smul_right _).pow_right _).smul_right _

/-- Each term in the nth correction contains n derivatives in all.
At slope one the same recursion preserves commutation with X. -/
theorem corrections_scale {X : A} {H : ℝ → A} (na : HasInverseAverage H)
    (sm : ContDiffOn ℝ ∞ H I₀) (h : IsRescaling f z)
    (comm : ∀ t ∈ I₀, Commute X (H t)) (n : ℕ) :
    ∀ s ∈ I₀, X * corrections (H ∘ f) n s = z ^ n • (corrections H n (f s) * X) := by
  have nf : HasInverseAverage (H ∘ f) :=
    ⟨fun _ ht ↦ na.herm _ (h.maps ht), fun _ ht ↦ na.nonAliased _ (h.maps ht)⟩
  induction n using Nat.caseStrongRecOn with
  | zero =>
    intro s hs
    rw [corrections_zero, corrections_zero, pow_zero, one_smul]
    exact comm _ (h.maps hs)
  | ind n ih =>
    intro s hs
    let Y := before (n + 1) (corrections (H ∘ f))
    let Z := before (n + 1) (corrections H)
    have reg {F : ℝ → A} (u : HasInverseAverage F) (d : ContDiffOn ℝ ∞ F I₀) (j : ℕ) :
        ContDiffOn ℝ ∞ (before (n + 1) (corrections F) j) I₀ := by
      unfold before
      split
      · exact contDiffOn_infty.mpr (smooth_correction u (contDiffOn_infty.mp d) j)
      exact contDiffOn_const
    have eq (j) (t) (ht : t ∈ I₀) : X * Y j t = z ^ j • (Z j (f t) * X) := by
      unfold Y Z before
      split
      · next lt => exact ih j (Nat.le_of_lt_succ lt) t ht
      simp
    have c := comm _ (h.maps hs)
    have gen := generator_scale h hs (reg nf (sm.comp h.smooth h.maps)) (reg na sm)
      (by simp [before, corrections_zero]) (by simpa [before, corrections_zero] using c) eq
    have rem : X * dysonEndpoint Y (n + 1) s = z ^ (n + 1) • (dysonEndpoint Z (n + 1) (f s) * X) :=
      dyson_scale (fun m ↦ entry_continuous Y m s) (fun m ↦ entry_continuous Z m (f s)) (n + 1)
        (fun m _ _ ↦ gen m) _
    let L := sincAd (H (f s))
    have u : IsUnit L := na.nonAliased _ (h.maps hs)
    have avg (B D : A) (he : X * B = z ^ (n + 1) • (D * X)) :
        X * Ring.inverse L B = z ^ (n + 1) • (Ring.inverse L D * X) := by
      have move (M : A →L[ℂ] A) (ad : Commute M (adjointMap (H (f s)))) :
          Commute M (Ring.inverse L) := by
        rw [← u.unit_spec, Ring.inverse_unit]
        apply Commute.units_inv_right
        exact commute_sinc_half ad
      let M := ContinuousLinearMap.mul ℂ A
      have left := move (M X) (by
        apply ContinuousLinearMap.ext
        intro R
        change X * adjointMap _ R = adjointMap _ (X * R)
        simp only [adjointMap_apply, mul_sub, ← mul_assoc, c.eq])
      have right := move (M.flip X) (by
        apply ContinuousLinearMap.ext
        intro R
        change adjointMap _ R * X = adjointMap _ (R * X)
        simp only [adjointMap_apply, sub_mul, mul_assoc, c.eq])
      exact (DFunLike.congr_fun left.eq B).trans (by
        change Ring.inverse L (X * B) = _
        rw [he, ContinuousLinearMap.map_smul_of_tower]
        exact congrArg (z ^ (n + 1) • ·) (DFunLike.congr_fun right.eq.symm D))
    rw [correction_recursion _ (Nat.succ_pos n), correction_recursion H (Nat.succ_pos n),
      mul_smul_comm, smul_mul_assoc, smul_comm (z ^ _)]
    exact congrArg ((-I) • ·) (avg _ _ rem)

/-- Each term of the nth projection coefficient has n derivatives of the Hamiltonian. -/
theorem coefficient_scale {H P G : ℝ → A} (h : IsRescaling f z)
    (eq : EqOn G (H ∘ f) I₀) (sm : ∀ n, ContDiffOn ℝ ∞ (coefficient H P n) I₀) (n : ℕ) :
    EqOn (coefficient G (P ∘ f) n) (fun t ↦ z ^ n • coefficient H P n (f t)) I₀ := by
  induction n using Nat.caseStrongRecOn with
  | zero => intro t _; simp [coefficient]
  | ind n ih =>
    intro t ht
    let E := coefficient H P
    let F := coefficient G (P ∘ f)
    have prod : ∑ m : Fin n, F (m.val + 1) t * F (n - m.val) t =
        z ^ (n + 1) • ∑ m : Fin n, E (m.val + 1) (f t) * E (n - m.val) (f t) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      unfold F E
      rw [ih _ m.isLt ht, ih _ (Nat.sub_le ..) ht, smul_mul_smul_comm, ← pow_add,
        show m.val + 1 + (n - m.val) = n + 1 by omega]
    have d := ((sm n).differentiableOn (by simp) _ (h.maps ht)).hasDerivWithinAt
    have diff : derivWithin (F n) I₀ t = z ^ (n + 1) • derivWithin (E n) I₀ (f t) := by
      rw [pow_succ, ← smul_smul]
      exact (((d.scomp t (h.deriv t ht) h.maps).const_smul (z ^ n)).congr_of_mem
        (ih n le_rfl) ht).derivWithin (uniqueDiffOn_Icc zero_lt_one _ ht)
    unfold F E at prod diff
    rw [coefficient, coefficient]
    beta_reduce
    rw [prod, diff, eq ht, Function.comp_apply, Function.comp_apply]
    simp only [nenciuTerm, ContinuousLinearMap.map_smul_of_tower, smul_comm I (_ ^ _ : ℝ),
      smul_add, smul_sub, mul_smul_comm, smul_mul_assoc]

end ContinuousEvolutions.Superadiabatic
end
