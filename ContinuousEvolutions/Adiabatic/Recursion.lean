/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Adiabatic.SpectralFamily

/-!
# Nenciu's coefficients

The integral in (2.3) gives the off-diagonal part. The products of the earlier
coefficients give the diagonal part. Together they satisfy (2.6) and (2.7).
-/

@[expose] public noncomputable section
namespace ContinuousEvolutions.Superadiabatic
open Set
open Complex (I)
open scoped ContDiff
local notation "I₀" => Icc (0 : ℝ) 1
variable {A : Type*} [CStarAlgebra A] {b : ℝ}

/-- Differentiate in scaled time at fixed parameter, including the one-sided derivatives. -/
def timeDeriv (F : ℝ × ℝ → A) (x : ℝ × ℝ) := derivWithin (fun t ↦ F (x.1, t)) I₀ x.2

/-- Taking a time derivative preserves joint smoothness. -/
theorem smooth_timeDeriv {F : ℝ × ℝ → A} (hb : 0 < b)
    (sm : ContDiffOn ℝ ∞ F (rectangle b)) : ContDiffOn ℝ ∞ (timeDeriv F) (rectangle b) := by
  have ud := (uniqueDiffOn_Icc hb).prod (uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1))
  apply ((sm.fderivWithin ud (by simp : ∞ + 1 ≤ ∞)).clm_apply
    (contDiffOn_const (c := ((0, 1) : ℝ × ℝ)))).congr
  intro x hx
  have d : HasDerivWithinAt (fun t ↦ (x.1, t)) (0, 1) I₀ x.2 :=
    (hasDerivWithinAt_const _ _ _).prodMk (hasDerivWithinAt_id _ _)
  have maps : MapsTo (fun t ↦ (x.1, t)) I₀ (rectangle b) := fun _ ht ↦ ⟨hx.1, ht⟩
  have df := (sm.differentiableOn (by simp) x hx).hasFDerivWithinAt
  exact (df.comp_hasDerivWithinAt _ d maps).derivWithin (uniqueDiffOn_Icc zero_lt_one _ hx.2)

/-- Restrict a smooth family to one value of the parameter. -/
theorem smooth_slice {F : ℝ × ℝ → A} (sm : ContDiffOn ℝ ∞ F (rectangle b))
    {z : ℝ} (hz : z ∈ Icc 0 b) : ContDiffOn ℝ ∞ (fun t ↦ F (z, t)) I₀ :=
  sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ ht ↦ ⟨hz, ht⟩

/-- Nenciu’s (2.3) with D the preceding derivative and S the sum in (2.5). -/
def nenciuTerm (H P D S : A) := I • nenciuIntegral H P D + S - 2 * (P * S * P)

/-- With fixed contours, Nenciu’s (2.3) is smooth in H, P, D and S together. -/
lemma IsSpectral.smooth_nenciuTerm {H P : A} (spec : IsSpectral H P) (D S : A) :
    ContDiffAt ℝ ∞ (fun x : (A × A) × A × A ↦ nenciuTerm x.1.1 x.1.2 x.2.1 x.2.2)
      ((H, P), D, S) := by
  let x := ((H, P), D, S)
  have integral := (ContinuousLinearMap.restrictScalarsL ℂ A A ℝ ℝ).contDiff.contDiffAt
    |>.comp (H, P) spec.smooth_nenciuIntegral
  have d := contDiffAt_snd (𝕜 := ℝ) (n := ∞) (p := x)
  have off := (integral.comp x contDiffAt_fst).clm_apply d.fst
  have p := (contDiffAt_fst (𝕜 := ℝ) (n := ∞) (p := x)).snd
  exact ((off.const_smul I).add d.snd).sub
    ((contDiffAt_const (c := (2 : A))).mul ((p.mul d.snd).mul p))

/-- Nenciu’s recursion (2.2)–(2.5) starts from the spectral projection P of H. -/
def coefficient (H P : ℝ → A) : ℕ → ℝ → A
  | 0 => P
  | n + 1 => fun s ↦ nenciuTerm (H s) (P s) (derivWithin (coefficient H P n) I₀ s)
      (∑ m : Fin n, coefficient H P (m.val + 1) s * coefficient H P (n - m.val) s)
decreasing_by all_goals omega

/-- The coefficients at fixed parameter z. -/
def entry (G P : ℝ × ℝ → A) (n : ℕ) (x : ℝ × ℝ) :=
  coefficient (fun s ↦ G (x.1, s)) (fun s ↦ P (x.1, s)) n x.2

/-- A smooth Hamiltonian and its smooth spectral projection for parameters in [0,b], where b > 0. -/
structure IsRegular (G P : ℝ × ℝ → A) (b : ℝ) : Prop where
  /-- The parameter interval [0,b] has positive length. -/
  pos : 0 < b
  /-- The Hamiltonian is smooth. -/
  smooth : ContDiffOn ℝ ∞ G (rectangle b)
  /-- The projection is smooth. -/
  projection : ContDiffOn ℝ ∞ P (rectangle b)
  /-- P is the spectral projection of G at each point. -/
  spec : ∀ x ∈ rectangle b, IsSpectral (G x) (P x)

variable {G P : ℝ × ℝ → A}

/-- Every coefficient depends smoothly on the parameter and scaled time. -/
theorem IsRegular.smooth_entry (h : IsRegular G P b) (n : ℕ) :
    ContDiffOn ℝ ∞ (entry G P n) (rectangle b) := by
  induction n using Nat.caseStrongRecOn with
  | zero =>
    rw [show entry G P 0 = P by funext x; simp only [entry, coefficient]]
    exact h.projection
  | ind n ih =>
    have d := smooth_timeDeriv h.pos (ih n le_rfl)
    have sum := ContDiffOn.sum (s := Finset.univ) (fun (m : Fin n) _ ↦
      (ih (m.val + 1) m.isLt).mul (ih (n - m.val) (Nat.sub_le ..)))
    have step : entry G P (n + 1) = fun x ↦ nenciuTerm (G x) (P x) (timeDeriv (entry G P n) x)
        (∑ m : Fin n, entry G P (m.val + 1) x * entry G P (n - m.val) x) := by
      funext x
      rw [entry, coefficient]
      rfl
    rw [step]
    intro x hx
    exact ((h.spec x hx).smooth_nenciuTerm _ _).comp_contDiffWithinAt x
      (((h.smooth x hx).prodMk (h.projection x hx)).prodMk ((d x hx).prodMk (sum x hx)))

variable {H Q : ℝ → A} {s : ℝ}

/-- The coefficient of degree n in the square of the series. -/
private def square (E : ℕ → ℝ → A) (n : ℕ) (s : ℝ) :=
  ∑ m ∈ Finset.range (n + 1), E m s * E (n - m) s

/-- The adjoint map satisfies the product rule [H,XY] = [H,X] Y + X [H,Y]. -/
private lemma adjoint_mul (H X Y : A) : adjointMap H (X * Y) =
    adjointMap H X * Y + X * adjointMap H Y := by
  simp only [adjointMap_apply, sub_mul, mul_sub, mul_assoc, sub_add_sub_cancel]

/-- The equation [H, S] = i(D − (DP + PD)) for S. -/
abbrev SolvesTermEquation (H P D S : A) : Prop :=
  adjointMap H S = I • (D - (D * P + P * D))

/-- Let P be a spectral projection of H and let [H,S] = i(D − DP − PD). Then the term Y given by
Nenciu’s (2.3) satisfies Y = YP + PY + S and [H,Y] = iD. -/
private lemma term_equations {H P D S : A} (spec : IsSpectral H P)
    (sum : SolvesTermEquation H P D S) :
    let Y := nenciuTerm H P D S
    Y = Y * P + P * Y + S ∧ adjointMap H Y = I • D := by
  obtain ⟨X, eq, tw⟩ := spec.nenciuIntegral_spec D
  have move (Z : A) : adjointMap H (adjointMap P Z) = adjointMap P (adjointMap H Z) := by
    rw [adjointMap_apply P, map_sub, adjoint_mul, adjoint_mul, adjointMap_apply H P,
      spec.comm.eq, sub_self, zero_mul, mul_zero, zero_add, add_zero]
    rfl
  have p := spec.proj.1.eq
  have pp (Z : A) : P * (P * Z) = P * Z := by rw [← mul_assoc, p]
  -- The commutator of S with H is diagonal, so [P,[P,S]] vanishes.
  have diag : adjointMap P (adjointMap P S) = 0 := by
    apply spec.central
    rw [move, sum, map_smul, adjointMap_apply]
    simp only [mul_sub, sub_mul, add_mul, mul_add, mul_assoc, p, pp]
    apply smul_eq_zero_of_right
    abel
  dsimp only [nenciuTerm]
  rw [tw, two_mul]
  constructor
  · simp only [adjointMap_apply, sub_mul, mul_sub, mul_add, add_mul, smul_mul_assoc,
      mul_smul_comm, mul_assoc, pp, p, smul_sub] at diag ⊢
    rw [← sub_eq_zero]
    exact Eq.trans (by abel) (neg_eq_zero.mpr diag)
  · rw [map_sub, map_add, map_smul, move, eq, map_add, adjoint_mul, adjoint_mul,
      adjointMap_apply H P, spec.comm.eq, sub_self, zero_mul, mul_zero, zero_add, add_zero, sum]
    simp only [adjointMap_apply, sub_mul, mul_sub, mul_add, add_mul, smul_mul_assoc,
      mul_smul_comm, mul_assoc, pp, p, smul_add, smul_sub]
    abel

/-- Reversing the order of summation exchanges the two indices in a sum over pairs of total n. -/
private theorem reverse_sum (n : ℕ) (f : ℕ → ℕ → A) :
    (∑ m ∈ Finset.range (n + 1), f m (n - m)) = ∑ m ∈ Finset.range (n + 1), f (n - m) m := by
  simpa only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] using
    (Finset.Nat.sum_antidiagonal_swap (n := n) (f := fun a ↦ f a.1 a.2)).symm

/-- Reversing the order of summation exchanges the two indices in a sum over pairs of positive
integers of total n + 1. -/
private lemma reverse_interior (n : ℕ) (f : ℕ → ℕ → A) :
    (∑ m : Fin n, f (m.val + 1) (n - m.val)) = ∑ m : Fin n, f (n - m.val) (m.val + 1) := by
  rw [← Equiv.sum_comp Fin.revPerm (fun m : Fin n ↦ f (m.val + 1) (n - m.val))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have rev : (Fin.revPerm m).val = n - (m.val + 1) := Fin.val_rev m
  congr 1 <;> omega

/-- At s the equations [H, Eⱼ₊₁] = i Eⱼ′ hold for every j < n. -/
abbrev SolvesRecursionBelow (H : ℝ → A) (E : ℕ → ℝ → A) (s : ℝ) (n : ℕ) : Prop :=
  ∀ j < n, adjointMap (H s) (E (j + 1) s) = I • derivWithin (E j) I₀ s

/-- Let the smooth family Eₙ be the coefficient of degree n in the square of the series, and let
[H,Eⱼ₊₁] = iEⱼ′ for j < n. Then the sum of EₘEₙ₊₁₋ₘ over 1 ≤ m ≤ n has commutator
i(Eₙ′ − Eₙ′E₀ − E₀Eₙ′) with H. -/
private theorem compatibility {E : ℕ → ℝ → A} (n : ℕ) (hs : s ∈ I₀)
    (reg : ∀ j, ContDiffOn ℝ ∞ (E j) I₀) (eq : EqOn (E n) (square E n) I₀)
    (lower : SolvesRecursionBelow H E s n) :
    let D := derivWithin (E n) I₀ s
    adjointMap (H s) (∑ m : Fin n, E (m.val + 1) s * E (n - m.val) s) =
      I • (D - (D * E 0 s + E 0 s * D)) := by
  intro D
  have d j := ((reg j).differentiableOn (by simp) s hs).hasDerivWithinAt
  have diff := ((HasDerivWithinAt.fun_sum (u := Finset.range (n + 1))
    (A := fun m t ↦ E m t * E (n - m) t) fun m _ ↦ (d m).mul (d (n - m))).congr_of_mem
    (f₁ := E n) (fun _ ht ↦ eq ht) hs).derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)
  rw [Finset.sum_add_distrib, reverse_sum n (fun j k ↦ E j s * derivWithin (E k) I₀ s),
    ← Finset.sum_add_distrib, Finset.sum_range_succ] at diff
  simp only [Nat.sub_self] at diff
  unfold D
  rw [← eq_sub_of_add_eq diff.symm, Finset.sum_range, Finset.smul_sum, map_sum]
  simp_rw [adjoint_mul]
  rw [Finset.sum_add_distrib, reverse_interior n (fun j k ↦ E j s * adjointMap (H s) (E k s)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [lower _ m.isLt, smul_mul_assoc, mul_smul_comm, smul_add]

/-- Each positive coefficient Eₙ₊₁ equals the coefficient of degree n + 1 in the square of the
series, and its commutator [H,Eₙ₊₁] is iEₙ′. -/
private theorem equations (spec : ∀ s ∈ I₀, IsSpectral (H s) (Q s))
    (sm : ∀ j, ContDiffOn ℝ ∞ (coefficient H Q j) I₀) (n : ℕ) :
    let E := coefficient H Q
    ∀ s ∈ I₀, E (n + 1) s = square E (n + 1) s ∧
      adjointMap (H s) (E (n + 1) s) = I • derivWithin (E n) I₀ s := by
  intro E
  have init : E 0 = Q := by unfold E; rw [coefficient]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have sq : EqOn (E n) (square E n) I₀ := by
      intro t ht
      cases n with
      | zero => simpa [square, init] using (spec t ht).proj.1.eq.symm
      | succ j => exact (ih j (Nat.lt_succ_self j) t ht).1
    intro s hs
    have sum := compatibility (H := H) (E := E) n hs sm sq (fun j hj ↦ (ih j hj s hs).2)
    rw [init] at sum
    have step := term_equations (spec s hs) sum
    have val : E (n + 1) s = nenciuTerm (H s) (Q s) (derivWithin (E n) I₀ s)
        (∑ m : Fin n, E (m.val + 1) s * E (n - m.val) s) := by
      unfold E
      rw [coefficient]
    rw [square, Finset.sum_range_succ', Finset.sum_range_succ, Finset.sum_range]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_self, Nat.sub_zero, init, val]
    exact ⟨step.1.trans (by abel), step.2⟩

/-- The commutator of each positive coefficient is i times the preceding derivative. -/
theorem IsRegular.commutator (h : IsRegular G P b) (n : ℕ) {x : ℝ × ℝ}
    (hx : x ∈ rectangle b) :
    adjointMap (G x) (entry G P (n + 1) x) = I • timeDeriv (entry G P n) x :=
  (equations (H := fun t ↦ G (x.1, t)) (Q := fun t ↦ P (x.1, t))
    (fun _ ht ↦ h.spec _ ⟨hx.1, ht⟩) (fun j ↦ smooth_slice (h.smooth_entry j) hx.1)
    n x.2 hx.2).2

/-- If D and S are Hermitian and P is a spectral projection of H, the term given by Nenciu’s (2.3)
is Hermitian. -/
private lemma term_hermitian {H P D S : A} (spec : IsSpectral H P)
    (hs : IsHermitian S) (hd : IsHermitian D) : IsHermitian (nenciuTerm H P D S) := by
  obtain ⟨X, eq, tw⟩ := spec.nenciuIntegral_spec D
  have starEq := congrArg star eq
  simp only [adjointMap_apply, star_sub, star_mul, spec.herm.star_eq, spec.proj.2.star_eq,
    hd.star_eq] at starEq
  have same : adjointMap P (star X) = adjointMap P X := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply spec.central
    rw [map_sub, eq, adjointMap_apply, adjointMap_apply, ← neg_sub (star X * H),
      starEq, neg_sub, sub_self]
  change star (nenciuTerm H P D S) = _
  rw [nenciuTerm, tw, star_sub, star_add, star_smul, star_mul, star_mul, star_mul,
    spec.proj.2.star_eq, hs.star_eq, star_ofNat, mul_assoc P S, mul_two, two_mul]
  rw [Complex.star_def, Complex.conj_I, neg_smul, adjointMap_apply, star_sub, star_mul, star_mul,
    spec.proj.2.star_eq, ← smul_neg, neg_sub, ← adjointMap_apply, same, adjointMap_apply]

/-- The coefficients are Hermitian. Reversing the convolution exchanges the factors. -/
theorem IsRegular.hermitian (h : IsRegular G P b) (n : ℕ) :
    ∀ x ∈ rectangle b, IsHermitian (entry G P n x) := by
  induction n using Nat.caseStrongRecOn with
  | zero =>
    intro x hx
    rw [entry, coefficient]
    exact (h.spec x hx).proj.2
  | ind n ih =>
    intro x hx
    rw [entry, coefficient]
    apply term_hermitian (h.spec x hx)
    · let E (j : ℕ) := entry G P j x
      change star (∑ m : Fin n, E (m.val + 1) * E (n - m.val)) =
        ∑ m : Fin n, E (m.val + 1) * E (n - m.val)
      rw [star_sum, reverse_interior n (fun j k ↦ E j * E k)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      unfold E
      rw [star_mul, (ih _ (Nat.sub_le ..) x hx).star_eq, (ih _ m.isLt x hx).star_eq]
    let f (t : ℝ) := entry G P n (x.1, t)
    have eq : EqOn (fun t ↦ star (f t)) f I₀ := fun t ht ↦
      (ih n le_rfl (x.1, t) ⟨hx.1, ht⟩).star_eq
    change star (derivWithin f I₀ x.2) = derivWithin f I₀ x.2
    rw [← derivWithin.star]
    exact derivWithin_congr eq (eq hx.2)

end ContinuousEvolutions.Superadiabatic
end
