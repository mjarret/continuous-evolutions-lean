/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Corrections.TimeScale
public import ContinuousEvolutions.Preliminaries.IntegralEquation
public import ContinuousEvolutions.Corrections.TaylorNorm
import all ContinuousEvolutions.Matching.Smoothness
import all ContinuousEvolutions.Matching.Derivatives

/-!
# Rotating frame
-/

noncomputable section
namespace ContinuousEvolutions
open Set Finset
open Complex (I)
local notation "I₀" => Icc (0 : ℝ) 1
local notation "𝕁" => Icc (-1 / 2 : ℝ) (1 / 2)
namespace TaylorSeries
variable {A : Type*} [CStarAlgebra A] {H : ℝ → A} {N n K : ℕ} {s : ℝ}
local notation "𝒞" => C(𝕁, A)
/-- The family has the indicated number of continuous derivatives on [0,1]. -/
private abbrev IsSmoothAtOrder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : ℕ) (f : ℝ → E) := ContDiffOn ℝ j f I₀
/-- The Taylor term of order n − m from the mth correction. -/
private def term (Y : ℕ → ℝ → A) (n m : ℕ) : ℝ → 𝒞 :=
  liftTerm (n - m) ∘ iteratedDerivWithin (n - m) (Y m) I₀
/-- The coefficient of order n after translation by t/T on the centered unit. -/
private def taylorPath (Y : ℕ → ℝ → A) (n : ℕ) (z : ℝ) :=
  ∑ m ∈ range (n + 1), term Y n m z
/-- Rotate every coefficient of a path by the frozen Hamiltonian F. -/
private def rotated (F : A) (v : ℕ → ℝ → 𝒞) (n : ℕ) := rotation F ∘ v n
/-- Subtract the frozen Hamiltonian from the term of order zero. -/
private def offset (H : ℝ → A) (F : A) (n : ℕ) := fun z ↦
  -(if n = 0 then F else 0) + corrections H n z
/-- The generator coefficients in the frame of the frozen Hamiltonian. -/
private def gen (H : ℝ → A) (F : A) := rotated F (taylorPath (offset H F))
/-- Integration from the left endpoint followed by multiplication by −i. -/
private def prim : 𝒞 →L[ℝ] 𝒞 := (-I) • primitive
/-- The right endpoint of the centered unit. -/
private def edge : 𝕁 := ⟨1 / 2, by norm_num⟩
/-- At time t the rotated path is exp(itF) V(t) exp(−itF). -/
private lemma rotate_eval (F : A) (V : 𝒞) (t : 𝕁) :
    rotation F V t = conjH F (V t) t := by
  simp [rotation, exp_apply, conjH, evol, liftTerm, weight, ← Complex.coe_smul,
    smul_smul, mul_comm]

/-- At positive order n the generator coefficient in the frame of F is the Taylor coefficient
of the corrections conjugated by the constant evolution of F. -/
private lemma generator_eval (F : A) (hn : 0 < n) (z : ℝ) (t : 𝕁) :
    gen H F n z t = conjH F (taylorCoeff (corrections H) n z t) t := by
  rw [gen, rotated, Function.comp_apply, rotate_eval, taylorCoeff_eq_sum,
    taylorPath, ContinuousMap.sum_apply, sum_range_succ, sum_range_succ]
  congr 2
  · refine sum_congr rfl fun m hm ↦ ?_
    have h := Nat.sub_pos_of_lt (mem_range.mp hm)
    simp [term, liftTerm, weight, -Complex.ofReal_div, Complex.coe_smul,
      show iteratedDerivWithin (n - m) (offset H F m) I₀ z = _ from
        iteratedDerivWithin_const_add (f := corrections H m) h _]
  · simp [term, offset, hn.ne', liftTerm, weight]

/-- The constant evolution viewed as a path on the centered unit. -/
private def phase (G : A) : 𝒞 := NormedSpace.exp ((-I) • liftTerm 1 G)
/-- At time t the path of the constant evolution has value exp(−itG). -/
private lemma phase_apply (G : A) (t : 𝕁) : phase G t = evol G t := by
  simp [phase, exp_apply, evol, liftTerm, weight, ← Complex.coe_smul, smul_smul, mul_comm]
/-- The rotation exp(iτF)exp(−iτG) from the frame of G to that of F. The Dyson coefficients at
the center z are taken in the frame rotating with H(z), and conjugation by `frame F (H z)`
moves them to the frame rotating with F. Those that vanish at τ = ±1/2 still vanish there. -/
private def frame (F G : A) := star (phase F) * phase G
/-- The Dyson coefficients in the frozen frame. -/
private def framePath (H : ℝ → A) (F : A) (n : ℕ) (z : ℝ) :=
  frame F (H z) * pathDyson (cellPath H (corrections H) · z) n * star (frame F (H z))

/-- If H is of class C^N and sinc(ad H(s)/2) is invertible at every center s, the Dyson
coefficient of order n ≤ N in the frozen frame has N − n continuous derivatives in the center. -/
private lemma path_regular (na : HasInverseAverage H) (sm : IsSmoothAtOrder N H)
    (F : A) (hn : n ≤ N) :
    IsSmoothAtOrder (N - n) (framePath H F n) := by
  have d := (reads_dyson (G := fun H s m ↦ cellPath H (corrections H) m s) n
    (fun _ hm ↦ reads_cell hm (fun i _ ↦ reads_correction i))).regular na sm hn
  have f : IsSmoothAtOrder (N - n) (fun z ↦ frame F (H z)) :=
    (contDiffOn_const (c := star (phase F))).mul
      ((exp_lift (-I)).comp_contDiffOn (sm.of_le (by exact_mod_cast Nat.sub_le N n)))
  exact (f.mul d).mul ((starL' ℝ : 𝒞 ≃L[ℝ] 𝒞).contDiff.comp_contDiffOn f)
/-- The mixed products of generator and evolution coefficients. -/
private def cross (b z : ℕ → ℝ → 𝒞) (k : ℕ) :=
  (∑ i ∈ range k, b (i + 1) * z (k - i)) + (b 0 * z (k + 1) + -(z (k + 1) * b 0))
/-- Conjugation fixes Z₀ = 1. Differentiating the two frame factors gives [B₀, Zₖ₊₁]. -/
private lemma frame_equation {F : A} (hf : IsSelfAdjoint F) (na : HasInverseAverage H) (k : ℕ) :
    let b := gen H F
    let w := framePath H F
    EqOn (w (k + 1)) (prim ∘ (b (k + 1) + cross b w k)) I₀ := by
  intro b w z hz
  let L (t : ℝ) := star (evol F t) * evol (H z) t
  let g m := generatorCoeff (corrections H) m z
  let d := dysonCoeff g
  have val (n) (t : 𝕁) : w n z t = L t * d n t * star (L t) := by
    simp only [w, framePath, frame, ContinuousMap.mul_apply, ContinuousMap.star_apply,
      phase_apply, L, d,
      path_eval _ g (fun i _ ↦ cellPath_eval H _ (corrections_zero H) i z)]
  let V := (b (k + 1) + cross b w k) z
  have deriv (t : 𝕁) : HasDerivAt (fun u ↦ L u * d (k + 1) u * star (L u)) ((-I) • V t) t.val := by
    have cancel (G X : A) : evol G t * (evol G (-t) * X) = X := by
      rw [← mul_assoc, ← evol_add, add_neg_cancel, evol_zero, one_mul]
    have transport (X : A) :
        conjH F X t * L t = star (evol F t) * (X * evol (H z) t) := by
      simp only [L, conjH, star_evol hf, mul_assoc, cancel]
    have e : b 0 z t = conjH F (H z - F) t := by
      rw [show b = gen H F from rfl, gen, rotated, Function.comp_apply, rotate_eval]
      simp [offset, taylorPath, term, liftTerm, weight, corrections_zero, sub_eq_neg_add]
    have ci : star (-I) = I := by simp
    have dl : HasDerivAt L ((-I) • (b 0 z t * L t)) t.val := by
      refine ((hasDerivAt_evol F t).star.mul (hasDerivAt_evol (H z) t)).congr_deriv ?_
      rw [e, transport, star_mul, star_smul, ci, hf.star_eq]
      simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
      rw [sub_mul, mul_sub, smul_sub, neg_smul, neg_smul, sub_neg_eq_add, add_comm]
    have sa : star (b 0 z t) = b 0 z t := by
      simp [e, conjH, star_evol hf, hf.star_eq, (na.herm z hz).star_eq, mul_assoc]
    have dstar : HasDerivAt (fun u ↦ star (L u)) (I • (star (L t) * b 0 z t)) t.val := by
      refine dl.star.congr_deriv ?_
      rw [star_smul, ci, star_mul, sa]
    have move (i : ℕ) : L t * g (i + 1) t = b (i + 1) z t * L t := by
      rw [show b = gen H F from rfl, generator_eval _ i.succ_pos, transport]
      simp only [L, g, generatorCoeff, exp_adjointMap_eq_conjH, corrections_zero,
        conjH, mul_assoc, cancel]
    have unit : L t ∈ unitary A := mul_mem (Unitary.star_mem (evol_mem_unitary hf _))
      (evol_mem_unitary (na.herm z hz) _)
    have last : w (k - k) z t = 1 := by
      rw [val, Nat.sub_self, show d 0 t = 1 by simp [d, dysonCoeff], mul_one]
      exact Unitary.mul_star_self_of_mem unit
    let D := ∑ i ∈ range (k + 1), g (i + 1) t * d (k - i) t
    have middle : L t * D * star (L t) = b (k + 1) z t +
        ∑ i ∈ range k, b (i + 1) z t * w (k - i) z t := by
      have term (i : ℕ) : L t * (g (i + 1) t * d (k - i) t) * star (L t) =
          b (i + 1) z t * w (k - i) z t := by
        rw [val, ← mul_assoc (L t) (g (i + 1) t), move]
        simp only [mul_assoc]
      simp only [D, Finset.mul_sum, sum_mul, term]
      rw [sum_range_succ, last, mul_one, add_comm]
    have hd : HasDerivAt (d (k + 1)) ((-I) • D) t.val := by
      simpa [D, conv, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ', d, g] using
        dyson_deriv (corrections H) z (k + 1) t
    refine ((dl.mul hd).mul dstar).congr_deriv ?_
    rw [add_mul]
    simp only [Pi.mul_apply, smul_mul_assoc, mul_smul_comm, middle]
    rw [mul_assoc (b 0 z t) (L t), mul_assoc (b 0 z t) (L t * d (k + 1) t),
      ← mul_assoc (L t * d (k + 1) t) (star (L t)), ← val]
    simp [V, cross, smul_add, smul_sum]
    abel
  ext t
  rw [val, Function.comp_apply]
  let p := projIcc (-1 / 2 : ℝ) (1 / 2) (by norm_num)
  have eq (v : 𝕁) : V v = (V ∘ p) v.val := by simp [p]
  change _ = (-I) • primitive V t
  rw [primitive_eval V eq, ← intervalIntegral.integral_smul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u ↦ L u * d (k + 1) u * star (L u))
      _ (((V.continuous.comp continuous_projIcc).const_smul (-I)).intervalIntegrable ..)]
  · simp [d, dysonCoeff]
  intro v hv
  rw [uIcc_of_le t.property.1] at hv
  let u : 𝕁 := ⟨v, hv.1, hv.2.trans t.property.2⟩
  exact (deriv u).congr_deriv (congrArg ((-I) • ·) (eq u))

/-- If the Dyson coefficient of order n vanishes at the right endpoint of the unit, so does the
coefficient in the frozen frame. -/
private lemma framePath_edge_of_eq_zero {F : A} {n : ℕ} {z : ℝ}
    (he : dysonEndpoint (corrections H) n z = 0) : framePath H F n z edge = 0 := by
  simp only [framePath, ContinuousMap.mul_apply, path_eval _ _ (fun i _ ↦
    cellPath_eval H _ (corrections_zero H) i z)]
  change _ * dysonEndpoint (corrections H) n z * _ = _
  rw [he, mul_zero, zero_mul]

open TaylorNorm

/-- The terms of positive order in 1/T. -/
@[expose] public def tail {E : Type*} [Zero E] (f : ℕ → E) (n : ℕ) := if n = 0 then 0 else f n
/-- The term of order zero in 1/T. -/
@[expose] public def front {E : Type*} [Zero E] (f : ℕ → E) (n : ℕ) := if n = 0 then f n else 0

/-- The mixed products form the coefficient of order k + 1 in B Z − Z B₀, where Z keeps only its
terms of positive order in 1/T and B₀ is the term of order zero in B. -/
private lemma cross_eq (b z : ℕ → ℝ → 𝒞) (k : ℕ) :
    cauchyProduct b (tail z) (k + 1) - cauchyProduct (tail z) (front b) (k + 1) = cross b z k := by
  funext x
  have a : (∑ m ∈ range (k + 1), b m x * tail z (k + 1 - m) x) =
      ∑ m ∈ range (k + 1), b m x * z (k + 1 - m) x := by
    refine sum_congr rfl fun m hm ↦ ?_
    rw [tail, if_neg (Nat.sub_pos_of_lt (mem_range.mp hm)).ne']
  have c : (∑ m ∈ range (k + 1), tail z m x * front b (k + 1 - m) x) = 0 := by
    refine sum_eq_zero fun m hm ↦ ?_
    rw [front, if_neg (Nat.sub_pos_of_lt (mem_range.mp hm)).ne', Pi.zero_apply, mul_zero]
  rw [Pi.sub_apply, cauchyProduct, cauchyProduct, sum_range_succ, sum_range_succ _ (k + 1), a, c,
    sum_range_succ']
  simp only [Nat.sub_self, Nat.sub_zero, Nat.succ_sub_succ_eq_sub, cross, Pi.add_apply,
    Pi.mul_apply, Pi.neg_apply, sum_apply, tail, front, if_true, Nat.succ_ne_zero, if_false,
    Pi.zero_apply, mul_zero, add_zero, zero_add, sub_eq_add_neg, add_assoc]

variable {f : ℕ → ℝ → A}

/-- If H is of class C^N, the corrections of order n ≤ K ≤ N have N − n continuous derivatives,
also after F is subtracted from the term of order zero. -/
private lemma regular_offset (na : HasInverseAverage H) (sm : IsSmoothAtOrder N H)
    (hK : K ≤ N) (F : A) :
    IsRegular K N (offset H F) :=
  fun i hi ↦ contDiffOn_const.add ((reads_correction i).regular na sm (hi.trans hK))

/-- If each coefficient of order n ≤ K ≤ N has N − n continuous derivatives, so does each Taylor
coefficient of order n as a path on the centered unit. -/
private lemma regular_taylorPath (sf : IsRegular K N f) (hK : K ≤ N) :
    IsRegular K N (taylorPath f) := by
  intro n hn
  refine ContDiffOn.sum (f := fun m ↦ term f n m) fun m hm ↦ ?_
  have h := mem_range_succ_iff.mp hm
  exact (liftTerm (n - m)).contDiff.comp_contDiffOn
    (smooth_jet (m := n - m) (k := N - n) (sf m (h.trans hn)) (by omega))

/-- Rotation by a frozen Hamiltonian preserves the number of continuous derivatives of each
coefficient. -/
private lemma regular_rotated (F : A) {v : ℕ → ℝ → 𝒞} (sv : IsRegular K N v) :
    IsRegular K N (rotated F v) :=
  fun n hn ↦ (rotation F).contDiff.comp_contDiffOn (sv n hn)

/-- Keeping only the term of order zero in 1/T preserves the regularity of the coefficients. -/
private lemma regular_front {v : ℕ → ℝ → A} (sv : IsRegular K N v) : IsRegular K N (front v) := by
  intro n hn
  unfold front
  split
  · exact sv n hn
  exact contDiffOn_const

/-- Keeping only the terms of positive order in 1/T preserves the regularity of the coefficients. -/
private lemma regular_tail (sf : IsRegular K N f) : IsRegular K N (tail f) := by
  intro n hn
  unfold tail
  split
  · exact contDiffOn_const
  exact sf n hn

/-- A continuous linear map commutes with the derivative of order j on [0,1] of a function with
j continuous derivatives. -/
private lemma mapped {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {v : ℝ → E} {j : ℕ}
    (L : E →L[ℝ] G) (hv : IsSmoothAtOrder j v) (hs : s ∈ I₀) :
    iteratedDerivWithin j (L ∘ v) I₀ s = L (iteratedDerivWithin j v I₀ s) := by
  rw [iteratedDerivWithin, L.iteratedFDerivWithin_comp_left (hv _ hs)
    uniqueDiffOn_Icc_zero_one hs le_rfl]
  rfl

/-- Projection onto the centered unit interval. -/
private abbrev clamp := projIcc (-1 / 2 : ℝ) (1 / 2) (by norm_num)
/-- Evaluation of each path coefficient at the specified time. -/
private def atTime (v : ℕ → ℝ → 𝒞) (t : 𝕁) (n : ℕ) := ContinuousMap.evalCLM ℝ t ∘ v n

/-- Evaluation of the paths at a fixed time t preserves the regularity of the coefficients. -/
private lemma at_reg {v : ℕ → ℝ → 𝒞} (sv : IsRegular K N v) (t : 𝕁) :
    IsRegular K N (atTime v t) :=
  fun n hn ↦ (ContinuousMap.evalCLM ℝ t (M := A)).contDiff.comp_contDiffOn (sv n hn)

/-- Differentiation in the center commutes with evaluation of the paths at a fixed time t, for
orders n ≤ K and j derivatives with n + j ≤ N. -/
private lemma at_jet {v : ℕ → ℝ → 𝒞} (sv : IsRegular K N v) (hs : s ∈ I₀)
    {p : Idx} (hp : p ∈ tri K N) (t : 𝕁) :
    jet s (atTime v t) p = jet s v p t :=
  mapped _ (sv.at_index (mem_tri.mp hp).1 (mem_tri.mp hp).2) hs

/-- Differentiating and multiplying by 1/T a total of p times gives, at order n, the pth derivative
of the coefficient of order n − p if p ≤ n and zero otherwise. -/
private lemma iter_partial (f : ℕ → ℝ → A) (p n : ℕ) :
    partialD^[p] f n = if p ≤ n then iteratedDerivWithin p (f (n - p)) I₀ else 0 := by
  induction p generalizing n with
  | zero => simp
  | succ p ih =>
    rw [Function.iterate_succ_apply']
    cases n with
    | zero => simp [partialD]
    | succ n =>
      rw [partialD, ih]
      simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]
      split
      · exact funext fun _ ↦ (iteratedDerivWithin_succ ..).symm
      · simp

/-- For K ≤ N, repeated differentiation with multiplication by 1/T preserves the regularity of the
coefficients, since each lost derivative raises the order by one. -/
private lemma partial_reg (sf : IsRegular K N f) (hK : K ≤ N) (p : ℕ) :
    IsRegular K N (partialD^[p] f) := by
  intro n hn
  rw [iter_partial]
  split
  · exact smooth_jet (sf _ (by omega)) (by omega)
  exact contDiffOn_const

/-- At time t the Taylor coefficient of order n ≤ K is the sum over p ≤ K of tᵖ/p! times the
coefficient of order n after p differentiations, each multiplied by 1/T. -/
private lemma atTime_taylorPath (f : ℕ → ℝ → A) (hn : n ≤ K) (t : 𝕁) :
    atTime (taylorPath f) t n =
      ∑ p ∈ range (K + 1), (t.val ^ p / p.factorial) • partialD^[p] f n := by
  rw [← sum_subset (range_mono (Nat.succ_le_succ hn)) (by
    intro p _ h
    rw [iter_partial, if_neg (mt mem_range_succ_iff.mpr h), smul_zero])]
  funext x
  simp only [atTime, Function.comp_apply, ContinuousMap.evalCLM_apply, taylorPath, sum_apply,
    ContinuousMap.sum_apply]
  rw [← sum_range_reflect]
  refine sum_congr rfl fun p hp ↦ ?_
  have h := mem_range_succ_iff.mp hp
  rw [term, Function.comp_apply, iter_partial, if_pos h, Nat.add_sub_cancel, Nat.sub_sub_self h]
  simp [liftTerm, weight, -Complex.ofReal_div, Complex.coe_smul]

end TaylorSeries
end ContinuousEvolutions
end
