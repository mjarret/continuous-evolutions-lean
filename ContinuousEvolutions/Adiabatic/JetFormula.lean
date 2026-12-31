/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Adiabatic.Scaling

/-!
# Local dependence on derivatives

For curves approaching a constant Hamiltonian c, the same smooth function of their
first n derivatives gives the quantity under consideration. The chain rule shifts
the list of derivatives by one place.
-/

@[expose] public noncomputable section
namespace ContinuousEvolutions.Superadiabatic
open Set Filter
open scoped ContDiff Topology
local notation "I₀" => Icc (0 : ℝ) 1
variable {A : Type*} [CStarAlgebra A] {ι : Type*} {l : Filter ι}
variable {H Y Z : ι → ℝ → A} {c y w : A} {n k : ℕ}

/-- The values of a curve and its first n derivatives at t. -/
def derivatives (n : ℕ) (F : ℝ → A) (t : ℝ) (j : Fin (n + 1)) := derivOrder j F t

/-- At a constant Hamiltonian only the order-zero entry is nonzero. -/
def constantJet (n : ℕ) (c : A) (j : Fin (n + 1)) := if j.val = 0 then c else 0

/-- The derivatives approach those of the constant curve, uniformly on the unit interval. -/
def HasConstantJetLimit (l : Filter ι) (H : ι → ℝ → A) (c : A) : Prop :=
  ∀ n, Tendsto (fun p : ι × ℝ ↦ derivatives n (H p.1) p.2) (l ×ˢ 𝓟 I₀) (𝓝 (constantJet n c))

/-- Along the filter l one function of the first n derivatives of H gives Y on [0,1]. It is smooth
at the constant curve c and has the value y there. -/
def HasFormula (l : Filter ι) (H : ι → ℝ → A) (c : A) (n : ℕ) (Y : ι → ℝ → A) (y : A) : Prop :=
  ∃ F : (Fin (n + 1) → A) → A, ContDiffAt ℝ ∞ F (constantJet n c) ∧ F (constantJet n c) = y ∧
    ∀ᶠ i in l, ∀ t ∈ I₀, Y i t = F (derivatives n (H i) t)

namespace HasFormula

/-- Additional derivatives may be ignored. -/
lemma lift (h : HasFormula l H c n Y y) (le : n ≤ k) : HasFormula l H c k Y y := by
  obtain ⟨F, df, val, eq⟩ := h
  let p (x : Fin (k + 1) → A) (j : Fin (n + 1)) := x (j.castLE (Nat.succ_le_succ le))
  have id : p (constantJet k c) = constantJet n c := rfl
  exact ⟨F ∘ p, (show ContDiffAt ℝ ∞ F (p (constantJet k c)) by rwa [id]).comp _
    (by unfold p; fun_prop), val, eq⟩

/-- Smooth dependence gives convergence to the value at the constant curve. -/
lemma tendsto (h : HasFormula l H c n Y y) (lim : HasConstantJetLimit l H c) :
    Tendsto (fun p : ι × ℝ ↦ Y p.1 p.2) (l ×ˢ 𝓟 I₀) (𝓝 y) := by
  obtain ⟨F, df, rfl, eq⟩ := h
  apply (df.continuousAt.tendsto.comp (lim n)).congr'
  exact EventuallyEq.symm (eventually_prod_principal_iff.mpr eq)

/-- Products use no additional derivatives. -/
lemma mul (h : HasFormula l H c n Y y) (g : HasFormula l H c n Z w) :
    HasFormula l H c n (fun i t ↦ Y i t * Z i t) (y * w) := by
  obtain ⟨F, df, rfl, eq⟩ := h
  obtain ⟨G, dg, rfl, eq'⟩ := g
  refine ⟨fun x ↦ F x * G x, df.mul dg, rfl, ?_⟩
  filter_upwards [eq, eq'] with i hi hi' t ht
  rw [hi t ht, hi' t ht]

/-- A finite sum of local formulas has a common domain near the constant curve. -/
lemma sum {α : Type*} [Fintype α] {Y : α → ι → ℝ → A} {v : α → A}
    (h : ∀ j, HasFormula l H c n (Y j) (v j)) :
    HasFormula l H c n (fun i t ↦ ∑ j, Y j i t) (∑ j, v j) := by
  unfold HasFormula at h
  choose F df val eq using h
  refine ⟨fun x ↦ ∑ j, F j x, ContDiffAt.sum fun j _ ↦ df j,
    Finset.sum_congr rfl (fun j _ ↦ val j), ?_⟩
  filter_upwards [eventually_all.mpr eq] with i hi t ht
  exact Finset.sum_congr rfl fun j _ ↦ hi j t ht

/-- The coefficients Y₀, …, Y_k have formulas near the constant curve c. At c the first has the
value y and the others vanish. -/
abbrev HaveFormulas (l : Filter ι) (H : ι → ℝ → A) (c : A) (n k : ℕ) (Y : ℕ → ι → ℝ → A)
    (y : A) : Prop :=
  ∀ j : Fin (k + 1), HasFormula l H c n (Y j) (if j.val = 0 then y else 0)

/-- If all positive coefficients vanish on a constant curve, the sum has the
same value there as the zeroth coefficient. -/
lemma sum_range {Y : ℕ → ι → ℝ → A}
    (h : HaveFormulas l H c n k Y y) :
    HasFormula l H c n (fun i t ↦ ∑ j ∈ Finset.range (k + 1), Y j i t) y := by
  have eq : ∑ j : Fin (k + 1), (if j.val = 0 then y else 0) = y := by
    rw [← Finset.sum_range (fun j ↦ if j = 0 then y else 0)]
    simp
  have r := sum (Y := fun j : Fin (k + 1) ↦ Y j) h
  simpa only [Finset.sum_range, eq] using r

/-- The chain rule replaces the list H,…,H⁽ⁿ⁾ by H′,…,H⁽ⁿ⁺¹⁾ in the direction argument. -/
lemma deriv (h : HasFormula l H c n Y y) (lim : HasConstantJetLimit l H c)
    (sm : ∀ᶠ i in l, ContDiffOn ℝ ∞ (H i) I₀) :
    HasFormula l H c (n + 1) (fun i ↦ derivWithin (Y i) I₀) 0 := by
  obtain ⟨F, df, _, eq⟩ := h
  let p (x : Fin (n + 2) → A) (j : Fin (n + 1)) := x j.castSucc
  let v (x : Fin (n + 2) → A) (j : Fin (n + 1)) := x j.succ
  have d : ContDiffAt ℝ ∞ (fderiv ℝ F) (p (constantJet (n + 1) c)) :=
    df.fderiv_right (by simp)
  refine ⟨fun x ↦ fderiv ℝ F (p x) (v x),
    (d.comp _ (f := p) (by unfold p; fun_prop)).clm_apply (g := v) (by unfold v; fun_prop),
    by beta_reduce
       rw [show v (constantJet (n + 1) c) = 0 by ext; simp [v, constantJet], map_zero], ?_⟩
  have near := (lim n).eventually ((df.of_le (by simp : 1 ≤ ∞)).eventually (by simp))
  filter_upwards [eq, sm, eventually_prod_principal_iff.mp near] with i hi reg dn t ht
  let u := derivatives n (H i)
  have du : HasDerivWithinAt u (v (derivatives (n + 1) (H i) t)) I₀ t := by
    refine hasDerivWithinAt_pi.mpr fun j ↦ ?_
    simp only [v, derivatives, u, Fin.val_succ, derivOrder, iteratedDerivWithin_succ]
    exact (reg.differentiableOn_iteratedDerivWithin
      (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top _)) (uniqueDiffOn_Icc zero_lt_one)
      t ht).hasDerivWithinAt
  have dd := ((dn t ht).differentiableAt (by simp)).hasFDerivAt
  exact ((dd.comp_hasDerivWithinAt t du).congr_of_mem hi ht).derivWithin
    (uniqueDiffOn_Icc zero_lt_one _ ht)

/-- On [0,1] each Y(t) is a Hamiltonian that commutes with the orthogonal projection Z(t). -/
abbrev HasCommutingProjections (Y Z : ℝ → A) : Prop :=
  ∀ t ∈ I₀, IsHamiltonian (Y t) ∧ IsStarProjection (Z t) ∧ Commute (Y t) (Z t)

/-- The Riesz contours stay fixed near the constant curve. The spectral projection
is therefore a smooth function of the same derivatives. -/
lemma projection (h : HasFormula l H c n Y y) (lim : HasConstantJetLimit l H c)
    (spec : IsSpectral y w) (conv : Tendsto (fun p : ι × ℝ ↦ Z p.1 p.2) (l ×ˢ 𝓟 I₀) (𝓝 w))
    (proj : ∀ᶠ i in l, HasCommutingProjections (Y i) (Z i)) :
    HasFormula l H c n Z w := by
  obtain ⟨g, dg, base, eq⟩ := spec.branch
  have near := ((h.tendsto lim).prodMk_nhds conv).eventually eq
  obtain ⟨F, df, rfl, hf⟩ := h
  refine ⟨g ∘ F, dg.comp _ df, base, ?_⟩
  filter_upwards [hf, proj, eventually_prod_principal_iff.mp near] with i hi hp he t ht
  rw [Function.comp_apply, ← hi t ht]
  obtain ⟨herm, p, c⟩ := hp t ht
  exact (he t ht herm p c).symm

/-- Near the constant curve c the families G and P are smooth functions of the derivatives of the
smooth curves H. At c the value of G is c, and the value of P is a spectral projection p of c. -/
structure HasSpectralFormulas (l : Filter ι) (H : ι → ℝ → A) (c : A) (k : ℕ) (G P : ι → ℝ → A)
    (p : A) : Prop where
  /-- The curves and their derivatives approach the constant curve c. -/
  limit : HasConstantJetLimit l H c
  /-- The curves are smooth. -/
  smooth : ∀ᶠ i in l, ContDiffOn ℝ ∞ (H i) I₀
  /-- The formula for G, with value c at the constant curve. -/
  hamiltonian : HasFormula l H c k G c
  /-- The formula for P, with value p at the constant curve. -/
  projection : HasFormula l H c k P p
  /-- The operator p is the spectral projection of c for an isolated part of its spectrum. -/
  spectral : IsSpectral c p

/-- With fixed contours, Nenciu’s (2.3) gives the solution of his equations (2.6) and
(2.7) as a smooth function of the derivatives through one order higher than its predecessor. -/
lemma coefficient_formula {G P : ι → ℝ → A} {p : A}
    (h : HasSpectralFormulas l H c k G P p) (n : ℕ) :
    HasFormula l H c (k + n) (fun i ↦ coefficient (G i) (P i) n) (if n = 0 then p else 0) := by
  obtain ⟨lim, sm, gen, pr, spec⟩ := h
  induction n using Nat.caseStrongRecOn with
  | zero => simpa only [coefficient, Nat.add_zero, if_true] using pr
  | ind n ih =>
    rw [Nat.add_succ]
    let E (m : ℕ) (i : ι) := coefficient (G i) (P i) m
    have lower (j) (hj : 1 ≤ j) (le : j ≤ n) : HasFormula l H c (k + n + 1) (E j) 0 := by
      simpa only [if_neg (Nat.ne_of_gt hj)] using
        (ih j le).lift (show k + j ≤ k + n + 1 by omega)
    have prod (m : Fin n) : HasFormula l H c (k + n + 1)
        (fun i t ↦ E (m.val + 1) i t * E (n - m.val) i t) 0 := by
      simpa only [mul_zero] using (lower (m.val + 1) (Nat.succ_pos _) m.isLt).mul
        (lower (n - m.val) (by omega) (Nat.sub_le ..))
    obtain ⟨F, df, f, hf⟩ := gen.lift (show k ≤ k + n + 1 by omega)
    obtain ⟨R, dr, r, hr⟩ := pr.lift (show k ≤ k + n + 1 by omega)
    obtain ⟨U, du, u, hu⟩ := sum (v := fun _ ↦ (0 : A)) prod
    obtain ⟨V, dv, v, hv⟩ := (ih n le_rfl).deriv lim sm
    let x := constantJet (k + n + 1) c
    have spec' : IsSpectral (F x) (R x) := by unfold x; rwa [f, r]
    refine ⟨fun z ↦ nenciuTerm (F z) (R z) (V z) (U z), ?_, ?_, ?_⟩
    · exact (spec'.smooth_nenciuTerm _ _).comp x ((df.prodMk dr).prodMk (dv.prodMk du))
    · simp [nenciuTerm, u, v]
    filter_upwards [hf, hr, hu, hv] with i fi ri ui vi t ht
    rw [coefficient]
    beta_reduce
    rw [← fi t ht, ← ri t ht, ← ui t ht, ← vi t ht]

/-- Summing through k uses derivatives through 2k. -/
lemma series {G P : ι → ℝ → A} {p : A}
    (h : HasSpectralFormulas l H c k G P p) :
    HasFormula l H c (k + k)
      (fun i t ↦ ∑ j ∈ Finset.range (k + 1), coefficient (G i) (P i) j t) p := by
  apply sum_range (Y := fun j i ↦ coefficient (G i) (P i) j)
  intro j
  exact (coefficient_formula h j).lift
    (Nat.add_le_add_left (Nat.le_of_lt_succ j.isLt) k)

end HasFormula

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "Op" => E →L[ℂ] E

/-- For rescaled curves all powers of z already occur in the derivatives. -/
def correctedSum (k : ℕ) (F : ℝ → A) (t : ℝ) :=
  ∑ j ∈ Finset.range (k + 1), corrections F j t

/-- The first k corrections use derivatives through order k. At a constant
Hamiltonian c the corrected Hamiltonian is c itself. -/
theorem correctedSum_formula {H : ι → ℝ → Op} {c : Op} (k : ℕ)
    (hc : IsHamiltonian c) (unit : IsUnit (sincAd c))
    (na : ∀ᶠ i in l, HasInverseAverage (H i)) (sm : ∀ᶠ i in l, ContDiffOn ℝ ∞ (H i) I₀) :
    HasFormula l H c k (fun i ↦ correctedSum k (H i)) c := by
  let B := fun _ : ℝ ↦ c
  have inv : HasInverseAverage B := ⟨fun _ _ ↦ hc, fun _ _ ↦ unit⟩
  have spec {F : ℝ → Op} (h : HasInverseAverage F) : IsNonAliasedFamily F :=
    (isNonAliasedFamily_iff h.herm).mpr h.nonAliased
  apply HasFormula.sum_range (Y := fun j i ↦ corrections (H i) j)
  intro j
  apply HasFormula.lift (n := j.val) _ (Nat.le_of_lt_succ j.isLt)
  by_cases hj : j.val = 0
  · refine ⟨fun x ↦ x 0, (contDiff_apply ℝ Op _).contDiffAt, by simp [constantJet, hj], ?_⟩
    exact Eventually.of_forall fun _ _ _ ↦ by simp [derivatives, hj, corrections_zero]
  have pos := Nat.one_le_iff_ne_zero.mpr hj
  obtain ⟨F, df, formula⟩ := corrections_cancel_dyson (E := E) j pos
  refine ⟨F, df _ (by simpa [constantJet] using unit), ?_, ?_⟩
  · have eq := (formula (Nat.lt_succ_self _) B inv.herm contDiffOn_const (spec inv)
      0 (by simp)).2.2.1
    have flat := corrections_scale (X := 1) inv contDiffOn_const
      (show IsRescaling (fun _ ↦ 0) 0 from ⟨fun _ _ ↦ by simp, contDiffOn_const,
        fun _ _ ↦ hasDerivWithinAt_const ..⟩) (fun _ _ ↦ Commute.one_left _) j 0 (by simp)
    have jets : (fun i : Fin (j.val + 1) ↦ derivOrder i B 0) = constantJet j c := by
      funext i
      exact iteratedDerivWithin_const
    rw [jets] at eq
    rw [← eq, if_neg hj]
    simpa only [B, Function.comp_def, one_mul, zero_pow hj, zero_smul] using flat
  filter_upwards [na, sm] with i hi si t ht
  exact (formula (Nat.lt_succ_self _) (H i) hi.herm (contDiffOn_infty.mp si _)
    (spec hi) t ht).2.2.1

end ContinuousEvolutions.Superadiabatic
end
