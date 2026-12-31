/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module
public import ContinuousEvolutions.Matching.Smoothness

/-!
# Smooth dependence on the first n derivatives
-/

@[expose] public noncomputable section
namespace ContinuousEvolutions
open Set Complex
open scoped ContDiff
local notation "I₀" => Icc (0 : ℝ) 1
local notation "𝕁" => Icc (-1/2 : ℝ) (1/2)
variable {A : Type*} [CStarAlgebra A]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]

/-- One function of H, H′, …, H⁽ⁿ⁾ at the point gives the value for every Hermitian Cⁿ family H
with invertible sinc(ad H(s)/2). It is smooth where this operator is invertible. -/
def HasJetFormula (n : ℕ) (Y : (ℝ → A) → ℝ → E) : Prop :=
  ∃ f : (Fin (n + 1) → A) → E,
    (∀ x, IsUnit (sincAd (x 0)) → ContDiffAt ℝ ∞ f x) ∧
    ∀ H, HasInverseAverage H → ContDiffOn ℝ n H I₀ → ∀ s ∈ I₀,
      Y H s = f (fun i ↦ iteratedDerivWithin i H I₀ s)

variable {n k : ℕ} {Y : (ℝ → A) → ℝ → E}

/-- The first coordinate of the jet gives H itself. -/
theorem reads_input (n : ℕ) : HasJetFormula n (fun H : ℝ → A ↦ H) :=
  ⟨fun x ↦ x 0, fun _ _ ↦ (contDiff_apply ℝ A _).contDiffAt, by simp⟩

/-- A value that depends smoothly on H and its first n derivatives also depends smoothly on
H and its first k derivatives for every k ≥ n. -/
private theorem HasJetFormula.lift (h : HasJetFormula n Y) (le : n ≤ k) : HasJetFormula k Y := by
  obtain ⟨f, df, ef⟩ := h
  let p (x : Fin (k + 1) → A) (i : Fin (n + 1)) := x (i.castLE (Nat.succ_le_succ le))
  exact ⟨f ∘ p, fun x hx ↦ (df (p x) hx).comp x (by unfold p; fun_prop),
    fun H na hH ↦ ef H na (hH.of_le (by exact_mod_cast le))⟩

/-- The chain rule gives Yₗ′ = dFₗ(H,…,H⁽ˡ⁾)[H′,…,H⁽ˡ⁺¹⁾]. -/
private theorem HasJetFormula.deriv (h : HasJetFormula n Y) :
    HasJetFormula (n + 1) (fun H ↦ derivWithin (Y H) I₀) := by
  obtain ⟨f, df, ef⟩ := h
  let p (x : Fin (n + 2) → A) (i : Fin (n + 1)) := x i.castSucc
  let v (x : Fin (n + 2) → A) (i : Fin (n + 1)) := x i.succ
  refine ⟨fun x ↦ fderiv ℝ f (p x) (v x), fun x hx ↦ ?_, fun H na hH s hs ↦ ?_⟩
  · have d : ContDiffAt ℝ ∞ (fderiv ℝ f) (p x) := (df (p x) hx).fderiv_right (by simp)
    exact (d.comp x (f := p) (by unfold p; fun_prop)).clm_apply (g := v) (by unfold v; fun_prop)
  · let u (t : ℝ) (i : Fin (n + 1)) := iteratedDerivWithin i H I₀ t
    let w (i : Fin (n + 1)) := iteratedDerivWithin (i.val + 1) H I₀ s
    have du : HasDerivWithinAt u w I₀ s := by
      refine hasDerivWithinAt_pi.mpr fun i ↦ ?_
      simp only [w, u, iteratedDerivWithin_succ]
      exact (hH.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr i.isLt)
        (uniqueDiffOn_Icc zero_lt_one) s hs).hasDerivWithinAt
    have unit : IsUnit (sincAd (u s 0)) := by simpa [u] using na.nonAliased s hs
    have dd := (df (u s) unit).differentiableAt (by simp) |>.hasFDerivAt
    exact ((dd.comp_hasDerivWithinAt s du).congr_of_mem
      (ef H na (hH.of_le (by exact_mod_cast n.le_succ))) hs).derivWithin
      (uniqueDiffOn_Icc zero_lt_one s hs)

/-- Each differentiation raises the highest derivative of H needed by at most one. -/
private theorem HasJetFormula.iter (h : HasJetFormula n Y) (j : ℕ) :
    HasJetFormula (n + j) (fun H ↦ iteratedDerivWithin j (Y H) I₀) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    convert ih.deriv using 1
    exact funext fun _ ↦ funext fun _ ↦ iteratedDerivWithin_succ

/-- A smooth function of a value that depends smoothly on H and its first n derivatives
depends smoothly on them too. -/
private theorem HasJetFormula.map (h : HasJetFormula n Y) (g : E → L) (dg : ContDiff ℝ ∞ g) :
    HasJetFormula n (fun H s ↦ g (Y H s)) := by
  obtain ⟨f, df, ef⟩ := h
  exact ⟨g ∘ f, fun x hx ↦ dg.contDiffAt.comp x (df x hx),
    fun H na hH s hs ↦ congrArg g (ef H na hH s hs)⟩

/-- If a bounded linear map and a vector both depend smoothly on H and its first n derivatives,
then so does the map applied to the vector. -/
private theorem HasJetFormula.apply {F : (ℝ → A) → ℝ → E →L[ℝ] L}
    (hf : HasJetFormula n F) (hy : HasJetFormula n Y) :
    HasJetFormula n (fun H s ↦ F H s (Y H s)) := by
  obtain ⟨f, df, ef⟩ := hf
  obtain ⟨g, dg, eg⟩ := hy
  exact ⟨fun x ↦ f x (g x), fun x hx ↦ (df x hx).clm_apply (dg x hx),
    fun H na hH s hs ↦ by simp only [ef H na hH s hs, eg H na hH s hs]⟩

/-- A finite sum of values that depend smoothly on H and its first n derivatives depends smoothly
on them too. -/
private theorem reads_sum {ι : Type*} {a : Finset ι} {F : ι → (ℝ → A) → ℝ → E}
    (h : ∀ i ∈ a, HasJetFormula n (F i)) : HasJetFormula n (fun H s ↦ ∑ i ∈ a, F i H s) := by
  classical
  unfold HasJetFormula at h
  choose! f df ef using h
  exact ⟨fun x ↦ ∑ i ∈ a, f i x, fun x hx ↦ ContDiffAt.sum fun i hi ↦ df i hi x hx,
    fun H na hH s hs ↦ Finset.sum_congr rfl fun i hi ↦ ef i hi H na hH s hs⟩

local notation "𝒞" => C(𝕁, A)

/-- The Dyson coefficients in Lemma 3.6(ii) depend smoothly on H and its derivatives.

The paper cites Dieudonné, *Foundations of Modern Analysis*, (8.11.2) for this step: if f is smooth
in τ and in further variables, then so is its integral from −½ to τ. Mathlib does not state the
theorem in this form. Here each path τ ↦ f(τ) on [−½,½] is one point of the space of continuous
paths. Integration from −½ is a continuous linear map on that space, so it preserves smooth
dependence on H and its derivatives, for all τ at once. The induction is that of the paper. -/
private theorem reads_dyson {G : (ℝ → A) → ℝ → ℕ → 𝒞} (q : ℕ)
    (h : ∀ m ≤ q, HasJetFormula n (fun H s ↦ G H s m)) :
    HasJetFormula n (fun H s ↦ pathDyson (G H s) q) := by
  induction q using Nat.caseStrongRecOn with
  | zero =>
    simp only [pathDyson]
    exact ⟨fun _ ↦ 1, fun _ _ ↦ contDiffAt_const, fun _ _ _ _ _ ↦ rfl⟩
  | ind q ih =>
    simp only [pathDyson]
    let L := (-I) • (primitive (E := A))
    refine HasJetFormula.map ?_ L L.contDiff
    apply reads_sum
    intro m hm
    have prod := (h (m + 1) (Finset.mem_range.mp hm)).map
      (ContinuousLinearMap.mul ℝ 𝒞) (by fun_prop)
    exact prod.apply (ih (q-m) (Nat.sub_le ..) fun j hj ↦ h j (by omega))

/-- Each Taylor term uses Yₗ⁽ʲ⁾ with l + j = m, hence at most m derivatives of H. -/
private theorem reads_cell {q m : ℕ} {Y : (ℝ → A) → ℕ → ℝ → A} (hm : m ≤ q)
    (ih : ∀ l ≤ m, HasJetFormula l (fun H ↦ Y H l)) :
    HasJetFormula q (fun H ↦ cellPath H (Y H) m) := by
  have rot : ContDiff ℝ ∞ (rotation (A := A)) := by
    unfold rotation
    have left := exp_lift (R := A) (n := ∞) I
    have right := exp_lift (R := A) (n := ∞) (-I)
    fun_prop
  unfold cellPath
  apply ((reads_input q).map rotation rot).apply
  apply reads_sum
  intro l hl
  have le : l ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  refine HasJetFormula.map ?_ (liftTerm (E := A) (m-l)) (liftTerm (E := A) (m-l)).contDiff
  exact ((ih l le).iter (m-l)).lift (by rwa [Nat.add_sub_of_le le])

/-- The remainder uses only orders l < q + 1. Applying the inverse sinc gives Y_{q+1}
as a smooth function of H and its first q + 1 derivatives. -/
theorem hasJetFormula_corrections_succ (q : ℕ)
    (ih : ∀ l ≤ q, HasJetFormula l (fun H : ℝ → A ↦ corrections H l)) :
    HasJetFormula (q + 1) (fun H : ℝ → A ↦ corrections H (q + 1)) := by
  let b : 𝕁 := ⟨1/2, by norm_num⟩
  let G (H : ℝ → A) (s : ℝ) (m : ℕ) := cellPath H (before (q + 1) (corrections H)) m s
  let ev := ContinuousMap.evalCLM ℝ b (M := A)
  have entries (m : ℕ) (hm : m ≤ q + 1) : HasJetFormula (q + 1) (fun H s ↦ G H s m) := by
    apply reads_cell (Y := fun H ↦ before (q + 1) (corrections H)) hm
    intro l _
    by_cases lt : l < q + 1
    · simpa only [before, if_pos lt] using ih l (Nat.le_of_lt_succ lt)
    simp only [before, if_neg lt]
    exact ⟨fun _ ↦ 0, fun _ _ ↦ contDiffAt_const, fun _ _ _ _ _ ↦ rfl⟩
  obtain ⟨R, smooth, rem⟩ := (reads_dyson (G := G) (q + 1) entries).map ev ev.contDiff
  refine ⟨fun x ↦ (-I) • Ring.inverse (sincAd (x 0)) (R x), fun x hx ↦ ?_, fun H na reg s hs ↦ ?_⟩
  · let r := ContinuousLinearMap.restrictScalarsL (𝕜 := ℂ) (E := A) (F := A)
      (𝕜' := ℝ) (𝕜'' := ℝ)
    have inv := (inverse_average_at (n := ∞) hx).comp x (contDiff_apply ℝ A 0).contDiffAt
    exact ((r.contDiff.contDiffAt.comp x inv).clm_apply (smooth x hx)).const_smul (-I)
  · simp only [← rem H na reg s hs, Fin.val_zero, iteratedDerivWithin_zero,
      correction_recursion H (Nat.succ_pos q)]
    exact congrArg (fun Z ↦ (-I) • Ring.inverse (sincAd (H s)) Z)
      (path_eval _ _ (fun m _ ↦
        cellPath_eval H (before (q + 1) (corrections H))
          (by simp [before, corrections_zero])
          m s) (q + 1) b).symm

/-- The derivatives H through H⁽ⁿ⁾ all have N − n continuous derivatives. -/
theorem HasJetFormula.regular (h : HasJetFormula n Y) {H : ℝ → A} {N : ℕ}
    (na : HasInverseAverage H) (reg : ContDiffOn ℝ N H I₀) (hn : n ≤ N) :
    ContDiffOn ℝ (N - n : ℕ) (Y H) I₀ := by
  obtain ⟨F, smooth, jets⟩ := h
  let x (t : ℝ) (i : Fin (n + 1)) := iteratedDerivWithin i H I₀ t
  have dx : ContDiffOn ℝ (N - n : ℕ) x I₀ :=
    contDiffOn_pi.mpr fun i ↦ smooth_jet reg (by have := i.isLt; omega)
  refine ContDiffOn.congr (f := F ∘ x) ?_ (jets H na (reg.of_le (by exact_mod_cast hn)))
  intro t ht
  have u : IsUnit (sincAd (x t 0)) := by simpa [x] using na.nonAliased t ht
  exact ((smooth _ u).of_le (WithTop.coe_le_coe.mpr le_top)).comp_contDiffWithinAt t (dx t ht)

end ContinuousEvolutions
end
