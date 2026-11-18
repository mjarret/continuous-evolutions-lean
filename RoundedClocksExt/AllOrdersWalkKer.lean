/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersWalkNF

/-!
# Driver 8, (F1): a concrete kernel class (stratified smoothness, normalform.tex Remark `rem:strata`)

Fix an open set `Ω ⊆ {y : Fin d → ℝ | y injective}` (e.g. the injective vectors, or the non-aliased ones).

* `StratSmooth Ω f`: for every vertex list `cs`, `y ↦ f (cs.map y)` is `C^∞` on `Ω`. A kernel is read only on lists of
  eigenvalues along walks, and on such lists equal values come from equal vertices; so this is smoothness on each
  stratum, with no condition across coincidences (`−𝒩(x)/x ~ −1/(12x)` is allowed).
* `pDeriv f i L`: the partial derivative "by class": shift all entries equal to `L_i` together, divide by their number.
* `kerDeriv_of_stratSmooth`: stratified-smooth kernels have the partial derivatives `pDeriv` along the walks of any
  family whose eigenvalue vector stays in `Ω` (with `λ_v' = (h₁)_vv`).
* `kerClass_stratSmooth`: `{f | StratSmooth Ω f}` with `pDeriv` is a `KerClass`.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- Smooth on every stratum: `y ↦ f (cs.map y)` is `C^∞` on `Ω` for every vertex list `cs`. -/
def StratSmooth (Ω : Set (Fin d → ℝ)) (f : List ℝ → ℂ) : Prop :=
  ∀ cs : List (Fin d), ContDiffOn ℝ ∞ (fun y : Fin d → ℝ ↦ f (cs.map y)) Ω

/-- The unit vector `e_a`. -/
def ev (a : Fin d) : Fin d → ℝ := Pi.single a 1

open Classical in
/-- The partial derivative by class at position `i`. -/
def pDeriv (f : List ℝ → ℂ) (i : ℕ) (L : List ℝ) : ℂ :=
  (getElem? L i).elim 0 fun x ↦ ((L.count x : ℂ))⁻¹ * deriv (fun ε : ℝ ↦ f (L.map fun z ↦ if z = x then z + ε else z)) 0

/-- On an injective `y`, shifting the class of `y a` is moving `y` along `e_a`. -/
theorem map_shift_eq {y : Fin d → ℝ} (hy : Function.Injective y) (cs : List (Fin d)) (a : Fin d) (ε : ℝ) :
    (cs.map y).map (fun z ↦ if z = y a then z + ε else z) = cs.map (y + ε • ev a) := by
  rw [List.map_map]
  refine List.map_congr_left fun b _ ↦ ?_
  simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ev]
  by_cases hb : b = a
  · subst hb; simp [ev, Pi.single_apply]
  · rw [if_neg (fun h ↦ hb (hy h))]; simp [ev, Pi.single_apply, hb]

theorem count_map_inj {y : Fin d → ℝ} (hy : Function.Injective y) (cs : List (Fin d)) (a : Fin d) :
    (cs.map y).count (y a) = cs.count a := by
  classical
  exact List.count_map_of_injective cs y hy a

/-- The class derivative of a stratified-smooth kernel is the partial derivative of its stratum function. -/
theorem pDeriv_map {Ω : Set (Fin d → ℝ)} (hΩo : IsOpen Ω) (hΩ : ∀ y ∈ Ω, Function.Injective y) {f : List ℝ → ℂ}
    (hf : StratSmooth Ω f) (cs : List (Fin d)) (i : ℕ) {y : Fin d → ℝ} (hy : y ∈ Ω) :
    pDeriv f i (cs.map y) = (getElem? cs i).elim 0 fun a ↦
      ((cs.count a : ℂ))⁻¹ * fderiv ℝ (fun y ↦ f (cs.map y)) y (ev a) := by
  classical
  rw [pDeriv, List.getElem?_map]
  cases hci : cs[i]? with
  | none => rfl
  | some a =>
    simp only [Option.map_some, Option.elim_some]
    rw [count_map_inj (hΩ y hy)]
    congr 1
    have hd : HasFDerivAt (fun y ↦ f (cs.map y)) (fderiv ℝ (fun y ↦ f (cs.map y)) y) y :=
      ((hf cs).differentiableOn (by simp) y hy |>.differentiableAt (hΩo.mem_nhds hy)).hasFDerivAt
    have hl : HasDerivAt (fun ε : ℝ ↦ y + ε • ev a) (ev a) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ev a)).const_add y
    have hc := (show HasFDerivAt (fun y ↦ f (cs.map y)) (fderiv ℝ (fun y ↦ f (cs.map y)) (y + (0 : ℝ) • ev a))
      (y + (0 : ℝ) • ev a) by simpa using hd).comp_hasDerivAt (0 : ℝ) hl
    rw [show (fun ε : ℝ ↦ f ((cs.map y).map fun z ↦ if z = y a then z + ε else z)) =
      (fun y ↦ f (cs.map y)) ∘ (fun ε : ℝ ↦ y + ε • ev a) from
        funext fun ε ↦ by rw [Function.comp_apply, map_shift_eq (hΩ y hy)]]
    rw [hc.deriv]
    simp

/-- A stratum function does not depend on vertices outside the list. -/
theorem fderiv_stratum_eq_zero {Ω : Set (Fin d → ℝ)} (hΩo : IsOpen Ω) {f : List ℝ → ℂ} (hf : StratSmooth Ω f)
    (cs : List (Fin d)) {y : Fin d → ℝ} (hy : y ∈ Ω) {v : Fin d} (hv : v ∉ cs) :
    fderiv ℝ (fun y ↦ f (cs.map y)) y (ev v) = 0 := by
  have hd : HasFDerivAt (fun y ↦ f (cs.map y)) (fderiv ℝ (fun y ↦ f (cs.map y)) y) y :=
    ((hf cs).differentiableOn (by simp) y hy |>.differentiableAt (hΩo.mem_nhds hy)).hasFDerivAt
  have hl : HasDerivAt (fun ε : ℝ ↦ y + ε • ev v) (ev v) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ev v)).const_add y
  have hc := (show HasFDerivAt (fun y ↦ f (cs.map y)) (fderiv ℝ (fun y ↦ f (cs.map y)) (y + (0 : ℝ) • ev v))
    (y + (0 : ℝ) • ev v) by simpa using hd).comp_hasDerivAt (0 : ℝ) hl
  have hconst : ((fun y ↦ f (cs.map y)) ∘ fun ε : ℝ ↦ y + ε • ev v) = fun _ ↦ f (cs.map y) := by
    funext ε
    simp only [Function.comp_apply]
    congr 1
    refine List.map_congr_left fun b hb ↦ ?_
    have hbv : b ≠ v := fun h ↦ hv (h ▸ hb)
    simp [ev, Pi.single_apply, hbv]
  rw [hconst] at hc
  simpa using hc.unique (hasDerivAt_const (0 : ℝ) (f (cs.map y)))

theorem sum_range_getD {α : Type*} (L : List α) (v : α) (φ : α → ℂ) :
    ∑ i ∈ Finset.range L.length, φ (L.getD i v) = (L.map φ).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih]

/-- **Stratified-smooth kernels have class partial derivatives along walks.** -/
theorem kerDeriv_of_stratSmooth {Ω : Set (Fin d → ℝ)} (hΩo : IsOpen Ω) (hΩ : ∀ y ∈ Ω, Function.Injective y)
    {lamF : Fin d → ℝ → ℝ} {hF : ℕ → ℝ → 𝕄} {s : ℝ} (hsΩ : (fun v ↦ lamF v s) ∈ Ω) {lam' : Fin d → ℝ}
    (hlam : ∀ v, HasDerivWithinAt (lamF v) (lam' v) (Icc 0 1) s) (hh1 : ∀ v, hF 1 s v v = ((lam' v : ℝ) : ℂ))
    {f : List ℝ → ℂ} (hf : StratSmooth Ω f) : KerDeriv lamF hF f (pDeriv f) s := by
  classical
  intro L v0
  set y : Fin d → ℝ := fun v ↦ lamF v s
  set F : (Fin d → ℝ) → ℂ := fun y ↦ f (L.map y)
  have hd : HasFDerivAt F (fderiv ℝ F y) y :=
    ((hf L).differentiableOn (by simp) y hsΩ |>.differentiableAt (hΩo.mem_nhds hsΩ)).hasFDerivAt
  have hγ : HasDerivWithinAt (fun t ↦ fun v ↦ lamF v t) lam' (Icc 0 1) s := hasDerivWithinAt_pi.2 hlam
  have hc := hd.comp_hasDerivWithinAt s hγ
  refine hc.congr_deriv ?_
  -- the class sum
  have hφ : ∀ i ∈ Finset.range L.length, pDeriv f i (L.map fun v ↦ lamF v s) * hF 1 s (L.getD i v0) (L.getD i v0) =
      (fun v ↦ ((L.count v : ℂ))⁻¹ * fderiv ℝ F y (ev v) * ((lam' v : ℝ) : ℂ)) (L.getD i v0) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [pDeriv_map hΩo hΩ hf L i hsΩ, List.getElem?_eq_getElem hi', Option.elim_some, hh1, List.getD_eq_getElem _ _ hi']
  rw [Finset.sum_congr rfl hφ, sum_range_getD L v0 (fun v ↦ ((L.count v : ℂ))⁻¹ * fderiv ℝ F y (ev v) * ((lam' v : ℝ) : ℂ)),
    Finset.sum_list_map_count]
  have hlin : fderiv ℝ F y lam' = ∑ v, fderiv ℝ F y (ev v) * ((lam' v : ℝ) : ℂ) := by
    conv_lhs => rw [show lam' = ∑ v, lam' v • ev v by
      ext w; simp [Finset.sum_apply, ev, Pi.single_apply]]
    rw [map_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [map_smul, Complex.real_smul, mul_comm]
  rw [hlin, ← Finset.sum_subset (Finset.subset_univ L.toFinset)]
  · refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hcnt : (L.count v : ℂ) ≠ 0 := by
      exact_mod_cast (List.count_pos_iff.mpr (List.mem_toFinset.mp hv)).ne'
    rw [nsmul_eq_mul]
    field_simp
  · intro v _ hv
    rw [fderiv_stratum_eq_zero hΩo hf L hsΩ (fun h ↦ hv (List.mem_toFinset.mpr h)), zero_mul]


/-! ### Closure of the stratified-smooth kernels -/

section Closure

variable {Ω : Set (Fin d → ℝ)}

theorem contDiffOn_gap (a b : Fin d) :
    ContDiffOn ℝ ∞ (fun y : Fin d → ℝ ↦ ((y a - y b : ℝ) : ℂ)) Ω :=
  (ofRealCLM.contDiff.comp ((contDiff_apply ℝ ℝ a).sub (contDiff_apply ℝ ℝ b))).contDiffOn

/-- `−1/(y_a − y_b)` is smooth on `Ω` (it is `0` when `a = b`). -/
theorem contDiffOn_inv_gap (hΩ : ∀ y ∈ Ω, Function.Injective y) (a b : Fin d) :
    ContDiffOn ℝ ∞ (fun y : Fin d → ℝ ↦ -1 / ((y a - y b : ℝ) : ℂ)) Ω := by
  by_cases hab : a = b
  · subst hab; simpa using (contDiffOn_const (c := (0 : ℂ)))
  · have hinv := (contDiffOn_gap (Ω := Ω) a b).inv fun y hy ↦
      Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ hab (hΩ y hy h))
    exact ((contDiffOn_const (c := (-1 : ℂ))).mul hinv).congr fun y _ ↦ by simp [div_eq_mul_inv]

theorem stratSmooth_one : StratSmooth Ω (fun _ ↦ (1 : ℂ)) := fun _ ↦ contDiffOn_const

theorem stratSmooth_smul (c : ℂ) {f : List ℝ → ℂ} (hf : StratSmooth Ω f) : StratSmooth Ω (fun L ↦ c * f L) :=
  fun cs ↦ contDiffOn_const.mul (hf cs)

theorem stratSmooth_prod {f g : List ℝ → ℂ} (hf : StratSmooth Ω f) (hg : StratSmooth Ω g) (n : ℕ) :
    StratSmooth Ω (prodK n f g) := fun cs ↦ by
  simp only [prodK, ← List.map_take, ← List.map_drop]
  exact (hf _).mul (hg _)

theorem getLastD_map_cons {y : Fin d → ℝ} (a : Fin d) (t : List (Fin d)) :
    ((a :: t).map y).getLastD 0 = y ((a :: t).getLast (List.cons_ne_nil a t)) := by
  rw [List.getLastD_eq_getLast?, List.getLast?_map, List.getLast?_eq_some_getLast (List.cons_ne_nil a t)]
  rfl

theorem stratSmooth_hom (hΩ : ∀ y ∈ Ω, Function.Injective y) {f : List ℝ → ℂ} (hf : StratSmooth Ω f) :
    StratSmooth Ω (homK f) := fun cs ↦ by
  cases cs with
  | nil => exact (contDiffOn_const (c := (0 : ℂ))).congr fun y _ ↦ by simp [homK]
  | cons a t =>
    set b := (a :: t).getLast (List.cons_ne_nil a t)
    have e : ∀ y : Fin d → ℝ, homK f ((a :: t).map y) = -1 / ((y a - y b : ℝ) : ℂ) * f ((a :: t).map y) := by
      intro y
      rw [homK, getLastD_map_cons]
      simp only [List.map_cons, List.headD_cons]
      ring
    exact ((contDiffOn_inv_gap hΩ a b).mul (hf (a :: t))).congr fun y _ ↦ e y

theorem stratSmooth_pinch (hΩ : ∀ y ∈ Ω, Function.Injective y) {f : List ℝ → ℂ} (hf : StratSmooth Ω f) :
    StratSmooth Ω (pinchK f) := fun cs ↦ by
  cases cs with
  | nil => exact (hf []).congr fun y _ ↦ by simp [pinchK]
  | cons a t =>
    set b := (a :: t).getLast (List.cons_ne_nil a t)
    refine (contDiffOn_const (c := if a = b then (1 : ℂ) else 0).mul (hf (a :: t))).congr fun y hy ↦ ?_
    rw [pinchK, getLastD_map_cons]
    simp only [List.map_cons, List.headD_cons]
    congr 1
    by_cases hab : a = b
    · rw [if_pos hab, if_pos (congrArg y hab)]
    · rw [if_neg hab, if_neg fun h ↦ hab (hΩ y hy h)]

theorem stratSmooth_loop (hΩ : ∀ y ∈ Ω, Function.Injective y) {g : List ℝ → ℂ} (hg : StratSmooth Ω g) (n : ℕ) :
    StratSmooth Ω (loopK n g) := fun cs ↦ by
  refine (contDiffOn_const (c := if getElem? cs n = getElem? cs (n + 1) then (1 : ℂ) else 0).mul
    (hg (cs.eraseIdx (n + 1)))).congr fun y hy ↦ ?_
  simp only [loopK, List.getElem?_map, List.eraseIdx_map]
  congr 1
  by_cases h : getElem? cs n = getElem? cs (n + 1)
  · simp [h]
  · rw [if_neg h, if_neg fun h' ↦ h (Option.map_injective (hΩ y hy) h')]

theorem stratSmooth_pair (hΩ : ∀ y ∈ Ω, Function.Injective y) {g : List ℝ → ℂ} (hg : StratSmooth Ω g) (i j k : ℕ) :
    StratSmooth Ω (fun L ↦ pairK i j (fun x y ↦ -1 / ((x - y : ℝ) : ℂ)) L * g (L.eraseIdx k)) := fun cs ↦ by
  simp only [pairK, List.getElem?_map, List.eraseIdx_map]
  cases hi : getElem? cs i with
  | none => exact (contDiffOn_const (c := (0 : ℂ))).congr fun y _ ↦ by simp
  | some a =>
    cases hj : getElem? cs j with
    | none => exact (contDiffOn_const (c := (0 : ℂ))).congr fun y _ ↦ by simp
    | some b => exact ((contDiffOn_inv_gap hΩ a b).mul (hg (cs.eraseIdx k))).congr fun y _ ↦ by simp

theorem stratSmooth_aRight (hΩ : ∀ y ∈ Ω, Function.Injective y) {f : List ℝ → ℂ} (hf : StratSmooth Ω f) (n : ℕ) :
    StratSmooth Ω (aRightK n f) := stratSmooth_pair hΩ hf (n + 1) (n + 2) (n + 1)

theorem stratSmooth_aLeft (hΩ : ∀ y ∈ Ω, Function.Injective y) {f : List ℝ → ℂ} (hf : StratSmooth Ω f) (n : ℕ) :
    StratSmooth Ω (aLeftK n f) := stratSmooth_pair hΩ hf n (n + 1) (n + 1)

theorem stratSmooth_pDeriv (hΩo : IsOpen Ω) (hΩ : ∀ y ∈ Ω, Function.Injective y) {f : List ℝ → ℂ}
    (hf : StratSmooth Ω f) (i : ℕ) : StratSmooth Ω (pDeriv f i) := fun cs ↦ by
  cases hi : getElem? cs i with
  | none => exact (contDiffOn_const (c := (0 : ℂ))).congr fun y hy ↦ by rw [pDeriv_map hΩo hΩ hf cs i hy, hi]; rfl
  | some a =>
    have hD : ContDiffOn ℝ ∞ (fun y ↦ fderiv ℝ (fun y ↦ f (cs.map y)) y) Ω :=
      (hf cs).fderiv_of_isOpen hΩo (by simp)
    exact (contDiffOn_const.mul (hD.clm_apply contDiffOn_const)).congr fun y hy ↦ by
      rw [pDeriv_map hΩo hΩ hf cs i hy, hi]; rfl

end Closure

/-- **A concrete kernel class.** For an open `Ω` of injective vectors containing the eigenvalue vector on `[0,1]`,
with `λ_v' = (h₁)_vv`, the stratified-smooth kernels with the class derivatives form a `KerClass`. -/
theorem kerClass_stratSmooth {Ω : Set (Fin d → ℝ)} (hΩo : IsOpen Ω) (hΩ : ∀ y ∈ Ω, Function.Injective y)
    {lamF : Fin d → ℝ → ℝ} {hF : ℕ → ℝ → 𝕄} (hsΩ : ∀ s ∈ Icc (0 : ℝ) 1, (fun v ↦ lamF v s) ∈ Ω)
    {lam' : Fin d → ℝ → ℝ} (hlam : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, HasDerivWithinAt (lamF v) (lam' v s) (Icc 0 1) s)
    (hh1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, hF 1 s v v = ((lam' v s : ℝ) : ℂ)) :
    KerClass lamF hF {f | StratSmooth Ω f} pDeriv where
  one := stratSmooth_one
  smul c f hf := stratSmooth_smul c hf
  prod f hf g hg n := stratSmooth_prod hf hg n
  hom f hf := stratSmooth_hom hΩ hf
  pinch f hf := stratSmooth_pinch hΩ hf
  loop g hg n := stratSmooth_loop hΩ hg n
  aR f hf n := stratSmooth_aRight hΩ hf n
  aL f hf n := stratSmooth_aLeft hΩ hf n
  D_mem f hf i := stratSmooth_pDeriv hΩo hΩ hf i
  kd f hf s hs := kerDeriv_of_stratSmooth hΩo hΩ (hsΩ s hs) (hlam s hs) (hh1 s hs) hf

/-- The injective vectors form an open set. -/
theorem isOpen_injective : IsOpen {y : Fin d → ℝ | Function.Injective y} := by
  have : {y : Fin d → ℝ | Function.Injective y} = ⋂ p : Fin d, ⋂ q : Fin d, ⋂ (_ : p ≠ q), {y | y p ≠ y q} := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    exact ⟨fun h p q hpq hy ↦ hpq (h hy), fun h p q hy ↦ by_contra fun hpq ↦ h p q hpq hy⟩
  rw [this]
  exact isOpen_iInter_of_finite fun p ↦ isOpen_iInter_of_finite fun q ↦ isOpen_iInter_of_finite fun _ ↦
    isOpen_ne_fun (continuous_apply p) (continuous_apply q)


/-- **First-order perturbation theory in the frame**: `λ_v' = (A⋆H'A)_vv`. -/
theorem lam_deriv_eq_frame {H A : ℝ → 𝕄} {lam : Fin d → ℝ → ℝ}
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ H (Icc 0 1) s)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ A (Icc 0 1) s)
    (hlam : ∀ v, ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ (lam v) (Icc 0 1) s)
    (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (v : Fin d) :
    (star (A s) * derivWithin H (Icc 0 1) s * A s) v v = ((derivWithin (lam v) (Icc 0 1) s : ℝ) : ℂ) := by
  have hdiag : ∀ t ∈ Icc (0 : ℝ) 1, star (A t) * H t * A t = diagonal (fun p ↦ ((lam p t : ℝ) : ℂ)) :=
    fun t ht ↦ by rw [Matrix.mul_assoc, hHA t ht, ← Matrix.mul_assoc, hAu t ht, Matrix.one_mul]
  have hF := hasDerivWithinAt_entry (hasDerivWithinAt_frame_conj hs hA hAu hAu' (hH s hs).hasDerivWithinAt) v v
  have hG : HasDerivWithinAt (fun t ↦ (star (A t) * H t * A t) v v) ((derivWithin (lam v) (Icc 0 1) s : ℝ) : ℂ)
      (Icc 0 1) s := by
    have h1 : HasDerivWithinAt (fun t ↦ ((lam v t : ℝ) : ℂ)) ((derivWithin (lam v) (Icc 0 1) s : ℝ) : ℂ) (Icc 0 1) s := by
      simpa using ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt s (hlam v s hs).hasDerivWithinAt
    refine h1.congr (fun t ht ↦ ?_) ?_
    · rw [hdiag t ht, diagonal_apply_eq]
    · rw [hdiag s hs, diagonal_apply_eq]
  have := (uniqueDiffOn_Icc zero_lt_one s hs).eq_deriv _ hF hG
  rw [← this]
  simp only [Matrix.add_apply, Matrix.sub_apply, hdiag s hs, diagonal_mul, mul_diagonal]
  ring

/-- **(F1) with the concrete kernel class.** In a smooth parallel eigenframe with simple spectrum: if the frame
corrections `A⋆Φ_nA − iδ_{n1}A⋆A'` are walk families of weight `n` with stratified-smooth kernels, then for every
`n`, `ω_p^{(n)}` is the integral of a closed-walk sum with stratified-smooth universal kernels of weight `n`. -/
theorem nfDrift_eq_closedWalk_strat {H A : ℝ → 𝕄} {lam : Fin d → ℝ → ℝ}
    (hHs : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ A (Icc 0 1) s)
    (hlam : ∀ v, ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ (lam v) (Icc 0 1) s)
    (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, (star (A s) * derivWithin A (Icc 0 1) s) p p = 0)
    {Φ : ℕ → ℝ → 𝕄}
    (hΦ : ∀ n, 1 ≤ n → WalkFam lam (fun k s ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s)
      {f | StratSmooth {y : Fin d → ℝ | Function.Injective y} f} n (frameL A Φ n)) (p : Fin d) (n : ℕ) :
    ∃ l : List (List ℕ × (List ℝ → ℂ)),
      (∀ t ∈ l, t.1.sum = n ∧ StratSmooth {y : Fin d → ℝ | Function.Injective y} t.2) ∧
      nfDrift lam A Φ p n = ∫ s in (0 : ℝ)..1, (l.map fun t ↦ walkE (lam · s)
        (fun k ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) t.1 t.2 p p).sum := by
  have hHd : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ H (Icc 0 1) t :=
    fun t ht ↦ hHs.differentiableOn (by simp) t ht
  have K := kerClass_stratSmooth (Ω := {y : Fin d → ℝ | Function.Injective y}) isOpen_injective (fun y hy ↦ hy)
    (lamF := lam) (hF := fun k s ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s)
    (fun s hs p q hpq ↦ by_contra fun h ↦ hsep s hs p q h hpq)
    (lam' := fun v s ↦ derivWithin (lam v) (Icc 0 1) s) (fun s hs v ↦ (hlam v s hs).hasDerivWithinAt)
    (fun s hs v ↦ by
      beta_reduce
      rw [iteratedDerivWithin_one]
      exact lam_deriv_eq_frame hHd hA hlam hAu hAu' hHA hs v)
  exact nfDrift_eq_closedWalk_frame K hHs hA hAu hAu' hHA hsep h0 hΦ p n


/-- **(F1), any open stratum domain.** As `nfDrift_eq_closedWalk_strat`, with the kernels stratified-smooth on any
open `Ω` of injective vectors containing the eigenvalue vector on `[0, 1]` (e.g. the non-aliased injective vectors,
the natural domain of `S(x)^{-1}`). -/
theorem nfDrift_eq_closedWalk_stratOn {Ω : Set (Fin d → ℝ)} (hΩo : IsOpen Ω) (hΩ : ∀ y ∈ Ω, Function.Injective y)
    {H A : ℝ → 𝕄} {lam : Fin d → ℝ → ℝ}
    (hHs : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ A (Icc 0 1) s)
    (hlam : ∀ v, ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ (lam v) (Icc 0 1) s)
    (hsΩ : ∀ s ∈ Icc (0 : ℝ) 1, (fun v ↦ lam v s) ∈ Ω)
    (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, (star (A s) * derivWithin A (Icc 0 1) s) p p = 0)
    {Φ : ℕ → ℝ → 𝕄}
    (hΦ : ∀ n, 1 ≤ n → WalkFam lam (fun k s ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s)
      {f | StratSmooth Ω f} n (frameL A Φ n)) (p : Fin d) (n : ℕ) :
    ∃ l : List (List ℕ × (List ℝ → ℂ)), (∀ t ∈ l, t.1.sum = n ∧ StratSmooth Ω t.2) ∧
      nfDrift lam A Φ p n = ∫ s in (0 : ℝ)..1, (l.map fun t ↦ walkE (lam · s)
        (fun k ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) t.1 t.2 p p).sum := by
  have hHd : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ H (Icc 0 1) t :=
    fun t ht ↦ hHs.differentiableOn (by simp) t ht
  have hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s :=
    fun s hs p q hpq h ↦ hpq (hΩ _ (hsΩ s hs) h)
  have K := kerClass_stratSmooth hΩo hΩ (lamF := lam)
    (hF := fun k s ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) hsΩ
    (lam' := fun v s ↦ derivWithin (lam v) (Icc 0 1) s) (fun s hs v ↦ (hlam v s hs).hasDerivWithinAt)
    (fun s hs v ↦ by
      beta_reduce
      rw [iteratedDerivWithin_one]
      exact lam_deriv_eq_frame hHd hA hlam hAu hAu' hHA hs v)
  exact nfDrift_eq_closedWalk_frame K hHs hA hAu hAu' hHA hsep h0 hΦ p n

/-! ### Building blocks for Proposition `prop:corrwalk` (the corrections in walk form) -/

/-- Conjugation by diagonal phases multiplies the kernel by a function of the endpoints. -/
theorem diag_mul_walkM_mul_diag (lam : Fin d → ℝ) (h : ℕ → 𝕄) (φ ψ : ℝ → ℂ) (α : List ℕ) (f : List ℝ → ℂ) :
    diagonal (fun p ↦ φ (lam p)) * walkM lam h α f * diagonal (fun q ↦ ψ (lam q)) =
      walkM lam h α (fun L ↦ (φ (L.headD 0) * ψ (L.getLastD 0)) * f L) := by
  ext p q
  rw [mul_diagonal, diagonal_mul]
  have := walkE_endpoints lam h α (fun x y ↦ φ x * ψ y) f p q
  simp only [walkM, Matrix.of_apply] at this ⊢
  rw [this]
  ring

/-- **Framed higher derivatives are walk families.** If `A⋆XA ∈ 𝒲_n` then `A⋆X^{(k)}A ∈ 𝒲_{n+k}` for every `k`
(`A⋆X'A = (A⋆XA)' − [A⋆XA, a]`). -/
theorem frame_iteratedDeriv_walkFam {lamF : Fin d → ℝ → ℝ} {hF : ℕ → ℝ → 𝕄} {𝒦 : Set (List ℝ → ℂ)}
    {D : (List ℝ → ℂ) → ℕ → List ℝ → ℂ} (K : KerClass lamF hF 𝒦 D)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective (lamF · s)) {A : ℝ → 𝕄}
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ A (Icc 0 1) s)
    (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1) (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hh : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, HasDerivWithinAt (hF k)
      (hF (k + 1) s + hF k s * (star (A s) * derivWithin A (Icc 0 1) s) -
        (star (A s) * derivWithin A (Icc 0 1) s) * hF k s) (Icc 0 1) s)
    (ha : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u r, (star (A s) * derivWithin A (Icc 0 1) s) u r =
      hF 1 s u r * (-1 / ((lamF u s - lamF r s : ℝ) : ℂ)))
    (haW : WalkFam lamF hF 𝒦 1 (fun s ↦ star (A s) * derivWithin A (Icc 0 1) s))
    {X : ℝ → 𝕄} (hX : ContDiffOn ℝ ∞ X (Icc 0 1)) {n : ℕ}
    (hXW : WalkFam lamF hF 𝒦 n (fun s ↦ star (A s) * X s * A s)) :
    ∀ k, WalkFam lamF hF 𝒦 (n + k) (fun s ↦ star (A s) * iteratedDerivWithin k X (Icc 0 1) s * A s) := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  intro k
  induction k with
  | zero => exact hXW.congr fun s _ ↦ by simp
  | succ k ih =>
    have hdk : ∀ s ∈ Icc (0 : ℝ) 1, derivWithin (fun t ↦ star (A t) * iteratedDerivWithin k X (Icc 0 1) t * A t)
        (Icc 0 1) s = star (A s) * iteratedDerivWithin (k + 1) X (Icc 0 1) s * A s +
          (star (A s) * iteratedDerivWithin k X (Icc 0 1) s * A s) * (star (A s) * derivWithin A (Icc 0 1) s) -
          (star (A s) * derivWithin A (Icc 0 1) s) * (star (A s) * iteratedDerivWithin k X (Icc 0 1) s * A s) := by
      intro s hs
      have hc : ContDiffOn ℝ ∞ (iteratedDerivWithin k X (Icc 0 1)) (Icc 0 1) := contDiffOn_iteratedDerivWithin hD hX k
      have hk := (hc.differentiableOn (by simp) s hs).hasDerivWithinAt
      rw [← iteratedDerivWithin_succ] at hk
      exact (hasDerivWithinAt_frame_conj hs hA hAu hAu' hk).derivWithin (hD s hs)
    have h1 := ih.derivWithin K hinj (a := fun s ↦ star (A s) * derivWithin A (Icc 0 1) s) hh ha
    have h2 := ih.mul K haW
    have h3 := haW.mul K ih
    rw [add_comm 1 (n + k)] at h3
    refine ((h1.sub K h2).add h3).congr fun s hs ↦ ?_
    rw [hdk s hs]
    abel

end RoundedClocksExt
