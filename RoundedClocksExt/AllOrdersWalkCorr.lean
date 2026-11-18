/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersWalkKer
public import RoundedClocksExt.AllOrdersLinearAll

/-!
# The frame corrections are walk families (normalform.tex prop:corrwalk)

In a smooth parallel eigenframe `A` of `H` (simple spectrum, non-aliased on `[0, 1]`), every framed correction
`A⋆ Φₙ A` of Definition 1 is a walk family of weight `n` whose kernels are smooth on every stratum of the
non-aliased injective vectors `Ω_NA = {y injective, S(y_a − y_b) ≠ 0}`. With
`nfDrift_eq_closedWalk_stratOn` this makes (F1) unconditional: `nfDrift_PhiOn_eq_closedWalk`.

The Dyson coefficients of the cell depend on the local time `τ`; their kernels are finite sums
`Σ gᵢ(L) Eᵢ(τ, L)` with `gᵢ` stratified-smooth on `Ω` (the `1/S` and `1/gap` factors, which never depend on `τ`)
and `Eᵢ` jointly smooth on every stratum (phases `e^{iτ(y_a − y_b)}`, powers of `τ`, and their primitives in `τ`).
This class (`TKer`) is closed under products, primitives and phases, and its values at `τ = 1/2` are
stratified-smooth (`TKer.eval`). `TWalk` is the corresponding class of `τ`-dependent walk families.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ### Jointly smooth `τ`-kernels and the class `TKer` -/

/-- Jointly smooth in `(y, τ)` on every stratum, continuous in `τ` for every list. -/
def GSm (d : ℕ) (E : ℝ → List ℝ → ℂ) : Prop :=
  (∀ cs : List (Fin d), ContDiff ℝ ∞ (fun p : (Fin d → ℝ) × ℝ ↦ E p.2 (cs.map p.1))) ∧
    ∀ L, Continuous fun τ ↦ E τ L

/-- `τ`-kernels: finite sums `Σ gᵢ(L) Eᵢ(τ, L)`, `gᵢ` stratified-smooth on `Ω`, `Eᵢ` in `GSm`. -/
def TKer (Ω : Set (Fin d → ℝ)) (F : ℝ → List ℝ → ℂ) : Prop :=
  ∃ l : List ((List ℝ → ℂ) × (ℝ → List ℝ → ℂ)), (∀ t ∈ l, StratSmooth Ω t.1 ∧ GSm d t.2) ∧
    ∀ τ L, F τ L = (l.map fun t ↦ t.1 L * t.2 τ L).sum

section GSm

theorem gsm_const (c : ℂ) : GSm d (fun _ _ ↦ c) := ⟨fun _ ↦ contDiff_const, fun _ ↦ continuous_const⟩

theorem gsm_mul {E E' : ℝ → List ℝ → ℂ} (hE : GSm d E) (hE' : GSm d E') :
    GSm d (fun τ L ↦ E τ L * E' τ L) :=
  ⟨fun cs ↦ (hE.1 cs).mul (hE'.1 cs), fun L ↦ (hE.2 L).mul (hE'.2 L)⟩

theorem gsm_prod (n : ℕ) {E E' : ℝ → List ℝ → ℂ} (hE : GSm d E) (hE' : GSm d E') :
    GSm d (fun τ L ↦ E τ (L.take (n + 1)) * E' τ (L.drop n)) := by
  refine ⟨fun cs ↦ ?_, fun L ↦ (hE.2 _).mul (hE'.2 _)⟩
  simp only [← List.map_take, ← List.map_drop]
  exact (hE.1 _).mul (hE'.1 _)

theorem gsm_pow (m : ℕ) : GSm d (fun τ _ ↦ ((τ ^ m / m.factorial : ℝ) : ℂ)) :=
  ⟨fun _ ↦ ofRealCLM.contDiff.comp ((contDiff_snd.pow m).div_const _),
    fun _ ↦ Complex.continuous_ofReal.comp ((continuous_pow m).div_const _)⟩

/-- The phase `e^{iτ(x_first − x_last)}`. -/
def phaseK (τ : ℝ) (L : List ℝ) : ℂ := Complex.exp (I * τ * ((L.headD 0 - L.getLastD 0 : ℝ) : ℂ))

theorem gsm_phase : GSm d phaseK := by
  refine ⟨fun cs ↦ ?_, fun L ↦ by unfold phaseK; fun_prop⟩
  have key : ∀ a b : Fin d, ContDiff ℝ ∞ (fun p : (Fin d → ℝ) × ℝ ↦
      Complex.exp (I * ((p.2 * (p.1 a - p.1 b) : ℝ) : ℂ))) := fun a b ↦
    Complex.contDiff_exp.comp (contDiff_const.mul (ofRealCLM.contDiff.comp
      (contDiff_snd.mul (((contDiff_apply ℝ ℝ a).comp contDiff_fst).sub ((contDiff_apply ℝ ℝ b).comp contDiff_fst)))))
  cases cs with
  | nil =>
    convert (contDiff_const (c := (1 : ℂ))) using 1
    funext p
    simp [phaseK]
  | cons a t =>
    convert key a ((a :: t).getLast (List.cons_ne_nil a t)) using 1
    funext p
    simp only [phaseK]
    rw [getLastD_map_cons]
    simp only [List.map_cons, List.headD_cons]
    congr 1
    push_cast
    ring

theorem gsm_prim {E : ℝ → List ℝ → ℂ} (hE : GSm d E) :
    GSm d (fun τ L ↦ ∫ σ in (-1 / 2 : ℝ)..τ, E σ L) :=
  ⟨fun cs ↦ contDiff_parametric_primitive (G := fun q : (Fin d → ℝ) × ℝ ↦ E q.2 (cs.map q.1)) (hE.1 cs) _,
    fun L ↦ intervalIntegral.continuous_primitive (fun a b ↦ (hE.2 L).intervalIntegrable a b) _⟩

end GSm

section Strat

variable {Ω : Set (Fin d → ℝ)}

theorem stratSmooth_add {f g : List ℝ → ℂ} (hf : StratSmooth Ω f) (hg : StratSmooth Ω g) :
    StratSmooth Ω (fun L ↦ f L + g L) := fun cs ↦ (hf cs).add (hg cs)

theorem stratSmooth_mul {f g : List ℝ → ℂ} (hf : StratSmooth Ω f) (hg : StratSmooth Ω g) :
    StratSmooth Ω (fun L ↦ f L * g L) := fun cs ↦ (hf cs).mul (hg cs)

theorem stratSmooth_of_gsm {E : ℝ → List ℝ → ℂ} (hE : GSm d E) (τ : ℝ) : StratSmooth Ω (E τ) := fun cs ↦
  ((hE.1 cs).comp (contDiff_id.prodMk contDiff_const)).contDiffOn

theorem stratSmooth_listSum (l : List ((List ℝ → ℂ) × (ℝ → List ℝ → ℂ)))
    (hl : ∀ t ∈ l, StratSmooth Ω t.1 ∧ GSm d t.2) (τ : ℝ) :
    StratSmooth Ω (fun L ↦ (l.map fun t ↦ t.1 L * t.2 τ L).sum) := by
  induction l with
  | nil => exact fun cs ↦ by simpa using (contDiffOn_const (c := (0 : ℂ)))
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact stratSmooth_add (stratSmooth_mul (hl t (by simp)).1 (stratSmooth_of_gsm (hl t (by simp)).2 τ))
      (ih fun u hu ↦ hl u (List.mem_cons_of_mem t hu))

end Strat

namespace TKer

variable {Ω : Set (Fin d → ℝ)}

theorem ofS {g : List ℝ → ℂ} (hg : StratSmooth Ω g) : TKer Ω (fun _ L ↦ g L) :=
  ⟨[(g, fun _ _ ↦ 1)], by simp only [List.mem_singleton, forall_eq]; exact ⟨hg, gsm_const 1⟩,
    fun τ L ↦ by simp⟩

theorem zero : TKer Ω (fun _ _ ↦ 0) := ⟨[], by simp, fun _ _ ↦ by simp⟩

theorem add {F G : ℝ → List ℝ → ℂ} (hF : TKer Ω F) (hG : TKer Ω G) :
    TKer Ω (fun τ L ↦ F τ L + G τ L) := by
  obtain ⟨l, hl, hF⟩ := hF
  obtain ⟨l', hl', hG⟩ := hG
  exact ⟨l ++ l', fun t ht ↦ (List.mem_append.mp ht).elim (hl t) (hl' t), fun τ L ↦ by
    beta_reduce; rw [hF, hG, List.map_append, List.sum_append]⟩

theorem mulG {E F : ℝ → List ℝ → ℂ} (hE : GSm d E) (hF : TKer Ω F) : TKer Ω (fun τ L ↦ E τ L * F τ L) := by
  obtain ⟨l, hl, hF⟩ := hF
  refine ⟨l.map fun t ↦ (t.1, fun τ L ↦ E τ L * t.2 τ L), fun t ht ↦ ?_, fun τ L ↦ ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact ⟨(hl u hu).1, gsm_mul hE (hl u hu).2⟩
  · beta_reduce
    rw [hF]
    clear hF hl
    induction l with
    | nil => simp
    | cons t l ih =>
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      rw [← ih]
      ring

theorem smul (c : ℂ) {F : ℝ → List ℝ → ℂ} (hF : TKer Ω F) : TKer Ω (fun τ L ↦ c * F τ L) :=
  mulG (gsm_const c) hF

theorem prod (n : ℕ) {F G : ℝ → List ℝ → ℂ} (hF : TKer Ω F) (hG : TKer Ω G) :
    TKer Ω (fun τ L ↦ F τ (L.take (n + 1)) * G τ (L.drop n)) := by
  obtain ⟨l, hl, hF⟩ := hF
  obtain ⟨l', hl', hG⟩ := hG
  refine ⟨l.flatMap fun t ↦ l'.map fun t' ↦
      (prodK n t.1 t'.1, fun τ L ↦ t.2 τ (L.take (n + 1)) * t'.2 τ (L.drop n)), fun t ht ↦ ?_, fun τ L ↦ ?_⟩
  · obtain ⟨u, hu, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
    exact ⟨stratSmooth_prod (hl u hu).1 (hl' v hv).1 n, gsm_prod n (hl u hu).2 (hl' v hv).2⟩
  · beta_reduce
    rw [hF, hG]
    clear hF hG hl hl'
    induction l with
    | nil => simp
    | cons t l ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, add_mul, ih]
      congr 1
      rw [List.map_map, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun t' _ ↦ ?_
      simp only [Function.comp, prodK]
      ring

theorem prim {F : ℝ → List ℝ → ℂ} (hF : TKer Ω F) : TKer Ω (fun τ L ↦ ∫ σ in (-1 / 2 : ℝ)..τ, F σ L) := by
  obtain ⟨l, hl, hF⟩ := hF
  refine ⟨l.map fun t ↦ (t.1, fun τ L ↦ ∫ σ in (-1 / 2 : ℝ)..τ, t.2 σ L), fun t ht ↦ ?_, fun τ L ↦ ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact ⟨(hl u hu).1, gsm_prim (hl u hu).2⟩
  · beta_reduce
    simp_rw [hF]
    clear hF
    induction l with
    | nil => simp
    | cons t l ih =>
      have hl' : ∀ u ∈ l, StratSmooth Ω u.1 ∧ GSm d u.2 := fun u hu ↦ hl u (List.mem_cons_of_mem t hu)
      have hc : Continuous fun σ ↦ (l.map fun t ↦ t.1 L * t.2 σ L).sum :=
        continuous_list_sum _ fun u hu ↦ continuous_const.mul ((hl' u hu).2.2 L)
      have h1 : IntervalIntegrable (fun σ ↦ t.1 L * t.2 σ L) volume (-1 / 2) τ :=
        (continuous_const.mul ((hl t (by simp)).2.2 L)).intervalIntegrable _ _
      simp only [List.map_cons, List.sum_cons]
      rw [intervalIntegral.integral_add h1 (hc.intervalIntegrable _ _), intervalIntegral.integral_const_mul, ih hl']

theorem eval {F : ℝ → List ℝ → ℂ} (hF : TKer Ω F) (τ : ℝ) : StratSmooth Ω (F τ) := by
  obtain ⟨l, hl, hF⟩ := hF
  exact fun cs ↦ (stratSmooth_listSum l hl τ cs).congr fun y _ ↦ hF τ _

theorem cont {F : ℝ → List ℝ → ℂ} (hF : TKer Ω F) (L : List ℝ) : Continuous fun τ ↦ F τ L := by
  obtain ⟨l, hl, hF⟩ := hF
  exact (continuous_list_sum _ fun u hu ↦ continuous_const.mul ((hl u hu).2.2 L)).congr fun τ ↦ (hF τ L).symm

end TKer

/-! ### Walk sums and integrals in the local time -/

theorem continuous_walkE (lam : Fin d → ℝ) (h : ℕ → 𝕄) (α : List ℕ) {F : ℝ → List ℝ → ℂ}
    (hF : ∀ L, Continuous fun σ ↦ F σ L) (p q : Fin d) : Continuous fun σ ↦ walkE lam h α (F σ) p q := by
  induction α generalizing F p with
  | nil =>
    by_cases hpq : p = q
    · subst hpq; simpa [walkE] using hF [lam p]
    · simpa [walkE, hpq] using (continuous_const (y := (0 : ℂ)))
  | cons k α ih =>
    simp only [walkE]
    exact continuous_finset_sum _ fun r _ ↦ continuous_const.mul (ih (F := fun σ xs ↦ F σ (lam p :: xs)) (fun L ↦ hF _) r)

theorem walkE_intervalIntegral (lam : Fin d → ℝ) (h : ℕ → 𝕄) (α : List ℕ) {F : ℝ → List ℝ → ℂ}
    (hF : ∀ L, Continuous fun σ ↦ F σ L) (a b : ℝ) (p q : Fin d) :
    walkE lam h α (fun L ↦ ∫ σ in a..b, F σ L) p q = ∫ σ in a..b, walkE lam h α (F σ) p q := by
  induction α generalizing F p with
  | nil =>
    by_cases hpq : p = q
    · subst hpq; simp [walkE]
    · simp [walkE, hpq]
  | cons k α ih =>
    simp only [walkE]
    have hi : ∀ r ∈ (Finset.univ : Finset (Fin d)), IntervalIntegrable
        (fun σ ↦ h k p r * walkE lam h α (fun xs ↦ F σ (lam p :: xs)) r q) volume a b := fun r _ ↦
      (continuous_const.mul (continuous_walkE lam h α (F := fun σ xs ↦ F σ (lam p :: xs)) (fun L ↦ hF _) r q)).intervalIntegrable _ _
    rw [intervalIntegral.integral_finset_sum hi]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    congr 1
    exact ih (F := fun σ xs ↦ F σ (lam p :: xs)) (fun L ↦ hF _) r

theorem listSum_walkM_apply {β : Type*} (lam : Fin d → ℝ) (h : ℕ → 𝕄) (l : List β) (w : β → List ℕ)
    (k : β → List ℝ → ℂ) (p q : Fin d) :
    (l.map fun t ↦ walkM lam h (w t) (k t)).sum p q = (l.map fun t ↦ walkE lam h (w t) (k t) p q).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons, Matrix.add_apply, ih]; rfl

/-! ### `τ`-dependent walk families -/

/-- `A⋆ M(s, τ) A` is a walk sum of weight `n` with `s`-independent kernels in `TKer Ω`, for `s ∈ [0, 1]`. -/
def TWalk (Ω : Set (Fin d → ℝ)) (lamF : Fin d → ℝ → ℝ) (hF : ℕ → ℝ → 𝕄) (A : ℝ → 𝕄) (n : ℕ)
    (M : ℝ → ℝ → 𝕄) : Prop :=
  ∃ l : List (List ℕ × (ℝ → List ℝ → ℂ)), (∀ t ∈ l, t.1.sum = n ∧ TKer Ω t.2) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ τ, star (A s) * M s τ * A s = (l.map fun t ↦ walkM (lamF · s) (hF · s) t.1 (t.2 τ)).sum

namespace TWalk

variable {Ω : Set (Fin d → ℝ)} {lamF : Fin d → ℝ → ℝ} {hF : ℕ → ℝ → Matrix (Fin d) (Fin d) ℂ}
  {A : ℝ → Matrix (Fin d) (Fin d) ℂ}

theorem zero (n : ℕ) : TWalk Ω lamF hF A n (fun _ _ ↦ 0) := ⟨[], by simp, fun _ _ _ ↦ by simp⟩

theorem congr {n : ℕ} {M N : ℝ → ℝ → 𝕄} (hM : TWalk Ω lamF hF A n M)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ τ, N s τ = M s τ) : TWalk Ω lamF hF A n N := by
  obtain ⟨l, hl, hM⟩ := hM
  exact ⟨l, hl, fun s hs τ ↦ by rw [h s hs τ, hM s hs τ]⟩

theorem add {n : ℕ} {M N : ℝ → ℝ → 𝕄} (hM : TWalk Ω lamF hF A n M) (hN : TWalk Ω lamF hF A n N) :
    TWalk Ω lamF hF A n (fun s τ ↦ M s τ + N s τ) := by
  obtain ⟨l, hl, hM⟩ := hM
  obtain ⟨l', hl', hN⟩ := hN
  exact ⟨l ++ l', fun t ht ↦ (List.mem_append.mp ht).elim (hl t) (hl' t), fun s hs τ ↦ by
    rw [Matrix.mul_add, Matrix.add_mul, hM s hs τ, hN s hs τ, List.map_append, List.sum_append]⟩

theorem sum {n : ℕ} {ι : Type*} (S : Finset ι) {M : ι → ℝ → ℝ → 𝕄}
    (hM : ∀ i ∈ S, TWalk Ω lamF hF A n (M i)) : TWalk Ω lamF hF A n (fun s τ ↦ ∑ i ∈ S, M i s τ) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (zero n).congr fun s _ τ ↦ by simp
  | insert a S ha ih =>
    exact ((hM a (Finset.mem_insert_self a S)).add (ih fun i hi ↦ hM i (Finset.mem_insert_of_mem hi))).congr
      fun s _ τ ↦ by rw [Finset.sum_insert ha]

/-- Multiplication by a scalar function of the local time. -/
theorem smulF {n : ℕ} {M : ℝ → ℝ → 𝕄} (e : ℝ → ℂ) (he : GSm d (fun τ _ ↦ e τ)) (hM : TWalk Ω lamF hF A n M) :
    TWalk Ω lamF hF A n (fun s τ ↦ e τ • M s τ) := by
  obtain ⟨l, hl, hM⟩ := hM
  refine ⟨l.map fun t ↦ (t.1, fun τ L ↦ e τ * t.2 τ L), fun t ht ↦ ?_, fun s hs τ ↦ ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact ⟨(hl u hu).1, TKer.mulG he (hl u hu).2⟩
  · rw [Matrix.mul_smul, Matrix.smul_mul, hM s hs τ]
    clear hM hl
    induction l with
    | nil => simp
    | cons t l ih => rw [List.map_cons, List.sum_cons, smul_add, ih, WalkSum.walkM_smul']; simp

theorem smul {n : ℕ} {M : ℝ → ℝ → 𝕄} (c : ℂ) (hM : TWalk Ω lamF hF A n M) :
    TWalk Ω lamF hF A n (fun s τ ↦ c • M s τ) :=
  smulF (fun _ ↦ c) (gsm_const c) hM

theorem mul (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1) {n m : ℕ} {M N : ℝ → ℝ → 𝕄}
    (hM : TWalk Ω lamF hF A n M) (hN : TWalk Ω lamF hF A m N) :
    TWalk Ω lamF hF A (n + m) (fun s τ ↦ M s τ * N s τ) := by
  obtain ⟨l, hl, hM⟩ := hM
  obtain ⟨l', hl', hN⟩ := hN
  refine ⟨l'.flatMap fun u ↦ l.map fun t ↦ (t.1 ++ u.1, fun τ L ↦ t.2 τ (L.take (t.1.length + 1)) * u.2 τ (L.drop t.1.length)),
    fun t ht ↦ ?_, fun s hs τ ↦ ?_⟩
  · obtain ⟨u, hu, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
    exact ⟨by simp [(hl v hv).1, (hl' u hu).1], TKer.prod _ (hl v hv).2 (hl' u hu).2⟩
  · have e : star (A s) * (M s τ * N s τ) * A s = (star (A s) * M s τ * A s) * (star (A s) * N s τ * A s) := by
      rw [show star (A s) * M s τ * A s * (star (A s) * N s τ * A s) =
        star (A s) * M s τ * (A s * star (A s)) * N s τ * A s by simp only [Matrix.mul_assoc], hAu' s hs,
        Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    have c1 : (l.map fun t ↦ walkM (lamF · s) (hF · s) t.1 (t.2 τ)).sum =
        ((l.map fun t ↦ (t.1, t.2 τ)).map fun t ↦ walkM (lamF · s) (hF · s) t.1 t.2).sum := by
      rw [List.map_map]; rfl
    have c2 : (l'.map fun t ↦ walkM (lamF · s) (hF · s) t.1 (t.2 τ)).sum =
        ((l'.map fun t ↦ (t.1, t.2 τ)).map fun t ↦ walkM (lamF · s) (hF · s) t.1 t.2).sum := by
      rw [List.map_map]; rfl
    rw [e, hM s hs τ, hN s hs τ, c1, c2, sum_walkM_mul_sum, List.flatMap_map, List.map_flatMap, List.map_flatMap]
    congr 1
    refine List.flatMap_congr fun u _ ↦ ?_
    simp only [List.map_map]
    rfl

/-- Conjugation by `e^{iτH(s)}` multiplies the kernels by the phase `e^{iτ(x_first − x_last)}`. -/
theorem conj {H : ℝ → 𝕄} (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHU : ∀ s ∈ Icc (0 : ℝ) 1, H s = A s * diagonal (fun i ↦ ((lamF i s : ℝ) : ℂ)) * star (A s))
    {n : ℕ} {M : ℝ → ℝ → 𝕄} (hM : TWalk Ω lamF hF A n M) :
    TWalk Ω lamF hF A n (fun s τ ↦ conjH (H s) (M s τ) τ) := by
  obtain ⟨l, hl, hM⟩ := hM
  refine ⟨l.map fun t ↦ (t.1, fun τ L ↦ phaseK τ L * t.2 τ L), fun t ht ↦ ?_, fun s hs τ ↦ ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact ⟨(hl u hu).1, TKer.mulG gsm_phase (hl u hu).2⟩
  · ext p q
    rw [conjH_eigen_entry (hAu s hs) (hAu' s hs) (hHU s hs), hM s hs τ, listSum_walkM_apply,
      listSum_walkM_apply, List.map_map]
    clear hM hl
    induction l with
    | nil => simp
    | cons t l ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, ih, Function.comp_apply]
      congr 1
      exact (walkE_endpoints (lamF · s) (hF · s) t.1 (fun x y ↦ Complex.exp (I * τ * ((x - y : ℝ) : ℂ)))
        (t.2 τ) p q).symm

/-- Primitives in the local time from `−1/2`. -/
theorem prim {n : ℕ} {M : ℝ → ℝ → 𝕄} (hMc : ∀ s, Continuous (M s)) (hM : TWalk Ω lamF hF A n M) :
    TWalk Ω lamF hF A n (fun s τ ↦ ∫ σ in (-1 / 2 : ℝ)..τ, M s σ) := by
  obtain ⟨l, hl, hM⟩ := hM
  refine ⟨l.map fun t ↦ (t.1, fun τ L ↦ ∫ σ in (-1 / 2 : ℝ)..τ, t.2 σ L), fun t ht ↦ ?_, fun s hs τ ↦ ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact ⟨(hl u hu).1, TKer.prim (hl u hu).2⟩
  · ext p q
    have e1 : ∀ σ, (star (A s) * M s σ * A s) p q =
        (l.map fun t ↦ walkE (lamF · s) (hF · s) t.1 (t.2 σ) p q).sum := fun σ ↦ by
      rw [hM s hs σ, listSum_walkM_apply]
    rw [conj_entry_intervalIntegral (A s) ((hMc s).intervalIntegrable _ _), intervalIntegral.integral_congr
      fun σ _ ↦ e1 σ, listSum_walkM_apply, List.map_map]
    clear hM e1
    induction l with
    | nil => simp
    | cons t l ih =>
      have hl' : ∀ u ∈ l, u.1.sum = n ∧ TKer Ω u.2 := fun u hu ↦ hl u (List.mem_cons_of_mem t hu)
      have hc : Continuous fun σ ↦ (l.map fun t ↦ walkE (lamF · s) (hF · s) t.1 (t.2 σ) p q).sum :=
        continuous_list_sum _ fun u hu ↦ continuous_walkE _ _ u.1 (TKer.cont (hl' u hu).2) p q
      simp only [List.map_cons, List.sum_cons, Function.comp]
      rw [intervalIntegral.integral_add ((continuous_walkE _ _ t.1 (TKer.cont (hl t (by simp)).2) p q).intervalIntegrable _ _)
        (hc.intervalIntegrable _ _), walkE_intervalIntegral _ _ t.1 (TKer.cont (hl t (by simp)).2), ← ih hl']

/-- Evaluation at a fixed local time gives an `s`-walk family with stratified-smooth kernels. -/
theorem eval {n : ℕ} {M : ℝ → ℝ → 𝕄} (hM : TWalk Ω lamF hF A n M) (τ₀ : ℝ) :
    WalkFam lamF hF {f | StratSmooth Ω f} n (fun s ↦ star (A s) * M s τ₀ * A s) := by
  obtain ⟨l, hl, hM⟩ := hM
  refine ⟨l.map fun t ↦ (t.1, t.2 τ₀), fun t ht ↦ ?_, fun s hs ↦ by beta_reduce; rw [hM s hs τ₀, List.map_map]; rfl⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact ⟨(hl u hu).1, TKer.eval (hl u hu).2 τ₀⟩

/-- An `s`-walk family times `τᵏ/k!`. -/
theorem ofWalkFam {n : ℕ} {X : ℝ → 𝕄}
    (hX : WalkFam lamF hF {f | StratSmooth Ω f} n (fun s ↦ star (A s) * X s * A s)) (k : ℕ) :
    TWalk Ω lamF hF A n (fun s τ ↦ ((τ ^ k / k.factorial : ℝ) : ℂ) • X s) := by
  obtain ⟨l, hl, hX⟩ := hX
  refine (smulF (fun τ ↦ ((τ ^ k / k.factorial : ℝ) : ℂ)) (gsm_pow k)
    ⟨l.map fun t ↦ (t.1, fun _ L ↦ t.2 L), fun t ht ↦ ?_, fun s hs τ ↦ ?_⟩).congr fun _ _ _ ↦ rfl
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact ⟨(hl u hu).1, TKer.ofS (hl u hu).2⟩
  · have e := hX s hs
    beta_reduce at e
    rw [e, List.map_map]; rfl

end TWalk

/-! ### The non-aliased stratum domain and `S⁻¹` in the frame -/

/-- The non-aliased injective vectors: `y` injective and `S(y_a − y_b) ≠ 0` for all `a, b`. -/
def ΩNA (d : ℕ) : Set (Fin d → ℝ) := {y | Function.Injective y ∧ ∀ a b, cellSinc (y a - y b) ≠ 0}

theorem isOpen_ΩNA : IsOpen (ΩNA d) := by
  rw [ΩNA, Set.setOf_and]
  refine isOpen_injective.inter ?_
  simp only [Set.setOf_forall]
  exact isOpen_iInter_of_finite fun a ↦ isOpen_iInter_of_finite fun b ↦
    isOpen_ne_fun (contDiff_cellSinc.continuous.comp ((continuous_apply a).sub (continuous_apply b))) continuous_const

/-- The cell-average kernel `S(x_first − x_last)⁻¹ f`. -/
def sincInvK (f : List ℝ → ℂ) (L : List ℝ) : ℂ := (cellSinc (L.headD 0 - L.getLastD 0))⁻¹ * f L

theorem stratSmooth_sincInv {f : List ℝ → ℂ} (hf : StratSmooth (ΩNA d) f) : StratSmooth (ΩNA d) (sincInvK f) :=
  fun cs ↦ by
  cases cs with
  | nil =>
    exact (contDiffOn_const (c := (cellSinc (([] : List ℝ).headD 0 - ([] : List ℝ).getLastD 0))⁻¹).mul
      (hf [])).congr fun y _ ↦ by simp only [sincInvK, List.map_nil]
  | cons a t =>
    set b := (a :: t).getLast (List.cons_ne_nil a t)
    have hc : ContDiffOn ℝ ∞ (fun y : Fin d → ℝ ↦ cellSinc (y a - y b)) (ΩNA d) :=
      (contDiff_cellSinc.comp ((contDiff_apply ℝ ℝ a).sub (contDiff_apply ℝ ℝ b))).contDiffOn
    refine ((hc.inv fun y hy ↦ hy.2 a b).mul (hf (a :: t))).congr fun y _ ↦ ?_
    rw [sincInvK, getLastD_map_cons]
    simp only [List.map_cons, List.headD_cons]
    rfl

/-- `S(adj H)⁻¹` in an eigenframe divides the kernels by `S(x_first − x_last)`. -/
theorem frame_cellAvgInv_walkM {U Hs : 𝕄} {lam0 : Fin d → ℝ} (hUU : star U * U = 1) (hUU' : U * star U = 1)
    (hHU : Hs = U * diagonal (fun i ↦ (lam0 i : ℂ)) * star U) (hS : ∀ p q, cellSinc (lam0 p - lam0 q) ≠ 0)
    (h : ℕ → 𝕄) (Y : 𝕄) (l : List (List ℕ × (List ℝ → ℂ)))
    (hY : star U * Y * U = (l.map fun t ↦ walkM lam0 h t.1 t.2).sum) :
    star U * cellAvgInv Hs Y * U = (l.map fun t ↦ walkM lam0 h t.1 (sincInvK t.2)).sum := by
  set R := Killing.Resolution.ofUnitary hUU hUU' lam0
  have hR : R.H = Hs := Killing.Resolution.ofUnitary_H hUU hUU' _ hHU
  ext p q
  rw [cellAvgInv_eq_fAd_of_ne R hR hS, Killing.Resolution.ofUnitary_fAd_entry, hY, listSum_walkM_apply,
    listSum_walkM_apply]
  clear hY
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, ih]
    congr 1
    exact (walkE_endpoints lam0 h t.1 (fun x y ↦ (cellSinc (x - y))⁻¹) t.2 p q).symm

theorem smul_listSum_walkM {β : Type*} (lam : Fin d → ℝ) (h : ℕ → 𝕄) (c : ℂ) (l : List β) (w : β → List ℕ)
    (k : β → List ℝ → ℂ) :
    c • (l.map fun t ↦ walkM lam h (w t) (k t)).sum = (l.map fun t ↦ walkM lam h (w t) (fun L ↦ c * k t L)).sum := by
  induction l with
  | nil => simp
  | cons t l ih => rw [List.map_cons, List.sum_cons, smul_add, ih, WalkSum.walkM_smul']; simp

/-! ### Proposition `prop:corrwalk` and (F1) without conditions -/

/-- **Proposition `prop:corrwalk`.** In a smooth parallel eigenframe (simple spectrum, `S(adj H(s))` invertible on
`[0, 1]`), every framed correction `A⋆ Φₙ A` (`n ≥ 1`) is a walk family of weight `n` in `h_k = A⋆ H^{(k)} A` whose
kernels are smooth on every stratum of the non-aliased injective vectors `ΩNA`. -/
theorem framed_PhiOn_walkFam {H A : ℝ → 𝕄} {lam : Fin d → ℝ → ℝ}
    (hHs : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ A (Icc 0 1) s)
    (hlam : ∀ v, ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ (lam v) (Icc 0 1) s)
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s)))
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, (star (A s) * derivWithin A (Icc 0 1) s) p p = 0) :
    ∀ n, 1 ≤ n → WalkFam lam (fun k s ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) {f | StratSmooth (ΩNA d) f} n (fun s ↦ star (A s) * PhiOn (Icc 0 1) H n s * A s) := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hHd : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ H (Icc 0 1) t :=
    fun t ht ↦ hHs.differentiableOn (by simp) t ht
  have hHU : ∀ s ∈ Icc (0 : ℝ) 1, H s = A s * diagonal (fun i ↦ ((lam i s : ℝ) : ℂ)) * star (A s) :=
    fun s hs ↦ by rw [← hHA s hs, Matrix.mul_assoc, hAu' s hs, Matrix.mul_one]
  have hS : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, cellSinc (lam p s - lam q s) ≠ 0 := fun s hs ↦
    cellSinc_ne_of_isUnit (hAu s hs) (hAu' s hs) (hHU s hs) (hunit s hs)
  have hinj : ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective (lam · s) := fun s hs p q hpq ↦ by
    by_contra h; exact hsep s hs p q h hpq
  have hsΩ : ∀ s ∈ Icc (0 : ℝ) 1, (fun v ↦ lam v s) ∈ ΩNA d := fun s hs ↦ ⟨hinj s hs, hS s hs⟩
  have K := kerClass_stratSmooth isOpen_ΩNA (fun y hy ↦ hy.1) (lamF := lam) (hF := (fun k s ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s)) hsΩ
    (lam' := fun v s ↦ derivWithin (lam v) (Icc 0 1) s) (fun s hs v ↦ (hlam v s hs).hasDerivWithinAt)
    (fun s hs v ↦ by
      beta_reduce
      rw [iteratedDerivWithin_one]
      exact lam_deriv_eq_frame hHd hA hlam hAu hAu' hHA hs v)
  have hh : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, HasDerivWithinAt
      (fun t ↦ star (A t) * iteratedDerivWithin k H (Icc 0 1) t * A t)
      (star (A s) * iteratedDerivWithin (k + 1) H (Icc 0 1) s * A s +
        (star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) * (star (A s) * derivWithin A (Icc 0 1) s) -
        (star (A s) * derivWithin A (Icc 0 1) s) * (star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s))
      (Icc 0 1) s := by
    intro s hs k
    have hk : HasDerivWithinAt (iteratedDerivWithin k H (Icc 0 1)) (iteratedDerivWithin (k + 1) H (Icc 0 1) s)
        (Icc 0 1) s := by
      have hc : ContDiffOn ℝ ∞ (iteratedDerivWithin k H (Icc 0 1)) (Icc 0 1) := contDiffOn_iteratedDerivWithin hD hHs k
      have hdk := (hc.differentiableOn (by simp) s hs).hasDerivWithinAt
      rwa [← iteratedDerivWithin_succ] at hdk
    exact hasDerivWithinAt_frame_conj hs hA hAu hAu' hk
  have ha : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u r, (star (A s) * derivWithin A (Icc 0 1) s) u r =
      (star (A s) * iteratedDerivWithin 1 H (Icc 0 1) s * A s) u r * (-1 / ((lam u s - lam r s : ℝ) : ℂ)) := by
    intro s hs u r
    rw [frameDeriv_eq_walkM hHd hA hAu hAu' hHA hsep h0
      (fun k ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) hs (by beta_reduce; rw [iteratedDerivWithin_one])]
    simp [walkM, walkE]
  have haW : WalkFam lam (fun k s ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) {f | StratSmooth (ΩNA d) f} 1 (fun s ↦ star (A s) * derivWithin A (Icc 0 1) s) :=
    ((frameL_zero_walkFam K hHd hA hAu hAu' hHA hsep h0 1 le_rfl).smul K I).congr fun s _ ↦ by
      simp [frameL, smul_smul]
  have hHW : ∀ m, WalkFam lam (fun k s ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) {f | StratSmooth (ΩNA d) f} m
      (fun s ↦ star (A s) * iteratedDerivWithin m H (Icc 0 1) s * A s) := fun m ↦
    ⟨[([m], fun _ ↦ 1)], by
      simp only [List.mem_singleton, forall_eq, List.sum_singleton, Set.mem_setOf_eq]
      exact ⟨by trivial, stratSmooth_one⟩, fun s _ ↦ by
      rw [List.map_singleton, List.sum_singleton]
      exact (walkM_single (lam · s) (fun k ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) m).symm⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  -- the truncated corrections and their framed derivatives
  have hΦW : ∀ l, 1 ≤ l → l ≤ n + 1 → ∀ k, WalkFam lam (fun k s ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) {f | StratSmooth (ΩNA d) f} (l + k)
      (fun s ↦ star (A s) * iteratedDerivWithin k ((truncPhiOn (Icc (0 : ℝ) 1) H (n + 1)) l) (Icc 0 1) s * A s) := by
    intro l hl1 hl2 k
    by_cases hlt : l < n + 1
    · rw [truncPhiOn_eq_PhiOn _ _ hlt]
      exact frame_iteratedDeriv_walkFam K hinj hA hAu hAu' hh ha haW (contDiffOn_PhiOn_of_isUnit hD H hunit hHs l)
        (ih l hlt hl1) k
    · have e : (truncPhiOn (Icc (0 : ℝ) 1) H (n + 1)) l = fun _ ↦ (0 : 𝕄) := by
        funext s
        simp [truncPhiOn, hlt]
      rw [e]
      exact (WalkFam.zero _).congr fun s _ ↦ by simp [iteratedDerivWithin_const]
  -- `vₘ`, `uₘ`
  have hv : ∀ m, 1 ≤ m → m ≤ n + 1 → TWalk (ΩNA d) lam (fun k s ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) A m (fun s τ ↦ vCoeffOn (Icc 0 1) H (truncPhiOn (Icc (0 : ℝ) 1) H (n + 1)) m s τ) := by
    intro m hm1 hm2
    refine ((TWalk.ofWalkFam (hHW m) m).add (TWalk.sum (Finset.Icc 1 m)
      (M := fun l s τ ↦ ((τ ^ (m - l) / (m - l).factorial : ℝ) : ℂ) • iteratedDerivWithin (m - l) ((truncPhiOn (Icc (0 : ℝ) 1) H (n + 1)) l) (Icc 0 1) s)
      fun l hl ↦ ?_)).congr fun s _ τ ↦ rfl
    obtain ⟨hl1, hl2⟩ := Finset.mem_Icc.mp hl
    have := TWalk.ofWalkFam (hΦW l hl1 (by omega) (m - l)) (m - l)
    rwa [show l + (m - l) = m by omega] at this
  have hu : ∀ m, 1 ≤ m → m ≤ n + 1 → TWalk (ΩNA d) lam (fun k s ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) A m (fun s τ ↦ uCoeffOn (Icc 0 1) H (truncPhiOn (Icc (0 : ℝ) 1) H (n + 1)) m s τ) :=
    fun m h1 h2 ↦ ((hv m h1 h2).conj hAu hAu' hHU).congr fun _ _ _ ↦ rfl
  -- the Dyson coefficients
  have hdy : ∀ q, q ≤ n + 1 → TWalk (ΩNA d) lam (fun k s ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) A q (fun s τ ↦ dysonOn (Icc 0 1) H (truncPhiOn (Icc (0 : ℝ) 1) H (n + 1)) s q τ) := by
    intro q
    induction q using Nat.strong_induction_on with
    | _ q ihq =>
    intro hq
    cases q with
    | zero =>
      refine ⟨[([], fun _ _ ↦ 1)], ?_, fun s hs τ ↦ ?_⟩
      · simp only [List.mem_singleton, forall_eq, List.sum_nil]
        exact ⟨by trivial, TKer.ofS stratSmooth_one⟩
      · beta_reduce
        rw [dysonOn_zero, Matrix.mul_one, hAu s hs, List.map_singleton, List.sum_singleton]
        have := walkM_nil (lam · s) ((fun k s ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) · s) (fun _ ↦ (1 : ℂ))
        rw [diagonal_one] at this
        exact this.symm
    | succ q =>
      have hsum : TWalk (ΩNA d) lam (fun k s ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) A (q + 1) (fun s σ ↦ ∑ m ∈ Finset.range (q + 1),
          uCoeffOn (Icc 0 1) H (truncPhiOn (Icc (0 : ℝ) 1) H (n + 1)) (m + 1) s σ * dysonOn (Icc 0 1) H (truncPhiOn (Icc (0 : ℝ) 1) H (n + 1)) s (q - m) σ) := by
        refine TWalk.sum (M := fun m s σ ↦ uCoeffOn (Icc 0 1) H (truncPhiOn (Icc (0 : ℝ) 1) H (n + 1)) (m + 1) s σ * dysonOn (Icc 0 1) H (truncPhiOn (Icc (0 : ℝ) 1) H (n + 1)) s (q - m) σ)
          _ fun m hm ↦ ?_
        have hm' := Finset.mem_range.mp hm
        have := (hu (m + 1) (by omega) (by omega)).mul hAu' (ihq (q - m) (by omega) (by omega))
        rwa [show m + 1 + (q - m) = q + 1 by omega] at this
      exact ((hsum.prim fun s ↦ continuous_dysonOnIntegrand _ H (truncPhiOn (Icc (0 : ℝ) 1) H (n + 1)) s q).smul (-I)).congr fun s _ τ ↦
        dysonOn_succ _ H (truncPhiOn (Icc (0 : ℝ) 1) H (n + 1)) s q τ
  -- the correction
  obtain ⟨l, hl, hcl⟩ := (hdy (n + 1) le_rfl).eval (1 / 2)
  refine ⟨l.map fun t ↦ (t.1, fun L ↦ -I * sincInvK t.2 L), fun t ht ↦ ?_, fun s hs ↦ ?_⟩
  · obtain ⟨u, hu', rfl⟩ := List.mem_map.mp ht
    exact ⟨(hl u hu').1, stratSmooth_smul (-I) (stratSmooth_sincInv (hl u hu').2)⟩
  · beta_reduce
    rw [PhiOn_succ, Matrix.mul_smul, Matrix.smul_mul, frame_cellAvgInv_walkM (hAu s hs) (hAu' s hs) (hHU s hs)
      (hS s hs) ((fun k s ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) · s) (cellCoeffOn (Icc 0 1) H (truncPhiOn (Icc (0 : ℝ) 1) H (n + 1)) (n + 1) s) l (hcl s hs), smul_listSum_walkM, List.map_map]
    rfl

/-- The frame corrections `L_n = A⋆ Φₙ A − i δ_{n1} A⋆A'` of `PhiOn` are walk families (input of
`nfDrift_eq_closedWalk_stratOn`). -/
theorem frameL_PhiOn_walkFam {H A : ℝ → 𝕄} {lam : Fin d → ℝ → ℝ}
    (hHs : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ A (Icc 0 1) s)
    (hlam : ∀ v, ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ (lam v) (Icc 0 1) s)
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s)))
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, (star (A s) * derivWithin A (Icc 0 1) s) p p = 0) :
    ∀ n, 1 ≤ n → WalkFam lam (fun k s ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) {f | StratSmooth (ΩNA d) f} n (frameL A (PhiOn (Icc 0 1) H) n) := by
  have hHd : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ H (Icc 0 1) t :=
    fun t ht ↦ hHs.differentiableOn (by simp) t ht
  have hHU : ∀ s ∈ Icc (0 : ℝ) 1, H s = A s * diagonal (fun i ↦ ((lam i s : ℝ) : ℂ)) * star (A s) :=
    fun s hs ↦ by rw [← hHA s hs, Matrix.mul_assoc, hAu' s hs, Matrix.mul_one]
  have hsΩ : ∀ s ∈ Icc (0 : ℝ) 1, (fun v ↦ lam v s) ∈ ΩNA d := fun s hs ↦
    ⟨fun p q hpq ↦ by by_contra h; exact hsep s hs p q h hpq,
      cellSinc_ne_of_isUnit (hAu s hs) (hAu' s hs) (hHU s hs) (hunit s hs)⟩
  have K := kerClass_stratSmooth isOpen_ΩNA (fun y hy ↦ hy.1) (lamF := lam) (hF := (fun k s ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s)) hsΩ
    (lam' := fun v s ↦ derivWithin (lam v) (Icc 0 1) s) (fun s hs v ↦ (hlam v s hs).hasDerivWithinAt)
    (fun s hs v ↦ by
      beta_reduce
      rw [iteratedDerivWithin_one]
      exact lam_deriv_eq_frame hHd hA hlam hAu hAu' hHA hs v)
  intro n hn
  have hW := framed_PhiOn_walkFam hHs hA hlam hsep hAu hAu' hHA hunit h0 n hn
  by_cases h1 : n = 1
  · subst h1
    have hZ := frameL_zero_walkFam K hHd hA hAu hAu' hHA hsep h0 1 le_rfl
    exact (hW.add hZ).congr fun s _ ↦ by simp [frameL, sub_eq_add_neg]
  · exact hW.congr fun s _ ↦ by simp [frameL, h1]

/-- **(F1) for every order, unconditionally.** For `H` smooth on `[0, 1]` with simple spectrum and `S(adj H(s))`
invertible (non-aliasing), in a smooth parallel eigenframe: for every `n` and `p` there are finitely many words `α`
of weight `n` and kernels smooth on every stratum of `ΩNA` (universal: they depend on neither `s` nor `H`) with
`ω_p^{(n)} = ∫₀¹ Σ_t walkE λ(s) h(s) α_t ϖ_t p p ds`, `h_k = A⋆ H^{(k)} A` — a closed-walk integral. -/
theorem nfDrift_PhiOn_eq_closedWalk {H A : ℝ → 𝕄} {lam : Fin d → ℝ → ℝ}
    (hHs : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ A (Icc 0 1) s)
    (hlam : ∀ v, ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ (lam v) (Icc 0 1) s)
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s)))
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, (star (A s) * derivWithin A (Icc 0 1) s) p p = 0) (p : Fin d) (n : ℕ) :
    ∃ l : List (List ℕ × (List ℝ → ℂ)), (∀ t ∈ l, t.1.sum = n ∧ StratSmooth (ΩNA d) t.2) ∧
      nfDrift lam A (PhiOn (Icc 0 1) H) p n = ∫ s in (0 : ℝ)..1, (l.map fun t ↦ walkE (lam · s)
        (fun k ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) t.1 t.2 p p).sum := by
  have hHU : ∀ s ∈ Icc (0 : ℝ) 1, H s = A s * diagonal (fun i ↦ ((lam i s : ℝ) : ℂ)) * star (A s) :=
    fun s hs ↦ by rw [← hHA s hs, Matrix.mul_assoc, hAu' s hs, Matrix.mul_one]
  have hsΩ : ∀ s ∈ Icc (0 : ℝ) 1, (fun v ↦ lam v s) ∈ ΩNA d := fun s hs ↦
    ⟨fun p q hpq ↦ by by_contra h; exact hsep s hs p q h hpq,
      cellSinc_ne_of_isUnit (hAu s hs) (hAu' s hs) (hHU s hs) (hunit s hs)⟩
  exact nfDrift_eq_closedWalk_stratOn isOpen_ΩNA (fun y hy ↦ hy.1) hHs hA hlam hsΩ hAu hAu' hHA h0
    (frameL_PhiOn_walkFam hHs hA hlam hsep hAu hAu' hHA hunit h0) p n

end RoundedClocksExt
