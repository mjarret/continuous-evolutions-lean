/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersWalkCorr

/-!
# Universal kernels for the drift numbers at every order

`AllOrdersWalkCorr` shows that the framed corrections are walk families. Here the kernel lists are given by an
explicit recursion that does not mention `H`, the frame, or the dimension: `corrT n` (the kernels of `A⋆ Φₙ A`,
mirroring Definition 1: `vₘ`, the conjugation, the Dyson recursion, `S⁻¹`), and `driftKer n` (the kernels of the drift
numbers, through the normal-form recursion `nfTerms`). Then (F1) holds with **universal** kernels:
`nfDrift_PhiOn_eq_driftKer`: `ω_p^{(n)} = ∫₀¹ Σ_{t ∈ driftKer n} walkE λ(s) h(s) t.1 t.2 p p ds` for every `d`, every
`H` and every parallel eigenframe satisfying the hypotheses. Consequences: the drift numbers depend only on `λ` and
`h_1, …, h_n` (`nfDrift_PhiOn_local`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "TL" => List (List ℕ × (ℝ → List ℝ → ℂ))
local notation "SL" => List (List ℕ × (List ℝ → ℂ))

/-! ### Explicit kernel-list operations -/

def powF (k : ℕ) (τ : ℝ) : ℂ := ((τ ^ k / k.factorial : ℝ) : ℂ)

def smulFτ (e : ℝ → ℂ) (l : TL) : TL := l.map fun t ↦ (t.1, fun τ L ↦ e τ * t.2 τ L)

def mulτ (l l' : TL) : TL :=
  l'.flatMap fun u ↦ l.map fun t ↦ (t.1 ++ u.1, fun τ L ↦ t.2 τ (L.take (t.1.length + 1)) * u.2 τ (L.drop t.1.length))

def conjτ (l : TL) : TL := l.map fun t ↦ (t.1, fun τ L ↦ phaseK τ L * t.2 τ L)

def primτ (l : TL) : TL := l.map fun t ↦ (t.1, fun τ L ↦ ∫ σ in (-1 / 2 : ℝ)..τ, t.2 σ L)

def evalτ (l : TL) (τ₀ : ℝ) : SL := l.map fun t ↦ (t.1, t.2 τ₀)

def liftτ (l : SL) : TL := l.map fun t ↦ (t.1, fun _ L ↦ t.2 L)

def sincT (l : SL) : SL := l.map fun t ↦ (t.1, sincInvK t.2)

/-- The kernels of `a = A⋆A'`. -/
def aT : SL := [([1], homK (fun _ ↦ 1))]

/-- The kernels of `A⋆X'A = (A⋆XA)' − (A⋆XA) a + a (A⋆XA)`. -/
def frameDerivT (D : (List ℝ → ℂ) → ℕ → List ℝ → ℂ) (l : SL) : SL :=
  derivT D l ++ smulT (-1) (mulT l aT) ++ mulT aT l

def iterDT (D : (List ℝ → ℂ) → ℕ → List ℝ → ℂ) (l : SL) : ℕ → SL
  | 0 => l
  | k + 1 => frameDerivT D (iterDT D l k)

/-- The kernels of `vₘ` given the kernels `C l` of the corrections. -/
def vT (C : ℕ → SL) (m : ℕ) : TL :=
  smulFτ (powF m) (liftτ [([m], fun _ ↦ 1)]) ++
    (List.ofFn fun i : Fin m ↦ smulFτ (powF (m - (i + 1))) (liftτ (iterDT pDeriv (C (i + 1)) (m - (i + 1))))).flatten

def uT (C : ℕ → SL) (m : ℕ) : TL := conjτ (vT C m)

/-- The kernels of the Dyson coefficients. -/
def dysT (C : ℕ → SL) : ℕ → TL
  | 0 => [([], fun _ _ ↦ 1)]
  | q + 1 => smulFτ (fun _ ↦ -I) (primτ (List.ofFn fun i : Fin (q + 1) ↦ mulτ (uT C (i + 1)) (dysT C (q - i))).flatten)
termination_by q => q
decreasing_by omega

/-- **The kernels of the framed corrections `A⋆ Φₙ A`**, by recursion on `n` (Definition 1 on kernel lists). -/
def corrT : ℕ → SL
  | 0 => []
  | n + 1 => smulT (-I) (sincT (evalτ (dysT (fun l ↦ if h : l < n + 1 then corrT l else []) (n + 1)) (1 / 2)))
decreasing_by all_goals first | omega | (simp_wf; omega)

theorem corrT_succ (n : ℕ) :
    corrT (n + 1) = smulT (-I) (sincT (evalτ (dysT (fun l ↦ if l < n + 1 then corrT l else []) (n + 1)) (1 / 2))) := by
  rw [corrT]
  simp only [dite_eq_ite]

/-- The kernels of the frame corrections `L_n` of `Φ` and of `0`. -/
def frameLT (n : ℕ) : SL := corrT n ++ (if n = 1 then smulT (-I) aT else [])

def frameLT₀ (n : ℕ) : SL := if n = 1 then smulT (-I) aT else []

/-- **The universal drift kernels** `ϖ_n`. -/
def driftKer (n : ℕ) : SL := nfTerms pDeriv frameLT n ++ smulT (-1) (nfTerms pDeriv frameLT₀ n)

/-! ### Explicit walk families -/

def TWalkL (Ω : Set (Fin d → ℝ)) (lamF : Fin d → ℝ → ℝ) (hF : ℕ → ℝ → 𝕄) (A : ℝ → 𝕄) (n : ℕ) (l : TL)
    (M : ℝ → ℝ → 𝕄) : Prop :=
  (∀ t ∈ l, t.1.sum = n ∧ TKer Ω t.2) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ τ, star (A s) * M s τ * A s = (l.map fun t ↦ walkM (lamF · s) (hF · s) t.1 (t.2 τ)).sum

def WalkFamL (lamF : Fin d → ℝ → ℝ) (hF : ℕ → ℝ → 𝕄) (𝒦 : Set (List ℝ → ℂ)) (n : ℕ) (l : SL) (M : ℝ → 𝕄) :
    Prop :=
  (∀ t ∈ l, t.1.sum = n ∧ t.2 ∈ 𝒦) ∧ ∀ s ∈ Icc (0 : ℝ) 1, M s = (l.map fun t ↦ walkM (lamF · s) (hF · s) t.1 t.2).sum

theorem sum_Icc_one_fin {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∀ m, ∑ l ∈ Finset.Icc 1 m, f l = ∑ i : Fin m, f (i + 1)
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega), sum_Icc_one_fin f m, Fin.sum_univ_castSucc]
    simp

namespace TWalkL

variable {Ω : Set (Fin d → ℝ)} {lamF : Fin d → ℝ → ℝ} {hF : ℕ → ℝ → Matrix (Fin d) (Fin d) ℂ}
  {A : ℝ → Matrix (Fin d) (Fin d) ℂ}

theorem congr {n : ℕ} {l : TL} {M N : ℝ → ℝ → Matrix (Fin d) (Fin d) ℂ} (hM : TWalkL Ω lamF hF A n l M)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ τ, N s τ = M s τ) : TWalkL Ω lamF hF A n l N :=
  ⟨hM.1, fun s hs τ ↦ by rw [h s hs τ, hM.2 s hs τ]⟩

theorem append {n : ℕ} {l l' : TL} {M N : ℝ → ℝ → Matrix (Fin d) (Fin d) ℂ} (hM : TWalkL Ω lamF hF A n l M)
    (hN : TWalkL Ω lamF hF A n l' N) : TWalkL Ω lamF hF A n (l ++ l') (fun s τ ↦ M s τ + N s τ) :=
  ⟨fun t ht ↦ (List.mem_append.mp ht).elim (hM.1 t) (hN.1 t), fun s hs τ ↦ by
    rw [Matrix.mul_add, Matrix.add_mul, hM.2 s hs τ, hN.2 s hs τ, List.map_append, List.sum_append]⟩

theorem flatOfFn {n : ℕ} : ∀ {N : ℕ} (f : Fin N → TL) (M : Fin N → ℝ → ℝ → Matrix (Fin d) (Fin d) ℂ),
    (∀ i, TWalkL Ω lamF hF A n (f i) (M i)) →
      TWalkL Ω lamF hF A n (List.ofFn f).flatten (fun s τ ↦ ∑ i, M i s τ)
  | 0, f, M, _ => ⟨by simp, fun s _ τ ↦ by simp⟩
  | N + 1, f, M, h => by
    have := (h 0).append (flatOfFn (fun i ↦ f i.succ) (fun i ↦ M i.succ) fun i ↦ h i.succ)
    rw [List.ofFn_succ, List.flatten_cons]
    exact this.congr fun s _ τ ↦ by rw [Fin.sum_univ_succ]

theorem smulF {n : ℕ} {l : TL} {M : ℝ → ℝ → Matrix (Fin d) (Fin d) ℂ} (e : ℝ → ℂ) (he : GSm d (fun τ _ ↦ e τ))
    (hM : TWalkL Ω lamF hF A n l M) : TWalkL Ω lamF hF A n (smulFτ e l) (fun s τ ↦ e τ • M s τ) := by
  refine ⟨fun t ht ↦ ?_, fun s hs τ ↦ ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact ⟨(hM.1 u hu).1, TKer.mulG he (hM.1 u hu).2⟩
  · rw [Matrix.mul_smul, Matrix.smul_mul, hM.2 s hs τ, smulFτ]
    clear hM
    induction l with
    | nil => simp
    | cons t l ih => rw [List.map_cons, List.sum_cons, smul_add, ih, WalkSum.walkM_smul']; simp

theorem mul (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1) {n m : ℕ} {l l' : TL}
    {M N : ℝ → ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hM : TWalkL Ω lamF hF A n l M) (hN : TWalkL Ω lamF hF A m l' N) :
    TWalkL Ω lamF hF A (n + m) (mulτ l l') (fun s τ ↦ M s τ * N s τ) := by
  refine ⟨fun t ht ↦ ?_, fun s hs τ ↦ ?_⟩
  · obtain ⟨u, hu, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
    exact ⟨by simp [(hM.1 v hv).1, (hN.1 u hu).1], TKer.prod _ (hM.1 v hv).2 (hN.1 u hu).2⟩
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
    rw [e, hM.2 s hs τ, hN.2 s hs τ, c1, c2, sum_walkM_mul_sum, mulτ, List.flatMap_map, List.map_flatMap,
      List.map_flatMap]
    congr 1
    refine List.flatMap_congr fun u _ ↦ ?_
    simp only [List.map_map]
    rfl

theorem conj {H : ℝ → Matrix (Fin d) (Fin d) ℂ} (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHU : ∀ s ∈ Icc (0 : ℝ) 1, H s = A s * diagonal (fun i ↦ ((lamF i s : ℝ) : ℂ)) * star (A s))
    {n : ℕ} {l : TL} {M : ℝ → ℝ → Matrix (Fin d) (Fin d) ℂ} (hM : TWalkL Ω lamF hF A n l M) :
    TWalkL Ω lamF hF A n (conjτ l) (fun s τ ↦ conjH (H s) (M s τ) τ) := by
  refine ⟨fun t ht ↦ ?_, fun s hs τ ↦ ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact ⟨(hM.1 u hu).1, TKer.mulG gsm_phase (hM.1 u hu).2⟩
  · ext p q
    rw [conjH_eigen_entry (hAu s hs) (hAu' s hs) (hHU s hs), hM.2 s hs τ, listSum_walkM_apply, conjτ,
      listSum_walkM_apply, List.map_map]
    clear hM
    induction l with
    | nil => simp
    | cons t l ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, ih, Function.comp_apply]
      congr 1
      exact (walkE_endpoints (lamF · s) (hF · s) t.1 (fun x y ↦ Complex.exp (I * τ * ((x - y : ℝ) : ℂ)))
        (t.2 τ) p q).symm

theorem prim {n : ℕ} {l : TL} {M : ℝ → ℝ → Matrix (Fin d) (Fin d) ℂ} (hMc : ∀ s, Continuous (M s))
    (hM : TWalkL Ω lamF hF A n l M) :
    TWalkL Ω lamF hF A n (primτ l) (fun s τ ↦ ∫ σ in (-1 / 2 : ℝ)..τ, M s σ) := by
  obtain ⟨hl, hM⟩ := hM
  refine ⟨fun t ht ↦ ?_, fun s hs τ ↦ ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact ⟨(hl u hu).1, TKer.prim (hl u hu).2⟩
  · ext p q
    have e1 : ∀ σ, (star (A s) * M s σ * A s) p q =
        (l.map fun t ↦ walkE (lamF · s) (hF · s) t.1 (t.2 σ) p q).sum := fun σ ↦ by
      rw [hM s hs σ, listSum_walkM_apply]
    rw [conj_entry_intervalIntegral (A s) ((hMc s).intervalIntegrable _ _), intervalIntegral.integral_congr
      fun σ _ ↦ e1 σ, primτ, listSum_walkM_apply, List.map_map]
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

theorem eval {n : ℕ} {l : TL} {M : ℝ → ℝ → Matrix (Fin d) (Fin d) ℂ} (hM : TWalkL Ω lamF hF A n l M) (τ₀ : ℝ) :
    WalkFamL lamF hF {f | StratSmooth Ω f} n (evalτ l τ₀) (fun s ↦ star (A s) * M s τ₀ * A s) := by
  refine ⟨fun t ht ↦ ?_, fun s hs ↦ by beta_reduce; rw [hM.2 s hs τ₀, evalτ, List.map_map]; rfl⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact ⟨(hM.1 u hu).1, TKer.eval (hM.1 u hu).2 τ₀⟩

theorem ofWalkFamL {n : ℕ} {l : SL} {X : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hX : WalkFamL lamF hF {f | StratSmooth Ω f} n l (fun s ↦ star (A s) * X s * A s)) (k : ℕ) :
    TWalkL Ω lamF hF A n (smulFτ (powF k) (liftτ l)) (fun s τ ↦ powF k τ • X s) := by
  refine (smulF (powF k) (gsm_pow k) ⟨fun t ht ↦ ?_, fun s hs τ ↦ ?_⟩).congr fun _ _ _ ↦ rfl
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact ⟨(hX.1 u hu).1, TKer.ofS (hX.1 u hu).2⟩
  · have e := hX.2 s hs
    beta_reduce at e
    rw [e, liftτ, List.map_map]; rfl

end TWalkL

/-! ### Explicit framed derivatives -/

theorem iterDT_nil (D : (List ℝ → ℂ) → ℕ → List ℝ → ℂ) : ∀ k, iterDT D [] k = []
  | 0 => rfl
  | k + 1 => by rw [iterDT, iterDT_nil D k]; simp [frameDerivT, derivT, mulT, smulT, aT]

theorem frame_iteratedDeriv_walkFamL {lamF : Fin d → ℝ → ℝ} {hF : ℕ → ℝ → 𝕄} {𝒦 : Set (List ℝ → ℂ)}
    {D : (List ℝ → ℂ) → ℕ → List ℝ → ℂ} (K : KerClass lamF hF 𝒦 D)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective (lamF · s)) {A : ℝ → 𝕄}
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ A (Icc 0 1) s)
    (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1) (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hh : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, HasDerivWithinAt (hF k)
      (hF (k + 1) s + hF k s * (star (A s) * derivWithin A (Icc 0 1) s) -
        (star (A s) * derivWithin A (Icc 0 1) s) * hF k s) (Icc 0 1) s)
    (ha : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u r, (star (A s) * derivWithin A (Icc 0 1) s) u r =
      hF 1 s u r * (-1 / ((lamF u s - lamF r s : ℝ) : ℂ)))
    {X : ℝ → 𝕄} (hX : ContDiffOn ℝ ∞ X (Icc 0 1)) {n : ℕ} {l : SL}
    (hXW : WalkFamL lamF hF 𝒦 n l (fun s ↦ star (A s) * X s * A s)) :
    ∀ k, WalkFamL lamF hF 𝒦 (n + k) (iterDT D l k)
      (fun s ↦ star (A s) * iteratedDerivWithin k X (Icc 0 1) s * A s) := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have haT : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * derivWithin A (Icc 0 1) s =
      (aT.map fun t ↦ walkM (lamF · s) (hF · s) t.1 t.2).sum := fun s hs ↦ by
    ext u r
    rw [ha s hs u r]
    simp [aT, walkM, walkE, homK, div_eq_mul_inv]
  have haM : ∀ t ∈ aT, t.1.sum = 1 ∧ t.2 ∈ 𝒦 := by
    simp only [aT, List.mem_singleton, forall_eq, List.sum_singleton]
    exact ⟨by trivial, K.hom _ K.one⟩
  intro k
  induction k with
  | zero => exact ⟨hXW.1, fun s hs ↦ by rw [iteratedDerivWithin_zero]; exact hXW.2 s hs⟩
  | succ k ih =>
    obtain ⟨hm, he⟩ := ih
    have hdk : ∀ s ∈ Icc (0 : ℝ) 1, derivWithin (fun t ↦ star (A t) * iteratedDerivWithin k X (Icc 0 1) t * A t)
        (Icc 0 1) s = star (A s) * iteratedDerivWithin (k + 1) X (Icc 0 1) s * A s +
          (star (A s) * iteratedDerivWithin k X (Icc 0 1) s * A s) * (star (A s) * derivWithin A (Icc 0 1) s) -
          (star (A s) * derivWithin A (Icc 0 1) s) * (star (A s) * iteratedDerivWithin k X (Icc 0 1) s * A s) := by
      intro s hs
      have hc : ContDiffOn ℝ ∞ (iteratedDerivWithin k X (Icc 0 1)) (Icc 0 1) := contDiffOn_iteratedDerivWithin hD hX k
      have hk := (hc.differentiableOn (by simp) s hs).hasDerivWithinAt
      rw [← iteratedDerivWithin_succ] at hk
      exact (hasDerivWithinAt_frame_conj hs hA hAu hAu' hk).derivWithin (hD s hs)
    have hdT := derivWithin_eq_derivT K hinj (a := fun s ↦ star (A s) * derivWithin A (Icc 0 1) s) hh ha
      (fun t ht ↦ (hm t ht).2) he
    refine ⟨fun t ht ↦ ?_, fun s hs ↦ ?_⟩
    · rw [iterDT, frameDerivT] at ht
      rcases List.mem_append.mp ht with ht | ht
      · rcases List.mem_append.mp ht with ht | ht
        · obtain ⟨u, hu, ht⟩ := List.mem_flatMap.mp ht
          exact ⟨by rw [walkTerms_weight _ _ _ 0 t ht, (hm u hu).1] <;> omega, WalkFam.walkTerms_mem K (hm u hu).2 u.1 0 t ht⟩
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
          obtain ⟨w, hw, hu⟩ := List.mem_flatMap.mp hu
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
          exact ⟨by simp [(hm v hv).1, (haM w hw).1] <;> omega, K.smul _ _ (K.prod _ (hm v hv).2 _ (haM w hw).2 _)⟩
      · obtain ⟨w, hw, hu⟩ := List.mem_flatMap.mp ht
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
        exact ⟨by simp [(haM v hv).1, (hm w hw).1] <;> omega, K.prod _ (haM v hv).2 _ (hm w hw).2 _⟩
    · have e : star (A s) * iteratedDerivWithin (k + 1) X (Icc 0 1) s * A s =
          derivWithin (fun t ↦ star (A t) * iteratedDerivWithin k X (Icc 0 1) t * A t) (Icc 0 1) s -
            (star (A s) * iteratedDerivWithin k X (Icc 0 1) s * A s) * (star (A s) * derivWithin A (Icc 0 1) s) +
            (star (A s) * derivWithin A (Icc 0 1) s) * (star (A s) * iteratedDerivWithin k X (Icc 0 1) s * A s) := by
        rw [hdk s hs]; abel
      have hes := he s hs
      beta_reduce at hes ⊢
      rw [e, hdT s hs, hes, haT s hs, iterDT, frameDerivT, sum_walkM_append, sum_walkM_append, smulT,
        ← smul_sum_walkM, mulT, ← sum_walkM_mul_sum, mulT, ← sum_walkM_mul_sum, neg_one_smul, sub_eq_add_neg]

/-! ### The corrections by the explicit recursion -/

/-- **Proposition `prop:corrwalk` with explicit universal kernels.** `A⋆ Φₙ A = Σ_{t ∈ corrT n} walkM λ h t.1 t.2`
on `[0, 1]`, words of weight `n`, kernels smooth on every stratum of `ΩNA`. -/
theorem corrT_spec {H A : ℝ → 𝕄} {lam : Fin d → ℝ → ℝ}
    (hHs : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ A (Icc 0 1) s)
    (hlam : ∀ v, ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ (lam v) (Icc 0 1) s)
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s)))
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, (star (A s) * derivWithin A (Icc 0 1) s) p p = 0) :
    ∀ n, 1 ≤ n → WalkFamL lam (fun k s ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) {f | StratSmooth (ΩNA d) f} n (corrT n)
      (fun s ↦ star (A s) * PhiOn (Icc 0 1) H n s * A s) := by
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
  have hHW : ∀ m, WalkFamL lam (fun k s ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) {f | StratSmooth (ΩNA d) f} m [([m], fun _ ↦ 1)]
      (fun s ↦ star (A s) * iteratedDerivWithin m H (Icc 0 1) s * A s) := fun m ↦
    ⟨by
      simp only [List.mem_singleton, forall_eq, List.sum_singleton, Set.mem_setOf_eq]
      exact ⟨by trivial, stratSmooth_one⟩, fun s _ ↦ by
      rw [List.map_singleton, List.sum_singleton]
      exact (walkM_single (lam · s) (fun k ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) m).symm⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hΦW : ∀ l, 1 ≤ l → l ≤ n + 1 → ∀ k, WalkFamL lam (fun k s ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) {f | StratSmooth (ΩNA d) f} (l + k)
      (iterDT pDeriv ((fun l ↦ if l < n + 1 then corrT l else []) l) k) (fun s ↦ star (A s) * iteratedDerivWithin k ((truncPhiOn (Icc (0 : ℝ) 1) H (n + 1)) l) (Icc 0 1) s * A s) := by
    intro l hl1 hl2 k
    by_cases hlt : l < n + 1
    · beta_reduce
      rw [truncPhiOn_eq_PhiOn _ _ hlt, if_pos hlt]
      exact frame_iteratedDeriv_walkFamL K hinj hA hAu hAu' hh ha (contDiffOn_PhiOn_of_isUnit hD H hunit hHs l)
        (ih l hlt hl1) k
    · have e : (truncPhiOn (Icc (0 : ℝ) 1) H (n + 1)) l = fun _ ↦ (0 : 𝕄) := by
        funext s
        simp [truncPhiOn, hlt]
      beta_reduce
      rw [e, if_neg hlt, iterDT_nil]
      exact ⟨by simp, fun s _ ↦ by simp [iteratedDerivWithin_const]⟩
  have hv : ∀ m, 1 ≤ m → m ≤ n + 1 → TWalkL (ΩNA d) lam (fun k s ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) A m (vT (fun l ↦ if l < n + 1 then corrT l else []) m)
      (fun s τ ↦ vCoeffOn (Icc 0 1) H (truncPhiOn (Icc (0 : ℝ) 1) H (n + 1)) m s τ) := by
    intro m hm1 hm2
    rw [vT]
    refine ((TWalkL.ofWalkFamL (hHW m) m).append (TWalkL.flatOfFn _
      (fun i s τ ↦ powF (m - (i + 1)) τ • iteratedDerivWithin (m - (i + 1)) ((truncPhiOn (Icc (0 : ℝ) 1) H (n + 1)) (i + 1)) (Icc 0 1) s)
      fun i ↦ ?_)).congr fun s _ τ ↦ ?_
    · have := TWalkL.ofWalkFamL (hΦW (i + 1) (by omega) (by omega) (m - (i + 1))) (m - (i + 1))
      rwa [show i + 1 + (m - (i + 1)) = m by omega] at this
    · rw [vCoeffOn, sum_Icc_one_fin (fun l ↦ ((τ ^ (m - l) / (m - l).factorial : ℝ) : ℂ) •
        iteratedDerivWithin (m - l) ((truncPhiOn (Icc (0 : ℝ) 1) H (n + 1)) l) (Icc 0 1) s) m]
      rfl
  have hu : ∀ m, 1 ≤ m → m ≤ n + 1 → TWalkL (ΩNA d) lam (fun k s ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) A m (uT (fun l ↦ if l < n + 1 then corrT l else []) m)
      (fun s τ ↦ uCoeffOn (Icc 0 1) H (truncPhiOn (Icc (0 : ℝ) 1) H (n + 1)) m s τ) :=
    fun m h1 h2 ↦ ((hv m h1 h2).conj hAu hAu' hHU).congr fun _ _ _ ↦ rfl
  have hdy : ∀ q, q ≤ n + 1 → TWalkL (ΩNA d) lam (fun k s ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) A q (dysT (fun l ↦ if l < n + 1 then corrT l else []) q) (fun s τ ↦ dysonOn (Icc 0 1) H (truncPhiOn (Icc (0 : ℝ) 1) H (n + 1)) s q τ) := by
    intro q
    induction q using Nat.strong_induction_on with
    | _ q ihq =>
    intro hq
    cases q with
    | zero =>
      rw [dysT]
      refine ⟨?_, fun s hs τ ↦ ?_⟩
      · simp only [List.mem_singleton, forall_eq, List.sum_nil]
        exact ⟨by trivial, TKer.ofS stratSmooth_one⟩
      · beta_reduce
        rw [dysonOn_zero, Matrix.mul_one, hAu s hs, List.map_singleton, List.sum_singleton]
        have := walkM_nil (lam · s) ((fun k s ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) · s) (fun _ ↦ (1 : ℂ))
        rw [diagonal_one] at this
        exact this.symm
    | succ q =>
      have hsum : TWalkL (ΩNA d) lam (fun k s ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) A (q + 1)
          (List.ofFn fun i : Fin (q + 1) ↦ mulτ (uT (fun l ↦ if l < n + 1 then corrT l else []) (i + 1)) (dysT (fun l ↦ if l < n + 1 then corrT l else []) (q - i))).flatten
          (fun s σ ↦ ∑ i : Fin (q + 1), uCoeffOn (Icc 0 1) H (truncPhiOn (Icc (0 : ℝ) 1) H (n + 1)) (i + 1) s σ * dysonOn (Icc 0 1) H (truncPhiOn (Icc (0 : ℝ) 1) H (n + 1)) s (q - i) σ) := by
        refine TWalkL.flatOfFn _ (fun i s σ ↦ uCoeffOn (Icc 0 1) H (truncPhiOn (Icc (0 : ℝ) 1) H (n + 1)) (i + 1) s σ * dysonOn (Icc 0 1) H (truncPhiOn (Icc (0 : ℝ) 1) H (n + 1)) s (q - i) σ)
          fun i ↦ ?_
        have := (hu (i + 1) (by omega) (by omega)).mul hAu' (ihq (q - i) (by omega) (by omega))
        rwa [show (i : ℕ) + 1 + (q - i) = q + 1 by omega] at this
      rw [dysT]
      refine ((hsum.prim fun s ↦ ?_).smulF (fun _ ↦ -I) (gsm_const _)).congr fun s _ τ ↦ ?_
      · exact (continuous_dysonOnIntegrand _ H (truncPhiOn (Icc (0 : ℝ) 1) H (n + 1)) s q).congr fun σ ↦ by rw [Finset.sum_range]
      · rw [dysonOn_succ]
        congr 1
        refine intervalIntegral.integral_congr fun σ _ ↦ ?_
        beta_reduce
        rw [Finset.sum_range]
  obtain ⟨hl, hcl⟩ := (hdy (n + 1) le_rfl).eval (1 / 2)
  rw [corrT_succ]
  refine ⟨fun t ht ↦ ?_, fun s hs ↦ ?_⟩
  · obtain ⟨u, hu', rfl⟩ := List.mem_map.mp ht
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu'
    exact ⟨(hl w hw).1, stratSmooth_smul (-I) (stratSmooth_sincInv (hl w hw).2)⟩
  · beta_reduce
    rw [PhiOn_succ, Matrix.mul_smul, Matrix.smul_mul, frame_cellAvgInv_walkM (hAu s hs) (hAu' s hs) (hHU s hs)
      (hS s hs) ((fun k s ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) · s) (cellCoeffOn (Icc 0 1) H (truncPhiOn (Icc (0 : ℝ) 1) H (n + 1)) (n + 1) s) _ (hcl s hs), smulT, sincT,
      smul_listSum_walkM, List.map_map, List.map_map]
    rfl

/-- **(F1) with universal kernels.** For every `d`, every `H` smooth on `[0, 1]` with simple spectrum and
`S(adj H(s))` invertible (non-aliasing), and every smooth parallel eigenframe: for every `n` and `p`,
`ω_p^{(n)} = ∫₀¹ Σ_{t ∈ driftKer n} walkE λ(s) h(s) t.1 t.2 p p ds`, `h_k = A⋆ H^{(k)} A`. The kernel list
`driftKer n` is given by an explicit recursion (`corrT`, `nfTerms`) and depends only on `n`; its words have weight
`n` and its kernels are smooth on every stratum of `ΩNA`. -/
theorem nfDrift_PhiOn_eq_driftKer {H A : ℝ → 𝕄} {lam : Fin d → ℝ → ℝ}
    (hHs : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ A (Icc 0 1) s)
    (hlam : ∀ v, ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ (lam v) (Icc 0 1) s)
    (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (hAu : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu' : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s)))
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, (star (A s) * derivWithin A (Icc 0 1) s) p p = 0) (p : Fin d) (n : ℕ) :
    (∀ t ∈ driftKer n, t.1.sum = n ∧ StratSmooth (ΩNA d) t.2) ∧
      nfDrift lam A (PhiOn (Icc 0 1) H) p n = ∫ s in (0 : ℝ)..1, ((driftKer n).map fun t ↦ walkE (lam · s)
        (fun k ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) t.1 t.2 p p).sum := by
  have hHd : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ H (Icc 0 1) t :=
    fun t ht ↦ hHs.differentiableOn (by simp) t ht
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hHU : ∀ s ∈ Icc (0 : ℝ) 1, H s = A s * diagonal (fun i ↦ ((lam i s : ℝ) : ℂ)) * star (A s) :=
    fun s hs ↦ by rw [← hHA s hs, Matrix.mul_assoc, hAu' s hs, Matrix.mul_one]
  have hinj : ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective (lam · s) := fun s hs p q hpq ↦ by
    by_contra h; exact hsep s hs p q h hpq
  have hsΩ : ∀ s ∈ Icc (0 : ℝ) 1, (fun v ↦ lam v s) ∈ ΩNA d := fun s hs ↦
    ⟨hinj s hs, cellSinc_ne_of_isUnit (hAu s hs) (hAu' s hs) (hHU s hs) (hunit s hs)⟩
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
  have haT : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * derivWithin A (Icc 0 1) s =
      (aT.map fun t ↦ walkM (lam · s) ((fun k s ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) · s) t.1 t.2).sum := fun s hs ↦ by
    ext u r
    rw [ha s hs u r]
    simp [aT, walkM, walkE, homK, div_eq_mul_inv]
  have hC := corrT_spec hHs hA hlam hsep hAu hAu' hHA hunit h0
  have haM : ∀ t ∈ smulT (-I) aT, t.1.sum = 1 ∧ StratSmooth (ΩNA d) t.2 := by
    simp only [smulT, aT, List.map_cons, List.map_nil, List.mem_singleton, forall_eq, List.sum_singleton]
    exact ⟨by trivial, stratSmooth_smul _ (stratSmooth_hom (fun y hy ↦ hy.1) stratSmooth_one)⟩
  have hLa : ∀ s ∈ Icc (0 : ℝ) 1, -(I • (star (A s) * derivWithin A (Icc 0 1) s)) =
      ((smulT (-I) aT).map fun t ↦ walkM (lam · s) ((fun k s ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) · s) t.1 t.2).sum := fun s hs ↦ by
    rw [smulT, ← smul_sum_walkM, ← haT s hs, neg_smul]
  have hLT : ∀ n, 1 ≤ n → ∀ t ∈ frameLT n, t.1.sum = n ∧ t.2 ∈ {f | StratSmooth (ΩNA d) f} := by
    intro n hn t ht
    rw [frameLT] at ht
    rcases List.mem_append.mp ht with ht | ht
    · exact (hC n hn).1 t ht
    · by_cases h1 : n = 1
      · subst h1; rw [if_pos rfl] at ht; exact haM t ht
      · rw [if_neg h1] at ht; simp at ht
  have hLT₀ : ∀ n, 1 ≤ n → ∀ t ∈ frameLT₀ n, t.1.sum = n ∧ t.2 ∈ {f | StratSmooth (ΩNA d) f} := by
    intro n hn t ht
    rw [frameLT₀] at ht
    by_cases h1 : n = 1
    · subst h1; rw [if_pos rfl] at ht; exact haM t ht
    · rw [if_neg h1] at ht; simp at ht
  have hL : ∀ n, 1 ≤ n → ∀ s ∈ Icc (0 : ℝ) 1, frameL A (PhiOn (Icc 0 1) H) n s =
      ((frameLT n).map fun t ↦ walkM (lam · s) ((fun k s ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) · s) t.1 t.2).sum := by
    intro n hn s hs
    have hCs := (hC n hn).2 s hs
    beta_reduce at hCs
    rw [frameL, frameLT, sum_walkM_append, ← hCs]
    by_cases h1 : n = 1
    · subst h1; rw [if_pos rfl, if_pos rfl, ← hLa s hs, sub_eq_add_neg]
    · rw [if_neg h1, if_neg h1]; simp
  have hL₀ : ∀ n, 1 ≤ n → ∀ s ∈ Icc (0 : ℝ) 1, frameL A (fun _ _ ↦ 0) n s =
      ((frameLT₀ n).map fun t ↦ walkM (lam · s) ((fun k s ↦ star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s) · s) t.1 t.2).sum := by
    intro n hn s hs
    rw [frameL, frameLT₀]
    by_cases h1 : n = 1
    · subst h1; rw [if_pos rfl, if_pos rfl, ← hLa s hs]; simp
    · rw [if_neg h1, if_neg h1]; simp
  exact nfDrift_eq_nfTerms K hinj (a := fun s ↦ star (A s) * derivWithin A (Icc 0 1) s) hh ha hLT hLT₀ hL hL₀ p n


/-! ### Locality (F2(d)) -/

theorem walkE_congr_h (lam : Fin d → ℝ) {h h' : ℕ → 𝕄} (α : List ℕ) (hα : ∀ k ∈ α, h k = h' k)
    (f : List ℝ → ℂ) (p q : Fin d) : walkE lam h α f p q = walkE lam h' α f p q := by
  induction α generalizing f p with
  | nil => rfl
  | cons k α ih =>
    simp only [walkE]
    rw [hα k List.mem_cons_self]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [ih (fun j hj ↦ hα j (List.mem_cons_of_mem k hj))]

/-- **Locality (F2(d)).** Two families with the same eigenvalues whose framed jets `h_k = A⋆ H^{(k)} A` agree for
`1 ≤ k ≤ n` on `[0, 1]` have the same drift numbers of order `n`. -/
theorem nfDrift_PhiOn_local {H A H₁ A₁ : ℝ → 𝕄} {lam : Fin d → ℝ → ℝ}
    (hHsA : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hAA : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ A (Icc 0 1) s)
    (hlamA : ∀ v, ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ (lam v) (Icc 0 1) s)
    (hsepA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (hAuA : ∀ s ∈ Icc (0 : ℝ) 1, star (A s) * A s = 1)
    (hAu'A : ∀ s ∈ Icc (0 : ℝ) 1, A s * star (A s) = 1)
    (hHAA : ∀ s ∈ Icc (0 : ℝ) 1, H s * A s = A s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    (hunitA : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H s)))
    (h0A : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, (star (A s) * derivWithin A (Icc 0 1) s) p p = 0)
    (hHsA₁ : ContDiffOn ℝ ∞ H₁ (Icc 0 1))
    (hAA₁ : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ A₁ (Icc 0 1) s)
    (hlamA₁ : ∀ v, ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ (lam v) (Icc 0 1) s)
    (hsepA₁ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → lam p s ≠ lam q s)
    (hAuA₁ : ∀ s ∈ Icc (0 : ℝ) 1, star (A₁ s) * A₁ s = 1)
    (hAu'A₁ : ∀ s ∈ Icc (0 : ℝ) 1, A₁ s * star (A₁ s) = 1)
    (hHAA₁ : ∀ s ∈ Icc (0 : ℝ) 1, H₁ s * A₁ s = A₁ s * diagonal (fun p ↦ ((lam p s : ℝ) : ℂ)))
    (hunitA₁ : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (H₁ s)))
    (h0A₁ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, (star (A₁ s) * derivWithin A₁ (Icc 0 1) s) p p = 0)
    (n : ℕ) (hjet : ∀ k, 1 ≤ k → k ≤ n → ∀ s ∈ Icc (0 : ℝ) 1,
      star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s = star (A₁ s) * iteratedDerivWithin k H₁ (Icc 0 1) s * A₁ s)
    (p : Fin d) :
    nfDrift lam A (PhiOn (Icc 0 1) H) p n = nfDrift lam A₁ (PhiOn (Icc 0 1) H₁) p n := by
  have hjet' : ∀ k, k ≤ n → ∀ s ∈ Icc (0 : ℝ) 1,
      star (A s) * iteratedDerivWithin k H (Icc 0 1) s * A s =
        star (A₁ s) * iteratedDerivWithin k H₁ (Icc 0 1) s * A₁ s := by
    intro k hk s hs
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [iteratedDerivWithin_zero, iteratedDerivWithin_zero, Matrix.mul_assoc, hHAA s hs, ← Matrix.mul_assoc,
        hAuA s hs, Matrix.one_mul, Matrix.mul_assoc, hHAA₁ s hs, ← Matrix.mul_assoc, hAuA₁ s hs, Matrix.one_mul]
    · exact hjet k hk0 hk s hs
  obtain ⟨hm, e⟩ := nfDrift_PhiOn_eq_driftKer hHsA hAA hlamA hsepA hAuA hAu'A hHAA hunitA h0A p n
  obtain ⟨-, e₁⟩ := nfDrift_PhiOn_eq_driftKer hHsA₁ hAA₁ hlamA₁ hsepA₁ hAuA₁ hAu'A₁ hHAA₁ hunitA₁ h0A₁ p n
  rw [e, e₁]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le zero_le_one] at hs
  beta_reduce
  congr 1
  refine List.map_congr_left fun t ht ↦ walkE_congr_h _ _ (fun k hk ↦ hjet' k ?_ s hs) _ _ _
  exact (hm t ht).1 ▸ List.le_sum_of_mem hk

end RoundedClocksExt
