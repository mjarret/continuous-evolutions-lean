/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersLinearWeight

/-!
# Target G2: the corrections depend smoothly on parameters of the family

The local antiderivative of `linear-identity.tex` (thm:antideriv) uses the index-lowering operator `f`, which on the
corrections is the derivative along a one-parameter family of reparametrizations of time. For that derivative to
exist one needs the corrections of a family `H(t, s)` to depend smoothly on the parameter `t` jointly with `s`. This
file proves it:

* `contDiff_iteratedDeriv_param`: if `F(t, s)` is jointly `C^∞`, so is `(t, s) ↦ ∂_s^k F(t, s)`.
* `contDiff_PhiOn_param`: if `H(t, s)` is jointly `C^∞` and `S(ad_{H(t,s)})` is invertible at every `(t, s)`
  (non-aliasing only, no width bound), then `(t, s) ↦ Φ_n[H(t, ·)](s)` is jointly `C^∞`, for every `n`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- Partial derivatives in the second variable of a jointly smooth function are jointly smooth. -/
theorem contDiff_iteratedDeriv_param {F : E × ℝ → 𝕄} (hF : ContDiff ℝ ∞ F) :
    ∀ k, ContDiff ℝ ∞ (fun p : E × ℝ ↦ iteratedDeriv k (fun s ↦ F (p.1, s)) p.2) := by
  intro k
  induction k with
  | zero => simpa using hF
  | succ k ih =>
    simp only [iteratedDeriv_succ]
    have hf : ContDiff ℝ ∞ (fun x : (E × ℝ) × ℝ ↦ iteratedDeriv k (fun s ↦ F (x.1.1, s)) x.2) :=
      ih.comp (contDiff_fst.fst.prodMk contDiff_snd)
    have h := ContDiff.fderiv (f := fun (p : E × ℝ) (s : ℝ) ↦ iteratedDeriv k (fun s ↦ F (p.1, s)) s)
      (g := fun p : E × ℝ ↦ p.2) (m := ∞) (n := ∞) hf contDiff_snd (by simp)
    have h' := h.clm_apply (contDiff_const (c := (1 : ℝ)))
    convert h' using 1

/-- **Smooth dependence on parameters.** For a jointly smooth two-parameter family `H(t, s)`, non-aliased at
every point, the corrections `Φ_n[H(t, ·)](s)` are jointly smooth in `(t, s)`. -/
theorem contDiff_PhiOn_param (H : E × ℝ → 𝕄) (hsm : ContDiff ℝ ∞ H)
    (hunit : ∀ p, IsUnit (cellAvgL (H p))) :
    ∀ n, ContDiff ℝ ∞ (fun p : E × ℝ ↦ PhiOn univ (fun s ↦ H (p.1, s)) n p.2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp only [PhiOn_zero]; exact contDiff_const
    | succ n =>
      set N := n + 2 with hN
      -- the jet table is jointly smooth
      have hent : ∀ l k : ℕ, ContDiff ℝ ∞ (fun p : E × ℝ ↦ iteratedDeriv k
          (if l = 0 then (fun s ↦ H (p.1, s)) else truncPhiOn univ (fun s ↦ H (p.1, s)) (n + 1) l) p.2) := by
        intro l k
        by_cases hl0 : l = 0
        · simp only [if_pos hl0]; exact contDiff_iteratedDeriv_param hsm k
        · simp only [if_neg hl0]
          by_cases hl : l < n + 1
          · simp only [truncPhiOn, if_pos hl]; exact contDiff_iteratedDeriv_param (ih l hl) k
          · have e : (fun p : E × ℝ ↦ iteratedDeriv k
                (truncPhiOn univ (fun s ↦ H (p.1, s)) (n + 1) l) p.2) = fun _ ↦ (0 : 𝕄) := by
              funext p; simp [truncPhiOn, hl]
            rw [e]; exact contDiff_const
      have hjet : ContDiff ℝ ∞ (fun p : E × ℝ ↦
          jetOn univ (fun s ↦ H (p.1, s)) (truncPhiOn univ (fun s ↦ H (p.1, s)) (n + 1)) N p.2) := by
        refine contDiff_pi.2 fun l ↦ contDiff_pi.2 fun k ↦ ?_
        unfold jetOn
        by_cases h : (l : ℕ) + (k : ℕ) < N
        · simp only [if_pos h, iteratedDerivWithin_univ]; exact hent l k
        · simp only [if_neg h]; exact contDiff_const
      have h1 : ContDiff ℝ ∞ (fun x : 𝕄 × (Fin N → Fin N → 𝕄) ↦
          ((x, (1 / 2 : ℝ)) : (𝕄 × (Fin N → Fin N → 𝕄)) × ℝ)) :=
        contDiff_id.prodMk contDiff_const
      have hout := (contDiff_dysonG_param (fun m ↦ contDiff_genJet N m) (n + 1)).comp h1
      have hc : ContDiff ℝ ∞ (fun p : E × ℝ ↦
          cellCoeffOn univ (fun s ↦ H (p.1, s)) (truncPhiOn univ (fun s ↦ H (p.1, s)) (n + 1)) (n + 1) p.2) := by
        convert hout.comp (hsm.prodMk hjet) using 1
        funext p
        simp only [Function.comp_apply, cellCoeffOn]
        rw [dysonOn_eq_jet _ _ (N := N) (by omega)]
      have hinv : ContDiff ℝ ∞ (fun p : E × ℝ ↦ cellAvgInv (H p)) := by
        rw [contDiff_iff_contDiffAt]
        intro p
        exact (contDiffAt_ringInverse (𝕜 := ℝ) (R := 𝕄 →L[ℝ] 𝕄) (n := ∞) (hunit p).unit).comp p
          ((contDiff_cellAvgL_mat (d := d)).comp hsm).contDiffAt
      convert (hinv.clm_apply hc).const_smul (-I) using 1
      funext p
      rw [PhiOn_succ]

/-- Shifted derivatives: `∂^k (H(· + a))(s) = ∂^k H(s + a)`. -/
theorem iteratedDeriv_comp_add_matrix (f : ℝ → 𝕄) (a : ℝ) (k : ℕ) (s : ℝ) :
    iteratedDeriv k (fun x ↦ f (x + a)) s = iteratedDeriv k f (s + a) := by
  simpa using congrFun (iteratedDeriv_comp_add_const k f a) s

/-- **Translation covariance.** Shifting time shifts every correction: `Φ_n[H(· + a)](s) = Φ_n[H](s + a)`. No
hypothesis is needed (the corrections are defined pointwise from derivatives). -/
theorem PhiOn_comp_add (H : ℝ → 𝕄) (a : ℝ) :
    ∀ n s, PhiOn univ (fun x ↦ H (x + a)) n s = PhiOn univ H n (s + a) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => intro s; simp [PhiOn_zero]
    | succ n =>
      intro s
      set Φa := truncPhiOn univ (fun x ↦ H (x + a)) (n + 1)
      set Φ := truncPhiOn univ H (n + 1)
      have hrel : ∀ l, Φa l = fun x ↦ Φ l (x + a) := by
        intro l; funext x
        by_cases hl : l < n + 1
        · simp only [Φa, Φ, truncPhiOn, if_pos hl]; exact ih l hl x
        · simp only [Φa, Φ, truncPhiOn, if_neg hl, Pi.zero_apply]
      have hv : ∀ m τ, vCoeffOn univ (fun x ↦ H (x + a)) Φa m s τ = vCoeffOn univ H Φ m (s + a) τ := by
        intro m τ
        simp only [vCoeffOn, iteratedDerivWithin_univ, hrel, iteratedDeriv_comp_add_matrix]
      have hd : cellCoeffOn univ (fun x ↦ H (x + a)) Φa (n + 1) s = cellCoeffOn univ H Φ (n + 1) (s + a) := by
        simp only [cellCoeffOn, dysonOn, uCoeffOn, hv]
      rw [PhiOn_succ, PhiOn_succ, hd]

/-! ## The index-lowering operator on jets -/

theorem deriv_snd_eq_fderiv {G : ℝ × ℝ → 𝕄} (hG : ContDiff ℝ ∞ G) (t x : ℝ) :
    deriv (fun x ↦ G (t, x)) x = fderiv ℝ G (t, x) (0, 1) := by
  have h := ((hG.differentiable (by simp)) (t, x)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
  exact h.deriv

theorem deriv_fst_eq_fderiv {G : ℝ × ℝ → 𝕄} (hG : ContDiff ℝ ∞ G) (t x : ℝ) :
    deriv (fun t ↦ G (t, x)) t = fderiv ℝ G (t, x) (1, 0) := by
  have h := ((hG.differentiable (by simp)) (t, x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  exact h.deriv

/-- Mixed partial derivatives of a smooth function of two variables commute. -/
theorem deriv_fst_deriv_snd_comm {G : ℝ × ℝ → 𝕄} (hG : ContDiff ℝ ∞ G) (t x : ℝ) :
    deriv (fun t ↦ deriv (fun x ↦ G (t, x)) x) t = deriv (fun x ↦ deriv (fun t ↦ G (t, x)) t) x := by
  have hdG : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (by simp)
  have hG2 : ContDiff ℝ 2 G := hG.of_le (natCast_le_infty 2)
  have hsymm := (hG2.contDiffAt (x := (t, x))).isSymmSndFDerivAt (by simp)
  have e1 : ∀ v : ℝ × ℝ, ContDiff ℝ ∞ (fun p ↦ fderiv ℝ G p v) := fun v ↦ hdG.clm_apply contDiff_const
  have hfd : ∀ v w : ℝ × ℝ, fderiv ℝ (fun p ↦ fderiv ℝ G p v) (t, x) w = fderiv ℝ (fderiv ℝ G) (t, x) w v := by
    intro v w
    rw [fderiv_clm_apply ((hdG.differentiable (by simp)) _) (differentiableAt_const v)]
    simp
  simp_rw [deriv_snd_eq_fderiv hG, deriv_fst_eq_fderiv hG]
  rw [deriv_fst_eq_fderiv (G := fun p ↦ fderiv ℝ G p (0, 1)) (e1 _),
    deriv_snd_eq_fderiv (G := fun p ↦ fderiv ℝ G p (1, 0)) (e1 _), hfd, hfd, hsymm]

/-- The parameter derivative commutes with every derivative in the second variable. -/
theorem deriv_fst_iteratedDeriv_snd_comm {G : ℝ × ℝ → 𝕄} (hG : ContDiff ℝ ∞ G) :
    ∀ k t x, deriv (fun t ↦ iteratedDeriv k (fun x ↦ G (t, x)) x) t =
      iteratedDeriv k (fun x ↦ deriv (fun t ↦ G (t, x)) t) x := by
  intro k
  induction k with
  | zero => intro t x; simp
  | succ k ih =>
    intro t x
    have hk := contDiff_iteratedDeriv_param hG k
    simp only [iteratedDeriv_succ]
    rw [deriv_fst_deriv_snd_comm (G := fun p : ℝ × ℝ ↦ iteratedDeriv k (fun x ↦ G (p.1, x)) p.2) hk t x]
    congr 1
    funext x
    exact ih t x

/-- Leibniz at `0` against `x²/2`. -/
theorem iteratedDeriv_halfSq_smul {g : ℝ → 𝕄} (hg : ContDiff ℝ ∞ g) (k : ℕ) :
    iteratedDeriv k (fun x ↦ (x ^ 2 / 2 : ℝ) • g x) 0 = ((k.choose 2 : ℕ) : ℝ) • iteratedDeriv (k - 2) g 0 := by
  have hq : ContDiff ℝ ∞ (fun x : ℝ ↦ x ^ 2 / 2) := by fun_prop
  have hL := iteratedDerivWithin_smul (n := k) (mem_univ (0 : ℝ)) uniqueDiffOn_univ
    (f := fun x : ℝ ↦ x ^ 2 / 2) (g := g) (hq.of_le (by exact_mod_cast le_top)).contDiffWithinAt
    (hg.of_le (by exact_mod_cast le_top)).contDiffWithinAt
  simp only [iteratedDerivWithin_univ] at hL
  have e : (fun x ↦ (x ^ 2 / 2 : ℝ) • g x) = (fun x : ℝ ↦ x ^ 2 / 2) • g := rfl
  rw [e, hL]
  have hqd : ∀ i, iteratedDeriv i (fun x : ℝ ↦ x ^ 2 / 2) 0 = if i = 2 then 1 else 0 := by
    intro i
    have : (fun x : ℝ ↦ x ^ 2 / 2) = fun x ↦ (1 / 2 : ℝ) * x ^ 2 := by funext x; ring
    rw [this, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
    split_ifs with h <;> simp
  rw [Finset.sum_eq_single 2]
  · simp [hqd]
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  · intro i _ hi; simp [hqd, hi]
  · intro h2
    have hk : k < 2 := by simpa using h2
    have : k.choose 2 = 0 := Nat.choose_eq_zero_of_lt hk
    simp [this]

/-- **The index-lowering operator on jets.** Reparametrize time by `x ↦ x − t x²/2` (the flow of the vector field
`−(x²/2) ∂_x`, which fixes `0` to second order). The `t`-derivative at `t = 0` of the `k`-th derivative at `0` is
`−k(k−1)/2` times the `(k−1)`-st derivative: `f u_k = −(k(k−1)/2) u_{k−1}`. -/
theorem deriv_iteratedDeriv_reparam {H : ℝ → 𝕄} (hH : ContDiff ℝ ∞ H) (k : ℕ) :
    deriv (fun t ↦ iteratedDeriv k (fun x ↦ H (x - t * (x ^ 2 / 2))) 0) 0 =
      -(((k.choose 2 : ℕ) : ℝ) • iteratedDeriv (k - 1) H 0) := by
  have hG : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ H (p.2 - p.1 * (p.2 ^ 2 / 2))) := hH.comp (by fun_prop)
  rw [deriv_fst_iteratedDeriv_snd_comm hG k 0 0]
  have hdt : ∀ x, deriv (fun t ↦ H (x - t * (x ^ 2 / 2))) 0 = -((x ^ 2 / 2 : ℝ) • deriv H x) := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ x - t * (x ^ 2 / 2)) (-(x ^ 2 / 2)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (x ^ 2 / 2)).const_sub x
    have h2 := ((hH.differentiable (by simp)) (x - 0 * (x ^ 2 / 2))).hasDerivAt.scomp (0 : ℝ) h1
    rw [show (fun t ↦ H (x - t * (x ^ 2 / 2))) = H ∘ (fun t ↦ x - t * (x ^ 2 / 2)) from rfl, h2.deriv]
    simp [neg_smul]
  simp_rw [hdt]
  have hd : ContDiff ℝ ∞ (deriv H) := hH.iterate_deriv 1
  rw [show (fun x ↦ -((x ^ 2 / 2 : ℝ) • deriv H x)) = -(fun x ↦ (x ^ 2 / 2 : ℝ) • deriv H x) from rfl,
    iteratedDeriv_neg, iteratedDeriv_halfSq_smul hd]
  congr 1
  rcases Nat.lt_or_ge k 2 with hk | hk
  · simp [Nat.choose_eq_zero_of_lt hk]
  · congr 1
    rw [← iteratedDeriv_succ']
    congr 1; omega

/-! ## The three operators on the corrections -/

/-- **Weight at any point.** Dilating time about `s₀` by `c` multiplies the `n`-th correction at `s₀` by `cⁿ`. -/
theorem PhiOn_dilate_at (H : ℝ → 𝕄) (hsm : ContDiff ℝ ∞ H) (hunit : ∀ s, IsUnit (cellAvgL (H s)))
    (s₀ c : ℝ) (n : ℕ) :
    PhiOn univ (fun x ↦ H (s₀ + c * (x - s₀))) n s₀ = (c ^ n) • PhiOn univ H n s₀ := by
  set K : ℝ → 𝕄 := fun y ↦ H (y + s₀) with hKdef
  have hK : ContDiff ℝ ∞ K := hsm.comp (by fun_prop)
  have e : (fun x ↦ H (s₀ + c * (x - s₀))) = fun x ↦ (fun y ↦ K (c * y)) (x + -s₀) := by
    funext x; simp only [hKdef]; congr 1; ring
  rw [e, PhiOn_comp_add (fun y ↦ K (c * y)) (-s₀) n s₀, add_neg_cancel,
    PhiOn_comp_mul K hK (fun y ↦ hunit _) c n 0, mul_zero, hKdef, PhiOn_comp_add H s₀ n 0, zero_add]

/-- **The weight operator** `W`, semantically: the derivative of the dilation at `c = 1` is `n Φ_n`. -/
theorem hasDerivAt_PhiOn_dilate (H : ℝ → 𝕄) (hsm : ContDiff ℝ ∞ H) (hunit : ∀ s, IsUnit (cellAvgL (H s)))
    (s₀ : ℝ) (n : ℕ) :
    HasDerivAt (fun c ↦ PhiOn univ (fun x ↦ H (s₀ + c * (x - s₀))) n s₀)
      ((n : ℝ) • PhiOn univ H n s₀) 1 := by
  have e : (fun c ↦ PhiOn univ (fun x ↦ H (s₀ + c * (x - s₀))) n s₀) =
      fun c ↦ (c ^ n) • PhiOn univ H n s₀ := funext fun c ↦ PhiOn_dilate_at H hsm hunit s₀ c n
  rw [e]
  simpa using (hasDerivAt_pow n (1 : ℝ)).smul_const (PhiOn univ H n s₀)

/-- **The index-lowering operator** `f`, semantically, on the corrections: the derivative at `t = 0` along the
reparametrizations `x ↦ x − t x²/2` (at the point `0`; other points by `PhiOn_comp_add`). -/
def lowerPhi (H : ℝ → 𝕄) (n : ℕ) : 𝕄 :=
  deriv (fun t ↦ PhiOn univ (fun x ↦ H (x - t * (x ^ 2 / 2))) n 0) 0

/-- The reparametrized corrections are smooth in the parameter, so `lowerPhi` is a genuine derivative. -/
theorem contDiff_PhiOn_reparam (H : ℝ → 𝕄) (hsm : ContDiff ℝ ∞ H) (hunit : ∀ s, IsUnit (cellAvgL (H s)))
    (n : ℕ) : ContDiff ℝ ∞ (fun t ↦ PhiOn univ (fun x ↦ H (x - t * (x ^ 2 / 2))) n 0) := by
  have h := contDiff_PhiOn_param (E := ℝ) (fun p : ℝ × ℝ ↦ H (p.2 - p.1 * (p.2 ^ 2 / 2)))
    (hsm.comp (by fun_prop)) (fun p ↦ hunit _) n
  exact h.comp (contDiff_id.prodMk contDiff_const)

theorem hasDerivAt_lowerPhi (H : ℝ → 𝕄) (hsm : ContDiff ℝ ∞ H) (hunit : ∀ s, IsUnit (cellAvgL (H s)))
    (n : ℕ) :
    HasDerivAt (fun t ↦ PhiOn univ (fun x ↦ H (x - t * (x ^ 2 / 2))) n 0) (lowerPhi H n) 0 :=
  ((contDiff_PhiOn_reparam H hsm hunit n).differentiable (by simp) 0).hasDerivAt

/-- **`f` lowers the weight by one** (`[W, f] = −f` on the corrections): rescaling time by `c` multiplies
`f Φ_n` by `c^{n−1}`, in the form `c · (fΦ_n)[H(c ·)] = cⁿ · (fΦ_n)[H]`. The reason is the conjugation identity
`c x − t (c x)²/2 = c (x − (t c) x²/2)`. -/
theorem lowerPhi_comp_mul (H : ℝ → 𝕄) (hsm : ContDiff ℝ ∞ H) (hunit : ∀ s, IsUnit (cellAvgL (H s)))
    (c : ℝ) (n : ℕ) :
    c • lowerPhi (fun x ↦ H (c * x)) n = (c ^ n) • lowerPhi H n := by
  have hsmc : ContDiff ℝ ∞ (fun x ↦ H (c * x)) := hsm.comp (by fun_prop)
  have h0 : HasDerivAt (fun t ↦ PhiOn univ (fun x ↦ H (c * (x - t * (x ^ 2 / 2)))) n 0)
      (lowerPhi (fun x ↦ H (c * x)) n) (0 * c) := by
    rw [zero_mul]; exact hasDerivAt_lowerPhi (fun x ↦ H (c * x)) hsmc (fun s ↦ hunit _) n
  have hg := h0.scomp (0 : ℝ) (hasDerivAt_mul_const c)
  have hh := (hasDerivAt_lowerPhi H hsm hunit n).const_smul (c ^ n)
  have e : ∀ t : ℝ, PhiOn univ (fun x ↦ H (c * (x - (t * c) * (x ^ 2 / 2)))) n 0 =
      (c ^ n) • PhiOn univ (fun x ↦ H (x - t * (x ^ 2 / 2))) n 0 := by
    intro t
    have hK : ContDiff ℝ ∞ (fun x ↦ H (x - t * (x ^ 2 / 2))) := hsm.comp (by fun_prop)
    have := PhiOn_comp_mul (fun x ↦ H (x - t * (x ^ 2 / 2))) hK (fun s ↦ hunit _) c n 0
    rw [mul_zero] at this
    rw [← this]
    congr 2; funext x; congr 1; ring
  have hg' : HasDerivAt (fun t ↦ (c ^ n) • PhiOn univ (fun x ↦ H (x - t * (x ^ 2 / 2))) n 0)
      (c • lowerPhi (fun x ↦ H (c * x)) n) 0 := by
    refine hg.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    simp only [Function.comp_apply]
    exact (e t).symm
  exact hg'.unique hh

/-- **Weight `−1` forces zero** (the scaling step behind the nilpotency `f^{m+1} F = 0`): if `g` is differentiable on
`ℝ` and `c g'(c) = −g(c)` for every `c`, then `g(1) = 0`. Indeed `(c g(c))' = 0`, so `c g(c)` is constant, equal to its
value `0` at `c = 0`. -/
theorem eq_zero_of_weight_neg_one {g : ℝ → 𝕄} (hg : Differentiable ℝ g)
    (hw : ∀ c, c • deriv g c = -g c) : g 1 = 0 := by
  have hd : ∀ c, HasDerivAt (fun c ↦ c • g c) 0 c := by
    intro c
    have := (hasDerivAt_id c).smul (hg c).hasDerivAt
    simp only [id, one_smul] at this
    rw [hw c, neg_add_cancel] at this
    exact this
  have hc := is_const_of_deriv_eq_zero (fun c ↦ (hd c).differentiableAt) (fun c ↦ (hd c).deriv) 1 0
  simpa using hc

end RoundedClocksExt
