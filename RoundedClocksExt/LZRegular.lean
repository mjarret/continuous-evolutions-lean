/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.LZFoldBound
public import RoundedClocksExt.LZCoupling
public import RoundedClocksExt.LZPhaseBounds
public import RoundedClocksExt.LZChirpForm

/-!
# Regularity of the Landau–Zener data from the Hamiltonian (lz.tex, obligation 1'')

The frame-level theorem `lz_chirp_fold` asks for a coupling `α` and phases `Φ̃` that are `C²`/`C⁵` on all of `ℝ`,
while Kato's frame `A` is only produced near `[0, 1]`. This file supplies those functions from the spectral data:

* `contDiffOn_of_linear_ode`: a solution of `f' = K f` on an open set is `C^(m+1)` there when `K` is `C^m`;
* `kato_transport_open`: Kato's transport `A' = 𝒜 A` holds on the open interval `(-1, 2)`;
* `eqOn_of_linear_ode`: two solutions of `A' = 𝒜 A` with `A(0) = 1` agree on `[0, 1]` (skew `𝒜`, one unitary);
* `lzBump`: a smooth cutoff, `1` on `[0, 1]`, supported in `(-1, 2)`; `contDiff_smul_of_tsupport`;
* `cutCoupling`, `contDiff_cutCoupling`: the cut-off coupling `χ (A^† 𝒜 A)_lm` is `C^m` on `ℝ` if `P ∈ C^(m+1)`;
* `lzPrim`, `lzPhase`: the phases `Λ_r = ∫_0^s λ_r` and the folded phase matrix (diagonal `s²/2`), `C^(m+1)`
  when `λ ∈ C^m`, with their derivatives.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt.LZ

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **Bootstrap for a linear ODE**: if `f' = K f` on an open set `U` and `K ∈ C^m(U)`, then `f ∈ C^(m+1)(U)`. -/
theorem contDiffOn_of_linear_ode {U : Set ℝ} (hU : IsOpen U) {f K : ℝ → 𝕄}
    (hf : ∀ s ∈ U, HasDerivAt f (K s * f s) s) (m : ℕ) (hK : ContDiffOn ℝ m K U) :
    ContDiffOn ℝ (m + 1 : ℕ) f U := by
  have step : ∀ j : ℕ, ContDiffOn ℝ j K U → ContDiffOn ℝ j f U → ContDiffOn ℝ (j + 1 : ℕ) f U := by
    intro j hKj hfj
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen hU]
    refine ⟨fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
    exact (hKj.mul hfj).congr fun s hs ↦ (hf s hs).deriv
  induction m with
  | zero => exact step 0 hK (contDiffOn_zero.2 fun s hs ↦ (hf s hs).continuousAt.continuousWithinAt)
  | succ j ih => exact step (j + 1) hK (ih (hK.of_le (by exact_mod_cast Nat.le_succ j)))

/-- **Kato's transport on the open interval `(-1, 2)`** (the construction of `kato_transport`, exported with the
derivative on an open set containing `[0, 1]`). -/
theorem kato_transport_open {P P' : Fin d → ℝ → 𝕄} (hPh : ∀ p s, (P p s).IsHermitian)
    (hPP : ∀ p q s, P p s * P q s = if p = q then P p s else 0)
    (hsum : ∀ s, ∑ p, P p s = 1) (hP' : ∀ p s, HasDerivAt (P p) (P' p s) s) (hP'c : ∀ p, Continuous (P' p)) :
    ∃ A : ℝ → 𝕄, A 0 = 1 ∧ ∀ s ∈ Ioo (-1 : ℝ) 2, HasDerivAt A (katoGen P P' s * A s) s := by
  have hPc : ∀ p, Continuous (P p) := fun p ↦ continuous_iff_continuousAt.mpr fun s ↦ (hP' p s).continuousAt
  have h𝒜c : Continuous (katoGen P P') := by
    show Continuous (fun s ↦ ∑ p, P' p s * P p s)
    exact continuous_finset_sum _ fun p _ ↦ (hP'c p).mul (hPc p)
  set G : ℝ → 𝕄 := fun t ↦ I • katoGen P P' (t - 1) with hG
  have hGh : ∀ t, (G t).IsHermitian := by
    intro t
    show (I • katoGen P P' (t - 1))ᴴ = I • katoGen P P' (t - 1)
    rw [← Matrix.star_eq_conjTranspose, star_smul, kato_skew hPh hPP hsum hP']
    simp
  have hGc : Continuous G := continuous_const.smul (h𝒜c.comp (continuous_sub_right 1))
  obtain ⟨U, hU, -⟩ := exists_unique_evolution G 3 (by norm_num) (fun t _ ↦ hGh t)
    (UnitaryProducts.Prose.regulated_of_continuousOn hGc.continuousOn)
  have hUd := hasDerivWithinAt_of_isEvolution (by norm_num : (0 : ℝ) < 3) (fun t _ ↦ hGh t) hGc.continuousOn hU
  have hUu : ∀ t ∈ Icc (0 : ℝ) 3, star (U t) * U t = 1 := hU.2.2.1
  have hU1 : U 1 * star (U 1) = 1 := mul_eq_one_comm.mp (hUu 1 ⟨by norm_num, by norm_num⟩)
  refine ⟨fun s ↦ U (s + 1) * star (U 1), by simpa using hU1, fun s hs ↦ ?_⟩
  have ht : s + 1 ∈ Ioo (0 : ℝ) 3 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h1 := (hUd (s + 1) (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have h2 := (h1.comp_add_const s 1).mul_const (star (U 1))
  refine h2.congr_deriv ?_
  simp only [hG, add_sub_cancel_right, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, neg_mul, I_mul_I, neg_neg,
    one_smul]

/-- **Uniqueness for Kato's transport on `[0, 1]`**: two solutions of `A' = K A` with `A(0) = 1`, `K` skew and one
of them unitary on `[0, 1]`, agree there (`(B^† A)' = 0`). -/
theorem eqOn_of_linear_ode {K A B : ℝ → 𝕄} (hK : ∀ s, star (K s) = -K s)
    (hA : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt A (K s * A s) s) (hB : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt B (K s * B s) s)
    (hA0 : A 0 = 1) (hB0 : B 0 = 1) (hAu : ∀ s ∈ Icc (0:ℝ) 1, star (A s) * A s = 1) :
    ∀ s ∈ Icc (0:ℝ) 1, B s = A s := by
  have hW : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun s ↦ star (B s) * A s) 0 s := by
    intro s hs
    have hBs : HasDerivAt (fun s ↦ star (B s)) (-(star (B s) * K s)) s := by
      refine (hB s hs).star.congr_deriv ?_
      rw [StarMul.star_mul, hK s, Matrix.mul_neg]
    refine (hBs.mul (hA s hs)).congr_deriv ?_
    rw [Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel]
  intro s hs
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s ↦ star (B s) * A s)
    (f' := fun _ ↦ 0) (C := 0) (fun x hx ↦ (hW x hx).hasDerivWithinAt) (fun x _ ↦ by simp) s hs
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  have h' : star (B s) * A s = 1 := by
    have e : star (B s) * A s = star (B 0) * A 0 := h
    rw [e, hA0, hB0, star_one, Matrix.mul_one]
  have hAA : A s * star (A s) = 1 := mul_eq_one_comm.mp (hAu s hs)
  have hBA : star (B s) = star (A s) := by
    calc star (B s) = star (B s) * (A s * star (A s)) := by rw [hAA, Matrix.mul_one]
      _ = star (A s) := by rw [← Matrix.mul_assoc, h', Matrix.one_mul]
  simpa using congrArg star hBA

/-- A product with a cutoff whose topological support lies in an open set where `f` is `C^n` is `C^n` on `ℝ`. -/
theorem contDiff_smul_of_tsupport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ n χ) {f : ℝ → E} {U : Set ℝ} (hU : IsOpen U) (hf : ContDiffOn ℝ n f U)
    (hsupp : tsupport χ ⊆ U) : ContDiff ℝ n (fun s ↦ χ s • f s) := by
  refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
  by_cases hx : x ∈ U
  · exact hχ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
  · have h0 : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hx (hsupp h)
    refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
    filter_upwards [h0] with y hy
    simp [hy]

/-- The smooth cutoff of the regularity step: `1` on `[0, 1]`, support `(-1/2, 3/2)`. -/
def lzBump : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

theorem lzBump_one {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : lzBump s = 1 := by
  apply lzBump.one_of_mem_closedBall
  show s ∈ Metric.closedBall (1 / 2 : ℝ) (1 / 2)
  rw [Real.closedBall_eq_Icc]
  constructor <;> linarith [hs.1, hs.2]

theorem lzBump_tsupport : tsupport (lzBump : ℝ → ℝ) ⊆ Ioo (-1) 2 := by
  rw [lzBump.tsupport_eq]
  show Metric.closedBall (1 / 2 : ℝ) 1 ⊆ _
  rw [Real.closedBall_eq_Icc]
  intro x hx
  constructor <;> linarith [hx.1, hx.2]

/-- The cut-off frame coupling `χ(s) (A(s)^† 𝒜(s) A(s))_lm`; it equals the coupling on `[0, 1]`. -/
def cutCoupling (P P' : Fin d → ℝ → 𝕄) (A : ℝ → 𝕄) (l m : Fin d) (s : ℝ) : ℂ :=
  lzBump s • (star (A s) * katoGen P P' s * A s) l m

theorem cutCoupling_eq {P P' : Fin d → ℝ → 𝕄} {A : ℝ → 𝕄} (l m : Fin d) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    cutCoupling P P' A l m s = (star (A s) * katoGen P P' s * A s) l m := by
  simp [cutCoupling, lzBump_one hs]

/-- **The cut-off coupling is `C^m` on `ℝ`** when the projections are `C^(m+1)` and `A` solves Kato's transport
on `(-1, 2)`. -/
theorem contDiff_cutCoupling {m : ℕ} {P : Fin d → ℝ → 𝕄} (hP : ∀ r, ContDiff ℝ (m + 1 : ℕ) (P r))
    {A : ℝ → 𝕄} (hA : ∀ s ∈ Ioo (-1 : ℝ) 2, HasDerivAt A (katoGen P (fun r ↦ deriv (P r)) s * A s) s)
    (l j : Fin d) : ContDiff ℝ m (cutCoupling P (fun r ↦ deriv (P r)) A l j) := by
  have hK : ContDiff ℝ m (katoGen P (fun r ↦ deriv (P r))) := by
    show ContDiff ℝ m (fun s ↦ ∑ r, deriv (P r) s * P r s)
    refine ContDiff.sum fun r _ ↦ ?_
    have h := hP r
    rw [Nat.cast_add, Nat.cast_one] at h
    exact (contDiff_succ_iff_deriv.mp h).2.2.mul (h.of_le (by exact_mod_cast le_self_add))
  have hAm : ContDiffOn ℝ m A (Ioo (-1) 2) :=
    (contDiffOn_of_linear_ode isOpen_Ioo hA m hK.contDiffOn).of_le (by exact_mod_cast Nat.le_succ m)
  have hAs : ContDiffOn ℝ m (fun s ↦ star (A s)) (Ioo (-1) 2) := by
    have h := (starL' ℝ : 𝕄 ≃L[ℝ] 𝕄).contDiff.comp_contDiffOn hAm
    simpa [Function.comp_def] using h
  have hM : ContDiffOn ℝ m (fun s ↦ star (A s) * katoGen P (fun r ↦ deriv (P r)) s * A s) (Ioo (-1) 2) :=
    (hAs.mul hK.contDiffOn).mul hAm
  have he : ContDiffOn ℝ m (fun s ↦ (star (A s) * katoGen P (fun r ↦ deriv (P r)) s * A s) l j) (Ioo (-1) 2) :=
    ((entryCLM l j).restrictScalars ℝ).contDiff.comp_contDiffOn hM
  exact contDiff_smul_of_tsupport lzBump.contDiff isOpen_Ioo he lzBump_tsupport

/-- The integrated eigenvalues `Λ_r(s) = ∫_0^s λ_r`. -/
def lzPrim (lam : ℝ → Fin d → ℝ) (s : ℝ) (r : Fin d) : ℝ := ∫ u in (0 : ℝ)..s, lam u r

theorem hasDerivAt_lzPrim {lam : ℝ → Fin d → ℝ} (hc : ∀ r, Continuous fun s ↦ lam s r) (r : Fin d) (s : ℝ) :
    HasDerivAt (fun s ↦ lzPrim lam s r) (lam s r) s :=
  ((hc r).integral_hasStrictDerivAt 0 s).hasDerivAt

theorem lzPrim_zero (lam : ℝ → Fin d → ℝ) (r : Fin d) : lzPrim lam 0 r = 0 := by
  simp [lzPrim]

theorem contDiff_lzPrim {m : ℕ} {lam : ℝ → Fin d → ℝ} (h : ∀ r, ContDiff ℝ m fun s ↦ lam s r) (r : Fin d) :
    ContDiff ℝ (m + 1 : ℕ) (fun s ↦ lzPrim lam s r) := by
  have hc := fun r ↦ (h r).continuous
  rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_lzPrim hc r s).differentiableAt, fun h ↦ by simp at h, ?_⟩
  have e : deriv (fun s ↦ lzPrim lam s r) = fun s ↦ lam s r := funext fun s ↦ (hasDerivAt_lzPrim hc r s).deriv
  rw [e]
  exact h r

/-- The shift of the selected fold: `2πk` on the level `p`, `0` elsewhere. -/
def foldShift (p : Fin d) (k : ℤ) (r : Fin d) : ℝ := if r = p then 2 * π * k else 0

/-- The folded phase matrix of the selected fold, `Φ̃_lm = a_l − a_m` (`a = aliasPhase Λ p k`) off the diagonal
and `s²/2` on it. -/
def lzPhase (Λ : ℝ → Fin d → ℝ) (p : Fin d) (k : ℤ) : Fin d → Fin d → ℝ → ℝ :=
  offDiagPhase fun l m s ↦ aliasPhase Λ p k s l - aliasPhase Λ p k s m

theorem lzPhase_off (Λ : ℝ → Fin d → ℝ) (p : Fin d) (k : ℤ) {l m : Fin d} (h : l ≠ m) :
    lzPhase Λ p k l m = fun s ↦ (Λ s l - foldShift p k l * s) - (Λ s m - foldShift p k m * s) := by
  funext s
  simp [lzPhase, offDiagPhase, h, aliasPhase, foldShift]

theorem lzPhase_diag (Λ : ℝ → Fin d → ℝ) (p : Fin d) (k : ℤ) (l : Fin d) :
    lzPhase Λ p k l l = fun s ↦ s ^ 2 / 2 := by
  funext s
  simp [lzPhase, offDiagPhase]

theorem contDiff_lzPhase {m : ℕ} {Λ : ℝ → Fin d → ℝ} (hΛ : ∀ r, ContDiff ℝ m fun s ↦ Λ s r) (p : Fin d)
    (k : ℤ) (l j : Fin d) : ContDiff ℝ m (lzPhase Λ p k l j) := by
  by_cases h : l = j
  · subst h
    rw [lzPhase_diag]
    exact (contDiff_id.pow 2).div_const 2
  · rw [lzPhase_off Λ p k h]
    exact ((hΛ l).sub (contDiff_const.mul contDiff_id)).sub ((hΛ j).sub (contDiff_const.mul contDiff_id))

/-- Off the diagonal, the folded phase of `Λ = ∫ λ` has derivative the folded gap `λ̃_l − λ̃_m`. -/
theorem hasDerivAt_lzPhase_off {lam : ℝ → Fin d → ℝ} (hc : ∀ r, Continuous fun s ↦ lam s r) (p : Fin d)
    (k : ℤ) {l m : Fin d} (h : l ≠ m) (s : ℝ) :
    HasDerivAt (lzPhase (lzPrim lam) p k l m)
      ((lam s l - foldShift p k l) - (lam s m - foldShift p k m)) s := by
  rw [lzPhase_off _ p k h]
  refine (((hasDerivAt_lzPrim hc l s).sub ((hasDerivAt_id s).const_mul _)).sub
    ((hasDerivAt_lzPrim hc m s).sub ((hasDerivAt_id s).const_mul _))).congr_deriv ?_
  simp

theorem deriv_lzPhase_off {lam : ℝ → Fin d → ℝ} (hc : ∀ r, Continuous fun s ↦ lam s r) (p : Fin d)
    (k : ℤ) {l m : Fin d} (h : l ≠ m) :
    deriv (lzPhase (lzPrim lam) p k l m) = fun s ↦ (lam s l - foldShift p k l) - (lam s m - foldShift p k m) :=
  funext fun s ↦ (hasDerivAt_lzPhase_off hc p k h s).deriv

end RoundedClocksExt.LZ
