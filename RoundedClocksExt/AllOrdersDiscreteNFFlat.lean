/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersDiscreteNFDriftJets

/-!
# Target G3: a flat eigenframe at the ends gives the end conditions of the drift phases

`dnf_clock_drift_of_jets` asks the diagonal corrections `(D_l)_pp` to have matching jets at `0` and `1`. Here this
is derived from flatness of the eigenframe: if every derivative of order `≥ 1` of `A` vanishes at a point `s₀`,
then every overlap coefficient `O_n = (1/n!) (A^{(n)})† A`, `n ≥ 1`, vanishes there to infinite order, and so do
all `Y_n`, `D_n`, `n ≥ 1`: in the order-`m` known part `Q_m` every term carries a factor `O_{≥1}`, `Y_{≥1}`,
`D_{≥1}` or a derivative of the constant `Y_0 = 1`, and the homological and diagonal steps multiply entries by
smooth functions. The eigenvalues need not be flat.

* `Flat s₀ f`: `f` smooth and all its derivatives (including the value) vanish at `s₀`; closure lemmas;
* `dnf_flat`: flat overlap coefficients give flat `Y_n`, `D_n` (`n ≥ 1`);
* `dnf_clock_drift_flat`: the clock with integrated drift phases when the eigenframe is flat at `0` and `1`.
-/

@[expose] public section

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Matrix

noncomputable section

namespace RoundedClocksExt

/-- `iteratedDeriv` commutes with a continuous `ℝ`-linear map. -/
theorem iteratedDeriv_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (k : ℕ) (s : ℝ) :
    iteratedDeriv k (fun t ↦ L (f t)) s = L (iteratedDeriv k f s) := by
  have h := L.iteratedFDeriv_comp_left (hf.contDiffAt (x := s)) (i := k) (by exact_mod_cast le_top)
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
  show iteratedFDeriv ℝ k (L ∘ f) s (fun _ ↦ 1) = _
  rw [h]
  rfl

theorem iteratedDeriv_iterate_add_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) (j n : ℕ) :
    iteratedDeriv j (iteratedDeriv n f) = iteratedDeriv (j + n) f := by
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, Function.iterate_add]
  rfl

/-- `f` is smooth and vanishes to infinite order at `s₀`. -/
def Flat (s₀ : ℝ) (f : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ j, iteratedDeriv j f s₀ = 0

theorem flat_zero (s₀ : ℝ) : Flat s₀ (fun _ ↦ 0) :=
  ⟨contDiff_const, fun j ↦ by simp only [iteratedDeriv_const]; split_ifs <;> rfl⟩

theorem Flat.add {s₀ : ℝ} {f g : ℝ → ℂ} (hf : Flat s₀ f) (hg : Flat s₀ g) : Flat s₀ (fun s ↦ f s + g s) :=
  ⟨hf.1.add hg.1, fun j ↦ by
    rw [iteratedDeriv_fun_add (contDiffAt_of_smooth hf.1 j s₀) (contDiffAt_of_smooth hg.1 j s₀), hf.2, hg.2,
      add_zero]⟩

theorem Flat.neg {s₀ : ℝ} {f : ℝ → ℂ} (hf : Flat s₀ f) : Flat s₀ (fun s ↦ -f s) :=
  ⟨hf.1.neg, fun j ↦ by rw [iteratedDeriv_fun_neg, hf.2, neg_zero]⟩

theorem Flat.sub {s₀ : ℝ} {f g : ℝ → ℂ} (hf : Flat s₀ f) (hg : Flat s₀ g) : Flat s₀ (fun s ↦ f s - g s) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Flat.sum {s₀ : ℝ} {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℂ} (hf : ∀ i ∈ S, Flat s₀ (f i)) :
    Flat s₀ (fun s ↦ ∑ i ∈ S, f i s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using flat_zero s₀
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a S)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- A smooth multiple of a flat function is flat (Leibniz rule). -/
theorem Flat.mul_left {s₀ : ℝ} {f g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hf : Flat s₀ f) :
    Flat s₀ (fun s ↦ g s * f s) := by
  refine ⟨hg.mul hf.1, fun j ↦ ?_⟩
  change iteratedDeriv j (g * f) s₀ = 0
  rw [iteratedDeriv_mul (contDiffAt_of_smooth hg j s₀) (contDiffAt_of_smooth hf.1 j s₀)]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [hf.2, mul_zero]

theorem Flat.mul_right {s₀ : ℝ} {f g : ℝ → ℂ} (hf : Flat s₀ f) (hg : ContDiff ℝ ∞ g) :
    Flat s₀ (fun s ↦ f s * g s) := by
  simpa only [mul_comm] using hf.mul_left hg

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The `(p, q)` entry as a continuous `ℝ`-linear map. -/
def entryCLM (p q : Fin d) : 𝕄 →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj q).comp ((ContinuousLinearMap.proj p).comp
    (Matrix.ofLinearEquiv ℝ : (Fin d → Fin d → ℂ) ≃ₗ[ℝ] 𝕄).symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem entryCLM_apply (p q : Fin d) (M : 𝕄) : entryCLM p q M = M p q := rfl

theorem iteratedDeriv_entry {f : ℝ → 𝕄} (hf : ContDiff ℝ ∞ f) (k : ℕ) (s : ℝ) (p q : Fin d) :
    iteratedDeriv k (fun t ↦ f t p q) s = iteratedDeriv k f s p q :=
  iteratedDeriv_clm_comp (entryCLM p q) hf k s

/-- Every entry of `F` is flat at `s₀`. -/
def MFlat (s₀ : ℝ) (F : ℝ → 𝕄) : Prop := ∀ p q, Flat s₀ (fun s ↦ F s p q)

theorem MFlat.contDiff {s₀ : ℝ} {F : ℝ → 𝕄} (hF : MFlat s₀ F) : ContDiff ℝ ∞ F :=
  dnf_contDiff_iff_entry.mpr fun p q ↦ (hF p q).1

theorem mflat_zero (s₀ : ℝ) : MFlat s₀ (fun _ ↦ (0 : 𝕄)) := fun _ _ ↦ by simpa using flat_zero s₀

theorem MFlat.sub {s₀ : ℝ} {F G : ℝ → 𝕄} (hF : MFlat s₀ F) (hG : MFlat s₀ G) : MFlat s₀ (fun s ↦ F s - G s) :=
  fun p q ↦ by simpa only [Matrix.sub_apply] using (hF p q).sub (hG p q)

theorem MFlat.sum {s₀ : ℝ} {ι : Type*} (S : Finset ι) {F : ι → ℝ → 𝕄} (hF : ∀ i ∈ S, MFlat s₀ (F i)) :
    MFlat s₀ (fun s ↦ ∑ i ∈ S, F i s) :=
  fun p q ↦ by simpa only [Matrix.sum_apply] using Flat.sum S fun i hi ↦ hF i hi p q

theorem MFlat.mul_left {s₀ : ℝ} {F G : ℝ → 𝕄} (hG : ContDiff ℝ ∞ G) (hF : MFlat s₀ F) :
    MFlat s₀ (fun s ↦ G s * F s) := fun p q ↦ by
  simp only [Matrix.mul_apply]
  exact Flat.sum _ fun k _ ↦ (hF k q).mul_left (dnf_contDiff_iff_entry.mp hG p k)

theorem MFlat.mul_right {s₀ : ℝ} {F G : ℝ → 𝕄} (hF : MFlat s₀ F) (hG : ContDiff ℝ ∞ G) :
    MFlat s₀ (fun s ↦ F s * G s) := fun p q ↦ by
  simp only [Matrix.mul_apply]
  exact Flat.sum _ fun k _ ↦ (hF p k).mul_right (dnf_contDiff_iff_entry.mp hG k q)

theorem MFlat.const_smul {s₀ : ℝ} {F : ℝ → 𝕄} (c : ℂ) (hF : MFlat s₀ F) : MFlat s₀ (fun s ↦ c • F s) :=
  fun p q ↦ by simpa only [Matrix.smul_apply, smul_eq_mul] using (hF p q).mul_left contDiff_const

theorem MFlat.iteratedDeriv {s₀ : ℝ} {F : ℝ → 𝕄} (hF : MFlat s₀ F) (n : ℕ) :
    MFlat s₀ (iteratedDeriv n F) := fun p q ↦ by
  have hFs := hF.contDiff
  have he : (fun s ↦ _root_.iteratedDeriv n F s p q) = _root_.iteratedDeriv n (fun t ↦ F t p q) := by
    funext s; rw [iteratedDeriv_entry hFs]
  rw [he]
  refine ⟨?_, fun j ↦ ?_⟩
  · rw [iteratedDeriv_eq_iterate]; exact (hF p q).1.iterate_deriv n
  · rw [iteratedDeriv_iterate_add_gen]; exact (hF p q).2 _

/-- **Flat overlaps from a flat frame.** If all derivatives of order `≥ 1` of a smooth `A` vanish at `s₀`, then
`O_n = (1/n!)(A^{(n)})† A` is flat at `s₀` for `n ≥ 1`. -/
theorem dnfOverlap_flat {A : ℝ → 𝕄} (hA : ContDiff ℝ ∞ A) {s₀ : ℝ}
    (hflat : ∀ j, 1 ≤ j → iteratedDeriv j A s₀ = 0) {n : ℕ} (hn : 1 ≤ n) : MFlat s₀ (dnfOverlap A n) := by
  have hstar : MFlat s₀ (fun s ↦ (iteratedDeriv n A s)ᴴ) := fun p q ↦ by
    simp only [conjTranspose_apply]
    have hg : ContDiff ℝ ∞ (fun s ↦ iteratedDeriv n A s q p) :=
      dnf_contDiff_iff_entry.mp (dnf_contDiff_iteratedDeriv hA n) q p
    refine ⟨Complex.conjCLE.contDiff.comp hg, fun j ↦ ?_⟩
    have h1 := iteratedDeriv_clm_comp (Complex.conjCLE.toContinuousLinearMap) hg j s₀
    have h2 : iteratedDeriv j (fun s ↦ iteratedDeriv n A s q p) s₀ = 0 := by
      rw [iteratedDeriv_entry (dnf_contDiff_iteratedDeriv hA n), iteratedDeriv_iterate_add_gen,
        hflat _ (by omega)]
      rfl
    change iteratedDeriv j (fun t ↦ Complex.conjCLE.toContinuousLinearMap (iteratedDeriv n A t q p)) s₀ = 0
    rw [h1, h2, map_zero]
  exact (hstar.const_smul _).mul_right hA

/-- **The recursion coefficients are flat where the overlaps are.** Smooth eigenvalues, smooth overlaps,
non-aliasing at every `s`, and `O_n` flat at `s₀` for every `n ≥ 1`: then `Y_n` and `D_n` are flat at `s₀` for
every `n ≥ 1`. -/
theorem dnf_flat {lam : Fin d → ℝ → ℝ} (hlam : ∀ p, ContDiff ℝ ∞ (lam p)) {O : ℕ → ℝ → 𝕄}
    (hO : ∀ n, ContDiff ℝ ∞ (O n))
    (hNA : ∀ s, ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1) {s₀ : ℝ}
    (hOf : ∀ n, 1 ≤ n → MFlat s₀ (O n)) (n : ℕ) (hn : 1 ≤ n) :
    MFlat s₀ (dnfY lam O n) ∧ MFlat s₀ (dnfD lam O n) := by
  have hE := contDiff_dnfE' hlam
  have hs := contDiff_dnf hlam hO hNA
  have hl : ∀ p, ContDiff ℝ ∞ (fun s ↦ Complex.exp (I * (lam p s : ℂ))) := fun p ↦
    Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hlam p)))
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨hYs, hDs⟩ := dnf_succ lam O n
    have hQ : MFlat s₀ fun s ↦ dnfQ lam O (dnfY lam O) (dnfD lam O) (n + 1) s := by
      simp only [dnfQ]
      refine MFlat.sub (MFlat.sum _ fun k hk ↦ ?_) (MFlat.sum _ fun k hk ↦ MFlat.sum _ fun l hl ↦ ?_)
      · have hk' := Finset.mem_range.mp hk
        exact ((hOf _ (by omega)).mul_right hE).mul_right (hs k).1
      · have hk' := Finset.mem_range.mp hk
        have hl' := Finset.mem_range.mp hl
        unfold dnfTerm
        by_cases h : k + l ≤ n + 1
        · simp only [if_pos h]
          rcases Nat.eq_zero_or_pos k with rfl | hk0
          · have hz : ∀ s, iteratedDeriv (n + 1 - 0 - l) (dnfY lam O 0) s = 0 := fun s ↦ by
              rw [dnfY_zero, iteratedDeriv_const, if_neg (by omega)]
            simp only [hz, smul_zero, zero_mul]
            exact mflat_zero s₀
          · exact ((((ih k hk' hk0).1.iteratedDeriv _).const_smul _).mul_right hE).mul_right (hs l).2
        · simp only [if_neg h]; exact mflat_zero s₀
    refine ⟨fun p q ↦ ?_, fun p q ↦ ?_⟩
    · rw [hYs]
      simp only [dnfStepY, Matrix.of_apply]
      by_cases h : p = q
      · simp only [if_pos h]; exact flat_zero s₀
      · simp only [if_neg h, div_eq_mul_inv]
        refine ((hQ p q).mul_left (hl p)).neg.mul_right ((contDiff_const.sub ?_).inv fun s ↦
          sub_ne_zero.mpr (Ne.symm (hNA s p q h)))
        exact Complex.contDiff_exp.comp (contDiff_const.mul
          ((Complex.ofRealCLM.contDiff.comp (hlam p)).sub (Complex.ofRealCLM.contDiff.comp (hlam q))))
    · rw [hDs]
      simp only [dnfStepD, diagonal_apply]
      by_cases h : p = q
      · subst h; simp only [if_true]; exact (hQ p p).mul_left (hl p)
      · simp only [if_neg h]; exact flat_zero s₀

open scoped Matrix.Norms.L2Operator in
/-- **The clock with integrated drift phases for an eigenframe flat at the ends.** Smooth eigenvalues `λ_p`, a
smooth unitary eigenframe `A` all of whose derivatives of order `≥ 1` vanish at `0` and at `1`, and non-aliasing
`e^{i(λ_p−λ_q)} ≠ 1` (`p ≠ q`) at every `s`. Then for all large `N`
`‖V_N A(0) B̃_0 − A(1) B̃_N diag(∏_k e^{−iλ_p(k/N)} · exp(i Im Σ_{m≤K} N^{1−m} ∫₀¹ ℓ_{m,p}))‖ ≤ C N^{−K}`.
The eigenvalues need not be flat. -/
theorem dnf_clock_drift_flat (lam : Fin d → ℝ → ℝ) (hlam : ∀ p, ContDiff ℝ ∞ (lam p)) {A : ℝ → 𝕄} {K : ℕ}
    (hAu : ∀ s, (A s)ᴴ * A s = 1) (hA : ContDiff ℝ ∞ A)
    (hNA : ∀ s, ∀ p q, p ≠ q → Complex.exp (I * ((lam p s : ℂ) - lam q s)) ≠ 1)
    (hA0 : ∀ j, 1 ≤ j → iteratedDeriv j A 0 = 0) (hA1 : ∀ j, 1 ≤ j → iteratedDeriv j A 1 = 0) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ‖stepProd (fun k ↦ A ((k : ℝ) / N) * diagonal (fun p ↦ Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ))) *
            (A ((k : ℝ) / N))ᴴ) N *
          (A 0 * colNormalize (dnfGauge lam A K (1 / N) 0)) -
        A 1 * colNormalize (dnfGauge lam A K (1 / N) 1) *
          diagonal (fun p ↦ (∏ k ∈ Finset.range N, Complex.exp (-I * (lam p ((k : ℝ) / N) : ℂ))) *
            exp (I * ((∑ m ∈ Finset.range (K + 1), ((1 / N : ℝ) : ℂ) ^ m * ((N : ℂ) *
              ∫ x in (0 : ℝ)..1, logCoef (fun l ↦ dnfD lam (dnfOverlap A) l x p p) K m)).im : ℂ)))‖ ≤
        C / (N : ℝ) ^ K := by
  have hO := contDiff_dnfOverlap hA
  refine dnf_clock_drift_of_jets lam hlam hAu hA hNA fun p l hl j _ ↦ ?_
  have hl1 : 1 ≤ l := (Finset.mem_Ico.mp hl).1
  rw [(dnf_flat hlam hO hNA (fun n hn ↦ dnfOverlap_flat hA hA1 hn) l hl1).2 p p |>.2 j,
    (dnf_flat hlam hO hNA (fun n hn ↦ dnfOverlap_flat hA hA0 hn) l hl1).2 p p |>.2 j]

end RoundedClocksExt
