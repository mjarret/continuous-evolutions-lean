/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersQuantIntegral
public import RoundedClocksExt.AllOrdersQuantSeries
public import RoundedClocksExt.AllOrdersInterval

/-!
# Derivative bounds for the Dyson coefficients with dimension-free constants

Fifth brick of the dimension-free constants (FORKS F17). The Dyson coefficients
`U_0 = 1`, `U_{q+1}(τ) = -i ∫_{-1/2}^τ Σ_{m≤q} g_{m+1}(σ) U_{q-m}(σ) dσ` of a family of generators
`g_m(x, σ)` depending smoothly on a parameter `x` inherit derivative bounds in `x` from the
generators: if `‖D^k_x g_m(x, σ)‖ ≤ M(m, k)` for `|σ| ≤ 1/2` then `‖D^k_x U_q(x, τ)‖ ≤ B(q, k)` for
`|τ| ≤ 1/2`, where `B` is the explicit recursion `dysonBound M` (Leibniz over the products,
differentiation under the integral sign, `|τ + 1/2| ≤ 1`). The constants depend only on the
generator bounds, not on the dimension (`norm_iteratedFDeriv_dysonG_param_le`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff Interval
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

/-- The recursive bound for the derivatives of the Dyson coefficients: `B(0, 0) = 1`,
`B(0, k+1) = 0`, `B(q+1, k) = Σ_{m≤q} Σ_{i≤k} C(k,i) M(m+1, i) B(q-m, k-i)`. -/
def dysonBound (M : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | q + 1, k => ∑ m ∈ Finset.range (q + 1), ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * M (m + 1) i * dysonBound M (q - m) (k - i)
termination_by q _ => q
decreasing_by all_goals omega

theorem dysonBound_zero_zero (M : ℕ → ℕ → ℝ) : dysonBound M 0 0 = 1 := by rw [dysonBound]

theorem dysonBound_zero_succ (M : ℕ → ℕ → ℝ) (k : ℕ) : dysonBound M 0 (k + 1) = 0 := by
  rw [dysonBound]

theorem dysonBound_succ (M : ℕ → ℕ → ℝ) (q k : ℕ) :
    dysonBound M (q + 1) k = ∑ m ∈ Finset.range (q + 1), ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * M (m + 1) i * dysonBound M (q - m) (k - i) := by
  rw [dysonBound]

theorem dysonBound_nonneg {M : ℕ → ℕ → ℝ} (hM : ∀ m k, 0 ≤ M m k) : ∀ q k, 0 ≤ dysonBound M q k := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro k
    cases q with
    | zero =>
      cases k with
      | zero => rw [dysonBound_zero_zero]; exact zero_le_one
      | succ k => rw [dysonBound_zero_succ]
    | succ q =>
      rw [dysonBound_succ]
      refine Finset.sum_nonneg fun m hm ↦ Finset.sum_nonneg fun i _ ↦ ?_
      have := ih (q - m) (by have := Finset.mem_range.mp hm; omega) (k - i)
      have := hM (m + 1) i
      positivity

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- Multiplication by `-i` as a real-linear map of norm `≤ 1`. -/
theorem exists_negI_smul_clm : ∃ L : RCLM 𝕄 𝕄, (∀ y, L y = (-I) • y) ∧ ‖L‖ ≤ 1 :=
  ⟨LinearMap.mkContinuous
    { toFun := fun y ↦ (-I) • y
      map_add' := fun y z ↦ smul_add (-I) y z
      map_smul' := fun r y ↦ by simp only [RingHom.id_apply]; exact smul_comm (-I) r y }
    1 (fun y ↦ by
      show ‖(-I) • y‖ ≤ 1 * ‖y‖
      rw [norm_smul, norm_neg, Complex.norm_I, one_mul]), fun y ↦ rfl,
    LinearMap.mkContinuous_norm_le _ zero_le_one _⟩

/-- `t ∈ Ι (-1/2) τ` with `|τ| ≤ 1/2` gives `|t| ≤ 1/2`. -/
theorem mem_Icc_of_mem_uIoc_half {τ t : ℝ} (hτ : τ ∈ Icc (-1 / 2 : ℝ) (1 / 2))
    (ht : t ∈ Ι (-1 / 2 : ℝ) τ) : t ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
  rcases Set.mem_uIoc.mp ht with h | h
  · exact ⟨h.1.le, h.2.trans hτ.2⟩
  · exact ⟨hτ.1.trans h.1.le, h.2.trans (by norm_num)⟩

/-- **Derivative bounds for the Dyson coefficients, dimension-free:** if the generators satisfy
`‖D^k_x g_m(x, σ)‖ ≤ M(m, k)` at `x = p` for `|σ| ≤ 1/2`, then
`‖D^k_x U_q(x, τ)‖ ≤ dysonBound M q k` at `x = p` for `|τ| ≤ 1/2`. -/
theorem norm_iteratedFDeriv_dysonG_param_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : ℕ → E × ℝ → 𝕄} (hg : ∀ m, ContDiff ℝ ∞ (g m)) {M : ℕ → ℕ → ℝ}
    {p : E} (hM0 : ∀ m k, 0 ≤ M m k)
    (hM : ∀ m k, 1 ≤ m → ∀ σ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      ‖iteratedFDeriv ℝ k (fun x ↦ g m (x, σ)) p‖ ≤ M m k) :
    ∀ q k, ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      ‖iteratedFDeriv ℝ k (fun x ↦ dysonG (fun m τ ↦ g m (x, τ)) q τ) p‖ ≤ dysonBound M q k := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro k τ hτ
    cases q with
    | zero =>
      have hfun : (fun x : E ↦ dysonG (fun m τ ↦ g m (x, τ)) 0 τ) = fun _ ↦ (1 : 𝕄) :=
        funext fun x ↦ dysonG_zero _ τ
      rw [hfun]
      cases k with
      | zero =>
        rw [norm_iteratedFDeriv_zero, dysonBound_zero_zero]
        exact norm_one_le'
      | succ k =>
        rw [iteratedFDeriv_succ_const, dysonBound_zero_succ]
        simp
    | succ q =>
      -- the integrand `F(x, σ) = Σ_m g_{m+1}(x, σ) U_{q-m}(x, σ)`
      set F : E × ℝ → 𝕄 := fun r ↦ ∑ m ∈ Finset.range (q + 1),
        g (m + 1) (r.1, r.2) * dysonG (fun m τ ↦ g m (r.1, τ)) (q - m) r.2 with hFdef
      have hF : ContDiff ℝ ∞ F :=
        ContDiff.sum fun m _ ↦ ((hg (m + 1)).comp (contDiff_fst.prodMk contDiff_snd)).mul
          (contDiff_dysonG_param hg (q - m))
      have hfun : (fun x : E ↦ dysonG (fun m τ ↦ g m (x, τ)) (q + 1) τ) =
          fun x ↦ (-I) • ∫ σ in (-1 / 2 : ℝ)..τ, F (x, σ) :=
        funext fun x ↦ dysonG_succ _ q τ
      rw [hfun]
      obtain ⟨L, hL, hLn⟩ := exists_negI_smul_clm (d := d)
      have hcomp : (fun x : E ↦ (-I) • ∫ σ in (-1 / 2 : ℝ)..τ, F (x, σ)) =
          L ∘ fun x ↦ ∫ σ in (-1 / 2 : ℝ)..τ, F (x, σ) :=
        funext fun x ↦ (hL _).symm
      rw [hcomp]
      have hint : ContDiff ℝ ∞ (fun x : E ↦ ∫ σ in (-1 / 2 : ℝ)..τ, F (x, σ)) :=
        contDiff_parametric_integral hF (-1 / 2) τ
      refine (L.norm_iteratedFDeriv_comp_left hint.contDiffAt (n := k) (natCast_le_infty k)).trans ?_
      -- the bound on the integrand's derivatives at `p`
      set C : ℝ := ∑ m ∈ Finset.range (q + 1), ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * M (m + 1) i * dysonBound M (q - m) (k - i) with hCdef
      have hC0 : 0 ≤ C := by
        rw [hCdef]
        refine Finset.sum_nonneg fun m hm ↦ Finset.sum_nonneg fun i _ ↦ ?_
        have := dysonBound_nonneg hM0 (q - m) (k - i)
        have := hM0 (m + 1) i
        positivity
      have hbound : ∀ t ∈ Ι (-1 / 2 : ℝ) τ, ‖iteratedFDeriv ℝ k (fun x ↦ F (x, t)) p‖ ≤ C := by
        intro t ht
        have ht' : t ∈ Icc (-1 / 2 : ℝ) (1 / 2) := mem_Icc_of_mem_uIoc_half hτ ht
        have hsm : ∀ m ∈ Finset.range (q + 1), ContDiff ℝ k
            (fun x : E ↦ g (m + 1) (x, t) * dysonG (fun m τ ↦ g m (x, τ)) (q - m) t) := fun m _ ↦
          (((hg (m + 1)).comp (contDiff_id.prodMk contDiff_const)).mul
            ((contDiff_dysonG_param hg (q - m)).comp (contDiff_id.prodMk contDiff_const))).of_le
            (natCast_le_infty k)
        have hsum := congrFun (iteratedFDeriv_sum (𝕜 := ℝ) (u := Finset.range (q + 1)) (i := k)
          (f := fun m (x : E) ↦ g (m + 1) (x, t) * dysonG (fun m τ ↦ g m (x, τ)) (q - m) t) hsm) p
        rw [Finset.sum_apply] at hsum
        show ‖iteratedFDeriv ℝ k (fun x : E ↦ ∑ m ∈ Finset.range (q + 1),
          g (m + 1) (x, t) * dysonG (fun m τ ↦ g m (x, τ)) (q - m) t) p‖ ≤ C
        rw [hsum, hCdef]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
        have hmq : q - m < q + 1 := by have := Finset.mem_range.mp hm; omega
        refine (norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (f := fun x : E ↦ g (m + 1) (x, t))
          (g := fun x : E ↦ dysonG (fun m τ ↦ g m (x, τ)) (q - m) t)
          ((hg (m + 1)).comp (contDiff_id.prodMk contDiff_const))
          ((contDiff_dysonG_param hg (q - m)).comp (contDiff_id.prodMk contDiff_const)) p
          (n := k) (natCast_le_infty k)).trans ?_
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have h1 := hM (m + 1) i (by omega) t ht'
        have h2 := ih (q - m) hmq (k - i) t ht'
        have h3 := dysonBound_nonneg hM0 (q - m) (k - i)
        have h4 := hM0 (m + 1) i
        gcongr
      have hpar := norm_iteratedFDeriv_parametric_integral_le hF (a := -1 / 2) (b := τ) k p hbound
      calc ‖L‖ * ‖iteratedFDeriv ℝ k (fun x ↦ ∫ σ in (-1 / 2 : ℝ)..τ, F (x, σ)) p‖
          ≤ 1 * (C * |τ - (-1 / 2)|) := by gcongr
        _ ≤ 1 * (C * 1) := by
            gcongr
            rw [abs_le]
            constructor <;> linarith [hτ.1, hτ.2]
        _ = dysonBound M (q + 1) k := by rw [dysonBound_succ, hCdef]; ring

end RoundedClocksExt
