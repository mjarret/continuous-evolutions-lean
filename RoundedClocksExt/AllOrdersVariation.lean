/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersOscComponents

/-!
# The variation of a `C¹` function is the integral of `|g'|` (Lemma `osc`'s `Var(1/f)`, VERIFY-27 (9) gap 2)

The proof of Lemma `osc` uses `∫_l^r |f'|/f² = Var_{[l,r]}(1/f)`. Mathlib has no formula for `eVariationOn` by an
integral; here:

* `eVariationOn_le_integral`: `Var_{[l,r]} g ≤ ∫_l^r |g'|` (fundamental theorem of calculus on every partition);
* `integral_le_eVariationOn`: `∫_l^r |g'| ≤ Var_{[l,r]} g` for continuous `g'` (uniform continuity: on a short piece
  `I`, `∫_I |g'| ≤ |∫_I g'| + 2ε|I|`);
* `eVariationOn_eq_integral`: equality;
* `variation_inv_eq_integral`: `Var_{[l,r]}(1/f) = ∫_l^r |f'|/f²` when `f ≠ 0` on `[l, r]` and `f'` is continuous;
* `oscTerm_components_var`: the `(p, q)` term of Lemma `osc` from the components, with `Var(1/f)` exactly as displayed;
* `thm_res_var`: Theorem `res` from a cut, as displayed, with `Var(1/(λ̃_p − λ̃_q))` over the components.
-/

@[expose] public section

open scoped BigOperators Topology ENNReal Matrix.Norms.L2Operator
open Complex Set Real MeasureTheory Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

theorem eVariationOn_le_integral {g g' : ℝ → ℝ} {l r : ℝ}
    (hg : ∀ x ∈ Icc l r, HasDerivAt g (g' x) x) (hg'c : ContinuousOn g' (Icc l r)) :
    eVariationOn g (Icc l r) ≤ ENNReal.ofReal (∫ x in l..r, |g' x|) := by
  refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
  dsimp only
  have hsub : ∀ a ∈ Icc l r, ∀ b ∈ Icc l r, uIcc a b ⊆ Icc l r := fun a ha b hb ↦
    uIcc_subset_Icc ha hb
  have hint : ∀ a ∈ Icc l r, ∀ b ∈ Icc l r, IntervalIntegrable g' volume a b := fun a ha b hb ↦
    (hg'c.mono (hsub a ha b hb)).intervalIntegrable
  have hinta : ∀ a ∈ Icc l r, ∀ b ∈ Icc l r, IntervalIntegrable (fun x ↦ |g' x|) volume a b := fun a ha b hb ↦
    (hg'c.abs.mono (hsub a ha b hb)).intervalIntegrable
  have hterm : ∀ i, |g (u (i + 1)) - g (u i)| ≤ ∫ x in u i..u (i + 1), |g' x| := by
    intro i
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ hg x (hsub _ (hus i) _ (hus (i + 1)) hx))
      (hint _ (hus i) _ (hus (i + 1)))]
    exact intervalIntegral.abs_integral_le_integral_abs (hu (Nat.le_succ i))
  calc ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i))
      = ∑ i ∈ Finset.range n, ENNReal.ofReal |g (u (i + 1)) - g (u i)| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [edist_dist, Real.dist_eq]
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, |g (u (i + 1)) - g (u i)|) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ abs_nonneg _).symm
    _ ≤ ENNReal.ofReal (∫ x in l..r, |g' x|) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc ∑ i ∈ Finset.range n, |g (u (i + 1)) - g (u i)|
            ≤ ∑ i ∈ Finset.range n, ∫ x in u i..u (i + 1), |g' x| := Finset.sum_le_sum fun i _ ↦ hterm i
          _ = ∫ x in u 0..u n, |g' x| :=
              intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦ hinta _ (hus k) _ (hus (k + 1))
          _ ≤ ∫ x in l..r, |g' x| := by
              refine intervalIntegral.integral_mono_interval (hus 0).1 (hu (Nat.zero_le n)) (hus n).2
                (Filter.Eventually.of_forall fun x ↦ abs_nonneg _) ?_
              exact hinta _ ⟨le_rfl, ((hus 0).1.trans (hus 0).2)⟩ _ ⟨((hus 0).1.trans (hus 0).2), le_rfl⟩

/-- On a short piece where `g'` varies by less than `ε`, `∫|g'| ≤ |∫ g'| + 2ε|I|`. -/
theorem integral_abs_le_abs_integral {h : ℝ → ℝ} {a b ε : ℝ} (hab : a ≤ b) (hc : ContinuousOn h (Icc a b))
    (hosc : ∀ x ∈ Icc a b, |h x - h a| ≤ ε) :
    ∫ x in a..b, |h x| ≤ |∫ x in a..b, h x| + 2 * ε * (b - a) := by
  have hi : IntervalIntegrable h volume a b := hc.intervalIntegrable_of_Icc hab
  have hia : IntervalIntegrable (fun x ↦ |h x|) volume a b := hc.abs.intervalIntegrable_of_Icc hab
  have h1 : ∫ x in a..b, |h x| ≤ ∫ x in a..b, (|h a| + ε) :=
    intervalIntegral.integral_mono_on hab hia intervalIntegrable_const fun x hx ↦ by
      have := hosc x hx
      have := abs_sub_abs_le_abs_sub (h x) (h a)
      linarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  have h2 : |(∫ x in a..b, h x) - (b - a) * h a| ≤ ε * (b - a) := by
    have e : (∫ x in a..b, h x) - (b - a) * h a = ∫ x in a..b, (h x - h a) := by
      rw [intervalIntegral.integral_sub hi intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
    rw [e, ← Real.norm_eq_abs]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := ε)
      (f := fun x ↦ h x - h a) fun x hx ↦ by
        rw [uIoc_of_le hab] at hx
        rw [Real.norm_eq_abs]; exact hosc x (Ioc_subset_Icc_self hx)
    rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at this
  have h3 : (b - a) * |h a| ≤ |∫ x in a..b, h x| + ε * (b - a) := by
    have := abs_sub_abs_le_abs_sub ((b - a) * h a) (∫ x in a..b, h x)
    rw [abs_sub_comm] at this
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hab)] at this
    linarith
  nlinarith [h1, h3]

theorem integral_le_eVariationOn {g g' : ℝ → ℝ} {l r : ℝ} (hlr : l ≤ r)
    (hg : ∀ x ∈ Icc l r, HasDerivAt g (g' x) x) (hg'c : ContinuousOn g' (Icc l r)) :
    ∫ x in l..r, |g' x| ≤ (eVariationOn g (Icc l r)).toReal := by
  have hfin : eVariationOn g (Icc l r) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eVariationOn_le_integral hg hg'c)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set ε0 := ε / (2 * (r - l) + 1) with hε0
  have hε0p : 0 < ε0 := div_pos hε (by linarith)
  have hε0b : 2 * ε0 * (r - l) ≤ ε := by
    rw [hε0]
    rw [show 2 * (ε / (2 * (r - l) + 1)) * (r - l) = ε * (2 * (r - l) / (2 * (r - l) + 1)) by ring]
    exact mul_le_of_le_one_right hε.le ((div_le_one (by linarith)).mpr (by linarith))
  obtain ⟨η, hη, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg'c) ε0 hε0p
  obtain ⟨n, hn⟩ := exists_nat_gt ((r - l) / η)
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hn; linarith [div_nonneg (sub_nonneg.mpr hlr) hη.le]
    · exact h
  have hnR : (0:ℝ) < n := by exact_mod_cast hn0
  set step := (r - l) / n with hstep
  have hstep0 : 0 ≤ step := div_nonneg (sub_nonneg.mpr hlr) hnR.le
  have hstepη : step < η := by
    rw [hstep, div_lt_iff₀ hnR]
    rw [div_lt_iff₀ hη] at hn
    linarith
  set u : ℕ → ℝ := fun i ↦ l + ((min i n : ℕ) : ℝ) * step with hu
  have humono : Monotone u := fun i j hij ↦ by
    simp only [hu]
    have : ((min i n : ℕ) : ℝ) ≤ ((min j n : ℕ) : ℝ) := by exact_mod_cast min_le_min_right n hij
    nlinarith
  have humem : ∀ i, u i ∈ Icc l r := by
    intro i
    simp only [hu]
    have h1 : ((min i n : ℕ) : ℝ) ≤ n := by exact_mod_cast min_le_right i n
    have h2 : (n : ℝ) * step = r - l := by rw [hstep]; field_simp
    constructor
    · nlinarith [Nat.cast_nonneg (α := ℝ) (min i n)]
    · nlinarith
  have hu0 : u 0 = l := by simp [hu]
  have hun : u n = r := by
    simp only [hu, min_self]
    rw [hstep]; field_simp; ring
  have husucc : ∀ i < n, u (i + 1) = u i + step := by
    intro i hi
    simp only [hu, min_eq_left (show i + 1 ≤ n by omega), min_eq_left hi.le]
    push_cast; ring
  have hsub : ∀ a ∈ Icc l r, ∀ b ∈ Icc l r, uIcc a b ⊆ Icc l r := fun a ha b hb ↦ uIcc_subset_Icc ha hb
  -- each piece
  have hpiece : ∀ i < n, ∫ x in u i..u (i + 1), |g' x| ≤ |g (u (i + 1)) - g (u i)| + 2 * ε0 * step := by
    intro i hi
    have hle : u i ≤ u (i + 1) := humono (Nat.le_succ i)
    have hIsub : Icc (u i) (u (i + 1)) ⊆ Icc l r := by
      have := hsub _ (humem i) _ (humem (i + 1)); rwa [uIcc_of_le hle] at this
    have hb := integral_abs_le_abs_integral hle (hg'c.mono hIsub) fun x hx ↦ by
      have hd : dist x (u i) < η := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
        have := husucc i hi
        linarith [hx.2]
      have := hunif x (hIsub hx) (u i) (hIsub ⟨le_rfl, hle⟩) hd
      rw [Real.dist_eq] at this
      exact this.le
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ hg x (hsub _ (humem i) _ (humem (i + 1)) hx))
      ((hg'c.mono (hsub _ (humem i) _ (humem (i + 1)))).intervalIntegrable), husucc i hi] at hb
    rw [husucc i hi]
    linarith
  have hsum : ∫ x in l..r, |g' x| ≤ ∑ i ∈ Finset.range n, |g (u (i + 1)) - g (u i)| + 2 * ε0 * (r - l) := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (f := fun x ↦ |g' x|) (μ := volume) (a := u) (n := n)
      fun k _ ↦ (hg'c.abs.mono (hsub _ (humem k) _ (humem (k + 1)))).intervalIntegrable
    rw [hu0, hun] at hadj
    rw [← hadj]
    calc ∑ k ∈ Finset.range n, ∫ x in u k..u (k + 1), |g' x|
        ≤ ∑ k ∈ Finset.range n, (|g (u (k + 1)) - g (u k)| + 2 * ε0 * step) :=
          Finset.sum_le_sum fun k hk ↦ hpiece k (Finset.mem_range.mp hk)
      _ = ∑ i ∈ Finset.range n, |g (u (i + 1)) - g (u i)| + 2 * ε0 * (r - l) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hstep]
          field_simp
  have hvar : ∑ i ∈ Finset.range n, |g (u (i + 1)) - g (u i)| ≤ (eVariationOn g (Icc l r)).toReal := by
    have h := eVariationOn.sum_le g n humono humem
    have e : ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) =
        ENNReal.ofReal (∑ i ∈ Finset.range n, |g (u (i + 1)) - g (u i)|) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ abs_nonneg _]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [edist_dist, Real.dist_eq]
    rw [e] at h
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp h
  linarith

/-- **`Var_{[l,r]} g = ∫_l^r |g'|`** for `g ∈ C¹[l, r]`. -/
theorem eVariationOn_eq_integral {g g' : ℝ → ℝ} {l r : ℝ} (hlr : l ≤ r)
    (hg : ∀ x ∈ Icc l r, HasDerivAt g (g' x) x) (hg'c : ContinuousOn g' (Icc l r)) :
    eVariationOn g (Icc l r) = ENNReal.ofReal (∫ x in l..r, |g' x|) := by
  refine le_antisymm (eVariationOn_le_integral hg hg'c) ?_
  have hfin : eVariationOn g (Icc l r) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eVariationOn_le_integral hg hg'c)
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal (integral_le_eVariationOn hlr hg hg'c)

/-- **Lemma `osc`'s identity `∫_l^r |f'|/f² = Var_{[l,r]}(1/f)`** for `f ≠ 0` on `[l, r]`, `f'` continuous. -/
theorem variation_inv_eq_integral {f f' : ℝ → ℝ} {l r : ℝ} (hlr : l ≤ r)
    (hf : ∀ x ∈ Icc l r, HasDerivAt f (f' x) x) (hf'c : ContinuousOn f' (Icc l r)) (hf0 : ∀ x ∈ Icc l r, f x ≠ 0) :
    ∫ x in l..r, |f' x| / f x ^ 2 = (eVariationOn (fun x ↦ (f x)⁻¹) (Icc l r)).toReal := by
  have hfc : ContinuousOn f (Icc l r) := fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  have hg : ∀ x ∈ Icc l r, HasDerivAt (fun x ↦ (f x)⁻¹) (-(f' x) / f x ^ 2) x := fun x hx ↦
    (hf x hx).inv (hf0 x hx)
  have hg'c : ContinuousOn (fun x ↦ -(f' x) / f x ^ 2) (Icc l r) :=
    hf'c.neg.div (hfc.pow 2) fun x hx ↦ pow_ne_zero 2 (hf0 x hx)
  rw [eVariationOn_eq_integral hlr hg hg'c, ENNReal.toReal_ofReal
    (intervalIntegral.integral_nonneg hlr fun x _ ↦ abs_nonneg _)]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [abs_div, abs_neg, abs_pow, sq_abs]

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **The `(p, q)` term of Lemma `osc` from the components, as displayed in resonance.tex**:
`≤ ∫_{|f|<δ}|α| + (2N‖α‖_∞ + ‖α'‖_{L¹} + ‖α‖_∞‖Y‖_{L¹})/(Tδ) + ‖α‖_∞/T · Var_{[0,1]∖{|f|<δ}}(1/f)`, the variation
summed over the components `[l_k, r_k]`, for `f = λ_p − λ_q` with continuous `f'`. -/
theorem oscTerm_components_var {P P' P'' : Fin d → ℝ → 𝕄} {A : ℝ → 𝕄} {Aα : Fin d → Fin d → ℝ} {T δ : ℝ}
    {lam lam' Λ : ℝ → Fin d → ℝ} {p q : Fin d} {N : ℕ} {l r : ℕ → ℝ}
    (h : SublevelComponents (fun s ↦ lam s p - lam s q) δ N l r) (hδ : 0 < δ)
    (hαc : ContinuousOn (fun s ↦ ‖(star (A s) * katoGen P P' s * A s : 𝕄) p q‖) (Icc 0 1))
    (hf : ∀ s, HasDerivAt (fun s ↦ lam s p - lam s q) (lam' s p - lam' s q) s)
    (hf'c : ContinuousOn (fun s ↦ lam' s p - lam' s q) (Icc 0 1)) :
    oscTerm P P' P'' A Aα δ (2 * N + 1) (compX N l r) (compGood N) T lam lam' Λ p q ≤
      (∫ s in {s | s ∈ Icc (0:ℝ) 1 ∧ |lam s p - lam s q| < δ}, ‖(star (A s) * katoGen P P' s * A s : 𝕄) p q‖) +
      (2 * N * Aα p q +
          (∫ s in (0:ℝ)..1, ‖(star (A s) * (∑ r, (P'' r s * P r s + P' r s * P' r s)) * A s : 𝕄) p q‖) +
          Aα p q * ∫ s in (0:ℝ)..1,
            ‖phaseDiag T (Λ s) * (star (A s) * katoGen P P' s * A s) * phaseDiag T (fun p ↦ -Λ s p)‖) /
          (T * δ) +
      Aα p q / T * ∑ k ∈ Finset.range N,
        (eVariationOn (fun s ↦ (lam s p - lam s q)⁻¹) (Icc (l k) (r k))).toReal := by
  have hb := oscTerm_components (Λ := Λ) (P'' := P'') (lam' := lam') (T := T) (Aα := Aα) h hαc
  obtain ⟨hl0, hr1, hlr, -, hin, -⟩ := h
  have e : ∑ k ∈ Finset.range N, ∫ s in l k..r k, |lam' s p - lam' s q| / (lam s p - lam s q) ^ 2 =
      ∑ k ∈ Finset.range N, (eVariationOn (fun s ↦ (lam s p - lam s q)⁻¹) (Icc (l k) (r k))).toReal := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hsub : Icc (l k) (r k) ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc (hl0 k hk) (hr1 k hk)
    exact variation_inv_eq_integral (f := fun s ↦ lam s p - lam s q) (hlr k hk) (fun x _ ↦ hf x)
      (hf'c.mono hsub) fun x hx ↦ by
        have := hin k hk x hx
        intro h0
        rw [h0, abs_zero] at this
        linarith
  rw [e] at hb
  exact hb


/-- **Theorem `res` of resonance.tex from a cut, as displayed, with `Var(1/(λ̃_p − λ̃_q))`.** As `thm_res_components`,
with the last term of each aliased pair the variation of `1/(λ̃_p − λ̃_q)` over the components of
`[0, 1] \ {|λ̃_p − λ̃_q| < δ_pq}` (`variation_inv_eq_integral`). -/
theorem thm_res_var [NeZero d] {H : ℝ → 𝕄} (hsm : ContDiffOn ℝ 2 H (Icc 0 1))
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hsimple : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ p q, p ≠ q →
      (hH s hs).eigenvalues p ≠ (hH s hs).eigenvalues q)
    (a : ℝ → ℝ) (ha : ContinuousOn a (Icc (0 : ℝ) 1)) {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hcut : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ spectrum ℂ (evol (H s) 1),
      ∃ θ ∈ Icc (a s) (a s + w), z = Complex.exp (-I * (θ : ℂ)))
    {Γ : ℝ} (hΓ : 0 < Γ)
    (hgap : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ p q, p ≠ q → Γ ≤ |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q|) :
    ∃ (W : 𝕄) (P P' P'' : Fin d → ℝ → 𝕄) (lam lam' : ℝ → Fin d → ℝ) (n : Fin d → ℤ) (L : ℝ) (Fd : ℝ → 𝕄)
      (Ff : ℝ → 𝕄) (hFf : ∀ s ∈ Icc (0 : ℝ) 1, (Ff s).IsHermitian),
      star W * W = 1 ∧ W * star W = 1 ∧
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ p, W * P p s * star W = eigProj (hH s hs) p ∧
        lam s p = (hH s hs).eigenvalues p) ∧
      (∀ p s, HasDerivAt (P p) (P' p s) s) ∧ (∀ p s, HasDerivAt (P' p) (P'' p s) s) ∧
      (∀ p s, HasDerivAt (fun s ↦ lam s p) (lam' s p) s) ∧
      (∀ p, Continuous (fun s ↦ lam' s p)) ∧
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1) i, (hFf s hs).eigenvalues i ∈ Icc (a s) (a s + w)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, evol (Ff s) 1 = evol (H s) 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, Ff s = W * (∑ p, ((lam s p - 2 * π * n p : ℝ) : ℂ) • P p s) * star W) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s ↦ ∑ p, ((lam s p - 2 * π * n p : ℝ) : ℂ) • P p s) (Fd s)
        (Icc 0 1) s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖Fd t - Fd s‖ ≤ L * |t - s|) ∧
      ∃ A : ℝ → 𝕄, A 0 = 1 ∧ (∀ s ∈ Icc (0:ℝ) 1, HasDerivAt A (katoGen P P' s * A s) s) ∧
        (∀ s, star (katoGen P P' s) = -katoGen P P' s) ∧ (∀ s ∈ Icc (0:ℝ) 1, star (A s) * A s = 1) ∧
        (∀ s ∈ Icc (0:ℝ) 1, ∀ p, P p s * A s = A s * single p p 1) ∧
        ContinuousOn (fun s ↦ (star (A s) * katoGen P P' s * A s : 𝕄)) (Icc 0 1) ∧
        ∀ Aα : Fin d → Fin d → ℝ,
          (∀ p q, ∀ s ∈ Icc (0:ℝ) 1, ‖(star (A s) * katoGen P P' s * A s : 𝕄) p q‖ ≤ Aα p q) →
          ∀ T : ℕ, ∀ (δ : Fin d → Fin d → ℝ) (Nc : Fin d → Fin d → ℕ) (l r : Fin d → Fin d → ℕ → ℝ),
          (∀ p q, p ≠ q → n p ≠ n q → 0 < δ p q ∧
            SublevelComponents (fun s ↦ (lam s p - 2 * π * n p) - (lam s q - 2 * π * n q)) (δ p q) (Nc p q)
              (l p q) (r p q)) →
          ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ H (t / (T + 1 : ℕ))) U 0 (T + 1 : ℕ) →
            ‖evol (H 1) (1 / 2) * (unitProduct H (T + 1)).1 * evol (H 0) (-(1 / 2)) - U ((T + 1 : ℕ) : ℝ)‖ ≤
              (hamiltonianEnergy w L (fun s ↦ ∑ p, ((lam s p - 2 * π * n p : ℝ) : ℂ) • P p s) +
                (∑ p, ∑ q, if p = q then 0 else gapConst P P' P'' A Aα Γ lam lam' p q) +
                (∑ p, ∑ q, if p = q ∨ n p ≠ n q then 0 else
                  gapConst P P' P'' A Aα Γ (fun s p ↦ lam s p - 2 * π * n p) lam' p q)) / (T + 1 : ℕ) +
              ∑ p, ∑ q, if p = q ∨ n p = n q then 0 else
                ((∫ s in {s | s ∈ Icc (0:ℝ) 1 ∧ |(lam s p - 2 * π * n p) - (lam s q - 2 * π * n q)| < δ p q},
                    ‖(star (A s) * katoGen P P' s * A s : 𝕄) p q‖) +
                  (2 * Nc p q * Aα p q +
                      (∫ s in (0:ℝ)..1,
                        ‖(star (A s) * (∑ r, (P'' r s * P r s + P' r s * P' r s)) * A s : 𝕄) p q‖) +
                      Aα p q * ∫ s in (0:ℝ)..1, ‖katoGen P P' s‖) / ((T + 1 : ℕ) * δ p q) +
                  Aα p q / (T + 1 : ℕ) * ∑ k ∈ Finset.range (Nc p q),
                    (eVariationOn (fun s ↦ ((lam s p - 2 * π * n p) - (lam s q - 2 * π * n q))⁻¹)
                      (Icc (l p q k) (r p q k))).toReal) := by
  obtain ⟨W, P, P', P'', lam, lam', n, L, Fd, Ff, hFf, hWW, hWW', hid, hP', hP'', hlam, hlam'c, hFw, hFe, hFfW, hd, hlip,
    A, hA0, hAd, hsk, hAu, hPA, hαC, hmain⟩ :=
    thm_res_components hsm hH hsimple a ha hw0 hw hcut hΓ hgap
  refine ⟨W, P, P', P'', lam, lam', n, L, Fd, Ff, hFf, hWW, hWW', hid, hP', hP'', hlam, hlam'c, hFw, hFe, hFfW, hd,
    hlip, A, hA0, hAd, hsk, hAu, hPA, hαC, fun Aα hAα T ↦ ?_⟩
  have hfin := hmain Aα hAα T
  intro δ Nc l r hc U hU
  have hvar : ∀ p q, p ≠ q → n p ≠ n q →
      ∑ k ∈ Finset.range (Nc p q), ∫ s in l p q k..r p q k,
        |lam' s p - lam' s q| / ((lam s p - 2 * π * n p) - (lam s q - 2 * π * n q)) ^ 2 =
      ∑ k ∈ Finset.range (Nc p q),
        (eVariationOn (fun s ↦ ((lam s p - 2 * π * n p) - (lam s q - 2 * π * n q))⁻¹)
          (Icc (l p q k) (r p q k))).toReal := by
    intro p q hpq hn
    obtain ⟨hδ, hl0, hr1, hlr, -, hin, -⟩ := hc p q hpq hn
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    exact variation_inv_eq_integral (f := fun s ↦ (lam s p - 2 * π * n p) - (lam s q - 2 * π * n q))
      (f' := fun s ↦ lam' s p - lam' s q) (hlr k hk)
      (fun x _ ↦ by simpa using ((hlam p x).sub_const (2 * π * n p)).sub ((hlam q x).sub_const (2 * π * n q)))
      ((hlam'c p).sub (hlam'c q)).continuousOn fun x hx ↦ by
        have := hin k hk x hx
        intro h0
        simp only at h0 this
        rw [h0, abs_zero] at this
        linarith
  refine (hfin δ Nc l r hc U hU).trans (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  split_ifs with h
  · rfl
  · push_neg at h
    rw [hvar p q h.1 h.2]


/-- **Kato's transport is unique**: two solutions of `A' = 𝒜A`, `A(0) = 1` on `[0, 1]` with `𝒜` skew-Hermitian agree
there (`(A^†B)' = A^†(𝒜^† + 𝒜)B = 0`). So the frame `A` of `thm_res`, `thm_res_cut`, `thm_res_aliased`,
`thm_res_components`, `thm_res_var` (chosen there before `Aα` and `T`, with `A' = 𝒜A`, `A(0) = 1`, `𝒜^† = −𝒜`) is the
unique such frame. -/
theorem kato_transport_unique {𝒜 A B : ℝ → 𝕄} (hsk : ∀ s, star (𝒜 s) = -𝒜 s)
    (hA : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt A (𝒜 s * A s) s) (hB : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt B (𝒜 s * B s) s)
    (hA0 : A 0 = 1) (hB0 : B 0 = 1) (hAu : ∀ s ∈ Icc (0:ℝ) 1, star (A s) * A s = 1) :
    ∀ s ∈ Icc (0:ℝ) 1, B s = A s := by
  have hG : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun s ↦ star (A s) * B s) 0 s := by
    intro s hs
    have hAs : HasDerivAt (fun s ↦ star (A s)) (star (𝒜 s * A s)) s :=
      ((starL' ℝ : 𝕄 ≃L[ℝ] 𝕄) : 𝕄 →L[ℝ] 𝕄).hasFDerivAt.comp_hasDerivAt s (hA s hs)
    have h := hAs.mul (hB s hs)
    convert h using 1
    rw [StarMul.star_mul, hsk s]
    simp only [mul_neg, neg_mul, mul_assoc]
    abel
  intro s hs
  have hsub : uIcc 0 s ⊆ Icc (0:ℝ) 1 := by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc le_rfl hs.2
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ star (A s) * B s) (f' := fun _ ↦ 0)
    (fun x hx ↦ hG x (hsub hx)) intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, hA0, hB0, star_one, mul_one] at e
  have hG1 : star (A s) * B s = 1 := by rw [eq_comm, sub_eq_zero] at e; exact e
  have hu' : A s * star (A s) = 1 := mul_eq_one_comm.mp (hAu s hs)
  calc B s = A s * star (A s) * B s := by rw [hu', one_mul]
    _ = A s := by rw [mul_assoc, hG1, mul_one]

end RoundedClocksExt
