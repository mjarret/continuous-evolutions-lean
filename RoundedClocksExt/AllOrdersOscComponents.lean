/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersResAliased

/-!
# Lemma `osc` from the components of the complement of the sublevel set (VERIFY-27 (9) gap 2)

Lemma `osc` of resonance.tex: "assume that `[0, 1] \ {|f| < δ}` has finitely many components, `N` of them". Here the
components are the closed intervals `[l_k, r_k]`, `k < N`, listed in order (`SublevelComponents`): they lie in
`{|f| ≥ δ}` and cover `[0, 1] ∩ {|f| ≥ δ}`. From them:

* `compX`, `compGood`: the partition `0 ≤ l₀ ≤ r₀ < l₁ ≤ ⋯ ≤ r_{N−1} ≤ 1` of `lem_osc`, whose good pieces are the
  components (`compGood_card`: exactly `N` of them) and whose bad pieces lie in the sublevel set
  (`compX_bad_subset`);
* `sum_bad_le_sublevel`: the bad-piece integrals are at most the integral over the sublevel set
  `{s ∈ [0, 1] : |f(s)| < δ}`;
* `sum_good_eq`: the good-piece sums are sums over the components;
* `oscTerm_components`: the `(p, q)` term of Lemma `osc` is at most
  `∫_{|f|<δ} |α| + (2N‖α‖_∞ + ‖α'‖_{L¹} + ‖α‖_∞‖Y‖_{L¹})/(Tδ) + ‖α‖_∞/T · Σ_k ∫_{l_k}^{r_k} |f'|/f²`, the right side of
  Lemma `osc` as displayed (the last sum is `Var(1/f)` over the components, written as the integral of `|(1/f)'|`);
* `thm_res_components`: Theorem `res` from a cut in the displayed form, the aliased pairs' partitions built from the
  components of their sublevel sets.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real Matrix MeasureTheory
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `[0, 1] \ {|f| < δ}` has exactly the `N` components `[l_k, r_k]`, listed in increasing order. -/
def SublevelComponents (f : ℝ → ℝ) (δ : ℝ) (N : ℕ) (l r : ℕ → ℝ) : Prop :=
  (∀ k < N, 0 ≤ l k) ∧ (∀ k < N, r k ≤ 1) ∧ (∀ k < N, l k ≤ r k) ∧ (∀ j k, j < k → k < N → r j < l k) ∧
    (∀ k < N, ∀ s ∈ Icc (l k) (r k), δ ≤ |f s|) ∧
    ∀ s ∈ Icc (0:ℝ) 1, δ ≤ |f s| → ∃ k < N, s ∈ Icc (l k) (r k)

/-- The partition `0, l₀, r₀, l₁, r₁, …, r_{N−1}, 1`. -/
def compX (N : ℕ) (l r : ℕ → ℝ) : ℕ → ℝ := fun i ↦
  if i = 0 then 0 else if 2 * N + 1 ≤ i then 1 else if i % 2 = 1 then l (i / 2) else r (i / 2 - 1)

/-- The good pieces `[l_k, r_k]` have the odd indices `2k + 1`. -/
def compGood (N : ℕ) : Finset ℕ := (Finset.range N).image (fun k ↦ 2 * k + 1)

theorem compX_zero (N : ℕ) (l r : ℕ → ℝ) : compX N l r 0 = 0 := by simp [compX]

theorem compX_last (N : ℕ) (l r : ℕ → ℝ) {i : ℕ} (hi : 2 * N + 1 ≤ i) : compX N l r i = 1 := by
  simp only [compX]
  rw [if_neg (by omega), if_pos hi]

theorem compX_odd (N : ℕ) (l r : ℕ → ℝ) {k : ℕ} (hk : k < N) : compX N l r (2 * k + 1) = l k := by
  simp only [compX]
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  congr 1; omega

theorem compX_even (N : ℕ) (l r : ℕ → ℝ) {k : ℕ} (hk : k < N) : compX N l r (2 * k + 2) = r k := by
  simp only [compX]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  congr 1; omega

theorem compGood_card (N : ℕ) : (compGood N).card = N := by
  rw [compGood, Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]

theorem mem_compGood {N i : ℕ} : i ∈ compGood N ↔ ∃ k < N, i = 2 * k + 1 := by
  simp only [compGood, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩

section
variable {f : ℝ → ℝ} {δ : ℝ} {N : ℕ} {l r : ℕ → ℝ}

theorem compX_mem (h : SublevelComponents f δ N l r) (i : ℕ) : compX N l r i ∈ Icc (0:ℝ) 1 := by
  obtain ⟨hl0, hr1, hlr, -, -, -⟩ := h
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [compX_zero]; exact ⟨le_rfl, zero_le_one⟩
  by_cases hi : 2 * N + 1 ≤ i
  · rw [compX_last N l r hi]; exact ⟨zero_le_one, le_rfl⟩
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [show 2 * (k' + 1) = 2 * k' + 2 by ring, compX_even N l r (by omega)]
    exact ⟨(hl0 k' (by omega)).trans (hlr k' (by omega)), hr1 k' (by omega)⟩
  · rw [compX_odd N l r (by omega)]
    exact ⟨hl0 k (by omega), (hlr k (by omega)).trans (hr1 k (by omega))⟩

theorem compX_mono (h : SublevelComponents f δ N l r) : Monotone (compX N l r) := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  have hmem := compX_mem h
  obtain ⟨hl0, hr1, hlr, hsort, -, -⟩ := h
  by_cases hi : 2 * N + 1 ≤ i + 1
  · rw [compX_last N l r hi]; exact (hmem i).2
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [compX_zero]; exact (hmem _).1
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [show 2 * (k' + 1) = 2 * k' + 2 by ring, compX_even N l r (by omega),
      show 2 * k' + 2 + 1 = 2 * (k' + 1) + 1 by ring, compX_odd N l r (by omega)]
    exact (hsort k' (k' + 1) (by omega) (by omega)).le
  · rw [compX_odd N l r (by omega), show 2 * k + 1 + 1 = 2 * k + 2 by ring, compX_even N l r (by omega)]
    exact hlr k (by omega)

/-- The bad pieces lie in the sublevel set. -/
theorem compX_bad_subset (h : SublevelComponents f δ N l r) {i : ℕ} (hi : i < 2 * N + 1) (hg : i ∉ compGood N) :
    Ioo (compX N l r i) (compX N l r (i + 1)) ⊆ {s | s ∈ Icc (0:ℝ) 1 ∧ |f s| < δ} := by
  intro s hs
  have hmem := compX_mem h
  have hs01 : s ∈ Icc (0:ℝ) 1 := ⟨(hmem i).1.trans hs.1.le, hs.2.le.trans (hmem (i + 1)).2⟩
  refine ⟨hs01, lt_of_not_ge fun hδ ↦ ?_⟩
  obtain ⟨hl0, hr1, hlr, hsort, -, hcov⟩ := h
  obtain ⟨j, hj, hsj⟩ := hcov s hs01 hδ
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · -- the first bad piece `[0, l₀]`
      have hN : 0 < N := by omega
      rw [show 2 * 0 + 1 = 2 * 0 + 1 from rfl, compX_odd N l r hN] at hs
      have : l 0 ≤ l j := by
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · exact le_rfl
        · exact (hlr 0 hN).trans (hsort 0 j hj0 hj).le
      linarith [hs.2, hsj.1]
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [show 2 * (k' + 1) = 2 * k' + 2 by ring] at hs
      rw [compX_even N l r (by omega)] at hs
      by_cases hjk : j ≤ k'
      · have : r j ≤ r k' := by
          rcases eq_or_lt_of_le hjk with rfl | hlt
          · exact le_rfl
          · exact (hsort j k' hlt (by omega)).le.trans (hlr k' (by omega))
        linarith [hs.1, hsj.2]
      · have hk1 : k' + 1 < N := by omega
        rw [show 2 * k' + 2 + 1 = 2 * (k' + 1) + 1 by ring, compX_odd N l r hk1] at hs
        have : l (k' + 1) ≤ l j := by
          rcases eq_or_lt_of_le (show k' + 1 ≤ j by omega) with he | hlt
          · rw [he]
          · exact (hlr (k' + 1) hk1).trans (hsort (k' + 1) j hlt hj).le
        linarith [hs.2, hsj.1]
  · exact hg (mem_compGood.mpr ⟨k, by omega, rfl⟩)

/-- **The bad pieces carry at most the sublevel integral.** -/
theorem sum_bad_le_sublevel (h : SublevelComponents f δ N l r) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    (hg0 : ∀ s, 0 ≤ g s) :
    ∑ i ∈ (Finset.range (2 * N + 1)).filter (· ∉ compGood N), ∫ s in compX N l r i..compX N l r (i + 1), g s ≤
      ∫ s in {s | s ∈ Icc (0:ℝ) 1 ∧ |f s| < δ}, g s := by
  have hmono := compX_mono h
  have hmem := compX_mem h
  have hint : IntegrableOn g (Icc 0 1) := hg.integrableOn_compact isCompact_Icc
  set t := (Finset.range (2 * N + 1)).filter (· ∉ compGood N) with ht
  have hsub : ∀ i, Ioo (compX N l r i) (compX N l r (i + 1)) ⊆ Icc (0:ℝ) 1 := fun i s hs ↦
    ⟨(hmem i).1.trans hs.1.le, hs.2.le.trans (hmem (i + 1)).2⟩
  have e : ∀ i ∈ t, ∫ s in compX N l r i..compX N l r (i + 1), g s =
      ∫ s in Ioo (compX N l r i) (compX N l r (i + 1)), g s := fun i _ ↦ by
    rw [intervalIntegral.integral_of_le (hmono (Nat.le_succ i)), integral_Ioc_eq_integral_Ioo]
  rw [Finset.sum_congr rfl e, ← integral_biUnion_finset t (fun i _ ↦ measurableSet_Ioo)]
  · refine setIntegral_mono_set (hint.mono_set fun s hs ↦ hs.1) (ae_of_all _ fun s ↦ hg0 s) ?_
    refine Filter.Eventually.of_forall fun s hs ↦ ?_
    obtain ⟨i, hit, hs⟩ := Set.mem_iUnion₂.mp hs
    rw [ht, Finset.mem_filter, Finset.mem_range] at hit
    exact compX_bad_subset h hit.1 hit.2 hs
  · intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact Set.disjoint_left.mpr fun s hs1 hs2 ↦ by
        have := hmono (show i + 1 ≤ j by omega); linarith [hs1.2, hs2.1]
    · exact Set.disjoint_left.mpr fun s hs1 hs2 ↦ by
        have := hmono (show j + 1 ≤ i by omega); linarith [hs1.1, hs2.2]
  · exact fun i _ ↦ hint.mono_set (hsub i)

/-- The good pieces are the components. -/
theorem sum_good_eq (G : ℝ → ℝ → ℝ) :
    ∑ i ∈ (Finset.range (2 * N + 1)).filter (· ∈ compGood N), G (compX N l r i) (compX N l r (i + 1)) =
      ∑ k ∈ Finset.range N, G (l k) (r k) := by
  have hf : (Finset.range (2 * N + 1)).filter (· ∈ compGood N) = compGood N := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    intro hi
    obtain ⟨k, hk, rfl⟩ := mem_compGood.mp hi
    omega
  rw [hf, compGood, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [compX_odd N l r hk, show 2 * k + 1 + 1 = 2 * k + 2 by ring, compX_even N l r hk]

end

/-- **The `(p, q)` term of Lemma `osc` from the components** of `[0, 1] \ {|λ_p − λ_q| < δ}`. -/
theorem oscTerm_components {P P' P'' : Fin d → ℝ → 𝕄} {A : ℝ → 𝕄} {Aα : Fin d → Fin d → ℝ} {T δ : ℝ}
    {lam lam' Λ : ℝ → Fin d → ℝ} {p q : Fin d} {N : ℕ} {l r : ℕ → ℝ}
    (h : SublevelComponents (fun s ↦ lam s p - lam s q) δ N l r)
    (hαc : ContinuousOn (fun s ↦ ‖(star (A s) * katoGen P P' s * A s : 𝕄) p q‖) (Icc 0 1)) :
    oscTerm P P' P'' A Aα δ (2 * N + 1) (compX N l r) (compGood N) T lam lam' Λ p q ≤
      (∫ s in {s | s ∈ Icc (0:ℝ) 1 ∧ |lam s p - lam s q| < δ}, ‖(star (A s) * katoGen P P' s * A s : 𝕄) p q‖) +
      (2 * N * Aα p q +
          (∫ s in (0:ℝ)..1, ‖(star (A s) * (∑ r, (P'' r s * P r s + P' r s * P' r s)) * A s : 𝕄) p q‖) +
          Aα p q * ∫ s in (0:ℝ)..1,
            ‖phaseDiag T (Λ s) * (star (A s) * katoGen P P' s * A s) * phaseDiag T (fun p ↦ -Λ s p)‖) /
          (T * δ) +
      Aα p q / T * ∑ k ∈ Finset.range N,
        ∫ s in l k..r k, |lam' s p - lam' s q| / (lam s p - lam s q) ^ 2 := by
  have hbad := sum_bad_le_sublevel h hαc (fun s ↦ norm_nonneg _)
  have hcard : (((Finset.range (2 * N + 1)).filter (· ∈ compGood N)).card : ℝ) = N := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, sum_good_eq (N := N) (l := l) (r := r) (fun _ _ ↦ ((1 : ℕ) : ℝ))]
    simp
  have hgood := sum_good_eq (N := N) (l := l) (r := r) (fun a b ↦ ∫ s in a..b, |lam' s p - lam' s q| / (lam s p - lam s q) ^ 2)
  simp only [oscTerm]
  rw [hcard, hgood]
  linarith [hbad]

/-- **Theorem `res` from a cut, as displayed** (resonance.tex): Assumption (R) with a cut and minimal gap `Γ`. For
every integer `T + 1`, every choice, for each ALIASED pair (`n_p ≠ n_q`), of `δ_pq > 0` and of the `N_pq` components
`[l_k, r_k]` of `[0, 1] \ {|λ̃_p − λ̃_q| < δ_pq}`, and every evolution `U_H`:
`‖V_H(T+1) − U_H(T+1)‖ ≤ C/(T+1) + Σ_{aliased (p,q)} [∫_{|λ̃_p−λ̃_q|<δ_pq} |α_pq|
  + (2N_pq‖α_pq‖_∞ + ‖α_pq'‖_{L¹} + ‖α_pq‖_∞‖Y‖_{L¹})/((T+1)δ_pq) + ‖α_pq‖_∞/(T+1) Σ_k ∫_{l_k}^{r_k} |f'|/f²]`
with `C` as in `thm_res_aliased` (independent of `T`, of `δ` and of the components). -/
theorem thm_res_components [NeZero d] {H : ℝ → 𝕄} (hsm : ContDiffOn ℝ 2 H (Icc 0 1))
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
                    ∫ s in l p q k..r p q k,
                      |lam' s p - lam' s q| / ((lam s p - 2 * π * n p) - (lam s q - 2 * π * n q)) ^ 2) := by
  obtain ⟨W, P, P', P'', lam, lam', n, L, Fd, Ff, hFf, hWW, hWW', hid, hP', hP'', hlam, hlam'c, hFw, hFe, hFfW, hd, hlip,
    A, hA0, hAd, hsk, hAu, hPA, hαC, hmain⟩ :=
    thm_res_aliased hsm hH hsimple a ha hw0 hw hcut hΓ hgap
  refine ⟨W, P, P', P'', lam, lam', n, L, Fd, Ff, hFf, hWW, hWW', hid, hP', hP'', hlam, hlam'c, hFw, hFe, hFfW, hd,
    hlip, A, hA0, hAd, hsk, hAu, hPA, hαC, fun Aα hAα T ↦ ?_⟩
  have hfin := hmain Aα hAα T
  intro δ Nc l r hc U hU
  have hal : AliasedOscPartition n lam δ (fun p q ↦ 2 * Nc p q + 1) (fun p q ↦ compX (Nc p q) (l p q) (r p q))
      (fun p q ↦ compGood (Nc p q)) := by
    intro p q hpq hn
    obtain ⟨hδ, hcomp⟩ := hc p q hpq hn
    refine ⟨hδ, compX_zero _ _ _, compX_last _ _ _ le_rfl, fun i _ ↦ compX_mono hcomp (Nat.le_succ i), ?_⟩
    intro i hi s hs
    obtain ⟨k, hk, rfl⟩ := mem_compGood.mp hi
    simp only at hs
    rw [compX_odd _ _ _ hk, show 2 * k + 1 + 1 = 2 * k + 2 by ring, compX_even _ _ _ hk] at hs
    exact hcomp.2.2.2.2.1 k hk s hs
  have hb := hfin _ _ _ _ hal U hU
  have hY : ∫ s in (0:ℝ)..1, ‖phaseDiag ((T + 1 : ℕ) : ℝ) ((fun s p ↦ (∫ u in (0:ℝ)..s, lam u p) - 2 * π * n p * s) s) *
        (star (A s) * katoGen P P' s * A s) *
        phaseDiag ((T + 1 : ℕ) : ℝ) (fun p ↦ -(fun s p ↦ (∫ u in (0:ℝ)..s, lam u p) - 2 * π * n p * s) s p)‖ =
      ∫ s in (0:ℝ)..1, ‖katoGen P P' s‖ := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le zero_le_one] at hs
    exact norm_interaction_Y _ _ (A s) (katoGen P P' s) (hAu s hs)
  have key : ∀ p q, p ≠ q → n p ≠ n q →
      oscTerm P P' P'' A Aα (δ p q) (2 * Nc p q + 1) (compX (Nc p q) (l p q) (r p q)) (compGood (Nc p q))
        (T + 1 : ℕ) (fun s p ↦ lam s p - 2 * π * n p) lam'
        (fun s p ↦ (∫ u in (0:ℝ)..s, lam u p) - 2 * π * n p * s) p q ≤
      (∫ s in {s | s ∈ Icc (0:ℝ) 1 ∧ |(lam s p - 2 * π * n p) - (lam s q - 2 * π * n q)| < δ p q},
          ‖(star (A s) * katoGen P P' s * A s : 𝕄) p q‖) +
        (2 * Nc p q * Aα p q +
            (∫ s in (0:ℝ)..1,
              ‖(star (A s) * (∑ r, (P'' r s * P r s + P' r s * P' r s)) * A s : 𝕄) p q‖) +
            Aα p q * ∫ s in (0:ℝ)..1, ‖katoGen P P' s‖) / ((T + 1 : ℕ) * δ p q) +
        Aα p q / (T + 1 : ℕ) * ∑ k ∈ Finset.range (Nc p q),
          ∫ s in l p q k..r p q k,
            |lam' s p - lam' s q| / ((lam s p - 2 * π * n p) - (lam s q - 2 * π * n q)) ^ 2 := by
    intro p q hpq hn
    obtain ⟨-, hcomp⟩ := hc p q hpq hn
    have hαc : ContinuousOn (fun s ↦ ‖(star (A s) * katoGen P P' s * A s : 𝕄) p q‖) (Icc 0 1) :=
      (((entryCLM p q).restrictScalars ℝ).continuous.comp_continuousOn hαC).norm
    have h := oscTerm_components (P := P) (P' := P') (P'' := P'') (A := A) (Aα := Aα)
      (lam := fun s p ↦ lam s p - 2 * π * n p) (lam' := lam')
      (Λ := fun s p ↦ (∫ u in (0:ℝ)..s, lam u p) - 2 * π * n p * s) (T := ((T + 1 : ℕ) : ℝ)) hcomp hαc
    rw [hY] at h
    exact h
  refine hb.trans (add_le_add_right (Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ ?_) _)
  split_ifs with h
  · exact le_rfl
  · push_neg at h
    exact key p q h.1 h.2

end RoundedClocksExt
