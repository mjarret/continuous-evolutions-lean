/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersResCut

/-!
# Theorem `res`: only the aliased pairs carry a sublevel term (resonance.tex, display after Theorem `res`)

resonance.tex, Theorem `res`: "In the first right side, and for the pairs that are not aliased in the second,
`δ_pq = Γ` empties the sublevel set and makes the term `O(1/T)`. Hence `‖V(T) − U(T)‖ ≤ C/T + Σ_{aliased (p,q)}[…]`,
with `C` depending only on `E_w(F)`, `Γ`, `‖𝒜‖_{L¹}` and the `α_pq`."

* `oscTerm`: the `(p, q)` term of the right side of Lemma `osc` (`oscBound = Σ_{p ≠ q} oscTerm`, `oscBound_eq`).
* `gapConst`: `(2‖α_pq‖_∞ + ‖α_pq'‖_{L¹} + ‖α_pq‖_∞‖𝒜‖_{L¹})/Γ + ‖α_pq‖_∞ ∫₀¹ |f'|/f²`, independent of `T`.
* `oscTerm_trivial`: with `δ = Γ` and the one-piece partition, `oscTerm = gapConst/T` (no sublevel set).
* `AliasedOscPartition`: Lemma `osc`'s partition data required only for the aliased pairs (`n_p ≠ n_q`).
* `thm_res_aliased`: Theorem `res` from a cut with the aliased-only right side.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The `(p, q)` term of the right side of Lemma `osc`, for the partition `x` (`M` pieces, `good` ones) of that pair. -/
def oscTerm (P P' P'' : Fin d → ℝ → 𝕄) (A : ℝ → 𝕄) (Aα : Fin d → Fin d → ℝ) (δ : ℝ) (M : ℕ) (x : ℕ → ℝ)
    (good : Finset ℕ) (T : ℝ) (lam lam' Λ : ℝ → Fin d → ℝ) (p q : Fin d) : ℝ :=
  (∑ i ∈ (Finset.range M).filter (· ∉ good),
      ∫ s in x i..x (i + 1), ‖(star (A s) * katoGen P P' s * A s : 𝕄) p q‖) +
    (2 * ((Finset.range M).filter (· ∈ good)).card * Aα p q +
        (∫ s in (0:ℝ)..1, ‖(star (A s) * (∑ r, (P'' r s * P r s + P' r s * P' r s)) * A s : 𝕄) p q‖) +
        Aα p q * ∫ s in (0:ℝ)..1,
          ‖phaseDiag T (Λ s) * (star (A s) * katoGen P P' s * A s) * phaseDiag T (fun p ↦ -Λ s p)‖) /
        (T * δ) +
    Aα p q / T * ∑ i ∈ (Finset.range M).filter (· ∈ good),
      ∫ s in x i..x (i + 1), |lam' s p - lam' s q| / (lam s p - lam s q) ^ 2

theorem oscBound_eq (P P' P'' : Fin d → ℝ → 𝕄) (A : ℝ → 𝕄) (Aα δ : Fin d → Fin d → ℝ) (M : Fin d → Fin d → ℕ)
    (x : Fin d → Fin d → ℕ → ℝ) (good : Fin d → Fin d → Finset ℕ) (T : ℝ) (lam lam' Λ : ℝ → Fin d → ℝ) :
    oscBound P P' P'' A Aα δ M x good T lam lam' Λ =
      ∑ p, ∑ q, if p = q then 0 else oscTerm P P' P'' A Aα (δ p q) (M p q) (x p q) (good p q) T lam lam' Λ p q :=
  rfl

/-- The `T`-independent constant of a pair whose gap stays `≥ Γ`. -/
def gapConst (P P' P'' : Fin d → ℝ → 𝕄) (A : ℝ → 𝕄) (Aα : Fin d → Fin d → ℝ) (Γ : ℝ) (lam lam' : ℝ → Fin d → ℝ)
    (p q : Fin d) : ℝ :=
  (2 * Aα p q + (∫ s in (0:ℝ)..1, ‖(star (A s) * (∑ r, (P'' r s * P r s + P' r s * P' r s)) * A s : 𝕄) p q‖) +
      Aα p q * ∫ s in (0:ℝ)..1, ‖katoGen P P' s‖) / Γ +
    Aα p q * ∫ s in (0:ℝ)..1, |lam' s p - lam' s q| / (lam s p - lam s q) ^ 2

/-- The one-piece partition `0 = x₀ ≤ x₁ = 1`. -/
def trivX : ℕ → ℝ := fun i ↦ if i = 0 then 0 else 1

/-- **A gapped pair costs `O(1/T)`**: with `δ = Γ` and the one-piece partition, the term of Lemma `osc` is
`gapConst/T` (`‖Y‖ = ‖𝒜‖` for unitary `A`). -/
theorem oscTerm_trivial {P P' P'' : Fin d → ℝ → 𝕄} {A : ℝ → 𝕄} (hAu : ∀ s ∈ Icc (0:ℝ) 1, star (A s) * A s = 1)
    (Aα : Fin d → Fin d → ℝ) {Γ T : ℝ} (hΓ : 0 < Γ) (hT : 0 < T) (lam lam' Λ : ℝ → Fin d → ℝ) (p q : Fin d) :
    oscTerm P P' P'' A Aα Γ 1 trivX {0} T lam lam' Λ p q = gapConst P P' P'' A Aα Γ lam lam' p q / T := by
  have hY : ∫ s in (0:ℝ)..1,
      ‖phaseDiag T (Λ s) * (star (A s) * katoGen P P' s * A s) * phaseDiag T (fun p ↦ -Λ s p)‖ =
      ∫ s in (0:ℝ)..1, ‖katoGen P P' s‖ := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le zero_le_one] at hs
    exact norm_interaction_Y T (Λ s) (A s) (katoGen P P' s) (hAu s hs)
  have h1 : (Finset.range 1).filter (· ∉ ({0} : Finset ℕ)) = ∅ := by decide
  have h2 : (Finset.range 1).filter (· ∈ ({0} : Finset ℕ)) = {0} := by decide
  simp only [oscTerm, gapConst, h1, h2, hY, Finset.sum_empty, Finset.card_singleton, Finset.sum_singleton,
    trivX, if_pos, zero_add, one_ne_zero, if_false, Nat.cast_one, mul_one]
  field_simp

/-- Lemma `osc`'s partition data for `λ̃ = λ − 2πn`, required only for the aliased pairs (`n_p ≠ n_q`). -/
def AliasedOscPartition (n : Fin d → ℤ) (lam : ℝ → Fin d → ℝ) (δ : Fin d → Fin d → ℝ) (M : Fin d → Fin d → ℕ)
    (x : Fin d → Fin d → ℕ → ℝ) (good : Fin d → Fin d → Finset ℕ) : Prop :=
  ∀ p q, p ≠ q → n p ≠ n q → 0 < δ p q ∧ x p q 0 = 0 ∧ x p q (M p q) = 1 ∧
    (∀ i < M p q, x p q i ≤ x p q (i + 1)) ∧
    ∀ i ∈ good p q, ∀ s ∈ Icc (x p q i) (x p q (i + 1)),
      δ p q ≤ |(lam s p - 2 * π * n p) - (lam s q - 2 * π * n q)|

/-- **Theorem `res` from a cut, aliased pairs only.** Assumption (R) with a cut `(a, w)` and minimal gap `Γ > 0`
(`Γ ≤ |λ_p − λ_q|` on `[0, 1]`): with `n`, `F = Σ(λ − 2πn)P`, `L`, Kato's frame `A` and `Aα ≥ ‖α_pq‖_∞` from
`thm_res_cut`, for every integer `T + 1`, every partition data of Lemma `osc` for the ALIASED pairs (`n_p ≠ n_q`) of
`λ̃ = λ − 2πn`, and every evolution `U_H`,
`‖V_H(T+1) − U_H(T+1)‖ ≤ C/(T+1) + Σ_{aliased (p,q)} oscTerm_pq(λ̃)`, where
`C = E_w(F) + Σ_{p≠q} gapConst_pq(λ) + Σ_{p≠q not aliased} gapConst_pq(λ̃)` depends only on `E_w(F)`, `Γ`,
`‖𝒜‖_{L¹}` and the `α_pq` (not on `T`). The aliased terms are the sublevel integral `∫_{|λ̃_p−λ̃_q|<δ}|α_pq|`, the
`1/(Tδ)` term and the `Var(1/(λ̃_p − λ̃_q))/T` term of the .tex. -/
theorem thm_res_aliased [NeZero d] {H : ℝ → 𝕄} (hsm : ContDiffOn ℝ 2 H (Icc 0 1))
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
          ∀ T : ℕ, ∀ δt Mt xt goodt, AliasedOscPartition n lam δt Mt xt goodt →
          ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ H (t / (T + 1 : ℕ))) U 0 (T + 1 : ℕ) →
            ‖evol (H 1) (1 / 2) * (unitProduct H (T + 1)).1 * evol (H 0) (-(1 / 2)) - U ((T + 1 : ℕ) : ℝ)‖ ≤
              (hamiltonianEnergy w L (fun s ↦ ∑ p, ((lam s p - 2 * π * n p : ℝ) : ℂ) • P p s) +
                (∑ p, ∑ q, if p = q then 0 else gapConst P P' P'' A Aα Γ lam lam' p q) +
                (∑ p, ∑ q, if p = q ∨ n p ≠ n q then 0 else
                  gapConst P P' P'' A Aα Γ (fun s p ↦ lam s p - 2 * π * n p) lam' p q)) / (T + 1 : ℕ) +
              ∑ p, ∑ q, if p = q ∨ n p = n q then 0 else
                oscTerm P P' P'' A Aα (δt p q) (Mt p q) (xt p q) (goodt p q) (T + 1 : ℕ)
                  (fun s p ↦ lam s p - 2 * π * n p) lam' (fun s p ↦ (∫ u in (0:ℝ)..s, lam u p) - 2 * π * n p * s)
                  p q := by
  obtain ⟨W, P, P', P'', lam, lam', n, L, Fd, Ff, hFf, hWW, hWW', hid, hP', hP'', hlam, hlam'c, hFw, hFe, hFfW, hd, hlip,
    A, hA0, hAd, hsk, hAu, hPA, hαC, hmain⟩ :=
    thm_res_cut hsm hH hsimple a ha hw0 hw hcut
  refine ⟨W, P, P', P'', lam, lam', n, L, Fd, Ff, hFf, hWW, hWW', hid, hP', hP'', hlam, hlam'c, hFw, hFe, hFfW, hd,
    hlip, A, hA0, hAd, hsk, hAu, hPA, hαC, fun Aα hAα T ↦ ?_⟩
  have hfin := hmain Aα hAα T
  intro δt Mt xt goodt hal U hU
  have hTpos : (0:ℝ) < ((T + 1 : ℕ) : ℝ) := by positivity
  have hgap' : ∀ s ∈ Icc (0:ℝ) 1, ∀ p q, p ≠ q → Γ ≤ |lam s p - lam s q| := by
    intro s hs p q hpq
    rw [(hid s hs p).2, (hid s hs q).2]
    exact hgap s hs p q hpq
  have htriv : ∀ i < 1, trivX i ≤ trivX (i + 1) := by
    intro i hi
    simp [trivX, Nat.lt_one_iff.mp hi]
  -- the partition for `λ`: one piece for every pair
  have hosc : OscPartition lam (fun _ _ ↦ Γ) (fun _ _ ↦ 1) (fun _ _ ↦ trivX) (fun _ _ ↦ {0}) := by
    refine ⟨fun _ _ _ ↦ hΓ, fun _ _ _ ↦ by simp [trivX], fun _ _ _ ↦ by simp [trivX], fun _ _ _ ↦ htriv, ?_⟩
    intro p q hpq i hi s hs
    rw [Finset.mem_singleton] at hi
    subst hi
    exact hgap' s (by simpa [trivX] using hs) p q hpq
  -- the partition for `λ̃`: the given one on aliased pairs, one piece elsewhere
  set δ' : Fin d → Fin d → ℝ := fun p q ↦ if n p = n q then Γ else δt p q with hδ'
  set M' : Fin d → Fin d → ℕ := fun p q ↦ if n p = n q then 1 else Mt p q with hM'
  set x' : Fin d → Fin d → ℕ → ℝ := fun p q ↦ if n p = n q then trivX else xt p q with hx'
  set good' : Fin d → Fin d → Finset ℕ := fun p q ↦ if n p = n q then {0} else goodt p q with hgood'
  have hosc' : OscPartition (fun s p ↦ lam s p - 2 * π * n p) δ' M' x' good' := by
    refine ⟨fun p q hpq ↦ ?_, fun p q hpq ↦ ?_, fun p q hpq ↦ ?_, fun p q hpq ↦ ?_, fun p q hpq ↦ ?_⟩
    · by_cases h : n p = n q
      · simp only [hδ', if_pos h]; exact hΓ
      · simp only [hδ', if_neg h]; exact (hal p q hpq h).1
    · by_cases h : n p = n q
      · simp [hx', h, trivX]
      · simp only [hx', if_neg h]; exact (hal p q hpq h).2.1
    · by_cases h : n p = n q
      · simp [hx', hM', h, trivX]
      · simp only [hx', hM', if_neg h]; exact (hal p q hpq h).2.2.1
    · by_cases h : n p = n q
      · simp only [hx', hM', if_pos h]; exact htriv
      · simp only [hx', hM', if_neg h]; exact (hal p q hpq h).2.2.2.1
    · by_cases h : n p = n q
      · intro i hi s hs
        simp only [hgood', if_pos h, Finset.mem_singleton] at hi
        subst hi
        simp only [hx', if_pos h] at hs
        simp only [hδ', if_pos h]
        have e : (lam s p - 2 * π * n p) - (lam s q - 2 * π * n q) = lam s p - lam s q := by rw [h]; ring
        rw [e]
        exact hgap' s (by simpa [trivX] using hs) p q hpq
      · intro i hi s hs
        simp only [hgood', if_neg h] at hi
        simp only [hx', if_neg h] at hs
        simp only [hδ', if_neg h]
        exact (hal p q hpq h).2.2.2.2 i hi s hs
  have hb := hfin _ _ _ _ hosc δ' M' x' good' hosc' U hU
  have e1 : oscBound P P' P'' A Aα (fun _ _ ↦ Γ) (fun _ _ ↦ 1) (fun _ _ ↦ trivX) (fun _ _ ↦ {0}) (T + 1 : ℕ)
      lam lam' (fun s p ↦ ∫ u in (0:ℝ)..s, lam u p) =
      (∑ p, ∑ q, if p = q then 0 else gapConst P P' P'' A Aα Γ lam lam' p q) / (T + 1 : ℕ) := by
    rw [oscBound_eq, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs
    · simp
    · exact oscTerm_trivial hAu Aα hΓ hTpos _ _ _ p q
  have e2 : oscBound P P' P'' A Aα δ' M' x' good' (T + 1 : ℕ) (fun s p ↦ lam s p - 2 * π * n p) lam'
      (fun s p ↦ (∫ u in (0:ℝ)..s, lam u p) - 2 * π * n p * s) =
      (∑ p, ∑ q, if p = q ∨ n p ≠ n q then 0 else
          gapConst P P' P'' A Aα Γ (fun s p ↦ lam s p - 2 * π * n p) lam' p q) / (T + 1 : ℕ) +
        ∑ p, ∑ q, if p = q ∨ n p = n q then 0 else
          oscTerm P P' P'' A Aα (δt p q) (Mt p q) (xt p q) (goodt p q) (T + 1 : ℕ)
            (fun s p ↦ lam s p - 2 * π * n p) lam' (fun s p ↦ (∫ u in (0:ℝ)..s, lam u p) - 2 * π * n p * s) p q := by
    rw [oscBound_eq, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hpq : p = q
    · simp [hpq]
    · by_cases h : n p = n q
      · simp only [hpq, h, if_false, if_true, false_or, or_true, add_zero, hδ', hM', hx',
          hgood']
        rw [if_neg (not_not.mpr rfl)]
        exact oscTerm_trivial hAu Aα hΓ hTpos _ _ _ p q
      · simp only [hpq, h, if_false, false_or, hδ', hM', hx', hgood']
        rw [if_pos (show n p ≠ n q from h), zero_div, zero_add]
  rw [e1, e2] at hb
  rw [add_div, add_div]
  linarith [hb]

end RoundedClocksExt
