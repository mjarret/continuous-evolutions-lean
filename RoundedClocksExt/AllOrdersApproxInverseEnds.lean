/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersApproxInverseFull

/-!
# The approximate inverse against `U_G(T)` without flat ends (target H5, part (c))

`approx_inverse_full_flat` needs `G` flat at both ends, because then the half cells of `U_G` are
`e^{−iG(0)/2}`, `e^{−iG(1)/2}` to high order. For general `G` the half cells are replaced here by an explicit
product of sampled exponentials of `G` itself: the end cell
`E_a = e^{−ihG((a+(N−1)h)/T)} ⋯ e^{−ihG((a+h)/T)} e^{−ihG(a/T)}`, `h = 1/(2N)`, `N = T^K`,
is within `‖G'‖_∞/(4T^{K+1})` of the exact half cell `U_G(a + 1/2) U_G(a)^†` (left-point product rule,
Duhamel on each of the `N` sub-steps). The interior steps stay the explicit `e^{−iH^{(T)}(j/T)}` of the
approximate inverse.

* `fine_cells`: left-point product rule for an evolution with a Lipschitz generator.
* `endCell`: the explicit end cell.
* `approx_inverse_full`: `‖E_{T−1/2} · ∏_{j=1}^{T−1} e^{−iH^{(T)}(j/T)} · E_0 − U_G(T)‖ ≤ C/T^K`, any
  non-aliased `G`, no flatness.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff Nat
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

section InverseEnds

/-- **Left-point product rule.** Let `U` be an evolution of a continuous Hermitian generator `g` on `[0, T]`,
`0 ≤ a`, `0 ≤ h`, `a + Nh ≤ T`, and `‖g t − g t'‖ ≤ L|t − t'|` on `[a, a + Nh]`. Then
`‖U(a + Nh) U(a)^† − e^{−ihg(a+(N−1)h)} ⋯ e^{−ihg(a)}‖ ≤ N L h²`, and the product has norm at most one. -/
theorem fine_cells {g U : ℝ → 𝕄} {T : ℝ} (hU : IsEvolution g U 0 T) (hgc : ContinuousOn g (Icc 0 T))
    (hgh : ∀ t ∈ Icc 0 T, (g t).IsHermitian) {a h L : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (hL0 : 0 ≤ L) :
    ∀ N : ℕ, a + N * h ≤ T →
      (∀ t ∈ Icc a (a + N * h), ∀ t' ∈ Icc a (a + N * h), ‖g t - g t'‖ ≤ L * |t - t'|) →
      ‖U (a + N * h) * star (U a) - orderedProd N (fun j ↦ evol (g (a + ((j : ℕ) : ℝ) * h)) h)‖ ≤
          N * (L * h ^ 2) ∧
        ‖orderedProd N (fun j ↦ evol (g (a + ((j : ℕ) : ℝ) * h)) h)‖ ≤ 1 := by
  intro N
  induction N with
  | zero =>
    intro haT _
    have haT' : a ∈ Icc 0 T := ⟨ha, by simpa using haT⟩
    have hUa : U a * star (U a) = 1 := mul_eq_one_comm.mp (hU.2.2.1 a haT')
    simp [orderedProd, hUa, norm_one_le' (d := d)]
  | succ N ih =>
    intro haT hL
    set b := a + (N : ℝ) * h with hbdef
    have hb : a + ((N + 1 : ℕ) : ℝ) * h = b + h := by rw [hbdef]; push_cast; ring
    rw [hb] at haT hL ⊢
    have hbh : b ≤ b + h := by linarith
    have hab : a ≤ b := by rw [hbdef]; nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    obtain ⟨ih1, ih2⟩ := ih (by linarith) (fun t ht t' ht' ↦
      hL t ⟨ht.1, ht.2.trans hbh⟩ t' ⟨ht'.1, ht'.2.trans hbh⟩)
    have hb0 : b ∈ Icc 0 T := ⟨ha.trans hab, by linarith⟩
    set P := orderedProd N (fun j ↦ evol (g (a + ((j : ℕ) : ℝ) * h)) h)
    set E := evol (g b) h
    have hP : orderedProd (N + 1) (fun j ↦ evol (g (a + ((j : ℕ) : ℝ) * h)) h) = E * P := by
      simp only [orderedProd, Fin.val_last, Fin.val_castSucc, E, P, hbdef]
    rw [hP]
    set W := U (b + h) * star (U b)
    set Y := U b * star (U a)
    have hWY : U (b + h) * star (U a) = W * Y := by
      have e1 : star (U b) * U b = 1 := hU.2.2.1 b hb0
      simp only [W, Y, mul_assoc]
      rw [← mul_assoc (star (U b)), e1, one_mul]
    rw [hWY]
    have hE : ‖E‖ ≤ 1 := norm_evol_le (hgh b hb0) _
    have hY : ‖Y‖ ≤ 1 := by
      exact (norm_le_one_of_star_mul_self (by
        show star (U b * star (U a)) * (U b * star (U a)) = 1
        have hUa : U a * star (U a) = 1 := mul_eq_one_comm.mp (hU.2.2.1 a ⟨ha, hab.trans hb0.2⟩)
        rw [StarMul.star_mul, star_star, mul_assoc, ← mul_assoc (star (U b)), hU.2.2.1 b hb0, one_mul, hUa]))
    -- one sub-step by Duhamel
    have hsub : Icc b (b + h) ⊆ Icc 0 T := Icc_subset_Icc hb0.1 haT
    have hV : IsEvolution g (fun t ↦ U t * star (U b)) b (b + h) := IsEvolution.restart hU hb0.1 hbh haT
    have hWc : IsEvolution (fun _ ↦ g b) (fun t ↦ evol (g b) (t - b)) b (b + h) :=
      isEvolution_evol_sub (hgh b hb0) b (b + h)
    have hdu := UnitaryProducts.Paper.duhamel hbh
      (UnitaryProducts.Prose.regulated_of_continuousOn (hgc.mono hsub))
      (UnitaryProducts.Prose.regulated_of_continuousOn (continuousOn_const (c := g b))) hV hWc
    simp only [add_sub_cancel_left] at hdu
    have hstep : ‖W - E‖ ≤ L * h ^ 2 := by
      refine hdu.trans ?_
      have hint : (∫ t in b..b + h, ‖g t - g b‖) ≤ L * h * |b + h - b| := by
        refine (le_abs_self _).trans ?_
        rw [← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
        rw [uIoc_of_le hbh] at ht
        rw [norm_norm]
        refine (hL t ⟨hab.trans ht.1.le, ht.2⟩ b ⟨hab, hbh⟩).trans ?_
        rw [abs_of_nonneg (by linarith [ht.1])]
        gcongr
        linarith [ht.2]
      refine hint.trans (le_of_eq ?_)
      rw [show b + h - b = h by ring, abs_of_nonneg hh]
      ring
    have e : W * Y - E * P = (W - E) * Y + E * (Y - P) := by noncomm_ring
    refine ⟨?_, (norm_mul_le _ _).trans (by
      have := mul_le_mul hE ih2 (norm_nonneg _) zero_le_one; linarith)⟩
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have k1 : ‖(W - E) * Y‖ ≤ L * h ^ 2 := (norm_mul_le _ _).trans (by
      have := mul_le_mul hstep hY (norm_nonneg _) (by positivity); linarith)
    have k2 : ‖E * (Y - P)‖ ≤ N * (L * h ^ 2) := (norm_mul_le _ _).trans (by
      have := mul_le_mul hE ih1 (norm_nonneg _) zero_le_one; linarith)
    push_cast
    linarith

/-- **The explicit end cell.** `endCell G T N a = e^{−ihG((a+(N−1)h)/T)} ⋯ e^{−ihG(a/T)}` with `h = 1/(2N)`:
the left-point product of `N` sampled exponentials of `G` over the half cell `[a, a + 1/2]` of the slowed
family `t ↦ G(t/T)`. -/
def endCell (G : ℝ → 𝕄) (T N : ℕ) (a : ℝ) : 𝕄 :=
  orderedProd N (fun j ↦ evol ((fun t ↦ G (t / T)) (a + ((j : ℕ) : ℝ) * (1 / (2 * N)))) (1 / (2 * N)))

/-- **End cells.** For `G` `C^∞` and Hermitian on `[0, 1]` there is `C ≥ 0` such that for every integer
`T ≥ 2`, every `N ≥ 1`, every `a` with `0 ≤ a`, `a + 1/2 ≤ T`, and every evolution `U` of `t ↦ G(t/T)`:
`‖U(a + 1/2) U(a)^† − endCell G T N a‖ ≤ C/(T N)` and `‖endCell G T N a‖ ≤ 1`. -/
theorem endCell_le {G : ℝ → 𝕄} (hG : ContDiffOn ℝ ∞ G (Icc 0 1))
    (hGh : ∀ s ∈ Icc (0 : ℝ) 1, (G s).IsHermitian) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 2 ≤ T → ∀ N : ℕ, 1 ≤ N → ∀ a : ℝ, 0 ≤ a → a + 1 / 2 ≤ T →
      ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ G (t / T)) U 0 T →
        ‖U (a + 1 / 2) * star (U a) - endCell G T N a‖ ≤ C / (T * N) ∧ ‖endCell G T N a‖ ≤ 1 := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hG.continuousOn_iteratedDerivWithin (m := 1) (by exact_mod_cast le_top) hD)
  set Mk : ℝ := max M 0 with hMk
  have hMk0 : 0 ≤ Mk := le_max_right _ _
  have hMb : ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin (0 + 1) G (Icc 0 1) y‖ ≤ Mk :=
    fun y hy ↦ (hM y hy).trans (le_max_left _ _)
  have hlip : ∀ s₀ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ‖G s - G s₀‖ ≤ Mk * |s - s₀| := by
    intro s₀ hs₀ s hs
    have h := norm_taylor_remainder_within_le_finite_I (lo := 0) (hi := 1) zero_lt_one 0
      (hG.of_le (by exact_mod_cast le_top)) hMb s₀ hs₀ s hs
    simpa using h
  refine ⟨Mk / 4, by positivity, fun T hT N hN a ha haT U hU ↦ ?_⟩
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hmaps : MapsTo (fun t : ℝ ↦ t / T) (Icc 0 T) (Icc 0 1) := fun t ht ↦
    ⟨div_nonneg ht.1 hTpos.le, (div_le_one hTpos).mpr ht.2⟩
  have hgc : ContinuousOn (fun t ↦ G (t / T)) (Icc 0 T) :=
    hG.continuousOn.comp (continuous_id.div_const _).continuousOn hmaps
  have hgh : ∀ t ∈ Icc (0 : ℝ) T, (G (t / T)).IsHermitian := fun t ht ↦ hGh _ (hmaps ht)
  have hNh : a + (N : ℝ) * (1 / (2 * N)) = a + 1 / 2 := by field_simp
  have hf := fine_cells (g := fun t ↦ G (t / T)) hU hgc hgh (h := 1 / (2 * N)) (L := Mk / T) ha
    (by positivity) (by positivity) N (by rw [hNh]; exact haT) (by
      rw [hNh]
      intro t ht t' ht'
      have hsub : Icc a (a + 1 / 2) ⊆ Icc 0 T := Icc_subset_Icc ha haT
      refine (hlip _ (hmaps (hsub ht')) _ (hmaps (hsub ht))).trans (le_of_eq ?_)
      rw [← sub_div, abs_div, abs_of_pos hTpos]
      ring)
  rw [hNh] at hf
  refine ⟨hf.1.trans (le_of_eq ?_), hf.2⟩
  field_simp
  ring

/-- **The approximate inverse against the full evolution, no flat ends (target H5 (c)).** Let `G` be `C^∞`,
Hermitian and non-aliased on `[0, 1]` and `K ∈ ℕ`. With the explicit family `H^{(T)} = G − Σ_{n=1}^{K} T^{-n} Ψₙ`
(`Ψₙ = psiInv G n`) in the interior and the explicit end cells `E_0 = endCell G T (T^K) 0`,
`E_1 = endCell G T (T^K) (T − 1/2)` (each a product of `T^K` sampled exponentials of `G`), there are `T₀` and
`C ≥ 0`, chosen before `T`, such that for every integer `T ≥ T₀` and every evolution `U` of `t ↦ G(t/T)` on
`[0, T]`: `‖E_1 · e^{−iH^{(T)}((T−1)/T)} ⋯ e^{−iH^{(T)}(1/T)} · E_0 − U(T)‖ ≤ C/T^K`. -/
theorem approx_inverse_full {G : ℝ → 𝕄} (hG : ContDiffOn ℝ ∞ G (Icc 0 1))
    (hGh : ∀ s ∈ Icc (0 : ℝ) 1, (G s).IsHermitian) (hna : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), NonAliased (hGh s hs))
    (K : ℕ) :
    ∃ T₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, T₀ ≤ T → ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ G (t / T)) U 0 T →
      ‖endCell G T (T ^ K) ((T : ℝ) - 1 / 2) *
          orderedProd (T - 1) (fun j ↦ evol (invFam G (psiInv G) K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) *
          endCell G T (T ^ K) 0 - U T‖ ≤ C / T ^ K := by
  obtain ⟨T₀, C₁, hC₁, hint⟩ := approx_inverse hG hGh hna K
  obtain ⟨C₂, hC₂, hcell⟩ := endCell_le hG hGh
  refine ⟨max T₀ 2, C₁ + 2 * C₂, by positivity, fun T hT U hU ↦ ?_⟩
  have hT2 : 2 ≤ T := le_of_max_le_right hT
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT2
  have hTpos : (0 : ℝ) < T := by linarith
  have hN : 1 ≤ T ^ K := Nat.one_le_pow _ _ (by omega)
  have hI := hint T (le_of_max_le_left hT) U hU
  obtain ⟨h0, hA0⟩ := hcell T hT2 (T ^ K) hN 0 le_rfl (by linarith) U hU
  obtain ⟨h1, hA1⟩ := hcell T hT2 (T ^ K) hN ((T : ℝ) - 1 / 2) (by linarith) (by linarith) U hU
  rw [zero_add, hU.2.1, star_one, mul_one] at h0
  rw [show (T : ℝ) - 1 / 2 + 1 / 2 = T by ring] at h1
  have hpow : C₂ / ((T : ℝ) * ((T ^ K : ℕ) : ℝ)) ≤ C₂ / T ^ K := by
    push_cast
    gcongr
    nlinarith [pow_pos hTpos K]
  set X := orderedProd (T - 1) (fun j ↦ evol (invFam G (psiInv G) K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1)
  set A1 := endCell G T (T ^ K) ((T : ℝ) - 1 / 2)
  set A0 := endCell G T (T ^ K) 0
  set B1 := U T * star (U ((T : ℝ) - 1 / 2))
  set Y := U ((T : ℝ) - 1 / 2) * star (U (1 / 2))
  set B0 := U (1 / 2)
  have hb : (T : ℝ) - 1 / 2 ∈ Icc (0 : ℝ) T := ⟨by linarith, by linarith⟩
  have ha : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) T := ⟨by norm_num, by linarith⟩
  have hTT : (T : ℝ) ∈ Icc (0 : ℝ) T := ⟨hTpos.le, le_rfl⟩
  have hUT : U T = B1 * Y * B0 := by
    have e1 : star (U ((T : ℝ) - 1 / 2)) * U ((T : ℝ) - 1 / 2) = 1 := hU.2.2.1 _ hb
    have e2 : star (U (1 / 2)) * U (1 / 2) = 1 := hU.2.2.1 _ ha
    simp only [B1, Y, B0, mul_assoc]
    rw [e2, mul_one, e1, mul_one]
  have hn : ∀ t ∈ Icc (0 : ℝ) T, ‖U t‖ ≤ 1 := fun t ht ↦ norm_le_one_of_evolution hU ht
  have hns : ∀ t ∈ Icc (0 : ℝ) T, ‖star (U t)‖ ≤ 1 := fun t ht ↦ by rw [norm_star]; exact hn t ht
  have hY : ‖Y‖ ≤ 1 := (norm_mul_le _ _).trans (by
    have := mul_le_mul (hn _ hb) (hns _ ha) (norm_nonneg _) zero_le_one; linarith)
  have hB1 : ‖B1‖ ≤ 1 := (norm_mul_le _ _).trans (by
    have := mul_le_mul (hn _ hTT) (hns _ hb) (norm_nonneg _) zero_le_one; linarith)
  have e : A1 * X * A0 - U T = A1 * (X - Y) * A0 + (A1 - B1) * Y * A0 + B1 * Y * (A0 - B0) := by
    rw [hUT]; noncomm_ring
  rw [e]
  have k1 : ‖A1 * (X - Y) * A0‖ ≤ C₁ / T ^ K := by
    refine (norm_mul_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_
    have := mul_le_mul (mul_le_mul hA1 hI (norm_nonneg _) zero_le_one) hA0 (norm_nonneg _) (by positivity)
    simpa using this
  have k2 : ‖(A1 - B1) * Y * A0‖ ≤ C₂ / T ^ K := by
    refine (norm_mul_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_
    have hAB : ‖A1 - B1‖ ≤ C₂ / T ^ K := by rw [norm_sub_rev]; exact h1.trans hpow
    have := mul_le_mul (mul_le_mul hAB hY (norm_nonneg _) (by positivity)) hA0 (norm_nonneg _) (by positivity)
    simpa using this
  have k3 : ‖B1 * Y * (A0 - B0)‖ ≤ C₂ / T ^ K := by
    refine (norm_mul_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_
    have hAB : ‖A0 - B0‖ ≤ C₂ / T ^ K := by rw [norm_sub_rev]; exact h0.trans hpow
    have := mul_le_mul (mul_le_mul hB1 hY (norm_nonneg _) zero_le_one) hAB (norm_nonneg _) (by norm_num)
    simpa using this
  have : (C₁ + 2 * C₂) / (T : ℝ) ^ K = C₁ / T ^ K + C₂ / T ^ K + C₂ / T ^ K := by ring
  rw [this]
  exact (norm_add₃_le).trans (by linarith)

end InverseEnds

end RoundedClocksExt
