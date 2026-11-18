/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersApproxInverse
public import RoundedClocksExt.AllOrdersUniform
public import RoundedClocksExt.AllOrdersCellHubCor
public import RoundedClocksExt.AllOrdersComplexCell

/-!
# The inverse corrections are the negated sample corrections (driver 12, target S4)

For `G` smooth, Hermitian and non-aliased on `[0, 1]`, the approximate-inverse family
`G − Σ_{n ≤ K} c^n Ψₙ` (`Ψₙ = psiInv G n`) and the optimized samples `G + Σ_{n ≤ K} c^n γₙ` (`γₙ = gammaOn`)
are the same: `Ψₙ(s) = −γₙ(s)` at every interior `s`.

Argument, at a fixed `s ∈ (0, 1)` and `c = 1/T` small. Three one-cell expansions (all instances of the cell
expansion `cell_expansion`):
1. the cell propagator `P_c` of the corrected generator of `G − Σ c^n Ψₙ` is `e^{−i(G − Σ c^n Ψₙ)(s)}` up to
   `O(c^{K+1})` (Lemma `cell`, uniformly in `c`: `oneCellBound_of_bound`);
2. its interaction picture is the Dyson polynomial of the true cell of `G` up to `O(c^{K+1})`, since its
   generator is `G + O(c^{K+1})` (`invFam_corrGen_le`);
3. the constant sample `e^{−i(G − Σ c^n Ψₙ)(s)}` is its own Dyson polynomial (`sample_cell_expansion`).
Hence `Σ_{q ≤ K} c^q ([z^q] sample − c_q|_{Φ=0})` is `O(c^{K+1})` along `c = 1/T`, so the coefficients agree
(`sampCoeff_neg_psiInv`), and the uniqueness clause of `def:gamma` (`gammaOn_unique`) gives `−Ψₙ = γₙ` by
induction (`neg_psiInv_eq_gammaOn`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem le_sum_Icc_norm {f : ℕ → ℝ} (hf : ∀ l, 0 ≤ f l) {K m : ℕ} (hm1 : 1 ≤ m) (hmK : m ≤ K) :
    f m ≤ ∑ l ∈ Finset.Icc 1 K, f l :=
  Finset.single_le_sum (f := f) (fun l _ ↦ hf l) (Finset.mem_Icc.mpr ⟨hm1, hmK⟩)

set_option maxHeartbeats 1600000 in
/-- **The sample coefficients of `−Ψ` are the true cell coefficients.** For `G` smooth, Hermitian and
non-aliased on `[0, 1]` and `s ∈ (0, 1)`: for `1 ≤ q ≤ K`, the `z^q` coefficient of
`e^{iG(s)/2} e^{−i(G(s) − Σ_l z^l Ψ_l(s))} e^{iG(s)/2}` equals `c_q(s)|_{Φ = 0}`. -/
theorem sampCoeff_neg_psiInv {G : ℝ → 𝕄} (hG : ContDiffOn ℝ ∞ G (Icc 0 1))
    (hGh : ∀ s ∈ Icc (0 : ℝ) 1, (G s).IsHermitian) (hGu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (G s)))
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (K : ℕ) :
    ∀ q, 1 ≤ q → q ≤ K →
      sampCoeff (G s) (fun l ↦ -psiInv G l s) q = cellCoeffOn (Icc 0 1) G 0 q s := by
  have hs' : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
  have hGs := hGh s hs'
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hgood := (invGood hG hGh hGu K).1
  obtain ⟨ε, hε, hε1, C₀, hnaK, hdef⟩ := invFam_corrGen_le hG hGh hGu K
  set F : ℝ → ℝ → 𝕄 := invFam G (psiInv G) K with hFdef
  have hΛ : UniqueDiffOn ℝ (Icc (0 : ℝ) ε) := uniqueDiffOn_Icc hε
  have hHsm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ F p.1 p.2) (Icc 0 ε ×ˢ Icc 0 1) :=
    contDiffOn_invFam hG (fun l h1 h2 ↦ (hgood l h1 h2).1) _
  have hHh : ∀ c ∈ Icc (0 : ℝ) ε, ∀ t ∈ Icc (0 : ℝ) 1, (F c t).IsHermitian :=
    fun c _ ↦ invFam_isHermitian hGh (fun l h1 h2 ↦ (hgood l h1 h2).2) c
  have hFc : ∀ c ∈ Icc (0 : ℝ) ε, ContDiffOn ℝ ∞ (F c) (Icc 0 1) := fun c hc ↦
    hHsm.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun t ht ↦ ⟨hc, ht⟩)
  -- (1) a uniform one-cell bound for the family `F c`, `c ∈ [0, ε]`
  have hK := (isCompact_Icc (a := (0 : ℝ)) (b := ε)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  have hcH : ∀ j, ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDerivWithin j (F p.1) (Icc 0 1) p.2)
      (Icc 0 ε ×ˢ Icc 0 1) := fun j ↦
    (contDiffOn_iteratedDerivWithin_slice hΛ j _ hHsm).continuousOn
  have hcΦ : ∀ n j, ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDerivWithin j (PhiOn (Icc 0 1) (F p.1) n) (Icc 0 1) p.2)
      (Icc 0 ε ×ˢ Icc 0 1) := fun n j ↦
    (contDiffOn_iteratedDerivWithin_slice hΛ j _
      (contDiffOn_PhiOn_joint hΛ hHsm (fun p hp ↦ hnaK p.1 hp.1 p.2 hp.2) n)).continuousOn
  choose bH hbH using fun j ↦ hK.exists_bound_of_continuousOn (hcH j)
  choose bΦ hbΦ using fun n j ↦ hK.exists_bound_of_continuousOn (hcΦ n j)
  set A : ℝ := ∑ j ∈ Finset.range (K + 2), (|bH j| + ∑ n ∈ Finset.range (K + 1), |bΦ n j|) with hAdef
  have hle : ∀ j ≤ K + 1, |bH j| + ∑ n ∈ Finset.range (K + 1), |bΦ n j| ≤ A := fun j hj ↦
    Finset.single_le_sum (f := fun j ↦ |bH j| + ∑ n ∈ Finset.range (K + 1), |bΦ n j|)
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by omega))
  have hOCB : ∀ c ∈ Icc (0 : ℝ) ε, OneCellBound (F c) (PhiOn (Icc 0 1) (F c)) K (oneCellConst K A) := by
    intro c hc
    refine oneCellBound_of_bound (F c) (hHh c hc) (contDiffOn_PhiOn_of_isUnit hD (F c) (hnaK c hc) (hFc c hc))
      (PhiOn_isHermitian_of_isUnit (F c) (hHh c hc) (hnaK c hc))
      (cellCoeffOn_PhiOn_eq_zero_of_isUnit (F c) (hnaK c hc)) (hFc c hc) K ?_ ?_
    · intro j hj y hy
      have h1 := hbH j (c, y) (Set.mk_mem_prod hc hy)
      have h2 : 0 ≤ ∑ n ∈ Finset.range (K + 1), |bΦ n j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith [le_abs_self (bH j), hle j hj]
    · intro n hn j hj y hy
      have h1 := hbΦ n j (c, y) (Set.mk_mem_prod hc hy)
      have hn' : n ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by
        have := (Finset.mem_Icc.mp hn).2; omega)
      have h2 : |bΦ n j| ≤ ∑ n ∈ Finset.range (K + 1), |bΦ n j| :=
        Finset.single_le_sum (f := fun n ↦ |bΦ n j|) (fun _ _ ↦ abs_nonneg _) hn'
      linarith [le_abs_self (bΦ n j), hle j hj, abs_nonneg (bH j)]
  -- (2) data for the true cell of `G`
  have hGK : ContDiffOn ℝ ((K + 1 : ℕ) : WithTop ℕ∞) G (Icc 0 1) := hG.of_le (by exact_mod_cast le_top)
  obtain ⟨CH, hCH⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hGK.continuousOn_iteratedDerivWithin le_rfl hD)
  have hCH0 : 0 ≤ CH := (norm_nonneg _).trans (hCH 0 ⟨le_rfl, zero_le_one⟩)
  set Ag : ℝ := ∑ m ∈ Finset.Icc 1 K, ‖iteratedDerivWithin m G (Icc 0 1) s‖ with hAg
  have hAg0 : 0 ≤ Ag := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set R : ℝ := CH + |C₀| with hR
  have hR0 : 0 ≤ R := add_nonneg hCH0 (abs_nonneg _)
  -- (3) data for the sample
  set γ : ℕ → 𝕄 := fun l ↦ -psiInv G l s with hγ
  set Aγ : ℝ := ∑ l ∈ Finset.Icc 1 K, ‖psiInv G l s‖ with hAγ
  have hAγ0 : 0 ≤ Aγ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  -- the coefficient estimate along `c = 1/T`
  set δ : ℝ := min s (1 - s) with hδ
  have hδ0 : 0 < δ := lt_min hs.1 (by linarith [hs.2])
  set Ctot : ℝ := cellHubC K Aγ 0 + oneCellConst K A + cellHubC K Ag R
  set cq : ℕ → 𝕄 := fun q ↦ sampCoeff (G s) γ q - cellCoeffOn (Icc 0 1) G 0 q s with hcq
  suffices h : ∀ q, 1 ≤ q → q ≤ K → cq q = 0 from fun q h1 h2 ↦ sub_eq_zero.mp (h q h1 h2)
  refine coeff_eq_zero_of_norm_sum_le_nat cq K (A := Ctot) (max 2 (max ⌈1 / ε⌉₊ ⌈1 / δ⌉₊)) ?_
  intro T hT
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast (le_max_left _ _).trans hT
  have hTpos : (0 : ℝ) < T := by linarith
  set c : ℝ := 1 / (T : ℝ) with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hchalf : c ≤ 1 / 2 := by rw [hcdef, div_le_div_iff₀ hTpos (by norm_num)]; linarith
  have hcle : ∀ {b : ℝ}, 0 < b → ⌈1 / b⌉₊ ≤ T → c ≤ b := fun {b} hb hbT ↦ by
    have h1 : 1 / b ≤ T := (Nat.le_ceil _).trans (by exact_mod_cast hbT)
    rw [hcdef, div_le_iff₀ hTpos]
    rw [div_le_iff₀ hb] at h1
    linarith
  have hcε : c ∈ Icc (0 : ℝ) ε :=
    ⟨hc0, hcle hε ((le_max_left _ _).trans ((le_max_right _ _).trans hT))⟩
  have hcδ : c ≤ δ := hcle hδ0 ((le_max_right _ _).trans ((le_max_right _ _).trans hT))
  have hcell : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), s + c * τ ∈ Icc (0 : ℝ) 1 := by
    intro τ hτ
    have h1 : |c * τ| ≤ δ := by
      rw [abs_mul, abs_of_nonneg hc0]
      have : |τ| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2]
      nlinarith [abs_nonneg τ]
    have h2 := abs_le.mp h1
    have h3 : δ ≤ s := min_le_left _ _
    have h4 : δ ≤ 1 - s := min_le_right _ _
    constructor <;> linarith [h2.1, h2.2]
  -- the cell propagator of the corrected generator of `F c`
  set gen : ℝ → 𝕄 := fun τ ↦ corrGen (F c) (PhiOn (Icc 0 1) (F c)) K c (s + c * τ) with hgen
  have hgenc : ContinuousOn gen (Icc (-1 / 2 : ℝ) (1 / 2)) :=
    (continuousOn_corrGen (hFc c hcε) (contDiffOn_PhiOn_of_isUnit hD (F c) (hnaK c hcε) (hFc c hcε)) K c).comp
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn fun τ hτ ↦ hcell τ hτ
  set P : ℝ → 𝕄 := cellProp gen with hP
  have hPc : ContinuousOn P (Icc (-1 / 2 : ℝ) (1 / 2)) := continuousOn_cellProp hgenc
  have hP0 : P (-1 / 2) = 1 := cellProp_start _
  have hPd : ∀ τ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt P (-I • (gen τ * P τ)) τ :=
    fun τ hτ ↦ hasDerivAt_cellProp hgenc hτ
  have h1 : ‖P (1 / 2) - evol (F c s) 1‖ ≤ oneCellConst K A * c ^ (K + 1) :=
    hOCB c hcε s hs' c hc0 hchalf hcell P hPc hP0 hPd
  -- the true cell of `G`, from the hub
  have hX : ContinuousOn (fun τ ↦ gen τ - G s) (Icc (-1 / 2 : ℝ) (1 / 2)) := hgenc.sub continuousOn_const
  have hu : ContinuousOn (fun τ ↦ conjH (G s) (gen τ - G s) τ) (Icc (-1 / 2 : ℝ) (1 / 2)) :=
    ((((continuous_evol' (G s)).comp continuous_neg).continuousOn.mul hX).mul
      (continuous_evol' (G s)).continuousOn)
  have hrem : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖conjH (G s) (gen τ - G s) τ -
      ∑ m ∈ Finset.range K, (c ^ (m + 1)) • uCoeffOn (Icc 0 1) G 0 (m + 1) s τ‖ ≤ R * c ^ (K + 1) := by
    intro τ hτ
    have e : conjH (G s) (gen τ - G s) τ =
        interGen G 0 K c s τ + conjH (G s) (gen τ - G (s + c * τ)) τ := by
      rw [interGen, corrGen_zero_family, ← conjH_add]
      congr 1; abel
    rw [e, add_sub_right_comm]
    refine (norm_add_le _ _).trans ?_
    rw [norm_interGen_sub_eq_on (Icc 0 1) G 0 K c s τ hGs, norm_conjH hGs]
    have hT1 := norm_corrGen_remainder_within_le_finite (Φ := 0) K hGK (fun n _ ↦ contDiffOn_const) hCH
      (CΦ := fun _ ↦ 0) (fun n _ y _ ↦ by rw [Pi.zero_apply, iteratedDerivWithin_zero_fun', norm_zero])
      hc0 (abs_le.mpr ⟨by linarith [hτ.1], hτ.2⟩) hs' (hcell τ hτ)
    simp only [Finset.sum_const_zero, add_zero] at hT1
    have hT2 := hdef c hcε (s + c * τ) (hcell τ hτ)
    have hcK : 0 ≤ c ^ (K + 1) := pow_nonneg hc0 _
    have : ‖gen τ - G (s + c * τ)‖ ≤ |C₀| * c ^ (K + 1) :=
      hT2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hcK)
    calc _ ≤ CH * c ^ (K + 1) + |C₀| * c ^ (K + 1) := add_le_add hT1 this
      _ = R * c ^ (K + 1) := by rw [hR]; ring
  have hgA : ∀ m, 1 ≤ m → m ≤ K → ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖uCoeffOn (Icc 0 1) G 0 m s τ‖ ≤ Ag :=
    fun m hm1 hmK τ hτ ↦ (norm_uCoeffOn_zero_le hGs m hτ).trans
      (le_sum_Icc_norm (f := fun m ↦ ‖iteratedDerivWithin m G (Icc 0 1) s‖) (fun _ ↦ norm_nonneg _) hm1 hmK)
  have h2 : ‖interPict (G s) P (1 / 2) -
      ∑ q ∈ Finset.range (K + 1), (c ^ q) • cellCoeffOn (Icc 0 1) G 0 q s‖ ≤ cellHubC K Ag R * c ^ (K + 1) :=
    cell_expansion K (g := fun m τ ↦ uCoeffOn (Icc 0 1) G 0 m s τ) (fun m ↦ continuous_uCoeffOn _ G 0 m s)
      hAg0 hR0 hgA hc0 hchalf hu hrem (continuousOn_interPict _ hPc) (interPict_start _ hP0)
      (fun τ hτ ↦ hasDerivAt_interPict (G := G s) (K := gen) (hPd τ hτ))
  -- the sample, from the hub
  have hγA : ∀ m, 1 ≤ m → m ≤ K → ‖γ m‖ ≤ Aγ := fun m hm1 hmK ↦ by
    rw [hγ, norm_neg]
    exact le_sum_Icc_norm (f := fun l ↦ ‖psiInv G l s‖) (fun _ ↦ norm_nonneg _) hm1 hmK
  have h3 := sample_cell_expansion (γ := γ) hGs hAγ0 hγA hc0 hchalf
  have hFs : G s + ∑ n ∈ Finset.Icc 1 K, (c ^ n) • γ n = F c s := by
    simp only [hγ, hFdef, invFam, smul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [hFs] at h3
  set Q : ℝ → 𝕄 := fun τ ↦ evol (F c s) (τ + 1 / 2) with hQ
  -- back to the Schrödinger picture
  have hdiff : P (1 / 2) - Q (1 / 2) =
      evol (G s) (1 / 2) * (interPict (G s) P (1 / 2) - interPict (G s) Q (1 / 2)) * evol (G s) (1 / 2) := by
    have e1 := cellProp_sub_evol (G s) P
    have e2 := cellProp_sub_evol (G s) Q
    calc P (1 / 2) - Q (1 / 2) = (P (1 / 2) - evol (G s) 1) - (Q (1 / 2) - evol (G s) 1) := by abel
      _ = _ := by rw [e1, e2]; noncomm_ring
  have hQh : Q (1 / 2) = evol (F c s) 1 := by simp only [hQ]; norm_num
  have h1' : ‖interPict (G s) P (1 / 2) - interPict (G s) Q (1 / 2)‖ ≤ oneCellConst K A * c ^ (K + 1) := by
    rw [← norm_evol_mul_mul_evol hGs hGs _ (1 / 2) (1 / 2), ← hdiff, hQh]
    exact h1
  -- the polynomial identity
  have hsum : ∑ q ∈ Finset.Icc 1 K, c ^ q • cq q =
      ∑ q ∈ Finset.range (K + 1), (c ^ q) • sampCoeff (G s) γ q -
        ∑ q ∈ Finset.range (K + 1), (c ^ q) • cellCoeffOn (Icc 0 1) G 0 q s := by
    rw [← Finset.sum_sub_distrib, sum_Icc_one, Finset.sum_range_succ' (fun q ↦ _ - _)]
    have h0 : (c ^ 0) • sampCoeff (G s) γ 0 - (c ^ 0) • cellCoeffOn (Icc 0 1) G 0 0 s = 0 := by
      simp [sampCoeff, dysonG_zero, cellCoeffOn, dysonOn_zero]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [hcq, smul_sub]
  rw [hsum]
  calc _ = ‖(∑ q ∈ Finset.range (K + 1), (c ^ q) • sampCoeff (G s) γ q - interPict (G s) Q (1 / 2)) +
        (interPict (G s) Q (1 / 2) - interPict (G s) P (1 / 2)) +
        (interPict (G s) P (1 / 2) - ∑ q ∈ Finset.range (K + 1), (c ^ q) • cellCoeffOn (Icc 0 1) G 0 q s)‖ := by
        congr 1; abel
    _ ≤ ‖∑ q ∈ Finset.range (K + 1), (c ^ q) • sampCoeff (G s) γ q - interPict (G s) Q (1 / 2)‖ +
        ‖interPict (G s) Q (1 / 2) - interPict (G s) P (1 / 2)‖ +
        ‖interPict (G s) P (1 / 2) - ∑ q ∈ Finset.range (K + 1), (c ^ q) • cellCoeffOn (Icc 0 1) G 0 q s‖ :=
        norm_add₃_le
    _ ≤ cellHubC K Aγ 0 * c ^ (K + 1) + oneCellConst K A * c ^ (K + 1) + cellHubC K Ag R * c ^ (K + 1) := by
        refine add_le_add (add_le_add ?_ ?_) h2
        · rw [norm_sub_rev]; exact h3
        · rw [norm_sub_rev]; exact h1'
    _ = Ctot * c ^ (K + 1) := by ring

/-- **Target S4: `Ψₙ = −γₙ`.** For `G` smooth, Hermitian and non-aliased on `[0, 1]`, every `n ≥ 1` and every
`s ∈ (0, 1)`: `−psiInv G n s = gammaOn (Icc 0 1) G n s`. -/
theorem neg_psiInv_eq_gammaOn {G : ℝ → 𝕄} (hG : ContDiffOn ℝ ∞ G (Icc 0 1))
    (hGh : ∀ s ∈ Icc (0 : ℝ) 1, (G s).IsHermitian) (hna : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), NonAliased (hGh s hs))
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : ∀ n, 1 ≤ n → -psiInv G n s = gammaOn (Icc 0 1) G n s := by
  have hGu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (G s)) := fun s hs ↦
    (isUnit_cellAvgL_iff_nonAliased (hGh s hs)).mpr (hna s hs)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact gammaOn_unique (Icc 0 1) G (hGu s (Ioo_subset_Icc_self hs)) (Γ := fun l ↦ -psiInv G l s) (n := m)
      (fun l h1 h2 ↦ ih l (by omega) h1)
      (sampCoeff_neg_psiInv hG hGh hGu hs (m + 1) (m + 1) (by omega) le_rfl)

/-- **The inverse family is the family of optimized samples** at every interior point:
`G(s) − Σ_{n ≤ K} c^n Ψₙ(s) = G(s) + Σ_{n ≤ K} c^n γₙ(s)` for `s ∈ (0, 1)`. -/
theorem invFam_eq_gamma {G : ℝ → 𝕄} (hG : ContDiffOn ℝ ∞ G (Icc 0 1))
    (hGh : ∀ s ∈ Icc (0 : ℝ) 1, (G s).IsHermitian) (hna : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), NonAliased (hGh s hs))
    (K : ℕ) (c : ℝ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    invFam G (psiInv G) K c s = G s + ∑ n ∈ Finset.Icc 1 K, (c ^ n) • gammaOn (Icc 0 1) G n s := by
  simp only [invFam, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [← neg_psiInv_eq_gammaOn hG hGh hna hs n (Finset.mem_Icc.mp hn).1, smul_neg]

/-- **`approx_inverse` in terms of the optimized samples.** For `G` smooth, Hermitian and non-aliased on `[0, 1]`
there are `T₀` and `C ≥ 0` such that for every integer `T ≥ T₀` and every evolution `U` of `t ↦ G(t/T)`:
`‖∏_{j=1}^{T-1} e^{−i(G + Σ_{n ≤ K} T^{-n} γₙ)(j/T)} − U(T − 1/2) U(1/2)^†‖ ≤ C/T^K`. (The bulk samples `j/T` are
interior, where `−Ψₙ = γₙ`.) -/
theorem approx_inverse_gamma {G : ℝ → 𝕄} (hG : ContDiffOn ℝ ∞ G (Icc 0 1))
    (hGh : ∀ s ∈ Icc (0 : ℝ) 1, (G s).IsHermitian) (hna : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), NonAliased (hGh s hs))
    (K : ℕ) :
    ∃ T₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, T₀ ≤ T → ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ G (t / T)) U 0 T →
      ‖orderedProd (T - 1) (fun j ↦ evol (G ((((j : ℕ) + 1 : ℕ) : ℝ) / T) +
          ∑ n ∈ Finset.Icc 1 K, ((1 / (T : ℝ)) ^ n) • gammaOn (Icc 0 1) G n ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) -
        U ((T : ℝ) - 1 / 2) * star (U (1 / 2))‖ ≤ C / T ^ K := by
  obtain ⟨T₀, C, hC0, hC⟩ := approx_inverse hG hGh hna K
  refine ⟨max T₀ 1, C, hC0, fun T hT U hU ↦ ?_⟩
  have hT1 : 1 ≤ T := le_of_max_le_right hT
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT1
  have e : (fun j : Fin (T - 1) ↦ evol (G ((((j : ℕ) + 1 : ℕ) : ℝ) / T) +
      ∑ n ∈ Finset.Icc 1 K, ((1 / (T : ℝ)) ^ n) • gammaOn (Icc 0 1) G n ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) =
      fun j : Fin (T - 1) ↦ evol (invFam G (psiInv G) K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1 := by
    funext j
    have hj : ((j : ℕ) : ℝ) + 1 < T := by
      have h2 : (j : ℕ) + 1 < T := by have := j.isLt; omega
      exact_mod_cast h2
    have hs : ((((j : ℕ) + 1 : ℕ) : ℝ) / T) ∈ Ioo (0 : ℝ) 1 := by
      push_cast
      exact ⟨by positivity, (div_lt_one hTpos).mpr hj⟩
    rw [invFam_eq_gamma hG hGh hna K _ hs]
  rw [e]
  exact hC T (le_of_max_le_left hT) U hU

end RoundedClocksExt
