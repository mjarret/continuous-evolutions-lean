/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersApproxInverseEnds

/-!
# The approximate inverse with one constant for a whole compact family (target H5 (d), partial)

`approx_inverse` and `approx_inverse_full` give, for one target `G`, a constant `C = C(G, K)`. Here the target
depends smoothly on a parameter `θ` in a compact convex set `Λ` of a finite-dimensional real space, and one pair
`(T₀, C)` serves every `θ ∈ Λ`. The corrections are the same explicit `Ψₙ = psiInv (G θ) n` as before.

The proof re-runs the Taylor induction of `AllOrdersApproxInverse` with `θ` as an extra parameter: every bound
there came from compactness of `[0, ε] × [0, 1]`, and it is now taken on `Λ × [0, ε] × [0, 1]`.

* `invGoodP`: for all `N`, the `Ψ_l` (`l ≤ N`) are jointly smooth in `(θ, s)`, Hermitian, and the defect of
  `G_θ − Σ_{l ≤ N} c^l Ψ_l` is `≤ C c^{N+1}` with one `ε` and one `C` for all `θ ∈ Λ`.
* `approx_inverse_uniform`: the interior window estimate with `T₀, C` chosen before `θ` and `T`.
* `approx_inverse_full_uniform`: the full evolution with the sampled end cells, `T₀, C` chosen before `θ` and `T`.

This does not give `C` as a function of jet bounds and the non-aliasing margin alone (the class of all `G` with
given jet bounds is not a finite-dimensional smooth family).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff Nat
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

section InverseUniform

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Taylor facts with a parameter -/

/-- Reorder `((θ, c), s)` to `((θ, s), c)`. -/
theorem contDiffOn_swapP {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {Λ : Set E} {ε : ℝ}
    {f : (E × ℝ) × ℝ → F} (hf : ContDiffOn ℝ ∞ f ((Λ ×ˢ Icc 0 ε) ×ˢ Icc 0 1)) :
    ContDiffOn ℝ ∞ (fun q : (E × ℝ) × ℝ ↦ f ((q.1.1, q.2), q.1.2)) ((Λ ×ˢ Icc 0 1) ×ˢ Icc 0 ε) :=
  hf.comp (((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).prodMk
    (contDiff_snd.comp contDiff_fst)).contDiffOn (fun q hq ↦ ⟨⟨hq.1.1, hq.2⟩, hq.1.2⟩)

/-- `(θ, s) ↦ ∂_c^k f((θ, 0), s)` (derivative within `[0, ε]`) is jointly smooth. -/
theorem contDiffOn_iteratedDerivWithin_zeroP {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Λ : Set E} (hΛ : UniqueDiffOn ℝ Λ) {ε : ℝ} (hε : 0 < ε) {f : (E × ℝ) × ℝ → F}
    (hf : ContDiffOn ℝ ∞ f ((Λ ×ˢ Icc 0 ε) ×ˢ Icc 0 1)) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ iteratedDerivWithin k (fun c ↦ f ((p.1, c), p.2)) (Icc 0 ε) 0)
      (Λ ×ˢ Icc 0 1) := by
  have hD := contDiffOn_iteratedDerivWithin_sliceB (E := E × ℝ) hε
    (hΛ.prod (uniqueDiffOn_Icc zero_lt_one)) k _ (contDiffOn_swapP hf)
  exact hD.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun p hp ↦ (⟨hp, ⟨le_rfl, hε.le⟩⟩ : (p, (0 : ℝ)) ∈ (Λ ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc 0 ε))

/-- Leading Taylor term in `c`, uniformly in `(θ, s) ∈ Λ × [0, 1]`. -/
theorem norm_sub_leading_le_param {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {Λ : Set E}
    (hΛc : IsCompact Λ) (hΛ : UniqueDiffOn ℝ Λ) {f : (E × ℝ) × ℝ → F} {ε C : ℝ} {n : ℕ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hf : ContDiffOn ℝ ∞ f ((Λ ×ˢ Icc 0 ε) ×ˢ Icc 0 1))
    (hC : ∀ θ ∈ Λ, ∀ c ∈ Icc (0 : ℝ) ε, ∀ s ∈ Icc (0 : ℝ) 1, ‖f ((θ, c), s)‖ ≤ C * c ^ n) :
    ∃ M : ℝ, ∀ θ ∈ Λ, ∀ c ∈ Icc (0 : ℝ) ε, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖f ((θ, c), s) - (c ^ n) • ((n ! : ℝ)⁻¹ • iteratedDerivWithin n (fun c ↦ f ((θ, c), s)) (Icc 0 ε) 0)‖ ≤
        M * c ^ (n + 1) := by
  have hD := contDiffOn_iteratedDerivWithin_sliceB (E := E × ℝ) hε
    (hΛ.prod (uniqueDiffOn_Icc zero_lt_one)) (n + 1) _ (contDiffOn_swapP hf)
  obtain ⟨M, hM⟩ := ((hΛc.prod isCompact_Icc).prod isCompact_Icc).exists_bound_of_continuousOn
    hD.continuousOn
  refine ⟨M / n !, fun θ hθ c hc s hs ↦ ?_⟩
  have hfs : ContDiffOn ℝ ∞ (fun c ↦ f ((θ, c), s)) (Icc 0 ε) :=
    hf.comp ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const).contDiffOn
      (fun c hc ↦ ⟨⟨hθ, hc⟩, hs⟩)
  exact (norm_sub_leading_le hε hε1 hfs (fun c hc ↦ hC θ hθ c hc s hs)
    (fun y hy ↦ hM ((θ, s), y) ⟨⟨hθ, hs⟩, hy⟩) c hc).trans_eq (by ring)

/-! ## The parametric construction -/

theorem contDiffOn_invFamP {G : E → ℝ → 𝕄} {Ψ : E → ℕ → ℝ → 𝕄} {N : ℕ} {Λ : Set E}
    (hG : ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ G p.1 p.2) (Λ ×ˢ Icc 0 1))
    (hΨ : ∀ l, 1 ≤ l → l ≤ N → ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ Ψ p.1 l p.2) (Λ ×ˢ Icc 0 1)) (Λc : Set ℝ) :
    ContDiffOn ℝ ∞ (fun p : (E × ℝ) × ℝ ↦ invFam (G p.1.1) (Ψ p.1.1) N p.1.2 p.2) ((Λ ×ˢ Λc) ×ˢ Icc 0 1) := by
  have hs : ∀ {g : E × ℝ → 𝕄}, ContDiffOn ℝ ∞ g (Λ ×ˢ Icc 0 1) →
      ContDiffOn ℝ ∞ (fun p : (E × ℝ) × ℝ ↦ g (p.1.1, p.2)) ((Λ ×ˢ Λc) ×ˢ Icc 0 1) :=
    fun hg ↦ hg.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun p hp ↦ ⟨hp.1.1, hp.2⟩)
  simp only [invFam]
  refine (hs hG).sub (ContDiffOn.sum fun l hl ↦ ?_)
  have := Finset.mem_Icc.mp hl
  exact (((contDiff_snd.comp contDiff_fst).pow l).contDiffOn).smul (hs (hΨ l this.1 this.2))

theorem contDiffOn_invDefectP {G : E → ℝ → 𝕄} {Ψ : E → ℕ → ℝ → 𝕄} {N K : ℕ} {Λ : Set E} {Λc : Set ℝ}
    (hΛ : UniqueDiffOn ℝ (Λ ×ˢ Λc))
    (hG : ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ G p.1 p.2) (Λ ×ˢ Icc 0 1))
    (hΨ : ∀ l, 1 ≤ l → l ≤ N → ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ Ψ p.1 l p.2) (Λ ×ˢ Icc 0 1))
    (hna : ∀ θ ∈ Λ, ∀ c ∈ Λc, ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (invFam (G θ) (Ψ θ) N c s))) :
    ContDiffOn ℝ ∞ (fun p : (E × ℝ) × ℝ ↦ invDefect (G p.1.1) (Ψ p.1.1) N K p.1.2 p.2)
      ((Λ ×ˢ Λc) ×ˢ Icc 0 1) := by
  have hfam := contDiffOn_invFamP (N := N) hG hΨ Λc
  have hPhi := contDiffOn_PhiOn_joint (E := E × ℝ) (H := fun q ↦ invFam (G q.1) (Ψ q.1) N q.2) hΛ hfam
    (fun p hp ↦ hna p.1.1 hp.1.1 p.1.2 hp.1.2 p.2 hp.2)
  simp only [invDefect, corrGen]
  exact (hfam.add (ContDiffOn.sum fun m _ ↦
    (((contDiff_snd.comp contDiff_fst).pow m).contDiffOn).smul (hPhi m))).sub
    (hG.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun p hp ↦ ⟨hp.1.1, hp.2⟩))

theorem exists_tube_isUnitP {G : E → ℝ → 𝕄} {Λ : Set E} (hΛc : IsCompact Λ)
    (hc : ContinuousOn (fun p : E × ℝ ↦ G p.1 p.2) (Λ ×ˢ Icc 0 1))
    (hu : ∀ θ ∈ Λ, ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (G θ s))) :
    ∃ r > 0, ∀ θ ∈ Λ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ X : 𝕄, ‖X‖ < r → IsUnit (cellAvgL (G θ s + X)) := by
  have hK : IsCompact ((fun p : E × ℝ ↦ G p.1 p.2) '' (Λ ×ˢ Icc 0 1)) :=
    (hΛc.prod isCompact_Icc).image_of_continuousOn hc
  have hO : IsOpen {Y : 𝕄 | IsUnit (cellAvgL Y)} :=
    (Units.isOpen (R := 𝕄 →L[ℝ] 𝕄)).preimage (contDiff_cellAvgL_mat (d := d)).continuous
  obtain ⟨r, hr, hsub⟩ := hK.exists_thickening_subset_open hO (by
    rintro _ ⟨p, hp, rfl⟩; exact hu p.1 hp.1 p.2 hp.2)
  refine ⟨r, hr, fun θ hθ s hs X hX ↦ hsub (Metric.mem_thickening_iff.mpr ⟨G θ s, ⟨(θ, s), ⟨hθ, hs⟩, rfl⟩, ?_⟩)⟩
  rwa [dist_eq_norm, add_sub_cancel_left]

/-- The good-step property at stage `N`, uniformly over `θ ∈ Λ`. -/
def InvGoodP (Λ : Set E) (G : E → ℝ → 𝕄) (N : ℕ) : Prop :=
  (∀ l, 1 ≤ l → l ≤ N → ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ psiInv (G p.1) l p.2) (Λ ×ˢ Icc 0 1) ∧
      ∀ θ ∈ Λ, ∀ s ∈ Icc (0 : ℝ) 1, (psiInv (G θ) l s).IsHermitian) ∧
  ∀ K, N ≤ K → ∃ ε > 0, ε ≤ 1 ∧ ∃ C : ℝ,
    (∀ θ ∈ Λ, ∀ c ∈ Icc (0 : ℝ) ε, ∀ s ∈ Icc (0 : ℝ) 1,
      IsUnit (cellAvgL (invFam (G θ) (psiInv (G θ)) N c s))) ∧
    ∀ θ ∈ Λ, ∀ c ∈ Icc (0 : ℝ) ε, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖invDefect (G θ) (psiInv (G θ)) N K c s‖ ≤ C * c ^ (N + 1)

theorem invGoodP_zero {Λ : Set E} (hΛc : IsCompact Λ) (hΛ : UniqueDiffOn ℝ Λ) {G : E → ℝ → 𝕄}
    (hG : ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ G p.1 p.2) (Λ ×ˢ Icc 0 1))
    (hGu : ∀ θ ∈ Λ, ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (G θ s))) : InvGoodP Λ G 0 := by
  refine ⟨fun l h1 h2 ↦ by omega, fun K _ ↦ ?_⟩
  have hΦ := contDiffOn_PhiOn_joint (E := E) (H := G) hΛ hG (fun p hp ↦ hGu p.1 hp.1 p.2 hp.2)
  obtain ⟨B, hB⟩ := (hΛc.prod isCompact_Icc).exists_bound_of_continuousOn
    (continuousOn_finset_sum (Finset.Icc 1 K) fun m _ ↦ (hΦ m).continuousOn.norm)
  refine ⟨1, one_pos, le_rfl, B, fun θ _ c _ s hs ↦ by rw [invFam_zero]; exact hGu θ ‹_› s hs,
    fun θ hθ c hc s hs ↦ ?_⟩
  have e : invDefect (G θ) (psiInv (G θ)) 0 K c s =
      ∑ m ∈ Finset.Icc 1 K, c ^ m • PhiOn (Icc 0 1) (G θ) m s := by
    simp only [invDefect, invFam_zero, corrGen]; abel
  rw [e, zero_add, pow_one]
  refine (norm_sum_pow_smul_le_of_ge (k := 1) (fun m hm ↦ (Finset.mem_Icc.mp hm).1) hc.1 hc.2 _).trans ?_
  rw [pow_one]
  have h := hB (θ, s) ⟨hθ, hs⟩
  rw [Real.norm_eq_abs] at h
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) hc.1).trans_eq (mul_comm _ _)

set_option maxHeartbeats 800000 in
theorem invStep_coeffP {Λ : Set E} (hΛc : IsCompact Λ) (hΛ : UniqueDiffOn ℝ Λ) {G : E → ℝ → 𝕄}
    {Ψ : E → ℕ → ℝ → 𝕄} {N : ℕ} (hG : ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ G p.1 p.2) (Λ ×ˢ Icc 0 1))
    (hGh : ∀ θ ∈ Λ, ∀ s ∈ Icc (0 : ℝ) 1, (G θ s).IsHermitian)
    (hΨs : ∀ l, 1 ≤ l → l ≤ N → ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ Ψ p.1 l p.2) (Λ ×ˢ Icc 0 1))
    (hΨh : ∀ l, 1 ≤ l → l ≤ N → ∀ θ ∈ Λ, ∀ s ∈ Icc (0 : ℝ) 1, (Ψ θ l s).IsHermitian)
    {ε₁ C₁ : ℝ} (hε₁ : 0 < ε₁) (hε₁1 : ε₁ ≤ 1)
    (hna₁ : ∀ θ ∈ Λ, ∀ c ∈ Icc (0 : ℝ) ε₁, ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (invFam (G θ) (Ψ θ) N c s)))
    (hE₁ : ∀ θ ∈ Λ, ∀ c ∈ Icc (0 : ℝ) ε₁, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖invDefect (G θ) (Ψ θ) N (N + 1) c s‖ ≤ C₁ * c ^ (N + 1))
    (hpsi0 : ∀ θ s, Ψ θ (N + 1) s = ((N + 1)! : ℝ)⁻¹ •
      iteratedDerivWithin (N + 1) (fun c ↦ invDefect (G θ) (Ψ θ) N (N + 1) c s) (Icc 0 1) 0) :
    ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ Ψ p.1 (N + 1) p.2) (Λ ×ˢ Icc 0 1) ∧
    (∀ θ ∈ Λ, ∀ s ∈ Icc (0 : ℝ) 1, (Ψ θ (N + 1) s).IsHermitian) ∧
    ∃ M : ℝ, ∀ θ ∈ Λ, ∀ c ∈ Icc (0 : ℝ) ε₁, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖invDefect (G θ) (Ψ θ) N (N + 1) c s - c ^ (N + 1) • Ψ θ (N + 1) s‖ ≤ M / (N + 1)! * c ^ (N + 2) := by
  have he : ContDiffOn ℝ ∞ (fun p : (E × ℝ) × ℝ ↦ invDefect (G p.1.1) (Ψ p.1.1) N (N + 1) p.1.2 p.2)
      ((Λ ×ˢ Icc 0 ε₁) ×ˢ Icc 0 1) :=
    contDiffOn_invDefectP (hΛ.prod (uniqueDiffOn_Icc hε₁)) hG hΨs hna₁
  have hpsi : ∀ θ s, Ψ θ (N + 1) s = ((N + 1)! : ℝ)⁻¹ •
      iteratedDerivWithin (N + 1) (fun c ↦ invDefect (G θ) (Ψ θ) N (N + 1) c s) (Icc 0 ε₁) 0 := by
    intro θ s
    rw [hpsi0, iteratedDerivWithin_Icc_zero_eq _ hε₁ hε₁1]
  have hΨsm : ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ Ψ p.1 (N + 1) p.2) (Λ ×ˢ Icc 0 1) :=
    ((contDiffOn_iteratedDerivWithin_zeroP hΛ hε₁ he (N + 1)).const_smul (((N + 1)! : ℝ)⁻¹)).congr
      fun p _ ↦ hpsi p.1 p.2
  obtain ⟨M', hM'⟩ := norm_sub_leading_le_param hΛc hΛ hε₁ hε₁1 he hE₁
  have hlead : ∀ θ ∈ Λ, ∀ c ∈ Icc (0 : ℝ) ε₁, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖invDefect (G θ) (Ψ θ) N (N + 1) c s - c ^ (N + 1) • Ψ θ (N + 1) s‖ ≤
        M' * (N + 1)! / (N + 1)! * c ^ (N + 2) := by
    intro θ hθ c hc s hs
    have h := hM' θ hθ c hc s hs
    rw [← hpsi] at h
    have hf : ((N + 1)! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    rw [mul_div_cancel_right₀ _ hf]
    exact h
  set M := M' * (N + 1)! with hMdef
  refine ⟨hΨsm, fun θ hθ s hs ↦ ?_, M, hlead⟩
  have key : ∀ c ∈ Ioc (0 : ℝ) ε₁, ‖Ψ θ (N + 1) s - (Ψ θ (N + 1) s)ᴴ‖ ≤ (2 * |M| / (N + 1)!) * c := by
    intro c hc
    have hc' : c ∈ Icc 0 ε₁ := Ioc_subset_Icc_self hc
    have h1 := hlead θ hθ c hc' s hs
    have hEh := invDefect_isHermitian (K := N + 1) (hGh θ hθ) (fun l h1 h2 ↦ hΨh l h1 h2 θ hθ)
      (hna₁ θ hθ c hc') s hs
    have h2 : ‖invDefect (G θ) (Ψ θ) N (N + 1) c s - c ^ (N + 1) • (Ψ θ (N + 1) s)ᴴ‖ ≤
        M / (N + 1)! * c ^ (N + 2) := by
      have : (invDefect (G θ) (Ψ θ) N (N + 1) c s - c ^ (N + 1) • Ψ θ (N + 1) s)ᴴ =
          invDefect (G θ) (Ψ θ) N (N + 1) c s - c ^ (N + 1) • (Ψ θ (N + 1) s)ᴴ := by
        rw [conjTranspose_sub, conjTranspose_smul, hEh.eq, star_trivial]
      rw [← this, l2_opNorm_conjTranspose]; exact h1
    have hcp : 0 < c ^ (N + 1) := pow_pos hc.1 _
    have h3 : c ^ (N + 1) * ‖Ψ θ (N + 1) s - (Ψ θ (N + 1) s)ᴴ‖ ≤ 2 * (M / (N + 1)! * c ^ (N + 2)) := by
      have h4 := norm_sub_le (invDefect (G θ) (Ψ θ) N (N + 1) c s - c ^ (N + 1) • (Ψ θ (N + 1) s)ᴴ)
        (invDefect (G θ) (Ψ θ) N (N + 1) c s - c ^ (N + 1) • Ψ θ (N + 1) s)
      rw [sub_sub_sub_cancel_left, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hcp] at h4
      linarith
    have h5 : 2 * (M / (N + 1)! * c ^ (N + 2)) ≤ c ^ (N + 1) * ((2 * |M| / (N + 1)!) * c) := by
      have hf : (0 : ℝ) < (N + 1)! := by exact_mod_cast Nat.factorial_pos _
      have h6 : M / (N + 1)! ≤ |M| / (N + 1)! := div_le_div_of_nonneg_right (le_abs_self M) hf.le
      have h7 : 2 * (M / (N + 1)! * c ^ (N + 2)) ≤ 2 * (|M| / (N + 1)! * c ^ (N + 2)) := by
        have := mul_le_mul_of_nonneg_right h6 (pow_nonneg hc.1.le (N + 2)); linarith
      refine h7.trans_eq ?_
      rw [pow_succ c (N + 1)]; ring
    exact le_of_mul_le_mul_left (h3.trans h5) hcp
  have h0 := eq_zero_of_norm_le_mul hε₁ key
  exact (sub_eq_zero.mp h0).symm

set_option maxHeartbeats 1600000 in
theorem invStep_boundP {Λ : Set E} (hΛc : IsCompact Λ) (hΛv : Convex ℝ Λ) (hΛ : UniqueDiffOn ℝ Λ)
    {G : E → ℝ → 𝕄} {Ψ : E → ℕ → ℝ → 𝕄} {N : ℕ}
    (hG : ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ G p.1 p.2) (Λ ×ˢ Icc 0 1))
    (hGu : ∀ θ ∈ Λ, ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (G θ s)))
    (hΨs' : ∀ l, 1 ≤ l → l ≤ N + 1 → ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ Ψ p.1 l p.2) (Λ ×ˢ Icc 0 1))
    {ε₁ M : ℝ} (hε₁ : 0 < ε₁) (hε₁1 : ε₁ ≤ 1)
    (hna₁ : ∀ θ ∈ Λ, ∀ c ∈ Icc (0 : ℝ) ε₁, ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (invFam (G θ) (Ψ θ) N c s)))
    (hlead : ∀ θ ∈ Λ, ∀ c ∈ Icc (0 : ℝ) ε₁, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖invDefect (G θ) (Ψ θ) N (N + 1) c s - c ^ (N + 1) • Ψ θ (N + 1) s‖ ≤ M / (N + 1)! * c ^ (N + 2))
    (K : ℕ) (hK : N + 1 ≤ K) :
    ∃ ε > 0, ε ≤ 1 ∧ ∃ C : ℝ,
      (∀ θ ∈ Λ, ∀ c ∈ Icc (0 : ℝ) ε, ∀ s ∈ Icc (0 : ℝ) 1,
        IsUnit (cellAvgL (invFam (G θ) (Ψ θ) (N + 1) c s))) ∧
      ∀ θ ∈ Λ, ∀ c ∈ Icc (0 : ℝ) ε, ∀ s ∈ Icc (0 : ℝ) 1,
        ‖invDefect (G θ) (Ψ θ) (N + 1) K c s‖ ≤ C * c ^ (N + 1 + 1) := by
  have hΨs : ∀ l, 1 ≤ l → l ≤ N → ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ Ψ p.1 l p.2) (Λ ×ˢ Icc 0 1) :=
    fun l h1 h2 ↦ hΨs' l h1 (by omega)
  have hΨsm := hΨs' (N + 1) (by omega) le_rfl
  obtain ⟨r, hr, htube⟩ := exists_tube_isUnitP hΛc hG.continuousOn hGu
  obtain ⟨B, hB⟩ := (hΛc.prod isCompact_Icc).exists_bound_of_continuousOn
    (continuousOn_finset_sum (Finset.Icc 1 (N + 1)) fun l hl ↦
      (hΨs' l (Finset.mem_Icc.mp hl).1 (Finset.mem_Icc.mp hl).2).continuousOn.norm)
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = min ε₁ (r / (2 * (|B| + 1))) := ⟨_, rfl⟩
  have hε : 0 < ε := hεdef ▸ lt_min hε₁ (by positivity)
  have hεε₁ : ε ≤ ε₁ := hεdef ▸ min_le_left _ _
  have hε1 : ε ≤ 1 := hεε₁.trans hε₁1
  have hεr : ε * (|B| + 1) < r := by
    have : ε ≤ r / (2 * (|B| + 1)) := hεdef ▸ min_le_right _ _
    have h2 : r / (2 * (|B| + 1)) * (|B| + 1) = r / 2 := by field_simp
    nlinarith [abs_nonneg B]
  -- the family `A((θ, c), a) = G_θ − Σ_{l ≤ N} c^l Ψ_l − a Ψ_{N+1}` on `Λ₂ = (Λ × [0, ε]) × [0, ε]`
  obtain ⟨A, hAdef⟩ : ∃ A : (E × ℝ) × ℝ → ℝ → 𝕄,
      A = fun q s ↦ invFam (G q.1.1) (Ψ q.1.1) N q.1.2 s - q.2 • Ψ q.1.1 (N + 1) s := ⟨_, rfl⟩
  set Λ₂ : Set ((E × ℝ) × ℝ) := (Λ ×ˢ Icc 0 ε) ×ˢ Icc 0 ε with hΛ₂
  have hΛ₂u : UniqueDiffOn ℝ Λ₂ := (hΛ.prod (uniqueDiffOn_Icc hε)).prod (uniqueDiffOn_Icc hε)
  have hΛ₂c : IsCompact Λ₂ := (hΛc.prod isCompact_Icc).prod isCompact_Icc
  have hΛ₂v : Convex ℝ Λ₂ := (hΛv.prod (convex_Icc 0 ε)).prod (convex_Icc 0 ε)
  have hAna : ∀ q ∈ Λ₂, ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (A q s)) := by
    intro q hq s hs
    have e : A q s = G q.1.1 s + -(∑ l ∈ Finset.Icc 1 N, q.1.2 ^ l • Ψ q.1.1 l s + q.2 • Ψ q.1.1 (N + 1) s) := by
      rw [hAdef]; simp only [invFam]; abel
    rw [e]
    refine htube q.1.1 hq.1.1 s hs _ ?_
    rw [norm_neg]
    have h1 := norm_sum_pow_smul_le_of_ge (k := 1) (S := Finset.Icc 1 N)
      (fun m hm ↦ (Finset.mem_Icc.mp hm).1) hq.1.2.1 (hq.1.2.2.trans hε1) (fun l ↦ Ψ q.1.1 l s)
    have h2 : ‖q.2 • Ψ q.1.1 (N + 1) s‖ ≤ ε * ‖Ψ q.1.1 (N + 1) s‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hq.2.1]
      exact mul_le_mul_of_nonneg_right hq.2.2 (norm_nonneg _)
    have h3 : ∑ l ∈ Finset.Icc 1 (N + 1), ‖Ψ q.1.1 l s‖ =
        ∑ l ∈ Finset.Icc 1 N, ‖Ψ q.1.1 l s‖ + ‖Ψ q.1.1 (N + 1) s‖ :=
      Finset.sum_Icc_succ_top (by omega) _
    have h4 := hB (q.1.1, s) ⟨hq.1.1, hs⟩
    rw [Real.norm_eq_abs] at h4
    simp only at h4
    rw [h3] at h4
    have h5 : 0 ≤ ∑ l ∈ Finset.Icc 1 N, ‖Ψ q.1.1 l s‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have h6 : q.1.2 ^ 1 * ∑ l ∈ Finset.Icc 1 N, ‖Ψ q.1.1 l s‖ ≤ ε * ∑ l ∈ Finset.Icc 1 N, ‖Ψ q.1.1 l s‖ := by
      rw [pow_one]; exact mul_le_mul_of_nonneg_right hq.1.2.2 h5
    have h7 : ε * (∑ l ∈ Finset.Icc 1 N, ‖Ψ q.1.1 l s‖ + ‖Ψ q.1.1 (N + 1) s‖) ≤ ε * (|B| + 1) :=
      mul_le_mul_of_nonneg_left
        (by linarith [le_abs_self (∑ l ∈ Finset.Icc 1 N, ‖Ψ q.1.1 l s‖ + ‖Ψ q.1.1 (N + 1) s‖),
          le_abs_self B]) hε.le
    calc ‖∑ l ∈ Finset.Icc 1 N, q.1.2 ^ l • Ψ q.1.1 l s + q.2 • Ψ q.1.1 (N + 1) s‖
        ≤ ‖∑ l ∈ Finset.Icc 1 N, q.1.2 ^ l • Ψ q.1.1 l s‖ + ‖q.2 • Ψ q.1.1 (N + 1) s‖ := norm_add_le _ _
      _ < r := by nlinarith
  have hA0 : ∀ θ c, A ((θ, c), 0) = invFam (G θ) (Ψ θ) N c := fun θ c ↦ by
    funext s; rw [hAdef]; simp only [zero_smul, sub_zero]
  have hA1 : ∀ θ c, A ((θ, c), c ^ (N + 1)) = invFam (G θ) (Ψ θ) (N + 1) c := fun θ c ↦ by
    rw [hAdef, invFam_succ]
  have hna_new : ∀ θ ∈ Λ, ∀ c ∈ Icc (0 : ℝ) ε, ∀ s ∈ Icc (0 : ℝ) 1,
      IsUnit (cellAvgL (invFam (G θ) (Ψ θ) (N + 1) c s)) := by
    intro θ hθ c hc s hs
    rw [← hA1]
    exact hAna _ ⟨⟨hθ, hc⟩, pow_nonneg hc.1 _,
      (pow_le_of_le_one hc.1 (hc.2.trans hε1) (by omega)).trans hc.2⟩ s hs
  have hna_old : ∀ θ ∈ Λ, ∀ c ∈ Icc (0 : ℝ) ε, ∀ s ∈ Icc (0 : ℝ) 1,
      IsUnit (cellAvgL (invFam (G θ) (Ψ θ) N c s)) :=
    fun θ hθ c hc s hs ↦ hna₁ θ hθ c ⟨hc.1, hc.2.trans hεε₁⟩ s hs
  have hAsm : ContDiffOn ℝ ∞ (fun p : ((E × ℝ) × ℝ) × ℝ ↦ A p.1 p.2) (Λ₂ ×ˢ Icc 0 1) := by
    have h1 := (contDiffOn_invFamP (N := N) hG hΨs (Icc 0 ε)).comp
      (((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd :
        ContDiff ℝ ∞ (fun p : ((E × ℝ) × ℝ) × ℝ ↦ (p.1.1, p.2)))).contDiffOn
      (fun (p : ((E × ℝ) × ℝ) × ℝ) (hp : p ∈ Λ₂ ×ˢ Icc (0 : ℝ) 1) ↦
        (⟨hp.1.1, hp.2⟩ : (p.1.1, p.2) ∈ (Λ ×ˢ Icc (0 : ℝ) ε) ×ˢ Icc 0 1))
    have h2 : ContDiffOn ℝ ∞ (fun p : ((E × ℝ) × ℝ) × ℝ ↦ Ψ p.1.1.1 (N + 1) p.2) (Λ₂ ×ˢ Icc 0 1) :=
      hΨsm.comp ((contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).prodMk contDiff_snd).contDiffOn
        (fun p hp ↦ ⟨hp.1.1.1, hp.2⟩)
    rw [hAdef]
    exact h1.sub ((contDiff_snd.comp contDiff_fst).contDiffOn.smul h2)
  have hPhiA := contDiffOn_PhiOn_joint (E := (E × ℝ) × ℝ) (H := A) hΛ₂u hAsm
    (fun (p : ((E × ℝ) × ℝ) × ℝ) (hp : p ∈ Λ₂ ×ˢ Icc (0 : ℝ) 1) ↦ hAna p.1 hp.1 p.2 hp.2)
  have hfL : ContDiffOn ℝ ∞ (fun p : ((E × ℝ) × ℝ) × ℝ ↦
      ∑ m ∈ Finset.Icc 1 K, p.1.1.2 ^ (m - 1) • PhiOn (Icc 0 1) (A p.1) m p.2) (Λ₂ ×ˢ Icc 0 1) :=
    ContDiffOn.sum fun m _ ↦
      (((contDiff_snd.comp (contDiff_fst.comp contDiff_fst)).pow (m - 1)).contDiffOn).smul (hPhiA m)
  obtain ⟨L, hL⟩ := exists_lipschitz_joint hΛ₂c hΛ₂v hΛ₂u hfL
  have hPhiN := contDiffOn_PhiOn_joint (E := E × ℝ) (H := fun q ↦ invFam (G q.1) (Ψ q.1) N q.2)
    (hΛ.prod (uniqueDiffOn_Icc hε)) (contDiffOn_invFamP (N := N) hG hΨs (Icc 0 ε))
    (fun p hp ↦ hna_old p.1.1 hp.1.1 p.1.2 hp.1.2 p.2 hp.2)
  obtain ⟨B₂, hB₂⟩ := ((hΛc.prod isCompact_Icc).prod isCompact_Icc).exists_bound_of_continuousOn
    (continuousOn_finset_sum (Finset.Icc 1 K) fun m _ ↦ (hPhiN m).continuousOn.norm)
  refine ⟨ε, hε, hε1, M / (N + 1)! + |B₂| + |L|, hna_new, fun θ hθ c hc s hs ↦ ?_⟩
  have hc0 := hc.1
  have hc1 : c ≤ 1 := hc.2.trans hε1
  have hR_le : ‖∑ m ∈ Finset.Icc 1 K \ Finset.Icc 1 (N + 1),
      c ^ m • PhiOn (Icc 0 1) (invFam (G θ) (Ψ θ) N c) m s‖ ≤ |B₂| * c ^ (N + 2) := by
    have h1 := norm_sum_pow_smul_le_of_ge (k := N + 2) (S := Finset.Icc 1 K \ Finset.Icc 1 (N + 1))
      (fun m hm ↦ by
        have := Finset.mem_sdiff.mp hm
        have h1 := Finset.mem_Icc.mp this.1
        have h2 : ¬ (1 ≤ m ∧ m ≤ N + 1) := fun h ↦ this.2 (Finset.mem_Icc.mpr h)
        omega) hc0 hc1 (fun m ↦ PhiOn (Icc 0 1) (invFam (G θ) (Ψ θ) N c) m s)
    have h2 : ∑ m ∈ Finset.Icc 1 K \ Finset.Icc 1 (N + 1), ‖PhiOn (Icc 0 1) (invFam (G θ) (Ψ θ) N c) m s‖ ≤
        ∑ m ∈ Finset.Icc 1 K, ‖PhiOn (Icc 0 1) (invFam (G θ) (Ψ θ) N c) m s‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ norm_nonneg _
    have h3 := hB₂ ((θ, c), s) ⟨⟨hθ, hc⟩, hs⟩
    rw [Real.norm_eq_abs] at h3
    have h4 : ∑ m ∈ Finset.Icc 1 K, ‖PhiOn (Icc 0 1) (invFam (G θ) (Ψ θ) N c) m s‖ ≤ |B₂| :=
      (le_abs_self _).trans (h3.trans (le_abs_self _))
    refine h1.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (h2.trans h4) (by positivity)
  have hΔ_le : ‖c • ((∑ m ∈ Finset.Icc 1 K,
        c ^ (m - 1) • PhiOn (Icc 0 1) (invFam (G θ) (Ψ θ) (N + 1) c) m s) -
        ∑ m ∈ Finset.Icc 1 K, c ^ (m - 1) • PhiOn (Icc 0 1) (invFam (G θ) (Ψ θ) N c) m s)‖ ≤
      |L| * c ^ (N + 2) := by
    have hq1 : (((θ, c), c ^ (N + 1)) : (E × ℝ) × ℝ) ∈ Λ₂ :=
      ⟨⟨hθ, hc⟩, pow_nonneg hc0 _, (pow_le_of_le_one hc0 hc1 (by omega)).trans hc.2⟩
    have hq0 : (((θ, c), 0) : (E × ℝ) × ℝ) ∈ Λ₂ := ⟨⟨hθ, hc⟩, le_rfl, hε.le⟩
    have h := hL _ hq1 _ hq0 s hs
    simp only [hA1, hA0] at h
    have hn : ‖(((θ, c), c ^ (N + 1)) : (E × ℝ) × ℝ) - ((θ, c), 0)‖ = c ^ (N + 1) := by
      simp only [Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_def, norm_zero, max_self, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg hc0 (N + 1))]
      exact max_eq_right (pow_nonneg hc0 _)
    rw [hn] at h
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0, pow_succ]
    calc _ ≤ c * (L * c ^ (N + 1)) := mul_le_mul_of_nonneg_left h hc0
      _ ≤ c * (|L| * c ^ (N + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self L) (by positivity)) hc0
      _ = |L| * (c ^ (N + 1) * c) := by ring
  have hlead' := hlead θ hθ c ⟨hc0, hc.2.trans hεε₁⟩ s hs
  rw [invDefect_succ_decomp (G θ) (Ψ θ) hK c s]
  refine (norm_add₃_le).trans ?_
  have : (M / (N + 1)! + |B₂| + |L|) * c ^ (N + 1 + 1) =
      M / (N + 1)! * c ^ (N + 2) + |B₂| * c ^ (N + 2) + |L| * c ^ (N + 2) := by ring
  rw [this]
  linarith

theorem invGoodP_succ {Λ : Set E} (hΛc : IsCompact Λ) (hΛv : Convex ℝ Λ) (hΛ : UniqueDiffOn ℝ Λ)
    {G : E → ℝ → 𝕄} (hG : ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ G p.1 p.2) (Λ ×ˢ Icc 0 1))
    (hGh : ∀ θ ∈ Λ, ∀ s ∈ Icc (0 : ℝ) 1, (G θ s).IsHermitian)
    (hGu : ∀ θ ∈ Λ, ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (G θ s)))
    {N : ℕ} (ih : InvGoodP Λ G N) : InvGoodP Λ G (N + 1) := by
  have hΨs := fun l h1 h2 ↦ (ih.1 l h1 h2).1
  have hΨh := fun l h1 h2 ↦ (ih.1 l h1 h2).2
  obtain ⟨ε₁, hε₁, hε₁1, C₁, hna₁, hE₁⟩ := ih.2 (N + 1) (by omega)
  have hpsi0 : ∀ θ s, psiInv (G θ) (N + 1) s = ((N + 1)! : ℝ)⁻¹ •
      iteratedDerivWithin (N + 1) (fun c ↦ invDefect (G θ) (psiInv (G θ)) N (N + 1) c s) (Icc 0 1) 0 := by
    intro θ s
    rw [psiInv_succ]
    unfold psiStepInv
    rw [Nat.add_sub_cancel]
  obtain ⟨hsm, hh, M, hlead⟩ := invStep_coeffP (Ψ := fun θ ↦ psiInv (G θ)) hΛc hΛ hG hGh hΨs hΨh hε₁ hε₁1
    hna₁ hE₁ hpsi0
  have hΨs' : ∀ l, 1 ≤ l → l ≤ N + 1 →
      ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ psiInv (G p.1) l p.2) (Λ ×ˢ Icc 0 1) := fun l h1 h2 ↦ by
    rcases Nat.lt_or_ge l (N + 1) with h | h
    · exact hΨs l h1 (by omega)
    · rw [show l = N + 1 by omega]; exact hsm
  refine ⟨fun l h1 h2 ↦ ⟨hΨs' l h1 h2, ?_⟩, fun K hK ↦
    invStep_boundP (Ψ := fun θ ↦ psiInv (G θ)) hΛc hΛv hΛ hG hGu hΨs' hε₁ hε₁1 hna₁ hlead K hK⟩
  rcases Nat.lt_or_ge l (N + 1) with h | h
  · exact hΨh l h1 (by omega)
  · rw [show l = N + 1 by omega]; exact hh

theorem invGoodP {Λ : Set E} (hΛc : IsCompact Λ) (hΛv : Convex ℝ Λ) (hΛ : UniqueDiffOn ℝ Λ)
    {G : E → ℝ → 𝕄} (hG : ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ G p.1 p.2) (Λ ×ˢ Icc 0 1))
    (hGh : ∀ θ ∈ Λ, ∀ s ∈ Icc (0 : ℝ) 1, (G θ s).IsHermitian)
    (hGu : ∀ θ ∈ Λ, ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (G θ s))) : ∀ N, InvGoodP Λ G N
  | 0 => invGoodP_zero hΛc hΛ hG hGu
  | N + 1 => invGoodP_succ hΛc hΛv hΛ hG hGh hGu (invGoodP hΛc hΛv hΛ hG hGh hGu N)

set_option maxHeartbeats 1600000 in
/-- **The approximate inverse, one constant for a compact family (interior window).** Let `Λ` be a compact convex
set with unique differentiability in a finite-dimensional real space and `(θ, s) ↦ G θ s` jointly `C^∞` on
`Λ × [0, 1]`, Hermitian and non-aliased everywhere there. Then for every `K` there are `T₀` and `C ≥ 0`, chosen
before `θ` and `T`, such that for every `θ ∈ Λ`, integer `T ≥ T₀` and evolution `U` of `t ↦ G θ (t/T)`:
`‖e^{−iH_θ^{(T)}((T−1)/T)} ⋯ e^{−iH_θ^{(T)}(1/T)} − U(T − 1/2) U(1/2)^†‖ ≤ C/T^K`,
`H_θ^{(T)} = G θ − Σ_{n ≤ K} T^{-n} psiInv (G θ) n`. -/
theorem approx_inverse_uniform {Λ : Set E} (hΛc : IsCompact Λ) (hΛv : Convex ℝ Λ) (hΛ : UniqueDiffOn ℝ Λ)
    {G : E → ℝ → 𝕄} (hG : ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ G p.1 p.2) (Λ ×ˢ Icc 0 1))
    (hGh : ∀ θ ∈ Λ, ∀ s ∈ Icc (0 : ℝ) 1, (G θ s).IsHermitian)
    (hna : ∀ θ (hθ : θ ∈ Λ) s (hs : s ∈ Icc (0 : ℝ) 1), NonAliased (hGh θ hθ s hs)) (K : ℕ) :
    ∃ T₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ θ ∈ Λ, ∀ T : ℕ, T₀ ≤ T → ∀ U : ℝ → 𝕄,
      IsEvolution (fun t ↦ G θ (t / T)) U 0 T →
      ‖orderedProd (T - 1)
          (fun j ↦ evol (invFam (G θ) (psiInv (G θ)) K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) -
        U ((T : ℝ) - 1 / 2) * star (U (1 / 2))‖ ≤ C / T ^ K := by
  have hGu : ∀ θ ∈ Λ, ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (cellAvgL (G θ s)) := fun θ hθ s hs ↦
    (isUnit_cellAvgL_iff_nonAliased (hGh θ hθ s hs)).mpr (hna θ hθ s hs)
  have hgood := (invGoodP hΛc hΛv hΛ hG hGh hGu K).1
  obtain ⟨ε, hε, hε1, C₀, hnaK, hdef⟩ := (invGoodP hΛc hΛv hΛ hG hGh hGu K).2 K le_rfl
  have hHsm : ContDiffOn ℝ ∞ (fun p : (E × ℝ) × ℝ ↦ invFam (G p.1.1) (psiInv (G p.1.1)) K p.1.2 p.2)
      ((Λ ×ˢ Icc 0 ε) ×ˢ Icc 0 1) :=
    contDiffOn_invFamP (Ψ := fun θ ↦ psiInv (G θ)) hG (fun l h1 h2 ↦ (hgood l h1 h2).1) _
  have hHh : ∀ q ∈ Λ ×ˢ Icc (0 : ℝ) ε, ∀ s ∈ Icc (0 : ℝ) 1,
      (invFam (G q.1) (psiInv (G q.1)) K q.2 s).IsHermitian :=
    fun q hq ↦ invFam_isHermitian (hGh q.1 hq.1) (fun l h1 h2 ↦ (hgood l h1 h2).2 q.1 hq.1) q.2
  obtain ⟨C₁, hC₁, hthm⟩ := thm_all_uniform (E := E × ℝ) (hΛc.prod isCompact_Icc)
    (hΛ.prod (uniqueDiffOn_Icc hε)) (fun q ↦ invFam (G q.1) (psiInv (G q.1)) K q.2) hHsm hHh
    (fun q hq s hs ↦ (isUnit_cellAvgL_iff_nonAliased (hHh q hq s hs)).mp (hnaK q.1 hq.1 q.2 hq.2 s hs)) K
  refine ⟨max 2 ⌈1 / ε⌉₊, C₁ + 2 * |C₀|, by positivity, fun θ hθ T hT U hU ↦ ?_⟩
  have hT2 : 2 ≤ T := le_of_max_le_left hT
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hc : 1 / (T : ℝ) ∈ Icc (0 : ℝ) ε := by
    refine ⟨by positivity, ?_⟩
    have h1 : 1 / ε ≤ T := (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hT)
    rw [div_le_iff₀ hTpos]
    rw [div_le_iff₀ hε] at h1
    linarith
  set c : ℝ := 1 / (T : ℝ) with hcdef
  have hqc : ((θ, c) : E × ℝ) ∈ Λ ×ˢ Icc (0 : ℝ) ε := ⟨hθ, hc⟩
  have hHc : ContDiffOn ℝ ∞ (invFam (G θ) (psiInv (G θ)) K c) (Icc 0 1) :=
    hHsm.comp ((contDiff_const.prodMk contDiff_id).contDiffOn) (fun s hs ↦ ⟨hqc, hs⟩)
  have hΦh := PhiOn_isHermitian_of_isUnit (D := Icc 0 1) (invFam (G θ) (psiInv (G θ)) K c) (hHh _ hqc)
    (hnaK θ hθ c hc)
  have hΦs := contDiffOn_PhiOn_of_isUnit (uniqueDiffOn_Icc zero_lt_one) (invFam (G θ) (psiInv (G θ)) K c)
    (hnaK θ hθ c hc) hHc
  have hmaps : ∀ {b : ℝ}, b ≤ T → MapsTo (fun t : ℝ ↦ t / T) (Icc 0 b) (Icc 0 1) := fun hb t ht ↦
    ⟨div_nonneg ht.1 hTpos.le, (div_le_one hTpos).mpr (ht.2.trans hb)⟩
  have hKc : ∀ {b : ℝ}, b ≤ T → ContinuousOn (fun t ↦ corrGen (invFam (G θ) (psiInv (G θ)) K c)
      (PhiOn (Icc 0 1) (invFam (G θ) (psiInv (G θ)) K c)) K (1 / T) (t / T)) (Icc 0 b) := fun hb ↦
    (continuousOn_corrGen hHc hΦs K (1 / T)).comp (continuousOn_id.div_const _) (hmaps hb)
  have hGθ : ContDiffOn ℝ ∞ (G θ) (Icc 0 1) :=
    hG.comp (contDiffOn_const.prodMk contDiffOn_id) fun s hs ↦ Set.mk_mem_prod hθ hs
  have hGc : ∀ {b : ℝ}, b ≤ T → ContinuousOn (fun t ↦ G θ (t / T)) (Icc 0 b) := fun hb ↦
    hGθ.continuousOn.comp (continuousOn_id.div_const _) (hmaps hb)
  obtain ⟨UK, hUK, -⟩ := exists_unique_evolution (fun t ↦ corrGen (invFam (G θ) (psiInv (G θ)) K c)
      (PhiOn (Icc 0 1) (invFam (G θ) (psiInv (G θ)) K c)) K (1 / T) (t / T)) T hTpos
    (fun t ht ↦ corrGen_isHermitian_on (hHh _ hqc) hΦh K (1 / T) (hmaps le_rfl ht))
    (UnitaryProducts.Prose.regulated_of_continuousOn (hKc le_rfl))
  have h1 := (hthm (θ, c) hqc T hT2 UK hUK).1
  have hduh : ∀ b ∈ Icc (0 : ℝ) T, ‖UK b - U b‖ ≤ |C₀| / T ^ K := by
    intro b hb
    have h := UnitaryProducts.Paper.duhamel hb.1 (UnitaryProducts.Prose.regulated_of_continuousOn (hKc hb.2))
      (UnitaryProducts.Prose.regulated_of_continuousOn (hGc hb.2)) (IsEvolution.restrict hUK hb.2)
      (IsEvolution.restrict hU hb.2)
    refine h.trans ?_
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := b)
      (f := fun t ↦ ‖corrGen (invFam (G θ) (psiInv (G θ)) K c) (PhiOn (Icc 0 1) (invFam (G θ) (psiInv (G θ)) K c))
        K (1 / T) (t / T) - G θ (t / T)‖) (C := |C₀| * c ^ (K + 1)) (fun t ht ↦ by
          rw [Set.uIoc_of_le hb.1] at ht
          rw [norm_norm]
          have := hdef θ hθ c hc (t / T) (hmaps hb.2 (Ioc_subset_Icc_self ht))
          exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hc.1 _)))
    rw [Real.norm_eq_abs] at hint
    refine (le_abs_self _).trans (hint.trans ?_)
    rw [sub_zero, abs_of_nonneg hb.1, hcdef]
    calc |C₀| * (1 / (T : ℝ)) ^ (K + 1) * b ≤ |C₀| * (1 / (T : ℝ)) ^ (K + 1) * T :=
          mul_le_mul_of_nonneg_left hb.2 (by positivity)
      _ = |C₀| / T ^ K := by
          have hT0 : (T : ℝ) ≠ 0 := hTpos.ne'
          rw [one_div, inv_pow, pow_succ]
          field_simp
  have hb : (T : ℝ) - 1 / 2 ∈ Icc (0 : ℝ) T := by
    have : (2 : ℝ) ≤ T := by exact_mod_cast hT2
    constructor <;> linarith
  have ha : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) T := by
    have : (2 : ℝ) ≤ T := by exact_mod_cast hT2
    constructor <;> linarith
  have hUKa : star (UK (1 / 2)) * star (star (UK (1 / 2))) = 1 := by rw [star_star]; exact hUK.2.2.1 _ ha
  have hUb : star (U ((T : ℝ) - 1 / 2)) * U ((T : ℝ) - 1 / 2) = 1 := hU.2.2.1 _ hb
  have e : orderedProd (T - 1)
        (fun j ↦ evol (invFam (G θ) (psiInv (G θ)) K c ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) -
      U ((T : ℝ) - 1 / 2) * star (U (1 / 2)) =
      (orderedProd (T - 1) (fun j ↦ evol (invFam (G θ) (psiInv (G θ)) K c ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) -
        UK ((T : ℝ) - 1 / 2) * star (UK (1 / 2))) +
      (UK ((T : ℝ) - 1 / 2) - U ((T : ℝ) - 1 / 2)) * star (UK (1 / 2)) +
      U ((T : ℝ) - 1 / 2) * star (UK (1 / 2) - U (1 / 2)) := by
    rw [star_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
  rw [e]
  refine (norm_add₃_le).trans ?_
  rw [norm_mul_unitary hUKa, norm_unitary_mul hUb, norm_star]
  have h2 := hduh _ hb
  have h3 := hduh _ ha
  have : (C₁ + 2 * |C₀|) / (T : ℝ) ^ K = C₁ / T ^ K + |C₀| / T ^ K + |C₀| / T ^ K := by ring
  rw [this]
  linarith

/-! ## End cells with one constant for the family -/

/-- A jointly `C^∞` family on `Λ × [0, 1]` (`Λ` compact convex) is Lipschitz in `s`, uniformly in `θ`. -/
theorem exists_lipschitz_s {Λ : Set E} (hΛc : IsCompact Λ) (hΛv : Convex ℝ Λ) (hΛ : UniqueDiffOn ℝ Λ)
    {G : E → ℝ → 𝕄} (hG : ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ G p.1 p.2) (Λ ×ˢ Icc 0 1)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ θ ∈ Λ, ∀ s₀ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖G θ s - G θ s₀‖ ≤ L * |s - s₀| := by
  have hU : UniqueDiffOn ℝ (Λ ×ˢ Icc (0 : ℝ) 1) := hΛ.prod (uniqueDiffOn_Icc zero_lt_one)
  obtain ⟨L, hL⟩ := (hΛc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hG.continuousOn_fderivWithin hU (by simp))
  refine ⟨max L 0, le_max_right _ _, fun θ hθ s₀ hs₀ s hs ↦ ?_⟩
  have h := (hΛv.prod (convex_Icc 0 1)).norm_image_sub_le_of_norm_fderivWithin_le
    (hG.differentiableOn (by simp)) (fun p hp ↦ (hL p hp).trans (le_max_left L 0))
    (Set.mk_mem_prod hθ hs₀) (Set.mk_mem_prod hθ hs)
  have e1 : ‖((θ, s) : E × ℝ) - (θ, s₀)‖ = |s - s₀| := by
    simp only [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, Real.norm_eq_abs]
    exact max_eq_right (abs_nonneg _)
  rw [e1] at h
  exact h

/-- **End cells from a Lipschitz bound.** If `‖G s − G s₀‖ ≤ L |s − s₀|` on `[0, 1]`, then for every integer
`T ≥ 2`, `N ≥ 1`, `a ∈ [0, T − 1/2]` and evolution `U` of `t ↦ G(t/T)`:
`‖U(a + 1/2) U(a)^† − endCell G T N a‖ ≤ (L/4)/(T N)` and `‖endCell G T N a‖ ≤ 1`. -/
theorem endCell_le_of_lipschitz {G : ℝ → 𝕄} (hG : ContinuousOn G (Icc 0 1))
    (hGh : ∀ s ∈ Icc (0 : ℝ) 1, (G s).IsHermitian) {L : ℝ} (hL0 : 0 ≤ L)
    (hlip : ∀ s₀ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ‖G s - G s₀‖ ≤ L * |s - s₀|)
    (T : ℕ) (hT : 2 ≤ T) (N : ℕ) (hN : 1 ≤ N) (a : ℝ) (ha : 0 ≤ a) (haT : a + 1 / 2 ≤ T)
    (U : ℝ → 𝕄) (hU : IsEvolution (fun t ↦ G (t / T)) U 0 T) :
    ‖U (a + 1 / 2) * star (U a) - endCell G T N a‖ ≤ L / 4 / (T * N) ∧ ‖endCell G T N a‖ ≤ 1 := by
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hmaps : MapsTo (fun t : ℝ ↦ t / T) (Icc 0 T) (Icc 0 1) := fun t ht ↦
    ⟨div_nonneg ht.1 hTpos.le, (div_le_one hTpos).mpr ht.2⟩
  have hgc : ContinuousOn (fun t ↦ G (t / T)) (Icc 0 T) :=
    hG.comp (continuous_id.div_const _).continuousOn hmaps
  have hgh : ∀ t ∈ Icc (0 : ℝ) T, (G (t / T)).IsHermitian := fun t ht ↦ hGh _ (hmaps ht)
  have hNh : a + (N : ℝ) * (1 / (2 * N)) = a + 1 / 2 := by field_simp
  have hf := fine_cells (g := fun t ↦ G (t / T)) hU hgc hgh (h := 1 / (2 * N)) (L := L / T) ha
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

set_option maxHeartbeats 800000 in
/-- **The approximate inverse against the full evolution, one constant for a compact family.** Hypotheses of
`approx_inverse_uniform`. There are `T₀` and `C ≥ 0`, chosen before `θ` and `T`, such that for every `θ ∈ Λ`,
integer `T ≥ T₀` and evolution `U` of `t ↦ G θ (t/T)` on `[0, T]`:
`‖E_1 · e^{−iH_θ^{(T)}((T−1)/T)} ⋯ e^{−iH_θ^{(T)}(1/T)} · E_0 − U(T)‖ ≤ C/T^K`, with the sampled end cells
`E_0 = endCell (G θ) T (T^K) 0`, `E_1 = endCell (G θ) T (T^K) (T − 1/2)`. -/
theorem approx_inverse_full_uniform {Λ : Set E} (hΛc : IsCompact Λ) (hΛv : Convex ℝ Λ) (hΛ : UniqueDiffOn ℝ Λ)
    {G : E → ℝ → 𝕄} (hG : ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ G p.1 p.2) (Λ ×ˢ Icc 0 1))
    (hGh : ∀ θ ∈ Λ, ∀ s ∈ Icc (0 : ℝ) 1, (G θ s).IsHermitian)
    (hna : ∀ θ (hθ : θ ∈ Λ) s (hs : s ∈ Icc (0 : ℝ) 1), NonAliased (hGh θ hθ s hs)) (K : ℕ) :
    ∃ T₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ θ ∈ Λ, ∀ T : ℕ, T₀ ≤ T → ∀ U : ℝ → 𝕄,
      IsEvolution (fun t ↦ G θ (t / T)) U 0 T →
      ‖endCell (G θ) T (T ^ K) ((T : ℝ) - 1 / 2) *
          orderedProd (T - 1)
            (fun j ↦ evol (invFam (G θ) (psiInv (G θ)) K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) *
          endCell (G θ) T (T ^ K) 0 - U T‖ ≤ C / T ^ K := by
  obtain ⟨T₀, C₁, hC₁, hint⟩ := approx_inverse_uniform hΛc hΛv hΛ hG hGh hna K
  obtain ⟨L, hL0, hlip⟩ := exists_lipschitz_s hΛc hΛv hΛ hG
  set C₂ := L / 4 with hC₂def
  have hC₂ : 0 ≤ C₂ := by positivity
  refine ⟨max T₀ 2, C₁ + 2 * C₂, by positivity, fun θ hθ T hT U hU ↦ ?_⟩
  have hGθ : ContinuousOn (G θ) (Icc 0 1) :=
    (hG.comp (contDiffOn_const.prodMk contDiffOn_id) fun s hs ↦ Set.mk_mem_prod hθ hs).continuousOn
  have hcell := endCell_le_of_lipschitz hGθ (hGh θ hθ) hL0 (hlip θ hθ)
  have hT2 : 2 ≤ T := le_of_max_le_right hT
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT2
  have hTpos : (0 : ℝ) < T := by linarith
  have hN : 1 ≤ T ^ K := Nat.one_le_pow _ _ (by omega)
  have hI := hint θ hθ T (le_of_max_le_left hT) U hU
  obtain ⟨h0, hA0⟩ := hcell T hT2 (T ^ K) hN 0 le_rfl (by linarith) U hU
  obtain ⟨h1, hA1⟩ := hcell T hT2 (T ^ K) hN ((T : ℝ) - 1 / 2) (by linarith) (by linarith) U hU
  rw [zero_add, hU.2.1, star_one, mul_one] at h0
  rw [show (T : ℝ) - 1 / 2 + 1 / 2 = T by ring] at h1
  have hpow : C₂ / ((T : ℝ) * ((T ^ K : ℕ) : ℝ)) ≤ C₂ / T ^ K := by
    push_cast
    gcongr
    nlinarith [pow_pos hTpos K]
  set X := orderedProd (T - 1)
    (fun j ↦ evol (invFam (G θ) (psiInv (G θ)) K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1)
  set A1 := endCell (G θ) T (T ^ K) ((T : ℝ) - 1 / 2)
  set A0 := endCell (G θ) T (T ^ K) 0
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

end InverseUniform

end RoundedClocksExt
