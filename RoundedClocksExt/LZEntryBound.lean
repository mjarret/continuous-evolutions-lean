/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.LZBilinear
public import RoundedClocksExt.LZFirst

/-!
# The scalar bounds `β` of Lemma `first` of lz.tex, for oscillating entries

In Lemma `first` every entry of `J = ∫₀¹ E Y Z` is a sum of scalar integrals `∫₀¹ e g`, where
`e(u) = ∫₀ᵘ a e^{iTΦ₁}` is an entry of `E` and `g = b e^{iTΦ₂}` with `b = α_{kl} Z_{lj}`. Both phases are of one of
the two kinds of lz.tex. A non-stationary phase (`|Φ'| ≥ Γ`) also satisfies `|Φ'(s)| ≥ Γ|s − s₀|` for any
`s₀ ∈ [0,1]` (`crit_of_gap`), so one hypothesis, `|Φ'(s)| ≥ c|s − s₀|`, covers both kinds. Then Lemma `prim`
for `Φ₂` gives the partial-integral bound on `g`, and Lemma `bil` gives `|∫₀ˢ e g| ≤ β` with `β = K(2 + log T)/T`
and `K` explicit in the sup bounds of `a, a', b, b', Φ₁'', Φ₂''` (`norm_integral_bilinear_phase_le`). The constant
depends on `b` only through `sup‖b‖, sup‖b'‖`, which for `b = α Z` are bounded uniformly in `T`.
`norm_first_order_le_rate_of_le` is Lemma `first` with `‖Z(1)‖ ≤ z` in place of `‖Z(1)‖ ≤ 1` (for unitary `Z` in
the `ℓ∞`-operator norm, `z = √n` or `z = n`).
-/

@[expose] public section

open Real MeasureTheory intervalIntegral Set Complex

noncomputable section

namespace RoundedClocksExt.LZ

/-- A non-stationary phase is of the stationary kind for any base point: `Γ ≤ |φ|` on `[0,1]` and
`s₀ ∈ [0,1]` give `Γ|s − s₀| ≤ |φ(s)|` on `[0,1]`. -/
theorem crit_of_gap {φ : ℝ → ℝ} {Γ s₀ : ℝ} (hΓ : 0 ≤ Γ) (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (hgap : ∀ s ∈ Icc (0 : ℝ) 1, Γ ≤ |φ s|) : ∀ s ∈ Icc (0 : ℝ) 1, Γ * |s - s₀| ≤ |φ s| := by
  intro s hs
  have h1 : |s - s₀| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hs.1, hs.2, hs₀.1, hs₀.2]
  calc Γ * |s - s₀| ≤ Γ * 1 := mul_le_mul_of_nonneg_left h1 hΓ
    _ = Γ := mul_one Γ
    _ ≤ |φ s| := hgap s hs

/-- **The bound `β` of Lemma `first` of lz.tex for one entry.** Let `a, b ∈ C¹[0,1]` and `Φ₁, Φ₂ ∈ C²[0,1]` with
`|Φ₁'(s)| ≥ c₁|s − s₁|`, `|Φ₂'(s)| ≥ c₂|s − s₂|` (`c₁, c₂ > 0`, `s₁, s₂ ∈ [0,1]`; non-stationary phases qualify by
`crit_of_gap`), and sup bounds `‖a‖ ≤ Mₐ`, `‖a'‖ ≤ Mₐ'`, `|Φ₁''| ≤ M₁`, `‖b‖ ≤ M_b`, `‖b'‖ ≤ M_b'`, `|Φ₂''| ≤ M₂` on
`[0,1]`. Then for `T ≥ 1` and `s ∈ [0,1]`,
`|∫₀ˢ (∫₀ᵘ a e^{iTΦ₁}) b(u) e^{iTΦ₂(u)} du| ≤ (4 A M_b (2 + log T) + A B)/T`, with `A = 2K₁ + 2Mₐ`,
`B = 2K₂ + 2M_b`, `K₁ = 2Mₐ/c₁ + 2(Mₐ'/c₁ + Mₐ M₁/c₁²)`, `K₂ = 2M_b/c₂ + 2(M_b'/c₂ + M_b M₂/c₂²)`. -/
theorem norm_integral_bilinear_phase_le {a a' b b' : ℝ → ℂ} {Φ₁ φ₁ φ₁' Φ₂ φ₂ φ₂' : ℝ → ℝ}
    {c₁ s₁ Ma Ma' M₁ c₂ s₂ Mb Mb' M₂ T s : ℝ} (hT : 1 ≤ T) (hs : s ∈ Icc (0 : ℝ) 1)
    (hc₁ : 0 < c₁) (hs₁ : s₁ ∈ Icc (0 : ℝ) 1)
    (ha : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt a (a' s) s)
    (hΦ₁ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt Φ₁ (φ₁ s) s)
    (hφ₁ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ₁ (φ₁' s) s)
    (ha' : ContinuousOn a' (Icc 0 1)) (hφ₁' : ContinuousOn φ₁' (Icc 0 1))
    (hcrit₁ : ∀ s ∈ Icc (0 : ℝ) 1, c₁ * |s - s₁| ≤ |φ₁ s|)
    (hMa : ∀ s ∈ Icc (0 : ℝ) 1, ‖a s‖ ≤ Ma) (hMa' : ∀ s ∈ Icc (0 : ℝ) 1, ‖a' s‖ ≤ Ma')
    (hM₁ : ∀ s ∈ Icc (0 : ℝ) 1, |φ₁' s| ≤ M₁)
    (hc₂ : 0 < c₂) (hs₂ : s₂ ∈ Icc (0 : ℝ) 1)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt b (b' s) s)
    (hΦ₂ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt Φ₂ (φ₂ s) s)
    (hφ₂ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ₂ (φ₂' s) s)
    (hb' : ContinuousOn b' (Icc 0 1)) (hφ₂' : ContinuousOn φ₂' (Icc 0 1))
    (hcrit₂ : ∀ s ∈ Icc (0 : ℝ) 1, c₂ * |s - s₂| ≤ |φ₂ s|)
    (hMb : ∀ s ∈ Icc (0 : ℝ) 1, ‖b s‖ ≤ Mb) (hMb' : ∀ s ∈ Icc (0 : ℝ) 1, ‖b' s‖ ≤ Mb')
    (hM₂ : ∀ s ∈ Icc (0 : ℝ) 1, |φ₂' s| ≤ M₂) :
    ‖∫ u in (0 : ℝ)..s, (∫ r in (0 : ℝ)..u, a r * cexp (I * T * Φ₁ r)) * (b u * cexp (I * T * Φ₂ u))‖ ≤
      (4 * (2 * (2 * Ma / c₁ + 2 * (Ma' / c₁ + Ma * M₁ / c₁ ^ 2)) + 2 * Ma) * Mb * (2 + Real.log T) +
        (2 * (2 * Ma / c₁ + 2 * (Ma' / c₁ + Ma * M₁ / c₁ ^ 2)) + 2 * Ma) *
          (2 * (2 * Mb / c₂ + 2 * (Mb' / c₂ + Mb * M₂ / c₂ ^ 2)) + 2 * Mb)) / T := by
  have hT0 : 0 < T := one_pos.trans_le hT
  have hMb0 : 0 ≤ Mb := (norm_nonneg _).trans (hMb 0 ⟨le_rfl, zero_le_one⟩)
  have hMb'0 : 0 ≤ Mb' := (norm_nonneg _).trans (hMb' 0 ⟨le_rfl, zero_le_one⟩)
  have hM₂0 : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ 0 ⟨le_rfl, zero_le_one⟩)
  have hbc : ContinuousOn b (Icc 0 1) := fun s hs ↦ (hb s hs).continuousAt.continuousWithinAt
  have hΦc : ContinuousOn Φ₂ (Icc 0 1) := fun s hs ↦ (hΦ₂ s hs).continuousAt.continuousWithinAt
  have hg : ContinuousOn (fun u ↦ b u * cexp (I * T * Φ₂ u)) (Icc 0 1) :=
    hbc.mul (continuousOn_const.mul (continuous_ofReal.comp_continuousOn hΦc)).cexp
  refine norm_integral_bilinear_stationary_le hT hc₁ hs₁ hs ha hΦ₁ hφ₁ ha' hφ₁' hcrit₁ hMa hMa' hM₁ hg
    hMb0 (by positivity) (fun u hu ↦ ?_) (fun x y hx hxy hy ↦ ?_)
  · rw [norm_mul, norm_cexp_I_mul, mul_one]; exact hMb u hu
  · exact norm_integral_stationary_le hT0 hc₂ hs₂ hx hxy hy hb hΦ₂ hφ₂ hb' hφ₂' hcrit₂ hMb hMb' hM₂

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- **Lemma `first` of lz.tex, rate form with `‖Z(1)‖ ≤ z`.** If `Z' = −YZ`, `Z(0) = 1`, `‖Z(1)‖ ≤ z`,
`‖E(1)‖ ≤ a/√T`, `‖J‖ ≤ b(2 + log T)/T` and `T ≥ 1`, then
`‖Z(1) − 1 + E(1)‖ ≤ (a² z + (ab + b)(2 + log T))/T`. -/
theorem norm_first_order_le_rate_of_le {Y Z : ℝ → A} {a b z T : ℝ} (hT : 1 ≤ T) (ha : 0 ≤ a)
    (hY : Continuous Y) (hZ : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt Z (-(Y s * Z s)) s) (hZ0 : Z 0 = 1)
    (hZ1 : ‖Z 1‖ ≤ z)
    (hE1 : ‖∫ t in (0 : ℝ)..1, Y t‖ ≤ a / √T)
    (hJ : ‖∫ s in (0 : ℝ)..1, (∫ t in (0 : ℝ)..s, Y t) * (Y s * Z s)‖ ≤ b * (2 + Real.log T) / T) :
    ‖Z 1 - 1 + (∫ t in (0 : ℝ)..1, Y t)‖ ≤ (a ^ 2 * z + (a * b + b) * (2 + Real.log T)) / T := by
  refine (norm_first_order_le hY hZ hZ0).trans ?_
  set e := ‖∫ t in (0 : ℝ)..1, Y t‖
  set j := ‖∫ s in (0 : ℝ)..1, (∫ t in (0 : ℝ)..s, Y t) * (Y s * Z s)‖
  have hT0 : 0 < T := by linarith
  have hsq : 0 < √T := Real.sqrt_pos.2 hT0
  have hs1 : 1 ≤ √T := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hT
  have he0 : 0 ≤ e := norm_nonneg _
  have hj0 : 0 ≤ j := norm_nonneg _
  have hz0 : 0 ≤ z := (norm_nonneg _).trans hZ1
  have hea : e ≤ a := hE1.trans (div_le_self ha hs1)
  have hee : e * e ≤ a ^ 2 / T := by
    calc e * e ≤ (a / √T) * (a / √T) := mul_le_mul hE1 hE1 he0 (by positivity)
      _ = a ^ 2 / T := by rw [div_mul_div_comm, Real.mul_self_sqrt hT0.le, sq]
  have hej : e * j ≤ a * (b * (2 + Real.log T) / T) := mul_le_mul hea hJ hj0 ha
  calc e * (e * ‖Z 1‖ + j) + j = e * e * ‖Z 1‖ + e * j + j := by ring
    _ ≤ a ^ 2 / T * z + a * (b * (2 + Real.log T) / T) + b * (2 + Real.log T) / T := by
        gcongr
    _ = (a ^ 2 * z + (a * b + b) * (2 + Real.log T)) / T := by field_simp; ring

end RoundedClocksExt.LZ
