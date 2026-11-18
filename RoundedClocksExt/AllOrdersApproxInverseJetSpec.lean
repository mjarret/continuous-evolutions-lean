/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersApproxInverseJet

/-!
# Jet-uniform constants with the spectral non-aliasing margin (target H5 (d))

`approx_inverse_jet` measures the margin as the matrix distance from `G s` to the aliased matrices. Here the
margin is the spectral one of `linear-identity.tex` prop:H5jet: every eigenvalue difference `λ_p(s) − λ_q(s)` of
`G s`, `s ∈ [0, 1]`, is at distance at least `η` from every `2πk`, `k ≠ 0`. Weyl's inequality
(`UnitaryProducts.abs_eigenvalues_sub_le`) makes this margin closed under limits, which is all the compactness
argument needs.

* `nonAliased_of_margin`: a positive spectral margin gives non-aliasing.
* `margin_of_tendsto`: the spectral margin passes to limits of Hermitian matrices.
* `approx_inverse_jet_spectral`: one `(T₀, C)`, depending only on `K`, `R`, `A` and `η`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff Nat NNReal
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- The spectral non-aliasing margin `η` of a Hermitian matrix. -/
def SpecMargin {X : 𝕄} (hX : X.IsHermitian) (η : ℝ) : Prop :=
  ∀ p q (k : ℤ), k ≠ 0 → η ≤ |hX.eigenvalues p - hX.eigenvalues q - 2 * π * k|

theorem nonAliased_of_margin {X : 𝕄} (hX : X.IsHermitian) {η : ℝ} (hη : 0 < η) (h : SpecMargin hX η) :
    NonAliased hX := by
  intro p q k hk he
  have := h p q k hk
  rw [he, sub_self, abs_zero] at this
  linarith

/-- **The margin is closed** (Weyl): `|λ_i(A) − λ_i(B)| ≤ ‖A − B‖`. -/
theorem margin_of_tendsto {X : ℕ → 𝕄} {Y : 𝕄} (hX : ∀ n, (X n).IsHermitian) (hY : Y.IsHermitian) {η : ℝ}
    (hm : ∀ n, SpecMargin (hX n) η) (hlim : Tendsto X atTop (𝓝 Y)) : SpecMargin hY η := by
  intro p q k hk
  have hb : ∀ n, η - 2 * ‖X n - Y‖ ≤ |hY.eigenvalues p - hY.eigenvalues q - 2 * π * k| := by
    intro n
    have h1 := hm n p q k hk
    have hp := abs_eigenvalues_sub_le (hX n) hY p
    have hq := abs_eigenvalues_sub_le (hX n) hY q
    have h2 : |(hX n).eigenvalues p - (hX n).eigenvalues q - 2 * π * k| ≤
        |(hX n).eigenvalues p - hY.eigenvalues p| + |(hX n).eigenvalues q - hY.eigenvalues q| +
          |hY.eigenvalues p - hY.eigenvalues q - 2 * π * k| := by
      have e : (hX n).eigenvalues p - (hX n).eigenvalues q - 2 * π * k =
          ((hX n).eigenvalues p - hY.eigenvalues p) - ((hX n).eigenvalues q - hY.eigenvalues q) +
            (hY.eigenvalues p - hY.eigenvalues q - 2 * π * k) := by ring
      rw [e]
      exact (abs_add_le _ _).trans (by gcongr; exact abs_sub _ _)
    linarith
  have ht : Tendsto (fun n ↦ η - 2 * ‖X n - Y‖) atTop (𝓝 (η - 2 * 0)) :=
    tendsto_const_nhds.sub ((tendsto_iff_norm_sub_tendsto_zero.mp hlim).const_mul 2)
  rw [mul_zero, sub_zero] at ht
  exact le_of_tendsto' ht hb

set_option maxHeartbeats 800000 in
/-- **The approximate inverse with a constant from jet bounds and the spectral margin** (prop:H5jet).
Fix `K`, a radius `R`, bounds `A j` and a margin `η > 0`. There are `T₀` and `C ≥ 0` such that for every
`C^∞` target `G : ℝ → 𝕄` vanishing for `|s| > R`, with `‖D^j G‖ ≤ A j` on `ℝ` for every `j`, Hermitian on `[0, 1]`
with every eigenvalue difference of `G s` at distance `≥ η` from `2π(ℤ ∖ {0})` for `s ∈ [0, 1]`, every integer
`T ≥ T₀` and every evolution `U` of `t ↦ G(t/T)` on `[0, T]`:
`‖E_1 · e^{−iH^{(T)}((T−1)/T)} ⋯ e^{−iH^{(T)}(1/T)} · E_0 − U(T)‖ ≤ C/T^K`. -/
theorem approx_inverse_jet_spectral (K : ℕ) (R : ℝ) (A : ℕ → ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ∃ T₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ G : ℝ → 𝕄, ContDiff ℝ ∞ G → (∀ s, R < |s| → G s = 0) →
      (∀ j s, ‖iteratedFDeriv ℝ j G s‖ ≤ A j) →
      ∀ hGh : (∀ s ∈ Icc (0 : ℝ) 1, (G s).IsHermitian),
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1), SpecMargin (hGh s hs) η) →
      ∀ T : ℕ, T₀ ≤ T → ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ G (t / T)) U 0 T →
      ‖endCell G T (T ^ K) ((T : ℝ) - 1 / 2) *
          orderedProd (T - 1)
            (fun j ↦ evol (invFam G (psiInv G) K (1 / T) ((((j : ℕ) + 1 : ℕ) : ℝ) / T)) 1) *
          endCell G T (T ^ K) 0 - U T‖ ≤ C / T ^ K := by
  by_contra hcon
  push_neg at hcon
  choose G hGs hGz hGA hGh hGm T hT U hU hbad using fun k : ℕ ↦ hcon k k (Nat.cast_nonneg k)
  have hA' : ∀ k j s, ‖iteratedDeriv j (G k) s‖ ≤ A j := fun k j s ↦ by
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hGA k j s
  haveI : ProperSpace 𝕄 := FiniteDimensional.proper_real 𝕄
  obtain ⟨G₀, hG₀, σ, hσ, hfast⟩ := exists_fast_subseq hGs hGz A hA'
  have hpt : ∀ s, Tendsto (fun k ↦ G (σ k) s) atTop (𝓝 (G₀ s)) := by
    intro s
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num))
    calc ‖G (σ k) s - G₀ s‖ ≤ (1 / 4) ^ (k ^ 2) := by
          simpa [norm_iteratedFDeriv_zero] using hfast k 0 (Nat.zero_le _) s
      _ ≤ (1 / 4) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_self_pow two_ne_zero k)
  have hG₀h : ∀ s ∈ Icc (0 : ℝ) 1, (G₀ s).IsHermitian := by
    intro s hs
    have hc : IsClosed {X : 𝕄 | Xᴴ = X} := isClosed_eq continuous_id.matrix_conjTranspose continuous_id
    exact hc.mem_of_tendsto (hpt s) (Eventually.of_forall fun k ↦ (hGh (σ k) s hs).eq)
  have hna₀ : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), NonAliased (hG₀h s hs) := fun s hs ↦
    nonAliased_of_margin _ hη
      (margin_of_tendsto (fun k ↦ hGh (σ k) s hs) (hG₀h s hs) (fun k ↦ hGm (σ k) s hs) (hpt s))
  have hna : ∀ k s (hs : s ∈ Icc (0 : ℝ) 1), NonAliased (hGh (σ k) s hs) := fun k s hs ↦
    nonAliased_of_margin _ hη (hGm (σ k) s hs)
  obtain ⟨T₁, C₁, hC₁, hseq⟩ := approx_inverse_full_seq hG₀ (fun k ↦ hGs (σ k)) hG₀h hna₀
    (fun k ↦ hGh (σ k)) hna hfast K
  obtain ⟨k, hk⟩ := exists_nat_gt (max (T₁ : ℝ) C₁)
  have hkσ : k ≤ σ k := hσ.id_le k
  have hTk : T₁ ≤ T (σ k) := by
    have : (T₁ : ℝ) < k := (le_max_left _ _).trans_lt hk
    have h1 : T₁ < k := by exact_mod_cast this
    exact (h1.le.trans hkσ).trans (hT (σ k))
  have hle := hseq k (T (σ k)) hTk (U (σ k)) (hU (σ k))
  have hpos : (0 : ℝ) < (T (σ k) : ℝ) ^ K := by
    have : (0 : ℝ) < T (σ k) := by
      have h1 : (C₁ : ℝ) < k := (le_max_right _ _).trans_lt hk
      have h2 : (0 : ℝ) ≤ C₁ := hC₁
      have : (0 : ℝ) < k := h2.trans_lt h1
      have h3 : (k : ℝ) ≤ T (σ k) := by exact_mod_cast hkσ.trans (hT (σ k))
      linarith
    positivity
  have hCk : C₁ ≤ (σ k : ℝ) := ((le_max_right _ _).trans hk.le).trans (by exact_mod_cast hkσ)
  have := (hbad (σ k)).trans_le hle
  have h2 : (σ k : ℝ) / T (σ k) ^ K < C₁ / T (σ k) ^ K := this
  rw [div_lt_div_iff_of_pos_right hpos] at h2
  linarith

end RoundedClocksExt
