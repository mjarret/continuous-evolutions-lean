/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.LZProduct
public import RoundedClocksExt.LZFirstMatrix

/-!
# The fold's frame generator in chirp form (lz.tex, eq:Z and eq:alpha)

`lz_product_amplitude` produces the fold's interaction-picture propagator `Z̃` with
`Z̃' = −(D(a) (A^† 𝒜 A) D(−a)) Z̃`, `D(a) = diag(e^{iTa_r})`, `a = aliasPhase Λ p k`. Here this generator is
written as the oscillating matrix `chirpMat` of `lz_chirp`:

* `phaseDiag_conj_eq_chirpMat`: `D(a) M D(−a) = chirpMat T α Φ̃` with `α_{lm} = M_{lm}` and
  `Φ̃_{lm} = a_l − a_m`;
* `kato_frame_diag_zero`: the coupling `α = A^† 𝒜 A` has zero diagonal (`P_l 𝒜 P_l = 0`), hypothesis `hdiag`;
* `hasDerivAt_aliasPhase_sub`: `Φ̃_pq' = λ_p − λ_q − 2πk` on `[0, 1]`, so `Φ̃_pq'(s₀) = 0` at the selected
  aliased crossing (the stationary point of Lemma `sp`), with `Φ̃_pq'' = λ_p' − λ_q'` the slope `v`;
* `lz_product_chirp_form`: the propagator of `lz_product_amplitude` solves `Z̃' = −chirpMat T α Φ̃ Z̃` on `[0, 1]`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator
open Complex Set Real Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt.LZ

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- **Chirp form of a phase conjugation**: `D(a) M D(−a) = (M_{lm} e^{iT(a_l − a_m)})_{lm}`. -/
theorem phaseDiag_conj_eq_chirpMat (T : ℝ) (M : ℝ → 𝕄) (a : ℝ → Fin d → ℝ) (s : ℝ) :
    phaseDiag T (a s) * M s * phaseDiag T (fun r ↦ -a s r) =
      chirpMat T (fun l m s ↦ M s l m) (fun l m s ↦ a s l - a s m) s := by
  ext l m
  simp only [phaseDiag, diagonal_mul, mul_diagonal, chirpMat, of_apply]
  rw [mul_comm (cexp _) (M s l m), mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- **The Kato-frame coupling has zero diagonal**: if `P_r A = A E_rr`, `A^† A = 1` and `P_r` Hermitian,
then `(A^† 𝒜 A)_{ll} = 0`. -/
theorem kato_frame_diag_zero {P P' : Fin d → ℝ → 𝕄} (hPh : ∀ r s, (P r s).IsHermitian)
    (hPP : ∀ r r' s, P r s * P r' s = if r = r' then P r s else 0)
    (hsum : ∀ s, ∑ r, P r s = 1) (hP' : ∀ r s, HasDerivAt (P r) (P' r s) s)
    {A : 𝕄} {s : ℝ} (hPA : ∀ r, P r s * A = A * single r r 1) (l : Fin d) :
    (star A * katoGen P P' s * A) l l = 0 := by
  have hAP : star A * P l s = single l l 1 * star A := by
    have h := congrArg star (hPA l)
    rw [Matrix.star_mul, Matrix.star_mul, star_eq_conjTranspose (P l s), (hPh l s).eq,
      star_eq_conjTranspose (single l l (1 : ℂ)), conjTranspose_single, star_one] at h
    exact h
  have hkey : single l l 1 * (star A * katoGen P P' s * A) * single l l 1 = (0 : 𝕄) := by
    calc single l l 1 * (star A * katoGen P P' s * A) * single l l 1
        = (single l l 1 * star A) * katoGen P P' s * (A * single l l 1) := by simp only [Matrix.mul_assoc]
      _ = star A * (P l s * katoGen P P' s * P l s) * A := by
          rw [← hAP, ← hPA l]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [kato_proj_gen_proj hPP hsum hP', Matrix.mul_zero, Matrix.zero_mul]
  have h := congrFun (congrFun hkey l) l
  simpa [single_mul_apply_same, mul_single_apply_same] using h

/-- **The folded phase of the aliased pair is stationary at the crossing**: with `a = aliasPhase Λ p k`,
`(a_p − a_q)' = λ_p − λ_q − 2πk` on `[0, 1]` (`p ≠ q`). -/
theorem hasDerivAt_aliasPhase_sub {Λ lam : ℝ → Fin d → ℝ}
    (hΛ : ∀ r, ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun s ↦ Λ s r) (lam s r) s)
    {p q : Fin d} (hpq : p ≠ q) (k : ℤ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun s ↦ aliasPhase Λ p k s p - aliasPhase Λ p k s q)
      (lam s p - lam s q - 2 * π * k) s := by
  have h := ((hΛ p s hs).sub ((hasDerivAt_id s).const_mul (2 * π * k))).sub (hΛ q s hs)
  have hf : (fun s ↦ aliasPhase Λ p k s p - aliasPhase Λ p k s q) =
      (fun s ↦ Λ s p - 2 * π * k * id s - Λ s q) := by
    funext u; simp only [aliasPhase, if_true, if_neg (Ne.symm hpq), zero_mul, sub_zero, id]
  rw [hf]; convert h using 1 <;> first | rfl | ring

/-- At the selected aliased crossing `λ_p(s₀) − λ_q(s₀) = 2πk` the derivative of the folded phase vanishes. -/
theorem aliasPhase_sub_stationary {Λ lam : ℝ → Fin d → ℝ}
    (hΛ : ∀ r, ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun s ↦ Λ s r) (lam s r) s)
    {p q : Fin d} (hpq : p ≠ q) {k : ℤ} {s0 : ℝ} (hs0 : s0 ∈ Icc (0:ℝ) 1)
    (hcross : lam s0 p - lam s0 q = 2 * π * k) :
    deriv (fun s ↦ aliasPhase Λ p k s p - aliasPhase Λ p k s q) s0 = 0 := by
  rw [(hasDerivAt_aliasPhase_sub hΛ hpq k hs0).deriv, hcross, sub_self]

/-- **The fold's propagator in chirp form** (lz.tex eq:Z with eq:alpha). The propagator `Z̃` of
`lz_product_amplitude` solves `Z̃' = −chirpMat (T+1) α Φ̃ Z̃` on `[0, 1]` with the coupling
`α_{lm}(s) = (A(s)^† 𝒜(s) A(s))_{lm}` (zero diagonal) and the phase `Φ̃_{lm} = a_l − a_m`, `a = aliasPhase Λ p k`. -/
theorem lz_product_chirp_form {P P' : Fin d → ℝ → 𝕄} (hPh : ∀ r s, (P r s).IsHermitian)
    (hPP : ∀ r r' s, P r s * P r' s = if r = r' then P r s else 0)
    (hsum : ∀ s, ∑ r, P r s = 1) (hP' : ∀ r s, HasDerivAt (P r) (P' r s) s)
    {Λ : ℝ → Fin d → ℝ} {p : Fin d} {k : ℤ} {T : ℝ} {A Zt : ℝ → 𝕄}
    (hPA : ∀ s ∈ Icc (0:ℝ) 1, ∀ r, P r s * A s = A s * single r r 1)
    (hZtd : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt Zt (-((phaseDiag T (aliasPhase Λ p k s) *
      (star (A s) * katoGen P P' s * A s) * phaseDiag T (fun r ↦ -aliasPhase Λ p k s r)) * Zt s)) s) :
    (∀ s ∈ Icc (0:ℝ) 1, HasDerivAt Zt (-(chirpMat T (fun l m s ↦ (star (A s) * katoGen P P' s * A s) l m)
      (fun l m s ↦ aliasPhase Λ p k s l - aliasPhase Λ p k s m) s * Zt s)) s) ∧
    ∀ s ∈ Icc (0:ℝ) 1, ∀ l, (star (A s) * katoGen P P' s * A s) l l = 0 := by
  refine ⟨fun s hs ↦ ?_, fun s hs l ↦ kato_frame_diag_zero hPh hPP hsum hP' (hPA s hs) l⟩
  rw [← phaseDiag_conj_eq_chirpMat T (fun s ↦ star (A s) * katoGen P P' s * A s) (aliasPhase Λ p k) s]
  exact hZtd s hs


/-- **The diagonal phases are irrelevant** (judge VERIFY14-20, LZ obligation 2): where the coupling `α` has zero
diagonal, `chirpMat` depends only on the off-diagonal phases. -/
theorem chirpMat_congr_offDiag {n : ℕ} {T : ℝ} {α : Fin n → Fin n → ℝ → ℂ} {Φ Ψ : Fin n → Fin n → ℝ → ℝ} {s : ℝ}
    (hdiag : ∀ l, α l l s = 0) (hoff : ∀ l m, l ≠ m → Φ l m s = Ψ l m s) :
    chirpMat T α Φ s = chirpMat T α Ψ s := by
  ext l m
  simp only [chirpMat, Matrix.of_apply]
  by_cases h : l = m
  · subst h; simp [hdiag]
  · rw [hoff l m h]

/-- The phase matrix `Φ` with its (irrelevant) diagonal replaced by `s²/2`, whose derivative `s` has the single
critical point `0` on `[0, 1]`, so that the critical-point bound of `lz_chirp_fold` holds on the diagonal. -/
def offDiagPhase {n : ℕ} (Φ : Fin n → Fin n → ℝ → ℝ) : Fin n → Fin n → ℝ → ℝ :=
  fun l m s ↦ if l = m then s ^ 2 / 2 else Φ l m s

/-- On the diagonal, `offDiagPhase Φ` has derivative `s` and second derivative `1`. -/
theorem hasDerivAt_offDiagPhase_diag {n : ℕ} (Φ : Fin n → Fin n → ℝ → ℝ) (l : Fin n) (s : ℝ) :
    HasDerivAt (offDiagPhase Φ l l) s s := by
  have h : offDiagPhase Φ l l = fun s : ℝ ↦ s ^ 2 / 2 := by funext s; simp [offDiagPhase]
  rw [h]
  simpa using ((hasDerivAt_pow 2 s).div_const 2)

/-- The critical-point bound of `lz_chirp_fold` on the diagonal of `offDiagPhase`: `c|s − 0| ≤ |s|` for `c ≤ 1`. -/
theorem offDiagPhase_diag_crit {c : ℝ} (hc1 : c ≤ 1) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    c * |s - 0| ≤ |s| := by
  rw [sub_zero]
  have := abs_nonneg s
  nlinarith [hs.1]

/-- **`lz_product_chirp_form` with the diagonal phases replaced by `s²/2`**: the fold's interaction-picture
propagator solves `Z̃' = −chirpMat T α (offDiagPhase Φ̃) Z̃` on `[0, 1]`, where `Φ̃_lm = a_l − a_m`. -/
theorem lz_product_chirp_form_offDiag {P P' : Fin d → ℝ → 𝕄} (hPh : ∀ r s, (P r s).IsHermitian)
    (hPP : ∀ r r' s, P r s * P r' s = if r = r' then P r s else 0)
    (hsum : ∀ s, ∑ r, P r s = 1) (hP' : ∀ r s, HasDerivAt (P r) (P' r s) s)
    {Λ : ℝ → Fin d → ℝ} {p : Fin d} {k : ℤ} {T : ℝ} {A Zt : ℝ → 𝕄}
    (hPA : ∀ s ∈ Icc (0:ℝ) 1, ∀ r, P r s * A s = A s * single r r 1)
    (hZtd : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt Zt (-((phaseDiag T (aliasPhase Λ p k s) *
      (star (A s) * katoGen P P' s * A s) * phaseDiag T (fun r ↦ -aliasPhase Λ p k s r)) * Zt s)) s) :
    ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt Zt (-(chirpMat T (fun l m s ↦ (star (A s) * katoGen P P' s * A s) l m)
      (offDiagPhase fun l m s ↦ aliasPhase Λ p k s l - aliasPhase Λ p k s m) s * Zt s)) s := by
  intro s hs
  obtain ⟨h1, h2⟩ := lz_product_chirp_form hPh hPP hsum hP' hPA hZtd
  rw [chirpMat_congr_offDiag (T := T) (s := s)
    (Φ := offDiagPhase fun l m s ↦ aliasPhase Λ p k s l - aliasPhase Λ p k s m)
    (Ψ := fun l m s ↦ aliasPhase Λ p k s l - aliasPhase Λ p k s m) (h2 s hs)
    (fun l m hlm ↦ by simp [offDiagPhase, hlm])]
  exact h1 s hs

end RoundedClocksExt.LZ
