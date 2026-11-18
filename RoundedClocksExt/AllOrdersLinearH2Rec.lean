/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersLinearDiagNat
public import RoundedClocksExt.AllOrdersNonAliased
public import RoundedClocksExt.AllOrdersLinearExplicit

/-!
# Target H2: an independently defined linear recursion for every `Φ_m`, with a local diagonal rule

`linear-identity.tex`, thm:H2rec. A functional is a map from families `H : ℝ → 𝕄` to matrices (the value at time `0`;
other times by translation). The recursion `psiRec` is defined without reference to the canonical corrections.
Order `m` reads only the functionals of orders `1, …, m − 1` (and their time derivatives):

* the right side `R_m = δ_{m,1} S(A) H′ − (e^{iA/2} ρ_m(½) − e^{−iA/2} ρ_m(−½))` (`rhsR`), `A = ad_{H(0)}`, where
  `ρ_m` (`vLow`) contains `H^{(m)}` and the derivatives `Ψ_l^{(m−l)}` of the lower orders;
* the transition step (`trPart`): `Σ_{q ≠ r} P_q R_m P_r / (2i sin((λ_q − λ_r)/2))`;
* the derivative of each diagonal coefficient (`Gfun`): `tr(P_p′ · transition part) − tr(P_p σ_m)`, with `σ_m`
  (`vLow2`) again built from `H` and the lower orders only;
* the diagonal step (`diagRule`): `φ_p = −Σ_{r ≤ m} β_r D^r f^{r+1} G_p`, where `D` is the derivative along translation
  and `f` the derivative along `x ↦ x − t x²/2`: a finite composition of derivatives, no integral, no flat point;
* `Ψ_m = transition part + Σ_p φ_p P_p` (`psiStep`, `psiRec`).

Every step is linear in the lower-order functionals. **Main theorem** (`psiRec_eq_PhiOn`): for every family that is
`C^∞` on `ℝ`, Hermitian with simple spectrum and non-aliased at every point, `psiRec m H = Φ_m[H](0)` for every
`m ≥ 1`; by translation (`psiRec_eq_PhiOn_at`) `psiRec m (H(· + s)) = Φ_m[H](s)` at every `s`.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator Topology ContDiff
open Complex Set Real Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.PaperProof

noncomputable section

namespace RoundedClocksExt.H2

variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## The recursion -/

/-- The time-`s` values of a table of functionals along `H`. -/
def famOf (Ψ : ℕ → (ℝ → 𝕄) → 𝕄) (H : ℝ → 𝕄) : ℕ → ℝ → 𝕄 := fun l s ↦ Ψ l (fun x ↦ H (x + s))

/-- The right side `R_m` of the order-`m` identity, from `H` and the lower orders. -/
def rhsR (Ψ : ℕ → (ℝ → 𝕄) → 𝕄) (m : ℕ) (H : ℝ → 𝕄) : 𝕄 :=
  (if m = 1 then cellAvg (H 0) (deriv H 0) else 0)
    - (conjH (H 0) (vLow H (famOf Ψ H) m 0 (1 / 2)) (1 / 2)
        - conjH (H 0) (vLow H (famOf Ψ H) m 0 (-1 / 2)) (-1 / 2))

open Classical in
/-- **The transition step**: `Σ_{q ≠ r} P_q R_m P_r / (2i sin((λ_q − λ_r)/2))`. -/
def trPart (Ψ : ℕ → (ℝ → 𝕄) → 𝕄) (m : ℕ) (H : ℝ → 𝕄) : 𝕄 :=
  if h : (H 0).IsHermitian then
    ∑ q, ∑ r, (if q = r then (0 : ℂ) else
      (2 * I * (Real.sin ((h.eigenvalues q - h.eigenvalues r) / 2) : ℂ))⁻¹) •
        (eigProj h q * rhsR Ψ m H * eigProj h r)
  else 0

/-- `σ_m(½) − σ_m(−½)`, from `H` and the lower orders. -/
def lowDiag (Ψ : ℕ → (ℝ → 𝕄) → 𝕄) (m : ℕ) (H : ℝ → 𝕄) : 𝕄 :=
  vLow2 H (famOf Ψ H) m 0 (1 / 2) - vLow2 H (famOf Ψ H) m 0 (-1 / 2)

open Classical in
/-- The derivative of the `p`-th diagonal coefficient, from the lower orders:
`tr(P_p′ · transition part) − tr(P_p σ_m)`, times the identity. -/
def Gfun (Ψ : ℕ → (ℝ → 𝕄) → 𝕄) (m : ℕ) (p : Fin d) (H : ℝ → 𝕄) : 𝕄 :=
  if NatQ.Adm QD H then
    (trace (deriv (fun τ ↦ eigProjF (H τ) p) 0 * trPart Ψ m H) - trace (eigProjF (H 0) p * lowDiag Ψ m H))
      • (1 : 𝕄)
  else 0

/-- `β_r = 2^{r+1}(2m − r − 1)!/((r+1)!(2m)!)`. -/
def betaC (m r : ℕ) : ℝ :=
  (2 : ℝ) ^ (r + 1) * ((2 * m - r - 1).factorial : ℝ) / (((r + 1).factorial : ℝ) * ((2 * m).factorial : ℝ))

/-- `D`: derivative along translation, on raw functionals. -/
def opD : ((ℝ → 𝕄) → 𝕄) → (ℝ → 𝕄) → 𝕄 := NatQ.natOp QD (fun p ↦ p.2 + p.1) 0

/-- `f`: derivative along `x ↦ x − t x²/2`, on raw functionals. -/
def opF : ((ℝ → 𝕄) → 𝕄) → (ℝ → 𝕄) → 𝕄 := NatQ.natOp QD (fun p ↦ p.2 - p.1 * (p.2 ^ 2 / 2)) 0

/-- **The diagonal step**: `φ_p = −Σ_{r ≤ m} β_r D^r f^{r+1} G_p`. -/
def diagRule (Ψ : ℕ → (ℝ → 𝕄) → 𝕄) (m : ℕ) (p : Fin d) (H : ℝ → 𝕄) : 𝕄 :=
  -∑ r ∈ Finset.range (m + 1), betaC m r • (opD^[r] (opF^[r + 1] (Gfun Ψ m p))) H

open Classical in
/-- One order: transition part plus `Σ_p φ_p P_p` (zero off admissible families). -/
def psiStep [NeZero d] (m : ℕ) (Ψ : ℕ → (ℝ → 𝕄) → 𝕄) (H : ℝ → 𝕄) : 𝕄 :=
  if NatQ.Adm QD H then trPart Ψ m H + ∑ p, (diagRule Ψ m p H) 0 0 • eigProjF (H 0) p else 0

open Classical in
/-- **The recursion.** `psiRec m` reads only `psiRec l` for `l < m`. -/
def psiRec [NeZero d] (m : ℕ) : (ℝ → 𝕄) → 𝕄 :=
  if m = 0 then fun _ ↦ 0
  else psiStep m (fun l ↦ if h : l < m then psiRec l else fun _ ↦ 0)
termination_by m
decreasing_by exact h

/-! ## Order `m` only reads lower orders -/

theorem vLow_congr {Ψ Ψ' : ℕ → (ℝ → 𝕄) → 𝕄} {m : ℕ} (hΨ : ∀ l, 1 ≤ l → l < m → Ψ l = Ψ' l)
    (H : ℝ → 𝕄) (τ : ℝ) : vLow H (famOf Ψ H) m 0 τ = vLow H (famOf Ψ' H) m 0 τ := by
  unfold vLow
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hl
  have : famOf Ψ H l = famOf Ψ' H l := by
    funext s; simp only [famOf, hΨ l h1 (by omega)]
  rw [this]

theorem vLow2_congr {Ψ Ψ' : ℕ → (ℝ → 𝕄) → 𝕄} {m : ℕ} (hΨ : ∀ l, 1 ≤ l → l < m → Ψ l = Ψ' l)
    (H : ℝ → 𝕄) (τ : ℝ) : vLow2 H (famOf Ψ H) m 0 τ = vLow2 H (famOf Ψ' H) m 0 τ := by
  unfold vLow2
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hl
  have : famOf Ψ H l = famOf Ψ' H l := by
    funext s; simp only [famOf, hΨ l h1 (by omega)]
  rw [this]

theorem psiStep_congr [NeZero d] {Ψ Ψ' : ℕ → (ℝ → 𝕄) → 𝕄} {m : ℕ}
    (hΨ : ∀ l, 1 ≤ l → l < m → Ψ l = Ψ' l) : psiStep m Ψ = psiStep m Ψ' := by
  have hR : ∀ H, rhsR Ψ m H = rhsR Ψ' m H := fun H ↦ by
    simp only [rhsR, vLow_congr hΨ H]
  have hT : ∀ H, trPart Ψ m H = trPart Ψ' m H := fun H ↦ by
    simp only [trPart, hR H]
  have hL : ∀ H, lowDiag Ψ m H = lowDiag Ψ' m H := fun H ↦ by
    simp only [lowDiag, vLow2_congr hΨ H]
  have hG : ∀ p, Gfun Ψ m p = Gfun Ψ' m p := fun p ↦ funext fun H ↦ by
    simp only [Gfun, hT H, hL H]
  have hD : ∀ p H, diagRule Ψ m p H = diagRule Ψ' m p H := fun p H ↦ by
    simp only [diagRule, hG p]
  funext H
  simp only [psiStep, hT H, hD]

theorem psiRec_eq_step [NeZero d] {m : ℕ} (hm : m ≠ 0) :
    psiRec (d := d) m = psiStep m (fun l ↦ if l < m then psiRec l else fun _ ↦ 0) := by
  rw [psiRec, if_neg hm]
  congr 1

/-! ## Linear algebra in the eigenbasis -/

theorem single_eq_smul_one (q r : Fin d) (c : ℂ) : single q r c = c • (single q r 1 : 𝕄) := by
  ext i j
  by_cases hi : i = q <;> by_cases hj : j = r <;> simp [single_apply, hi, hj]

theorem eigProj_sandwich {M : 𝕄} (h : M.IsHermitian) (q r : Fin d) (Y : 𝕄) :
    eigProj h q * Y * eigProj h r =
      (star (h.eigenvectorUnitary : 𝕄) * Y * (h.eigenvectorUnitary : 𝕄)) q r •
        ((h.eigenvectorUnitary : 𝕄) * single q r 1 * star (h.eigenvectorUnitary : 𝕄)) := by
  set U : 𝕄 := (h.eigenvectorUnitary : 𝕄)
  unfold eigProj
  have e : U * single q q 1 * star U * Y * (U * single r r 1 * star U) =
      U * (single q q 1 * (star U * Y * U) * single r r 1) * star U := by
    simp only [Matrix.mul_assoc]
  rw [e, single_mul_mul_single, one_mul, mul_one, single_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul]

theorem trace_eigProj_mul {M : 𝕄} (h : M.IsHermitian) (p : Fin d) (Y : 𝕄) :
    trace (eigProj h p * Y) = (star (h.eigenvectorUnitary : 𝕄) * Y * (h.eigenvectorUnitary : 𝕄)) p p := by
  set U : 𝕄 := (h.eigenvectorUnitary : 𝕄)
  unfold eigProj
  rw [show U * single p p 1 * star U * Y = U * (single p p 1 * (star U * Y)) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_mul_comm, Killing.trace_mul_single]

theorem eigProj_sandwich_self {M : 𝕄} (h : M.IsHermitian) (p : Fin d) (Y : 𝕄) :
    eigProj h p * Y * eigProj h p = trace (eigProj h p * Y) • eigProj h p := by
  rw [eigProj_sandwich, trace_eigProj_mul]
  rfl

theorem eigProj_mul_eigProj {M : 𝕄} (h : M.IsHermitian) (p q : Fin d) :
    eigProj h p * eigProj h q = if p = q then eigProj h p else 0 :=
  (Killing.Resolution.ofHermitian h).mul_P p q

theorem sum_eigProj_sandwich {M : 𝕄} (h : M.IsHermitian) (Y : 𝕄) :
    ∑ q, ∑ r, eigProj h q * Y * eigProj h r = Y :=
  (Killing.Resolution.ofHermitian h).sum_block Y

theorem sin_half_ne_zero_of_QD {M : 𝕄} (hQ : QD M) (h : M.IsHermitian) {q r : Fin d} (hqr : q ≠ r) :
    Real.sin ((h.eigenvalues q - h.eigenvalues r) / 2) ≠ 0 := by
  obtain ⟨⟨h', hsim⟩, hu⟩ := hQ
  have hNA := (isUnit_cellAvgL_iff_nonAliased h).mp hu
  intro h0
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h0
  have hne : h.eigenvalues q - h.eigenvalues r ≠ 0 := sub_ne_zero.mpr (hsim q r hqr)
  have hn0 : n ≠ 0 := by
    rintro rfl
    apply hne
    simp at hn
    linarith
  exact hNA q r n hn0 (by linarith)

theorem sum_ite_ne_add {M : Type*} [AddCommGroup M] (X : Fin d → M) (q : Fin d) :
    (∑ r, if q = r then 0 else X r) + X q = ∑ r, X r := by
  have h1 : ∀ r, (if q = r then (0 : M) else X r) = X r - (if q = r then X r else 0) := fun r ↦ by
    split_ifs <;> simp
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, sub_add_cancel]

/-! ## The canonical corrections satisfy one step of the recursion -/

open Classical in
/-- The canonical corrections as a table of functionals (zero off admissible families). -/
def PhiT (l : ℕ) (H : ℝ → 𝕄) : 𝕄 := if NatQ.Adm QD H then PhiOn univ H l 0 else 0

theorem famOf_PhiT {H : ℝ → 𝕄} (hH : NatQ.Adm QD H) : famOf (PhiT (d := d)) H = PhiOn univ H := by
  funext l s
  simp only [famOf, PhiT, if_pos (hH.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ ↦ x + s)))]
  rw [PhiOn_comp_add H s l 0, zero_add]

theorem trPart_PhiT [NeZero d] {m : ℕ} (hm : 1 ≤ m) {H : ℝ → 𝕄} (hH : NatQ.Adm QD H) (h : (H 0).IsHermitian) :
    trPart (PhiT (d := d)) m H = ∑ q, ∑ r, if q = r then 0 else eigProj h q * PhiOn univ H m 0 * eigProj h r := by
  rw [trPart, dif_pos h]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hqr : q = r
  · rw [if_pos hqr, if_pos hqr, zero_smul]
  rw [if_neg hqr, if_neg hqr, eigProj_sandwich, eigProj_sandwich, smul_smul]
  congr 1
  have hherm : ∀ s, (H s).IsHermitian := fun s ↦ (hH.2 s).1.1
  have hsin := sin_half_ne_zero_of_QD (hH.2 0) h hqr
  have hE := PhiOn_entry_eq_div hH.1 hherm (fun s ↦ (hH.2 s).2) hm 0 (Unitary.coe_star_mul_self _)
    (Unitary.coe_mul_star_self _) (eigen_decomp_of_isHermitian h) hsin
  rw [hE, rhsR, famOf_PhiT hH]
  exact inv_mul_eq_div _ _

theorem trace_deriv_mul_PhiOn [NeZero d] {m : ℕ} (hm : 1 ≤ m) (p : Fin d) {H : ℝ → 𝕄} (hH : NatQ.Adm QD H) :
    trace (deriv (fun τ ↦ eigProjF (H τ) p) 0 * PhiOn univ H m 0)
      = trace (deriv (fun τ ↦ eigProjF (H τ) p) 0 * trPart (PhiT (d := d)) m H) := by
  have h : (H 0).IsHermitian := (hH.2 0).1.1
  have hdec : PhiOn univ H m 0 = trPart (PhiT (d := d)) m H +
      ∑ q, eigProj h q * PhiOn univ H m 0 * eigProj h q := by
    rw [trPart_PhiT hm hH h, ← Finset.sum_add_distrib]
    conv_lhs => rw [← sum_eigProj_sandwich h (PhiOn univ H m 0)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    exact (sum_ite_ne_add (fun r ↦ eigProj h q * PhiOn univ H m 0 * eigProj h r) q).symm
  conv_lhs => rw [hdec]
  rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_sum, Matrix.trace_sum]
  have hPs : ContDiff ℝ ∞ (fun τ ↦ eigProjF (H τ) p) := contDiff_eigProjF_comp hH.1 (fun s ↦ (hH.2 s).1) p
  have hidem : ∀ τ, eigProjF (H τ) p * eigProjF (H τ) p = eigProjF (H τ) p := fun τ ↦ by
    rw [eigProjF_of_herm (hH.2 τ).1.1, eigProj_mul_eigProj, if_pos rfl]
  have hz : ∀ q, trace (deriv (fun τ ↦ eigProjF (H τ) p) 0 * (eigProj h q * PhiOn univ H m 0 * eigProj h q)) = 0 := by
    intro q
    refine trace_deriv_idem_mul (hPs.differentiable (by simp)) hidem 0 ?_
    show eigProjF (H 0) p * _ = _ * eigProjF (H 0) p
    rw [eigProjF_of_herm h]
    have e1 : eigProj h p * (eigProj h q * PhiOn univ H m 0 * eigProj h q) =
        (eigProj h p * eigProj h q) * PhiOn univ H m 0 * eigProj h q := by simp only [Matrix.mul_assoc]
    have e2 : eigProj h q * PhiOn univ H m 0 * eigProj h q * eigProj h p =
        eigProj h q * PhiOn univ H m 0 * (eigProj h q * eigProj h p) := by simp only [Matrix.mul_assoc]
    rw [e1, e2, eigProj_mul_eigProj, eigProj_mul_eigProj]
    by_cases hpq : p = q
    · subst hpq; simp
    · rw [if_neg hpq, if_neg (Ne.symm hpq)]; simp
  simp only [hz, Finset.sum_const_zero, add_zero]

theorem Gfun_PhiT [NeZero d] {m : ℕ} (hm : 1 ≤ m) (p : Fin d) :
    Gfun (PhiT (d := d)) m p = (NatQ.natD (diagN (d := d) m p)).1 := by
  funext H
  by_cases hH : NatQ.Adm QD H
  · rw [natD_diagN_apply hm p hH, Gfun, if_pos hH, trace_deriv_mul_PhiOn hm p hH, lowDiag, famOf_PhiT hH]
  · rw [Gfun, if_neg hH, NatQ.natD_not _ hH]

theorem natD_iter_val (r : ℕ) (w : NatQ.natSub (QD (d := d))) : (NatQ.natD^[r] w).1 = opD^[r] w.1 := by
  induction r generalizing w with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]; rfl

theorem natF_iter_val (r : ℕ) (w : NatQ.natSub (QD (d := d))) : (NatQ.natF^[r] w).1 = opF^[r] w.1 := by
  induction r generalizing w with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]; rfl

theorem diagRule_PhiT [NeZero d] {m : ℕ} (hm : 1 ≤ m) (p : Fin d) (H : ℝ → 𝕄) :
    diagRule (PhiT (d := d)) m p H = diagF m p H := by
  have h := congrArg (fun w : NatQ.natSub (QD (d := d)) ↦ w.1 H) (diagN_local_antideriv (d := d) hm p)
  simp only [diagN_val, Submodule.coe_neg, Pi.neg_apply, Submodule.coe_sum, Finset.sum_apply,
    Submodule.coe_smul, Pi.smul_apply] at h
  rw [h, diagRule, Gfun_PhiT hm p]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [natD_iter_val, natF_iter_val]
  rfl

theorem psiStep_PhiT [NeZero d] {m : ℕ} (hm : 1 ≤ m) {H : ℝ → 𝕄} (hH : NatQ.Adm QD H) :
    psiStep m (PhiT (d := d)) H = PhiOn univ H m 0 := by
  have h : (H 0).IsHermitian := (hH.2 0).1.1
  rw [psiStep, if_pos hH]
  have hdiag : ∀ p, (diagRule (PhiT (d := d)) m p H) 0 0 • eigProjF (H 0) p
      = eigProj h p * PhiOn univ H m 0 * eigProj h p := by
    intro p
    rw [diagRule_PhiT hm p H, diagF_of_adm m p hH, eigProj_sandwich_self, eigProjF_of_herm h]
    simp
  simp only [hdiag]
  rw [trPart_PhiT hm hH h, ← Finset.sum_add_distrib]
  conv_rhs => rw [← sum_eigProj_sandwich h (PhiOn univ H m 0)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  exact sum_ite_ne_add (fun r ↦ eigProj h q * PhiOn univ H m 0 * eigProj h r) q

/-! ## The main theorem -/

/-- **The linear recursion computes the canonical corrections (thm:H2rec).** For every `m ≥ 1` and every family that
is `C^∞` on `ℝ`, Hermitian with simple spectrum and non-aliased at every point,
`psiRec m H = Φ_m[H](0)`. -/
theorem psiRec_eq_PhiT [NeZero d] : ∀ m, 1 ≤ m → psiRec (d := d) m = PhiT m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rw [psiRec_eq_step (by omega)]
    rw [psiStep_congr (Ψ' := PhiT) fun l hl1 hlm ↦ by rw [if_pos hlm, ih l hlm hl1]]
    funext H
    by_cases hH : NatQ.Adm QD H
    · rw [psiStep_PhiT hm hH, PhiT, if_pos hH]
    · rw [psiStep, if_neg hH, PhiT, if_neg hH]

theorem psiRec_eq_PhiOn [NeZero d] {m : ℕ} (hm : 1 ≤ m) {H : ℝ → 𝕄} (hH : ContDiff ℝ ∞ H)
    (hQ : ∀ s, SimpleHerm (H s)) (hunit : ∀ s, IsUnit (cellAvgL (H s))) :
    psiRec m H = PhiOn univ H m 0 := by
  rw [psiRec_eq_PhiT m hm, PhiT, if_pos ⟨hH, fun s ↦ ⟨hQ s, hunit s⟩⟩]

/-- **At every time.** `psiRec m (H(· + s)) = Φ_m[H](s)`. -/
theorem psiRec_eq_PhiOn_at [NeZero d] {m : ℕ} (hm : 1 ≤ m) {H : ℝ → 𝕄} (hH : ContDiff ℝ ∞ H)
    (hQ : ∀ s, SimpleHerm (H s)) (hunit : ∀ s, IsUnit (cellAvgL (H s))) (s : ℝ) :
    psiRec m (fun x ↦ H (x + s)) = PhiOn univ H m s := by
  rw [psiRec_eq_PhiOn (H := fun x ↦ H (x + s)) hm (hH.comp (contDiff_id.add contDiff_const)) (fun x ↦ hQ _)
    (fun x ↦ hunit _), PhiOn_comp_add H s m 0, zero_add]

end RoundedClocksExt.H2
