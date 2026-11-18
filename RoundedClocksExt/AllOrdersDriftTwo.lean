/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Item (15b): the scalar identity behind `ω^{(2)} = ω`

normalform.tex prop:phi2diag computes the diagonal of the canonical second correction,
`(Φ₂)_pp = −H''_pp/24 − Σ_{q≠p} |H'_pq|² J(λ_p − λ_q)`, with
`J(x) = (x(2 + cos x) − 3 sin x) / (12 x² sin²(x/2))`. The identification of the order-2 drift numbers with those of
`thm:drift` at `φ = id` then reduces to the pointwise identity
`J(x) = 1/(12x) + (𝒩(x) + ¼cot²(x/2) − x⁻²)/x`, `𝒩(x) = (1 − (x/2)cot(x/2))/x²`, proved here (`phi2Kernel_eq`).
-/

@[expose] public section

namespace RoundedClocksExt

open Real

/-- The kernel `J` of the diagonal of `Φ₂` (normalform.tex prop:phi2diag). -/
noncomputable def phi2Kernel (x : ℝ) : ℝ :=
  (x * (2 + cos x) - 3 * sin x) / (12 * x ^ 2 * sin (x / 2) ^ 2)

/-- The drift kernel `𝒩(x) = (1 − (x/2)cot(x/2))/x²` of `thm:drift`. -/
noncomputable def driftKernelN (x : ℝ) : ℝ :=
  (1 - x / 2 * (cos (x / 2) / sin (x / 2))) / x ^ 2

/-- Pointwise identity `J(x) = 1/(12x) + (𝒩(x) + ¼cot²(x/2) − x⁻²)/x` for `x ∉ 2πℤ`. -/
theorem phi2Kernel_eq {x : ℝ} (hx : x ≠ 0) (hs : sin (x / 2) ≠ 0) :
    phi2Kernel x = 1 / (12 * x) +
      (driftKernelN x + (cos (x / 2) / sin (x / 2)) ^ 2 / 4 - 1 / x ^ 2) / x := by
  have h2 : x = 2 * (x / 2) := by ring
  have hc : cos x = cos (x / 2) ^ 2 - sin (x / 2) ^ 2 := by
    rw [h2, cos_two_mul]; ring_nf; linear_combination sin_sq_add_cos_sq (x * (1 / 2))
  have hsn : sin x = 2 * sin (x / 2) * cos (x / 2) := by rw [h2, sin_two_mul]; ring_nf
  have hp := sin_sq_add_cos_sq (x / 2)
  unfold phi2Kernel driftKernelN
  rw [hc, hsn]
  field_simp
  linear_combination (-16 * x ^ 2) * hp
end RoundedClocksExt
