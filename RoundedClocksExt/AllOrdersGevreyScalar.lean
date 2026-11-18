/-
Copyright (c) 2026 Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Jarret
-/
module
public import RoundedClocksExt.AllOrdersGevreyComplex

/-!
# Gevrey bounds for the corrections: the majorant sequence is geometric

`gevNu_geom`: for `γ, κ ≥ 1`, `c ≥ 0` there are `Y, x > 0` with `νₙ xⁿ ≤ Y` for all `n`
(`ν = gevNu γ c κ`, the majorant sequence of `PhiC_gevrey`).

Proof (the majorant form of the analytic implicit function theorem). Put `θ = e/2`, `t = θx ≤ ½`,
`S_N = Σ_{l=1}^{N} νₗ xˡ`. With `g = gevG γ c ν|_{l ≤ N}` and `G = Σ_{m=1}^{N+1} g_m x^m`:
* `G ≤ γ S_N + 2γt(c + S_N)` (`gevG_sum_le`: the `l = m` terms give `γ S_N`, the rest a geometric tail);
* `Σ_{q ≤ N+1} D_q(g) x^q ≤ 1/(1 - G)` (`dysonMaj_partial_sum_le`);
* `ν_q = κ D_q(g|_{l<q})` and `D_q(g|_{l<q}) = D_q(g) - γ ν_q [q ≤ N]` (`dysonMaj_add_last`): the self-coupling
  `γν_q` of `Φ_q` in `c_q` is exactly what Definition 1 removes (`Φ_q = 0` in `c_q`);
hence `S_{N+1} = κ(Σ_{q=1}^{N+1} D_q(g) x^q - γ S_N) ≤ κ(1/(1-G) - 1 - γS_N)`, which is `≤ Y` once `S_N ≤ Y` for
`Y = 1/(8κγ²)` and `x` small.
-/

@[expose] public section

open scoped BigOperators
open Set Real

noncomputable section

namespace RoundedClocksExt

/-- `D_{p+1}` changes by `a` when only `g_{p+1}` changes by `a`. -/
theorem dysonMaj_add_last {g g' : ℕ → ℝ} {p : ℕ} (h1 : ∀ m, 1 ≤ m → m ≤ p → g' m = g m) (a : ℝ)
    (h2 : g' (p + 1) = g (p + 1) + a) : dysonMaj g' (p + 1) = dysonMaj g (p + 1) + a := by
  rw [dysonMaj_succ, dysonMaj_succ, Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self,
    dysonMaj_zero, dysonMaj_zero, h2]
  have hs : ∑ m ∈ Finset.range p, g' (m + 1) * dysonMaj g' (p - m) =
      ∑ m ∈ Finset.range p, g (m + 1) * dysonMaj g (p - m) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' := Finset.mem_range.mp hm
    rw [h1 (m + 1) (by omega) (by omega),
      dysonMaj_congr (Q := p) (fun k hk1 hk2 ↦ h1 k hk1 hk2) (p - m) (by omega)]
  rw [hs]
  ring

/-- The truncation `ν|_{l ≤ k}`. -/
def gevTrunc (ν : ℕ → ℝ) (k : ℕ) : ℕ → ℝ := fun l ↦ if l < k + 1 then ν l else 0

theorem gevG_trunc_eq {γ c : ℝ} {ν : ℕ → ℝ} {p N : ℕ} (hpN : p ≤ N) {m : ℕ} (hm : m ≤ p) :
    gevG γ c (gevTrunc ν N) m = gevG γ c (gevTrunc ν p) m := by
  unfold gevG
  congr 2
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' := (Finset.mem_Icc.mp hl).2
  simp only [gevTrunc, show l < N + 1 by omega, show l < p + 1 by omega, if_true]

theorem gevG_trunc_last {γ c : ℝ} {ν : ℕ → ℝ} {p N : ℕ} (hpN : p ≤ N) :
    gevG γ c (gevTrunc ν N) (p + 1) = gevG γ c (gevTrunc ν p) (p + 1) + γ * gevTrunc ν N (p + 1) := by
  unfold gevG
  rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
  have hs : ∑ l ∈ Finset.Icc 1 p, (Real.exp 1 / 2) ^ (p + 1 - l) / (p + 1 - l).factorial *
        gevTrunc ν N l =
      ∑ l ∈ Finset.Icc 1 p, (Real.exp 1 / 2) ^ (p + 1 - l) / (p + 1 - l).factorial *
        gevTrunc ν p l := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' := (Finset.mem_Icc.mp hl).2
    simp only [gevTrunc, show l < N + 1 by omega, show l < p + 1 by omega, if_true]
  rw [hs]
  simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
  have : gevTrunc ν p (p + 1) = 0 := by simp [gevTrunc]
  rw [this]
  ring

/-- `1/(1-t) ≤ 1 + 2t` for `0 ≤ t ≤ ½`. -/
theorem one_div_one_sub_le {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) : 1 / (1 - t) ≤ 1 + 2 * t := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- **The generator sum:** `Σ_{m=1}^{N+1} g_m x^m ≤ γ S_N + 2γt(c + S_N)`, `t = (e/2)x ≤ ½`. -/
theorem gevG_sum_le {γ c : ℝ} (hγ : 0 ≤ γ) (hc : 0 ≤ c) {ν : ℕ → ℝ} (hν : ∀ l, 0 ≤ ν l) {x : ℝ}
    (hx : 0 ≤ x) (ht : Real.exp 1 / 2 * x ≤ 1 / 2) (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 (N + 1), gevG γ c (gevTrunc ν N) m * x ^ m ≤
      γ * (∑ l ∈ Finset.Icc 1 N, ν l * x ^ l) +
        2 * γ * (Real.exp 1 / 2 * x) * (c + ∑ l ∈ Finset.Icc 1 N, ν l * x ^ l) := by
  set θ := Real.exp 1 / 2 with hθ
  set t := θ * x with htdef
  have hθ0 : 0 ≤ θ := by positivity
  have ht0 : 0 ≤ t := mul_nonneg hθ0 hx
  set S := ∑ l ∈ Finset.Icc 1 N, ν l * x ^ l with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun l _ ↦ mul_nonneg (hν l) (pow_nonneg hx l)
  have hνt : ∀ l, 0 ≤ gevTrunc ν N l := fun l ↦ by
    unfold gevTrunc; split_ifs
    · exact hν l
    · exact le_rfl
  -- the geometric tail `Σ_{k=a}^{b} t^k ≤ t^a/(1-t)`
  have hgeom : ∀ a b : ℕ, ∑ k ∈ Finset.Ico a b, t ^ k ≤ t ^ a / (1 - t) := fun a b ↦
    geom_sum_Ico_le_of_lt_one ht0 (by linarith)
  -- the `c` part
  have hcpart : ∑ m ∈ Finset.Icc 1 (N + 1), c * θ ^ m * x ^ m ≤ c * (2 * t) := by
    have : ∑ m ∈ Finset.Icc 1 (N + 1), c * θ ^ m * x ^ m =
        c * ∑ m ∈ Finset.Ico 1 (N + 2), t ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr (by ext m; simp [Finset.mem_Icc, Finset.mem_Ico]; omega) fun m _ ↦ ?_
      rw [htdef, mul_pow]; ring
    rw [this]
    refine mul_le_mul_of_nonneg_left ((hgeom 1 (N + 2)).trans ?_) hc
    rw [pow_one, div_le_iff₀ (by linarith)]
    nlinarith
  -- the `ν` part: `Σ_m Σ_{l ≤ m} θ^{m-l}/(m-l)! νₗ x^m ≤ (1 + 2t) S`
  have hνpart : ∑ m ∈ Finset.Icc 1 (N + 1), ∑ l ∈ Finset.Icc 1 m,
        θ ^ (m - l) / (m - l).factorial * gevTrunc ν N l * x ^ m ≤ (1 + 2 * t) * S := by
    -- drop the factorials and swap the sums
    have h1 : ∀ m ∈ Finset.Icc 1 (N + 1), ∀ l ∈ Finset.Icc 1 m,
        θ ^ (m - l) / (m - l).factorial * gevTrunc ν N l * x ^ m ≤
          t ^ (m - l) * (gevTrunc ν N l * x ^ l) := by
      intro m _ l hl
      have hlm := (Finset.mem_Icc.mp hl).2
      have hf : (1 : ℝ) ≤ (m - l).factorial := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hx' : x ^ m = x ^ (m - l) * x ^ l := by rw [← pow_add]; congr 1; omega
      rw [hx', htdef, mul_pow]
      have h0 : 0 ≤ θ ^ (m - l) * x ^ (m - l) * (gevTrunc ν N l * x ^ l) :=
        mul_nonneg (mul_nonneg (pow_nonneg hθ0 _) (pow_nonneg hx _))
          (mul_nonneg (hνt l) (pow_nonneg hx l))
      calc θ ^ (m - l) / (m - l).factorial * gevTrunc ν N l * (x ^ (m - l) * x ^ l)
          = (θ ^ (m - l) * x ^ (m - l) * (gevTrunc ν N l * x ^ l)) / (m - l).factorial := by ring
        _ ≤ θ ^ (m - l) * x ^ (m - l) * (gevTrunc ν N l * x ^ l) :=
            div_le_self h0 hf
    refine (Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum (h1 m hm)).trans ?_
    rw [Finset.sum_comm' (t' := Finset.Icc 1 (N + 1)) (s' := fun l ↦ Finset.Icc l (N + 1))
      (h := by
        intro m l; simp only [Finset.mem_Icc]
        constructor <;> rintro ⟨h1, h2⟩ <;> omega)]
    -- `Σ_{m=l}^{N+1} t^{m-l} ≤ 1/(1-t) ≤ 1 + 2t`; the `l = N+1` term vanishes
    have h2 : ∀ l ∈ Finset.Icc 1 (N + 1), ∑ m ∈ Finset.Icc l (N + 1), t ^ (m - l) *
        (gevTrunc ν N l * x ^ l) ≤ (1 + 2 * t) * (gevTrunc ν N l * x ^ l) := by
      intro l hl
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hνt l) (pow_nonneg hx l))
      have : ∑ m ∈ Finset.Icc l (N + 1), t ^ (m - l) = ∑ k ∈ Finset.Ico 0 (N + 2 - l), t ^ k := by
        refine Finset.sum_bij' (fun m _ ↦ m - l) (fun k _ ↦ k + l) ?_ ?_ ?_ ?_ ?_
        · intro m hm; simp only [Finset.mem_Icc, Finset.mem_Ico] at hm ⊢; omega
        · intro k hk; simp only [Finset.mem_Icc, Finset.mem_Ico] at hk ⊢
          have := (Finset.mem_Icc.mp hl); omega
        · intro m hm; simp only [Finset.mem_Icc] at hm; show m - l + l = m; omega
        · intro k _; show k + l - l = k; omega
        · intro m _; rfl
      rw [this]
      refine (hgeom 0 _).trans ?_
      rw [pow_zero]
      exact one_div_one_sub_le ht0 (by rw [htdef]; exact ht)
    refine (Finset.sum_le_sum h2).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (by linarith)
    rw [Finset.sum_Icc_succ_top (by omega)]
    simp only [gevTrunc, lt_irrefl, if_false, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' := (Finset.mem_Icc.mp hl).2
    simp only [show l < N + 1 by omega, if_true]
  -- assemble
  unfold gevG
  calc ∑ m ∈ Finset.Icc 1 (N + 1), γ * (c * θ ^ m + ∑ l ∈ Finset.Icc 1 m,
          θ ^ (m - l) / (m - l).factorial * gevTrunc ν N l) * x ^ m
      = γ * (∑ m ∈ Finset.Icc 1 (N + 1), c * θ ^ m * x ^ m) +
          γ * ∑ m ∈ Finset.Icc 1 (N + 1), ∑ l ∈ Finset.Icc 1 m,
            θ ^ (m - l) / (m - l).factorial * gevTrunc ν N l * x ^ m := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
        congr 1
        · ring
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    _ ≤ γ * (c * (2 * t)) + γ * ((1 + 2 * t) * S) := by gcongr
    _ = γ * S + 2 * γ * t * (c + S) := by ring

/-- The partial sums `S_N = Σ_{l=1}^{N} νₗ xˡ` stay below `Y = 1/(8κγ²)` for `x` small. -/
theorem gevNu_geom {γ c κ : ℝ} (hγ : 1 ≤ γ) (hc : 0 ≤ c) (hκ : 1 ≤ κ) :
    ∃ Y x : ℝ, 0 < Y ∧ 0 < x ∧ ∀ n, gevNu γ c κ n * x ^ n ≤ Y := by
  set ν := gevNu γ c κ with hνdef
  have hγ0 : 0 < γ := by linarith
  have hκ0 : 0 < κ := by linarith
  have hν0 : ∀ l, 0 ≤ ν l := gevNu_nonneg hγ0.le hc hκ0.le
  set θ := Real.exp 1 / 2 with hθ
  have hθ0 : 0 < θ := by positivity
  set Y := 1 / (8 * κ * γ ^ 2) with hYdef
  have hY0 : 0 < Y := by positivity
  set r := min (1 / (8 * κ * γ)) (Y / (4 * κ)) with hrdef
  have hr0 : 0 < r := lt_min (by positivity) (by positivity)
  have hr1 : r ≤ 1 / (8 * κ * γ) := min_le_left _ _
  have hr2 : r ≤ Y / (4 * κ) := min_le_right _ _
  set x := min (1 / (2 * θ)) (r / (2 * γ * θ * (c + Y) + 1)) with hxdef
  have hden : 0 < 2 * γ * θ * (c + Y) + 1 := by positivity
  have hx0 : 0 < x := lt_min (by positivity) (by positivity)
  have ht : θ * x ≤ 1 / 2 := by
    have : x ≤ 1 / (2 * θ) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hR : 2 * γ * (θ * x) * (c + Y) ≤ r := by
    have : x ≤ r / (2 * γ * θ * (c + Y) + 1) := min_le_right _ _
    rw [le_div_iff₀ hden] at this
    nlinarith
  have hγY : γ * Y = 1 / (8 * κ * γ) := by rw [hYdef]; field_simp
  have hκγ : 1 ≤ κ * γ := by nlinarith
  set S : ℕ → ℝ := fun N ↦ ∑ l ∈ Finset.Icc 1 N, ν l * x ^ l with hSdef
  have hS0 : ∀ N, 0 ≤ S N := fun N ↦
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (hν0 l) (pow_nonneg hx0.le l)
  have hSY : ∀ N, S N ≤ Y := by
    intro N
    induction N with
    | zero => simp only [hSdef, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty]; exact hY0.le
    | succ N ih =>
      set g := gevG γ c (gevTrunc ν N) with hgdef
      have hg0 : ∀ m, 1 ≤ m → 0 ≤ g m := fun m _ ↦ gevG_nonneg hγ0.le hc (fun l ↦ by
        unfold gevTrunc; split_ifs
        · exact hν0 l
        · exact le_rfl) m
      -- `ν_{p+1} = κ (D_{p+1}(g) - γ ν|_N(p+1))`
      have hνp : ∀ p, p ≤ N →
          ν (p + 1) = κ * (dysonMaj g (p + 1) - γ * gevTrunc ν N (p + 1)) := by
        intro p hp
        have h1 := dysonMaj_add_last (g := gevG γ c (gevTrunc ν p)) (g' := g) (p := p)
          (fun m _ hm ↦ gevG_trunc_eq hp hm) (γ * gevTrunc ν N (p + 1)) (gevG_trunc_last hp)
        have h2 : ν (p + 1) = κ * dysonMaj (gevG γ c (gevTrunc ν p)) (p + 1) := by
          rw [hνdef]; exact gevNu_succ γ c κ p
        rw [h2, h1]; ring
      have hre : ∀ (f : ℕ → ℝ) (K : ℕ),
          ∑ l ∈ Finset.Icc 1 K, f l = ∑ p ∈ Finset.range K, f (p + 1) := by
        intro f K
        induction K with
        | zero => simp
        | succ K ihK => rw [Finset.sum_Icc_succ_top (by omega), ihK, Finset.sum_range_succ]
      have htr : ∑ p ∈ Finset.range (N + 1), gevTrunc ν N (p + 1) * x ^ (p + 1) = S N := by
        rw [← hre (fun l ↦ gevTrunc ν N l * x ^ l), Finset.sum_Icc_succ_top (by omega)]
        simp only [gevTrunc, lt_irrefl, if_false, zero_mul, add_zero, hSdef]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hl' := (Finset.mem_Icc.mp hl).2
        simp only [show l < N + 1 by omega, if_true]
      set P := ∑ q ∈ Finset.range (N + 2), dysonMaj g q * x ^ q with hPdef
      have hP1 : ∑ p ∈ Finset.range (N + 1), dysonMaj g (p + 1) * x ^ (p + 1) = P - 1 := by
        rw [hPdef, Finset.sum_range_succ' (fun q ↦ dysonMaj g q * x ^ q) (N + 1), dysonMaj_zero,
          pow_zero, mul_one]
        ring
      have hSsucc : S (N + 1) = κ * (P - 1) - κ * γ * S N := by
        have e1 : S (N + 1) = ∑ p ∈ Finset.range (N + 1), ν (p + 1) * x ^ (p + 1) :=
          hre (fun l ↦ ν l * x ^ l) (N + 1)
        rw [e1, Finset.sum_congr rfl fun p hp ↦ by
          rw [hνp p (by have := Finset.mem_range.mp hp; omega)]]
        rw [← hP1, ← htr, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun p _ ↦ by ring
      -- the generator sum
      set G := ∑ m ∈ Finset.Icc 1 (N + 1), g m * x ^ m with hGdef
      have hGle := gevG_sum_le hγ0.le hc hν0 hx0.le ht N
      have hSN : ∑ l ∈ Finset.Icc 1 N, ν l * x ^ l = S N := rfl
      rw [hSN, ← hθ] at hGle
      set R' := 2 * γ * (θ * x) * (c + Y) with hR'def
      have hGG' : G ≤ γ * S N + R' := by
        refine hGle.trans ?_
        have : 2 * γ * (θ * x) * (c + S N) ≤ R' := by
          rw [hR'def]
          have : 0 ≤ 2 * γ * (θ * x) := by positivity
          nlinarith [ih]
        linarith
      have hG'b : γ * S N + R' ≤ 1 / (4 * κ * γ) := by
        have h1 : γ * S N ≤ γ * Y := mul_le_mul_of_nonneg_left ih hγ0.le
        have h2 : 1 / (8 * κ * γ) + 1 / (8 * κ * γ) = 1 / (4 * κ * γ) := by field_simp; ring
        linarith
      have hq : 1 / (4 * κ * γ) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      have hG0 : 0 ≤ G := Finset.sum_nonneg fun m hm ↦
        mul_nonneg (hg0 m (Finset.mem_Icc.mp hm).1) (pow_nonneg hx0.le m)
      have hP := dysonMaj_partial_sum_le hg0 hx0.le (N + 1) (by linarith)
      have hD : 3 / 4 ≤ 1 - (γ * S N + R') := by linarith
      have hP' : P ≤ 1 / (1 - (γ * S N + R')) :=
        hP.trans (one_div_le_one_div_of_le (by linarith) (by linarith))
      -- the closing estimate
      have hsG : γ * S N * (γ * S N + R') ≤ Y / (4 * κ) := by
        have h1 : γ * S N ≤ γ * Y := mul_le_mul_of_nonneg_left ih hγ0.le
        have h2 : γ * Y * (1 / (4 * κ * γ)) = Y / (4 * κ) := by field_simp
        have h3 : 0 ≤ γ * S N := mul_nonneg hγ0.le (hS0 N)
        calc γ * S N * (γ * S N + R') ≤ γ * Y * (1 / (4 * κ * γ)) :=
              mul_le_mul h1 hG'b (by positivity) (by positivity)
          _ = Y / (4 * κ) := h2
      have hnum : R' + γ * S N * (γ * S N + R') ≤ Y / (2 * κ) := by
        have : Y / (4 * κ) + Y / (4 * κ) = Y / (2 * κ) := by field_simp; ring
        linarith
      have hD0 : 0 < 1 - (γ * S N + R') := by linarith
      have hid : κ * (1 / (1 - (γ * S N + R')) - 1) - κ * γ * S N =
          κ * (R' + γ * S N * (γ * S N + R')) / (1 - (γ * S N + R')) := by
        field_simp; ring
      calc S (N + 1) = κ * (P - 1) - κ * γ * S N := hSsucc
        _ ≤ κ * (1 / (1 - (γ * S N + R')) - 1) - κ * γ * S N := by gcongr
        _ = κ * (R' + γ * S N * (γ * S N + R')) / (1 - (γ * S N + R')) := hid
        _ ≤ κ * (Y / (2 * κ)) / (3 / 4) := by
            gcongr
        _ ≤ Y := by
            rw [div_le_iff₀ (by norm_num)]
            have : κ * (Y / (2 * κ)) = Y / 2 := by field_simp
            rw [this]; linarith
  refine ⟨Y, x, hY0, hx0, fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [hνdef, gevNu_zero, zero_mul]; exact hY0.le
  · refine le_trans ?_ (hSY n)
    exact Finset.single_le_sum (f := fun l ↦ ν l * x ^ l)
      (fun l _ ↦ mul_nonneg (hν0 l) (pow_nonneg hx0.le l)) (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)

end RoundedClocksExt
