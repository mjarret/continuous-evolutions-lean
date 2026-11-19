# Lean formalization of "Rounded clocks at every order"

This repository formalizes the numbered statements of the paper (`paper/main.tex`) in Lean 4
(`lean-toolchain`: Lean v4.28.0, Mathlib as pinned in `lake-manifest.json`). It builds on the published
formalization of the earlier paper ([RC], arXiv:2610.06541), vendored under `vendor/unitaryProducts`.

## Where to start reading

* `RoundedClocksExt/Paper/Basic.lean` names the paper's objects: Hermitian families on `[0,1]`, the
  evolution `𝐔` of `H(t/T)` and the two-time evolution `U(t₁ ← t₀)`, the `T`-step product, the
  rounded clock `V(T)`, width, non-aliasing and margin (eq. `eq:na`), the cell average and `κ`, the
  corrections `Φ_n` (Magnus form, with the Dyson-form bridge `Φ_eq_ΦDyson`), the hypothesis bundles `JetBound`, `WidthHyp` (the paper's `W(K, w, b)`), `MarginHyp`, the corrections on a general interval `ΦOn D`/`ΦDysonOn D` (bridge `ΦOn_eq_ΦDysonOn`), the multipliers `ℓ_j` (`ell`), the corrected Hamiltonian `H_K`, the
  sample corrections `Ψ_n`, folds, bands. The standing hypotheses are bundled as structures
  (`Width H w`, `NonAliasedFamily H`, `NonAliasedOn D H` (Appendix A, any interval `D`), `Margin H η`,
  `FlatEnds H`, `IsFold H a w F`, `IsWalkFold W c w F` (the fold of a walk along a continuous cut),
  `AnalyticHyp ρ₀ h w H` and `AnalyticCorrection ρ E` (Theorem 3.5, Lemma 3.6)). Every name is an
  abbreviation of an object of the development, so a statement in this vocabulary *is* the statement
  of the underlying declaration.
* `RoundedClocksExt/Paper/Statements.lean` has one theorem per numbered statement of the paper, named
  after it, with the paper's statement in its docstring, each proved by the development's
  declarations in a line or two. Importing this one module gives every numbered statement.
  `Paper/AliasedExample.lean` holds only the computations for the concrete family of Example 3.3.
* Where a Lean statement differs from the paper's (stronger, more general, a cited theorem taken as a
  hypothesis, or a part not formalized as one declaration) the docstring says so; the full list is in
  `docs/PAPER-LEAN-DIFF.md`.

## Paper statement → declaration

| paper | label | Lean |
|---|---|---|
| A (intro) | `introthm:all` | `RoundedClocksExt.Paper.theorem_all_nonAliased` (Statements.lean:95), `RoundedClocksExt.Paper.theorem_all_width` (Statements.lean:83) (the dimension-free width clause) |
| B (intro) | `introthm:explicit` | `RoundedClocksExt.Paper.theorem_linid` (Statements.lean:398), `RoundedClocksExt.Paper.theorem_explicit_display` (Statements.lean:421), `RoundedClocksExt.Paper.theorem_explicit` (Statements.lean:412) |
| C (intro) | `introthm:vals` | `RoundedClocksExt.Paper.theoremC_any_hamiltonian` (Statements.lean:568), `RoundedClocksExt.Paper.theorem_vals_width` (Statements.lean:461), `RoundedClocksExt.Paper.theoremC_free_arc` (Statements.lean:546) (any H; width with F = H, Ψ₁ = −Φ₁, dimension-free; free arc) |
| Theorem 3.1 (i), (ii) | `thm:all` | `RoundedClocksExt.Paper.theorem_all_width` (Statements.lean:83), `RoundedClocksExt.Paper.theorem_all_nonAliased` (Statements.lean:95) |
| Corollary 3.2 | `cor:fold` | `RoundedClocksExt.Paper.corollary_fold_paper` (Statements.lean:164); general form `RoundedClocksExt.Paper.corollary_fold` (Statements.lean:109) |
| Example 3.3 | `ex:aliased` | `RoundedClocksExt.Paper.example_aliased_concrete` (Statements.lean:197), `RoundedClocksExt.Paper.example_aliased` (Statements.lean:183) |
| Proposition 3.4 | `prop:unique` | `RoundedClocksExt.Paper.proposition_unique` (Statements.lean:261) |
| Theorem 3.5 | `thm:exp` | `RoundedClocksExt.Paper.theorem_exp` (Statements.lean:281) |
| Lemma 3.6 | `lem:anstep` | `RoundedClocksExt.Paper.lemma_anstep_printed` (Statements.lean:329) (as printed); explicit form `RoundedClocksExt.Paper.lemma_anstep` (Statements.lean:302) |
| Theorem 4.1 | `thm:linid` | `RoundedClocksExt.Paper.theorem_linid` (Statements.lean:398) (printed ℓ_j form); cell form `RoundedClocksExt.Paper.theorem_linid_cell` (Statements.lean:377) |
| Theorem 4.2 | `thm:explicit` | `RoundedClocksExt.Paper.theorem_explicit_display` (Statements.lean:421) (the displayed Φ_m = Φ_m^tr + Σ_p φ_p P_p); `RoundedClocksExt.Paper.theorem_explicit` (Statements.lean:412) |
| Proposition 4.3 | `prop:closed` | `RoundedClocksExt.Paper.proposition_closed` (Statements.lean:436), `RoundedClocksExt.Paper.proposition_closed_kappa` (Statements.lean:448) |
| Theorem 5.1 (i), (ii) | `thm:vals` | `RoundedClocksExt.Paper.theorem_vals_width` (Statements.lean:461), `RoundedClocksExt.Paper.theorem_vals_margin` (Statements.lean:475) |
| Corollary 5.2 | `cor:count` | `RoundedClocksExt.Paper.corollary_factor_count` (Statements.lean:511), `RoundedClocksExt.Paper.corollary_factor_count_margin` (Statements.lean:527) |
| Theorem 5.3 | `thm:anyH` | `RoundedClocksExt.Paper.theoremC_any_hamiltonian` (Statements.lean:568), `RoundedClocksExt.Paper.theoremC_free_arc` (Statements.lean:546) |
| Proposition 5.4 (i), (ii) | `prop:ends` | `RoundedClocksExt.Paper.proposition_ends_flat` (Statements.lean:588), `RoundedClocksExt.Paper.proposition_ends_one` (Statements.lean:597) |
| Theorem 6.1 (i), (ii) | `thm:dat` | `RoundedClocksExt.Paper.theorem_dat` (Statements.lean:611), `RoundedClocksExt.Paper.theorem_dat_walk` (Statements.lean:1026) |
| Corollary 6.2 | `cor:eig` | `RoundedClocksExt.Paper.corollary_eig` (Statements.lean:622) |
| Lemma A.1 | `lem:corr` | `RoundedClocksExt.Paper.lemma_corr` (Statements.lean:779) |
| Lemma A.2 | `lem:reg` | `RoundedClocksExt.Paper.lemma_reg` (Statements.lean:787) |
| Lemma A.3 | `lem:jet` | `RoundedClocksExt.Paper.lemma_jet` (Statements.lean:798) |
| Lemma A.4 | `lem:param` | `RoundedClocksExt.Paper.lemma_param` (Statements.lean:810) |
| Lemma A.5 | `lem:cellexp` | `RoundedClocksExt.Paper.lemma_cellexp_on` (Statements.lean:858); global-continuity form `RoundedClocksExt.Paper.lemma_cellexp` (Statements.lean:821) |
| Lemma B.1 | `lem:maj` | `RoundedClocksExt.Paper.lemma_maj` (Statements.lean:900) |
| Lemma B.2 | `lem:regbound` | `RoundedClocksExt.Paper.lemma_regbound` (Statements.lean:911) |
| Lemma B.3 | `lem:foldreg` | `RoundedClocksExt.Paper.lemma_foldreg` (Statements.lean:923), `RoundedClocksExt.Paper.lemma_foldreg_flat` (Statements.lean:932) |
| Lemma B.4 | `lem:foldbound` | `RoundedClocksExt.Paper.lemma_foldbound` (Statements.lean:944) |
| Lemma B.5 | `lem:uniform-switching` | `RoundedClocksExt.Paper.lemma_uniform_switching` (Statements.lean:994) |
| Theorem `res` (restored 2026-11-19) | `thm:res` | `RoundedClocksExt.Paper.theorem_res_variation` (Statements.lean:689): resonance.tex's variation estimate as displayed (the paper's printed thm:res is the rates form, `Paper.theorem_res`, next row) (Assumption (R), sublevel sets with finitely many components, `Var(1/(λ̃_p − λ̃_q))`); core `thm_res_var` (AllOrdersVariation.lean:249) |
| Corollary `rates` | `cor:rates` | `RoundedClocksExt.Paper.corollary_rates` (Statements.lean:743) = `RoundedClocksExt.Paper.theorem_res` (Statements.lean:648; the paper's printed `thm:res` in sections/7-resonance.tex is this rates form) (rates `T^{-β}` at aliased crossings, from a cut); core `thm_res_rates_cut` (AllOrdersResCut.lean:181) |
| Theorem `lz` (restored 2026-11-19) | `thm:lz` | `RoundedClocksExt.Paper.theorem_lz` (Statements.lean:1159; alias `theorem_lz_Icc` :1169): hypothesis (LZ) as printed (`H ∈ C⁴[0,1]` Hermitian, simple spectrum, a cut, one transversal aliased crossing); spectral data built from `H`; all three displays with `C(2 + log T)/T` and the evolution's `C/T`; core `LZ.lz_theorem_Icc` (LZIcc.lean:329), `LZ.LZHolds` (LZIcc.lean:200). Spectral-data forms: `Paper.theorem_lz_cut` (Statements.lean:1113, winding fold of the cut, no first-order hypothesis; core `LZ.lz_theorem_cut_sharp`, LZEvolSharp.lean:259) and `Paper.theorem_lz_selected` (Statements.lean:1071, selected fold with `FoldFirstOrder` as hypothesis; core `LZ.lz_theorem`, LZHamNorm.lean:530) |

Not in the current paper (kept, proved): the oscillatory Duhamel lemma `lemma_osc` (Statements.lean:961).

## The one cited theorem taken as a hypothesis

The second adiabatic (switching) theorem of Jansen, Ruskai and Seiler (J. Math. Phys. 48, 2007,
Theorem 2) is stated in Lean exactly in the source's form as the proposition `JRSSecondAdiabatic`
(`RoundedClocksExt/AllOrdersCorDat.lean`) and enters Theorem 6.1, Corollary 6.2, Example 3.3 and
Lemma B.5 as an explicit hypothesis `(hJRS : JRSSecondAdiabatic)`. It is not an axiom.

## Building

```
lake exe cache get      # Mathlib cache
lake build              # builds RoundedClocksExt, Killing and the vendored UnitaryProducts
lake build RoundedClocksExt.Paper.Statements   # only the paper layer and what it needs
```

## Axioms

Every theorem of `Statements.lean` depends only on Lean's standard axioms
`[propext, Classical.choice, Quot.sound]`. To check, run `#print axioms` on each name in a file that
imports `RoundedClocksExt.Paper.Statements`, for example

```
import RoundedClocksExt.Paper.Statements
#print axioms RoundedClocksExt.Paper.theorem_all_nonAliased
```

The list of names is `scripts/gates/itemP.txt` (every `theorem` of `Paper/Basic.lean`, `Paper/Statements.lean` and
`Paper/AliasedExample.lean`, 76 names); `scripts/gates/axioms.sh scripts/gates/itemP.txt` runs
the check for all of them. There is no `sorry` and no `axiom` declaration in the build.
