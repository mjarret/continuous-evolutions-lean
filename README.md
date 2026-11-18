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
| A (intro) | `introthm:all` | `RoundedClocksExt.Paper.theorem_all_nonAliased` (Statements.lean:93), `RoundedClocksExt.Paper.theorem_all_width` (Statements.lean:81) (the dimension-free width clause) |
| B (intro) | `introthm:explicit` | `RoundedClocksExt.Paper.theorem_linid` (Statements.lean:396), `RoundedClocksExt.Paper.theorem_explicit_display` (Statements.lean:419), `RoundedClocksExt.Paper.theorem_explicit` (Statements.lean:410) |
| C (intro) | `introthm:vals` | `RoundedClocksExt.Paper.theoremC_any_hamiltonian` (Statements.lean:566), `RoundedClocksExt.Paper.theorem_vals_width` (Statements.lean:459), `RoundedClocksExt.Paper.theoremC_free_arc` (Statements.lean:544) (any H; width with F = H, Ψ₁ = −Φ₁, dimension-free; free arc) |
| Theorem 3.1 (i), (ii) | `thm:all` | `RoundedClocksExt.Paper.theorem_all_width` (Statements.lean:81), `RoundedClocksExt.Paper.theorem_all_nonAliased` (Statements.lean:93) |
| Corollary 3.2 | `cor:fold` | `RoundedClocksExt.Paper.corollary_fold_paper` (Statements.lean:162); general form `RoundedClocksExt.Paper.corollary_fold` (Statements.lean:107) |
| Example 3.3 | `ex:aliased` | `RoundedClocksExt.Paper.example_aliased_concrete` (Statements.lean:195), `RoundedClocksExt.Paper.example_aliased` (Statements.lean:181) |
| Proposition 3.4 | `prop:unique` | `RoundedClocksExt.Paper.proposition_unique` (Statements.lean:259) |
| Theorem 3.5 | `thm:exp` | `RoundedClocksExt.Paper.theorem_exp` (Statements.lean:279) |
| Lemma 3.6 | `lem:anstep` | `RoundedClocksExt.Paper.lemma_anstep_printed` (Statements.lean:327) (as printed); explicit form `RoundedClocksExt.Paper.lemma_anstep` (Statements.lean:300) |
| Theorem 4.1 | `thm:linid` | `RoundedClocksExt.Paper.theorem_linid` (Statements.lean:396) (printed ℓ_j form); cell form `RoundedClocksExt.Paper.theorem_linid_cell` (Statements.lean:375) |
| Theorem 4.2 | `thm:explicit` | `RoundedClocksExt.Paper.theorem_explicit_display` (Statements.lean:419) (the displayed Φ_m = Φ_m^tr + Σ_p φ_p P_p); `RoundedClocksExt.Paper.theorem_explicit` (Statements.lean:410) |
| Proposition 4.3 | `prop:closed` | `RoundedClocksExt.Paper.proposition_closed` (Statements.lean:434), `RoundedClocksExt.Paper.proposition_closed_kappa` (Statements.lean:446) |
| Theorem 5.1 (i), (ii) | `thm:vals` | `RoundedClocksExt.Paper.theorem_vals_width` (Statements.lean:459), `RoundedClocksExt.Paper.theorem_vals_margin` (Statements.lean:473) |
| Corollary 5.2 | `cor:count` | `RoundedClocksExt.Paper.corollary_factor_count` (Statements.lean:509), `RoundedClocksExt.Paper.corollary_factor_count_margin` (Statements.lean:525) |
| Theorem 5.3 | `thm:anyH` | `RoundedClocksExt.Paper.theoremC_any_hamiltonian` (Statements.lean:566), `RoundedClocksExt.Paper.theoremC_free_arc` (Statements.lean:544) |
| Proposition 5.4 (i), (ii) | `prop:ends` | `RoundedClocksExt.Paper.proposition_ends_flat` (Statements.lean:586), `RoundedClocksExt.Paper.proposition_ends_one` (Statements.lean:595) |
| Theorem 6.1 (i), (ii) | `thm:dat` | `RoundedClocksExt.Paper.theorem_dat` (Statements.lean:609), `RoundedClocksExt.Paper.theorem_dat_walk` (Statements.lean:926) |
| Corollary 6.2 | `cor:eig` | `RoundedClocksExt.Paper.corollary_eig` (Statements.lean:620) |
| Lemma A.1 | `lem:corr` | `RoundedClocksExt.Paper.lemma_corr` (Statements.lean:679) |
| Lemma A.2 | `lem:reg` | `RoundedClocksExt.Paper.lemma_reg` (Statements.lean:687) |
| Lemma A.3 | `lem:jet` | `RoundedClocksExt.Paper.lemma_jet` (Statements.lean:698) |
| Lemma A.4 | `lem:param` | `RoundedClocksExt.Paper.lemma_param` (Statements.lean:710) |
| Lemma A.5 | `lem:cellexp` | `RoundedClocksExt.Paper.lemma_cellexp_on` (Statements.lean:758); global-continuity form `RoundedClocksExt.Paper.lemma_cellexp` (Statements.lean:721) |
| Lemma B.1 | `lem:maj` | `RoundedClocksExt.Paper.lemma_maj` (Statements.lean:800) |
| Lemma B.2 | `lem:regbound` | `RoundedClocksExt.Paper.lemma_regbound` (Statements.lean:811) |
| Lemma B.3 | `lem:foldreg` | `RoundedClocksExt.Paper.lemma_foldreg` (Statements.lean:823), `RoundedClocksExt.Paper.lemma_foldreg_flat` (Statements.lean:832) |
| Lemma B.4 | `lem:foldbound` | `RoundedClocksExt.Paper.lemma_foldbound` (Statements.lean:844) |
| Lemma B.5 | `lem:uniform-switching` | `RoundedClocksExt.Paper.lemma_uniform_switching` (Statements.lean:894) |

Not in the current paper (kept, proved): the former resonance theorem `theorem_res` (Statements.lean:645; its section was cut) and the oscillatory Duhamel lemma `lemma_osc` (Statements.lean:862).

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
