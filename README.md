# Products of unitaries as continuous evolutions

This is a Lean 4 library with proofs of the results of *Discrete Quantum Dynamics as Hamiltonian
Evolution: A Transfer Principle* by Prabal Adhikari and Michael Jarret. It covers every numbered
definition, theorem, lemma, corollary, and remark of the paper, Theorems A and B of its
introduction, and the main numbered equations of its proofs.

## What the paper proves

Let H(s), 0 ≤ s ≤ 1, be a smooth family of bounded Hermitian operators, and let T be a positive
integer. The paper compares the product of the unitaries exp(−iH(j/T)) for j = 1, …, T − 1 with the
solution of a Schrödinger equation. It assumes that no two points of the spectrum of any H(s)
differ by a nonzero multiple of 2π, and calls such a family non-aliased. It assumes no spectral
gap.

* **Theorem A.** There are Hermitian corrections Y₁, Y₂, …, where Yₙ(s) depends only on H(s) and
  its first n derivatives at s. For every K ≥ 2, the product is within O(T^(1−K)) in operator norm
  of the evolution of H + Y₁/T + ⋯ + Y_(K−1)/T^(K−1), run at speed 1/T from time 1/2 to time
  T − 1/2.
* **Theorem B.** Let W(s) be smooth unitaries whose spectra split into two groups that move
  continuously and stay apart, and let P(s) be the spectral projection for the first group. The
  product of the W(j/T) carries projections close to P(s) with error O(T^(1−K)). If the derivatives
  of P of orders 1, …, m − 1 vanish at s = 0 and s = 1, the product that starts with W(0) carries
  the range of P(0) into the range of P(1) up to an error O(T^(−m)).

## Where to start

Theorem A is `exists_corrections_all_orders` in
[TransferAllOrders.lean](ContinuousEvolutions/Statements/TransferAllOrders.lean), and Theorem B
is `adiabatic_transport_of_partition` in
[TransportSpectralGroups.lean](ContinuousEvolutions/Statements/TransportSpectralGroups.lean).
Then read their full versions, `interiorProduct_sub_evolution` (Theorem 3.3) in
[InteriorProduct.lean](ContinuousEvolutions/Statements/InteriorProduct.lean) and
`adiabatic_transport` (Theorem 6.2) in
[AdiabaticTransport.lean](ContinuousEvolutions/Statements/AdiabaticTransport.lean). The files
that [Definitions.lean](ContinuousEvolutions/Definitions.lean) lists define their terms, in the
paper's order.

The [statement index](THEOREMS.md) translates the paper's symbols into Lean and lists each
statement of the paper with its declaration.

If you are new to Lean: a theorem is written `theorem name (hypotheses) : conclusion := by proof`.
The comment above it, between `/--` and `-/`, gives the statement in words. To see what has been
proved, read up to the `:=` that begins the proof, usually followed by `by`. Lean checks everything
after it. Some conclusions begin by naming an object. In Theorem B, for example, `let P := …` names
the spectral projection that the two estimates below it use.

## Layout

* **[Statements](ContinuousEvolutions/Statements)** has one file for each theorem, lemma,
  corollary, and remark of the paper, with its statement and proof.
* **[Definitions](ContinuousEvolutions/Definitions)** has one file for each numbered definition
  of the paper, and files for the other notions that the statements use.
* The other folders hold the supporting lemmas and the numbered equations of one section each:
  [Preliminaries](ContinuousEvolutions/Preliminaries) for Section 2,
  [Matching](ContinuousEvolutions/Matching) for Section 3,
  [Corrections](ContinuousEvolutions/Corrections) for Section 4,
  [Logarithm](ContinuousEvolutions/Logarithm) for Section 5, and
  [Adiabatic](ContinuousEvolutions/Adiabatic) for Section 6. The file with the name of a folder
  imports the whole section.

The [statement index](THEOREMS.md) follows the paper's order.

`import ContinuousEvolutions` loads the whole library.

## Links from the paper

Each numbered statement of the paper links to the place in this library where it is stated.
[scripts/links.tsv](scripts/links.tsv) lists these places. Their files and lines stay the same when
the library changes, so the links of every version of the paper lead to the right statement.
`python3 scripts/check_links.py` checks this. When changing the library,

* leave everything above a listed statement in its file as it is, and put new imports and lemmas in
  a supporting file,
* keep every listed file, even if the paper no longer uses its statement, and
* give a new numbered statement a file of its own and a new line in the list.

## Conventions

* **Operators.** In the main statements, `Op` abbreviates `E →L[ℂ] E`, the bounded operators on a
  complex Hilbert space `E` of any dimension. For d × d matrices, take `E` to be
  `EuclideanSpace ℂ (Fin d)`. Some statements assume `Nontrivial E`, that is
  E ≠ 0, as the paper does throughout. Many definitions and lemmas are stated for any complex
  C⋆-algebra `A`.
* **Families on [0,1].** A family H(s) is a function `H : ℝ → Op` on the whole real line, because
  this is easier to use in Lean. Regularity, spectral conditions, and estimates concern only its
  values on `Icc 0 1`, the closed interval [0,1]. The files write this interval as `I₀`.
* **Derivatives.** Derivatives are taken in norm within [0,1], so they are one-sided at 0 and 1.
  `derivOrder j H s` is the j-th derivative, and `ContDiffOn ℝ K H (Icc 0 1)` says that H is in
  C^K[0,1]. With `∞` in place of `K` it says that H is smooth. The Hamiltonian of Remark 4.6
  is given by a formula near [0,1], and its statement uses ordinary derivatives.
* **Values outside the domain.** Lean functions are defined everywhere, so an expression without a
  meaning in the paper still has a value. A derivative where the function is not differentiable,
  the supremum of a set of reals that is empty or has no upper bound, a quotient by zero, and the
  inverse `Ring.inverse` of an operator that is not invertible are all 0. The evolution of a family
  without a solution is the constant 1, and the values of `evolution H a b` outside [a,b] are not
  specified. The hypotheses of the statements exclude these cases, or the statement holds for them
  too.
* **Evolutions between two times.** `evolutionBetween U t₁ t₀` is `U t₁ * star (U t₀)`. The
  adjoint is the inverse because the evolutions are unitary, which
  `IsEvolution.between_eq_mul_inverse` proves.
* **Order estimates.** A bound f(T) = O(T^(1−K)) is `IsBigOInvPow f (K - 1)`: one constant C > 0
  gives f(T) ≤ C/T^(K−1) for every integer T ≥ 1. The constant may depend on everything chosen
  before it, such as H and K, but not on T.
* **The order K.** Sums over n < K are sums over `Finset.range K`, and `Finset.Icc 1 (K - 1)` is the
  set {1, …, K − 1}. A Taylor polynomial of Definition 4.2 records K as `S.k + 1`.

## Results from the literature

There are no axioms besides Lean's own. The known results that the paper's proofs use are proved here, in
the generality needed, or come from [Mathlib](https://github.com/leanprover-community/mathlib4), as
follows. Corollary 6.3 takes the paths that Kato's theorem provides as given, as explained after the
table.

| Result | Used for | In Lean |
| --- | --- | --- |
| Nenciu, *Linear adiabatic theory. Exponential estimates*, Theorem 1(a) and §4(b), for bounded Hamiltonians | Theorem 6.2 | `Superadiabatic.exists_superadiabatic_projection` in [Adiabatic/Nenciu.lean](ContinuousEvolutions/Adiabatic/Nenciu.lean) constructs the projections, and `Superadiabatic.transportError_of_defect` in [Adiabatic/Evolution.lean](ContinuousEvolutions/Adiabatic/Evolution.lean) bounds their transport |
| Nenciu, (2.2)–(2.5), (2.45), and (2.53), the recursion and the projections | Theorem 6.2 | `Superadiabatic.coefficient` in [Adiabatic/Recursion.lean](ContinuousEvolutions/Adiabatic/Recursion.lean) is the recursion. In [Adiabatic/Nenciu.lean](ContinuousEvolutions/Adiabatic/Nenciu.lean), `Superadiabatic.partialSum` is the sum, and `Superadiabatic.exists_superadiabatic_projection` gives its spectral projection near 1 |
| Nenciu, (2.1), smoothness of the spectral projection | Theorem 6.2 | `Superadiabatic.spectral_projection_regular` in [Adiabatic/Preparation.lean](ContinuousEvolutions/Adiabatic/Preparation.lean) |
| Dieudonné, (10.8.4), existence and uniqueness for linear differential equations | Definition 2.1 | `exists_evolution`, `IsEvolution.unique` in [Preliminaries.lean](ContinuousEvolutions/Preliminaries.lean) |
| The bound from Duhamel's formula | Lemma 3.5 | `duhamel` in [Preliminaries/Paths.lean](ContinuousEvolutions/Preliminaries/Paths.lean) |
| Duhamel's formula for constant generators | Lemma 4.3 | `deriv_relative` and `center_evol` in [Corrections/JetExp.lean](ContinuousEvolutions/Corrections/JetExp.lean) give the integral equations after factoring out the constant evolution |
| Dieudonné, (10.5.1.3), Gronwall's lemma | Lemmas 4.3 and 4.4 | In [Corrections/DysonMajorant.lean](ContinuousEvolutions/Corrections/DysonMajorant.lean), `norm_change_le` applies Mathlib's `norm_le_gronwallBound_of_norm_deriv_right_le`, and `fromCenter_compare` proves the comparison by finite Picard iteration |
| Dieudonné, (8.11.2), smoothness of integrals in a parameter | Lemma 3.6 | `reads_dyson` in [Matching/Derivatives.lean](ContinuousEvolutions/Matching/Derivatives.lean), where integration is the bounded linear map `primitive` on continuous paths |
| Dieudonné, (8.14.2), Taylor's formula | Lemma 3.5 | `norm_sub_taylorWithinEval_le` in [Matching/Taylor.lean](ContinuousEvolutions/Matching/Taylor.lean) |
| Müger, Proposition 2.2(iii), the exponential of the adjoint map | equation (2.2) | `exp_smul_adjointMap_apply` in [Preliminaries/Exponential.lean](ContinuousEvolutions/Preliminaries/Exponential.lean) |
| Wiebe, Berry, Høyer, and Sanders, arXiv v2, (38), errors of unitary factors add | equation (3.4) | `interior_product_error` in [Matching/Dyson.lean](ContinuousEvolutions/Matching/Dyson.lean) |
| Nachtergaele, Sims, and Young, arXiv v2, (2.39)–(2.41), the interaction picture | equation (3.8) | `IsUnitaryPath.in_rotating_frame` in [Matching/Dyson.lean](ContinuousEvolutions/Matching/Dyson.lean) |
| Nachtergaele, Sims, and Young, arXiv v2, (2.12), the Dyson series | Definition 3.4 | `hasSum_approximateEvolution` in [Matching/Generator.lean](ContinuousEvolutions/Matching/Generator.lean) |
| Embry and Rosenblum, Theorem 3.2, the spectrum of the adjoint map, and Glück, Theorem 7.2.4(a), spectral mapping | invertibility of sinc(ad H/2) | `average_spectrum`, `sub_mem_adjointMap_spectrum` in [Matching/Spectrum.lean](ContinuousEvolutions/Matching/Spectrum.lean) |
| Neeb, Example II.1.4, smoothness of inversion | Lemma 3.6 | Mathlib, `contDiffAt_ringInverse` |
| Glück, Theorem 7.2.4, Proposition 8.4.5, and Remark 8.4.7, functional calculus | Theorem 5.2 | Mathlib's continuous functional calculus, with the contour integral (5.1) in [Logarithm/CutContour.lean](ContinuousEvolutions/Logarithm/CutContour.lean) |

One citation enters differently. The proof of Corollary 6.3 cites Kato for the fact that the
eigenvalues of a continuous family of matrices can be numbered along continuous paths. In Lean, the
paths are part of what is given: `leakage_of_flat` takes finitely many continuous functions whose
values at s make up the spectrum of W(s). That every smooth family of unitary matrices has such
paths is not proved here.

### The earlier library

The library also imports version 1.1.0 of
[products-of-unitaries-lean](https://github.com/mjarret/products-of-unitaries-lean), the
formalization of Michael Jarret's *Rounded clocks and finite precision*
([arXiv:2610.06541](https://arxiv.org/abs/2610.06541)). It uses none of the main theorems of that
paper, only the following declarations, all in the namespace `UnitaryProducts`.

* The branch `argBranch` of minus the argument on its slit plane `argDomain`, with five lemmas
  about it (`argBranch_exp_mul_I`, `conj_argBranch`, `continuousOn_argBranch`,
  `exp_mul_I_mem_argDomain`, `exp_neg_I_mul_argBranch`), for the logarithms of Section 5.
* Two facts on integrals: `Paper.UnitStepsProse.path_sub_eq_integral`, a form of the fundamental
  theorem of calculus, and `PaperProof.uniform_even_integral`, the integral of an even function over
  a symmetric interval.
* Four elementary lemmas: `Separation.zero_or_sin_half_ne_zero` and
  `Paper.ne_two_pi_mul_of_abs_lt` on multiples of 2π, `Paper.unit_sample_mem_le`, which says that
  j/T is in [0,1] for j ≤ T, and `PaperProof.sum_Icc_one_eq_sum_range`, which shifts the index of a
  finite sum.

## What is not formalized

The running text is formalized only where a statement or a proof needs it. The following claims of
the paper are not.

* **Section 1.** The bound by a constant and the rounded clock of the earlier paper, the transfer
  to general sums ∑ AₖXBₖ, the rescaling that makes every smooth family non-aliased, the example
  with Pauli matrices, the choice K = ⌊(T/c)^(1/a)⌋ for Gevrey families, and the consequences for
  other theorems of An, Costa, and Berry. Corollary 6.3 proves their conjecture for smooth unitary
  matrices with given continuous eigenvalue paths.
* **Section 3.** The remark that the terms T⁻ᵐαₘ(s) sum to at most 1 for T ≥ L(s), the formula for
  the matrix entries of sinc(ad H/2) in an eigenbasis of H, from the introduction and Figure 1, and
  the reading of (3.13) as a derivative of the exponential.
* **Section 4.** The remark that H changes by at most 1/(5κ) within 2κK steps, and the statement
  that Yₙ = 0 for odd n in the example of Remark 4.6.
* **Section 6.** The remark that the evolution of H(t/T) in general carries P only up to O(1/T).
* **Figures 3 and 5.** The computed values.
* **Section 7.** The discussion, including its lower bound on T, its claims about other paths and
  irregular steps, and the formula Y₁ = i[H,B].

## Build

Install Lean through [elan](https://github.com/leanprover/elan), then run in this directory:

```sh
lake exe cache get
lake build
```

The first command downloads the compiled Mathlib. The second compiles the earlier library and this
one. Lean and Mathlib are pinned to version 4.28.0, and
[lake-manifest.json](lake-manifest.json) records the exact commits.

## Checking the build

`lake build` fails if Lean rejects a proof, and it warns about an unfinished one. After it, three
scripts print more:

```sh
lake env lean scripts/Axioms.lean       # the axioms on which the library depends
lake env lean scripts/Statements.lean   # the statement table, as Lean prints it
lake env lean scripts/DeadCode.lean     # unused declarations, apart from notation, if there are any
```

The first fails if a declaration of the library depends on an axiom other than `propext`,
`Classical.choice`, and `Quot.sound`, the three standard axioms of Lean. An unfinished proof would
show up there as the axiom `sorryAx`.

## License and citation

The code is released under the [Apache License 2.0](LICENSE). Citation metadata is in
[CITATION.cff](CITATION.cff).
