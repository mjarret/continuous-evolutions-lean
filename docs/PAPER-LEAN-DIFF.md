# Where the Lean statements differ from the paper's

Written 2026-11-18 (driver 14, pass 1), when the paper-facing layer was added:
`RoundedClocksExt/Paper/Basic.lean` (the paper's vocabulary) and `RoundedClocksExt/Paper/Statements.lean`
(one theorem per numbered statement). The paper's mathematics was not changed. This file says, statement by
statement, how the Lean theorem relates to what the paper prints. There are four kinds of difference.

1. **Lean is stronger.** It proves the paper's statement with fewer hypotheses or more generality. Nothing in
   the paper has to change. The paper could state the stronger form if the authors want it.
2. **Same mathematics, different shape.** The two statements say the same thing, but the Lean one is written
   in an equivalent form. The docstring explains the translation.
3. **A cited theorem is taken as a hypothesis.** The paper cites the second adiabatic theorem of Jansen,
   Ruskai and Seiler (JRS). Lean states that theorem exactly as the source does, as the proposition
   `JRSSecondAdiabatic`, and takes it as an explicit hypothesis. It is not an axiom, and it is not proved in
   Lean.
4. **Part of the statement is not a Lean declaration.** Some part of the paper's statement has no single
   Lean theorem behind it. These are the items to fix, either in Lean or in the paper's \lean header.

## Setting and vocabulary (all statements)

The paper works with a Hermitian family H(s), s ∈ [0,1]. In Lean, H is a function ℝ → matrices. Only its
values on [0,1] are used, and derivatives are taken within [0,1] (one-sided at the ends, as in the paper).
"The evolution U of H(t/T)" is the earlier paper's predicate `IsEvolution`. It says U is continuous and unitary
on [0,T], U(0) = 1, and iU′ = H(t/T)U off a countable set. The paper writes U(t₁←t₀) = U(t₁)U(t₀)⁻¹. Lean
writes U(t₁)U(t₀)^†, which is the same thing for a unitary U.

## Statement by statement

**Theorem 3.1 (thm:all).** Kind 1 and kind 2. The paper requires K ≥ 1. Lean holds for every K ≥ 0. Cases (i)
(width) and (ii) (non-aliasing) are two theorems, `theorem_all_width` and `theorem_all_nonAliased`, because
their constants depend on different data. In (i) the constant depends only on K, w and b. In (ii) it depends
on H.

**Corollary 3.2 (cor:fold).** Same as the paper (closed in driver 15 pass 1), as `corollary_fold_paper`. Its
hypotheses are the paper's: H Hermitian, C^{K+1}, ‖H‖ ≤ b₀, ‖H^{(m)}‖ ≤ b, a continuous window edge a, and a
fold F of H in the windows [a(s), a(s)+w] (`IsFold`: F Hermitian, e^{−iF(s)} = e^{−iH(s)}, spectrum of F(s) in
the window). The integer part Q = (H − F)/2π, which the underlying `corollary_fold` takes as data, is derived
by `IsFold.intPart`: F(s) is a function of e^{−iH(s)} (width w < 2π), so it commutes with H(s)
(`commute_of_evol_eq_window`), and then Q is Hermitian, commutes with F, H = F + 2πQ and
e^{2πiQ} = e^{iH}e^{−iF} = 1. The paper's phrase "every cut with free arc 2π − w" corresponds to the window
edge a with its fold F, given as data; that the fold of a cut exists is the earlier paper's Lemma A.2. Lean
states the conclusion in the rounded-clock form ‖V(T) − e^{−iH(1)/2} Ũ_K(T−½ ← ½) e^{−iH(0)/2}‖ ≤ C T^{−K},
the same inequality as the paper's (eq:window) for the fold by (eq:rounded).

**Example 3.3 (ex:aliased).** Same as the paper (closed in driver 15 pass 1), with kind 3: the JRS theorem is a
hypothesis. `example_aliased_concrete` (RoundedClocksExt/Paper/Statements.lean:194; computations in Paper/AliasedExample.lean) is the printed example:
φ C^∞ on [0,1], φ(0) = 0, φ(1) = 1, all derivatives of order ≥ 1 zero at both ends, Π(s) the projection of ℂ²
onto (cos(πφ(s)/2), sin(πφ(s)/2)), H = 2πΠ; conclusion ‖V(T) − e^{iθ}U(T)‖ ≥ 1 − C T^{−K} for every integer
T ≥ 1, every evolution U of H(t/T), every real θ. Lean checks every hypothesis of the general
`example_aliased` for this family (Hermitian, C^∞, flat ends through the chain rule for flat maps, trivial unit
steps, the band (−1, 1) with band projection 1 − Π(s) via `spectralWindowProjector_false_of_mul_self`,
[H(1), P] = 0) and computes ‖(1−Q)P‖ = ‖e₂e₂†‖ = 1. The general `example_aliased` (any trivial-step family,
bound ‖(1−Q)P‖ − CT^{−K}) is kind 1 and is the second \lean target of the header.

**Proposition 3.4 (prop:unique).** Kind 2. Lean writes the cell evolution 𝒫(Ts+½ ← Ts−½) as the solution
P(τ), τ ∈ [−½, ½], of the cell equation, with P(−½) = 1, and compares P(½) with e^{−iH(s)}. This is the same
object after the change of variable t = Ts + τ.

**Theorem 3.5 (thm:exp).** Same as the paper. Lean also assumes T ≥ 2 alongside T ≥ T₀, which costs
nothing. The bound h on ‖H′‖ over the strip is an explicit parameter. The paper's M is
e^{ρh}κ(w) (`khatScalar w` = κ(w)).

**Lemma 3.6 (lem:anstep).** Kind 2 (closed in driver 15 pass 1). `lemma_anstep` now states both clauses of
the paper's display (eq:analytic-step). Translation: Lean's E is the paper's 𝒞_i, Lean's ε = 1/T is the cell
length, Lean's δ > 0 is the paper's Cauchy margin ε, `expCorr H E ε` is the update 𝒞_{i+1} − 𝒞_i and
`expDefect H E ε` is the defect ℰ_i, bounded by δ₀ (the paper's d_i) on the strip of half-width ρ − ε/2.
First clause: ‖𝒞_{i+1} − 𝒞_i‖ ≤ κ(w′)δ₀ there. Second clause: on the strip shrunk by a further δ + ε/2,
the next defect is at most δ₀(δ₀/2 + 3MV + Mε/(2δ)) with M = e^{ρ₀h}κ(w′), for any V with
e^{ρ₀h}(εh/2 + sup‖𝒞_i‖ + κ(w′)δ₀) ≤ V ≤ 1/4. This is the paper's d_{i+1} ≤ d_i(C′/T + M/(2Tε)) with C′
made explicit: δ₀/2 + 3MV is the paper's d₀/2 + 3Mg_* (V is g_*), which is O(1/T) because d₀ and g_* are, and
Mε/(2δ) is M/(2Tε). Lean's statement is slightly more explicit than the paper's: instead of "for sufficiently
large T" it names the one smallness condition used (V ≤ 1/4), and it takes the bound on ‖𝒞_i‖ as a number e₀
rather than 2κ(w)d₀. Proof: `norm_expCorr_le` and `norm_expDefect_step_le` (AllOrdersExpStepBound.lean).

**Theorem 4.1 (thm:linid).** Kind 1 and kind 2.

- Kind 1. The paper assumes H is C^∞ and Hermitian on all of ℝ. Lean needs this only on [0,1]. A Hermitian
  C^∞ extension to ℝ is built inside the proof.
- Kind 2. Lean states the identity as "the order-m cell coefficient, conjugated, at τ = ½ minus the same at
  τ = −½, equals δ_{m1} times the cell average of H′". The paper's expanded form,
  Σ_{n+j=m} ℓ_j([H,·]) Φ_n^{(j)} = δ_{m1} κ([H,·])⁻¹ H′, is the same identity written out. Lean does not
  state the expanded ℓ_j form as a separate theorem. A reader checking the paper against Lean has to do this
  expansion by hand. [Superseded driver 15 pass 7: `theorem_linid` is now the ℓ_j form; the cell form is
  `theorem_linid_cell`.]

**Theorem 4.2 (thm:explicit).** Kind 2. Lean proves that the function `H2.psiRec m H`, a recursion
following the paper's displayed formulas (the transverse part Φ_m^tr and the diagonal part through
Θ_{m,p}), equals Φ_m(0) built on ℝ. The hypotheses are the same as the paper's: H is C^∞ with simple spectrum
and non-aliased at every s ∈ ℝ. The match between the definition of `psiRec` and the paper's display has to
be checked by reading the definition (`AllOrdersLinearH2Rec.lean`).

**Proposition 4.3 (prop:closed).** Kind 1. The paper assumes H is C^∞. Lean needs only that H is Hermitian
and non-aliased at the point s. Lean has both forms. The commutator form −i[H, 𝒩([H,·])H′] is
`proposition_closed`. The κ′/κ form is `proposition_closed_kappa`.

**Theorem 5.1 (thm:vals).** Same as the paper, as `theorem_vals_width` (i) and `theorem_vals_margin` (ii).
Lean names the corrected exponentials `sampExp`: `sampExp H K (1/T) s` is e^{−iH♯(s)}, and the half steps E₀,
E₁ are `sampExp` of H/2 with step 1/(2T). Case (ii) does not need d ≥ 1.

**Proposition 5.2 (prop:ends).** Same as the paper. (i) is `proposition_ends_flat` and (ii) is
`proposition_ends_one`. V♯(T) is written as e^{−iH♯(1)/2} · (bulk product of H♯) · e^{−iH♯(0)/2}.

**Theorem 6.1 (thm:dat).** Kind 3 and kind 4.

- Kind 3. The JRS theorem is a hypothesis of part (i) (`theorem_dat`).
- Part (ii) (walks with a free arc): CLOSED in driver 14 pass 2 by `theorem_dat_walk`
  (Statements.lean:552). Hypotheses as in the paper: W ∈ C^∞[0,1] flat to all orders at both ends, a continuous
  cut c with free arc 2π − w > 0 (0 ≤ w < 2π), the fold F given as data (Hermitian, e^{−iF(s)} = W(s), spectrum
  of F(s) in [c(s), c(s)+w]; this forces W(s) unitary, so unitarity is not a separate hypothesis), a band of F.
  Conclusion: ‖(1−Q) W((T−1)/T)⋯W(1/T)W(0) P‖ ≤ C T^{−K} for every integer T ≥ 2, the product written as
  `orderedProd T (fun j ↦ W (j/T))`. Same mathematics as the paper (kind 2: the fold is data, as in Corollary 3.2).
  The paper's \lean header for Theorem 6.1 carries both declarations (two \lean calls, as for Theorem 3.1).

**Corollary 6.2 (cor:eig).** Kind 3. The JRS theorem is a hypothesis. The underlying declaration also proves
that each band projection is carried from s = 0 to s = 1 by both V and U, and that U(T)⁻¹V(T) is block
diagonal up to O(T^{−K}). These are the conjuncts of `eigenstate_agreement_of_isUnit`.

**Theorem 7.1 (thm:res).** Kind 2. Lean first produces the eigenframe data from assumption (R): a unitary W,
the eigenprojections P_p and eigenvalues λ_p, the winding vector n ∈ ℤ^d, the fold W(Σ_p(λ_p − 2πn_p)P_p)W^†,
and Kato's frame A. It then proves the following. Suppose every gap λ_p − λ_q and every folded gap
(λ_p − 2πn_p) − (λ_q − 2πn_q) satisfies the paper's crossing hypothesis with exponent β. Here the coupling is
H′_pq in Kato's frame, and the hypothesis is the predicate `PairZeros`: finitely many zeros, each of finite
order ν ≤ N, coupling ≤ c|s − s_*|^r near it, β ≤ (r+1)/(ν+r+1). Then ‖V(T) − U(T)‖ ≤ C T^{−β}. Since the
spectrum is simple, an unfolded gap never vanishes, so `PairZeros` holds for it trivially. For the same
reason the condition on non-aliased folded gaps is empty. So Lean's hypothesis is the paper's. Lean states
the bound at T+1 for natural T, which is the same as every integer T ≥ 1.

**Lemma A.1 (lem:corr).** Kind 1. The paper asks for a compact interval and for the derivatives to exist.
Lean holds on any set D with no differentiability. The cell coefficients vanish by construction, and
derivatives that do not exist are junk values on both sides of the identity.

**Lemma A.2 (lem:reg).** Kind 1. Lean holds on any set with unique differentiability.

**Lemma A.5 (lem:cellexp).** Same as the paper, as `lemma_cellexp_on`: g_1, …, g_K continuous on the cell
[−½, ½] only, as printed (driver 15 pass 1; the earlier `lemma_cellexp` asked for every g_m continuous on all of
ℝ). The proof extends each g_m constantly off the cell and uses `dysonG_congr_Icc`: the Dyson coefficients at
τ = ½ depend only on the values of g_1, …, g_q on the cell.

**Lemma A.3 (lem:jet), Lemma A.4 (lem:param), Lemma B.1 (lem:maj).** Same as the
paper. In Lemma B.1, Lean allows any r with ‖[A,·]‖ ≤ r < (radius); the paper takes r = w.

**Lemma B.2 (lem:regbound).** Kind 2. Lean states the width as ‖[H(s),·]‖ ≤ w, which is equivalent to width
≤ w by §2. It holds on any set with unique differentiability.

**Lemma B.3 (lem:foldreg).** Kind 2. Two declarations, one per sentence of the lemma: `lemma_foldreg` (C^m)
and `lemma_foldreg_flat` (flatness at s₀). The fold is given as data (Hermitian, e^{−iF} = W, spectrum in
the window). That such an F exists and is unique is the earlier paper's Lemma A.2.

**Lemma B.4 (lem:foldbound).** Kind 1. Lean's G_m is also continuous on [0,2π) × ℝ².

**Lemma B.5 (lem:osc).** Same as the paper. The partition and the good cells are given as sequences.

**Lemma B.6 (lem:uniform-switching).** Kind 3. The JRS theorem is a hypothesis.

## Open items from this list

- Theorem 6.1 (ii): closed (driver 14 pass 2, `theorem_dat_walk`).
- Example 3.3: closed (driver 15 pass 1, `example_aliased_concrete`).
- Corollary 3.2: closed (driver 15 pass 1, `corollary_fold_paper`, Q derived).
- Theorem 4.1 and 4.2: closed (driver 15 pass 7). `theorem_linid` states the printed ℓ_j form with `ell` (Basic) and Φ_0 = H written as the first term; `theorem_explicit_display` states Φ_m(0) = Φ_m^tr + Σ_p φ_p ψ_pψ_p^† with the Basic names `transitionPart`, `diagonalCoeff`, `localRecursion`.
- Presentation: closed (driver 15 pass 7). Φ in Basic.lean is now the Magnus form; the Dyson form is `ΦDyson`, bridge `Φ_eq_ΦDyson`. Width/margin/jet hypotheses are bundled (`WidthHyp` = W(K,w,b), `MarginHyp`, `JetBound`).
- Lemma 3.6 printed form: CLOSED (driver 15 pass 8), `lemma_anstep_printed` (Paper/Statements.lean:347, moved there in driver 15 pass 9 with the bundles AnalyticHyp/AnalyticCorrection): ∃ C′ ≥ 0, T₀ > 0 depending only on ρ₀, h = ‖H′‖, w, such that for real T ≥ T₀ the printed bounds hold with cell length 1/T. Remaining difference: the paper's "d_0 = O(1/T)" (shown in the proof of Thm 3.5) is the explicit hypothesis d₀ ≤ e^{ρ₀h}h/T, and the paper's d_i ≥ 0 (a sup norm) is the hypothesis 0 ≤ dᵢ.
- Lemma 3.6: closed (driver 15 pass 1, both clauses in `lemma_anstep`).
- Lemma A.5: closed (driver 15 pass 1, `lemma_cellexp_on` with the paper's cell-only continuity).
- Theorem 4.1: closed (pass 7, `theorem_linid`).

## Driver 15 pass 9 (VERIFY15-8 repairs)
- Every numbered statement is now a theorem of `RoundedClocksExt/Paper/Statements.lean`: `example_aliased_concrete` (:194),
  `lemma_anstep_printed` (:347), `theoremC_free_arc` (:565), `theoremC_any_hamiltonian` (:590) moved in; the modules
  Paper/AnStep.lean and Paper/SamplesAny.lean are removed; Paper/AliasedExample.lean keeps only the computations and is
  imported by Statements.
- Same mathematics, bundled heads: Lemma 3.6 printed takes `AnalyticHyp ρ₀ h w H` and `AnalyticCorrection ρ E` instead of six
  raw binders; Theorem 5.3 takes `HermitianFamily H` and `JetBound K b H` instead of the raw smoothness/jet binders.
- Appendix A statements on a general interval D are written with `ΦDysonOn D` (= PhiOn D, Dyson form); the Magnus form
  `ΦOn D` and the bridge `ΦOn_eq_ΦDysonOn` (Basic.lean) are named for the reader. Definitional, no mathematical change.
- Headers: Theorem 4.2 and Theorem B point at `theorem_explicit_display` (with `theorem_linid` for B); Theorem A at both the
  non-aliased and the dimension-free width theorems; Theorem C at theorem 5.3, the width theorem 5.1(i) and the free-arc form.
- Docstring numbers follow the current main.aux: Corollary 5.2 cor:count, Theorem 5.3 thm:anyH, Proposition 5.4 prop:ends,
  Lemma B.5 lem:uniform-switching; thm:res and lem:osc are marked as no longer in the paper.

## Driver 15 pass 10 (VERIFY15-9 repairs: bundled settings)
- New bundles in Paper/Basic.lean: `NonAliasedOn D H` (Hermitian and non-aliased on an interval D; `.isUnit`,
  `NonAliasedFamily.toOn`), `IsWalkFold W c w F` (continuous cut c, F Hermitian, e^{-iF} = W, spectrum in [c, c+w];
  `.toWidth`); `AnalyticHyp`, `AnalyticCorrection` moved here from Statements.
- Same mathematics, bundled heads: Theorem 3.5 `theorem_exp` takes `AnalyticHyp` and concludes with
  `AnalyticCorrection (ρ₀/4) E`, `IsEvolutionOf`, `bulkProduct`, `propagator`; Theorem 4.1 `theorem_linid(_cell)` take
  `NonAliasedFamily H`; Lemmas A.1-A.3 take `NonAliasedOn D H` (Lemma A.2 now also assumes D-Hermitian, as the paper's
  "non-aliased" presupposes; the raw lemma without it is `contDiffOn_PhiOn_finite_of_isUnit`); Lemma B.3 (both parts)
  and Theorem 6.1(ii) take `IsWalkFold W c w F`; Theorem 6.1(ii) takes `FlatEnds W`.
- Not rebundled (decision): `lemma_param` (its non-aliasing is on the product Λ × [0,1], a different shape; it keeps the
  pointwise `IsUnit (cellAverage ·)` form, which `isUnit_cellAverage_iff` identifies with non-aliasing); raw `lemma_anstep`
  (no header points to it; the printed `lemma_anstep_printed` is bundled).

## Pass 12 (driver 15)
Superseding note: `lemma_param` no longer keeps raw invertibility; it uses `NonAliasedParamFamily` (D177).
Lemma B.2 `lemma_regbound` now takes `IntervalWidthFamily (n+k) w D H` (Hermitian, spectral width ≤ w on D, C^{n+k}(D),
unique derivatives within D) and `0 ≤ w` as printed; the core `exists_bound_PhiOn_finite` (commutator-norm width) is reached
through `width_iff_norm_adL`. The paper says "compact interval"; Lean asks only unique derivatives within D (stronger).
Theorem 5.3 free-arc clause `theoremC_free_arc` now takes `FreeArcFamily H w` (both e^{-iH(s)} and e^{-iH(s)/2} leave
a free arc of length 2π − w).
