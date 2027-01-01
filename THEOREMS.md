# Statement index

The statements of Prabal Adhikari and Michael Jarret, *Discrete Quantum Dynamics as Hamiltonian
Evolution: A Transfer Principle*, each with the Lean declaration that states it. The first table
gives the Lean names of the paper's main symbols. The second lists the statements in the paper's
order, after Theorems A and B.

The declarations of this library are in the namespace `ContinuousEvolutions`, so the full name
of `product` is `ContinuousEvolutions.product`. Corollary 6.3 takes continuous eigenvalue paths
as given. The paper obtains their existence from Kato. No other statement takes a result from the
literature as a hypothesis.

## Symbols

The definitions named in the last column are in the folder
[Definitions](ContinuousEvolutions/Definitions) unless another file is given. Where that column
is empty, the notation is Mathlib's. In the second column `Y` is the sequence of
corrections with `Y 0 = H`.

| Paper | Lean | Definition |
| --- | --- | --- |
| bounded operators on the Hilbert space 𝓗 | `E →L[ℂ] E` |  |
| `X†`, the adjoint | `star X` |  |
| `‖X‖`, the operator norm | `‖X‖` |  |
| `‖f‖∞`, the supremum over [0,1] | `‖f‖∞` | `supNorm` |
| `f⁽ʲ⁾(s)`, a derivative on [0,1], one-sided at the ends | `derivOrder j f s` | `derivOrder` |
| `X` is Hermitian, `H` is a Hamiltonian | `IsHermitian X`, `IsHamiltonian H` | `IsHermitian`, `IsHamiltonian` |
| `H(s)`, `0 ≤ s ≤ 1`, is a time-dependent Hamiltonian | `IsTimeDependentHamiltonian H` | `IsTimeDependentHamiltonian` |
| `W(s)`, `0 ≤ s ≤ 1`, is a unitary family | `IsUnitaryFamily W` | `IsUnitaryFamily` |
| `H ∈ C^K[0,1]`, `H` is smooth | `ContDiffOn ℝ K H (Icc 0 1)`, `ContDiffOn ℝ ∞ H (Icc 0 1)` |  |
| `H` is constant | `IsConstantFamily H` | `IsConstantFamily` |
| the derivatives of `W` of positive order less than `m` vanish at 0 and 1, all of them for `m = ⊤` | `HasVanishingEndDerivatives m W` | `HasVanishingEndDerivatives` |
| `f(T) = O(T^(−m))` | `IsBigOInvPow f m` | `IsBigOInvPow` |
| `K(T)` is within 1/2 of `x(T)` for all large `T` | `IsNearestInteger K x` | `IsNearestInteger` |
| `U` is the evolution of `H` on `[a,b]`, equation (2.1) | `IsEvolution H U a b` | `IsEvolution` |
| the evolution of `H` on `[a,b]` | `evolution H a b` | `evolution` |
| `U(t₁,t₀)` | `evolutionBetween U t₁ t₀` | `evolutionBetween` |
| `e^(−itG)` for constant `G` | `evol G t` | `evol` |
| the sample `W(s) = e^(−iH(s))` | `sample H s` | `sample` |
| `W_T`, the product | `product W T` | `product` |
| `W_T°`, the interior product | `interiorProduct W T` | `interiorProduct` |
| `ad_H` | `adjointMap H` | `adjointMap` |
| `Y₁, …, Y_(K−1)` are corrections of `H`, with `Y₀ = H` | `IsCorrections H Y K` | `IsCorrections` |
| the corrections of Lemma 3.6, equation (3.14) | `corrections H` | `corrections` |
| `H_T(s)`, equation (3.1) | `correctedHamiltonian Y K T s` | `correctedHamiltonian` |
| `U_K(t)`, the evolution of `H_T(t/T)` | `correctedEvolution Y K T t` | `correctedEvolution` |
| `U_(Ts,Ts)` | `unitEvolution Y K T s` | `unitEvolution` |
| `U_(T−1,1)` | `interiorEvolution Y K T` | `interiorEvolution` |
| `∑_(l+j=m) τʲ/j! · Y_l⁽ʲ⁾(s)` | `taylorCoeff Y m s τ` | `taylorCoeff` |
| `α_m(s)` | `alpha Y s m` | `alpha` |
| `L(s)` | `root Y K s` | `root` |
| `I_s = [s − 1/(2T), s + 1/(2T)]` | `unitIntervalAt T s` | `unitIntervalAt` |
| `∑_(n<K) ‖Y_n⁽ᴷ⁻ⁿ⁾‖_(I_s) / (2^(K−n) (K−n+1)!)`, the Taylor error | `taylorError Y K T s` | `taylorError` |
| width of `H` | `spectralWidth H` | `spectralWidth` |
| the width of `H(s)` is at most `w` for every `s` | `HasWidthAtMost H w` | `HasWidthAtMost` |
| `H` is non-aliased, one operator or a family | `IsNonAliased H`, `IsNonAliasedFamily H` | `IsNonAliased`, `IsNonAliasedFamily` |
| `‖XΠ₋ − Π₊X‖`, the error of `X` in carrying `Π₋` to `Π₊` | `transportError X P Q` | `transportError` |
| `V(τ)`, equation (3.5) | `rotatingEvolution Y K T s τ` | `rotatingEvolution` |
| `𝒜_m(τ)`, equation (3.10) | `generatorCoeff Y m s τ` | `generatorCoeff` |
| `𝒜_(<K)(τ)` | `truncatedGenerator Y K T s τ` | `truncatedGenerator` |
| `Ṽ(τ)`, equation (3.9) | `approximateEvolution Y K T s τ` | `approximateEvolution` |
| `𝒟_q(τ)`, equation (3.11), for the generator coefficients `g` | `dysonCoeff g q τ` | `dysonCoeff` |
| `𝒟_q(1/2)` | `dysonEndpoint Y q s` | `dysonEndpoint` |
| `ℛ_n`, which is `𝒟_n(1/2)` computed with `Y_n = 0` | `dysonEndpoint (before n Y) n s` | `before`, `dysonEndpoint` |
| `sinc X` | `sinc X` | `sinc` |
| `sinc(ad_H/2)` | `sincAd H` | `sincAd` |
| an inverse `A⁻¹` of an operator | `Ring.inverse A` |  |
| `κ ≥ sup_s ‖sinc(ad_(H(s))/2)⁻¹‖` | `IsInverseSincBound H κ` | `IsInverseSincBound` |
| `T₀`, the time scale | `timeScale H K κ` | `timeScale` |
| a Taylor polynomial, with `K = S.k + 1`, `T₀ = S.T₀`, and `2κK/T₀ = S.r` | `TaylorPolynomial S (E →L[ℂ] E)` | `TaylorPolynomial`, `JetScale` |
| the norms of Definition 4.2 have the order `K` and the time scale `T₀` | `HasOrderAndTimeScale S K T₀ κ` | `HasOrderAndTimeScale` |
| the same with the time scale `T₀` of `H` | `IsScaleOf S H K κ` | `IsScaleOf` |
| `Ĥ`, the Taylor polynomial of `H(s + x)` | `IsTaylorPolynomial Ĥ (Pi.single 0 H)` | `IsTaylorPolynomial` |
| `Ĥ_T`, the Taylor polynomial of `H_T(s + x)` | `IsTaylorPolynomial ĤT (corrections H)` | `IsTaylorPolynomial` |
| the coefficient `A_(n,j)` | `A.coeff (n, j)` | `Jet.coeff` |
| the norm of a Taylor polynomial `A` | `‖A‖` | from `Jet.weightEquiv` in [Corrections/Jets.lean](ContinuousEvolutions/Corrections/Jets.lean), with its formula in `taylorPolynomial_spec` |
| the norm of `A` through order `n` in `1/T` | `Jet.normUpTo n A` | the norm of the projection `Jet.trunc` in [Corrections/Jets.lean](ContinuousEvolutions/Corrections/Jets.lean) |
| `T⁻¹ ∂ₓ` on Taylor polynomials | `Jet.d S` | `Jet.d` |
| `Z` is Gevrey of order `a`, without and with named constants | `IsGevreyOfOrder a Z`, `IsGevreyWith a C D Z` | `IsGevreyOfOrder`, `IsGevreyWith` |
| a set that moves continuously in Hausdorff distance | `IsHausdorffContinuousOn S` | `IsHausdorffContinuousOn` |
| the spectrum of `W(s)` is the disjoint union of compact `S(s)` and `R(s)` that move continuously | `IsSpectralPartition W S R` | `IsSpectralPartition` |
| continuous eigenvalue paths `l i` of `W` split into two groups that never meet, the first with `i ∈ I` | `HasSplitEigenvaluePaths W l I` | `HasSplitEigenvaluePaths` |
| the spectral projection of `W(s)` for the group `S(s)` | `spectralProjection (W s) (S s)` | `spectralProjection` |
| both groups are nonempty at every `s` | `AreNonempty S R` | `AreNonempty` |
| the points of `S` and `R` are at least `δ` apart in the distance `d` | `AreApart d S R δ` | `AreApart` |
| `H` is `δ`-split with projection `P` | `IsSplit dist H δ P` | `IsSplit` |
| `W` is `δ`-split with projection `P`, for unitaries | `IsSplit InnerProductGeometry.angle W δ P` | `IsSplit` |
| `Π` is an orthogonal projection | `IsStarProjection Π` |  |
| `Π(T)` is an orthogonal projection for every integer `T ≥ 1` | `IsProjectionSequence Π` | `IsProjectionSequence` |
| `‖(1 − Q)XP‖`, the leakage of `X` from `P` to `Q` | `leakage X P Q` | `leakage` |

## Statements

The first column is the number printed in the paper. A number in parentheses is a displayed
equation, and a section number marks a statement of the running text. A definition of the paper
may have two rows, one for the Lean definition and one for the theorem that proves the facts
stated with it. The other Lean definitions that belong to a row are listed after its sentence.

In Theorem 3.3, (3.7), Lemma 3.6, and Lemma 3.7, H is a non-aliased family of Hamiltonians of class
C^K, and the corrections are those of (3.14). Equation (3.4), the properties in Definition 3.4, and
Lemma 3.5 hold for any corrections of Definition 3.1. In Definition 4.1, Lemmas 4.3 and 4.4, Theorem 4.5,
and Corollary 4.8, H is again non-aliased, of class C^K or Gevrey as stated, and κ bounds the norm
of the inverse of sinc(ad H(s)/2) for every s. The bounds over one unit are for s between 1/(2T)
and 1 − 1/(2T).

| Number | Statement | Declaration | File |
| --- | --- | --- | --- |
| Theorem A | For a smooth non-aliased H, one sequence of smooth Hermitian corrections, each a function of H and its derivatives at the same point, brings the corrected evolution within O(T^(1−K)) of the interior product for every K ≥ 2. | `exists_corrections_all_orders` | [TransferAllOrders.lean](ContinuousEvolutions/Statements/TransferAllOrders.lean#L22) |
| Theorem B | For smooth unitaries whose spectra split into two nonempty compact groups that move continuously and stay disjoint, the interior product carries projections close to P up to O(T^(1−K)), and the full product has leakage O(T^(−m)) if the derivatives of P of orders 1, …, m − 1 vanish at both ends. | `adiabatic_transport_of_partition` | [TransportSpectralGroups.lean](ContinuousEvolutions/Statements/TransportSpectralGroups.lean#L22) |
| (2.1) | A continuous generator on a closed interval has an evolution. | `exists_evolution` | [Preliminaries.lean](ContinuousEvolutions/Preliminaries.lean) |
| (2.1) | A continuous family of Hamiltonians has only one evolution on the interval. | `IsEvolution.unique` | [Preliminaries.lean](ContinuousEvolutions/Preliminaries.lean) |
| (2.1) | The evolution of a family of Hamiltonians is unitary at every time of the interval. | `IsEvolution.unitary_path` | [Preliminaries/Paths.lean](ContinuousEvolutions/Preliminaries/Paths.lean) |
| Definition 2.1 | The evolution U of H solves U′ = −iHU and starts at 1, and the evolution from t₀ to t₁ is U(t₁)U(t₀)⁻¹, written with U(t₀)† in Lean. Also `evolution`, `evolutionBetween`. | `IsEvolution` | [Evolution.lean](ContinuousEvolutions/Definitions/Evolution.lean#L21) |
| Definition 2.1 | The formulas with U(t₀)† and with U(t₀)⁻¹ for the evolution between two times agree. | `IsEvolution.between_eq_mul_inverse` | [Preliminaries.lean](ContinuousEvolutions/Preliminaries.lean) |
| Section 2 | The product of the samples is the product of the evolutions of the constant Hamiltonians H(j/T) over successive units of time. | `product_eq_constant_evolutions` | [Preliminaries.lean](ContinuousEvolutions/Preliminaries.lean) |
| Definition 2.2 | The product multiplies the samples at 0, 1/T, …, (T − 1)/T with later factors on the left, and the interior product leaves out the sample at 0. Also `orderedProd`, `product`, `interiorProduct`. | `sample` | [Product.lean](ContinuousEvolutions/Definitions/Product.lean#L19) |
| Definition 2.3 | The adjoint map of H sends X to HX − XH. | `adjointMap` | [AdjointMap.lean](ContinuousEvolutions/Definitions/AdjointMap.lean#L19) |
| (2.2) | The exponential of iτ times the adjoint map of H is conjugation by exp(iτH). | `exp_adjointMap_apply` | [Preliminaries/Exponential.lean](ContinuousEvolutions/Preliminaries/Exponential.lean) |
| Definition 3.1 | The corrections Yₙ are Hermitian families with K − n continuous derivatives, and they define the corrected Hamiltonian, its evolutions, the integrals αₘ(s), and the root L(s). Also `correctedHamiltonian`, `correctedEvolution`, `unitEvolution`, `interiorEvolution`, `taylorCoeff`, `alpha`, `root`. | `IsCorrections` | [CorrectedEvolution.lean](ContinuousEvolutions/Definitions/CorrectedEvolution.lean#L21) |
| Definition 3.1 | L(s) is zero exactly when all αₘ(s) vanish, and otherwise it is the only positive root of its equation. | `root_spec` | [Matching/Root.lean](ContinuousEvolutions/Matching/Root.lean) |
| Definition 3.2 | A Hamiltonian is non-aliased if no two points of its spectrum differ by a nonzero multiple of 2π, and its width is the distance between the extreme points of its spectrum. Also `spectralWidth`, `IsNonAliasedFamily`. | `IsNonAliased` | [NonAliased.lean](ContinuousEvolutions/Definitions/NonAliased.lean#L21) |
| Theorem 3.3 | The interior product differs from the corrected evolution by at most the explicit sum (3.3), hence by O(T^(1−K)) for fixed K, and the errors of the two in carrying one projection to another differ by at most this distance. | `interiorProduct_sub_evolution` | [InteriorProduct.lean](ContinuousEvolutions/Statements/InteriorProduct.lean#L22) |
| (3.4) | The distance between the interior product and the corrected evolution is at most the sum of the errors over the units of time. | `norm_interiorProduct_sub_evolution_le` | [Matching/Product.lean](ContinuousEvolutions/Matching/Product.lean) |
| (3.7) | Over one unit of time, the sample differs from the corrected evolution by at most T^(−K) times the sum of L(s)^K and the Taylor error. | `norm_sample_sub_unitEvolution` | [Matching/UnitError.lean](ContinuousEvolutions/Matching/UnitError.lean) |
| Definition 3.4 | The generator coefficients, the approximate evolution, and the Dyson coefficients describe the corrected evolution in the frame that rotates with H(s). Also `truncatedGenerator`, `approximateEvolution`, `dysonCoeff`, `dysonEndpoint`. | `generatorCoeff` | [ApproximateEvolution.lean](ContinuousEvolutions/Definitions/ApproximateEvolution.lean#L22) |
| Definition 3.4 | The truncated generator is Hermitian, and the approximate evolution is unitary, satisfies the integral equation (3.9), and is the sum of its Dyson series. | `generator_properties` | [Matching/Generator.lean](ContinuousEvolutions/Matching/Generator.lean) |
| (3.11) | The Dyson coefficient of order 0 is 1, and each later one is −i times a sum of integrals of generator coefficients times lower Dyson coefficients. | `dysonCoeff_recursion` | [Matching/Dyson.lean](ContinuousEvolutions/Matching/Dyson.lean) |
| Lemma 3.5 | Replacing H and each correction Yₙ by its Taylor polynomial of degree K − n − 1 at the center of a unit changes the evolution over the unit by at most T^(−K) times the Taylor error. | `approximateEvolution_sub_rotatingEvolution` | [TaylorError.lean](ContinuousEvolutions/Statements/TaylorError.lean#L23) |
| (3.12) | The integral of exp(iτX) over −1/2 ≤ τ ≤ 1/2 is sinc(X/2). | `integral_exp_eq_sinc` | [Matching/Spectrum.lean](ContinuousEvolutions/Matching/Spectrum.lean) |
| Section 3.2 | A family of Hamiltonians is non-aliased exactly when sinc(ad H(s)/2) is invertible for every s in [0,1]. | `isNonAliasedFamily_iff` | [Matching/Spectrum.lean](ContinuousEvolutions/Matching/Spectrum.lean) |
| (3.13) | The n-th correction enters the n-th Dyson coefficient only through the term −i sinc(ad H(s)/2)Yₙ(s). | `dysonEndpoint_eq_sincAd_add` | [Matching/Remainder.lean](ContinuousEvolutions/Matching/Remainder.lean) |
| Lemma 3.6 | For 1 ≤ n < K, the recursive corrections Yₙ make the Dyson coefficients 𝒟ₙ(1/2) vanish, have K − n continuous derivatives, are Hermitian, and depend smoothly on H(s) and its first n derivatives. | `corrections_cancel_dyson` | [CorrectionsCancelDyson.lean](ContinuousEvolutions/Statements/CorrectionsCancelDyson.lean#L22) |
| (3.14) | The n-th correction is −i times the inverse of sinc(ad H(s)/2) applied to the remainder ℛₙ. Also `corrections`. | `correction_recursion` | [Matching/Remainder.lean](ContinuousEvolutions/Matching/Remainder.lean) |
| Lemma 3.7 | With these corrections, the approximate evolution over a unit differs from 1 by at most (L(s)/T)^K. | `norm_one_sub_approximateEvolution` | [DysonTail.lean](ContinuousEvolutions/Statements/DysonTail.lean#L27) |
| Definition 4.1 | The time scale T₀ is the positive solution of the defining equation, or 0 if H is constant. Also `timeScale`. | `IsTimeScale` | [TimeScale.lean](ContinuousEvolutions/Definitions/TimeScale.lean#L28) |
| Definition 4.1 | The time scale exists and is unique. | `timeScale_spec` | [Corrections/TimeScale.lean](ContinuousEvolutions/Corrections/TimeScale.lean) |
| Definition 4.2 | A Taylor polynomial is a polynomial in 1/T and the displacement x with continuous coefficients, from which the terms with n ≥ K or n + j > K are dropped. Also `JetScale`, `Jet`, `Jet.d`. | `TaylorPolynomial` | [TaylorPolynomial.lean](ContinuousEvolutions/Definitions/TaylorPolynomial.lean#L20) |
| Definition 4.2 | The formulas give the product, `T⁻¹ ∂ₓ`, and the weighted norm through each order n < K, including the full norm at n = K − 1. | `taylorPolynomial_spec` | [Corrections/TaylorPolynomial.lean](ContinuousEvolutions/Corrections/TaylorPolynomial.lean) |
| Lemma 4.3 | Each truncated norm is submultiplicative. Products of two polynomials vanishing through order zero and the scaled derivative gain one order, with factor 1/(2κ) for the derivative. Multiplication by exp(iτĤ) on either side costs at most exp(∣τ∣/(5κ)), and sinc(ad Ĥ/2) is invertible with inverse bounded by 9κ/8. | `norm_taylorPolynomial_properties` | [TaylorPolynomialNorm.lean](ContinuousEvolutions/Statements/TaylorPolynomialNorm.lean#L24) |
| Lemma 4.4 | The corrections vanish if H is constant, and otherwise the Taylor polynomials of H_T and H differ by at most 1/(20κ) in norm. Also `IsScaleOf`, `IsTaylorPolynomial`. | `norm_corrections_le` | [CorrectionBound.lean](ContinuousEvolutions/Statements/CorrectionBound.lean#L24) |
| Theorem 4.5 | The interior product differs from the corrected evolution by at most 3T/(40κK) · (T₀/T)^K for every T ≥ 1. | `interiorProduct_sub_evolution_le_timeScale` | [TimeScaleBound.lean](ContinuousEvolutions/Statements/TimeScaleBound.lean#L25) |
| Remark 4.6 | For the scalar Hamiltonian 1/(3/2 − s), the corrections are the coefficients of 1/sinc(ix/2), a series of radius 2π, times the derivatives of H, and T^(−n)Yₙ(s) is unbounded in n for every s and T. | `unbounded_scalar_corrections` | [UnboundedCorrections.lean](ContinuousEvolutions/Statements/UnboundedCorrections.lean#L22) |
| Definition 4.7 | A smooth family is Gevrey of order a ≥ 1 if its j-th derivative is bounded by C Dʲ (j!)ᵃ for all j and some C, D > 0. Also `IsGevreyOfOrder`. | `IsGevreyWith` | [Gevrey.lean](ContinuousEvolutions/Definitions/Gevrey.lean#L21) |
| Corollary 4.8 | For H that is Gevrey of order a with constants C and D, and c = 2κD(1 + 5κC), the distance is at most 3T/(40κK) · (cKᵃ/T)^K, and at the integer K nearest to e⁻¹(T/c)^(1/a) it is O(T^(1−1/a) exp(−(a/e)(T/c)^(1/a))). | `gevrey_comparison` | [GevreyComparison.lean](ContinuousEvolutions/Statements/GevreyComparison.lean#L24) |
| Definition 5.1 | For δ > 0, a family of Hamiltonians or unitaries is δ-split with projection P if its spectrum splits into two nonempty groups that move continuously and stay at distance at least δ, and P(s) is the spectral projection for the first. Also `IsHausdorffContinuousOn`, `IsSpectralPartition`, `spectralProjection`. | `IsSplit` | [Split.lean](ContinuousEvolutions/Definitions/Split.lean#L21) |
| Theorem 5.2 | For δ > 0, a smooth unitary family is δ-split with projection P if and only if it is exp(−iH) for a smooth Hermitian H of width at most 2π − δ that is δ-split with projection P. | `split_iff_logarithm` | [UnitaryLogarithm.lean](ContinuousEvolutions/Statements/UnitaryLogarithm.lean#L24) |
| Lemma 6.1 | If smooth families P₀ = P, P₁, …, P_(K−1) satisfy the two equations for [W,Pₙ] and Pₙ − PPₙ − PₙP, a constant times the sum of the norms of the first n derivatives of P at s bounds the norm of Pₙ(s). | `coefficient_bound` | [CoefficientBound.lean](ContinuousEvolutions/Statements/CoefficientBound.lean#L22) |
| Theorem 6.2 | For δ > 0 and a smooth δ-split unitary family there are projections that the interior product carries up to O(T^(1−K)). Up to the same error, the derivatives of P bound their distance from P and the leakage of the full product, which is O(T^(−m)) if the first m − 1 derivatives of P vanish at both ends. Also `leakage`, `transportError`. | `adiabatic_transport` | [AdiabaticTransport.lean](ContinuousEvolutions/Statements/AdiabaticTransport.lean#L24) |
| Corollary 6.3 | If finitely many continuous paths give the spectrum of the smooth unitaries W(s) and form two groups that never meet, and all derivatives of W of positive order vanish at both ends, the leakage is O(T^(−k)) for every k ≥ 1. | `leakage_of_flat` | [VanishingDerivatives.lean](ContinuousEvolutions/Statements/VanishingDerivatives.lean#L22) |
