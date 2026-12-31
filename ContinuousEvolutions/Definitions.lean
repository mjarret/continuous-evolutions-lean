/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module

public import ContinuousEvolutions.Definitions.Basic
public import ContinuousEvolutions.Definitions.Evolution
public import ContinuousEvolutions.Definitions.Product
public import ContinuousEvolutions.Definitions.AdjointMap
public import ContinuousEvolutions.Definitions.CorrectedEvolution
public import ContinuousEvolutions.Definitions.NonAliased
public import ContinuousEvolutions.Definitions.ApproximateEvolution
public import ContinuousEvolutions.Definitions.Recursion
public import ContinuousEvolutions.Definitions.TimeScale
public import ContinuousEvolutions.Definitions.Truncation
public import ContinuousEvolutions.Definitions.TaylorPolynomial
public import ContinuousEvolutions.Definitions.TaylorExpansion
public import ContinuousEvolutions.Definitions.Gevrey
public import ContinuousEvolutions.Definitions.SpectralPartition
public import ContinuousEvolutions.Definitions.Split
public import ContinuousEvolutions.Definitions.Transport

/-!
# Definitions

Families are functions of a real variable. Regularity, spectral conditions, and estimates
concern only their values on the specified interval.
We work with bounded operators on a complex Hilbert space. Many definitions and proofs
apply to any complex C⋆-algebra.

## Conventions

* Derivatives are in norm and one-sided at the ends. The derivative where a function is not
  differentiable and the supremum of a set of real numbers that is empty or has no
  upper bound are zero.
* The evolution is chosen on the specified interval. Values outside it are unspecified.
  When there is no solution we use the identity. The inverse of a nonunit is zero.
* Empty products are one, empty sums and quotients by zero are zero.
* The width of an empty spectrum is zero. Continuous functional calculus gives zero if
  its normality or continuity conditions fail.
* Mathlib gives zero for the integral of a nonintegrable function and for a nonsummable series.
-/
