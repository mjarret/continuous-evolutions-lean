/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module

public import ContinuousEvolutions.Preliminaries
public import ContinuousEvolutions.Matching.Cancellation
public import ContinuousEvolutions.Matching.Derivatives
public import ContinuousEvolutions.Matching.Dyson
public import ContinuousEvolutions.Matching.Generator
public import ContinuousEvolutions.Matching.Product
public import ContinuousEvolutions.Matching.Regularity
public import ContinuousEvolutions.Matching.Remainder
public import ContinuousEvolutions.Matching.Root
public import ContinuousEvolutions.Matching.Smoothness
public import ContinuousEvolutions.Matching.Spectrum
public import ContinuousEvolutions.Matching.Taylor
public import ContinuousEvolutions.Matching.UnitError
public import ContinuousEvolutions.Matching.WeightedRemainders
public import ContinuousEvolutions.Statements.CorrectionsCancelDyson
public import ContinuousEvolutions.Statements.DysonTail
public import ContinuousEvolutions.Statements.InteriorProduct
public import ContinuousEvolutions.Statements.TaylorError

/-!
# Matching samples and evolutions

The corrections cancel the Dyson coefficients of orders 1 through K − 1.
On each unit we add the remaining Dyson tail to the Taylor error in the rotating frame.
Summing over the interior samples gives Theorem 3.3. The recursion (3.11) is in
`Matching.Dyson` and the Taylor estimate (Lemma 3.5) is in `Statements.TaylorError`.
-/
