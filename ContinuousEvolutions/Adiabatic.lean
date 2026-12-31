/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
module

public import ContinuousEvolutions.Adiabatic.DerivativeBounds
public import ContinuousEvolutions.Adiabatic.Eigenvalues
public import ContinuousEvolutions.Adiabatic.Endpoints
public import ContinuousEvolutions.Adiabatic.Evolution
public import ContinuousEvolutions.Adiabatic.Freezing
public import ContinuousEvolutions.Adiabatic.JetFormula
public import ContinuousEvolutions.Adiabatic.Leakage
public import ContinuousEvolutions.Adiabatic.LocalEstimate
public import ContinuousEvolutions.Adiabatic.Nenciu
public import ContinuousEvolutions.Adiabatic.Preparation
public import ContinuousEvolutions.Adiabatic.Recursion
public import ContinuousEvolutions.Adiabatic.Riesz
public import ContinuousEvolutions.Adiabatic.Scaling
public import ContinuousEvolutions.Adiabatic.Separation
public import ContinuousEvolutions.Adiabatic.SpectralFamily
public import ContinuousEvolutions.Adiabatic.Superadiabatic
public import ContinuousEvolutions.Statements.AdiabaticTransport
public import ContinuousEvolutions.Statements.VanishingDerivatives

/-!
# Adiabatic transport and leakage at the endpoints

The corrected evolution carries Nenciu’s projection. The comparison transfers the
transport bound to the interior product. Only derivatives of P at the two ends
enter the resulting leakage bound for the full product.
-/
