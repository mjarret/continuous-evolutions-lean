/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
import ContinuousEvolutions

/-!
# Statements of the index

Print the declarations named in the statement table of `THEOREMS.md`, following the paper:
the complete type of each theorem and the body of each definition. The definitions named after
the sentence of a row come at the end.
-/

open ContinuousEvolutions Set Filter
open Complex (I)
open scoped Topology ContDiff

set_option format.width 100

#check @ContinuousEvolutions.exists_corrections_all_orders
#check @ContinuousEvolutions.adiabatic_transport_of_partition
#check @ContinuousEvolutions.exists_evolution
#check @ContinuousEvolutions.IsEvolution.unique
#check @ContinuousEvolutions.IsEvolution.unitary_path
#check @ContinuousEvolutions.IsEvolution.between_eq_mul_inverse
#print ContinuousEvolutions.IsEvolution
#check @ContinuousEvolutions.product_eq_constant_evolutions
#print ContinuousEvolutions.product
#print ContinuousEvolutions.adjointMap
#check @ContinuousEvolutions.exp_adjointMap_apply
#print ContinuousEvolutions.IsCorrections
#check @ContinuousEvolutions.root_spec
#print ContinuousEvolutions.IsNonAliased
#check @ContinuousEvolutions.interiorProduct_sub_evolution
#check @ContinuousEvolutions.norm_interiorProduct_sub_evolution_le
#check @ContinuousEvolutions.norm_sample_sub_unitEvolution
#print ContinuousEvolutions.generatorCoeff
#check @ContinuousEvolutions.generator_properties
#check @ContinuousEvolutions.dysonCoeff_recursion
#check @ContinuousEvolutions.approximateEvolution_sub_rotatingEvolution
#check @ContinuousEvolutions.integral_exp_eq_sinc
#check @ContinuousEvolutions.isNonAliasedFamily_iff
#check @ContinuousEvolutions.dysonEndpoint_eq_sincAd_add
#check @ContinuousEvolutions.corrections_cancel_dyson
#check @ContinuousEvolutions.correction_recursion
#check @ContinuousEvolutions.norm_one_sub_approximateEvolution
#print ContinuousEvolutions.timeScale
#check @ContinuousEvolutions.timeScale_spec
#print ContinuousEvolutions.TaylorPolynomial
#check @ContinuousEvolutions.taylorPolynomial_spec
#check @ContinuousEvolutions.norm_taylorPolynomial_properties
#check @ContinuousEvolutions.norm_corrections_le
#check @ContinuousEvolutions.interiorProduct_sub_evolution_le_timeScale
#check @ContinuousEvolutions.unbounded_scalar_corrections
#print ContinuousEvolutions.IsGevreyOfOrder
#check @ContinuousEvolutions.gevrey_comparison
#print ContinuousEvolutions.IsSplit
#check @ContinuousEvolutions.split_iff_logarithm
#check @ContinuousEvolutions.coefficient_bound
#check @ContinuousEvolutions.adiabatic_transport
#check @ContinuousEvolutions.leakage_of_flat

-- The other definitions named in the table.
#print ContinuousEvolutions.evolution
#print ContinuousEvolutions.evolutionBetween
#print ContinuousEvolutions.sample
#print ContinuousEvolutions.orderedProd
#print ContinuousEvolutions.interiorProduct
#print ContinuousEvolutions.correctedHamiltonian
#print ContinuousEvolutions.correctedEvolution
#print ContinuousEvolutions.unitEvolution
#print ContinuousEvolutions.interiorEvolution
#print ContinuousEvolutions.taylorCoeff
#print ContinuousEvolutions.alpha
#print ContinuousEvolutions.root
#print ContinuousEvolutions.spectralWidth
#print ContinuousEvolutions.IsNonAliasedFamily
#print ContinuousEvolutions.truncatedGenerator
#print ContinuousEvolutions.approximateEvolution
#print ContinuousEvolutions.dysonCoeff
#print ContinuousEvolutions.dysonEndpoint
#print ContinuousEvolutions.corrections
#print ContinuousEvolutions.IsConstantFamily
#print ContinuousEvolutions.IsBigOInvPow
#print ContinuousEvolutions.AreNonempty
#print ContinuousEvolutions.AreApart
#print ContinuousEvolutions.HasWidthAtMost
#print ContinuousEvolutions.IsNearestInteger
#print ContinuousEvolutions.IsProjectionSequence
#print ContinuousEvolutions.IsInverseSincBound
#print ContinuousEvolutions.IsTimeScale
#print ContinuousEvolutions.JetScale
#print ContinuousEvolutions.Jet
#print ContinuousEvolutions.Jet.d
#print ContinuousEvolutions.HasOrderAndTimeScale
#print ContinuousEvolutions.IsScaleOf
#print ContinuousEvolutions.IsTaylorPolynomial
#print ContinuousEvolutions.IsGevreyWith
#print ContinuousEvolutions.IsHausdorffContinuousOn
#print ContinuousEvolutions.IsSpectralPartition
#print ContinuousEvolutions.spectralProjection
#print ContinuousEvolutions.leakage
#print ContinuousEvolutions.transportError
#print ContinuousEvolutions.HasSplitEigenvaluePaths
#print ContinuousEvolutions.HasVanishingEndDerivatives
