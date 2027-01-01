/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
import ContinuousEvolutions
import Lean.Util.CollectAxioms

/-!
# Axiom check

Check that every declaration named in the statement table of `THEOREMS.md` exists and has a
docstring, and that every declaration of the library, including private and generated
declarations, depends only on `propext`, `Classical.choice`, and `Quot.sound`.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let index : List Name := [
    `ContinuousEvolutions.exists_corrections_all_orders,
    `ContinuousEvolutions.adiabatic_transport_of_partition,
    `ContinuousEvolutions.exists_evolution,
    `ContinuousEvolutions.IsEvolution.unique,
    `ContinuousEvolutions.IsEvolution.unitary_path,
    `ContinuousEvolutions.IsEvolution.between_eq_mul_inverse,
    `ContinuousEvolutions.IsEvolution,
    `ContinuousEvolutions.product_eq_constant_evolutions,
    `ContinuousEvolutions.sample,
    `ContinuousEvolutions.product,
    `ContinuousEvolutions.adjointMap,
    `ContinuousEvolutions.exp_adjointMap_apply,
    `ContinuousEvolutions.IsCorrections,
    `ContinuousEvolutions.root_spec,
    `ContinuousEvolutions.IsNonAliased,
    `ContinuousEvolutions.interiorProduct_sub_evolution,
    `ContinuousEvolutions.norm_interiorProduct_sub_evolution_le,
    `ContinuousEvolutions.norm_sample_sub_unitEvolution,
    `ContinuousEvolutions.generatorCoeff,
    `ContinuousEvolutions.generator_properties,
    `ContinuousEvolutions.dysonCoeff_recursion,
    `ContinuousEvolutions.approximateEvolution_sub_rotatingEvolution,
    `ContinuousEvolutions.integral_exp_eq_sinc,
    `ContinuousEvolutions.isNonAliasedFamily_iff,
    `ContinuousEvolutions.dysonEndpoint_eq_sincAd_add,
    `ContinuousEvolutions.corrections_cancel_dyson,
    `ContinuousEvolutions.correction_recursion,
    `ContinuousEvolutions.norm_one_sub_approximateEvolution,
    `ContinuousEvolutions.IsTimeScale,
    `ContinuousEvolutions.timeScale,
    `ContinuousEvolutions.timeScale_spec,
    `ContinuousEvolutions.TaylorPolynomial,
    `ContinuousEvolutions.taylorPolynomial_spec,
    `ContinuousEvolutions.norm_taylorPolynomial_properties,
    `ContinuousEvolutions.norm_corrections_le,
    `ContinuousEvolutions.interiorProduct_sub_evolution_le_timeScale,
    `ContinuousEvolutions.unbounded_scalar_corrections,
    `ContinuousEvolutions.IsGevreyWith,
    `ContinuousEvolutions.IsGevreyOfOrder,
    `ContinuousEvolutions.gevrey_comparison,
    `ContinuousEvolutions.IsSplit,
    `ContinuousEvolutions.split_iff_logarithm,
    `ContinuousEvolutions.coefficient_bound,
    `ContinuousEvolutions.adiabatic_transport,
    `ContinuousEvolutions.leakage_of_flat,
    `ContinuousEvolutions.evolution,
    `ContinuousEvolutions.evolutionBetween,
    `ContinuousEvolutions.sample,
    `ContinuousEvolutions.orderedProd,
    `ContinuousEvolutions.interiorProduct,
    `ContinuousEvolutions.correctedHamiltonian,
    `ContinuousEvolutions.correctedEvolution,
    `ContinuousEvolutions.unitEvolution,
    `ContinuousEvolutions.interiorEvolution,
    `ContinuousEvolutions.taylorCoeff,
    `ContinuousEvolutions.alpha,
    `ContinuousEvolutions.root,
    `ContinuousEvolutions.spectralWidth,
    `ContinuousEvolutions.IsNonAliasedFamily,
    `ContinuousEvolutions.truncatedGenerator,
    `ContinuousEvolutions.approximateEvolution,
    `ContinuousEvolutions.dysonCoeff,
    `ContinuousEvolutions.dysonEndpoint,
    `ContinuousEvolutions.corrections,
    `ContinuousEvolutions.IsTimeScale,
    `ContinuousEvolutions.JetScale,
    `ContinuousEvolutions.Jet,
    `ContinuousEvolutions.Jet.d,
    `ContinuousEvolutions.IsGevreyWith,
    `ContinuousEvolutions.IsHausdorffContinuousOn,
    `ContinuousEvolutions.IsSpectralPartition,
    `ContinuousEvolutions.spectralProjection,
    `ContinuousEvolutions.leakage,
    `ContinuousEvolutions.transportError]
  for name in index do
    unless env.contains name do
      throwError "MISSING_DECLARATION: {name}"
    unless (← findDocString? env name).isSome do
      throwError "MISSING_DOCSTRING: {name}"
  let mut state : CollectAxioms.State := {}
  let mut count := 0
  for (module, data) in env.header.moduleNames.zip env.header.moduleData do
    unless (`ContinuousEvolutions).isPrefixOf module do continue
    for name in data.constNames do
      state := (((CollectAxioms.collect name).run env).run state).2
      count := count + 1
  for ax in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "UNEXPECTED_AXIOM: {ax}"
    IO.println s!"AXIOM {ax}"
  IO.println s!"INDEX_OK {index.length} declarations"
  IO.println s!"AXIOMS_OK {count} declarations"
