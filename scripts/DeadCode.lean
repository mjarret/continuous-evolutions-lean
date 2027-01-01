/-
Copyright (c) 2026 Prabal Adhikari and Michael Jarret. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prabal Adhikari, Michael Jarret
-/
import ContinuousEvolutions

/-!
# Unused declarations

List the declarations of the library that no declaration named in the statement table of
`THEOREMS.md` uses, directly or through other declarations. Declarations that Lean generates from
a used one, such as the projections of a structure, are not listed. Neither are notations, since
proofs do not record them.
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
  let moduleOf (n : Name) : Name := match env.getModuleIdxFor? n with
    | some i => env.header.moduleNames[i.toNat]!
    | none => .anonymous
  let ours (n : Name) : Bool := (`ContinuousEvolutions).isPrefixOf (moduleOf n)
  let mut seen : NameSet := {}
  let mut todo := index
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throwError "MISSING_DECLARATION: {n}"
    let value := (c.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[]
    for m in c.type.getUsedConstants ++ value do
      if ours m && !seen.contains m then todo := m :: todo
  let isNotation (c : ConstantInfo) : Bool :=
    [``ParserDescr, ``TrailingParserDescr, ``Macro, ``PrettyPrinter.Unexpander].any c.type.isConstOf
  -- A generated declaration has no source range or lies in the range of its parent.
  let mut used : Array (Name × DeclarationRange) := #[]
  for n in seen.toList do
    if let some r ← liftCoreM (findDeclarationRanges? n) then
      used := used.push (moduleOf n, r.range)
  let mut unused : Array String := #[]
  for (module, data) in env.header.moduleNames.zip env.header.moduleData do
    unless (`ContinuousEvolutions).isPrefixOf module do continue
    let ranges := used.filterMap fun (m, u) ↦ if m == module then some u else none
    for n in data.constNames do
      if seen.contains n || (env.find? n).any isNotation then continue
      let some r ← liftCoreM (findDeclarationRanges? n) | continue
      let inside := ranges.any fun u ↦
        u.pos.line ≤ r.range.pos.line && r.range.endPos.line ≤ u.endPos.line
      unless inside do
        unused := unused.push s!"UNUSED {module}:{r.range.pos.line} {privateToUserName n}"
  for line in unused.qsort (· < ·) do
    IO.println line
  IO.println s!"UNUSED_COUNT {unused.size}"
