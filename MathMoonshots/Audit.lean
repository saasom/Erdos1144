module

import Lean
import Solution

/-!
# Recursive audit of the proof

This module checks all local declarations, including private helper proofs.
The comparison fixture is excluded and any import of it is an error.
-/

#print axioms Erdos.Problem1144.candidateFlipFactor_lt
#print axioms Erdos.Problem1144.candidateFlipLoss_le
#print axioms Erdos.Problem1144.candidate_squarefree_prefix_energy_cylinder_probability_ge
#print axioms Erdos.Problem1144.candidate_exists_squarefree_white_variance_lower_probability
#print axioms Erdos.Problem1144.candidate_admissible_window_iff
#print axioms Erdos.Problem1144.candidate_scheduledGaussianRobustCrossing_uniform
#print axioms Erdos.Problem1144.candidate_scheduledGaussianRobustCrossing_certificate
#print axioms Erdos.Problem1144.erdos1144
#print axioms Erdos.Problem1144.transfer_prime_law
#print axioms Erdos1144.erdos_1144

open Lean in
run_meta do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let targets := #[
    `Erdos.Problem1144.candidateFlipFactor_lt,
    `Erdos.Problem1144.candidateFlipLoss_le,
    `Erdos.Problem1144.candidate_squarefree_prefix_energy_cylinder_probability_ge,
    `Erdos.Problem1144.candidate_exists_squarefree_white_variance_lower_probability,
    `Erdos.Problem1144.candidate_admissible_window_iff,
    `Erdos.Problem1144.candidate_scheduledGaussianRobustCrossing_uniform,
    `Erdos.Problem1144.candidate_scheduledGaussianRobustCrossing_certificate,
    `Erdos.Problem1144.erdos1144,
    `Erdos.Problem1144.transfer_prime_law,
    `Erdos1144.erdos_1144]
  -- Load even non-exported proofs, without relying on precomputed dependency sets.
  let env ← importModules #[{module := `Solution}] {} (level := .private)
  for n in targets do
    let some (.thmInfo _) := env.checked.get.find? n | throwError "Missing theorem {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains && allowed.all axs.contains do
      throwError "Unexpected axioms for {n}, {axs}"
    logInfo m!"{n} depends on {axs}"
  let mut todo : List Name := []
  for mod in env.header.moduleNames do
    if (`Challenge).isPrefixOf mod then throwError "Comparison fixture imported into proof"
    if mod.anyS (· == "OAI") then throwError "Unexpected import {mod}"
  for pkg in #[`Erdos.Problem1144, `Erdos.Problem520, `Solution] do
    let mut mods : Nat := 0
    let mut thms : Nat := 0
    let mut decls : Nat := 0
    for mod in env.header.moduleNames do
      unless pkg.isPrefixOf mod do continue
      mods := mods + 1
      let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
      for c in env.header.moduleData[idx.toNat]!.constants do
        if let .thmInfo _ := c then thms := thms + 1
        decls := decls + 1
        todo := c.name :: todo
    logInfo m!"{pkg} modules {mods}, declarations {decls}, theorem declarations {thms}"
  logInfo m!"Total proof package declarations {todo.length}"
  let mut seen : NameHashSet := {}
  let mut found : NameSet := {}
  let mut sources : NameSet := {}
  let kernel := env.checked.get
  while !todo.isEmpty do
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    if n.anyS (· == "OAI") then throwError "Unexpected dependency {n}"
    let some c := kernel.find? n | throwError "Unknown declaration {n}"
    if let some i := env.getModuleIdxFor? n then
      sources := sources.insert env.header.moduleNames[i.toNat]!
    if let .axiomInfo _ := c then
      unless allowed.contains n do throwError "Forbidden dependency {n}"
      found := found.insert n
    todo := c.type.getUsedConstants.toList ++ todo
    if let some body := c.value? (allowOpaque := true) then todo := body.getUsedConstants.toList ++ todo
    if let .inductInfo i := c then todo := i.all ++ i.ctors ++ todo
    if let .ctorInfo i := c then todo := i.induct :: todo
    if let .recInfo r := c then
      todo := r.all ++ todo
      for rule in r.rules do todo := rule.rhs.getUsedConstants.toList ++ todo
  unless allowed.all found.contains do throwError "Incomplete traversal"
  logInfo m!"Recursive closure {seen.size} declarations from {sources.toArray.size} modules, axioms {found.toArray.qsort Name.lt}"
  logInfo "OAI imports 0, OAI declarations in recursive closure 0"
