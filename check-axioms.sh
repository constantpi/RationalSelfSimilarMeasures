#!/usr/bin/env bash
set -euo pipefail

CDPATH= cd -- "$(dirname -- "${BASH_SOURCE[0]}")"

# Lake refreshes changed sources and replays diagnostics for up-to-date modules.
if ! build_output=$(lake build --no-ansi --log-level=warning 2>&1); then
  printf '%s\n' "$build_output" >&2
  exit 1
fi
printf '%s\n' "$build_output"

# Inspect Lean diagnostics, including those for examples that do not persist.
has_sorry=0
while IFS= read -r line; do
  case "$line" in
    "warning: RationalSelfSimilarMeasures.lean:"*': declaration uses `sorry`' | \
    "warning: RationalSelfSimilarMeasures/"*': declaration uses `sorry`')
      has_sorry=1
      ;;
  esac
done <<< "$build_output"
if (( has_sorry )); then
  printf '%s\n' "Lean reported unfinished proofs in RationalSelfSimilarMeasures sources." >&2
else
  printf '%s\n' "No sorry/admit warnings in RationalSelfSimilarMeasures sources."
fi

lake env lean --stdin <<'LEAN'
import Lean
import RationalSelfSimilarMeasures

open Lean

set_option maxHeartbeats 0 in
#eval show MetaM Unit from do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let isLocal := Name.isPrefixOf `RationalSelfSimilarMeasures
  let declarations := env.const2ModIdx.toArray.filterMap fun (declaration, index) =>
    let moduleName := modules[index.toNat]!
    if isLocal moduleName then some (declaration, moduleName) else none

  -- Use Lean's cached axiom dependencies for imported declarations.
  let mut used : Std.HashSet Name := {}
  let mut dependents : Std.HashMap Name (Array (Name × Name)) := {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for (declaration, moduleName) in declarations do
    for axiomName in ← collectAxioms declaration do
      used := used.insert axiomName
      if !allowed.contains axiomName then
        dependents := dependents.alter axiomName fun entries =>
          some ((entries.getD #[]).push (declaration, moduleName))
  let axioms := used.toArray.qsort (fun a b => a.toString < b.toString)
  let disallowed := axioms.filter (fun axiomName => !allowed.contains axiomName)
  IO.println s!"Checked {(modules.filter isLocal).size} modules and {declarations.size} declarations."
  let axiomNames := String.intercalate ", " (axioms.map Name.toString).toList
  IO.println s!"Axioms used: {if axioms.isEmpty then "(none)" else axiomNames}"
  if disallowed.isEmpty then
    IO.println "No disallowed axioms."
    return

  for axiomName in disallowed do
    let origin := (env.getModuleIdxFor? axiomName).map fun index => modules[index.toNat]!
    IO.eprintln s!"Disallowed axiom {axiomName} (module {origin.map Name.toString |>.getD "unknown"}):"
    if let some info := env.find? axiomName then
      IO.eprintln s!"  Type: {← Lean.Meta.ppExpr info.type}"
    for (declaration, moduleName) in (dependents[axiomName]?.getD #[]).qsort
        (fun a b => a.1.toString < b.1.toString) do
      IO.eprintln s!"  {declaration} (module {moduleName})"
  throwError "Disallowed axioms found"
LEAN

exit "$has_sorry"
