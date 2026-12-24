import OddForest
open Lean

/-! Inspect actual proof-term dependencies, including non-public declarations,
of the explicit classification. The axiom audit lives in Check.lean. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut todo : Array Name := #[``OddForest.classification_explicit]
  let mut seen : NameSet := {}
  let mut project := #[]
  let mut upstream := #[]
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    let ours := (`OddForest).isPrefixOf mod
    if !ours && !(`EvenForest).isPrefixOf mod then continue
    let some info := env.find? name | throwError "Unresolved dependency {name}"
    if ours then project := project.push (mod,name) else upstream := upstream.push (mod,name)
    todo := todo ++ info.type.getUsedConstants
    if let some val := info.value? true then
      todo := todo ++ val.getUsedConstants
  -- These are the published inputs and principal graph lemmas tracked in DEPENDENCIES.md.
  let checked := [``EvenForest.egPath, ``EvenForest.egCycle, ``EvenForest.kopylovCycle,
    ``EvenForest.kopylovPathCycle, ``EvenForest.ore, ``EvenForest.denseHamilton,
    ``EvenForest.hall, ``EvenForest.yuanEvenPath, ``EvenForest.fklvStability,
    ``EvenForest.fklvDense, ``EvenForest.fklvLift, ``EvenForest.diracDense,
    ``EvenForest.partitionFormula, ``EvenForest.spanningCriterion]
  for name in checked do
    unless seen.contains name do throwError "The dependency record needs updating for {name}"
  let rows : Array (Name × Name) := project ++ upstream
  for entry in rows.qsort (fun a b => Name.lt a.2 b.2) do
    logInfo m!"{entry.1} {entry.2}"
  logInfo m!"Dependency totals for OddForest.classification_explicit. OddForest {project.size}, EvenForest {upstream.size}."
