import OddForest

/-!
Audit the source tree and all loaded declarations, including generated code
and private declarations. Adapted from Duo-Lei Wang's even-forest-lean Check.lean.
-/
open Lean OddForest

#print OddForest.Classification
#check @OddForest.lower
#check @OddForest.evenPrefix
#check @OddForest.spanning
#check @OddForest.cycle_range
#print axioms OddForest.lower
#print axioms OddForest.evenPrefix
#print axioms OddForest.spanning
#print axioms OddForest.cycle_range

#check @OddForest.pair_with_triple
#print axioms OddForest.pair_with_triple

#check @OddForest.two_odd
#print axioms OddForest.two_odd

#check @OddForest.RemovedTriple.step
#print axioms OddForest.RemovedTriple.step
#check @OddForest.reduce_to_long
#print axioms OddForest.reduce_to_long
#check @OddForest.at_most_two_long
#print axioms OddForest.at_most_two_long
#check @OddForest.all_triples
#print axioms OddForest.all_triples

#check @OddForest.last_density
#print axioms OddForest.last_density
#check @OddForest.cycle_window
#print axioms OddForest.cycle_window
#check @OddForest.long_not_last
#print axioms OddForest.long_not_last

#check @OddForest.drop_budget
#print axioms OddForest.drop_budget
#check @OddForest.forbids_cut
#print axioms OddForest.forbids_cut
#check @OddForest.saturated_exclusion
#print axioms OddForest.saturated_exclusion
#check @OddForest.small_reduction
#print axioms OddForest.small_reduction

#check @OddForest.small_dense
#print axioms OddForest.small_dense
#check @OddForest.DenseCut.assign
#print axioms OddForest.DenseCut.assign
#check @OddForest.DenseCut.alternating
#print axioms OddForest.DenseCut.alternating
#check @OddForest.at_most_four_long
#print axioms OddForest.at_most_four_long
#check @OddForest.reduce_to_five
#print axioms OddForest.reduce_to_five

#check @OddForest.HardCase.frame
#print axioms OddForest.HardCase.frame
#check @OddForest.Frame.contact
#print axioms OddForest.Frame.contact
#check @OddForest.HardCase.supply_limit
#print axioms OddForest.HardCase.supply_limit
#check @OddForest.Raised.collect
#print axioms OddForest.Raised.collect
#check @OddForest.Frame.positive
#print axioms OddForest.Frame.positive

#check @OddForest.HardCase.projection
#print axioms OddForest.HardCase.projection
#check @OddForest.Projected.tangent
#print axioms OddForest.Projected.tangent
#check @OddForest.Frame.retained
#print axioms OddForest.Frame.retained

#check @OddForest.Frame.energy
#print axioms OddForest.Frame.energy
#check @OddForest.Chosen.both
#print axioms OddForest.Chosen.both
#check @OddForest.Frame.ready
#print axioms OddForest.Frame.ready
#check @OddForest.Ready.start
#print axioms OddForest.Ready.start
#check @OddForest.tight_slots
#print axioms OddForest.tight_slots

#check @OddForest.HallBook.small
#print axioms OddForest.HallBook.small
#check @OddForest.Positions.ordered
#print axioms OddForest.Positions.ordered
#check @OddForest.Frame.bank
#print axioms OddForest.Frame.bank
#check @OddForest.Bank.bad
#print axioms OddForest.Bank.bad

#check @OddForest.Frame.recruits
#print axioms OddForest.Frame.recruits
#check @OddForest.Recruits.block
#print axioms OddForest.Recruits.block
#check @OddForest.Alarm.impossible
#print axioms OddForest.Alarm.impossible
#check @OddForest.Recruits.assign
#print axioms OddForest.Recruits.assign

#check @OddForest.allStarts
#print axioms OddForest.allStarts
#check @OddForest.Recruits.finish
#print axioms OddForest.Recruits.finish
#check @OddForest.Frame.impossible
#print axioms OddForest.Frame.impossible
#check @OddForest.HardCase.impossible
#print axioms OddForest.HardCase.impossible
#check @OddForest.upper
#print axioms OddForest.upper
#check @OddForest.classification
#print axioms OddForest.classification
#check @OddForest.classification_spec
#print axioms OddForest.classification_spec
#check @OddForest.classification_explicit
#print axioms OddForest.classification_explicit
#check @OddForest.classification_maximum
#print axioms OddForest.classification_maximum
#check @OddForest.sharp
#print axioms OddForest.sharp
#check @OddForest.clique_interval
#print axioms OddForest.clique_interval
#check @OddForest.tie_host
#print axioms OddForest.tie_host
#check @OddForest.linear_interval
#print axioms OddForest.linear_interval

/- An independent statement check, with both binomial coefficients expanded. -/
example (n : Nat) (F : List Nat) (hq : 2 ≤ F.length)
    (horders : ∀ k ∈ F, 3 ≤ k ∧ k % 2 = 1) (hn : F.sum ≤ n) :
    let b := (F.sum - F.length) / 2 - 1
    EvenForest.antiRamsey n F =
      max ((F.sum-2)*(F.sum-3)/2) (b*n-(b+1)*b/2)+1 := by
  have ht := OddForest.classification_explicit n F hq horders hn
  dsimp only [EvenForest.chooseTwo] at ht ⊢
  simpa only [Nat.add_sub_cancel, Nat.sub_sub] using ht

/- The same comparison using the vertex lists and actual host colors.
The two conclusions together specify the maximum avoiding palette. -/
example (n : Nat) (F : List Nat) (hq : 2 ≤ F.length)
    (horders : ∀ k ∈ F, 3 ≤ k ∧ k % 2 = 1) (hn : F.sum ≤ n) :
    let b := (F.sum - F.length) / 2 - 1
    let M := max ((F.sum-2)*(F.sum-3)/2) (b*n-(b+1)*b/2)+1
    let count := fun c : EvenForest.Edge n → Nat =>
      ((EvenForest.completeEdges n).map c).eraseDups.length
    let rainbow := fun c : EvenForest.Edge n → Nat =>
      ∃ paths : List (List (Fin n)), (paths.map List.length = F ∧ paths.flatten.Nodup) ∧
        ((paths.flatMap EvenForest.pathEdges).map c).Nodup
    (∃ c, count c=M ∧ ¬rainbow c) ∧ (∀ c, ¬rainbow c → count c≤M) := by
  have ht := OddForest.classification_maximum n F hq horders hn
  dsimp only [EvenForest.chooseTwo, EvenForest.UsesColors,
    EvenForest.HasRainbowCopy, EvenForest.IsCopy] at ht ⊢
  simpa only [Nat.add_sub_cancel, Nat.sub_sub] using ht

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut expected : Nat := 1
  for file in ← System.FilePath.walkDir "OddForest" do
    if file.extension == some "lean" then
      let mod := (String.intercalate "." (file.withExtension "").components).toName
      if (env.getModuleIdx? mod).isNone then
        throwError "Entry point omits {mod}"
      expected := expected + 1
  let mut modules : Nat := 0
  let mut upstream : Nat := 0
  let mut count : Nat := 0
  let mut imported : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    let ours := (`OddForest).isPrefixOf mod
    if ours || (`EvenForest).isPrefixOf mod then
      if ours then modules := modules + 1 else upstream := upstream + 1
      for info in data.constants do
        if ours then count := count + 1 else imported := imported + 1
        if info.isAxiom then throwError "Axiom in {mod} named {info.name}"
        for ax in ← collectAxioms info.name do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "{info.name} in {mod} uses unexpected axiom {ax}"
  if modules != expected then throwError "Expected {expected} project modules, got {modules}"
  if count == 0 || imported == 0 then throwError "Expected both project and upstream declarations"
  logInfo m!"OddForest {count} declarations in {modules} modules. EvenForest {imported} declarations in {upstream} modules. No added or unexpected axioms."
