-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.LoopReport.Recipes
import Vive.Core.Native.WorkerSelection

/-! Project a selected worker and its alternatives for package and standalone inspection. -/
namespace Vive.Compiler.LoopReport

open Core Core.Loops
open JsonOutput (encode object)

structure WorkerView where
  worker : Optimizer.Procedure
  profile : String
  selection : Selection worker.proc worker.storedWords
  admittedByteLoans : Bool
  arithmetic : Optimizer.ArithmeticRegion.Assessment
  intervalStores : List Ty := []

def workerViews (plan : Native.SelectedWorkers) (goal : Goal) : List WorkerView :=
  plan.workers.flatMap fun w =>
    (w.loopSelections goal).map fun (profile,s) => ⟨w.toProcedure,profile,s,w.admittedByteLoans,w.arithmetic,w.layout.runStores⟩

private def factLookup (w : Optimizer.Procedure) : Nat → Facts w.proc :=
  let table := Std.HashMap.ofList (w.loops.info.regions.toList.zip w.loops.facts.toList |>.map fun (r,f) => (r.header,f))
  fun header => table[header]!

private def accessFacts (w : Optimizer.Procedure) : JsonOutput.Value :=
  let sites := (w.loops.info.cyclicPCs.toList ++ w.loops.entryBounds.toList).eraseDups.mergeSort (· < ·)
  encode (sites.filterMap fun pc => do
    let a ← Optimizer.Access.atInstr w.proc.code[pc]!
    return object [("pc",encode pc), ("width",encode a.width), ("view",encode a.owner),
      ("entryWindow",encode (w.loops.entryBounds.contains pc)),
      ("ordinary",encode (w.inBounds pc .ordinary)), ("guarded",encode (w.inBounds pc .guarded)),
      ("full",encode (w.inBounds pc .full))])

private def arithmeticJSON (v : WorkerView) : JsonOutput.Value :=
  encode (v.arithmetic.report?.map fun reason => object [
    ("eligible",encode v.arithmetic.plan?.isSome), ("reason",encode reason),
    ("sites",encode (v.arithmetic.sites.map fun (pc,detail) => Report.siteJSON v.worker.proc pc detail))])

private def storageFacts (w : Optimizer.Procedure) : JsonOutput.Value :=
  encode (w.loops.storage.sites.map fun s =>
    object [("metadataInBounds",encode s.metadata), ("missingLivenessReason",encode s.cellReason),
      ("checkedCell",encode s.cell), ("nonzeroLink",encode s.linkedIndex), ("readAhead",encode s.readAhead),
      ("guard", object [("root",encode s.root), ("maskField",encode s.schema.mask),
        ("metadataField",encode s.schema.words), ("cellsField",encode s.schema.cells),
        ("condition",encode "mask < metadataExtent && cellCapacity <= metadataExtent - mask - 1")])])

def WorkerView.json (v : WorkerView) (source : Option String) : JsonOutput.Value :=
  object [
    ("profile", encode v.profile), ("source",encode source),
    ("intervalStores",encode (v.intervalStores.map Ty.spelling)),
    ("ownerInitializers",encode ((v.worker.freshOwners.toList.mergeSort (fun a b => a.1 ≤ b.1)).map fun (pc,ranges) =>
      object [("pc",encode pc),("zeroRanges",encode (ranges.map fun (r : Nat × Nat) => [r.1,r.2]))])),
    ("callSpecialization", object ((v.worker.callContext.map fun c => [
      ("inputs",encode (c.arguments.map fun (i,n) => [i,n.toNat])),("sites",encode c.sites),
      ("originalWork",encode c.originalWork),("residualWork",encode c.residualWork)]).getD [])),
    ("arithmeticRegion",arithmeticJSON v),
    ("baseWordTests",encode (v.worker.loops.wordTests.toList.mergeSort (· < ·))),
    ("baseAccessFacts",accessFacts v.worker), ("storageFacts",storageFacts v.worker),
    ("affineAssessments",Report.affineJSON v.worker.loops.affineAssessments.get),
    ("plan", Report.json v.worker.proc v.worker.loops.info
      (factLookup v.worker) v.selection (describe v.admittedByteLoans))]

def WorkerView.write (v : WorkerView) (origin : String) (write : String → IO Unit) : IO Unit := do
  write s!"[{v.profile}, {origin}] {Report.text v.worker.proc v.worker.loops.info (factLookup v.worker) v.selection (describe v.admittedByteLoans)}"
  if let some reason := v.arithmetic.report? then
    let status := if v.arithmetic.plan?.isSome then "eligible" else "declined"
    let sites := v.arithmetic.sites
    let summary := if sites.any (·.2 == reason) then "" else ", " ++ reason
    write s!"  arithmetic region {status}{summary}"
    for (pc,detail) in sites do write ("    " ++ Report.siteText v.worker.proc pc detail)
  unless v.worker.loops.wordTests.isEmpty do
    let checks := v.worker.loops.wordTests.toList.mergeSort (· < ·)
    write ("  no overflow for any trip at " ++ String.intercalate ", " (checks.map fun pc => s!"^{pc}"))
  unless v.worker.loops.entryBounds.isEmpty do
    let sites := v.worker.loops.entryBounds.toList.mergeSort (· < ·)
    write ("  proved from entry windows at " ++ String.intercalate ", " (sites.map fun pc => s!"^{pc}"))
  for assessment in v.worker.loops.affineAssessments.get do write (Report.affineText assessment)
  for s in v.worker.loops.storage.sites do
    write s!"  storage guard on place {s.root}: mask < metadata extent and capacity <= extent - mask - 1"
    write s!"    proves ^{s.metadata} (metadata extent)"
    if s.readAhead then write s!"    reads the next directory word after a successful borrow at ^{s.cell}"
    write s!"    retains the cell check at ^{s.cell} because {s.cellReason}"

/-- Inspect the selected frames of one lowered package unit. -/
def packageProfiles (plan : Native.SelectedWorkers) : List JsonOutput.Value :=
  ([.speed, .size] : List Goal).flatMap fun goal =>
    (workerViews plan goal).filterMap fun v =>
      if v.worker.loops.info.regions.isEmpty then none
      else some (v.json (some v.worker.proc.decl.sourceName))

end Vive.Compiler.LoopReport
