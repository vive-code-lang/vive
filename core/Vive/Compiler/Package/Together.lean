-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Admission
import Vive.Compiler.Package.PlanFile

/-! Final object placement for explicitly grouped source workers. -/
namespace Vive.Compiler.Package
open Core Lean

/-- Retain declaration order and exact members. An imported definition
    and a worker ABI for the same name cannot share a local frame. -/
private def uniqueMembers (name : α → String) (same : α → α → Bool)
    (members : List α) : Result (List α) := do
  let mut known : Std.HashMap String α := {}
  let mut out := #[]
  for x in members do
    let n := name x
    if let some previous := known[n]? then
      unless same previous x do throw s!"native.together has incompatible definitions of {n}"
    else
      known := known.insert n x
      out := out.push x
  return out.toList

deriving instance BEq for ResidentCall, Native.RowImage, Native.TableShape

private def pairs [BEq α] (rows : List (String × α)) :=
  uniqueMembers Prod.fst (fun a b => a.2 == b.2) rows

/-- A partial plan may retain a sibling's older source coordinates in a release
    build. Use the same location projection as admission, only on an exact miss. -/
private def combineBodies (debug : Bool) (bodies : List Body) :=
  let normalized := fun (b : Body) => PlanFile.Term.worker {b with decl := InputKey.withoutLocations b.decl}
  uniqueMembers (·.decl.name) (fun a b => PlanFile.Term.same (.worker a) (.worker b) ||
    (!debug && (normalized a).same (normalized b))) bodies

private def combineRecords (debug : Bool) (records : List Record) :=
  uniqueMembers Record.name (fun a b => PlanFile.Term.same (.record a) (.record b) ||
    (!debug && PlanFile.Term.same (.record (InputKey.record a)) (.record (InputKey.record b)))) records

def workerGroup (entries : List Recipe) (policy : RenderPolicy) : Result (Recipe × List Recipe) := do
  let first :: others := entries | throw "native.together needs workers"
  let hints := fun n => (policy.inlineWorkers.getD n {}).toList.mergeSort
  let required := hints first.symbol
  for r in entries do
    if r.host || r.symbol != r.root || !r.stateTypes.isEmpty || !r.freshBanks || r.directEntry?.isSome ||
       r.literalReads.any (·.1 == r.root) then
      throw s!"native.together needs a local worker without a separate ABI or disposer at {r.symbol}"
    unless r.flags == first.flags && r.optimize == first.optimize &&
           r.debugDirs? == first.debugDirs? && hints r.symbol == required &&
           policy.protect.contains r.symbol == policy.protect.contains first.symbol do
      throw s!"native.together needs matching worker policies at {r.symbol}"
  let debug := first.debugDirs?.isSome
  let bodies ← combineBodies debug (entries.flatMap (·.bodies))
  let records ← combineRecords debug (entries.flatMap (·.records))
  let initializers := entries.filterMap (·.initializers?)
  let initializers? ← if initializers.isEmpty then pure none else do
    let is ← combineBodies debug (initializers.flatMap (·.bodies))
    let rs ← combineRecords debug (initializers.flatMap (·.records))
    pure (some (⟨is,rs⟩ : Initializers))
  let effects ← pairs (entries.flatMap (·.effects))
  let residents ← pairs (entries.flatMap (·.residents))
  let rowImages ← pairs (entries.flatMap (·.rowImages))
  let literalReads ← pairs (entries.flatMap (·.literalReads))
  let directCalls := (Std.HashSet.ofList (entries.flatMap (·.directCalls))).toList
  return ({first with bodies, records, initializers?, effects, residents, rowImages, literalReads, directCalls},others)

end Vive.Compiler.Package
