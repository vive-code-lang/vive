-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.SavedSlots
import Vive.Analysis.SilentReturns
import Vive.Core.Optimize.Entries
import Vive.Core.Parallel.Site

/-! Shared bank and parallel-call facts for native call pruning and its
    certificate reader. The reader checks the proposed marks at each edge. -/
namespace Vive.Core.Optimizer
open Vive.Analysis

private def indices (p : Checked) : Std.HashMap String Nat :=
  Std.HashMap.ofList (p.procs.zipIdx.map fun (q,id) => (q.decl.name,id))

private def savedSlots (p : Checked) (ids : Std.HashMap String Nat)
    (seeds : SavedSlots.Slots) : SavedSlots.Plan := Id.run do
  if seeds.isEmpty then return .marked {}
  let mut aliases : SavedSlots.Adjacent := {}
  for (q,id) in p.procs.zipIdx do
    for ins in q.code do
      match ins with
      | .step (.move s d) .. => aliases := SavedSlots.connect aliases (id,s) (id,d)
      | .step (.call name _ args _) .. =>
        for (a,i) in args.zipIdx do aliases := SavedSlots.connect aliases (id,a) (ids.get! name,i)
      | _ => pure ()
  return SavedSlots.closure seeds aliases

private def silentTable (p : Checked) (ids : Std.HashMap String Nat) : Std.HashMap String Bool :=
  let procs := p.procs.toArray
  let graph : SilentReturns.Graph := fun (id,pc) => do
    let q ← procs[id]?
    match ← q.code[pc]? with
    | .ret ok => some (.ret ok)
    | .jump dst => some (.jump dst)
    | .step (.call name _ _ []) .. =>
      guard q.decl.body[pc]!.tailCall
      return .tail (← ids[name]?)
    | _ => none
  let results := SilentReturns.entries procs.size graph
  Std.HashMap.ofList ((p.procs.zip results.toList).filterMap fun (q,b) => b.map (q.decl.name, ·))

/-- A jump or a tail transfer performs no work before its callee. Other
    instructions can have observable effects even when their return is known. -/
def silentReturns (p : Checked) : Std.HashMap String Bool :=
  if p.procs.any Parallel.hasGate then silentTable p (indices p) else {}

structure Calls.Facts where
  saves : SavedSlots.Plan
  silent : Std.HashMap String Bool
  restores : Bool
  joined : Bool
  freshRoot : Bool

/-- Seed the alias closure and identify whether any edges can be pruned.
    Recursive calls to the root may carry saved rows even with a fresh entry. -/
def Calls.analyze (p : Checked) (root : String) (fresh : Bool) : Facts := Id.run do
  let mut restores := false
  let mut joined := false
  let mut freshRoot := fresh
  let isEntry := (p.entryIndex root).contains
  let mut seeds : SavedSlots.Slots := {}
  for (q,id) in p.procs.zipIdx do
    let linkedSaves := match q.decl.nativeLeaf with | some (.linked w) => w.banks | _ => false
    if linkedSaves || (!fresh && isEntry q.decl.name) then
      for i in [:q.decl.args.length] do seeds := seeds.insert (id,i)
    for ins in q.code do
      match ins with
      | .step (.bank (.save s _)) .. => seeds := seeds.insert (id,s)
      | .step (.bank (.restore ..)) .. => restores := true
      | .step .joinStart .. => joined := true
      | .step (.call name ..) .. => if name == root then freshRoot := false
      | _ => pure ()
  let ids := if joined || !seeds.isEmpty then indices p else {}
  return ⟨savedSlots p ids seeds, if joined then silentTable p ids else {}, restores, joined, freshRoot⟩

/-- Workers omitted from the table have no saved rows. -/
def Calls.Facts.masks (f : Facts) (p : Checked) : Std.HashMap String (List Nat) := Id.run do
  if let .marked slots := f.saves then
    if slots.isEmpty then return {}
  return Std.HashMap.ofList (p.procs.zipIdx.map fun (q,id) =>
    (q.decl.name,(List.range q.decl.slots.length).filter (f.saves.mayHold id)))

end Vive.Core.Optimizer
