-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed
import Vive.Analysis.SavedSlots
import Vive.Analysis.SilentReturns
import Vive.Core.Optimize.Entries
import Vive.Core.Parallel.Site

/-! Shared bank and parallel-call facts for native call pruning and its
    certificate reader. The reader checks the proposed marks at each edge. -/
namespace Vive.Core.Optimizer
open Vive.Analysis

private def indices (p : Checked) : Std.HashMap String Nat :=
  Indexed.foldl p.procs {} fun ids i q => ids.insert q.decl.name i

private def savedSlots (p : Checked) (ids : Std.HashMap String Nat)
    (seeds : SavedSlots.Slots) : SavedSlots.Plan := Id.run do
  if seeds.isEmpty then return .marked {}
  let aliases := Indexed.foldl p.procs ({} : SavedSlots.Adjacent) fun acc id q =>
    q.code.foldl (init := acc) fun links ins =>
      match ins with
      | .step (.move s d) .. => SavedSlots.connect links (id,s) (id,d)
      | .step (.call name _ args _) .. =>
        let callee := ids.get! name
        Indexed.foldl args links fun out i a => SavedSlots.connect out (id,a) (callee,i)
      | _ => links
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
  Indexed.foldl p.procs {} fun hints id q =>
    if let some ok := results[id]! then hints.insert q.decl.name ok else hints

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

private structure Uses where
  seeds : SavedSlots.Slots := {}
  restores : Bool := false
  joined : Bool := false
  reentry : Bool := false

private def Uses.observe (start : Uses) (q : CheckedProc) (id : Nat) (root : String) : Uses :=
  q.code.foldl (init := start) fun u ins =>
    match ins with
    | .step (.bank (.save s _)) .. => {u with seeds := u.seeds.insert (id,s)}
    | .step (.bank (.restore ..)) .. => {u with restores := true}
    | .step .joinStart .. => {u with joined := true}
    | .step (.call name ..) .. => if name == root then {u with reentry := true} else u
    | _ => u

/-- Seed the alias closure and identify whether any edges can be pruned.
    Recursive calls to the root may carry saved rows even with a fresh entry. -/
def Calls.analyze (p : Checked) (root : String) (fresh : Bool) : Facts :=
  let isEntry := (p.entryIndex root).contains
  let uses := Indexed.foldl p.procs ({} : Uses) fun acc id q =>
    let linkedSaves := match q.decl.nativeLeaf with | some (.linked w) => w.banks | _ => false
    let start := if linkedSaves || (!fresh && isEntry q.decl.name) then
      {acc with seeds := Indexed.foldl q.decl.args acc.seeds fun seeds i _ => seeds.insert (id,i)}
      else acc
    start.observe q id root
  let ids := if uses.joined || !uses.seeds.isEmpty then indices p else {}
  { saves := savedSlots p ids uses.seeds
    silent := if uses.joined then silentTable p ids else {}
    restores := uses.restores
    joined := uses.joined
    freshRoot := fresh && !uses.reentry }

/-- Workers omitted from the table have no saved rows. -/
def Calls.Facts.masks (f : Facts) (p : Checked) : Std.HashMap String (List Nat) := Id.run do
  if let .marked slots := f.saves then
    if slots.isEmpty then return {}
  return Indexed.foldl p.procs {} fun masks id q =>
    masks.insert q.decl.name ((List.range q.decl.slotCount).filter (f.saves.mayHold id))

end Vive.Core.Optimizer
