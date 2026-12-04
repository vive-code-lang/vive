-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Ordinal.Region
import Vive.Core.Optimize.Loops.Info

/-! Read a hoisted flag's setter and propose its natural loop.
    The physical fence checks every entry and excludes writes to
    the same private storage. The source audit verifies the
    recurrence on the original instruction edges. -/
namespace Vive.Core.Native.ViewC.Hoisted
open C.Views (Worker Block)
open C.Views.Hoisted (Set)
open C.Views.Control (name)
open Ordinal (Schedule Audit indices primary)

def fence (w : Worker) (labels : List String) (entry : String) :=
  w.blocks.all fun (src,b) => b.targets.all fun dst =>
    !labels.contains dst || src == entry || labels.contains src && primary b

structure Region (q : CheckedProc) (w : Worker) where
  entry : String
  head : Nat
  gate : Set
  fetch : w.fetch entry = some (.mark gate)
  belongs : ∀ i ∈ List.range q.code.size, name entry = C.label i → i = head
  labels : List String
  start : w.entry ∉ labels
  closed : fence w labels entry
  spec : Schedule
  parsed : Schedule.parse? w.vars gate.guard_ = some spec
  audit : Audit q head (indices q labels) spec

def region? (q : CheckedProc) (w : Worker) (loops : Loops.Info q) (entry : String) : Option (Region q w) := do
  match found : w.fetch entry with
  | some (.mark g) =>
    let head ← ((name entry).drop 1).toNat?
    let region ← loops.regions.toList.find? (·.header == head)
    let labels := region.members.toList.map C.label
    if ok : (∀ i ∈ List.range q.code.size, name entry = C.label i → i = head) ∧ w.entry ∉ labels ∧ fence w labels entry then
      match parsed : Schedule.parse? w.vars g.guard_ with
      | some s =>
        let audit ← Ordinal.inspect? q head (indices q labels) s
        return ⟨entry,head,g,found,ok.1,labels,ok.2.1,ok.2.2,s,parsed,audit⟩
      | none => none
    else none
  | _ => none

def regions (q : CheckedProc) (w : Worker) :=
  let cfg := Thunk.mk fun _ => Loops.discover q
  w.blocks.filterMap fun (l,b) => if b matches .mark _ then region? q w cfg.get l else none

def covers (r : Region q w) (loc : String) (pc : Nat) (op : Op) (slot : Nat) :=
  r.gate.slot == slot && r.labels.contains loc && pc < q.code.size && (Optimizer.Access.ofOp op).any (r.audit.covers pc)

end Vive.Core.Native.ViewC.Hoisted
