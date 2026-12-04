-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Ordinal.Flow
import Vive.Core.Native.ViewC.Ordinal.Entry
import Vive.C.Views.Worker.Control

/-! The true arm of one parsed preheader owns a set of labels.
    Check every incoming C edge, including call continuations. The
    label suffix proposes the set, and the source audit closes its
    corresponding instruction edges. -/
namespace Vive.Core.Native.ViewC.Ordinal

open C.Views (Worker Block)
open C.Views.Preheader (Dispatch)
open C.Views.Control (name)

def single (b : Block) := !(b matches .product _)

def fence (w : Worker) (labels : List String) (entry yes : String) :=
  w.blocks.all fun (src,b) => b.targets.all fun dst =>
    !labels.contains dst || src == entry && dst == yes || labels.contains src && single b

def indices (q : CheckedProc) (labels : List String) : List Nat :=
  let names := labels.map name
  (List.range q.code.size).filter fun i => names.contains (C.label i)

structure Region (q : CheckedProc) (w : Worker) where
  entry : String
  head : Nat
  gate : Dispatch
  fetch : w.fetch entry = some (.preheader gate)
  belongs : ∀ i ∈ List.range q.code.size, name entry = C.label i → i = head
  separate : gate.yes ≠ gate.no
  labels : List String
  start : w.entry ∉ labels
  closed : fence w labels entry gate.yes
  spec : Schedule
  parsed : Schedule.parse? w.vars gate.toGuard = some spec
  audit : Audit q head (indices q labels) spec

private def group (label : String) := match label.splitOn "_" with
  | [id,"ordered",copy,_] => some (id,copy)
  | _ => none

def region? (q : CheckedProc) (w : Worker) (entry : String) : Option (Region q w) := do
  match found : w.fetch entry with
  | some (.preheader d) =>
    let head ← ((name entry).drop 1).toNat?
    let k ← group d.yes
    let labels := (w.blocks.map Prod.fst).filter (group · == some k)
    if shape : (∀ i ∈ List.range q.code.size, name entry = C.label i → i = head) ∧
        d.yes ≠ d.no ∧ w.entry ∉ labels ∧ fence w labels entry d.yes then
      match ok : Schedule.parse? w.vars d.toGuard with
      | some spec =>
        guard (!spec.windows.isEmpty)
        let cert ← inspect? q head (indices q labels) spec
        return ⟨entry,head,d,found,shape.1,shape.2.1,labels,shape.2.2.1,shape.2.2.2,spec,ok,cert⟩
      | none => none
    else none
  | _ => none

def regions (q : CheckedProc) (w : Worker) :=
  w.blocks.filterMap fun (l,b) => if b matches .preheader _ then region? q w l else none

def proves (all : List (Region q w)) (loc : String) (pc : Nat) (op : Op) :=
  pc < q.code.size && (Optimizer.Access.ofOp op).any fun a => all.any fun r => r.labels.contains loc && r.audit.covers pc a

end Vive.Core.Native.ViewC.Ordinal
