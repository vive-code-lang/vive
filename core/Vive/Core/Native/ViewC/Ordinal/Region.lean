-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Membership
import Vive.Core.Native.ViewC.Ordinal.Flow
import Vive.Core.Native.ViewC.Iteration.Capture
import Vive.C.Views.Worker.Control

/-! The true arm of one parsed preheader owns a set of labels.
    Check every incoming C edge, including call continuations. The
    label suffix proposes the set, and the source audit closes its
    corresponding instruction edges. -/
namespace Vive.Core.Native.ViewC.Ordinal

open C.Views (Worker Block)
open C.Views.Preheader (Dispatch)
open C.Views.Control (name)

open C.Views.Iteration (Memo)

def carrier (d : Dispatch) : Option (List Memo) → Block
  | none => .preheader d
  | some cells => .opening ⟨d,cells⟩

def primary (b : Block) := b matches
  .jump .. | .assign .. | .packed .. | .byte .. | .branch .. | .call .. | .calculation (.numeric _) | .calculation (.guarded _)

def single (b : Block) := !(b matches .mark _ | .product _ | .increment _ | .opening _)

def inside (head : Nat) (dst : String) (b : Block) : Option (List Memo) → Bool
  | none => single b
  | some ms => match b with
    | .increment i => name dst == C.label head && i.deltas == C.Views.Iteration.steps ms
    | _ => primary b && name dst != C.label head

/-- Every edge into the region either passes its entry gate or stays
    inside the region with an admitted source block. -/
@[inline] def edgeFence (w : Worker) (labels : List String) (entry : String)
    (pass : String → Bool) (stay : String → Block → Bool) :=
  Analysis.withMembers labels.length labels fun member =>
    w.blocks.all fun (src,b) => b.targets.all fun dst =>
      !member dst || src == entry && pass dst || member src && stay dst b

def fence (w : Worker) (labels : List String) (entry yes : String) (head : Nat) (cells : Option (List Memo)) :=
  edgeFence w labels entry (· == yes) (fun dst b => inside head dst b cells)

def indices (q : CheckedProc) (labels : List String) : List Nat :=
  Analysis.withMembers q.code.size (labels.map name) fun member =>
    (List.range q.code.size).filter fun i => member (C.label i)

/-- Read the proposed source PC of a physical entry. -/
def headerPC? (entry : String) := ((name entry).drop 1).toNat?

structure Region (q : CheckedProc) (w : Worker) where
  entry : String
  head : Nat
  gate : Dispatch
  cells : Option (List Memo)
  lanes : List Iteration.Field
  declared : Iteration.Declared w.vars (cells.getD []) lanes
  fetch : w.fetch entry = some (carrier gate cells)
  assigned : name entry = C.label head
  numbered : headerPC? entry = some head
  separate : gate.yes ≠ gate.no
  labels : List String
  start : w.entry ∉ labels
  closed : fence w labels entry gate.yes head cells
  spec : Schedule
  parsed : Schedule.parse? w.vars gate.toGuard = some spec
  audit : Audit q head (indices q labels) spec

private def group (label : String) := match label.splitOn "_" with
  | [id,"ordered",copy,_] => some (id,copy)
  | _ => none

private def check (q : CheckedProc) (w : Worker) (entry : String) (d : Dispatch) (cells : Option (List Memo))
    (found : w.fetch entry = some (carrier d cells)) : Option (Region q w) := do
  let ⟨head,numbered⟩ ← (headerPC? entry).attach
  let k ← group d.yes
  let labels := (w.blocks.map Prod.fst).filter (group · == some k)
  if shape : name entry = C.label head ∧ d.yes ≠ d.no ∧
      w.entry ∉ labels ∧ fence w labels entry d.yes head cells then
    match ok : Schedule.parse? w.vars d.toGuard with
    | some spec =>
      guard (cells.isSome || !spec.windows.isEmpty)
      let lanes ← Iteration.declared? w.vars (cells.getD [])
      let cert ← inspect? q head (indices q labels) spec (lanes.val.flatMap Iteration.Field.lanes)
      return ⟨entry,head,d,cells,lanes,lanes.property,found,shape.1,numbered,shape.2.1,labels,shape.2.2.1,shape.2.2.2,spec,ok,cert⟩
    | none => none
  else none

def region? (q : CheckedProc) (w : Worker) (entry : String) : Option (Region q w) :=
  match found : w.fetch entry with
  | some (.preheader d) => check q w entry d none found
  | some (.opening o) => check q w entry o.gate (some o.locals) found
  | _ => none

def regions (q : CheckedProc) (w : Worker) :=
  w.blocks.filterMap fun (l,b) => if b matches .preheader _ | .opening _ then region? q w l else none

def proves (all : List (Region q w)) (loc : String) (pc : Nat) (op : Op) (earlier := false) :=
  pc < q.code.size && (Optimizer.Access.ofOp op).any fun a => all.any fun r => r.labels.contains loc && r.audit.covers pc a earlier

end Vive.Core.Native.ViewC.Ordinal

