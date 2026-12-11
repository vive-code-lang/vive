-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallBounds.Plan
import Vive.Core.Optimize.EffectPlan
import Vive.Core.Optimize.ReturnBounds.Certificate
import Vive.Core.Optimize.Elision.Certificate
import Vive.Core.Optimize.FixedGroups.Preflight
import Vive.Core.Optimize.Loops.Incoming.Certificate
import Vive.Core.StoredWordPlan
import Vive.Core.WindowBounds

/-! Each bounds decision names the evidence for one site in the selected worker. -/
namespace Vive.Core.Optimizer

inductive Body where
  | ordinary | guarded | full

/-- The first sufficient proof determines which worker bodies may omit the check. -/
inductive BoundsAt where
  | unknown | simplified | preflight | range | window | difference | entry | callWindow | returned | guardedRange | fullStore
  deriving BEq, Inhabited

def BoundsAt.admits : BoundsAt → Body → Bool
  | .unknown, _ | .guardedRange, .ordinary => false
  | .fullStore, .full => true
  | .fullStore, _ => false
  | _, _ => true

def BoundsAt.ordinary (b : BoundsAt) := b.admits .ordinary

def BoundsAt.producer : BoundsAt → String
  | .unknown => "checked fallback"
  | .simplified => "access simplification"
  | .preflight => "fixed-group preflight"
  | .range => "worker range"
  | .window => "window bound"
  | .difference => "difference-bounds"
  | .entry => "loop entry"
  | .callWindow => "incoming byte extent"
  | .returned => "returned index"
  | .guardedRange => "guarded worker range"
  | .fullStore => "full worker store"

namespace Elision

/-- A cloned or rewritten instruction cannot borrow a check at this PC
    unless the planned and emitted addresses coincide in all four fields. -/
def sameAddress (p : CheckedProc) (pc : Nat) (op : Op) :=
  (Access.ofOp op).any fun a => decide (p.code[pc]?.bind Access.atInstr = some a)

/-- A local request and a batch of requests use the same checked bodies. -/
structure AddressPlan (graph : Checked) (inputs : InputPlan) where
  bodies : {b // b = CallFrame.bodies graph}
  frames : Frames
  origin : ∃ request, frames = Frames.infer (CallFrame.bodies graph) inputs request

structure Simple (p : CheckedProc) (graph : Checked) (inputs : InputPlan) extends AddressPlan graph inputs where
  sites : Thunk (Sites p frames)

/-- Recheck claims once for all workers of this export. Callers of a different
    export, including a second entry into the same helper, may have smaller views. -/
structure Incoming (graph : Checked) (inputs : InputPlan) where
  root : String
  rows : Loops.ExtentIndex
  checked : ∃ bounds, Loops.Incoming.closed graph root inputs rows bounds

structure Evidence (w : CallBounds.Worker) where
  graph : Checked
  inputs : InputPlan
  summary : EffectPlan
  basic : Simple w.proc graph inputs
  returned : Thunk (Option (ReturnBounds.Certificate w.proc summary.returned inputs))
  groups : List (FixedGroups.Preflight.Field w.proc)
  window : Option (Window.Plan w.proc)
  stored : StoredWord.Plan w.proc
  extents : Incoming graph inputs
  gaps : GapPlan.Plan w.proc := {}
  entries : Sites w.proc basic.frames := {}

/-- A producer names a kind of evidence, never a new address. The current
    instruction supplies the storage, index and entire logical field width. -/
def Evidence.supports (e : Evidence w) (pc : Nat) (a : Access) : BoundsAt → Bool
  | .unknown => false
  | .simplified => e.basic.sites.get.pcs.contains pc
  | .returned => e.returned.get.any (·.admits pc a)
  | .preflight => decide (a.kind = .bytes) && (match a.index with
      | .reg i => e.groups.any (·.admits pc a.owner i a.width)
      | .lit _ => false)
  | .range => a.kind.hasHeader && a.width == 1 && w.ranges.admits false pc a.owner a.index
  | .guardedRange => a.kind.hasHeader && a.width == 1 && w.ranges.admits true pc a.owner a.index
  | .window => decide (a.kind = .words) && a.width == 1 && e.window.any (·.admits pc a.owner a.index)
  | .fullStore => decide (a.kind = .words) && a.width == 1 && (w.proc.code[pc]? matches some (.step (.store ..) ..)) &&
      w.stores.any (·.admits pc a.owner a.index)
  | .difference => a.kind != .host && e.gaps.proves (.indexed pc a.owner a.index a.width)
  | .entry => e.entries.pcs.contains pc
  | .callWindow => a.kind == .bytes && ((e.extents.rows.getD w.proc.decl.name []).lookup a.owner).any fun n =>
      (e.stored.upper? pc a.index).any (fun i => i + a.width ≤ n)

def Evidence.accepts (e : Evidence w) (pc : Nat) (why : BoundsAt) :=
  (w.proc.code[pc]?.bind Access.atInstr).any fun a => e.supports pc a why

/-- Validity is tied to this exact worker, including its guarded and full
    variants. Scalar sites retain one tag each. Loop versions share the
    lazy proof search for local descriptor preservation. -/
structure Table (w : CallBounds.Worker) where
  descriptors : Thunk CallFrame.Plan
  data : Array BoundsAt
  checked : ∃ e : Evidence w, ∀ pc why, data[pc]? = some why → why ≠ .unknown → e.accepts pc why = true

def Table.at (t : Table w) (pc : Nat) (body : Body) :=
  (t.data[pc]?).any (·.admits body)

end Elision
end Vive.Core.Optimizer
