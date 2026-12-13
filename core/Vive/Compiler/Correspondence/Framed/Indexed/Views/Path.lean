-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Intervals
import Vive.Core.CallTargets
import Vive.Analysis.Reachable
import Vive.Compiler.Correspondence.Framed.Indexed.Check
import Vive.Compiler.Correspondence.Framed.Indexed.Approach

/-! Each link lends the named fields before the next index is
    evaluated. Its descriptor and backing storage remain available. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Views
open Core
open Frame.Order (Increasing Reached)

structure Key where
  ready : Nat
  arg : Arg

def key (x : Index) : Key := ⟨x.value.ready,x.value.value⟩

def Part.next (x : Part Key) (stop : Nat) : Key := x.index?.getD ⟨stop,.lit 0⟩

/-- Primitive steps that preserve every valid region. Calls have no primitive step. -/
def quiet : Op → Bool
  | .object (.lend ..) | .object (.restore ..)
  | .object (.write ..) | .byteStore .. | .returnOctets .. => false
  | _ => true

def quietInstruction : Instr → Bool
  | .step op .. => quiet op
  | _ => true

/-- Each ordinary callee must preserve the backing of a projected member.
    Follow calls in the checked graph, including recursive edges. -/
def quietTargets (graph : Checked) (name : String) : Result (List String) := do
  let q ← Reference.Machine.findProc graph name
  if q.decl.nativeLeaf.isNone && q.code.all quietInstruction then return q.callTargets
  throw s!"{name} may change a backing region"

def preservesBacking (graph : Checked) : Op → Bool
  | .call name .. => (Analysis.Reachable.reachableFromRoots [name] (quietTargets graph)).isOk
  | op => quiet op

def transmits (graph : Checked) (dst : Nat) (op : Op) := Frame.Homes.stable op dst && preservesBacking graph op

structure Link (p : Frame.Order.Program) (q : CheckedProc) (first last src dst : Nat) (idx : Arg)
    (pr : ObjectShape.Projection) : Prop where
  site : ∃ yes no, p.read first = some (.step (.object (.project dst src idx pr)) yes no) ∧ (no ≤ first ∨ last < no)
  before : first < last
  width : dst < q.decl.slots.length
  order : Increasing p first last
  preserved : Frame.Order.Throughout p q first last (transmits p.graph dst)

inductive Route (p : Frame.Order.Program) (q : CheckedProc) (stop : Nat) (leaf : Ty) (target : ObjectShape)
    (end_ : Key) (slot : Nat) : Ty → ObjectShape → Nat → Key → List (Part Key) → Prop where
  | last (at_ : end_.ready = stop) : Route p q stop leaf target end_ slot leaf target slot end_ []
  | via {i : Key} {x : Part Key} (pick : Link p q i.ready (x.next stop).ready src dst i.arg pr)
      (fields : Resolved x p.graph.records ty child pr s ords)
      (tail_ : Route p q stop leaf target end_ slot child s dst (x.next stop) rest) :
      Route p q stop leaf target end_ slot ty pr.parent src i (x::rest)

end Vive.Compiler.Correspondence.Framed.Indexed.Views
