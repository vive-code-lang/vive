-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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

def quiet : Op → Bool
  | .object (.write ..) | .byteStore .. | .returnOctets .. | .call .. => false
  | _ => true

def transmits (dst : Nat) (op : Op) := Frame.Homes.stable op dst && quiet op

private def passes (q : CheckedProc) (slot pc : Nat) : Bool := match q.code[pc]? with
  | some (.step op ..) => transmits slot op
  | _ => true

def Between (p : Frame.Order.Program) (q : CheckedProc) (first last slot : Nat) :=
  ∀ i pc, Reached p q i pc → first < i → i ≤ last → passes q slot pc = true

theorem Between.preserves {p : Frame.Order.Program} {q : CheckedProc} (ok : Between p q first last slot)
    (at_ : Reached p q i pc) (lo : first < i) (hi : i ≤ last) (op : q.code[pc]? = some (.step a y n)) :
    transmits slot a = true := by
  simpa only [passes,op] using ok i pc at_ lo hi

def between (places : Frame.Order.Positions p q) (first last slot : Nat) :
    Result (PLift (Between p q first last slot)) :=
  if h : ∀ pair ∈ places.val, first < pair.1 → pair.1 ≤ last → passes q slot pair.2 = true then
    .ok ⟨fun i pc at_ => h (i,pc) ((places.property i pc).mpr at_)⟩
  else .error "an inner subscript can alter its enclosing view"

structure Link (p : Frame.Order.Program) (q : CheckedProc) (first last src dst : Nat) (idx : Arg)
    (pr : ObjectShape.Projection) : Prop where
  site : ∃ yes no, p.read first = some (.step (.object (.project dst src idx pr)) yes no) ∧ (no ≤ first ∨ last < no)
  before : first < last
  width : dst < q.decl.slots.length
  order : Increasing p first last
  preserved : Between p q first last dst

inductive Route (p : Frame.Order.Program) (q : CheckedProc) (stop : Nat) (leaf : Ty) (target : ObjectShape)
    (end_ : Key) (slot : Nat) : Ty → ObjectShape → Nat → Key → List (Part Key) → Prop where
  | last (at_ : end_.ready = stop) : Route p q stop leaf target end_ slot leaf target slot end_ []
  | via {i : Key} {x : Part Key} (pick : Link p q i.ready (x.next stop).ready src dst i.arg pr)
      (fields : Resolved x p.graph.records ty child pr s ords)
      (tail_ : Route p q stop leaf target end_ slot child s dst (x.next stop) rest) :
      Route p q stop leaf target end_ slot ty pr.parent src i (x::rest)

end Vive.Compiler.Correspondence.Framed.Indexed.Views
