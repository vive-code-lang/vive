-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Disjoint.Acquire
import Vive.Core.Reference.Library.Adapter.Flow.Reader
import Vive.Core.Reference.Library.Adapter.Structure

namespace Vive.Core.Reference.Library.WordMap.Disjoint
open Adapter
variable {K : Type} [KeyForm K] [DecidableEq K] [QueryKey K]

structure Cursor (K : Type) [KeyForm K] [DecidableEq K] [QueryKey K] extends Request K where
  i : Nat
  saved : Slots

inductive Phase where
  | start (o : Outcome) | visit (hit : Bool) | done
  deriving DecidableEq
def phases : List Phase :=
  [.start .scratch,.start .conflict,.start .tickets,.start .values,.start .accepted,.visit true,.visit false,.done]
theorem covers (k : Phase) : k ∈ phases := by
  cases k <;> try decide
  all_goals rename_i b;cases b <;> decide
namespace Cursor
variable (x : Cursor K)
def matches_ : Phase → Prop
  | .start o => x.i=0 ∧ x.outcome=o
  | .visit b => x.outcome=.accepted ∧ x.i<x.r.n ∧ x.r.hit x.i=b
  | .done => x.outcome=.accepted ∧ x.i=x.r.n
def current := x.r.split x.i
def moved := x.r.move x.current x.i
def scratch := x.plan.owner x.stop
def account : Nat → Memory
  | 0 => x.mem | 1 => x.plan.mem | 2 => x.second.2 | 3 => x.third.2
  | 4 => x.undo x.third.2 | _ => x.memory x.outcome
end Cursor

variable (K) in
def Group (k : Phase) := {x : Cursor K // x.matches_ k}
def start (x : Request K) : Sigma (Group K) := ⟨.start x.outcome,⟨x,0,#[]⟩,rfl,rfl⟩

inductive Mark where
  | n | i | next | marker | pos | hash | mask
  deriving DecidableEq
inductive Data where
  | map | view | fresh | scratch | keys | values | cells | movedKeys | movedValues | movedCells
  | payload | key
  deriving DecidableEq
abbrev Part := Payload Mark Data
abbrev Slot := Symbol Mark Part
abbrev Frame := Structured Mark Data
def obj (v : Data) : Slot := .object (.atom v)
def num (m : Mark) : Part := .word (.ref m)
def entry : Part := .tuple [num .hash,.atom .key,.atom .payload]
def ticket : Part := .tuple [num .pos,num .hash,.atom .key]
def owner : Part := .tuple [.atom .cells,num .mask]
def held : Part := .tuple [owner,.atom .keys,num .n]
def reg (m : Mark) : Slot := .word (.ref m)
def args : Frame := #[obj .map,obj .view,.vacant,.vacant]
def output : Frame := #[.vacant,obj .view,.object held,obj .values]

def fields (x : Cursor K) (units : Nat) : Env Mark Data where
  scalar
    | .n => x.r.n.toUInt64 | .i => x.i.toUInt64 | .next => (x.i+1).toUInt64
    | .marker => x.r.marker x.i | .pos => (x.r.ticket x.i).pos | .hash => (x.r.ticket x.i).hash
    | .mask => mask x.r.t.width
  object
    | .map => x.r.map | .view => x.r.view
    | .fresh => x.plan.owner 0 | .scratch => x.scratch
    | .keys => x.current.tickets | .values => x.current.resultStore | .cells => x.current.buckets
    | .movedKeys => x.moved.tickets | .movedValues => x.moved.resultStore | .movedCells => x.moved.buckets
    | .payload => x.r.payload x.i | .key => (x.r.ticket x.i).key
  policy := x.r.policy
  memory := x.account
  saved := x.saved
  units := units

def env (x : Cursor K) (u : Nat) := (fields x u).structured

def units (k : Phase) (x : Cursor K) := if k matches .start _ then x.work else 0
variable (K) in
def world (k : Phase) (x : Group K k) := env x.val (units k x.val)
def loop (moved : Bool) (i : Slot) : Flow.Site Frame Nat :=
  ⟨9,#[.vacant,obj .view,.vacant,obj (if moved then .movedValues else .values),
      obj (if moved then .movedKeys else .keys),.vacant,reg .n,obj .scratch,.vacant,.saved 9,
      obj (if moved then .movedCells else .cells),reg .mask,reg .n,.saved 13,i,.vacant,.vacant,.vacant,.vacant],3⟩
def site : Phase → Flow.Site Frame Nat
  | .start _ => ⟨0,args.enter 15,0⟩
  | _ => loop false (reg .i)
def target : Phase → Flow.Target Frame Nat
  | .start .accepted => .more (loop false (.word (.lit 0)))
  | .start _ => .done ⟨false,args,5⟩
  | .visit b => .more (loop b (reg .next))
  | .done => .done ⟨true,output,5⟩
def answer (x : Cursor K) : Flow.End Slots Memory :=
  ⟨x.result.ok,x.result.out,x.memory x.outcome⟩
def potential (k : Phase) (x : Cursor K) :=
  match k with
  | .start _ => x.work+x.r.n+2
  | _ => x.r.n-x.i+1
variable (K) in
def scheme : Flow.Scheme (Group K) Mark Part :=
  ⟨world K,site,fun _ x => answer x.val,fun k x => potential k x.val,target⟩
end Vive.Core.Reference.Library.WordMap.Disjoint
