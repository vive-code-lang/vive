-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Boundary.Model
import Vive.Core.Reference.Library.Collection.Compacting.Fields
import Vive.Core.Reference.Library.Collection.Capacity.Model

/-! A clone slot holds the destination and its next logical index
    while the caller obtains a replacement for the source loan.
    Partial recovery can stop at any settled slot. -/
namespace Vive.Core.Reference.Library.Collection

namespace Cloning

abbrev Slice := Boundary.Slice
def data := Sequence.view
def shared := store data
def index_ := arg "at"
def amount := arg "total"
def count := length data
def room := Question.has data index_
def loan := Sequence.loan data index_
def paths (args : List (Option Term)) (tree : Tree Outcome) := Contract.mk (some shared::args) tree
def done (args : List (Option Term)) := success (some shared::args)
def declined (args : List (Option Term)) := refuse (some shared::args)
namespace Build
def dest := Compacting.Plan.buf
def item := Compacting.Plan.item
def state (x : Term) (at_ total : Scalar) := tuple [x,bits at_,bits total]
def token := state dest index_ amount
def packed := Compacting.Plan.edit .push dest 0 item
def next : Contract :=
  let args := [some token,none,none]
  paths args (.branch room (done [none,token,loan]) (declined args))
def put : Contract :=
  let args := [some token,some item,none]
  paths args (.branch (.edit packed) (done [none,none,state packed.revised (index_+1) amount]) (declined args))
def cancel := paths [token,none] (done [none,token])
def close (partial_ : Bool) :=
  let args := [some token,none]
  let return_ := done [none,dest]
  paths args (if partial_ then return_ else .branch (.cmp .eq index_ amount) return_ (declined args))
end Build

def inputs (source : Slice) (cap : Nat) (dest : Array Value) (at_ total : UInt64) (item : Value) : Input where
  store s := match s.kind with | .slice => source.data | .buffer => (cap,dest) | f => Store.blank f
  scalar k := if k="at" then at_ else total
  object _ := item
  mem := source.mem
  policy := source.policy
structure Builder where
  src : Slice
  cap : Nat
  dest : Array Value
  pos : UInt64
  total : UInt64
  item : Value := .word 0
namespace Builder
variable (s : Builder)
def vector := Value.buffer s.cap s.dest
def token := Value.record [s.vector,.word s.pos,.word s.total]
def original := s.src.data[s.pos.toNat]?
def arrived := {s with dest:=s.dest.push s.item,pos:=s.pos+1}
def given (x : Value) := {s with item:=x}
def plan := inputs s.src s.cap s.dest s.pos s.total s.item
def next := s.src.call [s.token,none,none] (s.original.map fun old => [none,some s.token,some (.reference old)])
def put := s.src.call [s.token,s.item,none] (if s.dest.size<s.cap then some [none,none,some s.arrived.token] else none)
def cancel := s.src.call [s.token,none] (some [none,some s.token])
def close (partial_ : Bool) := s.src.call [s.token,none] (if partial_ || s.pos=s.total then some [none,some s.vector] else none)
theorem loaned (ok : s.original=some x) : value s.plan loan=Value.reference x := by
  change Value.reference (s.original.getD _)=_;rw [ok];rfl
theorem borrowed : Build.next.spec s.plan=s.next := by
  have has : Question.test s.plan room=s.original.isSome := rfl
  simp only [Build.next,paths,Contract.spec,Contract.answer,Adapter.Diagram.eval,has,next]
  cases hit : s.original
  · rfl
  · rename_i x
    have val := s.loaned hit
    simp only [Option.isSome_some,↓reduceIte,done,success,Adapter.Diagram.eval,interpret,List.map_cons,Option.map,val]
    rfl
theorem inserted (ok : s.dest.size<s.cap) : Build.packed.result s.plan=Mutation.return_ s.arrived.vector := by
  change Mutation.Edit.push.perform s.vector 0 s.item=_
  simp [Mutation.Edit.perform,vector,arrived,Nat.not_le.mpr ok]
theorem transferred : Build.put.spec s.plan=s.put := by
  have test : Question.test s.plan (.edit Build.packed)=(Build.packed.result s.plan).ok := rfl
  simp only [Build.put,paths,Contract.spec,Contract.answer,Adapter.Diagram.eval,test,put]
  by_cases ok : s.dest.size<s.cap
  · have v : value s.plan Build.packed.revised=s.arrived.vector := by
      change (Build.packed.result s.plan).table=_;rw [s.inserted ok];rfl
    have val : value s.plan (Build.state Build.packed.revised (index_+1) amount)=s.arrived.token := by
      simp [Build.state,v];rfl
    simp only [s.inserted ok,Mutation.return_,ok,↓reduceIte,done,success,Adapter.Diagram.eval,interpret,List.map_cons,Option.map,val]
    rfl
  · have h : (Build.packed.result s.plan).ok=false := by
      change (Mutation.Edit.push.perform s.vector 0 s.item).ok=_
      simp [Mutation.Edit.perform,vector,Nat.le_of_not_gt ok,Mutation.keep]
    rw [h,if_neg ok];rfl
theorem abandoned : Build.cancel.spec s.plan=s.cancel := rfl
theorem closed (partial_ : Bool) : (Build.close partial_).spec s.plan=s.close partial_ := by
  have test : Question.test s.plan (.cmp .eq index_ amount)=decide (s.pos=s.total) := by
    change (s.pos==s.total)=_;rfl
  cases partial_
  · simp only [Build.close,paths,Contract.spec,Contract.answer,Bool.false_eq_true,↓reduceIte,Adapter.Diagram.eval,test,close,Bool.false_or]
    cases decide (s.pos=s.total) <;> rfl
  · rfl
end Builder
def next? := Delegate.lift Builder.next Builder.plan Builder.borrowed
def put? := Delegate.lift Builder.put Builder.plan Builder.transferred
def cancel? := Delegate.lift Builder.cancel Builder.plan Builder.abandoned
def close (b : Bool) (s : Builder) := s.close b
def close? (b : Bool) := Delegate.lift (close b) Builder.plan (fun s=>s.closed b)
end Cloning

end Vive.Core.Reference.Library.Collection
