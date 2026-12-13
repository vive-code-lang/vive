-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Pop.Model
import Vive.Core.Reference.Library.WordDeque.Resize.Model

/-! A consuming iterator owns its remaining deque. Construction
    moves the input into the success variant. Length keeps the
    owner and disposal consumes it. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Into
open Adapter

abbrev owned (v : Ring α) := Pop.Holder.iter.owner v
abbrev ty := Pop.Holder.iter.ty
inductive Operation where | construct | len | discard
  deriving DecidableEq

def Operation.all : List Operation := [.construct,.len,.discard]
def Operation.name : Operation → String | .construct => "into_iter" | .len => "into_len" | .discard => "release_into"
def Operation.args (q : Operation) (v : Ring α) :=
  if q = .construct then #[some v.owner,none] else #[some (owned v),none,none]
def Operation.output (v : Ring α) : Operation → Slots
  | .construct => #[none,some (.record [.word 0,owned v])]
  | .len => #[some (owned v),word 0,word v.len.toUInt64]
  | .discard => #[none,word 0,word 0]
def settled (r : Request α) := Resize.settle r.deq 0 r.mem
def disposed (r : Request α) :=
  let m := settled r
  {m with held := m.held - r.deq.cap}

theorem disposed_word (r : Request) : disposed r = r.deq.disposed r.mem := by
  have passive (xs : List UInt64) : xs.foldl (fun m x => Reference.release (.word x) m) r.mem = r.mem := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.foldl_cons,Reference.release]; exact ih
  have h : settled r = r.mem := passive r.deq.items
  simp only [disposed,h,Ring.disposed]

def Operation.final (q : Operation) (r : Request α) := if q = .discard then disposed r else r.mem
def Operation.spec (q : Operation) (r : Request α) : Call := ⟨q.args r.deq,r.mem,r.policy,r.deq.len,true,q.output r.deq,q.final r⟩

def shape (q : Operation) (proc : CheckedProc) :=
  let args := proc.decl.args.map fun x => (x.ty,x.live)
  match q,args with
  | .construct,[(.named "Deque" [.word],true),(.named _ [],false)] => true
  | .len,_ | .discard,_ => args == Adapter.formals ty 0
  | _,_ => false
structure Certificate (p : Checked) (proc : CheckedProc) (q : Operation) where
  formals : shape q proc
  worker : Implementation (q.spec (α:=UInt64)) p proc

end Into

end Vive.Core.Reference.Library.WordDeque
