-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Cases
import Vive.Core.Reference.Library.Compaction.Finish

/-! The consuming iterator wraps a cursor with no kept elements.
Drains use the same endpoint operations with an additional kept prefix.
Requests carry the memory and policy of the enclosing invocation. -/
namespace Vive.Core.Reference.Library.VectorInto

abbrev Cursor := Core.Compaction Value

structure Input (α : Type) where
  cap : Nat
  value : α
  mem : Memory
  policy : RunPolicy

abbrev Start := Input (Array Value)
abbrev Request := Input Cursor
abbrev Sized := {r : Request // r.value.pending.size < 2^64}
abbrev Consuming := {r : Request // r.value.kept = #[] ∧ r.value.pending.size < 2^64}

def iterator (cap : Nat) (c : Cursor) : Value := .record [.compact cap c]

def pair (cap : Nat) (c : Cursor) (result : Option Value) : Slots :=
  #[some (iterator cap c),result]

def begin_ (r : Start) : Adapter.Call :=
  ⟨#[some (.buffer r.cap r.value),none],r.mem,r.policy,0,true,
    #[none,some (iterator r.cap (.start r.value))],r.mem⟩

inductive Query where
  | pop (back : Bool)
  | length
  deriving DecidableEq

def pop (back : Bool) (c : Core.Compaction α) := if back then c.nextBack else c.next

def visit (back : Bool) (c : Core.Compaction α) := match pop back c with
  | some (x,d) => (d,some x)
  | none => (c,none)

def Query.call (q : Query) (r : Request) : Adapter.Call :=
  match q with
  | .length =>
    let ref := some (Value.reference (iterator r.cap r.value))
    ⟨#[ref,none],r.mem,r.policy,0,true,#[ref,word r.value.pending.size.toUInt64],r.mem⟩
  | .pop back =>
    let (end_,result) := visit back r.value
    ⟨pair r.cap r.value none,r.mem,r.policy,0,result.isSome,pair r.cap end_ result,r.mem⟩

def slice (x : Sized) : Adapter.Call :=
  let r := x.val
  let ref := some (.reference (iterator r.cap r.value))
  ⟨#[ref,none],r.mem,r.policy,0,true,#[ref,some (.slice r.value.unread.toArray 0 r.value.unread.length)],r.mem⟩

def remaining (r : Request) : Adapter.Call :=
  ⟨pair r.cap r.value none,r.mem,r.policy,r.value.unread.length,true,
    #[none,some (.buffer r.cap r.value.finish)],r.mem⟩

def release (x : Consuming) : Adapter.Call :=
  let r := x.val
  let args := #[some (iterator r.cap r.value)]
  if r.value.pending.size = 0 then
    ⟨args,r.mem,r.policy,0,true,#[none],{r.mem with held := r.mem.held - r.cap}⟩
  else ⟨args,r.mem,r.policy,0,false,args,r.mem⟩

end Vive.Core.Reference.Library.VectorInto
