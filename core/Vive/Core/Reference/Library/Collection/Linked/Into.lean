-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.RemoveProof
import Vive.Core.Reference.Library.Collection.Linked.Walk

/-! The consuming iterator owns the remaining linked list. Each
    successful step transfers one item and returns the revised
    arena. Empty release reclaims both backing arrays and records
    the disposal of the word owner. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Into
def wrapped (r : Full) := Value.record [r.arena.pack]
def open_ (r : Full) := r.toState.call #[some r.arena.pack,none] true #[none,some (wrapped r)]
def rest_ (r : Full) := r.toState.call #[some (wrapped r),none] true #[none,some r.arena.pack]
def size (r : Full) :=
  let it := some (Value.reference (wrapped r))
  r.toState.call #[it,none] true #[it,word r.items.length.toUInt64]
def settle (r : Full) :=
  {r.mem with held:=r.mem.held-r.arena.cap-r.arena.links.size,released:=r.mem.released.push r.arena.id}
def finish (r : Full) : Adapter.Call :=
  let args := #[some (wrapped r)]
  if r.items.isEmpty then ⟨args,r.mem,r.policy,0,true,#[none],settle r⟩ else r.toState.call args false args
def side (back wrapped_ : Bool) (r : Full) :=
  let src := if wrapped_ then wrapped r else r.arena.pack
  let rest := r.pop back
  let out := if wrapped_ then wrapped rest else rest.arena.pack
  let item := pick back r.items
  r.toState.call #[some src,none] item.isSome #[some out,item.map Node.item]
theorem side_eq (r : Full) (b w : Bool) : Removal.spec (.pop w b) r=side b w r := by
  unfold Removal.spec Removal.effect Removal.location
  have emitted : (Cursor.Point.begin r b).focus.node=pick b r.items := Focus.endpoint ..
  rw [emitted]; cases w <;> rfl
def handle : Handle := {source:=Code.rows,owner:=Code.list,release:=[store Code.links]}
def from_ := Handle.wrap handle
def remaining := Handle.recover handle
def length := handle.wrapped.count
def dispose := handle.wrapped.releaseEmpty
theorem build (r : Full) : from_.spec r.input=open_ r := rfl
theorem recover (r : Full) : remaining.spec r.input=rest_ r := rfl
theorem count (r : Full) : length.spec r.input=size r := by unfold size; rw [←r.represents.count]; rfl
theorem release (r : Full) : dispose.spec r.input=finish r := by
  have empty : Question.test r.input (.empty Code.rows)=r.items.isEmpty := by
    change decide (r.arena.count=0)=_; rw [r.represents.count]; cases r.items <;> rfl
  have owner : value r.input (store Code.links)=Value.owner r.arena.id r.arena.links := rfl
  simp only [dispose,handle,Handle.releaseEmpty,Handle.wrapped,Contract.spec,Contract.answer,Adapter.Diagram.eval,empty,finish]
  cases r.items.isEmpty
  · rfl
  · simp only [↓reduceIte,success,Adapter.Diagram.eval,List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil,Action.apply,owner,Reference.release]; rfl

def left (r : Full) : List Bool → Full
  | [] => r | b::bs => left (r.pop b) bs
@[simp] theorem pending_ (r : Full) (bs : List Bool) : (left r bs).items=pending r.items bs := by
  induction bs generalizing r with
  | nil => rfl
  | cons b bs ih => simp only [left,ih,Full.pop_items,pending]
theorem memory (r : Full) (bs : List Bool) : (left r bs).mem=r.mem ∧ (left r bs).policy=r.policy := by
  induction bs generalizing r with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih => exact ih (r.pop b)
theorem retained (r : Full) (bs : List Bool) : (left r bs).arena.Represents (pending r.items bs) := by
  rw [←pending_]; exact (left r bs).represents
def calls (next : Bool → Adapter.Call → Prop) (r : Full) : List Bool → Prop
  | [] => True | b::bs => next b (side b true r) ∧ calls next (r.pop b) bs
theorem executes (next : Bool → Adapter.Call → Prop) (ok : ∀ b r,next b (Removal.spec (.pop true b) r))
    (r : Full) (bs : List Bool) : calls next r bs := by
  induction bs generalizing r with
  | nil => exact True.intro
  | cons b bs ih => exact ⟨(side_eq r b true) ▸ ok b r,ih _⟩
end Into
end Linked

end Vive.Core.Reference.Library.Collection
