-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Erase
import Vive.Core.Reference.Library.WordSet.Find.Reader

/-! The word set reports physical count and capacity,
    membership, destructive lookup and disposal. An absent key
    on a destructive lookup leaves the same owner in place. -/
namespace Vive.Core.Reference.Library.WordSet.Read

open Adapter
def flag (b : Bool) : UInt64 := if b then 1 else 0
inductive Query where | len | cap | drop | contains | get | erase | take
def borrow (t : Table) := some (.reference t.owner : Value)
def body (q : Query) (r : Request) (out : Bool) : Slots :=
  let t := some r.t.owner
  let u := some (if out then (WordSet.erase r.t r.key).owner else r.t.owner)
  let needle := some (.reference (.word r.key) : Value)
  let found := out && r.has
  match q with
  | .len => #[borrow r.t,if out then word r.t.len.toUInt64 else none]
  | .cap => #[borrow r.t,if out then word r.t.cap.toUInt64 else none]
  | .drop => #[if out then none else t]
  | .contains => #[borrow r.t,needle,if out then word (flag r.has) else none]
  | .get => #[borrow r.t,needle,if found then needle else none]
  | .erase => #[u,needle]
  | .take => #[u,needle,if found then word r.key else none]
def status : Query → Bool → Bool | .get,b | .take,b | .erase,b => b | _,_ => true
def free : Query → Bool | .drop => true | _ => false
def spec (q : Query) (r : Request) : Call :=
  ⟨body q r false,r.mem,r.policy,r.t.top,status q r.has,body q r true,if free q then r.t.dispose r.mem else r.mem⟩

abbrev Input := Sample Request.has
def idx (x : Request) := x.index.getD 0
def found_ (x : Input true) : x.val.index = some (idx x.val) := by
  have h := x.val.present.trans x.property
  unfold idx; cases e : x.val.index
  · simp [e] at h
  · rfl
theorem absent (x : Input false) : x.val.index=none := by
  have h := x.val.present.trans x.property
  cases e : x.val.index
  · rfl
  · simp [e] at h
def predWord (x : Request) := (x.position.offset x.t.cap).toUInt64
def rawFrame (x : Request) (p i : Option Value) :=
  #[some x.t.row.storage,some x.t.dir.owner,word (mask x.t.cap),word x.key,word (hash x.key),p,i]
def rawSpec (x : Request) : Call :=
  ⟨rawFrame x none none,x.mem,x.policy,x.t.top,x.has,rawFrame x (word (predWord x)) (Find.argIndex x.index),x.mem⟩

end Vive.Core.Reference.Library.WordSet.Read
