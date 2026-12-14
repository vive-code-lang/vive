-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Erase
import Vive.Core.Reference.Library.WordSet.Find

/-! A set reports physical count and capacity,
    membership, destructive lookup and disposal. An absent key
    on a destructive lookup leaves the same owner in place. -/
namespace Vive.Core.Reference.Library.WordSet.Read

open Adapter
variable {K : Type} [Key K] [QueryKey K] [DecidableEq K]
def flag (b : Bool) : UInt64 := if b then 1 else 0
inductive Query where | len | cap | drop | contains | get | erase | take
def borrow (t : Table K) := some (.reference t.owner : Value)
def body (q : Query) (r : Request K) (out : Bool) : Slots :=
  let t := some r.t.owner
  let u := some (if out then (WordSet.erase r.t r.key).owner else r.t.owner)
  let needle := some (.reference (WordDeque.Resident.value r.query) : Value)
  let held := WordDeque.Resident.value r.key
  let found := out && r.has
  match q with
  | .len => #[borrow r.t,if out then word r.t.len.toUInt64 else none]
  | .cap => #[borrow r.t,if out then word r.t.cap.toUInt64 else none]
  | .drop => #[if out then none else t]
  | .contains => #[borrow r.t,needle,if out then word (flag r.has) else none]
  | .get => #[borrow r.t,needle,if found then some (.reference held) else none]
  | .erase => #[u,needle]
  | .take => #[u,needle,if found then some held else none]
def status : Query → Bool → Bool | .get,b | .take,b | .erase,b => b | _,_ => true
def final (q : Query) (r : Request K) := match q with
  | .drop => release r.t.owner r.mem
  | .erase => if r.has then release (WordDeque.Resident.value r.key) r.mem else r.mem
  | _ => r.mem
def spec (q : Query) (r : Request K) : Call :=
  ⟨body q r false,r.mem,r.policy,r.work,status q r.has,body q r true,final q r⟩

abbrev Input (b : Bool) (K : Type := UInt64) [Key K] [QueryKey K] [DecidableEq K] := Sample (Request.has (K:=K)) b
def idx (x : Request K) := x.index.getD 0
def found_ (x : Input true K) : x.val.index = some (idx x.val) := by
  have h := x.val.present.trans x.property
  unfold idx; cases e : x.val.index
  · simp [e] at h
  · rfl
theorem absent (x : Input false K) : x.val.index=none := by
  have h := x.val.present.trans x.property
  cases e : x.val.index
  · rfl
  · simp [e] at h
def predWord (x : Request K) := (x.position.offset x.t.cap).toUInt64

end Vive.Core.Reference.Library.WordSet.Read
