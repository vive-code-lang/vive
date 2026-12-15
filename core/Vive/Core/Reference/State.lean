-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashSet.Basic
import Vive.Core.Destination
import Vive.Core.Compaction.Cursor
import Vive.Core.Result
import Vive.IEEE.Bits

/-! Values, memory and resource accounting for the reference machine. -/
namespace Vive.Core

/-- Reference allocator policy. maxElements bounds all live owner words plus
    buffer and indexed capacity. Attempt zero is the first nonempty allocation or growth.
    A denied operation takes its normal failure edge. -/
structure RunPolicy where
  maxElements : Nat := 1048576
  denyAttempt : Option Nat := none
  /-- The serial reference schedule can exercise the original, untouched dispatch failure. -/
  admitParallel : Bool := true

namespace Reference

local instance : DecidableEq ByteArray
  | ⟨xs⟩, ⟨ys⟩ => decidable_of_iff (xs = ys) (by simp)

/-- Windows into an immutable region read the same packed bytes. -/
inductive ByteRegion
  | stored (id : Nat)
  | immutable (payload : ByteArray)
  deriving Inhabited, DecidableEq, BEq

instance : Coe Nat ByteRegion where coe := .stored
instance (n : Nat) : OfNat ByteRegion n where ofNat := .stored n

def ByteRegion.valid (regions : Array ByteArray) : ByteRegion → Prop
  | .stored id => id < regions.size
  | .immutable _ => True

instance (regions : Array ByteArray) (r : ByteRegion) : Decidable (ByteRegion.valid regions r) := by
  cases r <;> unfold ByteRegion.valid <;> infer_instance

def ByteRegion.payload (regions : Array ByteArray) (r : ByteRegion) (h : ByteRegion.valid regions r) : ByteArray :=
  match r with
  | .stored id => regions[id]'h
  | .immutable data => data

instance : GetElem (Array ByteArray) ByteRegion ByteArray ByteRegion.valid where
  getElem := ByteRegion.payload

def ByteRegion.stored? : ByteRegion → Option Nat
  | .stored id => some id
  | .immutable _ => none

def ByteRegion.set (r : ByteRegion) (regions : Array ByteArray) (data : ByteArray) : Array ByteArray :=
  match r with
  | .stored id => regions.set! id data
  | .immutable _ => regions

instance : GetElem? (Array ByteArray) ByteRegion ByteArray ByteRegion.valid where
  getElem? regions
    | .stored id => regions[id]?
    | .immutable data => some data
  getElem! regions
    | .stored id => regions[id]!
    | .immutable data => data

/-- Windows identify mutable storage or retain the bytes of a shared input. -/
structure ByteView where
  region : ByteRegion
  start : Nat
  length : Nat
  deriving Inhabited

/-- External storage may be edited only with the corresponding permission. -/
def ByteView.external (view : ByteView) := view.region.stored?.isSome

/-- Start and count are in the parent's units. Only the address
    advances in bytes. An empty range keeps the parent address. -/
def ByteView.window (parent : ByteView) (start count : Nat) (stride : Nat := 1) : Option ByteView :=
  if start + count > parent.length then none else
    some {parent with start := if count == 0 then parent.start else parent.start + start * stride, length := count}

inductive Value where
  | word (n : UInt64)
  | octet (n : UInt8)
  /-- Model-only identity: no production arena and no interpretation of T bytes. -/
  | opaque (typeIdentity : String) (token : Nat)
  | fp (p : IEEE.Precision) (bits : IEEE.Raw p)
  | owner (id : Nat) (cells : Array UInt64)
  | span (cells : Subarray UInt64)
  | byteView (view : ByteView)
  | slice (cells : Array Value) (start stop : Nat)
  | reference (target : Value)
  | record (fields : List Value)
  | buffer (capacity : Nat) (live : Array Value)
  | compact (capacity : Nat) (state : Compaction Value)
  | indexed (count : Nat) (cells : Array (Option Value))
  deriving Inhabited

abbrev Slots := Array (Option Value)

structure Memory where
  attempts : Nat := 0
  owners : Nat := 0
  released : Array Nat := #[]
  held : Nat := 0
  regions : Array ByteArray := #[]
  hostReleased : Array (String × Nat) := #[]
  vacantRegions : Std.HashSet Nat := {}
  nextArena : Nat := 0
  arenas : Std.HashMap Nat (Array (Destination.Cell Value)) := {}

structure Effect where
  ok : Bool
  slots : Slots
  mem : Memory

def Value.referent : Value → Value
  | .reference v => v
  | v => v

def liveAt (slots : Slots) (i : Nat) : Result Value :=
  match slots[i]?.join with
  | some value => .ok value
  | none => throw s!"reference: vacant slot {i}"

protected def request (policy : RunPolicy) (mem : Memory) (n : Nat) : Bool × Memory :=
  if n == 0 then (true, mem)
  else
    let allowed := mem.held + n ≤ policy.maxElements && policy.denyAttempt != some mem.attempts
    (allowed, { mem with attempts := mem.attempts + 1, held := if allowed then mem.held + n else mem.held })

open Compaction in
private theorem unreadMemberSize {α} [SizeOf α] {x : α} (u : Unread α) (h : x ∈ u.toList) :
    sizeOf x < sizeOf u := by
  rw [← Unread.ofList_toList u] at *
  generalize u.toList = xs at *
  simp only [Unread.toList_ofList] at h
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    have step : sizeOf y < sizeOf (Unread.ofList (y :: ys)) ∧
        sizeOf (Unread.ofList ys) < sizeOf (Unread.ofList (y :: ys)) := by
      change _ < sizeOf (Unread.cons y (Unread.ofList ys)) ∧
        _ < sizeOf (Unread.cons y (Unread.ofList ys))
      cases Unread.ofList ys with
      | mk pred spine n witness => simp +arith [Unread.cons]
    rcases List.mem_cons.mp h with rfl | ht
    · exact step.1
    · exact Nat.lt_trans (ih ht) step.2

private theorem compactMemberSize (cap : Nat) (c : Compaction Value) (h : x ∈ c.contents) :
    sizeOf x < sizeOf (Value.compact cap c) := by
  rcases c with ⟨kept,holes,pending⟩
  simp only [Compaction.contents, Compaction.unread, List.mem_append] at h
  rcases h with h | h
  · have b := Array.sizeOf_lt_of_mem (as := kept) (a := x) (by simpa using h)
    simp +arith at *
    omega
  · have b := unreadMemberSize pending h
    simp +arith at *
    omega

/-- Release stored fields in reverse declaration or index order. Views borrow their contents. -/
def release (v : Value) (mem : Memory) : Memory :=
  match v with
  | .word _ | .octet _ | .fp .. | .span _ | .byteView _ | .reference _ | .slice .. => mem
  | .opaque identity token => { mem with hostReleased := mem.hostReleased.push (identity, token) }
  | .owner id cells => { mem with held := mem.held - cells.size, released := mem.released.push id }
  | .record fields => fields.foldr (fun v m => release v m) mem
  | .buffer cap elems => elems.foldr (fun v m => release v m) { mem with held := mem.held - cap }
  | .compact cap c => (wfParam c.contents).foldr (fun v m => release v m) { mem with held := mem.held - cap }
  | .indexed _ cells =>
    cells.foldr (fun cell m => match _selected : cell with
      | none => m
      | some v => release v m) { mem with held := mem.held - cells.size }
termination_by sizeOf v
decreasing_by
  · have h := List.sizeOf_lt_of_mem (as := fields) (a := v) (by assumption)
    simp +arith
    omega
  · have h := Array.sizeOf_lt_of_mem (as := elems) (a := v) (by assumption)
    simp +arith
    omega
  · exact compactMemberSize _ _ (by assumption)
  · have h := Array.sizeOf_lt_of_mem (as := cells) (a := some v)
      (by simpa [← _selected] using ‹cell ∈ cells›)
    simp +arith at h ⊢
    omega

@[inline] def releaseSlot (v : Option Value) (mem : Memory) : Memory :=
  v.elim mem (fun x => release x mem)

/-- Release present values in reverse slot order. -/
def releaseSlots (s : Slots) (mem : Memory) : Memory :=
  s.foldr releaseSlot mem

end Reference

end Vive.Core
