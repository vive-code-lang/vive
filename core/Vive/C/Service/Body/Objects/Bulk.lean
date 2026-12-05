-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Objects.Arrays

/-!
# Bulk moves over typed collection elements

A move reads the original object representations, including each
stored pointer. A copy additionally requires disjoint byte ranges.
Sparse moves relocate occupancy on the two exposed ends. Rotations
change only the order of the initialized residents.
-/
namespace Vive.C.Service.Body.Objects
open Vive.C.Storage (Ty Types Location Value Arguments)

def fieldPointer (ts : Types) (obj : Value) (t : Ty) (ro : Bool) : Option Location := do
  let src ← obj.field ts "data"
  (← src.convert ts (.ptr t ro) true).asPointer

private def travel (move : Nat → World → Option World) : Nat → World → Option World
  | 0,w => some w
  | n+1,w => do travel move n (← move n w)

def bulk (ts : Types) (old w : World) (dst : Location) (i : Nat) (src : Location) (j n : Nat)
    (disjoint : Bool) : Option World := do
  guard (ts.same dst.ty src.ty)
  if n == 0 then return w
  let a ← dst.index ts i
  let b ← src.index ts j
  let len := n*(← ts.size dst.ty)
  guard (a.addr.pos+len ≤ a.addr.stop && b.addr.pos+len ≤ b.addr.stop)
  if disjoint && a.addr.base == b.addr.base then guard (a.addr.pos+len ≤ b.addr.pos || b.addr.pos+len ≤ a.addr.pos)
  travel (fun k cur => do
    let val ← bytes ts old (← b.index ts k)
    overwrite ts cur (← a.index ts k) val) n w

private structure CopyRange where
  dst : Location
  elem : Ty
  first : Nat
  stop : Nat
  dest : Option Nat

private def within (ts : Types) (w : World) (r : CopyRange) : Outcome := do
  let b ← load ts w r.dst
  let len ← numeric ts b "len"
  let cap ← numeric ts b "cap"
  let dest := r.dest.getD len
  let bound := if r.dest.isSome then len else cap
  let n := r.stop-r.first
  if r.first > r.stop || r.stop > len || dest+n > bound then return ← answer w false
  let data ← fieldPointer ts b r.elem false
  let w ← bulk ts w w data dest data r.first n r.dest.isNone
  if r.dest.isNone then return ← answer (← store ts w (← r.dst.member ts "len") (.nat (len+n))) true
  answer w true

private def fromSlice (ts : Types) (w : World) (elem : Ty) (dst src : Location) (limits : Option (Nat × Nat)) : Outcome := do
  let b ← load ts w dst
  let s ← load ts w src
  let len ← numeric ts b "len"
  let n ← numeric ts s "len"
  let (i,j) := limits.getD (len,len+n)
  let bound ← if limits.isSome then some len else numeric ts b "cap"
  if i+n != j || j > bound then return ← answer w false
  let w ← bulk ts w w (← fieldPointer ts b elem false) i (← fieldPointer ts s elem true) 0 n true
  if limits.isNone then return ← answer (← store ts w (← dst.member ts "len") (.nat (len+n))) true
  answer w true

def dense (ts : Types) (w : World) (name : String) (args : Arguments) (xs : List Value) : Outcome := do
  let elem ← elementType args
  match name,xs with
  | "vv_buffer_copy_within",[.pointer dst,i,j,k,_] =>
    within ts w ⟨dst,elem,← i.asNat,← j.asNat,some (← k.asNat)⟩
  | "vv_buffer_extend_within",[.pointer dst,i,j,_] =>
    within ts w ⟨dst,elem,← i.asNat,← j.asNat,none⟩
  | "vv_buffer_copy_from_slice",[.pointer dst,i,j,.pointer src,_] =>
    fromSlice ts w elem dst src (some (← i.asNat,← j.asNat))
  | "vv_buffer_append_slice",[.pointer dst,.pointer src,_] =>
    fromSlice ts w elem dst src none
  | _,_ => none

private def valid (test : Nat → Option Bool) : Nat → Option Bool
  | 0 => some true
  | n+1 => do
    if (← test n) then valid test n else return false

def sliceEqual (ts : Types) (w : World) (l r : Location) (width : Nat) : Outcome := do
  let a ← load ts w l
  let b ← load ts w r
  let n ← numeric ts a "len"
  if n != (← numeric ts b "len") then return ← answer w false
  if n == 0 then return ← answer w true
  let x ← fieldPointer ts a .u8 true
  let y ← fieldPointer ts b .u8 true
  let same ← valid (fun i => do
    let x ← load ts w (← x.index ts i)
    let y ← load ts w (← y.index ts i)
    return x == y) (n * width)
  answer w same

private def marks (ts : Types) (w : World) (used : Location) (start count : Nat) (present : Bool) :=
  valid (fun k => do return (← (← load ts w (← used.index ts (start+k))).truth) == present) count

private def mark (ts : Types) (w : World) (used : Location) (start count : Nat) (present : Bool) :=
  travel (fun k w => do store ts w (← used.index ts (start+k)) (.bool present)) count w

private def sparseMove (ts : Types) (w : World) (used data : Location) (i j dest cap : Nat) : Outcome := do
  let n := j-i
  if i > j || j > cap || dest+n > cap then return ← answer w false
  if !(← marks ts w used i n true) then return ← answer w false
  let exposed := min n (i-dest+(dest-i))
  let incoming := if dest < i then dest else dest+n-exposed
  let outgoing := if dest < i then j-exposed else i
  if !(← marks ts w used incoming exposed false) then return ← answer w false
  let w ← bulk ts w w data dest data i n false
  let w ← mark ts w used outgoing exposed false
  answer (← mark ts w used incoming exposed true) true

private def rotate (ts : Types) (w : World) (used data : Location) (i cut j cap : Nat) : Outcome := do
  if i > cut || cut > j || j > cap then return ← answer w false
  if !(← marks ts w used i (j-i) true) then return ← answer w false
  let mid ← bulk ts w w data i data cut (j-cut) false
  answer (← bulk ts w mid data (i+j-cut) data i (cut-i) false) true

def sparse (ts : Types) (w : World) (name : String) (args : Arguments) (xs : List Value) : Outcome := do
  let elem ← elementType args
  let [.pointer p,a,b,c,_] := xs | none
  let obj ← load ts w p
  let data ← fieldPointer ts obj elem false
  let used ← address ts obj "used"
  let cap ← numeric ts obj "cap"
  let i ← a.asNat
  let j ← b.asNat
  let k ← c.asNat
  match name with
  | "vv_slots_move_within" | "vv_slots_move_within_runs" => sparseMove ts w used data i j k cap
  | "vv_slots_rotate" | "vv_slots_rotate_runs" => rotate ts w used data i j k cap
  | _ => none

def compact (ts : Types) (w : World) (name : String) (xs : List Value) : Outcome := do
  match name,xs with
  | "vv_compact_unread",[.pointer src] =>
    let obj ← load ts w src
    let len ← (← (← obj.field ts "storage").field ts "len").asWord
    let base ← (← obj.field ts "read").asWord
    return (.word (len-base),w)
  | "vv_compact_slice_open",[dst,.pointer src,i,n,size] =>
    let obj ← load ts w src
    let b ← obj.field ts "storage"
    let len ← (← b.field ts "len").asWord
    let base ← (← obj.field ts "read").asWord
    let start ← i.asWord
    if start > len-base then return ← answer w false
    slice ts w [dst,← b.field ts "data",.word len,.word (base+start),n,size]
  | _,_ => none

end Vive.C.Service.Body.Objects
