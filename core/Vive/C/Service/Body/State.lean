-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Syntax
import Vive.C.Service.Body.Finite
import Vive.C.Storage.Value
import Vive.C.Service.Banks
import Vive.Runtime.Observation

/-!
# Storage of a running C service worker

An automatic variable occupies one cell. A pointer formal denotes its
actual caller cell at the same address. Owned word arrays have a
separate allocation identity, with sparse updates and a zeroed suffix
after growth. Private bank rows have their own lifetime and address.
-/
namespace Vive.C.Service.Body
open Mapped.Body (Vars)

abbrev Tag := UInt64 × UInt64

structure Buffer where
  count : Nat
  initial : Fin count → Option UInt64 := fun _ => none
  words : Std.HashMap Nat UInt64 := {}
  deriving DecidableEq

def Buffer.get (buf : Buffer) (i : Nat) : Option UInt64 := do
  if h : i < buf.count then
    if let some w := buf.words[i]? then return w
    buf.initial ⟨i,h⟩
  else none

structure Handle where
  ptr : Option Nat := none
  count : Nat := 0
  stamp : Option Tag := none
  deriving DecidableEq, Repr

structure Region where
  elem : Storage.Ty
  count : Nat
  data : Std.HashMap Nat Storage.Data := {}
  flags : Bool := false
  deriving DecidableEq

def storageType : Mapped.Body.CType → Storage.Ty
  | .word => .u64
  | .flag => .named "bool"
  | .text => .named "vv_bytes"
  | .sequence => .named "vv_slice"
  | .owner => .named "vv_owner"
  | .object t | .product t _ => .named t

inductive Datum where
  | word (bits : UInt64)
  | bytes (data : Array UInt8)
  | owner (handle : Handle)
  | stored (ty : Storage.Ty) (bytes : Storage.Data)
  deriving DecidableEq, Repr

def Datum.scalar : Datum → Option UInt64
  | .word w => some w
  | _ => none

def prepare : InitialSlot → Datum
  | .word w => .word w
  | .owner => .owner {}

def Datum.hasType : Datum → Mapped.Body.CType → Bool
  | .stored t _,ty => storageType ty == t
  | .bytes _,.text => true
  | .owner _,.owner | .word _,.word => true
  | _,_ => false

structure Local where
  peerClosed : Bool := false
  last : Option UInt64 := none

structure World where
  cells : Array (Option Datum) := #[]
  life : Array Nat := #[]
  serial : Nat := 2
  regions : Array (Option Region) := #[]
  rows : Array Row := #[]
  nextBank : UInt64 := Vive.C.Service.Banks.first
  released : Array Tag := #[]
  heap : Array (Option Buffer) := #[]
  libraries : Libraries := {}
  tx : Bool := false
  pending : Option UInt64 := none
  first : Option Nat := none
  tickets : Nat := 0

def setup (input : Inputs) : World :=
  let (tx,rx) := input.channel.getD (false,false)
  {cells := input.slots.toArray.map (some ∘ prepare),life := Array.replicate input.slots.length 1,rows := input.rows.toArray,tx,libraries := {fifo := {rx}}}

def World.output (w : World) (count : Nat) (status : Int) : Worker :=
  ⟨status,(w.cells.toList.take count).map (fun x => x.bind Datum.scalar),w.rows.toList.take count,w.released.toList,w.libraries⟩

structure Frame where
  fn : Function
  next : String
  refs : Std.HashMap Nat Nat
  banks : List Nat
  base : Nat
  endCell : Nat
  rowBase : Nat

def Frame.at? (f : Frame) (x : Nat) := f.refs[x]?
def Frame.vars (f : Frame) : Vars := f.fn.proc.vars

def get (w : World) (f : Frame) (x : Nat) : Option Datum := do
  w.cells[← f.at? x]?.join

def set (w : World) (f : Frame) (x : Nat) (v : Datum) : Option World := do
  guard (v.hasType (← (f.vars : Vars).type? x))
  let i ← f.at? x
  guard (i < w.cells.size)
  return {w with cells := w.cells.set! i (some v)}

def bankAt (w : World) (f : Frame) (i : Nat) : Option Row := do
  w.rows[← f.banks[i]?]?

def setBank (w : World) (f : Frame) (i : Nat) (r : Row) : Option World := do
  let address ← f.banks[i]?
  guard (address < w.rows.size)
  return {w with rows := w.rows.set! address r}

def buffer (w : World) (f : Frame) (x : Nat) : Option Buffer := do
  let .owner a ← get w f x | none
  let b ← match a.ptr with
    | none => some {count := 0 : Buffer}
    | some i => w.heap[i]?.join
  guard (b.count == a.count)
  return b

def storeBuffer (w : World) (f : Frame) (x : Nat) (b : Buffer) : Option World := do
  let .owner a ← get w f x | none
  let i ← a.ptr
  guard (w.heap[i]?.join.isSome)
  return {w with heap := w.heap.set! i (some b)}

structure Caller where
  frame : Frame
  site : Call
  seen : Local

structure Thread where
  frame : Frame
  callers : List Caller := []
  seen : Local := {}

structure Active extends Thread where
  world : World

def Thread.activate (t : Thread) (w : World) : Active := ⟨t,w⟩

def Thread.fetch (t : Thread) := t.frame.fn.proc.fetch t.frame.next

inductive Status where
  | active (a : Active)
  | waiting (a : Active)
  | returned (code : Int) (seen : Local) (world : World)

def Active.jump (t : Active) (w : World) (label : String) : Status :=
  .active {t with frame := {t.frame with next := label},world := w}

end Vive.C.Service.Body
