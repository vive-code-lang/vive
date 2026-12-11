-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Execution
import Vive.C.Callback.Workers
import Vive.C.Callback.Workers.Symbolic
import Vive.Core.Reference.Library.BorrowedCallback.Client

/-! Typed C inputs identify a shared item, a referenced row, or a cursor into the original word array. The worker profile can inspect the first row field and the word at index zero of a slice. Its parameter cells carry precisely those observations of the read-only referents. -/
namespace Vive.C.Callback.Borrowed

open Workers (Cell)
open Views (Descriptor)
open Core.Reference (Value)
open Core.Reference.Library.BorrowedCallback (Kind Packet Weights)

inductive Pointer where
  | item (value : Value)
  | row (key : UInt64) (grade : Value)
  | words (array : Array UInt64) (start : Nat)

abbrev Cells := Workers.Slots UInt64 Descriptor

def inputs : (k : Kind) → Packet k → List (Data Pointer)
  | .read,v => [.value (.item v)]
  | .weigh,w => [.value (.row w.key w.grade),.view (.words w.data.array w.data.start) w.data.size]

def Bounded : (k : Kind) → Packet k → Prop
  | .read,_ => True
  | .weigh,w => w.data.size < 2^64

def slot (x : Option W) : Cell W V := x.elim .vacant .word
def buffer (offset size : Nat) : Descriptor := ⟨some ⟨0,offset⟩,size.toUInt64⟩
def bytes (s : Subarray UInt64) := buffer s.start s.size

/-- A typed referent supplies its scalar bits or the leading word
    visible through the supported record projection. Other objects
    are opaque to this worker grammar. -/
def leading : Value → UInt64
  | .word n | .record (.word n :: _) => n
  | _ => 0

def capture : List (Data Pointer) → Option Cells
  | [.value (.item v)] => some [.word (leading v)]
  | [.value (.row key _),.view (.words arr start) count] => do
    guard (count < 2^64 && start+count ≤ arr.size)
    return [.word key,.bytes (buffer start count),slot ((arr.toSubarray start (start+count))[0]?)]
  | _ => none

def fields : (k : Kind) → Packet k → Cells
  | .read,v => [.word (leading v)]
  | .weigh,v => [.word v.key,.bytes (bytes v.data),slot v.data[0]?]

private theorem restored (s : Subarray UInt64) : s.array.toSubarray s.start (s.start+s.size) = s := by
  cases s with
  | mk a lo hi h fit =>
    simp only [Subarray.size,Nat.add_sub_of_le h]
    simp [Array.toSubarray,h,fit]

theorem captured (h : Bounded k v) : capture (inputs k v) = some (fields k v) := by
  cases k
  · rfl
  change v.data.size < 2^64 at h
  have stop_ : v.data.start+v.data.size ≤ v.data.array.size := by
    rw [Subarray.size,Nat.add_sub_of_le v.data.start_le_stop]; exact v.data.stop_le_array_size
  simp only [capture,inputs,fields,h,stop_,decide_true,Bool.true_and,guard,restored]
  rfl

def frame (self : W) (extra : Workers.Slots W V) (out : Option W := none) := Cell.word self :: extra ++ [slot out]

def response (answer : Slot) : Report := ⟨.ofBool answer.isSome,answer⟩

def machine (u : TranslationUnit) (n : Nat) : Machine Pointer UInt64 := fun sym args bias => do
  let sig ← Callback.worker u.definitions sym
  let params ← Workers.endpoint (Workers.layout u.declarations) sig
  let out ← Workers.invoke u Workers.pure_ n sym params (frame bias (←capture args))
  let ret := out.returned
  let state ← (←ret.slots.head?).word?
  return (⟨ret.status,(←ret.slots.getLast?).word?⟩,state)

def Enough (u : TranslationUnit) (fuel : Nat) := Workers.budget (Workers.program u) ≤ fuel

end Vive.C.Callback.Borrowed
