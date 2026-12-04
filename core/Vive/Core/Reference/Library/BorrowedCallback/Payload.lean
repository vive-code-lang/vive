-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Storage

/-! Logical inputs to the borrowed-reference callbacks. One profile receives an arbitrary referenced item and reads the receiver. The other receives a referenced row and a borrowed word slice, possibly at a nonzero offset in its original array. -/
namespace Vive.Core.Reference.Library.BorrowedCallback

inductive Kind where
  | read
  | weigh
  deriving Repr, DecidableEq

def receiver (bias : UInt64) := Value.reference (.record [.word bias])
def word (x : Option UInt64) := x.map Value.word
def slots (self : Value) (result : Option UInt64 := none) : Slots := #[some self,word result]

def arguments (k : Kind) (bias : UInt64) : Value := match k with
  | .read => receiver bias
  | .weigh => .word bias

structure Weights where
  key : UInt64
  grade : Value
  data : Subarray UInt64

abbrev Packet : Kind → Type
  | .read => Value
  | .weigh => Weights

def item : (k : Kind) → Packet k → Value
  | .read,v => v
  | .weigh,row => row.grade

def key : (k : Kind) → Packet k → UInt64
  | .read,_ => 0
  | .weigh,row => row.key

def slice : (k : Kind) → Packet k → Subarray UInt64
  | .read,_ => #[].toSubarray
  | .weigh,row => row.data

def mapped (view : Subarray UInt64) : Subarray Value :=
  ⟨view.array.map Value.word,view.start,view.stop,view.start_le_stop,by simpa using view.stop_le_array_size⟩

def data (v : Subarray UInt64) := Collection.Store.slice (mapped v)

theorem get (v : Subarray UInt64) (i : Nat) : (mapped v)[i]? = v[i]?.map Value.word := by
  by_cases inside : i < v.size
  · have mem := v.stop_le_array_size
    have at_ : v.start+i < v.array.size := by simp only [Subarray.size] at inside; omega
    have yes : i < (mapped v).size := inside
    rw [getElem?_pos (mapped v) i yes,getElem?_pos v i inside]
    change some ((v.array.map Value.word)[v.start+i]'(by simp [at_])) = some (.word v.array[v.start+i])
    simp
  · have no : ¬ i < (mapped v).size := inside
    rw [getElem?_neg (mapped v) i no,getElem?_neg v i inside]; rfl

def args (self : Value) (k : Kind) (packet : Packet k) (result : Option UInt64 := none) : Slots :=
  match k,packet with
  | .read,v => #[some self,some (.reference v),word result]
  | .weigh,row => #[some self,some (.reference (.record [.word row.key,row.grade])),some (data row.data),word result]

def returns (bias : UInt64) (k : Kind) (packet : Packet k) : Option UInt64 :=
  match k,packet with
  | .read,_ => some bias
  | .weigh,row => row.data[0]?.map (fun first => bias+row.key*first)

def position : Kind → Nat | .read => 2 | .weigh => 3
def symbol : Kind → String | .read => "visit_cell" | .weigh => "call_weigh"

def accepts : Kind → Bool → Bool
  | .read,_ => true
  | .weigh,b => b

end Vive.Core.Reference.Library.BorrowedCallback
