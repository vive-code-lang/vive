-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

/-! Byte pointers identify an element in a live array object, or null.
    The public preflight observes their integer addresses. A dereference
    uses the original allocation and offset, so overlapping views see
    the same bytes. Length checks belong to the parsed C statements.
    Here a load or store checks only that its physical element exists. -/
namespace Vive.C.Views

abbrev Heap := Array ByteArray
abbrev Bases := Nat → UInt64

structure Location where
  region : Nat
  offset : Nat
  deriving DecidableEq, Repr

def Location.plus (l : Location) (i : Nat) := {l with offset := l.offset+i}
def Location.address (bases : Bases) (l : Location) := bases l.region + l.offset.toUInt64

def Location.live (m : Heap) (p : Location) : Prop :=
  p.region < m.size ∧ p.offset < m[p.region]!.size

instance : Decidable (Location.live m p) := by unfold Location.live; infer_instance

def Location.load? (m : Heap) (p : Location) : Option UInt8 :=
  if p.live m then some m[p.region]![p.offset]! else none

def Location.put (m : Heap) (p : Location) (v : UInt8) : Heap :=
  m.set! p.region (m[p.region]!.set! p.offset v)

def Location.store? (m : Heap) (p : Location) (v : UInt8) :=
  if p.live m then some (p.put m v) else none

structure Descriptor where
  data : Option Location
  len : UInt64
  deriving DecidableEq, Repr

namespace Descriptor

def address (bases : Bases) (d : Descriptor) := (d.data.map (Location.address bases)).getD 0
def at? (d : Descriptor) (i : UInt64) := d.data.map (·.plus i.toNat)
def load? (d : Descriptor) (m : Heap) (i : UInt64) := (d.at? i).bind (·.load? m)
def store? (d : Descriptor) (m : Heap) (i : UInt64) (v : UInt8) := (d.at? i).bind (·.store? m v)

/-- The window literal uses its parent's original pointer for an empty
    child. A nonempty child advances within the same allocation. -/
def child? (d : Descriptor) (m : Heap) (offset count : UInt64) : Option Descriptor := do
  if count = 0 then return ⟨d.data,0⟩
  let p ← d.at? offset
  guard (p.region < m.size ∧ p.offset ≤ m[p.region]!.size)
  return ⟨some p,count⟩

end Descriptor
end Vive.C.Views
