-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Memory

/-! C projection of a member. A direct count is cast to size_t and
a fixed array uses the quotient of its byte size by its element
stride. The mathematical length of a valid member is exact in both
cases. -/
namespace Vive.C.Mapped.Body

inductive Length where
  | counted (path : Path)
  | array
  deriving Repr, DecidableEq

def Length.read (m : Space) (obj : UInt64) (data : Cell) : Length → Option UInt64
  | .counted path => do
    let .integer n ← m.member obj path | none
    return Buffer.castSize n
  | .array => do
    let .array _ size stride := data | none
    guard (stride != 0)
    return size / stride

/-- A valid counted field announces its length as a mathematical
integer. Fixed arrays have a whole number of positive-size elements. -/
inductive Length.Declares (m : Space) (obj : UInt64) : Cell → Length → UInt64 → Prop where
  | count (h : m.member obj path = some (.integer (n.toNat : Int))) :
      Declares m obj data (.counted path) n
  | array (h : size.toNat = n.toNat * stride.toNat) (pos : stride ≠ 0) :
      Declares m obj (.array p size stride) .array n

theorem Length.Declares.exact {len : Length} (h : len.Declares m obj data n) :
    len.read m obj data = some n := by
  cases h with
  | count h =>
    simp [read,h]
    apply UInt64.toNat_inj.mp
    unfold Buffer.castSize
    have := n.toNat_lt
    rw [UInt64.toNat_ofNat']
    omega
  | array h pos =>
    simp [read,pos,guard]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_div,h,Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (fun h => pos (UInt64.toNat_inj.mp h)))]

inductive Projection where
  | word (path : Path)
  | flag (path : Path)
  | pointer (path : Path)
  | address (path : Path)
  | descriptor (text : Bool) (path : Path)
  | span (text : Bool) (path : Path) (count : Length)
  deriving Repr, DecidableEq

def view (text : Bool) (v : Span) := if text then Datum.text v else Datum.sequence v

def Projection.read (m : Space) (obj : UInt64) : Projection → Option Datum
  | .word path => do
    let .integer z ← m.member obj path | none
    return .word (Buffer.castSize z)
  | .flag path => do
    let .integer z ← m.member obj path | none
    return .flag (z != 0)
  | .pointer path => do
    let .pointer p ← m.member obj path | none
    return .object p
  | .address path => do
    let .object p ← m.member obj path | none
    return .object p
  | .descriptor text path => do
    let .descriptor v ← m.member obj path | none
    return view text v
  | .span text path count => do
    let cell ← m.member obj path
    return view text ⟨← cell.data,← count.read m obj cell⟩

/-- The logical content of a field tied to a physical member by the
application mapping. Integer projections give the low 64 bits and a
boolean represents whether the underlying integer is nonzero. -/
inductive Projection.Content (m : Space) (obj : UInt64) : Projection → Datum → Prop where
  | word (h : m.member obj path = some (.integer z)) (bits : (n.toNat : Int) = z % 2^64) :
      Content m obj (.word path) (.word n)
  | flag (h : m.member obj path = some (.integer z)) :
      Content m obj (.flag path) (.flag (z != 0))
  | pointer (h : m.member obj path = some (.pointer p)) :
      Content m obj (.pointer path) (.object p)
  | address (h : m.member obj path = some (.object p)) :
      Content m obj (.address path) (.object p)
  | descriptor (h : m.member obj path = some (.descriptor v)) :
      Content m obj (.descriptor text path) (view text v)
  | span (h : m.member obj path = some cell) (data : cell.data = some p)
      (size : count.Declares m obj cell n) :
      Content m obj (.span text path count) (view text ⟨p,n⟩)

theorem Projection.Content.exact {pr : Projection} (content : pr.Content m obj v) :
    pr.read m obj = some v := by
  cases content with
  | word h bits =>
    simp [read,h]
    apply UInt64.toNat_inj.mp
    rw [Buffer.castSize,UInt64.toNat_ofNat']
    omega
  | span h data size => simp [read,h,data,size.exact]
  | flag h | pointer h | address h | descriptor h => simp [read,h]

end Vive.C.Mapped.Body
