-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Init

/-! Member addresses retain the containing allocation and an offset in
bytes. Geometry gives the target's element size and field offsets. -/
namespace Vive.C.Resources.Threaded

structure Address where
  block : Option Nat
  byte : Nat
  deriving DecidableEq,Repr

def Address.start (ptr : Option Nat) := Address.mk ptr 0

structure Geometry where
  size : String → Nat
  offset : String → Nat → Nat

def element (g : Geometry) (base : Address) (elem : String) (index : Nat) :=
  {base with byte := base.byte + index*g.size elem}

def member (g : Geometry) (base : Address) (elem : String) (index field : Nat) :=
  let item := element g base elem index
  {item with byte := item.byte + g.offset elem field}

/-- Subtract the byte offset from the child descriptor, then the saved index
    in units of the enclosing element. Both results must stay within the block. -/
def restore (g : Geometry) (child : Address) (elem : String) (index field : Nat) : Option Address := do
  let off := g.offset elem field
  guard (off ≤ child.byte)
  let item := child.byte-off
  let span := index*g.size elem
  guard (span ≤ item)
  return {child with byte := item-span}

theorem restoration (g : Geometry) (base : Address) (elem : String) (index field : Nat) :
    restore g (member g base elem index field) elem index field = some base := by
  simp [restore,member,element,guard]

/-- With an actual containing object, the addressed child fits entirely in the
    reservation. The enclosing object's offset can include padding. -/
theorem within (g : Geometry) (base : Address) (elem : String) (index field count extent : Nat)
    (live : index < count) (fits : g.offset elem field + extent ≤ g.size elem) :
    (member g base elem index field).byte + extent ≤ base.byte + count*g.size elem := by
  have enough := Nat.mul_le_mul_right (g.size elem) live
  change (index+1)*g.size elem ≤ count*g.size elem at enough
  simp only [Nat.add_mul,Nat.one_mul] at enough
  simp only [member,element]
  omega

end Vive.C.Resources.Threaded
