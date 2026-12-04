-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Path
import Vive.C.Resources.Threaded.Packing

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
  offset : String → Path → Nat
  encoded : Address → Aligned

def Geometry.word (g : Geometry) (x : Option Address) := x.elim Aligned.zero g.encoded

def Geometry.distance (g : Geometry) (elem : String) (path : Path) :=
  if path.isEmpty then 0 else g.offset elem path

def element (g : Geometry) (base : Address) (elem : String) (index : Nat) :=
  {base with byte := base.byte + index*g.size elem}

def member (g : Geometry) (base : Address) (elem : String) (index : Nat) (path : Path) :=
  let item := element g base elem index
  {item with byte := item.byte + g.distance elem path}

/-- Subtract the byte offset from the child descriptor, then the saved index
    in units of the enclosing element. Both results must stay within the block. -/
def restore (g : Geometry) (child : Address) (elem : String) (index : Nat) (path : Path) : Option Address := do
  let off := g.distance elem path
  guard (off ≤ child.byte)
  let item := child.byte-off
  let span := index*g.size elem
  guard (span ≤ item)
  return {child with byte := item-span}

theorem restoration (g : Geometry) (base : Address) (elem : String) (index : Nat) (path : Path) :
    restore g (member g base elem index path) elem index path = some base := by
  simp [restore,member,element,guard]

/-- With an actual containing object, the addressed child fits entirely in the
    reservation. The enclosing object's offset can include padding. -/
theorem within (g : Geometry) (base : Address) (elem : String) (index : Nat) (path : Path) (count extent : Nat)
    (live : index < count) (fits : g.distance elem path + extent ≤ g.size elem) :
    (member g base elem index path).byte + extent ≤ base.byte + count*g.size elem := by
  have enough := Nat.mul_le_mul_right (g.size elem) live
  change (index+1)*g.size elem ≤ count*g.size elem at enough
  simp only [Nat.add_mul,Nat.one_mul] at enough
  simp only [member,element]
  omega

end Vive.C.Resources.Threaded
