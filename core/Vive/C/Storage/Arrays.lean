-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Storage.Access

namespace Vive.C.Storage
variable {ts : Types} {t : Ty} {layout : Layout} {arr : Location} {i n : Nat}

theorem array_type (h : ts.layout t = some layout) :
    ts.layout (.array t n) = some ⟨n*layout.size,layout.align,.array t n⟩ := by simp [Types.layout,h]

/-- C lvalue conversion takes the address of the first element
    without a storage read. The remaining extent, allocation,
    lifetime and read-only qualification are carried through. -/
theorem array_decay (ctx : Context α) (h : arr.ty = .array t n) (w : α) (seen : Trace) :
    (ctx.val (pure (.lvalue arr))).run (w,seen) = some (.pointer {arr with ty := t},w,seen) := by
  simp [Context.val,h]

def element (arr : Location) (t : Ty) (i size : Nat) :=
  {arr with ty := t, addr := {arr.addr with pos := arr.addr.pos+i*size}}

/-- Pointer arithmetic within a declared array reaches its
    one-past address. Greater indices fail before dereference. -/
theorem array_index (h : ts.layout t = some layout) (pos : 0 < layout.size) (live : arr.addr.base ≠ .null)
    (lo : arr.addr.start ≤ arr.addr.pos) (end_ : arr.addr.stop = arr.addr.pos+n*layout.size) :
    ({arr with ty := t} : Location).index ts i = if i ≤ n then some (element arr t i layout.size) else none := by
  have width : ts.size t = some layout.size := by simp [Types.size,h]
  have bound : arr.addr.pos+i*layout.size ≤ arr.addr.stop ↔ i ≤ n := by
    rw [end_,Nat.add_le_add_iff_left,Nat.mul_le_mul_right_iff pos]
  have begin_ : arr.addr.start ≤ arr.addr.pos+i*layout.size := by omega
  have sums : (arr.addr.pos : Int)+i*layout.size = Int.ofNat (arr.addr.pos+i*layout.size) := by simp
  have a : (arr.addr.start : Int) ≤ (arr.addr.pos : Int)+i*layout.size := by rw [sums]; exact Int.ofNat_le.mpr begin_
  have b : (arr.addr.pos : Int)+i*layout.size ≤ (arr.addr.stop : Int) ↔ i ≤ n := by
    rw [sums]; exact Int.ofNat_le.trans bound
  have v : ((arr.addr.pos : Int)+i*layout.size).toNat = arr.addr.pos+i*layout.size := by rw [sums]; rfl
  by_cases fit : i ≤ n <;> simp [Location.index,Address.add,width,a,b,v,fit,element,live,guard,failure]

/-- The one-past address is excluded by the actual typed access test.
    Every in-bounds element has its entire aligned extent. -/
theorem array_access (pos : 0 < layout.size) (live : arr.addr.base ≠ .null) (lo : arr.addr.start ≤ arr.addr.pos)
    (end_ : arr.addr.stop = arr.addr.pos+n*layout.size)
    (start : arr.addr.pos % layout.align = 0) (width : layout.size % layout.align = 0) :
    (element arr t i layout.size).addr.access layout ↔ i < n := by
  have align : (arr.addr.pos+i*layout.size) % layout.align = 0 := by
    rw [Nat.add_mod,Nat.mul_mod,start,width]; simp
  have fit : arr.addr.pos+i*layout.size+layout.size ≤ arr.addr.stop ↔ i < n := by
    rw [end_,Nat.add_assoc,←Nat.succ_mul,Nat.add_le_add_iff_left,Nat.mul_le_mul_right_iff pos]
    omega
  have low : arr.addr.start ≤ arr.addr.pos+i*layout.size := by omega
  simp [element,Address.access,live,low,align,fit]

end Vive.C.Storage
