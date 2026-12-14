-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Copy.Cursor

namespace Vive.Core.Reference.Library.PackedKey.Copy
variable (c : Cursor)

theorem Input.small (x : Input) : x.groups<2^64 := by
  have:=x.count.toNat_lt;unfold Input.groups Input.complete Input.rest Input.n;split<;>omega
theorem Input.limits (x : Input) (ok : x.valid) :
    x.read<2^64 ∧ x.write<2^64 ∧ x.srcEnd<2^64 ∧ x.dstEnd<2^64 := by
  have:=x.sizes.1;have:=x.src.size.toNat_lt;have:=x.dest.size.toNat_lt
  unfold Input.valid Input.read Input.write Input.srcEnd Input.dstEnd at *;omega

theorem off : eval c offset=(c.x.at_%8).toUInt64 := by
  change c.x.index &&& 7=(c.x.index.toNat%8).toUInt64
  simpa using Extent.tailSize _ c.x.index.toNat_lt
theorem capacity : eval c room=c.x.room.toUInt64 := by
  change (8-eval c offset) &&& 7=_
  rw [off,show 8-(c.x.at_%8).toUInt64=(8-c.x.at_%8).toUInt64 from
    (UInt64.ofNat_sub (show c.x.at_%8≤8 by omega)).symm]
  exact Extent.tailSize _ (by omega)

def Input.short (x : Input) := decide (x.n<x.room)
theorem leading : eval c (head c.x.short)=c.x.head.toUInt64 := by
  unfold head Input.short Input.head
  by_cases h : c.x.n<c.x.room
  · rw [decide_eq_true h,if_pos rfl,Nat.min_eq_left (Nat.le_of_lt h)]
    exact UInt64.ofNat_toNat.symm
  · rw [decide_eq_false h,if_neg (by decide),Nat.min_eq_right (Nat.le_of_not_gt h)]
    exact capacity c

private theorem add (a b : UInt64) : a+b=(a.toNat+b.toNat).toUInt64 := by
  simp
theorem srcEnd : eval c limit=c.x.srcEnd.toUInt64 := add ..
theorem dstEnd : eval c (at_+n)=c.x.dstEnd.toUInt64 := add ..

theorem from_ : eval c read=c.x.read.toUInt64 := by
  change c.x.start+c.x.head.toUInt64=_
  rw [show c.x.start=c.x.from_.toUInt64 from UInt64.ofNat_toNat.symm]
  exact (UInt64.ofNat_add ..).symm
theorem to_ : eval c (at_+var .head)=c.x.write.toUInt64 := by
  change c.x.index+c.x.head.toUInt64=_
  rw [show c.x.index=c.x.at_.toUInt64 from UInt64.ofNat_toNat.symm]
  exact (UInt64.ofNat_add ..).symm

theorem rest : eval c remain=c.x.rest.toUInt64 := by
  change c.x.count-c.x.head.toUInt64=_
  rw [show c.x.count=c.x.n.toUInt64 from UInt64.ofNat_toNat.symm]
  exact (UInt64.ofNat_sub c.x.sizes.1).symm
theorem restFits : c.x.rest<2^64 := by unfold Input.rest Input.n;have:=c.x.count.toNat_lt;omega
theorem partial_ : eval c residue=c.x.residue.toUInt64 := by
  change eval c remain &&& 7=_
  rw [rest];exact Extent.tailSize _ (restFits c)
theorem full : eval c complete=c.x.complete.toUInt64 := by
  change eval c remain >>> 3=_
  rw [rest];exact Extent.groups _ (restFits c)
theorem planned : eval c (groups (decide c.x.extend))=c.x.groups.toUInt64 ∧
    eval c (tail (decide c.x.extend))=c.x.tail.toUInt64 := by
  simp only [groups,tail,Input.groups,Input.tail,decide_eq_true_eq]
  by_cases pad : c.x.extend
  · simp only [pad,↓reduceIte]
    refine ⟨?_,rfl⟩
    change eval c complete+1=_
    rw [full];exact (UInt64.ofNat_add ..).symm
  · simp only [pad,↓reduceIte];exact ⟨full c,partial_ c⟩

theorem srcSlot (ok : c.x.valid) : eval c readSlot=(c.x.cell 0).toUInt64 :=
  Extent.groups _ (c.x.limits ok).1
theorem dstSlot (ok : c.x.valid) : eval c putSlot=(c.x.slot 0).toUInt64 := by
  change eval c (at_+var .head) >>> 3=_
  rw [to_];exact Extent.groups _ (c.x.limits ok).2.1
theorem shifted (ok : c.x.valid) : eval c amount=(Endian.bits c.x.amount).toUInt64 := by
  change (c.x.read.toUInt64 &&& 7)*8=_
  rw [Extent.tailSize _ (c.x.limits ok).1,Query.stride];rfl

end Vive.Core.Reference.Library.PackedKey.Copy
