-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Filter.Repair
import Vive.Core.Reference.Library.WordMap.Physical

/-! Extraction preserves the original vacancy. The remaining pairs may
    move within the suffix, so the replacement cursor revisits this slot. -/
namespace Vive.Core.Reference.Library.WordMap.Filter.Cursor
variable {K : Type} [KeyForm K] {x : Cursor K}
def pair (x : Cursor K) (h : x.live) := x.hit.2.get h
theorem found (h : x.live) : x.hit.2=some (x.pair h) := (Option.some_get h).symm
theorem chosen (h : x.live) : x.t.at? x.slot=some (x.pair h) := resident (found h)
def left (x : Cursor K) := (x.pending.length-1).toUInt64
def item (x : Cursor K) := (x.hit.2.map (Pair.fields x.read)).getD ⟨0,.word 0,.word 0⟩
theorem fields (h : x.live) : x.item=Pair.fields x.read (x.pair h) := by unfold item;rw [found h];rfl
def hole (x : Cursor K) := x.t.put x.slot none
def state (x : Cursor K) (t : Table K) (pos left : UInt64) :=
  Value.record [t.storage x.read,.word (mask x.t.width),.word pos,.word left]
def token (x : Cursor K) := x.state x.t x.begin_.toUInt64 x.pending.length.toUInt64
def ticket (x : Cursor K) :=
  Value.record [x.state x.hole x.slot.toUInt64 x.left,.word x.item.hash,x.item.key]
def repaired (x : Cursor K) := Remove.erased x.t x.slot

theorem rankSlot (h : x.live) : distance x.t.width x.cut x.slot=x.index :=
  distance_after (cutOK h).1 (bounds h).2
theorem punched (h : x.live) : contents x.hole x.cut x.index=contents x.t x.cut (x.index+1) := by
  unfold contents hole
  rw [write (cutOK h).1 (Table.inside (chosen h)),rankSlot h]
  have lt : x.index<((row x.t x.cut).set x.index none).length := by simpa using (bounds h).2
  rw [List.drop_eq_getElem_cons lt,List.getElem_set_self,List.drop_set_of_lt (Nat.lt_succ_self x.index)];rfl

variable [DecidableEq K]
theorem repairOK (h : x.live) : Table.Equivalent x.hole x.repaired.table x.t.width :=
  Remove.corrected x.valid (chosen h)
theorem preserves (h : x.live) :
    x.repaired.table.at? x.cut=none ∧ (contents x.repaired.table x.cut x.index).Perm
      (contents x.t x.cut (x.index+1)) := by
  have chain := Remove.startAt x.valid (chosen h) (cutOK h).1 (cutOK h).2
  have order_ : x.index≤distance x.hole.width x.cut x.slot := by simp only [hole,Table.put_width,rankSlot h,Nat.le_refl]
  obtain ⟨vac,perm⟩ := retains x.hole.width chain order_
  rw [←punched h];exact ⟨vac,perm⟩

def take (x : Cursor K) (h : x.live) : Cursor K where
  t := x.repaired.table
  valid := (repairOK h).valid
  cut := x.cut
  vacancy _ := ⟨by rw [(repairOK h).layout];exact (cutOK h).1,(preserves h).1⟩
  start := some x.index
  first e := by cases e
  active _ e := by
    cases e;rw [(repairOK h).layout]
    have := bounds h;have := x.positive;omega
  read := x.read
  policy := x.policy
  mem := x.mem

theorem transferred (h : x.live) : x.pending.Perm (x.pair h :: (x.take h).pending) := by
  rw [suffix (found h)]
  exact (preserves h).2.symm.cons _
theorem resumes (h : x.live) :
    (x.take h).token=x.state x.repaired.table x.slot.toUInt64 x.left := by
  have len := (transferred h).length_eq
  have left_ : (x.take h).pending.length=x.pending.length-1 := by rw [len];rfl
  unfold token;rw [left_];simp only [take,begin_,place,state,(repairOK h).layout];rfl
end Vive.Core.Reference.Library.WordMap.Filter.Cursor
