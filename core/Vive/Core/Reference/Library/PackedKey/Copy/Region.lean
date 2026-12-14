-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Span.Model
import Vive.Core.Reference.Library.PackedKey.Blend.Edit

/-! Split an interval at the destination's next word boundary.
    The final partial word may move whole when both ranges end
    together and its source is aligned. -/
namespace Vive.Core.Reference.Library.PackedKey.Copy
structure Input where
  dest : Key
  src : Key
  destSized : dest.sized
  srcSized : src.sized
  index : UInt64
  start : UInt64
  count : UInt64
  policy : RunPolicy
  mem : Memory

namespace Input
variable (x : Input)
def at_ := x.index.toNat
def from_ := x.start.toNat
def n := x.count.toNat
def srcEnd := x.from_+x.n
def dstEnd := x.at_+x.n
def valid := x.srcEnd≤x.src.size.toNat ∧ x.dstEnd≤x.dest.size.toNat
instance : Decidable x.valid := inferInstanceAs (Decidable (_≤_ ∧ _≤_))
def room := (8-x.at_%8)%8
def head := min x.n x.room
def rest := x.n-x.head
def read := x.from_+x.head
def write := x.at_+x.head
def complete := x.rest/8
def residue := x.rest%8
def extend := x.residue≠0 ∧ x.read%8=0 ∧ x.srcEnd=x.src.size.toNat ∧ x.dstEnd=x.dest.size.toNat
instance : Decidable x.extend := inferInstanceAs (Decidable (_≠0 ∧ _=0 ∧ _=_ ∧ _=_))
def groups := if x.extend then x.complete+1 else x.complete
def tail := if x.extend then 0 else x.residue
def slot (i : Nat) := x.write/8+i
def cell (i : Nat) := x.read/8+i
def extra := x.head+8*x.groups+x.tail

theorem sizes : x.head≤x.n ∧ x.at_%8+x.head≤8 ∧ x.head<8 := by unfold head room;omega
theorem aligned (h : x.head<x.n) : x.write%8=0 := by unfold write head room at *;omega
theorem coverage : x.n≤x.extra ∧ x.extra<x.n+8 ∧ (¬x.extend → x.extra=x.n) := by
  have le:=x.sizes.1
  unfold extra groups tail
  by_cases h : x.extend
  · have nz:=h.1
    rw [if_pos h,if_pos h]
    refine ⟨?_,?_,fun no=>(no h).elim⟩ <;>unfold complete residue rest at * <;>omega
  · rw [if_neg h,if_neg h]
    unfold complete residue rest
    omega

theorem whole (h : i<x.groups) :
    x.head+8*i<x.n ∧ (x.read%8≠0 → x.head+8*(i+1)≤x.n) := by
  have le:=x.sizes.1
  unfold groups at h
  by_cases pad : x.extend
  · rw [if_pos pad] at h
    have nz:=pad.1;have eq:=pad.2.1
    unfold complete residue rest at *;omega
  · rw [if_neg pad] at h;unfold complete rest at h;omega

theorem last (h : 0<x.tail) :
    x.tail<8 ∧ x.head<x.n ∧ x.n=x.head+8*x.groups+x.tail := by
  have eq:=x.coverage.2.2
  unfold extra at eq
  by_cases pad : x.extend
  · simp [tail,pad] at h
  · have fit:=eq pad
    have lt : x.tail<8 := by rw [tail,if_neg pad];unfold residue;omega
    omega

theorem address (aligned_ : x.head<x.n) : 8*x.slot i=x.write+8*i := by
  have:=x.aligned aligned_;unfold slot;omega
theorem destFits (ok : x.valid) (lt : x.head+8*i<x.n) : x.slot i<x.dest.data.cells.size := by
  have le:=ok.2
  rw [x.destSized];unfold extent slot write dstEnd at *;omega
theorem srcFits (ok : x.valid) (lt : i<x.groups) :
    x.cell i<x.src.data.cells.size ∧ (x.read%8≠0 → x.cell (i+1)<x.src.data.cells.size) := by
  have le:=ok.1
  obtain ⟨first,second⟩:=x.whole lt
  rw [x.srcSized];unfold extent cell read srcEnd at *
  constructor
  · omega
  · intro skip;have:=second skip;omega
theorem headFits (ok : x.valid) (nz : 0<x.head) : x.at_/8<x.dest.data.cells.size := by
  have le:=ok.2;have size:=x.sizes.1
  rw [x.destSized];unfold extent dstEnd at *;omega
theorem tailFits (ok : x.valid) (nz : 0<x.tail) : x.slot x.groups<x.dest.data.cells.size :=
  x.destFits ok (by have:=(x.last nz).2.2;omega)
end Input
end Vive.Core.Reference.Library.PackedKey.Copy
