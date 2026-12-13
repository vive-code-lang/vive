-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Window.Check

/-! The inner loop chooses a scalar or a leading ASCII run. Each successful step carries a proof
    that the consumed bytes form whole scalars. -/
namespace Vive.Core.Reference.Library.UTF8.Window

open Adapter
def asciiCount := (Formula.zeros .high (data &&& .lit Bytes.Lanes.high)) >>> 3
def asciiMove : Tree Move :=
  .branch (lt left asciiCount) (.leaf (.skip left)) (.leaf (.skip asciiCount))
def body : Tree Move := .branch (lt used stop)
  (.branch (lt leading (imm 128)) asciiMove (.branch (lt leading (imm 194)) (malformed 1)
    (.branch (lt (imm 244) leading) (malformed 1) restricted))) (.leaf .done)

private theorem count (x : Current) : (val x asciiCount).toNat = ASCII.size x.w :=
  Endian.shifting (n := 3) (by decide) (Vive.BitEnd.high.count (Mask.highs x.w))
private theorem asciiPath (x : Current) (pos : 0<x.left) (a : head x.f<128) : Sound x (read x asciiMove) := by
  obtain ⟨nz,clean⟩ := ASCII.skip (w := x.w) a pos
  have ok : Clean x.f (min x.left (ASCII.size x.w)) := clean
  simp only [asciiMove,branch,lt_,remaining,count,leaf]
  by_cases h : x.left < ASCII.size x.w
  · rw [Nat.min_eq_left (Nat.le_of_lt h)] at ok
    simp [h,Sound,remaining,pos,ok]
  · rw [Nat.min_eq_right (Nat.le_of_not_gt h)] at ok nz
    simp [h,Sound,count,nz,ok,Nat.le_of_not_gt h]

theorem step (x : Current) : Sound x (read x body) := by
  have balance := x.sum
  simp only [body,branch,lt_,used_,stop_,header,nat x (n:=128) (by decide),
    nat x (n:=194) (by decide),nat x (n:=244) (by decide),leaf]
  split
  · have pos : 0<x.left := by omega
    split
    · exact asciiPath x pos (by assumption)
    split
    · exact refused x pos (by unfold lead; omega)
    split
    · exact refused x pos (by unfold lead; omega)
    · exact restricted_ x pos (by omega) (by omega)
  · change x.left=0
    omega

end Vive.Core.Reference.Library.UTF8.Window
