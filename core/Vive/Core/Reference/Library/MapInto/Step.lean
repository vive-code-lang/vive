-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Body
import Vive.Core.IndexedBuffer

/-! An owning map cursor moves both fields of the next occupied bucket. -/
namespace Vive.Core.Reference.Library.MapInto
open Machine

private def code : List Instr :=
  [.step (.unpack 0 [5,6]) 1 1,.step (.slen 7 5) 2 2,
   .step (.cmp .eq (.reg 7) (.lit 0)) 3 5,.step (.pack 0 [5,6]) 4 4,.ret false,
   .step (.scap 9 5) 6 6,.step (.sfind 8 5 (.reg 6) (.reg 9)) 7 7,
   .step (.stake 5 (.reg 8) 4) 8 12,.step (.bin .add 6 (.reg 8) (.lit 1)) 9 9,
   .step (.unpack 4 [3,1,2]) 10 10,.step (.pack 0 [5,6]) 11 11,.ret true,
   .step (.pack 0 [5,6]) 13 13,.ret false]

abbrev Kernel (q : CheckedProc) := Body q code 7
def kernel? [DecidableEq Instr] (q : CheckedProc) : Option (PLift (Kernel q)) := body? q code 7

def cursor (row : Value) (pos : UInt64) : Value := .record [row,.word pos]
def input (row : Value) (pos : UInt64) : Slots := #[some (cursor row pos),none,none]

variable {xs : Array (Option Value)} {count : Nat} {pos hash : UInt64}
private def opened (n : Nat) (bank : Array (Option Value)) (idx : UInt64) : Slots :=
  #[none,none,none,none,none,some (.indexed n bank),word idx,word n.toUInt64,none,none]

private theorem enter (c : Kernel q) (fits : count < UInt64.size) :
    exec p policy (fuel+3) (frame q (input (.indexed count xs) pos)) [] m =
      run p policy q m fuel (if count = 0 then 3 else 5) (opened count xs pos) := by
  let mid := opened count xs pos
  have cond : IR.Cmp.eq.eval count.toUInt64 0 = decide (count = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp [IR.Cmp.eval,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' fits]
  have cmp : runOp policy mid m (.cmp .eq (.reg 7) (.lit 0)) = .ok ⟨decide (count = 0),mid,m⟩ := by
    rw [←cond];rfl
  rw [frame,entry_vacant_locals c.vacant]
  calc
    _ = run p policy q m (fuel+2) 1 (mid.set! 7 none) := step (ok := true) (c.site 0) rfl
    _ = run p policy q m (fuel+1) 2 mid := step (ok := true) (c.site 1) rfl
    _ = _ := by simpa only [decide_eq_true_eq] using step (p := p) (n := fuel) (c.site 2) cmp

theorem Kernel.empty (c : Kernel q) :
    Returns p policy 5 (frame q (input (.indexed 0 xs) pos)) m false (input (.indexed 0 xs) pos) m := by
  let done : Slots := #[some (cursor (.indexed 0 xs) pos),none,none,none,none,none,none,word 0,none,none]
  refine ⟨done,?_,rfl⟩
  rw [enter c (count:=0) (by decide),if_pos rfl]
  calc
    _ = run p policy q m 1 4 done := step (ok := true) (c.site 3) rfl
    _ = _ := ret (c.site 4)

theorem Kernel.yields (c : Kernel q) (live : count ≠ 0) (fits : count < UInt64.size)
    (bound : xs.size < UInt64.size) (idx : IndexedBuffer.findOccupied xs pos.toNat xs.size = j)
    (hit : xs[j]?.join = some (.record [.word hash,key,val])) :
    Returns p policy 10 (frame q (input (.indexed count xs) pos)) m true
      #[some (cursor (.indexed (count-1) (xs.set! j none)) (j+1).toUInt64),some key,some val] m := by
  let size := word count.toUInt64
  let width := word xs.size.toUInt64
  let at_ := word j.toUInt64
  let next := (j+1).toUInt64
  let bucket := Value.record [.word hash,key,val]
  let row := Value.indexed (count-1) (xs.set! j none)
  let start := (opened count xs pos).set! 9 width
  let found := start.set! 8 at_
  let moved : Slots := #[none,none,none,none,some bucket,some row,word pos,size,at_,width]
  let ready := moved.set! 6 (word next)
  let unpacked : Slots := #[none,some key,some val,word hash,none,some row,word next,size,at_,width]
  let done : Slots := #[some (cursor row next),some key,some val,word hash,none,none,none,size,at_,width]
  have jfit : j < UInt64.size := by
    by_cases h : j < xs.size
    · exact Nat.lt_trans h bound
    rw [getElem?_neg xs j h] at hit
    contradiction
  have find : runOp policy start m (.sfind 8 5 (.reg 6) (.reg 9)) = .ok ⟨true,found,m⟩ := by
    have arr : readIndexed start 5 = .ok (count,xs) := rfl
    have lo : readArg start (.reg 6) = .ok pos := rfl
    have hi : readArg start (.reg 9) = .ok xs.size.toUInt64 := rfl
    simp only [runOp,arr,lo,hi,UInt64.toNat_ofNat_of_lt' bound,idx,bind,Except.bind,pure,Except.pure];rfl
  have take : runOp policy found m (.stake 5 (.reg 8) 4) = .ok ⟨true,moved,m⟩ := by
    have arr : readIndexed found 5 = .ok (count,xs) := rfl
    have at_ : readArg found (.reg 8) = .ok j.toUInt64 := rfl
    simp only [runOp,arr,at_,UInt64.toNat_ofNat_of_lt' jfit,hit,bind,Except.bind,pure,Except.pure];rfl
  have inc : runOp policy moved m (.bin .add 6 (.reg 8) (.lit 1)) = .ok ⟨true,ready,m⟩ := by
    unfold ready next;rw [show (j+1).toUInt64 = j.toUInt64+1 by simp];rfl
  have fields : runOp policy ready m (.unpack 4 [3,1,2]) = .ok ⟨true,unpacked,m⟩ := by
    simp [runOp,ready,moved,bucket,liveAt,unpacked,bind,Except.bind,pure,Except.pure,Array.set!_eq_setIfInBounds]
  refine ⟨done,?_,rfl⟩
  rw [enter c fits,if_neg live]
  calc
    _ = run p policy q m 6 6 start := step (ok := true) (c.site 5) rfl
    _ = run p policy q m 5 7 found := step (c.site 6) find
    _ = run p policy q m 4 8 moved := step (c.site 7) take
    _ = run p policy q m 3 9 ready := step (c.site 8) inc
    _ = run p policy q m 2 10 unpacked := step (c.site 9) fields
    _ = run p policy q m 1 11 done := step (ok := true) (c.site 10) rfl
    _ = _ := ret (c.site 11)

end Vive.Core.Reference.Library.MapInto
