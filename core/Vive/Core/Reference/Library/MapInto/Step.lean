-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Body
import Vive.Core.IndexedBuffer

/-! An owning map cursor moves both fields of the next occupied bucket. -/
namespace Vive.Core.Reference.Library.MapInto
open Machine

private def code : List Instr :=
  [.step (.unpack 0 [5,6]) 1 1,.step (.slen 7 5) 2 2,
   .step (.cmp .eq (.reg 7) (.lit 0)) 3 5,.step (.pack 0 [5,6]) 4 4,.ret false,
   .step (.shas 5 (.reg 6)) 9 6,.step (.scap 8 5) 7 7,
   .step (.bin .add 6 (.reg 6) (.lit 1)) 8 8,.step (.sfind 6 5 (.reg 6) (.reg 8)) 9 9,
   .step (.stake 5 (.reg 6) 4) 10 14,.step (.bin .add 6 (.reg 6) (.lit 1)) 11 11,
   .step (.unpack 4 [3,1,2]) 12 12,.step (.pack 0 [5,6]) 13 13,.ret true,
   .step (.pack 0 [5,6]) 15 15,.ret false]

abbrev budget := 12
abbrev Kernel (q : CheckedProc) := Body q code 6
def kernel? [DecidableEq Instr] (q : CheckedProc) : Option (PLift (Kernel q)) := body? q code 6

def cursor (row : Value) (pos : UInt64) : Value := .record [row,.word pos]
def input (row : Value) (pos : UInt64) : Slots := #[some (cursor row pos),none,none]

variable {xs : Array (Option Value)} {count : Nat} {pos hash : UInt64}
private def opened (n : Nat) (bank : Array (Option Value)) (idx : UInt64) (limit : Option Value) : Slots :=
  #[none,none,none,none,none,some (.indexed n bank),word idx,word n.toUInt64,limit]

private theorem enter (c : Kernel q) (fits : count < UInt64.size) :
    exec p policy (fuel+3) (frame q (input (.indexed count xs) pos)) [] m =
      run p policy q m fuel (if count = 0 then 3 else 5) (opened count xs pos none) := by
  let mid := opened count xs pos none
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
  let done : Slots := #[some (cursor (.indexed 0 xs) pos),none,none,none,none,none,none,word 0,none]
  refine ⟨done,?_,rfl⟩
  rw [enter c (count:=0) (by decide),if_pos rfl]
  calc
    _ = run p policy q m 1 4 done := step (ok := true) (c.site 3) rfl
    _ = _ := ret (c.site 4)

private def output (xs : Array (Option Value)) (count j : Nat) (key val : Value) : Slots :=
  #[some (cursor (.indexed (count-1) (xs.set! j none)) (j+1).toUInt64),some key,some val]

private theorem takeAt (c : Kernel q)
    (fit : j < UInt64.size) (hit : xs[j]?.join = some (.record [.word hash,key,val])) :
    Returns p policy 5 ⟨q,9,opened count xs j.toUInt64 limit⟩ m true (output xs count j key val) m := by
  let found := opened count xs j.toUInt64 limit
  let size := word count.toUInt64
  let next := (j+1).toUInt64
  let bucket := Value.record [.word hash,key,val]
  let row := Value.indexed (count-1) (xs.set! j none)
  let moved : Slots := #[none,none,none,none,some bucket,some row,word j.toUInt64,size,limit]
  let ready := moved.set! 6 (word next)
  let unpacked : Slots := #[none,some key,some val,word hash,none,some row,word next,size,limit]
  let done : Slots := #[some (cursor row next),some key,some val,word hash,none,none,none,size,limit]
  have take : runOp policy found m (.stake 5 (.reg 6) 4) = .ok ⟨true,moved,m⟩ := by
    have arr : readIndexed found 5 = .ok (count,xs) := rfl
    have at_ : readArg found (.reg 6) = .ok j.toUInt64 := rfl
    simp only [runOp,arr,at_,UInt64.toNat_ofNat_of_lt' fit,hit,bind,Except.bind,pure,Except.pure];rfl
  have inc : runOp policy moved m (.bin .add 6 (.reg 6) (.lit 1)) = .ok ⟨true,ready,m⟩ := by
    unfold ready next;rw [show (j+1).toUInt64 = j.toUInt64+1 by simp];rfl
  have fields : runOp policy ready m (.unpack 4 [3,1,2]) = .ok ⟨true,unpacked,m⟩ := by
    simp [runOp,ready,moved,bucket,liveAt,unpacked,bind,Except.bind,pure,Except.pure,Array.set!_eq_setIfInBounds]
  refine ⟨done,?_,rfl⟩
  calc
    _ = run p policy q m 4 10 moved := step (c.site 9) take
    _ = run p policy q m 3 11 ready := step (c.site 10) inc
    _ = run p policy q m 2 12 unpacked := step (c.site 11) fields
    _ = run p policy q m 1 13 done := step (ok := true) (c.site 12) rfl
    _ = _ := ret (c.site 13)

private theorem skip (h : i<xs.size) (hole : xs[i]?.join=none) :
    IndexedBuffer.findOccupied xs i xs.size = IndexedBuffer.findOccupied xs (i+1) xs.size := by
  unfold IndexedBuffer.findOccupied
  simp only [Nat.min_self,show xs.size-i=(xs.size-(i+1))+1 by omega,IndexedBuffer.findIndex?,
    Bool.false_eq_true,↓reduceIte,hole,Option.isSome_none]

theorem Kernel.yields (c : Kernel q) (live : count ≠ 0) (fits : count < UInt64.size)
    (bound : xs.size < UInt64.size) (idx : IndexedBuffer.findOccupied xs pos.toNat xs.size = j)
    (hit : xs[j]?.join = some (.record [.word hash,key,val])) :
    Returns p policy budget (frame q (input (.indexed count xs) pos)) m true
      #[some (cursor (.indexed (count-1) (xs.set! j none)) (j+1).toUInt64),some key,some val] m := by
  have inside : j<xs.size := by
    by_cases bad : j<xs.size
    · exact bad
    rw [getElem?_neg xs j bad] at hit
    contradiction
  let width := word xs.size.toUInt64
  let initial := opened count xs pos none
  have test : runOp policy initial m (.shas 5 (.reg 6)) = .ok ⟨xs[pos.toNat]?.join.isSome,initial,m⟩ := by
    have arr : readIndexed initial 5 = .ok (count,xs) := rfl
    have at_ : readArg initial (.reg 6) = .ok pos := rfl
    simp only [runOp,arr,at_,bind,Except.bind,pure,Except.pure]
  have take (limit) : Returns p policy 5 ⟨q,9,opened count xs j.toUInt64 limit⟩ m true (output xs count j key val) m :=
    takeAt c (Nat.lt_trans inside bound) hit
  by_cases same : pos.toNat=j
  · rw [same,hit] at test
    have e : pos=j.toUInt64 := by rw [←same];simp
    obtain ⟨done,ran,pre⟩ := (take none).extend (fuel:=8) (by decide)
    refine ⟨done,?_,pre⟩
    rw [show budget=9+3 from rfl,enter c fits,if_neg live]
    calc
      _ = run p policy q m 8 9 initial := step (c.site 5) test
      _ = _ := by unfold initial;rw [e];exact ran
  have first := IndexedBuffer.findOccupied_spec xs pos.toNat xs.size
  rw [idx] at first
  have prior : pos.toNat<j := by rcases first.1 with h|h <;> omega
  have hole : xs[pos.toNat]?.join=none := by
    simpa using first.2 pos.toNat (by omega) (by omega)
  have search := (skip (Nat.lt_trans prior inside) hole).symm.trans idx
  let n := pos.toNat+1
  let sized := opened count xs pos width
  let start := opened count xs n.toUInt64 width
  let found := opened count xs j.toUInt64 width
  rw [hole] at test
  have inc : runOp policy sized m (.bin .add 6 (.reg 6) (.lit 1)) = .ok ⟨true,start,m⟩ := by
    unfold start n;rw [show (pos.toNat+1).toUInt64=pos+1 by simp];rfl
  have find : runOp policy start m (.sfind 6 5 (.reg 6) (.reg 8)) = .ok ⟨true,found,m⟩ := by
    have arr : readIndexed start 5 = .ok (count,xs) := rfl
    have lo : readArg start (.reg 6) = .ok n.toUInt64 := rfl
    have hi : readArg start (.reg 8) = .ok xs.size.toUInt64 := rfl
    have ok : n < UInt64.size := by unfold n;omega
    simp only [runOp,arr,lo,hi,UInt64.toNat_ofNat_of_lt' bound,UInt64.toNat_ofNat_of_lt' ok,
      n,search,bind,Except.bind,pure,Except.pure];rfl
  obtain ⟨done,ran,pre⟩ := take width
  refine ⟨done,?_,pre⟩
  rw [show budget=9+3 from rfl,enter c fits,if_neg live]
  calc
    _ = run p policy q m 8 6 initial := step (c.site 5) test
    _ = run p policy q m 7 7 sized := step (ok:=true) (c.site 6) rfl
    _ = run p policy q m 6 8 start := step (c.site 7) inc
    _ = run p policy q m 5 9 found := step (c.site 8) find
    _ = _ := ran

end Vive.Core.Reference.Library.MapInto
