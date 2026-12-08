-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Reverse.Contents
import Vive.Core.Reference.Library.Bytes.Paint
import Vive.Core.Reference.Library.Body

/-! Validate the generated two-cursor loop, including its checked
    subtraction, both reads before any store, and the singleton path. -/
namespace Vive.Core.Reference.Library.Bytes.Reverse
open Machine
open Interleaving (valid)

private def code : List Instr :=
  [.step (.len 2 0) 1 1,
   .step (.set 3 (.lit 0)) 2 2,
   .step (.set 4 (.reg 2)) 3 3,
   .step (.cmp .lt (.reg 3) (.reg 4)) 4 16,
   .step (.cmp .le (.lit 1) (.reg 4)) 5 18,
   .step (.bin .sub 5 (.reg 4) (.lit 1)) 6 6,
   .step (.set 4 (.reg 5)) 7 7,
   .step (.cmp .lt (.reg 3) (.reg 5)) 8 12,
   .step (.byteLoad 6 0 (.reg 3) .u8) 9 18,
   .step (.byteLoad 7 0 (.reg 5) .u8) 10 18,
   .step (.byteStore 0 (.reg 3) (.reg 7) .u8) 11 18,
   .step (.byteStore 0 (.reg 5) (.reg 6) .u8) 12 18,
   .step (.bin .add 8 (.reg 3) (.lit 1)) 13 13,
   .step (.cmp .le (.reg 3) (.reg 8)) 14 18,
   .step (.set 3 (.reg 8)) 15 15, .jump 3,
   .step (.set 1 (.reg 2)) 17 17,
   .ret true, .ret false]

abbrev Certificate (proc : CheckedProc) := Body proc code 7

def certify? [DecidableEq Instr] (proc : CheckedProc) : Option (PLift (Certificate proc)) :=
  body? proc code 7

def inputs (v : ByteView) : Slots := #[view v,none]
def outputs (v : ByteView) : Slots := #[view v,word v.length.toUInt64]
def steps (v : ByteView) := 13*((v.length+1)/2) + 6

private structure Temp where
  hi : Option Value := none
  left : Option Value := none
  right : Option Value := none
  next : Option Value := none

private def work (v : ByteView) (i j : Nat) (t : Temp) : Slots :=
  #[view v,none,word v.length.toUInt64,word i.toUInt64,word j.toUInt64,t.hi,t.left,t.right,t.next]

private def head (v : ByteView) (i : Nat) (t : Temp) := work v i (v.length-i) t

private def tail (v : ByteView) (i : Nat) (t : Temp) :=
  work v i (mirror v i) {t with hi := word (mirror v i).toUInt64}

private theorem setup (k : Certificate proc) (v : ByteView) :
    exec p policy (n+3) (frame proc (inputs v)) [] mem = run p policy proc mem n 3 (head v 0 {}) := by
  let a : Slots := #[view v,none,word v.length.toUInt64,none,none,none,none,none,none]
  rw [frame,entry_vacant_locals k.vacant]
  calc
    _ = run p policy proc mem (n+2) 1 a := step (ok := true) (k.site 0) rfl
    _ = run p policy proc mem (n+1) 2 (a.set! 3 (word 0)) := step (ok := true) (k.site 1) rfl
    _ = _ := step (ok := true) (k.site 2) rfl

private theorem prepare (k : Certificate proc) (size : sized v) (active : i < v.length - i) (t : Temp) :
    run p policy proc mem (n+4) 3 (head v i t) = run p policy proc mem n 7 (tail v i t) := by
  have h : v.length - i < UInt64.size := by unfold sized at size; omega
  have test : IR.Cmp.lt.eval i.toUInt64 (v.length-i).toUInt64 = true := by rw [cmp_lt (by omega) h]; simp [active]
  have ok : IR.Cmp.le.eval 1 (v.length-i).toUInt64 = true := by
    rw [show (1:UInt64) = (1:Nat).toUInt64 from rfl,cmp_le (by decide) h,decide_eq_true (by omega)]
  have pred : (mirror v i).toUInt64 = IR.Bin.sub.eval (v.length-i).toUInt64 1 :=
    (word_sub (a := v.length - i) (b := 1) (by omega)).symm
  let s := head v i t
  calc
    _ = run p policy proc mem (n+3) 4 s := step (ok := true) (k.site 3) (by rw [← test]; rfl)
    _ = run p policy proc mem (n+2) 5 s := step (ok := true) (k.site 4) (by rw [← ok]; rfl)
    _ = run p policy proc mem (n+1) 6 (s.set! 5 (word (mirror v i).toUInt64)) :=
      step (ok := true) (k.site 5) (by rw [pred]; rfl)
    _ = _ := step (ok := true) (k.site 6) rfl

private theorem exchange (k : Certificate proc) (ext : v.external) (size : sized v) (pair : i < mirror v i) (t : Temp) :
    ∃ t', run p policy proc mem (n+5) 7 (tail v i t) = run p policy proc (swap v mem i) n 12 (tail v i t') := by
  let j := mirror v i
  have right : j < v.length := by unfold j mirror; unfold mirror at pair; omega
  have left : i < v.length := Nat.lt_trans pair right
  let lo := byte mem v i
  let hi := byte mem v j
  let t1 := {t with left := word lo.toUInt64}
  let t2 := {t1 with right := word hi.toUInt64}
  have cmp : IR.Cmp.lt.eval i.toUInt64 j.toUInt64 = true := by
    rw [cmp_lt (Nat.lt_trans left size) (Nat.lt_trans right size),decide_eq_true pair]
  refine ⟨t2,?_⟩
  calc
    _ = run p policy proc mem (n+4) 8 (tail v i t) := step (ok := true) (k.site 7) (by rw [← cmp]; rfl)
    _ = run p policy proc mem (n+3) 9 (tail v i t1) := step (ok := true) (k.site 8) (load size left rfl rfl)
    _ = run p policy proc mem (n+2) 10 (tail v i t2) := step (ok := true) (k.site 9) (load size right rfl rfl)
    _ = run p policy proc (write mem v i hi) (n+1) 11 (tail v i t2) :=
      step (ok := true) (k.site 10) (store size left rfl rfl rfl ext)
    _ = _ := step (ok := true) (k.site 11) (store size right rfl rfl rfl ext)

private theorem skip (k : Certificate proc) (same : mirror v i = i) (t : Temp) :
    run p policy proc mem (n+1) 7 (tail v i t) = run p policy proc mem n 12 (tail v i t) := by
  have cmp : IR.Cmp.lt.eval i.toUInt64 (mirror v i).toUInt64 = false := by simp [same,IR.Cmp.eval]
  exact step (ok := false) (k.site 7) (by rw [← cmp]; rfl)

private theorem repeat_ (k : Certificate proc) (size : sized v) (inside : i < v.length) (t : Temp) :
    ∃ t', run p policy proc mem (n+4) 12 (tail v i t) = run p policy proc mem n 3 (head v (i+1) t') := by
  let t' := {t with hi := word (mirror v i).toUInt64, next := word (i+1).toUInt64}
  have inc : (i+1).toUInt64 = IR.Bin.add.eval i.toUInt64 1 := by simp [IR.Bin.eval]
  have cmp : IR.Cmp.le.eval i.toUInt64 (i+1).toUInt64 = true := by
    unfold sized at size
    rw [cmp_le (by omega) (by omega),decide_eq_true (by omega)]
  let u := (tail v i t).set! 8 (word (i+1).toUInt64)
  refine ⟨t',?_⟩
  calc
    _ = run p policy proc mem (n+3) 13 u := step (ok := true) (k.site 12) (by unfold u; rw [inc]; rfl)
    _ = run p policy proc mem (n+2) 14 u := step (ok := true) (k.site 13) (by rw [← cmp]; rfl)
    _ = run p policy proc mem (n+1) 15 (head v (i+1) t') :=
      step (ok := true) (k.site 14) (by unfold head; rw [show v.length-(i+1) = mirror v i by unfold mirror; omega]; rfl)
    _ = _ := jump (k.site 15)

private theorem done (k : Certificate proc) (size : sized v) (within : i ≤ v.length)
    (stopped : v.length - i ≤ i) (t : Temp) :
    Returns p policy 3 ⟨proc,3,head v i t⟩ mem true (outputs v) mem := by
  let s := head v i t
  let out := s.set! 1 (word v.length.toUInt64)
  have cmp : IR.Cmp.lt.eval i.toUInt64 (v.length - i).toUInt64 = false := by
    unfold sized at size
    rw [cmp_lt (by omega) (by omega),decide_eq_false (by omega)]
  refine ⟨out,?_,rfl⟩
  calc
    _ = run p policy proc mem 2 16 s := step (ok := false) (k.site 3) (by rw [← cmp]; rfl)
    _ = run p policy proc mem 1 17 out := step (ok := true) (k.site 16) rfl
    _ = _ := ret (k.site 17)

private theorem loop (k : Certificate proc) (backed : Backed mem v) (ext : v.external) (size : sized v)
    (left : Nat) (remaining : i+left = (v.length+1)/2) (partial_ : Stage v mem current i) (t : Temp) :
    ∃ final, Edited v mem final (content v mem) ∧
      Returns p policy (13*left+3) ⟨proc,3,head v i t⟩ current true (outputs v) final := by
  induction left generalizing current i t with
  | zero =>
    have closed : v.length-i ≤ i := by omega
    exact ⟨current,partial_.finish closed,done k size (by omega) closed t⟩
  | succ n ih =>
    have active : i < v.length - i := by omega
    have inside : i < v.length := by omega
    by_cases pair : i < mirror v i
    · obtain ⟨t',swapped⟩ := exchange (n := 13*n+3+4) (mem := current) (p := p) (policy := policy) k ext size pair t
      obtain ⟨u,again⟩ := repeat_ (n := 13*n+3) (mem := swap v current i) (p := p) (policy := policy) k size inside t'
      obtain ⟨final,changed,slots,run_,pref⟩ := ih (by omega) (partial_.swap (backed.nonempty inside) ext pair) u
      exact ⟨final,changed,slots,((prepare k size active t).trans swapped).trans (again.trans run_),pref⟩
    · have last : mirror v i = i := by unfold mirror at *; omega
      obtain ⟨u,again⟩ := repeat_ (n := 13*n+3) (mem := current) (p := p) (policy := policy) k size inside t
      obtain ⟨final,changed,slots,run_,pref⟩ := ih (by omega) (partial_.middle inside last) u
      have ran := ((prepare k size active t).trans (skip k last t)).trans (again.trans run_)
      exact ⟨final,changed,slots,more ran (by omega),pref⟩

/-- Reverse every selected byte in its original backing and return the
    view length. In the odd case, the middle byte stays in place. -/
theorem Certificate.forView (k : Certificate proc) (backed : Backed mem v) (ext : v.external) (size : sized v) :
    ∃ final, Edited v mem final (content v mem) ∧
      Returns p policy (steps v) (frame proc (inputs v)) mem true (outputs v) final := by
  obtain ⟨final,changed,slots,ran,pref⟩ := loop (p := p) (policy := policy) k backed ext size
    ((v.length+1)/2) (by omega) Stage.start {}
  exact ⟨final,changed,slots,(setup k v).trans ran,pref⟩

theorem Certificate.reverses (k : Certificate proc) (backed : valid mem v) (ext : v.external) (size : sized v) :
    ∃ final, Edited v mem final (content v mem) ∧
      Returns p policy (steps v) (frame proc (inputs v)) mem true (outputs v) final :=
  k.forView (.inr backed) ext size

end Vive.Core.Reference.Library.Bytes.Reverse
