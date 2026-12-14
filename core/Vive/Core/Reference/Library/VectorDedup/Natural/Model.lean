-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorDedup.Recovery
import Vive.Core.Reference.Library.VectorDedup.Residents

/-! A structural comparison reads two keys without changing memory.
    Each later duplicate is released exactly where its run consumes it. -/
namespace Vive.Core.Reference.Library.VectorDedup.Natural
open Machine

abbrev Compare (p : Checked) := Worker p (fun _ => Unit)

def args (x y : Value) (same : Bool := true) : Slots :=
  #[some (.reference x),some (.reference y),word (if same then 1 else 0)]

def Compares (cmp : Compare p) (pol : RunPolicy) (m : Memory) (x y : Value) (same : Bool) (n : Nat) :=
  Returns p pol n (frame cmp.proc (args x y)) m true (args x y same) m

inductive Walk (cmp : Compare p) (pol : RunPolicy) :
    List Value → Memory → List Value → Memory → Nat → Prop
  | empty : Walk cmp pol [] m [] m 0
  | last : Walk cmp pol [x] m [x] m 0
  | distinct (r : Compares cmp pol m x y false n) (rest : Walk cmp pol (y::xs) m ys e k) :
      Walk cmp pol (x::y::xs) m (x::ys) e (n+k)
  | same (r : Compares cmp pol m x y true n) (rest : Walk cmp pol (x::xs) (release y m) ys e k) :
      Walk cmp pol (x::y::xs) m ys e (n+k)

def slots (cap : Nat) (xs : List Value) : Slots := #[some (.buffer cap xs.toArray)]

private def scanStep (pc refuse : Nat) (equal : String) : List Instr :=
  [.step (.borrowCell 3 0 (.reg 6)) (pc+1) 25,
   .step (.bin .sub 5 (.reg 6) (.lit 1)) (pc+2) (pc+2),
   .step (.borrowCell 2 0 (.reg 5)) (pc+3) refuse,
   .step (.set 4 (.lit 1)) (pc+4) (pc+4),
   .step (.call equal [] [2,3,4] []) (pc+5) (pc+5),
   .step (.drop 2) (pc+6) (pc+6),.step (.drop 3) (pc+7) (pc+7),
   .step (.cmp .eq (.reg 4) (.lit 0)) (pc+10) (pc+8),
   .step (.set 1 (.reg 5)) (pc+9) (pc+9),.ret true,
   .step (.bin .add 6 (.reg 6) (.lit 1)) (pc+11) (pc+11)]

def scanCode (equal : String) : List Instr :=
  [.step (.set 6 (.lit 1)) 1 1] ++ scanStep 1 24 equal ++ scanStep 12 26 equal ++
  [.jump 1,.step (.drop 3) 25 25,.ret false,.step (.drop 3) 27 27,.ret false]

private def compactStep (pc loan cleanup : Nat) (equal : String) : List Instr :=
  [.step (.compactNext 1 3) (pc+1) 26,.step (.borrow loan 2 {}) (pc+2) (pc+2),
   .step (.borrow (loan+1) 3 {}) (pc+3) (pc+3),.step (.set 5 (.lit 1)) (pc+4) (pc+4),
   .step (.call equal [] [loan,loan+1,5] []) cleanup cleanup,
   .step (.cmp .eq (.reg 5) (.lit 0)) (pc+6) (pc+7),.jump 23,.step (.drop 3) (pc+8) (pc+8)]

def code (seek equal finish_ : String) : List Instr :=
  [.step (.borrow 6 0 {}) 1 1,.step (.call seek [] [6,4] []) 30 31,
   .step (.compactOpen 1 0 (.reg 4)) 3 29,.step (.compactNext 1 2) 4 27,
   .step (.compactNext 1 3) 5 26,.step (.drop 3) 6 6] ++
  compactStep 6 7 32 equal ++ compactStep 14 9 33 equal ++
  [.jump 6,
   .step (.compactKeep 1 2) 24 23,.step (.move 3 2) 25 25,.jump 6,
   .step (.compactKeep 1 2) 27 26,.step (.call finish_ [] [1,0] []) 28 28,.ret true,.ret false,
   .step (.endLoans [6]) 2 2,.step (.endLoans [6]) 28 28,
   .step (.endLoans [7,8]) 11 11,.step (.endLoans [9,10]) 19 19]

structure Certificate (p : Checked) (q : CheckedProc) where
  seek : Compare p
  cmp : Compare p
  finish_ : FinishWorker p
  body : Body q (code seek.name cmp.name finish_.name) 10
  scan : Body seek.proc (scanCode cmp.name) 5

def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Certificate p q) := do
  let seek ← Worker.find? p q 1 (fun _ => some ())
  let cmp ← Worker.find? p q 10 (fun _ => some ())
  let finish_ ← Worker.find? p q 27 Compaction.Finish.certify?
  let body ← body? q (code seek.name cmp.name finish_.name) 10
  let scan ← body? seek.proc (scanCode cmp.name) 5
  return ⟨seek,cmp,finish_,body.down,scan.down⟩

def bit (same : Bool) : UInt64 := if same then 1 else 0

end Vive.Core.Reference.Library.VectorDedup.Natural
